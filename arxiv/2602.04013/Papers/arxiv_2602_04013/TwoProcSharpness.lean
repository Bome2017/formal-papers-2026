module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr Kuznetsov, Pierre Sutra, Guillermo
   Toyos-Marfurt, "Pending Conflicts Make Progress Impossible", arXiv:2602.04013,
   https://arxiv.org/abs/2602.04013, DOI: https://doi.org/10.1016/j.ipl.2026.106668. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04013.Impossibility
public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Fintype

/-!
# Sharpness of the Three-Process Threshold (Section 4.1)

Formalization of the sharpness remark in Section 4.1 of Petr Kuznetsov, Pierre Sutra, and
Guillermo Toyos-Marfurt, *"Pending Conflicts Make Progress Impossible"* (`arXiv:2602.04013`,
`main.tex` lines 700–704): while Theorem 6 (`no_cof_consensus_protocol_of_card`) proves that
conflict-obstruction-free (COF) binary consensus is impossible for three or more processes in
read-write shared memory, two processes *can* solve COF binary consensus using atomic read/write
registers.

We construct an explicit two-phase atomic-register protocol `twoProcCOFProtocol` for any
two-process system `idx : P ≃ Bool`:

1. **Initialization phase (`writeInit` / `readInit`):** each process writes its own input into a
   single-writer register `init (idx p)` and reads its partner's register `init (!idx p)`. If
   both processes propose the same value, whichever reads second observes the matching input and
   decides immediately, leaving the other process to complete solo.
2. **Adopt-round phase (`writeRound` / `readRound`):** each process maintains a monotonically
   increasing round number and preference in its single-writer register `round (idx p)`, adopting
   its partner's preference whenever the partner's round is at least as high, and deciding once its
   own round leads by at least `2` (or when the partner has not yet written a round register).

Combining `twoProcCOFProtocol` with `Cslib.Distributed.SharedMemory.oneProcProtocol` (for
`Fintype.card P ≤ 1`) and `no_cof_consensus_protocol_of_card` (for `3 ≤ Fintype.card P`) yields
the exact threshold characterization `exists_cof_consensus_protocol_iff`, as well as a concrete
non-vacuity witness on `Fin 2` (`solvesCOFConsensus_fin2`).

## Main definitions

* `Papers.arxiv_2602_04013.TwoProcReg`, `Papers.arxiv_2602_04013.TwoProcState`,
  `Papers.arxiv_2602_04013.twoProcCOFProtocol`: atomic-register protocol solving COF binary
  consensus for any two-process system `idx : P ≃ Bool`.

## Main results

* `Papers.arxiv_2602_04013.solvesCOFConsensus_twoProc`: `twoProcCOFProtocol idx` satisfies
  `SolvesCOFConsensus`.
* `Papers.arxiv_2602_04013.solvesCOFConsensus_fin2`: concrete non-vacuity witness of
  `SolvesCOFConsensus` on `Fin 2`.
* `Papers.arxiv_2602_04013.exists_cof_consensus_protocol_iff`: COF binary consensus is solvable
  from atomic read/write registers if and only if `Fintype.card P ≤ 2`.
-/

public section

namespace Papers.arxiv_2602_04013

open Cslib
open Cslib.Distributed.SharedMemory

/-! ### Register layout and protocol definition -/

/-- The four single-writer atomic registers used by `twoProcCOFProtocol`: an immutable initial-input
register and a round-preference register for each of the two process slots (`false` and `true`). -/
inductive TwoProcReg where
  /-- Immutable input-announcement register for slot `b`. -/
  | init (b : Bool)
  /-- Round-and-preference register for slot `b`. -/
  | round (b : Bool)
  deriving @[expose] DecidableEq

/-- Local control state of a process in `twoProcCOFProtocol`. -/
inductive TwoProcState where
  /-- Initial state: poised to write own input `v` to `init (idx p)`. -/
  | writeInit (v : Bool)
  /-- Poised to read partner's `init (!idx p)` while holding own input `v`. -/
  | readInit (v : Bool)
  /-- Poised to write `(r, v)` to `round (idx p)`. -/
  | writeRound (r : ℕ) (v : Bool)
  /-- Poised to read partner's `round (!idx p)` after writing `(r, v)`. -/
  | readRound (r : ℕ) (v : Bool)
  deriving @[expose] DecidableEq

/-- Two-process atomic-register protocol solving conflict-obstruction-free binary consensus
(`main.tex`, Section 4.1, lines 700–704) for any process type `P` indexed by `idx : P ≃ Bool`.
Every register holds `Option (ℕ × Bool)` initialized to `none`. -/
@[expose]
def twoProcCOFProtocol {P : Type*} (idx : P ≃ Bool) :
    Protocol P (fun (_ : TwoProcReg) => registerObj (none : Option (ℕ × Bool)))
      TwoProcState Bool where
  init _ v := .writeInit v
  target p
    | .writeInit _ => .init (idx p)
    | .readInit _ => .init (!idx p)
    | .writeRound _ _ => .round (idx p)
    | .readRound _ _ => .round (!idx p)
  op _
    | .writeInit v => .write (some (0, v))
    | .readInit _ => .read
    | .writeRound r v => .write (some (r, v))
    | .readRound _ _ => .read
  next _ s resp :=
    match s with
    | .writeInit v => .readInit v
    | .readInit v => .writeRound 1 v
    | .writeRound r v => .readRound r v
    | .readRound r v =>
      match resp with
      | some (some (r', v')) =>
          if r' + 2 ≤ r then .readRound r v
          else if r' < r then .writeRound (r + 1) v
          else .writeRound (r' + 1) v'
      | _ => .readRound r v
  decideVal _ s resp :=
    match s with
    | .writeInit _ => none
    | .readInit v =>
      match resp with
      | some (some (_, v')) => if v' == v then some v else none
      | _ => none
    | .writeRound _ _ => none
    | .readRound r v =>
      match resp with
      | some none => some v
      | some (some (r', _)) => if r' + 2 ≤ r then some v else none
      | none => none

/-! ### Safety invariants (Agreement and Validity) -/

section TwoProcHelpers

variable {P : Type*} (idx : P ≃ Bool)

private abbrev TwoProcCfg (P : Type*) :=
  Config P (fun (_ : TwoProcReg) => Option (ℕ × Bool)) TwoProcState Bool

private def memRound (c : TwoProcCfg P) (b : Bool) : ℕ :=
  match c.mem (.round b) with
  | none => 0
  | some (r, _) => r

private theorem eq_other_idx {p q : P} (hpq : p ≠ q) : idx q = !idx p := by
  have hne : idx p ≠ idx q := fun h => hpq (idx.injective h)
  cases hp : idx p <;> cases hq : idx q <;> simp_all

private theorem eq_or_eq_partner (p q : P) : q = p ∨ q = idx.symm (!idx p) := by
  classical
  rcases eq_or_ne q p with rfl | hne
  · exact Or.inl rfl
  · right
    apply idx.injective
    simp only [Equiv.apply_symm_apply]
    exact eq_other_idx idx hne.symm

private theorem partner_ne (p : P) : idx.symm (!idx p) ≠ p := by
  intro h
  have h1 := congrArg idx h
  simp only [Equiv.apply_symm_apply] at h1
  cases hb : idx p <;> simp_all

private theorem not_active_of_decided {c : TwoProcCfg P} {p : P} {v : Bool}
    (hd : (c.proc p).decided = some v) : ¬ c.Active p := by
  intro hact
  rw [Config.Active, hd] at hact
  simp only [reduceCtorEq] at hact

/-- Once process `p₀` decides `v` at round `r₀` in `readRound`, its round register permanently
holds `some (r₀, v)` and any higher-round state or decision of its partner is locked to `v`. -/
private structure ValueLocked (p₀ : P) (r₀ : ℕ) (v : Bool) (c : TwoProcCfg P) : Prop where
  pos : 1 ≤ r₀
  mem : c.mem (.round (idx p₀)) = some (r₀, v)
  decided : (c.proc p₀).decided = some v
  partner_write : ∀ r w,
    (c.proc (idx.symm (!idx p₀))).state = .writeRound r w → r₀ < r → w = v
  partner_read : ∀ r w,
    (c.proc (idx.symm (!idx p₀))).state = .readRound r w → r₀ < r → w = v
  partner_decided : ∀ w,
    (c.proc (idx.symm (!idx p₀))).decided = some w → w = v

/-- Global inductive invariant for `twoProcCOFProtocol idx` on reachable configurations. -/
private structure TwoProcInv (inp : P → Bool) (c : TwoProcCfg P) : Prop where
  init_mem : ∀ p k v, c.mem (.init (idx p)) = some (k, v) → k = 0 ∧ v = inp p
  round_mem : ∀ p r v, c.mem (.round (idx p)) = some (r, v) → 1 ≤ r ∧ ∃ u, inp u = v
  writeInit_st : ∀ p v,
    (c.proc p).state = .writeInit v → v = inp p ∧ c.mem (.round (idx p)) = none
  readInit_st : ∀ p v,
    (c.proc p).state = .readInit v → v = inp p ∧ c.mem (.round (idx p)) = none
  writeRound_st : ∀ p r v,
    (c.proc p).state = .writeRound r v →
      (∃ u, inp u = v) ∧ 1 ≤ r ∧ memRound c (idx p) < r ∧
        (r ≤ memRound c (idx p) + 1 ∨
          (r ≤ memRound c (!idx p) + 1 ∧
            (r = memRound c (!idx p) + 1 →
              c.mem (.round (!idx p)) = some (r - 1, v))))
  readRound_st : ∀ p r v,
    (c.proc p).state = .readRound r v →
      (∃ u, inp u = v) ∧ c.mem (.round (idx p)) = some (r, v)
  decided_val : ∀ p v, (c.proc p).decided = some v → ∃ u, inp u = v
  decided_lock : ∀ p v, (c.proc p).decided = some v →
    (∀ u, inp u = v) ∨ ∃ p₀ r₀, ValueLocked idx p₀ r₀ v c

private theorem twoProcInv_init (inp : P → Bool) :
    TwoProcInv idx inp ((twoProcCOFProtocol idx).initConfig inp) where
  init_mem _ _ _ h := by simp only [Protocol.initConfig, registerObj, reduceCtorEq] at h
  round_mem _ _ _ h := by simp only [Protocol.initConfig, registerObj, reduceCtorEq] at h
  writeInit_st p v h := by
    simp only [Protocol.initConfig, twoProcCOFProtocol, TwoProcState.writeInit.injEq] at h
    exact ⟨h.symm, rfl⟩
  readInit_st _ _ h := by simp only [Protocol.initConfig, twoProcCOFProtocol, reduceCtorEq] at h
  writeRound_st _ _ _ h := by simp only [Protocol.initConfig, twoProcCOFProtocol, reduceCtorEq] at h
  readRound_st _ _ _ h := by simp only [Protocol.initConfig, twoProcCOFProtocol, reduceCtorEq] at h
  decided_val _ _ h := by simp only [Protocol.initConfig, reduceCtorEq] at h
  decided_lock _ _ h := by simp only [Protocol.initConfig, reduceCtorEq] at h

end TwoProcHelpers

section TwoProcProofs

variable {P : Type*} [DecidableEq P] (idx : P ≃ Bool)

private theorem valueLocked_step {inp : P → Bool} {c : TwoProcCfg P} {p₀ q : P}
    {r₀ : ℕ} {v : Bool}
    (hinv : TwoProcInv idx inp c)
    (hlock : ValueLocked idx p₀ r₀ v c)
    (hact : c.Active q) :
    ValueLocked idx p₀ r₀ v ((twoProcCOFProtocol idx).step q c) := by
  have hqp₀ : q ≠ p₀ := by
    rintro rfl
    exact not_active_of_decided hlock.decided hact
  have hq_eq : q = idx.symm (!idx p₀) := (eq_or_eq_partner idx p₀ q).resolve_left hqp₀
  have hidx_q : idx q = !idx p₀ := by simp only [hq_eq, Equiv.apply_symm_apply]
  have hnot_idx_q : (!idx q) = idx p₀ := by simp only [hidx_q, Bool.not_not]
  rw [(twoProcCOFProtocol idx).step_of_active hact]
  cases hst : (c.proc q).state with
  | writeInit w =>
    have hreg_ne : TwoProcReg.round (idx p₀) ≠ TwoProcReg.init (idx q) := fun h => by cases h
    refine ⟨hlock.pos, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [twoProcCOFProtocol, Function.update_of_ne hreg_ne]
      exact hlock.mem
    · simp only [Function.update_of_ne hqp₀.symm]
      exact hlock.decided
    · intro r' w' hs
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hs
    · intro r' w' hs
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hs
    · intro w' hd
      rw [← hq_eq] at hd
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hd
  | readInit w =>
    refine ⟨hlock.pos, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]
      exact hlock.mem
    · simp only [Function.update_of_ne hqp₀.symm]
      exact hlock.decided
    · intro r' w' hs hlt
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, TwoProcState.writeRound.injEq] at hs
      have := hlock.pos
      omega
    · intro r' w' hs
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hs
    · intro w' hd
      rw [← hq_eq] at hd
      simp only [twoProcCOFProtocol, registerObj, Function.update_self] at hd
      cases hmem : c.mem (.init (!idx q)) with
      | none => simp only [hmem, reduceCtorEq] at hd
      | some kv =>
        rcases kv with ⟨k, v'⟩
        simp only [hmem] at hd
        split at hd
        · rename_i heq
          have hv'w : v' = w := beq_iff_eq.mp heq
          have hww' : w = w' := Option.some.inj hd
          have hw_inp : w = inp q := (hinv.readInit_st q w hst).1
          rw [hnot_idx_q] at hmem
          have hv'_inp : v' = inp p₀ := (hinv.init_mem p₀ k v' hmem).2
          have ⟨u, hu⟩ := (hinv.round_mem p₀ r₀ v hlock.mem).2
          rcases eq_or_eq_partner idx p₀ u with rfl | rfl
          · rw [← hu, ← hv'_inp, hv'w, hww']
          · rw [← hq_eq] at hu
            rw [← hu, ← hw_inp, hww']
        · simp only [reduceCtorEq] at hd
  | writeRound r w =>
    have hreg_ne : TwoProcReg.round (idx p₀) ≠ TwoProcReg.round (idx q) := by
      simp only [hidx_q, ne_eq, TwoProcReg.round.injEq]
      cases idx p₀ <;> decide
    refine ⟨hlock.pos, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [twoProcCOFProtocol, Function.update_of_ne hreg_ne]
      exact hlock.mem
    · simp only [Function.update_of_ne hqp₀.symm]
      exact hlock.decided
    · intro r' w' hs
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hs
    · intro r' w' hs hlt
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, Function.update_self, TwoProcState.readRound.injEq] at hs
      rcases hs with ⟨rfl, rfl⟩
      exact hlock.partner_write r w (hq_eq ▸ hst) hlt
    · intro w' hd
      rw [← hq_eq] at hd
      simp only [twoProcCOFProtocol, Function.update_self, reduceCtorEq] at hd
  | readRound r w =>
    have hread : c.mem (.round (!idx q)) = some (r₀, v) := by
      rw [hnot_idx_q]
      exact hlock.mem
    refine ⟨hlock.pos, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]
      exact hlock.mem
    · simp only [Function.update_of_ne hqp₀.symm]
      exact hlock.decided
    · intro r' w' hs hlt
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, registerObj, hread, Function.update_self] at hs
      split at hs
      · simp only [reduceCtorEq] at hs
      · split at hs
        · rename_i hlt_r
          simp only [TwoProcState.writeRound.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          exact hlock.partner_read r w (hq_eq ▸ hst) hlt_r
        · simp only [TwoProcState.writeRound.injEq] at hs
          exact hs.2.symm
    · intro r' w' hs hlt
      rw [← hq_eq] at hs
      simp only [twoProcCOFProtocol, registerObj, hread, Function.update_self] at hs
      split at hs
      · simp only [TwoProcState.readRound.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact hlock.partner_read r w (hq_eq ▸ hst) hlt
      · split at hs <;> simp only [reduceCtorEq] at hs
    · intro w' hd
      rw [← hq_eq] at hd
      simp only [twoProcCOFProtocol, registerObj, hread, Function.update_self] at hd
      split at hd
      · rename_i hge
        have hww' : w = w' := Option.some.inj hd
        rw [← hww']
        exact hlock.partner_read r w (hq_eq ▸ hst) (by omega)
      · simp only [reduceCtorEq] at hd

private theorem twoProcInv_step {inp : P → Bool} {c : TwoProcCfg P} {q : P}
    (hinv : TwoProcInv idx inp c) (hact : c.Active q) :
    TwoProcInv idx inp ((twoProcCOFProtocol idx).step q c) := by
  let π := twoProcCOFProtocol idx
  have hstep := π.step_of_active hact
  change TwoProcInv idx inp (π.step q c)
  have hlock_preserve : ∀ p v, (c.proc p).decided = some v →
      (∀ u, inp u = v) ∨ ∃ p₀ r₀, ValueLocked idx p₀ r₀ v (π.step q c) := by
    intro p v hd
    rcases hinv.decided_lock p v hd with hall | ⟨p₀, r₀, hlock⟩
    · exact Or.inl hall
    · exact Or.inr ⟨p₀, r₀, valueLocked_step idx hinv hlock hact⟩
  cases hst : (c.proc q).state with
  | writeInit w =>
    have ⟨hw_inp, hq_rnd⟩ := hinv.writeInit_st q w hst
    have hmem_eq : (π.step q c).mem = Function.update c.mem (.init (idx q)) (some (0, w)) := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj]
    have hproc_eq : (π.step q c).proc =
        Function.update c.proc q { state := .readInit w, decided := none } := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj]
    have hround_same : ∀ b, (π.step q c).mem (.round b) = c.mem (.round b) := fun b => by
      rw [hmem_eq, Function.update_of_ne (fun h => by cases h)]
    have hmr_same : ∀ b, memRound (π.step q c) b = memRound c b := fun b => by
      simp only [memRound, hround_same]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p k v hm
      rw [hmem_eq] at hm
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hm
        exact ⟨hm.1.symm, hm.2.symm.trans hw_inp⟩
      · have hne : TwoProcReg.init (idx p) ≠ TwoProcReg.init (idx q) :=
          fun h => hpq (idx.injective (TwoProcReg.init.inj h))
        rw [Function.update_of_ne hne] at hm
        exact hinv.init_mem p k v hm
    · intro p r v hm
      rw [hround_same] at hm
      exact hinv.round_mem p r v hm
    · intro p v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_same]
        exact hinv.writeInit_st p v hs
    · intro p v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, TwoProcState.readInit.injEq] at hs
        rw [hround_same]
        exact ⟨hs.symm.trans hw_inp, hq_rnd⟩
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_same]
        exact hinv.readInit_st p v hs
    · intro p r v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        simp only [hmr_same, hround_same]
        exact hinv.writeRound_st p r v hs
    · intro p r v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_same]
        exact hinv.readRound_st p r v hs
    · intro p v hd
      rw [hproc_eq] at hd
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hd
      · rw [Function.update_of_ne hpq] at hd
        exact hinv.decided_val p v hd
    · intro p v hd
      rw [hproc_eq] at hd
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hd
      · rw [Function.update_of_ne hpq] at hd
        exact hlock_preserve p v hd
  | readInit w =>
    have ⟨hw_inp, hq_rnd⟩ := hinv.readInit_st q w hst
    have hmem_eq : (π.step q c).mem = c.mem := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj, Function.update_eq_self]
    have hmr_same : ∀ b, memRound (π.step q c) b = memRound c b := fun b => by
      simp only [memRound, hmem_eq]
    have hproc_q : (π.step q c).proc q =
        { state := .writeRound 1 w
          decided := match c.mem (.init (!idx q)) with
            | some (_, v') => if v' == w then some w else none
            | none => none } := by
      rw [hstep]
      simp only [π, twoProcCOFProtocol, hst, registerObj, Function.update_self]
      cases c.mem (.init (!idx q)) <;> rfl
    have hproc_ne : ∀ p, p ≠ q → (π.step q c).proc p = c.proc p := fun p hpq => by
      rw [hstep]; simp only [Function.update_of_ne hpq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hmem_eq] using hinv.init_mem
    · simpa only [hmem_eq] using hinv.round_mem
    · intro p v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs; simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.writeInit_st p v hs
    · intro p v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs; simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.readInit_st p v hs
    · intro p r v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs
        simp only [TwoProcState.writeRound.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        have hmr0 : memRound c (idx p) = 0 := by simp only [memRound, hq_rnd]
        simp only [hmr_same, hmr0]
        exact ⟨⟨p, hw_inp.symm⟩, le_rfl, Nat.zero_lt_one, Or.inl le_rfl⟩
      · rw [hproc_ne p hpq] at hs
        simp only [hmr_same, hmem_eq]
        exact hinv.writeRound_st p r v hs
    · intro p r v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs; simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.readRound_st p r v hs
    · intro p v hd
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hd
        cases hm : c.mem (.init (!idx p)) with
        | none => simp only [hm, reduceCtorEq] at hd
        | some kv =>
          rcases kv with ⟨k, v'⟩
          simp only [hm] at hd
          split at hd
          · exact ⟨p, hw_inp.symm.trans (Option.some.inj hd)⟩
          · simp only [reduceCtorEq] at hd
      · rw [hproc_ne p hpq] at hd
        exact hinv.decided_val p v hd
    · intro p v hd
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hd
        cases hm : c.mem (.init (!idx p)) with
        | none => simp only [hm, reduceCtorEq] at hd
        | some kv =>
          rcases kv with ⟨k, v'⟩
          simp only [hm] at hd
          split at hd
          · rename_i heq
            have hv'w : v' = w := beq_iff_eq.mp heq
            have hwv : w = v := Option.some.inj hd
            left
            intro u
            rcases eq_or_eq_partner idx p u with rfl | rfl
            · exact hw_inp.symm.trans hwv
            · have hm' : c.mem (.init (idx (idx.symm (!idx p)))) = some (k, v') := by
                simpa only [Equiv.apply_symm_apply] using hm
              exact ((hinv.init_mem _ k v' hm').2).symm.trans (hv'w.trans hwv)
          · simp only [reduceCtorEq] at hd
      · rw [hproc_ne p hpq] at hd
        exact hlock_preserve p v hd
  | writeRound r w =>
    have ⟨hval_w, hr_pos, hr_gt, _⟩ := hinv.writeRound_st q r w hst
    have hmem_eq : (π.step q c).mem = Function.update c.mem (.round (idx q)) (some (r, w)) := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj]
    have hproc_eq : (π.step q c).proc =
        Function.update c.proc q { state := .readRound r w, decided := none } := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj]
    have hinit_same : ∀ b, (π.step q c).mem (.init b) = c.mem (.init b) := fun b => by
      rw [hmem_eq, Function.update_of_ne (fun h => by cases h)]
    have hround_q : (π.step q c).mem (.round (idx q)) = some (r, w) := by
      rw [hmem_eq, Function.update_self]
    have hround_ne : ∀ b, b ≠ idx q → (π.step q c).mem (.round b) = c.mem (.round b) :=
      fun b hb => by
        rw [hmem_eq, Function.update_of_ne (fun h => hb (TwoProcReg.round.inj h))]
    have hmr_q : memRound (π.step q c) (idx q) = r := by
      simp only [memRound, hround_q]
    have hmr_ne : ∀ b, b ≠ idx q → memRound (π.step q c) b = memRound c b := fun b hb => by
      simp only [memRound, hround_ne b hb]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p k v hm
      rw [hinit_same] at hm
      exact hinv.init_mem p k v hm
    · intro p r' v hm
      rcases eq_or_ne p q with rfl | hpq
      · rw [hround_q] at hm
        simp only [Option.some.injEq, Prod.mk.injEq] at hm
        rcases hm with ⟨rfl, rfl⟩
        exact ⟨hr_pos, hval_w⟩
      · have hne : idx p ≠ idx q := fun h => hpq (idx.injective h)
        rw [hround_ne (idx p) hne] at hm
        exact hinv.round_mem p r' v hm
    · intro p v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_ne (idx p) (fun h => hpq (idx.injective h))]
        exact hinv.writeInit_st p v hs
    · intro p v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_ne (idx p) (fun h => hpq (idx.injective h))]
        exact hinv.readInit_st p v hs
    · intro p r' v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hs
      · rw [Function.update_of_ne hpq] at hs
        have hidx_ne : idx p ≠ idx q := fun h => hpq (idx.injective h)
        have hnot_idx : (!idx p) = idx q := (eq_other_idx idx hpq).symm
        obtain ⟨hval', hr'_pos, hr'_gt, hbound⟩ := hinv.writeRound_st p r' v hs
        refine ⟨hval', hr'_pos, ?_, ?_⟩
        · rw [hmr_ne (idx p) hidx_ne]; exact hr'_gt
        · rcases hbound with hle_p | ⟨hle_q, _⟩
          · left; rw [hmr_ne (idx p) hidx_ne]; exact hle_p
          · right
            rw [hnot_idx, hmr_q]
            rw [hnot_idx] at hle_q
            exact ⟨by omega, fun heq => by omega⟩
    · intro p r' v hs
      rw [hproc_eq] at hs
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, TwoProcState.readRound.injEq] at hs
        rcases hs with ⟨rfl, rfl⟩
        exact ⟨hval_w, hround_q⟩
      · rw [Function.update_of_ne hpq] at hs
        rw [hround_ne (idx p) (fun h => hpq (idx.injective h))]
        exact hinv.readRound_st p r' v hs
    · intro p v hd
      rw [hproc_eq] at hd
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hd
      · rw [Function.update_of_ne hpq] at hd
        exact hinv.decided_val p v hd
    · intro p v hd
      rw [hproc_eq] at hd
      rcases eq_or_ne p q with rfl | hpq
      · simp only [Function.update_self, reduceCtorEq] at hd
      · rw [Function.update_of_ne hpq] at hd
        exact hlock_preserve p v hd
  | readRound r w =>
    have ⟨hval_w, hq_rnd⟩ := hinv.readRound_st q r w hst
    have hr_pos : 1 ≤ r := (hinv.round_mem q r w hq_rnd).1
    have hmr_q : memRound c (idx q) = r := by simp only [memRound, hq_rnd]
    have hmem_eq : (π.step q c).mem = c.mem := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj, Function.update_eq_self]
    have hmr_same : ∀ b, memRound (π.step q c) b = memRound c b := fun b => by
      simp only [memRound, hmem_eq]
    have hproc_ne : ∀ p, p ≠ q → (π.step q c).proc p = c.proc p := fun p hpq => by
      rw [hstep]; simp only [Function.update_of_ne hpq]
    have hproc_q : (π.step q c).proc q =
        { state := π.next q (.readRound r w) (some (c.mem (.round (!idx q))))
          decided := π.decideVal q (.readRound r w) (some (c.mem (.round (!idx q)))) } := by
      rw [hstep]; simp only [π, twoProcCOFProtocol, hst, registerObj, Function.update_self]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [hmem_eq] using hinv.init_mem
    · simpa only [hmem_eq] using hinv.round_mem
    · intro p v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs
        cases hm : c.mem (.round (!idx p)) with
        | none => simp only [hm, π, twoProcCOFProtocol, reduceCtorEq] at hs
        | some rv =>
          rcases rv with ⟨r', v'⟩
          simp only [hm, π, twoProcCOFProtocol] at hs
          split at hs
          · simp only [reduceCtorEq] at hs
          · split at hs <;> simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.writeInit_st p v hs
    · intro p v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs
        cases hm : c.mem (.round (!idx p)) with
        | none => simp only [hm, π, twoProcCOFProtocol, reduceCtorEq] at hs
        | some rv =>
          rcases rv with ⟨r', v'⟩
          simp only [hm, π, twoProcCOFProtocol] at hs
          split at hs
          · simp only [reduceCtorEq] at hs
          · split at hs <;> simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.readInit_st p v hs
    · intro p r₁ v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs
        cases hm : c.mem (.round (!idx p)) with
        | none => simp only [hm, π, twoProcCOFProtocol, reduceCtorEq] at hs
        | some rv =>
          rcases rv with ⟨r', v'⟩
          have hm_partner : c.mem (.round (idx (idx.symm (!idx p)))) = some (r', v') := by
            simpa only [Equiv.apply_symm_apply] using hm
          have ⟨hr'_pos, hv'_val⟩ := hinv.round_mem _ r' v' hm_partner
          have hmr_oth : memRound c (!idx p) = r' := by simp only [memRound, hm]
          simp only [hm, π, twoProcCOFProtocol] at hs
          split at hs
          · simp only [reduceCtorEq] at hs
          · split at hs
            · simp only [TwoProcState.writeRound.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              simp only [hmr_same, hmr_q]
              exact ⟨hval_w, by omega, by omega, Or.inl le_rfl⟩
            · rename_i hge hnotlt
              simp only [TwoProcState.writeRound.injEq] at hs
              rcases hs with ⟨rfl, rfl⟩
              simp only [hmr_same, hmr_q, hmr_oth, hmem_eq]
              refine ⟨hv'_val, by omega, by omega, Or.inr ⟨le_rfl, fun _ => ?_⟩⟩
              simpa only [Nat.add_sub_cancel] using hm
      · rw [hproc_ne p hpq] at hs
        simp only [hmr_same, hmem_eq]
        exact hinv.writeRound_st p r₁ v hs
    · intro p r₁ v hs
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hs
        cases hm : c.mem (.round (!idx p)) with
        | none =>
          simp only [hm, π, twoProcCOFProtocol, TwoProcState.readRound.injEq] at hs
          rcases hs with ⟨rfl, rfl⟩
          rw [hmem_eq]; exact ⟨hval_w, hq_rnd⟩
        | some rv =>
          rcases rv with ⟨r', v'⟩
          simp only [hm, π, twoProcCOFProtocol] at hs
          split at hs
          · simp only [TwoProcState.readRound.injEq] at hs
            rcases hs with ⟨rfl, rfl⟩
            rw [hmem_eq]; exact ⟨hval_w, hq_rnd⟩
          · split at hs <;> simp only [reduceCtorEq] at hs
      · rw [hproc_ne p hpq] at hs; rw [hmem_eq]; exact hinv.readRound_st p r₁ v hs
    · intro p v hd
      rcases eq_or_ne p q with rfl | hpq
      · rw [hproc_q] at hd
        cases hm : c.mem (.round (!idx p)) with
        | none =>
          simp only [hm, π, twoProcCOFProtocol, Option.some.injEq] at hd
          exact hd ▸ hval_w
        | some rv =>
          rcases rv with ⟨r', v'⟩
          simp only [hm, π, twoProcCOFProtocol] at hd
          split at hd
          · exact (Option.some.inj hd) ▸ hval_w
          · simp only [reduceCtorEq] at hd
      · rw [hproc_ne p hpq] at hd
        exact hinv.decided_val p v hd
    · intro p v hd
      rcases eq_or_ne p q with rfl | hpq
      · -- Process `p` decides `v` at `readRound r w`: check if partner already decided.
        let q' := idx.symm (!idx p)
        have hq'_ne : q' ≠ p := partner_ne idx p
        have hidx_q' : idx q' = !idx p := by simp only [q', Equiv.apply_symm_apply]
        have hnot_idx_q' : (!idx q') = idx p := by simp only [hidx_q', Bool.not_not]
        have hwv : w = v := by
          rw [hproc_q] at hd
          cases hm : c.mem (.round (!idx p)) with
          | none =>
            simp only [hm, π, twoProcCOFProtocol, Option.some.injEq] at hd
            exact hd
          | some rv =>
            rcases rv with ⟨r', v'⟩
            simp only [hm, π, twoProcCOFProtocol] at hd
            split at hd
            · exact Option.some.inj hd
            · simp only [reduceCtorEq] at hd
        cases hq'_dec : (c.proc q').decided with
        | some u_dec =>
          -- Partner `q'` already decided `u_dec`; reuse its lock or uniform-input witness.
          rcases hinv.decided_lock q' u_dec hq'_dec with hall | ⟨p₀, r₀, hlock⟩
          · left
            have ⟨u, hu⟩ := hwv ▸ hval_w
            have huv : u_dec = v := (hall u).symm.trans hu
            exact huv ▸ hall
          · right
            have hlock' := valueLocked_step idx hinv hlock hact
            have hpp₀ : p ≠ p₀ := by
              rintro rfl
              exact not_active_of_decided hlock.decided hact
            have hp_eq_p : p = idx.symm (!idx p₀) :=
              (eq_or_eq_partner idx p₀ p).resolve_left hpp₀
            have hv_eq : v = u_dec := hlock'.partner_decided v (hp_eq_p ▸ hd)
            exact ⟨p₀, r₀, hv_eq ▸ hlock'⟩
        | none =>
          -- Partner `q'` has not decided yet; establish `ValueLocked idx p r v (π.step p c)`.
          right
          refine ⟨p, r, ?_⟩
          have hmr_bound : memRound c (idx q') = 0 ∨ memRound c (idx q') + 2 ≤ r := by
            rw [hproc_q] at hd
            cases hm : c.mem (.round (!idx p)) with
            | none =>
              left; simp only [memRound, hidx_q', hm]
            | some rv =>
              rcases rv with ⟨r', v'⟩
              simp only [hm, π, twoProcCOFProtocol] at hd
              split at hd
              · rename_i hge
                right; simp only [memRound, hidx_q', hm]; exact hge
              · simp only [reduceCtorEq] at hd
          refine ⟨hr_pos, ?_, hd, ?_, ?_, ?_⟩
          · rw [hmem_eq, ← hwv]; exact hq_rnd
          · intro r₁ w₁ hs hlt
            rw [hproc_ne q' hq'_ne] at hs
            obtain ⟨_, _, _, hbd⟩ := hinv.writeRound_st q' r₁ w₁ hs
            rcases hbd with hle | ⟨hle_q, heq_q⟩
            · omega
            · rw [hnot_idx_q', hmr_q] at hle_q
              have hr₁_eq : r₁ = r + 1 := by omega
              have hm_eq := heq_q (by rw [hnot_idx_q', hmr_q]; exact hr₁_eq)
              rw [hnot_idx_q', hr₁_eq, Nat.add_sub_cancel] at hm_eq
              rw [hq_rnd] at hm_eq
              simp only [Option.some.injEq, Prod.mk.injEq] at hm_eq
              exact hm_eq.2.symm.trans hwv
          · intro r₁ w₁ hs hlt
            rw [hproc_ne q' hq'_ne] at hs
            have hm_q' := (hinv.readRound_st q' r₁ w₁ hs).2
            have hmr_eq : memRound c (idx q') = r₁ := by simp only [memRound, hm_q']
            have hr₁_pos : 1 ≤ r₁ := (hinv.round_mem q' r₁ w₁ hm_q').1
            omega
          · intro w₁ hd'
            rw [hproc_ne q' hq'_ne, hq'_dec] at hd'
            simp only [reduceCtorEq] at hd'
      · rw [hproc_ne p hpq] at hd
        exact hlock_preserve p v hd

private theorem twoProcInv_reachable (inp : P → Bool) {c : TwoProcCfg P}
    (hr : (twoProcCOFProtocol idx).Reachable inp c) :
    TwoProcInv idx inp c := by
  refine hr.induction (twoProcInv_init idx inp) ?_
  intro c₁ q hinv hact
  exact twoProcInv_step idx hinv hact

/-! ### Termination (Conflict-Obstruction-Freedom) -/

private def phaseRank : TwoProcState → ℕ
  | .writeInit _ => 0
  | .readInit _ => 1
  | .writeRound r _ => 2 * r
  | .readRound r _ => 2 * r + 1

private theorem step_round_partner_eq (c : TwoProcCfg P) (p : P) (hact : c.Active p) :
    ((twoProcCOFProtocol idx).step p c).mem (.round (!idx p)) = c.mem (.round (!idx p)) := by
  rw [(twoProcCOFProtocol idx).step_of_active hact]
  cases hst : (c.proc p).state with
  | writeInit _ =>
    have hne : TwoProcReg.round (!idx p) ≠ TwoProcReg.init (idx p) := fun h => by cases h
    simp only [twoProcCOFProtocol, Function.update_of_ne hne]
  | readInit _ =>
    simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]
  | writeRound _ _ =>
    have hne : TwoProcReg.round (!idx p) ≠ TwoProcReg.round (idx p) := by
      simp only [ne_eq, TwoProcReg.round.injEq]
      cases idx p <;> decide
    simp only [twoProcCOFProtocol, Function.update_of_ne hne]
  | readRound _ _ =>
    simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]

private theorem step_phaseRank_lt (c : TwoProcCfg P) (p : P) (hact : c.Active p)
    (hact' : ((twoProcCOFProtocol idx).step p c).Active p) :
    phaseRank (c.proc p).state < phaseRank (((twoProcCOFProtocol idx).step p c).proc p).state := by
  rw [(twoProcCOFProtocol idx).step_of_active hact] at hact' ⊢
  simp only [Config.Active, Function.update_self] at hact' ⊢
  cases hst : (c.proc p).state with
  | writeInit _ => simp only [twoProcCOFProtocol, phaseRank]; omega
  | readInit _ => simp only [twoProcCOFProtocol, phaseRank]; omega
  | writeRound r _ => simp only [twoProcCOFProtocol, phaseRank]; omega
  | readRound r v =>
    rw [hst] at hact'
    simp only [twoProcCOFProtocol, registerObj] at hact' ⊢
    cases hm : c.mem (.round (!idx p)) with
    | none => simp only [hm, reduceCtorEq] at hact'
    | some rv =>
      rcases rv with ⟨r', v'⟩
      simp only [hm] at hact' ⊢
      split at hact'
      · simp only [reduceCtorEq] at hact'
      · rename_i hnotge
        simp only [hnotge, ↓reduceIte]
        split
        · simp only [phaseRank]; omega
        · rename_i hnotlt
          simp only [phaseRank]; omega

private theorem step_readRound_not_active (c : TwoProcCfg P) (p : P) (r : ℕ) (v : Bool)
    (hact : c.Active p) (hst : (c.proc p).state = .readRound r v)
    (hr : memRound c (!idx p) + 2 ≤ r) :
    ¬ ((twoProcCOFProtocol idx).step p c).Active p := by
  intro hact'
  rw [(twoProcCOFProtocol idx).step_of_active hact] at hact'
  simp only [Config.Active, Function.update_self, hst, twoProcCOFProtocol, registerObj] at hact'
  cases hm : c.mem (.round (!idx p)) with
  | none => simp only [hm, reduceCtorEq] at hact'
  | some rv =>
    rcases rv with ⟨r', v'⟩
    have hr'_eq : r' = memRound c (!idx p) := by simp only [memRound, hm]
    simp only [hm, hr'_eq, hr, ↓reduceIte, reduceCtorEq] at hact'

private theorem step_writeRound_state (c : TwoProcCfg P) (p : P) (r : ℕ) (v : Bool)
    (hact : c.Active p) (hst : (c.proc p).state = .writeRound r v) :
    (((twoProcCOFProtocol idx).step p c).proc p).state = .readRound r v := by
  rw [(twoProcCOFProtocol idx).step_of_active hact]
  simp only [Function.update_self, hst, twoProcCOFProtocol]

private theorem step_init_mem_eq {inp : P → Bool} {c : TwoProcCfg P} {x y : P}
    (hinv : TwoProcInv idx inp c)
    (hm : c.mem (.init (idx x)) = some (0, inp x)) :
    ((twoProcCOFProtocol idx).step y c).mem (.init (idx x)) = some (0, inp x) := by
  by_cases hact : c.Active y
  · rw [(twoProcCOFProtocol idx).step_of_active hact]
    cases hst : (c.proc y).state with
    | writeInit w =>
      rcases eq_or_ne y x with rfl | hne
      · have hw_eq := (hinv.writeInit_st y w hst).1
        simp only [twoProcCOFProtocol, registerObj, Function.update_self, hw_eq]
      · have hreg_ne : TwoProcReg.init (idx x) ≠ TwoProcReg.init (idx y) :=
          fun h => hne (idx.injective (TwoProcReg.init.inj h)).symm
        simp only [twoProcCOFProtocol, Function.update_of_ne hreg_ne]
        exact hm
    | readInit _ =>
      simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]
      exact hm
    | writeRound _ _ =>
      have hreg_ne : TwoProcReg.init (idx x) ≠ TwoProcReg.round (idx y) := fun h => by cases h
      simp only [twoProcCOFProtocol, Function.update_of_ne hreg_ne]
      exact hm
    | readRound _ _ =>
      simp only [twoProcCOFProtocol, registerObj, Function.update_eq_self]
      exact hm
  · rw [(twoProcCOFProtocol idx).step_of_not_active hact]
    exact hm

private theorem step_writeInit_proc_mem (c : TwoProcCfg P) (x : P) (v : Bool)
    (hp : c.proc x = { state := .writeInit v, decided := none }) :
    ((twoProcCOFProtocol idx).step x c).proc x = { state := .readInit v, decided := none } ∧
      ((twoProcCOFProtocol idx).step x c).mem (.init (idx x)) = some (0, v) := by
  have hact : c.Active x := by simp only [Config.Active, hp]
  rw [(twoProcCOFProtocol idx).step_of_active hact]
  simp only [Function.update_self, hp, twoProcCOFProtocol, registerObj, and_self]

private theorem step_readInit_decides (c : TwoProcCfg P) (x : P) (v : Bool)
    (hp : c.proc x = { state := .readInit v, decided := none })
    (hm : c.mem (.init (!idx x)) = some (0, v)) :
    (((twoProcCOFProtocol idx).step x c).proc x).decided = some v := by
  have hact : c.Active x := by simp only [Config.Active, hp]
  rw [(twoProcCOFProtocol idx).step_of_active hact]
  simp only [Function.update_self, hp, twoProcCOFProtocol, registerObj, hm,
    beq_self_eq_true, ↓reduceIte]

private theorem decides_of_partner_eventually_inactive (inp : P → Bool) (sched : ℕ → P) (p : P)
    (hinf : ∀ N : ℕ, ∃ k ≥ N, sched k = p)
    (hquiet : ∃ K : ℕ, ∀ k ≥ K, sched k = idx.symm (!idx p) →
      ¬ (execAt (twoProcCOFProtocol idx) ((twoProcCOFProtocol idx).initConfig inp) sched k).Active
        (idx.symm (!idx p))) :
    ∃ k : ℕ, ¬ (execAt (twoProcCOFProtocol idx)
      ((twoProcCOFProtocol idx).initConfig inp) sched k).Active p := by
  let π := twoProcCOFProtocol idx
  let cfg := execAt π (π.initConfig inp) sched
  by_contra hall
  push Not at hall
  obtain ⟨K, hK⟩ := hquiet
  -- Partner's round register never changes from `K` onwards.
  have hq_mem_const : ∀ k ≥ K,
      (cfg k).mem (.round (!idx p)) = (cfg K).mem (.round (!idx p)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ m hm ihm =>
      rw [← ihm]
      change (π.step (sched m) (cfg m)).mem (.round (!idx p)) = _
      rcases eq_or_eq_partner idx p (sched m) with hsp | hsq
      · rw [hsp]; exact step_round_partner_eq idx (cfg m) p (hall m)
      · rw [hsq, π.step_of_not_active (hK m hm hsq)]
  let Rq := memRound (cfg K) (!idx p)
  have hrank_strict : ∀ k ≥ K, sched k = p →
      phaseRank ((cfg k).proc p).state < phaseRank ((cfg (k + 1)).proc p).state := by
    intro k _ hsp
    have hact' : (π.step p (cfg k)).Active p := hsp ▸ hall (k + 1)
    change phaseRank ((cfg k).proc p).state < phaseRank ((π.step (sched k) (cfg k)).proc p).state
    rw [hsp]
    exact step_phaseRank_lt idx (cfg k) p (hall k) hact'
  have hrank_mono : ∀ k ≥ K,
      phaseRank ((cfg k).proc p).state ≤ phaseRank ((cfg (k + 1)).proc p).state := by
    intro k hk
    rcases eq_or_ne (sched k) p with hsp | hne
    · exact Nat.le_of_lt (hrank_strict k hk hsp)
    · change phaseRank ((cfg k).proc p).state ≤
        phaseRank ((π.step (sched k) (cfg k)).proc p).state
      rw [π.step_proc_of_ne (cfg k) hne.symm]
  have hrank_le : ∀ a b, K ≤ a → a ≤ b →
      phaseRank ((cfg a).proc p).state ≤ phaseRank ((cfg b).proc p).state := by
    intro a b hKa hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ihm => exact le_trans ihm (hrank_mono m (le_trans hKa hm))
  have hrank_unbounded : ∀ B : ℕ, ∃ k ≥ K, B ≤ phaseRank ((cfg k).proc p).state := by
    intro B
    induction B with
    | zero => exact ⟨K, le_rfl, Nat.zero_le _⟩
    | succ B ih =>
      obtain ⟨k₁, hk₁, hB⟩ := ih
      obtain ⟨k₂, hk₂, hsp⟩ := hinf k₁
      have h1 : B ≤ phaseRank ((cfg k₂).proc p).state :=
        le_trans hB (hrank_le k₁ k₂ hk₁ hk₂)
      have h2 := hrank_strict k₂ (le_trans hk₁ hk₂) hsp
      exact ⟨k₂ + 1, by omega, by omega⟩
  obtain ⟨k₁, hk₁, hge⟩ := hrank_unbounded (2 * (Rq + 2))
  obtain ⟨k₂, hk₂, hsp₂⟩ := hinf k₁
  have hge₂ : 2 * (Rq + 2) ≤ phaseRank ((cfg k₂).proc p).state :=
    le_trans hge (hrank_le k₁ k₂ hk₁ hk₂)
  have hdec_at_read : ∀ k ≥ K, sched k = p →
      ∀ r v, ((cfg k).proc p).state = .readRound r v → Rq + 2 ≤ r → False := by
    intro k hk hsp r v hst hr
    have hmr_eq : memRound (cfg k) (!idx p) = Rq := by
      simp only [memRound, Rq, hq_mem_const k hk]
    exact step_readRound_not_active idx (cfg k) p r v (hall k) hst (hmr_eq.symm ▸ hr)
      (hsp ▸ hall (k + 1))
  cases hst₂ : ((cfg k₂).proc p).state with
  | writeInit _ => simp only [hst₂, phaseRank] at hge₂; omega
  | readInit _ => simp only [hst₂, phaseRank] at hge₂; omega
  | readRound r v =>
    simp only [hst₂, phaseRank] at hge₂
    exact hdec_at_read k₂ (le_trans hk₁ hk₂) hsp₂ r v hst₂ (by omega)
  | writeRound r v =>
    simp only [hst₂, phaseRank] at hge₂
    have hst_next : ((cfg (k₂ + 1)).proc p).state = .readRound r v := by
      change ((π.step (sched k₂) (cfg k₂)).proc p).state = _
      rw [hsp₂]
      exact step_writeRound_state idx (cfg k₂) p r v (hall k₂) hst₂
    have hex_next : ∃ k ≥ k₂ + 1, sched k = p := hinf (k₂ + 1)
    let k₃ := @Nat.find (fun k => k ≥ k₂ + 1 ∧ sched k = p)
      (fun k => @instDecidableAnd _ _ (Nat.decLe (k₂ + 1) k) (inferInstance)) hex_next
    have hk₃_spec : k₃ ≥ k₂ + 1 ∧ sched k₃ = p :=
      @Nat.find_spec (fun k => k ≥ k₂ + 1 ∧ sched k = p)
        (fun k => @instDecidableAnd _ _ (Nat.decLe (k₂ + 1) k) (inferInstance)) hex_next
    have hst_k₃ : ((cfg k₃).proc p).state = .readRound r v := by
      have hstay : ∀ t, k₂ + 1 ≤ t → t ≤ k₃ → ((cfg t).proc p).state = .readRound r v := by
        intro t hlt hle
        induction t, hlt using Nat.le_induction with
        | base => exact hst_next
        | succ m hm ihm =>
          have hm_ne : sched m ≠ p := fun hsp =>
            @Nat.find_min (fun k => k ≥ k₂ + 1 ∧ sched k = p)
              (fun k => @instDecidableAnd _ _ (Nat.decLe (k₂ + 1) k) (inferInstance))
              hex_next m (by omega) ⟨hm, hsp⟩
          change ((π.step (sched m) (cfg m)).proc p).state = _
          rw [π.step_proc_of_ne (cfg m) hm_ne.symm]
          exact ihm (by omega)
      exact hstay k₃ hk₃_spec.1 le_rfl
    exact hdec_at_read k₃ (by omega) hk₃_spec.2 r v hst_k₃ (by omega)

/-- **Two-process COF consensus sufficiency (`main.tex`, Section 4.1, lines 700–704):**
`twoProcCOFProtocol idx` solves conflict-obstruction-free binary consensus for any two-process
system `idx : P ≃ Bool`. -/
theorem solvesCOFConsensus_twoProc :
    SolvesCOFConsensus (twoProcCOFProtocol idx) where
  agreement inp c hr v₁ v₂ h₁ h₂ := by
    have hinv := twoProcInv_reachable idx inp hr
    rcases h₁ with ⟨p₁, hp₁⟩
    rcases h₂ with ⟨p₂, hp₂⟩
    rcases hinv.decided_lock p₁ v₁ hp₁ with hall | ⟨p₀, r₀, hlock⟩
    · obtain ⟨u, hu⟩ := hinv.decided_val p₂ v₂ hp₂
      rw [← hu, hall u]
    · have hv₂ : v₂ = v₁ := by
        rcases eq_or_eq_partner idx p₀ p₂ with rfl | rfl
        · exact Option.some.inj (hp₂.symm.trans hlock.decided)
        · exact hlock.partner_decided v₂ hp₂
      exact hv₂.symm
  validity inp c v hr hv := by
    rcases hv with ⟨p, hp⟩
    exact (twoProcInv_reachable idx inp hr).decided_val p v hp
  cofTermination inp sched p hinf hcof := by
    let π := twoProcCOFProtocol idx
    let cfg := execAt π (π.initConfig inp) sched
    let q := idx.symm (!idx p)
    have hqp : q ≠ p := partner_ne idx p
    by_contra hall
    push Not at hall
    have hq_inf : ∀ N : ℕ, ∃ k ≥ N, sched k = q ∧ (cfg k).Active q := by
      intro N
      by_contra hnone
      push Not at hnone
      exact absurd (decides_of_partner_eventually_inactive idx inp sched p hinf ⟨N, hnone⟩)
        (by push Not; exact hall)
    obtain ⟨K, hK⟩ := hcof
    obtain ⟨kK, hkK, hsqK, hactK⟩ := hq_inf K
    have hinp_eq : inp q = inp p := hsqK ▸ hK kK hkK (hsqK.symm ▸ hactK)
    have hfirst_two : ∀ x : P, (∀ N, ∃ k ≥ N, sched k = x) →
        ∃ k₁ k₂, k₁ < k₂ ∧ sched k₁ = x ∧ sched k₂ = x ∧
          (∀ k > k₁, (cfg k).mem (.init (idx x)) = some (0, inp x)) ∧
          (cfg k₂).proc x = { state := .readInit (inp x), decided := none } := by
      intro x hx_inf
      have hex₁ : ∃ k, sched k = x := by
        obtain ⟨k, _, hk⟩ := hx_inf 0; exact ⟨k, hk⟩
      let k₁ := @Nat.find (fun k => sched k = x) (fun k => inferInstance) hex₁
      have hk₁ : sched k₁ = x :=
        @Nat.find_spec (fun k => sched k = x) (fun k => inferInstance) hex₁
      have hpre₁ : ∀ t ≤ k₁,
          (cfg t).proc x = { state := .writeInit (inp x), decided := none } := by
        intro t ht
        induction t with
        | zero => rfl
        | succ m ihm =>
          have hne : sched m ≠ x :=
            @Nat.find_min (fun k => sched k = x) (fun k => inferInstance) hex₁ m (by omega)
          change (π.step (sched m) (cfg m)).proc x = _
          rw [π.step_proc_of_ne (cfg m) hne.symm]
          exact ihm (by omega)
      have ⟨hproc_succ₁, hmem_succ₁⟩ :
          (cfg (k₁ + 1)).proc x = { state := .readInit (inp x), decided := none } ∧
            (cfg (k₁ + 1)).mem (.init (idx x)) = some (0, inp x) := by
        change (π.step (sched k₁) (cfg k₁)).proc x = _ ∧
          (π.step (sched k₁) (cfg k₁)).mem (.init (idx x)) = _
        rw [hk₁]
        exact step_writeInit_proc_mem idx (cfg k₁) x (inp x) (hpre₁ k₁ le_rfl)
      have hmem_after : ∀ k > k₁, (cfg k).mem (.init (idx x)) = some (0, inp x) := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hmem_succ₁
        | succ m hm ihm =>
          change (π.step (sched m) (cfg m)).mem (.init (idx x)) = _
          exact step_init_mem_eq idx (twoProcInv_reachable idx inp (canReach_execAt π _ sched m))
            ihm
      have hex₂ : ∃ k, k ≥ k₁ + 1 ∧ sched k = x := hx_inf (k₁ + 1)
      let k₂ := @Nat.find (fun k => k ≥ k₁ + 1 ∧ sched k = x)
        (fun k => @instDecidableAnd _ _ (Nat.decLe (k₁ + 1) k) (inferInstance)) hex₂
      have hk₂_spec : k₂ ≥ k₁ + 1 ∧ sched k₂ = x :=
        @Nat.find_spec (fun k => k ≥ k₁ + 1 ∧ sched k = x)
          (fun k => @instDecidableAnd _ _ (Nat.decLe (k₁ + 1) k) (inferInstance)) hex₂
      have hproc_k₂ : (cfg k₂).proc x = { state := .readInit (inp x), decided := none } := by
        have hstay : ∀ t, k₁ + 1 ≤ t → t ≤ k₂ →
            (cfg t).proc x = { state := .readInit (inp x), decided := none } := by
          intro t hlt hle
          induction t, hlt using Nat.le_induction with
          | base => exact hproc_succ₁
          | succ m hm ihm =>
            have hne : sched m ≠ x := fun hmx =>
              @Nat.find_min (fun k => k ≥ k₁ + 1 ∧ sched k = x)
                (fun k => @instDecidableAnd _ _ (Nat.decLe (k₁ + 1) k) (inferInstance))
                hex₂ m (by omega) ⟨hm, hmx⟩
            change (π.step (sched m) (cfg m)).proc x = _
            rw [π.step_proc_of_ne (cfg m) hne.symm]
            exact ihm (by omega)
        exact hstay k₂ hk₂_spec.1 le_rfl
      exact ⟨k₁, k₂, by omega, hk₁, hk₂_spec.2, hmem_after, hproc_k₂⟩
    obtain ⟨kp₁, kp₂, hkp_lt, hskp₁, hskp₂, hmem_p, hproc_p₂⟩ := hfirst_two p hinf
    obtain ⟨kq₁, kq₂, hkq_lt, hskq₁, hskq₂, hmem_q, hproc_q₂⟩ :=
      hfirst_two q (fun N => let ⟨k, hk, hsq, _⟩ := hq_inf N; ⟨k, hk, hsq⟩)
    have hne_first : kp₁ ≠ kq₁ := fun h => hqp (hskq₁.symm.trans (h ▸ hskp₁))
    rcases lt_or_gt_of_ne hne_first with hlt | hgt
    · have hq_dec : ((cfg (kq₂ + 1)).proc q).decided = some (inp q) := by
        change ((π.step (sched kq₂) (cfg kq₂)).proc q).decided = _
        rw [hskq₂]
        have hnot_idx_q : (!idx q) = idx p := by
          simp only [q, Equiv.apply_symm_apply, Bool.not_not]
        exact step_readInit_decides idx (cfg kq₂) q (inp q) hproc_q₂
          (by rw [hnot_idx_q, hinp_eq]; exact hmem_p kq₂ (by omega))
      obtain ⟨k', hk', _, hact'⟩ := hq_inf (kq₂ + 1)
      have hreach_from : π.lts.CanReach (cfg (kq₂ + 1)) (cfg k') := by
        have hk'_eq : k' = (kq₂ + 1) + (k' - (kq₂ + 1)) := by omega
        rw [hk'_eq]
        change π.lts.CanReach (cfg (kq₂ + 1))
          (execAt π (π.initConfig inp) sched ((kq₂ + 1) + (k' - (kq₂ + 1))))
        rw [execAt_add]
        exact canReach_execAt π _ _ _
      exact not_active_of_decided (π.procDecided_stable hq_dec hreach_from) hact'
    · have hp_dec : ((cfg (kp₂ + 1)).proc p).decided = some (inp p) := by
        change ((π.step (sched kp₂) (cfg kp₂)).proc p).decided = _
        rw [hskp₂]
        have hidx_q : idx q = !idx p := by simp only [q, Equiv.apply_symm_apply]
        exact step_readInit_decides idx (cfg kp₂) p (inp p) hproc_p₂
          (by rw [← hidx_q, ← hinp_eq]; exact hmem_q kp₂ (by omega))
      exact not_active_of_decided hp_dec (hall (kp₂ + 1))

end TwoProcProofs

/-! ### Concrete `Fin 2` witness and sharp threshold characterization -/

/-- Canonical equivalence `Fin 2 ≃ Bool` mapping `0 ↦ false` and `1 ↦ true`. -/
@[expose]
def fin2EquivBool : Fin 2 ≃ Bool where
  toFun
    | ⟨0, _⟩ => false
    | ⟨1, _⟩ => true
  invFun
    | false => 0
    | true => 1
  left_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  right_inv b := by cases b <;> rfl

/-- **Concrete non-vacuity witness (`Fin 2`):** `twoProcCOFProtocol fin2EquivBool` solves
conflict-obstruction-free binary consensus on two processes using atomic read/write registers. -/
theorem solvesCOFConsensus_fin2 :
    SolvesCOFConsensus (twoProcCOFProtocol fin2EquivBool) :=
  solvesCOFConsensus_twoProc fin2EquivBool

/-- **Sharp threshold characterization (`main.tex`, Section 4.1 & Theorem 6):**
conflict-obstruction-free binary consensus (`SolvesCOFConsensus`) is solvable from atomic
multi-reader multi-writer read/write registers if and only if `Fintype.card P ≤ 2`
(solvable for `|P| ≤ 1` via `oneProcProtocol`, for `|P| = 2` via `twoProcCOFProtocol`, and
impossible for `3 ≤ |P|` by Theorem 6, `no_cof_consensus_protocol_of_card`). -/
theorem exists_cof_consensus_protocol_iff {P : Type*} [Fintype P] [DecidableEq P] :
    (∃ (I : Type) (_ : DecidableEq I) (Val : I → Type) (init : ∀ i, Val i) (S : Type)
      (π : Protocol P (fun i => registerObj (init i)) S Bool),
      SolvesCOFConsensus π) ↔ Fintype.card P ≤ 2 := by
  refine ⟨fun ⟨_, _, _, _, _, π, hcons⟩ => not_lt.mp fun hgt =>
      no_cof_consensus_protocol_of_card π hgt hcons, fun hle => ?_⟩
  by_cases h1 : Fintype.card P ≤ 1
  · exact ⟨Unit, inferInstance, fun _ => Unit, fun _ => (), Bool,
      oneProcProtocol (fun _ => registerObj ()) () RegOp.read,
      solvesCOFConsensus_of_waitFree
        (solvesWaitFreeConsensus_one (fun _ => registerObj ()) () RegOp.read h1)⟩
  · have h2 : Fintype.card P = 2 := by omega
    have hcard_eq : Fintype.card P = Fintype.card Bool := by simp only [Fintype.card_bool, h2]
    let idx : P ≃ Bool := Fintype.equivOfCardEq hcard_eq
    exact ⟨TwoProcReg, inferInstance, fun _ => Option (ℕ × Bool), fun _ => none, TwoProcState,
      twoProcCOFProtocol idx, solvesCOFConsensus_twoProc idx⟩

end Papers.arxiv_2602_04013

end
