module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Borrill, "Circumventing the FLP
   Impossibility Result with Open Atomic Ethernet", arXiv:2602.20444,
   https://arxiv.org/abs/2602.20444. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Distributed.SharedMemory.Hierarchy
public import CslibFrontier.Computability.Distributed.SharedMemory.Universal
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Memory-to-Memory Swap Consensus Hierarchy and Universality (`arXiv:2602.20444`, §4.2 & §5)

This module formalizes the Herlihy consensus-hierarchy claim in Paul Borrill's
*"Circumventing the FLP Impossibility Result with Open Atomic Ethernet"* (`arXiv:2602.20444`,
§4.2 `main.tex:343` and §5 `main.tex:393`):

> *"Memory-to-memory swap, by contrast, has infinite consensus number. It is a universal primitive:
> it can implement any concurrent object for any number of processes."*

Building directly on `Cslib.Distributed.SharedMemory`'s canonical `ObjSpec`, `Protocol`,
`SolvesWaitFreeConsensus`, `IsCommutingOrOverwriting`, and `universalInvoke` carriers, we prove:

* `memSwapBankObj_not_commuting_or_overwriting`: atomic two-location `memSwap` on `≥ 3` locations
  and `≥ 3` values neither commutes nor overwrites.
* `solvesWaitFreeConsensus_memSwap`: Herlihy's explicit wait-free `n`-process consensus protocol
  using atomic two-location memory-to-memory swap solves wait-free consensus for **every** finite
  process type `P` (`e : P ≃ Fin n`) and **every** value type `V` (consensus number `∞`).
* `memSwap_consensus_number_infinite`: for every `n : ℕ`, wait-free binary consensus among `Fin n`
  processes is solvable on `memSwapBankObj` (contrasting with read/write registers at `n ≤ 1` and
  single-location `swapObj` failing for `n ≥ 3`).
* `not_isCommutingOrOverwriting_memSwapBankObj_fin`: for `3 ≤ n`, `memSwapBankObj` breaks
  `Cslib.Distributed.SharedMemory.IsCommutingOrOverwriting`.
* `memSwap_drives_universal_construction`: combining `memSwapConsensusProtocol` with
  `Cslib.Distributed.SharedMemory.universalInvoke_linearizable_of_validSlotSchedule` yields a
  linearizable universal construction for any deterministic sequential object `SeqSpec`.
* `memSwap_separation_witness_fin3`: unconditional non-degenerate witness on `P = Fin 3` and
  `V = Bool`.

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_20444

open Cslib.Distributed.SharedMemory

/-! ### Memory-to-Memory Swap Shared Object (`ObjSpec`) -/

/-- Operations supported by a shared memory bank with atomic two-location memory-to-memory swap
([Herlihy 1991], §5.2; `arXiv:2602.20444`, §4.2 `main.tex:343`): reading a location, writing a
location, or atomically swapping the contents of two locations `l₁` and `l₂`. -/
inductive MemSwapOp (Loc Val : Type*) where
  /-- Read the current value stored at location `l`. -/
  | read (l : Loc)
  /-- Overwrite location `l` with value `v`. -/
  | write (l : Loc) (v : Val)
  /-- Atomically exchange the values stored at locations `l₁` and `l₂`. -/
  | memSwap (l₁ l₂ : Loc)
  deriving @[expose] DecidableEq

/-- Specification of an atomic shared memory bank `Loc → Val` supporting `read`, `write`, and
two-location `memSwap`, initialized to `init`. -/
@[expose]
def memSwapBankObj {Loc Val : Type*} [DecidableEq Loc] (init : Loc → Val) :
    ObjSpec (MemSwapOp Loc Val) (Option Val) (Loc → Val) where
  init := init
  step
    | .read l, s => (s, some (s l))
    | .write l v, s => (Function.update s l v, none)
    | .memSwap l₁ l₂, s =>
        (Function.update (Function.update s l₁ (s l₂)) l₂ (s l₁), none)

/-- Direct non-commutativity and non-overwriting of two-location `memSwap`: on any three distinct
locations `l₀, l₁, l₂` and three distinct values `a, b, c`, swapping `(l₀, l₁)` and `(l₀, l₂)`
neither commute nor overwrite one another. -/
theorem memSwapBankObj_not_commuting_or_overwriting {Loc Val : Type*} [DecidableEq Loc]
    (init : Loc → Val) {l₀ l₁ l₂ : Loc} (h01 : l₀ ≠ l₁) (h02 : l₀ ≠ l₂) (h12 : l₁ ≠ l₂)
    {a b c : Val} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let obj := memSwapBankObj init
    let op₁ := MemSwapOp.memSwap l₀ l₁
    let op₂ := MemSwapOp.memSwap l₀ l₂
    ∃ s : Loc → Val,
      (obj.step op₂ (obj.step op₁ s).1).1 ≠ (obj.step op₁ (obj.step op₂ s).1).1 ∧
      (obj.step op₂ (obj.step op₁ s).1).1 ≠ (obj.step op₂ s).1 ∧
      (obj.step op₁ (obj.step op₂ s).1).1 ≠ (obj.step op₁ s).1 := by
  let s : Loc → Val := fun l ↦ if l = l₀ then a else if l = l₁ then b else c
  have hs0 : s l₀ = a := by simp [s]
  have hs1 : s l₁ = b := by simp [s, h01.symm]
  have hs2 : s l₂ = c := by simp [s, h02.symm, h12.symm]
  refine ⟨s, ?_, ?_, ?_⟩
  · intro hcomm
    have hval := congrFun hcomm l₀
    simp only [memSwapBankObj, Function.update_apply, h02, h01, h12, h01.symm, h02.symm,
      h12.symm, ↓reduceIte, hs0, hs1, hs2] at hval
    exact hbc.symm hval
  · intro hover₂
    have hval := congrFun hover₂ l₁
    simp only [memSwapBankObj, Function.update_apply, h01, h12, h01.symm, h02.symm,
      h12.symm, ↓reduceIte, hs0, hs1, hs2] at hval
    exact hab hval
  · intro hover₁
    have hval := congrFun hover₁ l₂
    simp only [memSwapBankObj, Function.update_apply, h02, h12, h01.symm, h02.symm,
      h12.symm, ↓reduceIte, hs0, hs1, hs2] at hval
    exact hac hval

/-! ### Herlihy's Wait-Free `n`-Process Consensus Protocol Using Memory-to-Memory Swap -/

/-- Address space of Herlihy's memory-to-memory swap consensus protocol over process set `P`:
one shared `token` cell, one per-process `flag p` cell, and one per-process proposal cell
`prop p`. -/
inductive MemSwapLoc (P : Type*) where
  /-- Unique shared token cell initialized to `.flag true`. -/
  | token
  /-- Per-process winner-flag cell initialized to `.flag false`. -/
  | flag (p : P)
  /-- Per-process proposal cell initialized to `.prop none`. -/
  | prop (p : P)
  deriving @[expose] DecidableEq

/-- Cell values stored in the memory-to-memory swap bank for consensus over value type `V`. -/
inductive MemSwapVal (V : Type*) where
  /-- Boolean flag value stored in `token` and `flag p` cells. -/
  | flag (b : Bool)
  /-- Optional proposed value stored in `prop p` cells. -/
  | prop (v : Option V)

/-- Initial memory bank configuration: `token` holds `.flag true`, every `flag p` holds
`.flag false`, and every `prop p` holds `.prop none`. -/
@[expose]
def memSwapInit (P V : Type*) : MemSwapLoc P → MemSwapVal V
  | .token => .flag true
  | .flag _ => .flag false
  | .prop _ => .prop none

/-- Local program-counter state of a process executing Herlihy's memory-to-memory swap consensus
protocol over process set `P` and value type `V`. -/
inductive MemSwapState (P V : Type*) where
  /-- Phase 0: write own input `input` to `prop p`. -/
  | writeProp (input : V)
  /-- Phase 1: atomically execute `memSwap token (flag p)`. -/
  | doSwap (input : V)
  /-- Phase 2: scan `flag (e.symm 0), …, flag (e.symm (n - 1))` starting at `idx`. -/
  | scan (input : V) (idx : ℕ)
  /-- Phase 3: read `prop winner` and decide the unique winner's proposal. -/
  | readWinner (input : V) (winner : P)
  /-- Terminal state reached after deciding. -/
  | done (input : V)

/-- Extract the input value carried by a `MemSwapState`. -/
@[expose]
def MemSwapState.inputVal {P V : Type*} : MemSwapState P V → V
  | .writeProp v => v
  | .doSwap v => v
  | .scan v _ => v
  | .readWinner v _ => v
  | .done v => v

/-- Predicate indicating that a process has not yet executed its atomic `memSwap` step. -/
def MemSwapState.BeforeSwap {P V : Type*} : MemSwapState P V → Prop
  | .writeProp _ => True
  | .doSwap _ => True
  | .scan _ _ => False
  | .readWinner _ _ => False
  | .done _ => False

/-- Predicate indicating that a process is still in Phase 0 (`writeProp`). -/
def MemSwapState.IsWriteProp {P V : Type*} : MemSwapState P V → Prop
  | .writeProp _ => True
  | _ => False

/-- Predicate indicating that a process has entered the terminal `done` phase. -/
def MemSwapState.IsDone {P V : Type*} : MemSwapState P V → Prop
  | .done _ => True
  | _ => False

/-- **Herlihy's wait-free `n`-process memory-to-memory swap consensus protocol** ([Herlihy 1991],
§5.2, Fig. 12; `arXiv:2602.20444`, §4.2 `main.tex:343`): parameterized by an enumeration
`e : P ≃ Fin n`, each process `p` writes its proposal to `prop p`, executes `memSwap token
(flag p)` so that the unique first process to swap transfers the single `.flag true` token into
its own `flag`, scans the flags in order `e.symm 0, …, e.symm (n - 1)` to locate the unique
winner `w`, and reads `prop w` to decide `inp w`. -/
@[expose]
def memSwapConsensusProtocol {P V : Type*} [DecidableEq P] {n : ℕ} (e : P ≃ Fin n) :
    Cslib.Distributed.SharedMemory.Protocol P
      (fun _ : Unit ↦ memSwapBankObj (memSwapInit P V)) (MemSwapState P V) V where
  init _ v := .writeProp v
  target _ _ := ()
  op p s :=
    match s with
    | .writeProp v => .write (.prop p) (.prop (some v))
    | .doSwap _ => .memSwap .token (.flag p)
    | .scan _ idx =>
        if h : idx < n then .read (.flag (e.symm ⟨idx, h⟩)) else .read .token
    | .readWinner _ w => .read (.prop w)
    | .done _ => .read .token
  next _ s resp :=
    match s with
    | .writeProp v => .doSwap v
    | .doSwap v => .scan v 0
    | .scan v idx =>
        if h : idx < n then
          match resp with
          | some (.flag true) => .readWinner v (e.symm ⟨idx, h⟩)
          | _ => .scan v (idx + 1)
        else .done v
    | .readWinner v _ => .done v
    | .done v => .done v
  decideVal _ s resp :=
    match s with
    | .writeProp _ => none
    | .doSwap _ => none
    | .scan v idx => if idx < n then none else some v
    | .readWinner v _ =>
        match resp with
        | some (.prop (some w)) => some w
        | _ => some v
    | .done v => some v

private def procRank {P V : Type*} (n : ℕ) (ps : ProcState (MemSwapState P V) V) : ℕ :=
  match ps.decided with
  | some _ => 0
  | none =>
      match ps.state with
      | .writeProp _ => n + 4
      | .doSwap _ => n + 3
      | .scan _ idx => (n - idx) + 2
      | .readWinner _ _ => 2
      | .done _ => 1

private theorem procRank_step_lt {P V : Type*} [DecidableEq P] {n : ℕ} (e : P ≃ Fin n)
    {c : Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V}
    {p : P} (hact : c.Active p) :
    procRank n (((memSwapConsensusProtocol (V := V) e).step p c).proc p) <
      procRank n (c.proc p) := by
  let π := memSwapConsensusProtocol (V := V) e
  have hdec : (c.proc p).decided = none := hact
  rw [π.step_of_active hact]
  simp only [Function.update_self]
  cases hst : (c.proc p).state with
  | writeProp v =>
    simp [procRank, π, memSwapConsensusProtocol, hdec, hst]
  | doSwap v =>
    simp [procRank, π, memSwapConsensusProtocol, hdec, hst]
  | scan v idx =>
    by_cases hlt : idx < n
    · simp only [procRank, π, memSwapConsensusProtocol, hdec, hst, hlt, ↓reduceDIte, ↓reduceIte,
        memSwapBankObj]
      cases c.mem () (.flag (e.symm ⟨idx, hlt⟩)) with
      | flag b =>
        cases b <;> dsimp only <;> omega
      | prop u =>
        dsimp only; omega
    · simp [procRank, π, memSwapConsensusProtocol, hdec, hst, hlt]
  | readWinner v w =>
    simp only [procRank, π, memSwapConsensusProtocol, hdec, hst, memSwapBankObj]
    cases c.mem () (.prop w) with
    | flag b => simp
    | prop u => cases u <;> simp
  | done v =>
    simp [procRank, π, memSwapConsensusProtocol, hdec, hst]

private theorem waitFree_memSwapConsensusProtocol {P V : Type*} [DecidableEq P]
    {n : ℕ} (e : P ≃ Fin n) :
    (memSwapConsensusProtocol (V := V) e).WaitFree := by
  let _ : Fintype P := Fintype.ofEquiv (Fin n) e.symm
  let π := memSwapConsensusProtocol (V := V) e
  let totalRank :
      Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V → ℕ :=
    fun c ↦ ∑ q : P, procRank n (c.proc q)
  refine Protocol.WaitFree.of_wellFounded
    (Subrelation.wf ?_ (InvImage.wf totalRank wellFounded_lt))
  rintro c' c ⟨p, hact, rfl⟩
  simp only [InvImage, totalRank]
  refine Finset.sum_lt_sum (fun q _ ↦ ?_) ⟨p, Finset.mem_univ p, procRank_step_lt e hact⟩
  rcases eq_or_ne q p with rfl | hqp
  · exact le_of_lt (procRank_step_lt e hact)
  · rw [π.step_proc_of_ne c hqp]

/-- Reachability invariant for `memSwapConsensusProtocol`. -/
private structure MemSwapInv {P V : Type*} {n : ℕ} (e : P ≃ Fin n) (inp : P → V)
    (c : Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V) : Prop where
  proc_input : ∀ p, (c.proc p).state.inputVal = inp p
  done_imp_decided : ∀ p, (c.proc p).state.IsDone → (c.proc p).decided.isSome = true
  prop_written : ∀ p, ¬ (c.proc p).state.IsWriteProp → c.mem () (.prop p) = .prop (some (inp p))
  token_phase :
    (c.mem () .token = .flag true ∧
      (∀ p, c.mem () (.flag p) = .flag false) ∧
      ∀ p, (c.proc p).state.BeforeSwap ∧ (c.proc p).decided = none) ∨
    (∃ w : P,
      c.mem () .token = .flag false ∧
      c.mem () (.flag w) = .flag true ∧
      (∀ p, p ≠ w → c.mem () (.flag p) = .flag false) ∧
      ¬ (c.proc w).state.BeforeSwap ∧
      c.mem () (.prop w) = .prop (some (inp w)) ∧
      (∀ p v, (c.proc p).decided = some v → v = inp w) ∧
      (∀ p w', (c.proc p).state = .readWinner (inp p) w' → w' = w) ∧
      (∀ p idx, (c.proc p).state = .scan (inp p) idx → idx ≤ (e w).val))

private theorem memSwapInv_init {P V : Type*} [DecidableEq P] {n : ℕ} (e : P ≃ Fin n)
    (inp : P → V) :
    MemSwapInv e inp ((memSwapConsensusProtocol (V := V) e).initConfig inp) := by
  refine ⟨fun _ ↦ rfl, fun _ hdone ↦ False.elim hdone, fun _ hnw ↦ False.elim (hnw trivial), ?_⟩
  exact Or.inl ⟨rfl, fun _ ↦ rfl, fun _ ↦ ⟨trivial, rfl⟩⟩

private theorem memSwapInv_step {P V : Type*} [DecidableEq P] {n : ℕ} (e : P ≃ Fin n)
    (inp : P → V)
    {c : Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V}
    {q : P} (hinv : MemSwapInv e inp c) (hact : c.Active q) :
    MemSwapInv e inp ((memSwapConsensusProtocol (V := V) e).step q c) := by
  let π := memSwapConsensusProtocol (V := V) e
  have hq_inp : (c.proc q).state.inputVal = inp q := hinv.proc_input q
  have hdec_q : (c.proc q).decided = none := hact
  rw [π.step_of_active hact]
  cases hst : (c.proc q).state with
  | writeProp v =>
    have hv : v = inp q := by simpa [hst, MemSwapState.inputVal] using hq_inp
    subst hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, MemSwapState.inputVal]
      · simpa [Function.update_of_ne hpq] using hinv.proc_input p
    · intro p hdone
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, MemSwapState.IsDone] at hdone
      · simpa [Function.update_of_ne hpq] using
          hinv.done_imp_decided p (by simpa [Function.update_of_ne hpq] using hdone)
    · intro p hnw
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, memSwapBankObj]
      · have hnw' : ¬ (c.proc p).state.IsWriteProp := by
          simpa [Function.update_of_ne hpq] using hnw
        have hne : MemSwapLoc.prop p ≠ MemSwapLoc.prop q := fun h ↦ hpq (MemSwapLoc.prop.inj h)
        simp only [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_self,
          Function.update_of_ne hne]
        exact hinv.prop_written p hnw'
    · rcases hinv.token_phase with ⟨htok, hflags, hbefore⟩ |
        ⟨w, htok, hfw, hfo, hwnb, hpw, hdecs, hrw, hsc⟩
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, htok]
        · intro p
          simp [π, memSwapConsensusProtocol, memSwapBankObj, hflags p]
        · intro p
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, MemSwapState.BeforeSwap]
          · simpa [Function.update_of_ne hpq] using hbefore p
      · refine Or.inr ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, htok]
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hfw]
        · intro p hpw'
          simp [π, memSwapConsensusProtocol, memSwapBankObj, hfo p hpw']
        · rcases eq_or_ne w q with rfl | hwq
          · exact False.elim (hwnb (by simp [hst, MemSwapState.BeforeSwap]))
          · simpa [Function.update_of_ne hwq] using hwnb
        · rcases eq_or_ne w q with rfl | hwq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj]
          · have hne : MemSwapLoc.prop w ≠ MemSwapLoc.prop q :=
              fun h ↦ hwq (MemSwapLoc.prop.inj h)
            simp [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_of_ne hne, hpw]
        · intro p u hpu
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hpu
          · exact hdecs p u (by simpa [Function.update_of_ne hpq] using hpu)
        · intro p w' hprw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hprw
          · exact hrw p w' (by simpa [Function.update_of_ne hpq] using hprw)
        · intro p idx hpsc
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hpsc
          · exact hsc p idx (by simpa [Function.update_of_ne hpq] using hpsc)
  | doSwap v =>
    have hv : v = inp q := by simpa [hst, MemSwapState.inputVal] using hq_inp
    subst hv
    have hprop_q : c.mem () (.prop q) = .prop (some (inp q)) :=
      hinv.prop_written q (by simp [hst, MemSwapState.IsWriteProp])
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, MemSwapState.inputVal]
      · simpa [Function.update_of_ne hpq] using hinv.proc_input p
    · intro p hdone
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, MemSwapState.IsDone] at hdone
      · simpa [Function.update_of_ne hpq] using
          hinv.done_imp_decided p (by simpa [Function.update_of_ne hpq] using hdone)
    · intro p hnw
      rcases eq_or_ne p q with rfl | hpq
      · simp [π, memSwapConsensusProtocol, memSwapBankObj, hprop_q]
      · have hnw' : ¬ (c.proc p).state.IsWriteProp := by
          simpa [Function.update_of_ne hpq] using hnw
        simp [π, memSwapConsensusProtocol, memSwapBankObj, hinv.prop_written p hnw']
    · rcases hinv.token_phase with ⟨htok, hflags, hbefore⟩ |
        ⟨w, htok, hfw, hfo, hwnb, hpw, hdecs, hrw, hsc⟩
      · refine Or.inr ⟨q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hflags q]
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, htok]
        · intro p hpq
          have hne : MemSwapLoc.flag p ≠ MemSwapLoc.flag q := fun h ↦ hpq (MemSwapLoc.flag.inj h)
          simp [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_of_ne hne, hflags p]
        · simp [π, memSwapConsensusProtocol, MemSwapState.BeforeSwap]
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hprop_q]
        · intro p u hpu
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hpu
          · have hpu' : (c.proc p).decided = some u := by
              simpa [Function.update_of_ne hpq] using hpu
            rw [(hbefore p).2] at hpu'
            exact nomatch hpu'
        · intro p w' hprw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hprw
          · have hprw' : (c.proc p).state = .readWinner (inp p) w' := by
              simpa [Function.update_of_ne hpq] using hprw
            have hbp := (hbefore p).1
            rw [hprw'] at hbp
            exact False.elim hbp
        · intro p idx hpsc
          rcases eq_or_ne p q with rfl | hpq
          · simp only [π, memSwapConsensusProtocol, Function.update_self,
              MemSwapState.scan.injEq] at hpsc
            omega
          · have hpsc' : (c.proc p).state = .scan (inp p) idx := by
              simpa [Function.update_of_ne hpq] using hpsc
            have hbp := (hbefore p).1
            rw [hpsc'] at hbp
            exact False.elim hbp
      · have hqw : q ≠ w := by
          rintro rfl
          exact hwnb (by simp [hst, MemSwapState.BeforeSwap])
        have hfq : c.mem () (.flag q) = .flag false := hfo q hqw
        refine Or.inr ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hfq]
        · have hne : MemSwapLoc.flag w ≠ MemSwapLoc.flag q :=
            fun h ↦ hqw.symm (MemSwapLoc.flag.inj h)
          simp [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_of_ne hne, hfw]
        · intro p hpw'
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, htok]
          · have hne : MemSwapLoc.flag p ≠ MemSwapLoc.flag q :=
              fun h ↦ hpq (MemSwapLoc.flag.inj h)
            simp [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_of_ne hne,
              hfo p hpw']
        · simpa [Function.update_of_ne hqw.symm] using hwnb
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hpw]
        · intro p u hpu
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hpu
          · exact hdecs p u (by simpa [Function.update_of_ne hpq] using hpu)
        · intro p w' hprw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hprw
          · exact hrw p w' (by simpa [Function.update_of_ne hpq] using hprw)
        · intro p idx hpsc
          rcases eq_or_ne p q with rfl | hpq
          · simp only [π, memSwapConsensusProtocol, Function.update_self,
              MemSwapState.scan.injEq] at hpsc
            omega
          · exact hsc p idx (by simpa [Function.update_of_ne hpq] using hpsc)
  | scan v idx =>
    have hv : v = inp q := by simpa [hst, MemSwapState.inputVal] using hq_inp
    subst hv
    rcases hinv.token_phase with ⟨_, _, hbefore⟩ |
      ⟨w, htok, hfw, hfo, hwnb, hpw, hdecs, hrw, hsc⟩
    · have hbq := (hbefore q).1
      rw [hst] at hbq
      exact False.elim hbq
    · have hidx_le : idx ≤ (e w).val := hsc q idx hst
      have hlt : idx < n := lt_of_le_of_lt hidx_le (e w).isLt
      have hprop_q : c.mem () (.prop q) = .prop (some (inp q)) :=
        hinv.prop_written q (by simp [hst, MemSwapState.IsWriteProp])
      by_cases hfound : e.symm ⟨idx, hlt⟩ = w
      · have hflag_eq : c.mem () (.flag (e.symm ⟨idx, hlt⟩)) = .flag true := by
          rw [hfound, hfw]
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
              MemSwapState.inputVal]
          · simpa [Function.update_of_ne hpq] using hinv.proc_input p
        · intro p hdone
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
              MemSwapState.IsDone] at hdone
          · simpa [Function.update_of_ne hpq] using
              hinv.done_imp_decided p (by simpa [Function.update_of_ne hpq] using hdone)
        · intro p hnw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hprop_q]
          · have hnw' : ¬ (c.proc p).state.IsWriteProp := by
              simpa [Function.update_of_ne hpq] using hnw
            simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hinv.prop_written p hnw']
        · refine Or.inr ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, htok]
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hfw]
          · intro p hpw'
            simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hfo p hpw']
          · rcases eq_or_ne w q with rfl | hwq
            · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
                MemSwapState.BeforeSwap]
            · simpa [Function.update_of_ne hwq] using hwnb
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hpw]
          · intro p u hpu
            rcases eq_or_ne p q with rfl | hpq
            · simp [π, memSwapConsensusProtocol, hlt] at hpu
            · exact hdecs p u (by simpa [Function.update_of_ne hpq] using hpu)
          · intro p w' hprw
            rcases eq_or_ne p q with rfl | hpq
            · simp only [π, memSwapConsensusProtocol, memSwapBankObj, hlt, ↓reduceDIte,
                Function.update_self, hflag_eq, MemSwapState.readWinner.injEq] at hprw
              exact hprw.2.symm.trans hfound
            · exact hrw p w' (by simpa [Function.update_of_ne hpq] using hprw)
          · intro p idx' hpsc
            rcases eq_or_ne p q with rfl | hpq
            · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq] at hpsc
            · exact hsc p idx' (by simpa [Function.update_of_ne hpq] using hpsc)
      · have hflag_eq : c.mem () (.flag (e.symm ⟨idx, hlt⟩)) = .flag false := hfo _ hfound
        have hidx_lt : idx < (e w).val := by
          have hne : idx ≠ (e w).val := by
            intro heq
            apply hfound
            have hfin : (⟨idx, hlt⟩ : Fin n) = e w := Fin.ext heq
            rw [hfin, Equiv.symm_apply_apply]
          omega
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro p
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
              MemSwapState.inputVal]
          · simpa [Function.update_of_ne hpq] using hinv.proc_input p
        · intro p hdone
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
              MemSwapState.IsDone] at hdone
          · simpa [Function.update_of_ne hpq] using
              hinv.done_imp_decided p (by simpa [Function.update_of_ne hpq] using hdone)
        · intro p hnw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hprop_q]
          · have hnw' : ¬ (c.proc p).state.IsWriteProp := by
              simpa [Function.update_of_ne hpq] using hnw
            simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hinv.prop_written p hnw']
        · refine Or.inr ⟨w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, htok]
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hfw]
          · intro p hpw'
            simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hfo p hpw']
          · rcases eq_or_ne w q with rfl | hwq
            · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq,
                MemSwapState.BeforeSwap]
            · simpa [Function.update_of_ne hwq] using hwnb
          · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hpw]
          · intro p u hpu
            rcases eq_or_ne p q with rfl | hpq
            · simp [π, memSwapConsensusProtocol, hlt] at hpu
            · exact hdecs p u (by simpa [Function.update_of_ne hpq] using hpu)
          · intro p w' hprw
            rcases eq_or_ne p q with rfl | hpq
            · simp [π, memSwapConsensusProtocol, memSwapBankObj, hlt, hflag_eq] at hprw
            · exact hrw p w' (by simpa [Function.update_of_ne hpq] using hprw)
          · intro p idx' hpsc
            rcases eq_or_ne p q with rfl | hpq
            · simp only [π, memSwapConsensusProtocol, memSwapBankObj, hlt, ↓reduceDIte,
                Function.update_self, hflag_eq, MemSwapState.scan.injEq] at hpsc
              omega
            · exact hsc p idx' (by simpa [Function.update_of_ne hpq] using hpsc)
  | readWinner v w' =>
    have hv : v = inp q := by simpa [hst, MemSwapState.inputVal] using hq_inp
    subst hv
    rcases hinv.token_phase with ⟨_, _, hbefore⟩ |
      ⟨w, htok, hfw, hfo, hwnb, hpw, hdecs, hrw, hsc⟩
    · have hbq := (hbefore q).1
      rw [hst] at hbq
      exact False.elim hbq
    · have hw'eq : w' = w := hrw q w' hst
      rcases hw'eq with rfl
      have hprop_q : c.mem () (.prop q) = .prop (some (inp q)) :=
        hinv.prop_written q (by simp [hst, MemSwapState.IsWriteProp])
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro p
        rcases eq_or_ne p q with rfl | hpq
        · simp [π, memSwapConsensusProtocol, MemSwapState.inputVal]
        · simpa [Function.update_of_ne hpq] using hinv.proc_input p
      · intro p hdone
        rcases eq_or_ne p q with rfl | hpq
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hpw]
        · simpa [Function.update_of_ne hpq] using
            hinv.done_imp_decided p (by simpa [Function.update_of_ne hpq] using hdone)
      · intro p hnw
        rcases eq_or_ne p q with rfl | hpq
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hprop_q]
        · have hnw' : ¬ (c.proc p).state.IsWriteProp := by
            simpa [Function.update_of_ne hpq] using hnw
          simp [π, memSwapConsensusProtocol, memSwapBankObj, hinv.prop_written p hnw']
      · refine Or.inr ⟨w', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, htok]
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hfw]
        · intro p hpw'
          simp [π, memSwapConsensusProtocol, memSwapBankObj, hfo p hpw']
        · rcases eq_or_ne w' q with rfl | hwq
          · simp [π, memSwapConsensusProtocol, MemSwapState.BeforeSwap]
          · simpa [Function.update_of_ne hwq] using hwnb
        · simp [π, memSwapConsensusProtocol, memSwapBankObj, hpw]
        · intro p u hpu
          rcases eq_or_ne p q with rfl | hpq
          · simp only [π, memSwapConsensusProtocol, memSwapBankObj, Function.update_self,
              hpw, Option.some.injEq] at hpu
            exact hpu.symm
          · exact hdecs p u (by simpa [Function.update_of_ne hpq] using hpu)
        · intro p w'' hprw
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hprw
          · exact hrw p w'' (by simpa [Function.update_of_ne hpq] using hprw)
        · intro p idx hpsc
          rcases eq_or_ne p q with rfl | hpq
          · simp [π, memSwapConsensusProtocol] at hpsc
          · exact hsc p idx (by simpa [Function.update_of_ne hpq] using hpsc)
  | done v =>
    have hsome := hinv.done_imp_decided q (by simp [hst, MemSwapState.IsDone])
    rw [hdec_q] at hsome
    exact nomatch hsome

private theorem memSwapInv_reachable {P V : Type*} [DecidableEq P] {n : ℕ} (e : P ≃ Fin n)
    {inp : P → V}
    {c : Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V}
    (hr : (memSwapConsensusProtocol (V := V) e).Reachable inp c) :
    MemSwapInv e inp c :=
  hr.induction (memSwapInv_init e inp) fun hinv hact ↦ memSwapInv_step e inp hinv hact

/-- **Infinite consensus number of memory-to-memory swap** ([Herlihy 1991], §5.2;
`arXiv:2602.20444`, §4.2 `main.tex:343` & §5 `main.tex:393`): for **every** finite process type
`P` (`e : P ≃ Fin n`) and **every** value type `V`, `memSwapConsensusProtocol e` solves wait-free
consensus using only the atomic two-location memory-to-memory swap bank `memSwapBankObj`. -/
theorem solvesWaitFreeConsensus_memSwap {P V : Type*} [DecidableEq P]
    {n : ℕ} (e : P ≃ Fin n) :
    (memSwapConsensusProtocol (V := V) e).SolvesWaitFreeConsensus := by
  refine ⟨waitFree_memSwapConsensusProtocol e, ?_, ?_⟩
  · rintro inp c hr v₁ v₂ ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
    have hinv := memSwapInv_reachable e hr
    rcases hinv.token_phase with ⟨_, _, hbefore⟩ | ⟨w, _, _, _, _, _, hdecs, _, _⟩
    · rw [(hbefore p₁).2] at hp₁
      exact nomatch hp₁
    · exact (hdecs p₁ v₁ hp₁).trans (hdecs p₂ v₂ hp₂).symm
  · rintro inp c v hr ⟨p, hp⟩
    have hinv := memSwapInv_reachable e hr
    rcases hinv.token_phase with ⟨_, _, hbefore⟩ | ⟨w, _, _, _, _, _, hdecs, _, _⟩
    · rw [(hbefore p).2] at hp
      exact nomatch hp
    · exact ⟨w, (hdecs p v hp).symm⟩

/-- **Corollary (Infinite Consensus Number for Arbitrary `n`)** (`main.tex:343`): for every `n : ℕ`,
there exists a deterministic wait-free shared-memory protocol using only `memSwapBankObj` that
solves binary consensus among `Fin n` processes (contrasting with `Fintype.card P ≤ 1` for
read/write registers and `Fintype.card P ≤ 2` for single-location `swapObj`). -/
theorem memSwap_consensus_number_infinite (n : ℕ) :
    (memSwapConsensusProtocol (V := Bool) (Equiv.refl (Fin n))).SolvesWaitFreeConsensus :=
  solvesWaitFreeConsensus_memSwap (Equiv.refl (Fin n))

/-- **Level-2 Barrier Separation:** for every `n ≥ 3`, `memSwapBankObj (memSwapInit (Fin n) Bool)`
is **not** commuting-or-overwriting (`Cslib.Distributed.SharedMemory.IsCommutingOrOverwriting`),
proved directly from `memSwap_consensus_number_infinite` and Herlihy's Level-2 impossibility
theorem `not_waitFreeConsensus_rmw_of_three_le`. -/
theorem not_isCommutingOrOverwriting_memSwapBankObj_fin {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsCommutingOrOverwriting (memSwapBankObj (memSwapInit (Fin n) Bool)) := by
  intro hco
  exact not_waitFreeConsensus_rmw_of_three_le (fun _ : Unit ↦ hco)
    (memSwapConsensusProtocol (V := Bool) (Equiv.refl (Fin n))) (by simpa using hn)
    (memSwap_consensus_number_infinite n)

/-- **Single-use consensus cell realized from `memSwapConsensusProtocol`:** given any finite
process type `P` (`e : P ≃ Fin n`), input assignment `inp`, and caller `p₀`,
`memSwapConsensusProtocol` produces a reachable configuration and a
`Cslib.Distributed.SharedMemory.ConsensusCell` agreeing with all decided processes and satisfying
consensus validity. -/
theorem memSwap_realizes_consensusCell {P V : Type*} [DecidableEq P]
    {n : ℕ} (e : P ≃ Fin n) (inp : P → V) (p₀ : P) :
    ∃ (c : Config P (fun _ : Unit ↦ MemSwapLoc P → MemSwapVal V) (MemSwapState P V) V)
      (cell : ConsensusCell V),
      (memSwapConsensusProtocol (V := V) e).Reachable inp c ∧
      (∀ p v, (c.proc p).decided = some v → cell.propose (inp p) = v) ∧
      (∃ q, cell.propose (inp p₀) = inp q) := by
  let π := memSwapConsensusProtocol (V := V) e
  have hcons := solvesWaitFreeConsensus_memSwap (V := V) e
  have ha : Acc π.StepRel (π.initConfig inp) := hcons.waitFree inp
  let c := π.soloRun p₀ (π.initConfig inp) ha
  have hreach : π.Reachable inp c := π.canReach_soloRun p₀ ha
  obtain ⟨v, hv⟩ := π.exists_decided_soloRun p₀ ha
  obtain ⟨q, hq⟩ := hcons.validity inp c v hreach ⟨p₀, hv⟩
  refine ⟨c, ConsensusCell.ofWinner v, hreach, ?_, ⟨q, hq.symm⟩⟩
  intro p u hpu
  exact hcons.agreement inp c hreach v u ⟨p₀, hv⟩ ⟨p, hpu⟩

/-- **Universality of memory-to-memory swap** (`main.tex:343`, [Herlihy 1991], §4.1 & §5.2):
for any finite invocation batch `P`, any deterministic sequential object specification
`M : SeqSpec State Op Resp`, and any valid consensus-slot schedule `ValidSlotSchedule`,
memory-to-memory swap solves wait-free consensus over `P` and `P × Op` and `universalInvoke`
produces a linearizable sequential execution of `M`. -/
theorem memSwap_drives_universal_construction {P State Op Resp : Type*}
    [Fintype P] [DecidableEq P] {n : ℕ} (e : P ≃ Fin n)
    (M : SeqSpec State Op Resp) (slot : ℕ → ConsensusCell (P × Op))
    (ops : P → Op) (startSlot : P → ℕ)
    (hsched : ValidSlotSchedule slot ops startSlot) :
    (memSwapConsensusProtocol (V := P × Op) e).SolvesWaitFreeConsensus ∧
    ∃ res : P → UniversalResult Resp,
      (∀ p, universalInvoke M slot p (ops p) (startSlot p) = some (res p)) ∧
      Function.Injective (fun p ↦ (res p).slotIdx) ∧
      (∀ p q, (res p).slotIdx < startSlot q → (res p).slotIdx < (res q).slotIdx) ∧
      (∀ p probe,
        startSlot p ≤ (res p).slotIdx ∧
        (res p).slotIdx < startSlot p + Fintype.card P ∧
        (slot (res p).slotIdx).propose probe = (p, ops p) ∧
        (res p).resp = (M.step (applyLog M (slotLog slot probe (res p).slotIdx)) (ops p)).2 ∧
        applyLog M (slotLog slot probe ((res p).slotIdx + 1)) =
          (M.step (applyLog M (slotLog slot probe (res p).slotIdx)) (ops p)).1) :=
  ⟨solvesWaitFreeConsensus_memSwap e,
    universalInvoke_linearizable_of_validSlotSchedule M hsched⟩

/-! ### Unconditional Non-Degenerate Witnesses (`P = Fin 3`, `V = Bool`) -/

/-- Non-degenerate 3-process separation witness: on `P = Fin 3`, atomic read/write registers and
single-location `swapObj` cannot solve wait-free binary consensus, whereas `memSwapBankObj`
solves it unconditionally and breaks `IsCommutingOrOverwriting`. -/
theorem memSwap_separation_witness_fin3 :
    (¬ IsCommutingOrOverwriting (memSwapBankObj (memSwapInit (Fin 3) Bool))) ∧
    (memSwapConsensusProtocol (V := Bool) (Equiv.refl (Fin 3))).SolvesWaitFreeConsensus ∧
    (∀ (S : Type) (π : Cslib.Distributed.SharedMemory.Protocol (Fin 3)
        (fun _ : Unit ↦ swapObj false) S Bool), ¬ π.SolvesWaitFreeConsensus) :=
  ⟨not_isCommutingOrOverwriting_memSwapBankObj_fin (by omega),
    memSwap_consensus_number_infinite 3,
    fun _ π ↦ not_waitFreeConsensus_rmw_of_three_le
      (fun _ ↦ isCommutingOrOverwriting_swapObj false) π (by simp)⟩

end Papers.arxiv_2602_20444
