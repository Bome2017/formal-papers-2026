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

public import Papers.arxiv_2602_20444.UpstreamFoundations
public import Papers.arxiv_2602_20444.MemSwapHierarchy
public import Papers.arxiv_2602_20444.EpistemicBisynchrony
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Image

/-!
# Deterministic Synchronous & Bisynchronous Consensus and FLP Circumvention (`arXiv:2602.20444`, §5)

This module formalizes Sections 1, 4.3, and 5 (`main.tex:251, 258, 345–354, 386–414`) of Paul
Borrill's *"Circumventing the FLP Impossibility Result with Open Atomic Ethernet"*
(`arXiv:2602.20444`):

* **Synchronous Crash-Stop Round Model (`SyncCrashProtocol`, `SyncCrashSchedule`):** bounded-time
  round execution with known round duration `Δ > 0`, arbitrary crash-during-send omission faults
  up to bound `f`, and informative silence (a missing message within `Δ` implies sender crash).
* **Min-FloodSet Deterministic Consensus (`floodSetProtocol`,
  `floodSet_solvesSyncCrashConsensus`):** for **every** finite process set `P`, **every** linearly
  ordered value domain `V`, and **every** crash-fault bound `f : ℕ`, deterministic consensus is
  solved in exact bounded round `f + 1` (bounded time `(f + 1) * Δ`, with zero arbitrary timeouts).
* **Bisynchronous OAE Fabric Consensus (`BisyncFabricSchedule`,
  `oae_bisynchronous_solves_consensus`):** a bisynchronous Shannon-Slot fabric where every
  pairwise link reconciles bilaterally to `(some m, some m)` or `(none, none)` at every slot
  boundary embeds directly into clean synchronous crash-stop rounds, solving deterministic
  consensus in `f + 1` Shannon Slots.
* **Section 5 Model-Separation Synthesis (`circumventing_flp_model_separation`):**
  simultaneously establishes (1) FLP impossibility in the asynchronous message-passing model,
  (2) deterministic consensus solvability in the synchronous / OAE bisynchronous model,
  (3) Herlihy Level-1 impossibility for read/write registers vs. wait-free consensus for arbitrary
  `n` with memory-to-memory swap, and (4) strict separation of bisynchrony from synchrony —
  demonstrating formally that circumventing FLP changes the system model without violating FLP.

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_20444

open Cslib.FLP
open Cslib.Distributed.SharedMemory

/-! ### Synchronous Crash-Stop Round Model (`main.tex:251, 258, 345–354`) -/

/-- A deterministic synchronous round-based message-passing protocol over process set `P`,
value domain `V`, local state type `State`, and message type `Msg`. -/
@[ext]
structure SyncCrashProtocol (P V State Msg : Type*) where
  /-- Initial local state of process `p` given its input `v`. -/
  init : P → V → State
  /-- Deterministic message sent by `p` in round `r` to destination `q`. -/
  send : ℕ → P → State → P → Msg
  /-- Deterministic state update of `p` at the end of round `r` from incoming round-`r` messages
  (`none` indicates informative silence from a crashed peer). -/
  update : ℕ → P → State → (P → Option Msg) → State
  /-- Decision readout from local state. -/
  output : P → State → Option V

/-- An adversarial crash-stop schedule over process set `P`: each process `p` either never crashes
(`crashRound p = none`) or crashes during round `c` (`crashRound p = some c`), in which case it
may deliver its round-`c` message to an arbitrary subset determined by `crashSend p c` before
halting permanently for all rounds `> c`. -/
@[ext]
structure SyncCrashSchedule (P : Type*) where
  /-- Round in which process `p` crashes, or `none` if `p` never crashes. -/
  crashRound : P → Option ℕ
  /-- Subset of recipients receiving `p`'s message during `p`'s crash round `c`. -/
  crashSend : P → ℕ → P → Bool

namespace SyncCrashSchedule

/-- Process `p` is alive at the start of round `r` (has not crashed in any round `< r`). -/
def AliveAt {P : Type*} (sched : SyncCrashSchedule P) (r : ℕ) (p : P) : Prop :=
  ∀ c : ℕ, sched.crashRound p = some c → r ≤ c

/-- Delivery predicate in round `r` from `src` to `dst`: every process alive through round `r`
delivers deterministically to all peers within the known bound `Δ`; during its crash round `c` it
delivers according to `crashSend`; after round `c` it delivers nothing. -/
@[expose]
def delivered {P : Type*} (sched : SyncCrashSchedule P) (r : ℕ) (src dst : P) : Bool :=
  match sched.crashRound src with
  | none => true
  | some c =>
      if r < c then true
      else if r = c then sched.crashSend src c dst
      else false

/-- Number of processes that crash at some round in `sched`. -/
def faultyCount {P : Type*} [Fintype P] (sched : SyncCrashSchedule P) : ℕ :=
  (Finset.univ.filter fun p ↦ (sched.crashRound p).isSome).card

/-- `AliveAt` is monotone backward in rounds. -/
theorem aliveAt_of_le {P : Type*} {sched : SyncCrashSchedule P} {r₁ r₂ : ℕ} {p : P}
    (hle : r₁ ≤ r₂) (h : sched.AliveAt r₂ p) : sched.AliveAt r₁ p :=
  fun c hc ↦ le_trans hle (h c hc)

/-- **Informative silence (`main.tex:314, 351`):** if no message from `src` arrives at `dst` in
round `r`, then `src` crashed at or before round `r`. -/
theorem crashed_of_not_delivered {P : Type*} {sched : SyncCrashSchedule P} {r : ℕ} {src dst : P}
    (hnd : sched.delivered r src dst = false) :
    ∃ c ≤ r, sched.crashRound src = some c := by
  unfold delivered at hnd
  cases hc : sched.crashRound src with
  | none => simp [hc] at hnd
  | some c =>
    rw [hc] at hnd
    by_cases hlt : r < c
    · simp [hlt] at hnd
    · exact ⟨c, Nat.le_of_not_lt hlt, rfl⟩

/-- Any process whose round-`r` message is delivered was alive at the start of round `r`. -/
theorem aliveAt_of_delivered {P : Type*} {sched : SyncCrashSchedule P} {r : ℕ} {src dst : P}
    (hd : sched.delivered r src dst = true) : sched.AliveAt r src := by
  intro c hc
  unfold delivered at hd
  rw [hc] at hd
  by_contra hgt
  have h1 : ¬ r < c := by omega
  have h2 : r ≠ c := by omega
  simp [h1, h2] at hd

/-- In a clean round `r` (no process crashes in round `r`), delivery equals `AliveAt r`. -/
theorem delivered_eq_true_iff_aliveAt_of_clean {P : Type*} {sched : SyncCrashSchedule P} {r : ℕ}
    (hclean : ∀ q, sched.crashRound q ≠ some r) (src dst : P) :
    sched.delivered r src dst = true ↔ sched.AliveAt r src := by
  constructor
  · exact aliveAt_of_delivered
  · intro halive
    unfold delivered
    cases hc : sched.crashRound src with
    | none => rfl
    | some c =>
      have hle : r ≤ c := halive c hc
      have hne : c ≠ r := fun heq ↦ hclean src (hc.trans (congrArg some heq))
      have hlt : r < c := lt_of_le_of_ne hle hne.symm
      simp [hlt]

end SyncCrashSchedule

namespace SyncCrashProtocol

/-- Round-by-round deterministic execution of `π` under crash schedule `sched` and inputs `inp`. -/
def runState {P V State Msg : Type*} (π : SyncCrashProtocol P V State Msg)
    (sched : SyncCrashSchedule P) (inp : P → V) : ℕ → P → State
  | 0 => fun p ↦ π.init p (inp p)
  | r + 1 =>
      let prev := π.runState sched inp r
      fun p ↦ π.update r p (prev p) fun q ↦
        if sched.delivered r q p then some (π.send r q (prev q) p) else none

/-- Decision produced by process `p` at round `r`. -/
def decision {P V State Msg : Type*} (π : SyncCrashProtocol P V State Msg)
    (sched : SyncCrashSchedule P) (inp : P → V) (r : ℕ) (p : P) : Option V :=
  π.output p (π.runState sched inp r p)

/-- `π.SolvesSyncCrashConsensus f R` states that deterministic synchronous protocol `π` solves
consensus tolerating up to `f` crash-stop faults in exact bounded round `R` (time `R * Δ`),
satisfying agreement, validity, unanimity, and bounded-time termination with zero timeouts. -/
structure SolvesSyncCrashConsensus {P V State Msg : Type*} [Fintype P]
    (π : SyncCrashProtocol P V State Msg) (f R : ℕ) : Prop where
  /-- All processes alive at round `R` decide the same value. -/
  agreement : ∀ sched : SyncCrashSchedule P, sched.faultyCount ≤ f →
    ∀ inp p q v₁ v₂, sched.AliveAt R p → sched.AliveAt R q →
      π.decision sched inp R p = some v₁ → π.decision sched inp R q = some v₂ → v₁ = v₂
  /-- Every decided value is some process's initial input. -/
  validity : ∀ sched : SyncCrashSchedule P, sched.faultyCount ≤ f →
    ∀ inp p v, sched.AliveAt R p → π.decision sched inp R p = some v → ∃ q, inp q = v
  /-- If all processes start with the same input `v`, every alive process decides `v`. -/
  unanimity : ∀ sched : SyncCrashSchedule P, sched.faultyCount ≤ f →
    ∀ inp v, (∀ q, inp q = v) → ∀ p, sched.AliveAt R p → π.decision sched inp R p = some v
  /-- Every process alive at round `R` has decided by round `R`. -/
  termination : ∀ sched : SyncCrashSchedule P, sched.faultyCount ≤ f →
    ∀ inp p, sched.AliveAt R p → (π.decision sched inp R p).isSome = true

end SyncCrashProtocol

/-! ### Deterministic Min-FloodSet Consensus in `f + 1` Synchronous Rounds -/

/-- Minimum-update rule of the deterministic Min-FloodSet protocol over any `[Fintype P]` and
`[LinearOrder V]`: returns the minimum of `cur` and all received round values. -/
@[expose]
def floodSetUpdate {P V : Type*} [Fintype P] [LinearOrder V]
    (cur : V) (incoming : P → Option V) : V :=
  (insert cur (Finset.univ.image fun q ↦ (incoming q).getD cur)).min'
    (Finset.insert_nonempty _ _)

private theorem floodSetUpdate_le_self {P V : Type*} [Fintype P] [LinearOrder V]
    (cur : V) (incoming : P → Option V) :
    floodSetUpdate cur incoming ≤ cur :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

private theorem floodSetUpdate_le_received {P V : Type*} [Fintype P] [LinearOrder V]
    (cur : V) (incoming : P → Option V) {q : P} {v : V} (hq : incoming q = some v) :
    floodSetUpdate cur incoming ≤ v := by
  apply Finset.min'_le
  refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨q, Finset.mem_univ q, ?_⟩)
  simp [hq]

private theorem floodSetUpdate_mem {P V : Type*} [Fintype P] [LinearOrder V]
    (cur : V) (incoming : P → Option V) :
    floodSetUpdate cur incoming = cur ∨
      ∃ q v, incoming q = some v ∧ floodSetUpdate cur incoming = v := by
  have hmem := Finset.min'_mem
    (insert cur (Finset.univ.image fun q ↦ (incoming q).getD cur))
    (Finset.insert_nonempty _ _)
  rcases Finset.mem_insert.mp hmem with heq | himg
  · exact Or.inl heq
  · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp himg
    cases hinc : incoming q with
    | none =>
      rw [hinc] at hq
      exact Or.inl hq.symm
    | some v =>
      rw [hinc] at hq
      exact Or.inr ⟨q, v, hinc, hq.symm⟩

private theorem le_floodSetUpdate {P V : Type*} [Fintype P] [LinearOrder V]
    {m cur : V} {incoming : P → Option V}
    (hcur : m ≤ cur) (hrec : ∀ q v, incoming q = some v → m ≤ v) :
    m ≤ floodSetUpdate cur incoming := by
  rcases floodSetUpdate_mem cur incoming with heq | ⟨q, v, hq, heq⟩
  · rw [heq]; exact hcur
  · rw [heq]; exact hrec q v hq

/-- **Deterministic Min-FloodSet Consensus Protocol** (Lynch 1996, §6.2.1; `arXiv:2602.20444`,
§§1, 4.3, 5 `main.tex:251, 258, 351, 413`): each process initializes its state to its own input,
broadcasts its current minimum every round, updates to the minimum of all received values, and
decides deterministically at round `f + 1` with zero timeouts. -/
@[expose]
def floodSetProtocol (P V : Type*) [Fintype P] [LinearOrder V] :
    SyncCrashProtocol P V V V where
  init _ v := v
  send _ _ s _ := s
  update _ _ cur incoming := floodSetUpdate cur incoming
  output _ s := some s

private theorem floodSet_validity_aux {P V : Type*} [Fintype P] [LinearOrder V]
    (sched : SyncCrashSchedule P) (inp : P → V) :
    ∀ r p, ∃ q, inp q = (floodSetProtocol P V).runState sched inp r p := by
  intro r
  induction r with
  | zero => intro p; exact ⟨p, rfl⟩
  | succ r ih =>
    intro p
    rcases floodSetUpdate_mem ((floodSetProtocol P V).runState sched inp r p)
        (fun q ↦ if sched.delivered r q p then
          some ((floodSetProtocol P V).runState sched inp r q) else none) with
      heq | ⟨q, v, hq, heq⟩
    · have hrun : (floodSetProtocol P V).runState sched inp (r + 1) p =
          (floodSetProtocol P V).runState sched inp r p := heq
      rw [hrun]
      exact ih p
    · split_ifs at hq with hd
      obtain rfl : (floodSetProtocol P V).runState sched inp r q = v := Option.some.inj hq
      have hrun : (floodSetProtocol P V).runState sched inp (r + 1) p =
          (floodSetProtocol P V).runState sched inp r q := heq
      rw [hrun]
      exact ih q

private theorem floodSet_unanimity_aux {P V : Type*} [Fintype P] [LinearOrder V]
    (sched : SyncCrashSchedule P) {inp : P → V} {v : V} (hun : ∀ q, inp q = v) (r : ℕ) (p : P) :
    (floodSetProtocol P V).runState sched inp r p = v := by
  obtain ⟨q, hq⟩ := floodSet_validity_aux sched inp r p
  exact hq.symm.trans (hun q)

private theorem exists_clean_round {P : Type*} [Fintype P]
    {sched : SyncCrashSchedule P} {f : ℕ} (hf : sched.faultyCount ≤ f) :
    ∃ rStar < f + 1, ∀ q : P, sched.crashRound q ≠ some rStar := by
  classical
  let crashRounds : Finset ℕ :=
    (Finset.univ.filter fun p : P ↦ (sched.crashRound p).isSome).image
      fun p ↦ (sched.crashRound p).getD 0
  have hcard_le : crashRounds.card ≤ f :=
    le_trans Finset.card_image_le hf
  have hcard_lt : crashRounds.card < (Finset.range (f + 1)).card := by
    rw [Finset.card_range]
    omega
  obtain ⟨rStar, hr_mem, hr_not⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  refine ⟨rStar, Finset.mem_range.mp hr_mem, fun q hq ↦ hr_not ?_⟩
  refine Finset.mem_image.mpr ⟨q, ?_, by simp [hq]⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, by simp [hq]⟩

/-- **Synchronous Crash-Stop Consensus Solvability (`main.tex:251, 258, 351, 413`):**
for **every** finite process type `P`, **every** linearly ordered value domain `V`, and **every**
crash-fault tolerance `f : ℕ`, the deterministic `floodSetProtocol` solves consensus in exact
bounded round `f + 1` (bounded time `(f + 1) * Δ`, with zero timeouts). -/
theorem floodSet_solvesSyncCrashConsensus (P V : Type*) [Fintype P] [LinearOrder V] (f : ℕ) :
    (floodSetProtocol P V).SolvesSyncCrashConsensus f (f + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sched hf inp p q v₁ v₂ hp hq hv₁ hv₂
    obtain ⟨rStar, hrStar_lt, hclean⟩ := exists_clean_round hf
    have hclean_eq : ∀ a b : P, sched.AliveAt rStar a → sched.AliveAt rStar b →
        (floodSetProtocol P V).runState sched inp (rStar + 1) a =
          (floodSetProtocol P V).runState sched inp (rStar + 1) b := by
      intro a b ha hb
      have hle : ∀ x y : P, sched.AliveAt rStar x → sched.AliveAt rStar y →
          (floodSetProtocol P V).runState sched inp (rStar + 1) x ≤
            (floodSetProtocol P V).runState sched inp (rStar + 1) y := by
        intro x y hx hy
        apply le_floodSetUpdate
        · have hdel_yx : sched.delivered rStar y x = true :=
            (sched.delivered_eq_true_iff_aliveAt_of_clean hclean y x).mpr hy
          exact floodSetUpdate_le_received (P := P) _ _ (q := y)
            (by simp [hdel_yx, floodSetProtocol])
        · intro u val hu
          split_ifs at hu with hdel_uy
          obtain rfl : (floodSetProtocol P V).runState sched inp rStar u = val :=
            Option.some.inj hu
          have hu_alive : sched.AliveAt rStar u := sched.aliveAt_of_delivered hdel_uy
          have hdel_ux : sched.delivered rStar u x = true :=
            (sched.delivered_eq_true_iff_aliveAt_of_clean hclean u x).mpr hu_alive
          exact floodSetUpdate_le_received (P := P) _ _ (q := u)
            (by simp [hdel_ux, floodSetProtocol])
      exact le_antisymm (hle a b ha hb) (hle b a hb ha)
    have hconst : ∀ k, ∀ a b : P,
        sched.AliveAt (rStar + 1 + k) a → sched.AliveAt (rStar + 1 + k) b →
        (floodSetProtocol P V).runState sched inp (rStar + 1 + k) a =
          (floodSetProtocol P V).runState sched inp (rStar + 1 + k) b := by
      intro k
      induction k with
      | zero =>
        intro a b ha hb
        exact hclean_eq a b
          (sched.aliveAt_of_le (Nat.le_succ rStar) ha)
          (sched.aliveAt_of_le (Nat.le_succ rStar) hb)
      | succ k ih =>
        intro a b ha hb
        have hstep_eq : ∀ x : P, sched.AliveAt (rStar + 1 + (k + 1)) x →
            (floodSetProtocol P V).runState sched inp (rStar + 1 + (k + 1)) x =
              (floodSetProtocol P V).runState sched inp (rStar + 1 + k) x := by
          intro x hx
          have hx_prev : sched.AliveAt (rStar + 1 + k) x :=
            sched.aliveAt_of_le (Nat.le_succ _) hx
          refine le_antisymm (floodSetUpdate_le_self _ _) (le_floodSetUpdate le_rfl ?_)
          intro u val hu
          split_ifs at hu with hdel
          obtain rfl : (floodSetProtocol P V).runState sched inp (rStar + 1 + k) u = val :=
            Option.some.inj hu
          have hu_prev : sched.AliveAt (rStar + 1 + k) u := sched.aliveAt_of_delivered hdel
          exact le_of_eq (ih x u hx_prev hu_prev)
        rw [hstep_eq a ha, hstep_eq b hb]
        exact ih a b
          (sched.aliveAt_of_le (Nat.le_succ _) ha)
          (sched.aliveAt_of_le (Nat.le_succ _) hb)
    have hsplit : rStar + 1 + (f - rStar) = f + 1 := by omega
    have hagree := hconst (f - rStar) p q (hsplit.symm ▸ hp) (hsplit.symm ▸ hq)
    rw [hsplit] at hagree
    simp only [SyncCrashProtocol.decision, floodSetProtocol, Option.some.injEq] at hv₁ hv₂
    exact hv₁.symm.trans (hagree.trans hv₂)
  · intro sched _ inp p v _ hv
    simp only [SyncCrashProtocol.decision, floodSetProtocol, Option.some.injEq] at hv
    obtain ⟨q, hq⟩ := floodSet_validity_aux sched inp (f + 1) p
    exact ⟨q, hq.trans hv⟩
  · intro sched _ inp v hun p _
    simp only [SyncCrashProtocol.decision, floodSetProtocol, Option.some.injEq]
    exact floodSet_unanimity_aux sched hun (f + 1) p
  · intro _ _ _ _ _
    rfl

/-! ### Bisynchronous OAE Fabric Consensus (`main.tex:351–354, 386–414`) -/

/-- A bisynchronous OAE fabric crash schedule over process set `P` with known Shannon Slot
duration `Δ > 0`: each process `p` either remains live across all slots (`crashSlot p = none`)
or crashes cleanly at slot boundary `c` (`crashSlot p = some c`), so every pairwise link
reconciles bilaterally to `(some m, some m)` before `c` and `(none, none)` from `c` onward (zero
ambiguous half-delivered messages). -/
@[ext]
structure BisyncFabricSchedule (P : Type*) where
  /-- Known strictly positive Shannon Slot duration `Δ`. -/
  slotDuration : ℕ
  /-- Positivity of `slotDuration`. -/
  slotDuration_pos : 0 < slotDuration
  /-- Clean slot boundary at which process `p` halts, or `none` if never crashed. -/
  crashSlot : P → Option ℕ

/-- Embed a clean bisynchronous OAE fabric schedule into `SyncCrashSchedule`: in a bisynchronous
Shannon Slot, a node that crashes at slot `c` completes zero unilateral half-sends during `c`. -/
@[expose]
def BisyncFabricSchedule.toSyncCrashSchedule {P : Type*} (b : BisyncFabricSchedule P) :
    SyncCrashSchedule P where
  crashRound := b.crashSlot
  crashSend _ _ _ := false

/-- **OAE Bisynchronous Deterministic Consensus (`main.tex:351–354, 391, 413, 453`):**
over an OAE bisynchronous Shannon Slot fabric with slot duration `Δ > 0` and at most `f` crash
faults, `floodSetProtocol` deterministically solves consensus for all live processes by slot
`f + 1` (bounded physical time `(f + 1) * Δ`, zero timeouts), with every link outcome mutually
resolved to `(M, M)` or `(∅, ∅)` and common knowledge at each slot boundary. -/
theorem oae_bisynchronous_solves_consensus {P V : Type*} [Fintype P] [LinearOrder V]
    (b : BisyncFabricSchedule P) {f : ℕ}
    (hf : b.toSyncCrashSchedule.faultyCount ≤ f) (inp : P → V) :
    (∀ p q v₁ v₂, b.toSyncCrashSchedule.AliveAt (f + 1) p →
      b.toSyncCrashSchedule.AliveAt (f + 1) q →
      (floodSetProtocol P V).decision b.toSyncCrashSchedule inp (f + 1) p = some v₁ →
      (floodSetProtocol P V).decision b.toSyncCrashSchedule inp (f + 1) q = some v₂ →
      v₁ = v₂) ∧
    (∀ p v, b.toSyncCrashSchedule.AliveAt (f + 1) p →
      (floodSetProtocol P V).decision b.toSyncCrashSchedule inp (f + 1) p = some v →
      ∃ q, inp q = v) ∧
    (∀ p, b.toSyncCrashSchedule.AliveAt (f + 1) p →
      ((floodSetProtocol P V).decision b.toSyncCrashSchedule inp (f + 1) p).isSome = true) ∧
    IsBisynchronousLink b.slotDuration (oaeShannonSlotSystem b.slotDuration V) := by
  have hsol := floodSet_solvesSyncCrashConsensus P V f
  exact ⟨hsol.agreement b.toSyncCrashSchedule hf inp,
    hsol.validity b.toSyncCrashSchedule hf inp,
    hsol.termination b.toSyncCrashSchedule hf inp,
    oaeShannonSlot_isBisynchronous b.slotDuration_pos V⟩

/-! ### Section 5 Headline Synthesis: Circumventing FLP Without Violating It (`main.tex:386–414`) -/

/-- **Main Synthesis Theorem — Circumventing FLP via Model Change (`main.tex:386–414`):**
for any finite process type `P` (`e : P ≃ Fin n`) with `2 ≤ n`, any message/state types `M S`,
any crash tolerance `f ≥ 1`, and any slot bound `Δ > 0`, the following four theorems hold
**simultaneously** under standard Lean axioms, demonstrating that OAE circumvents FLP by
changing the system model rather than contradicting FLP:
1. **Asynchronous FLP Impossibility:** no deterministic asynchronous message-passing algorithm
   `a : Cslib.FLP.Algorithm P M S` solves `f`-fault-tolerant consensus.
2. **Synchronous / Bisynchronous Deterministic Solvability:** `floodSetProtocol P Bool` solves
   deterministic `f`-fault-tolerant consensus in `f + 1` bounded rounds (with zero timeouts), and
   OAE Shannon Slots satisfy `IsBisynchronousLink Δ` (strictly stronger than synchrony).
3. **Herlihy Level-1 Register Impossibility:** no wait-free shared-memory protocol using only
   read/write registers solves binary consensus on `P`.
4. **Memory-to-Memory Swap Universality:** `memSwapConsensusProtocol (V := Bool) e` solves
   wait-free binary consensus on `P` for arbitrary `n`. -/
theorem circumventing_flp_model_separation.{uP, uM, uS, uI, uS', uVal}
    {P : Type uP} {M : Type uM} {S : Type uS} [Fintype P] [DecidableEq P]
    [DecidableEq M] {n f Δ : ℕ} (e : P ≃ Fin n) (hcard : 2 ≤ Fintype.card P)
    (hf : 1 ≤ f) (hΔ : 0 < Δ) :
    (¬ ∃ a : Cslib.FLP.Algorithm P M S, a.Consensus f) ∧
    (floodSetProtocol P Bool).SolvesSyncCrashConsensus f (f + 1) ∧
    IsBisynchronousLink Δ (oaeShannonSlotSystem Δ Bool) ∧
    (∃ sys : EpistemicSystem Endpoint (LinkGlobalState Bool) (LinkLocalView Bool),
      IsSynchronousLink 1 sys ∧ ¬ IsBisynchronousLink 1 sys) ∧
    (∀ (I : Type uI) (S' : Type uS') [DecidableEq I] (Val : I → Type uVal)
      (init : ∀ i, Val i)
      (π : Cslib.Distributed.SharedMemory.Protocol P (fun i ↦ registerObj (init i)) S' Bool),
      ¬ π.SolvesWaitFreeConsensus) ∧
    (memSwapConsensusProtocol (V := Bool) e).SolvesWaitFreeConsensus :=
  ⟨flp_impossibility hcard hf,
    floodSet_solvesSyncCrashConsensus P Bool f,
    oaeShannonSlot_isBisynchronous hΔ Bool,
    exists_synchronous_not_bisynchronous Bool,
    fun _ _ _ _ _ π ↦ herlihy_register_impossibility π hcard,
    solvesWaitFreeConsensus_memSwap e⟩

/-! ### Unconditional Non-Degenerate Witness (`P = Fin 3`, `f = 1`, `Δ = 1`) -/

/-- Unconditional non-degenerate 3-process witness instantiating
`circumventing_flp_model_separation` on `P = Fin 3`, `M = Bool`, `S = Unit`, `f = 1`, `Δ = 1`. -/
theorem circumventing_flp_witness_fin3 :
    (¬ ∃ a : Cslib.FLP.Algorithm (Fin 3) Bool Unit, a.Consensus 1) ∧
    (floodSetProtocol (Fin 3) Bool).SolvesSyncCrashConsensus 1 2 ∧
    IsBisynchronousLink 1 (oaeShannonSlotSystem 1 Bool) ∧
    (memSwapConsensusProtocol (V := Bool) (Equiv.refl (Fin 3))).SolvesWaitFreeConsensus := by
  have h := circumventing_flp_model_separation.{0, 0, 0, 0, 0, 0}
    (P := Fin 3) (M := Bool) (S := Unit)
    (Equiv.refl (Fin 3)) (by simp) le_rfl Nat.one_pos
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.2⟩

end Papers.arxiv_2602_20444
