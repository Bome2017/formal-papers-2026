module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Amores-Sesar, Christian Cachin,
   Simon Holmgaard Kamp, Juan Villacis, "Symmetry all the way down", arXiv:2607.04887,
   https://arxiv.org/abs/2607.04887. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_04887.Compiler
public import Papers.arxiv_2607_04887.Examples
public import CslibFrontier.Computability.Distributed.AsyncByzantine.Basic
import Mathlib.Data.Finset.Max

/-!
# Quorum Knowledge Settings, Asymmetric Consistent Broadcast, and Protocol Compilation

This module formalizes Section 3.1 (`def:known-quorums`, `def:unknown-quorums`),
Section 3.2 (`def:consistent-broadcast`), and Section 5 (`sec:impact-known`) of
Ignacio Amores-Sesar, Christian Cachin, Simon Holmgaard Kamp, and Juan Villacis,
*Symmetry all the way down* (`arXiv:2607.04887`), reusing
`Cslib.Distributed.AsyncByzantine.Protocol` and its asynchronous Byzantine LTS semantics.

## Main definitions

* `Papers.arxiv_2607_04887.KnownQuorumsProtocol`: Definition 3.4 (`def:known-quorums`).
* `Papers.arxiv_2607_04887.UnknownQuorumsProtocol` and `IsLocalQuorumProtocol`:
  Definition 3.5 (`def:unknown-quorums`).
* `Papers.arxiv_2607_04887.SolvesAsymmetricCB`: Definition 3.6 (`def:consistent-broadcast`,
  depth-characterized asymmetric Byzantine consistent broadcast $\mathrm{CB}[d]$).
* `Papers.arxiv_2607_04887.SolvesSymmetricCB`: symmetric Byzantine consistent broadcast
  parameterized by a symmetric quorum system and fail-prone family.
* `Papers.arxiv_2607_04887.EchoCBMsg`, `EchoCBState`, `echoCBUnknownProtocol`:
  authenticated-echo consistent broadcast protocol operating in the unknown-quorums setting.
* `Papers.arxiv_2607_04887.compileSymmetricProtocol`: compiling a symmetric protocol family
  through `compilerDC` into the known-quorums setting (Section 5, `main.tex:678`).

## Main results

* `Papers.arxiv_2607_04887.UnknownQuorumsProtocol.toKnownQuorumsProtocol_isLocal`:
  every unknown-quorums protocol yields a local known-quorums protocol (`main.tex:460`).
* `Papers.arxiv_2607_04887.SolvesAsymmetricCB.mono_depth`: solvability at depth `d₁` implies
  solvability at every higher depth `d₂ ≥ d₁`.
* `Papers.arxiv_2607_04887.solvesAsymmetricCB_echo_one`: for every $B^3$-satisfying canonical
  asymmetric quorum system, `echoCBUnknownProtocol` solves $\mathrm{CB}[1]$ (consuming
  Corollary 4.1 `not_inter_subset_of_hasDepth_one`).
* `Papers.arxiv_2607_04887.compileSymmetricProtocol_solves_all_correct_depth_two` and
  `Papers.arxiv_2607_04887.compileSymmetricProtocol_solvesAsymmetricCB_two`:
  Section 5 known-quorums compilation theorem (consuming Lemma 4.2 `compilerDC_implements_C2`),
  showing every symmetric consistent broadcast protocol compiles into a known-quorums protocol
  satisfying all correct processes (including depth 0 and depth 1) under every
  $F \in \mathcal{F}[2]$.
* `Papers.arxiv_2607_04887.nonvacuity_solvesAsymmetricCB_example41`: joint non-vacuity witness
  of `SolvesAsymmetricCB` on `example41Quorum`.
-/

public section

namespace Papers.arxiv_2607_04887

open Cslib Cslib.Distributed.ByzantineQuorum Cslib.Distributed.AsyncByzantine

/-! ### Definitions 3.4 and 3.5: Known-quorums and unknown-quorums settings -/

/-- A protocol in the **known-quorums setting** (Definition 3.4, `main.tex:455-458`):
each process has access to the entire global asymmetric quorum system $\mathbb{Q}$. -/
abbrev KnownQuorumsProtocol (P S M V : Type*) (dealer : P) :=
  AsymmetricQuorum P → Protocol P S M V dealer

/-- A protocol in the **unknown-quorums setting** (Definition 3.5, `main.tex:462-465`):
each process `p` has access only to its own local quorum system $\mathcal{Q}_p$. -/
structure UnknownQuorumsProtocol (P S M V : Type*) (dealer : P) where
  /-- Initial internal state of a non-dealer process `p` given only `ℚ p`. -/
  init : P → QuorumSystem P → S
  /-- Initial internal state of `dealer` given `ℚ dealer` and broadcast input. -/
  initDealer : QuorumSystem P → Option V → S
  /-- Initial outgoing messages of a non-dealer process `p` given only `ℚ p`. -/
  initMsgs : P → QuorumSystem P → Multiset (P × M)
  /-- Initial outgoing messages of `dealer` given `ℚ dealer` and broadcast input. -/
  initDealerMsgs : QuorumSystem P → Option V → Multiset (P × M)
  /-- Local state transition of process `dest` given only `ℚ dest`. -/
  next : P → QuorumSystem P → ProcState S V → P → M → S
  /-- Local outgoing messages of process `dest` given only `ℚ dest`. -/
  send : P → QuorumSystem P → ProcState S V → P → M → Multiset (P × M)
  /-- Local delivery output of process `dest` given only `ℚ dest`. -/
  out : P → QuorumSystem P → ProcState S V → P → M → Option V

/-- Instantiate an unknown-quorums protocol on a global asymmetric quorum system `ℚ`, supplying
each process `p` solely with its local quorum system `ℚ p`. -/
def UnknownQuorumsProtocol.toKnownQuorumsProtocol {P S M V : Type*} {dealer : P}
    (u : UnknownQuorumsProtocol P S M V dealer) : KnownQuorumsProtocol P S M V dealer :=
  fun ℚ =>
    { init := fun p => u.init p (ℚ p)
      initDealer := fun input => u.initDealer (ℚ dealer) input
      initMsgs := fun p => u.initMsgs p (ℚ p)
      initDealerMsgs := fun input => u.initDealerMsgs (ℚ dealer) input
      next := fun dest st src body => u.next dest (ℚ dest) st src body
      send := fun dest st src body => u.send dest (ℚ dest) st src body
      out := fun dest st src body => u.out dest (ℚ dest) st src body }

/-- Locality characterization of the unknown-quorums setting (`main.tex:460-465`): a known-quorums
protocol depends only on local quorums if whenever `ℚ₁ p = ℚ₂ p`, process `p`'s local program
components coincide under `ℚ₁` and `ℚ₂`. -/
def IsLocalQuorumProtocol {P S M V : Type*} {dealer : P}
    (K : KnownQuorumsProtocol P S M V dealer) : Prop :=
  ∀ (ℚ₁ ℚ₂ : AsymmetricQuorum P) (p : P), ℚ₁ p = ℚ₂ p →
    (K ℚ₁).init p = (K ℚ₂).init p ∧
    (K ℚ₁).initMsgs p = (K ℚ₂).initMsgs p ∧
    (p = dealer → (K ℚ₁).initDealer = (K ℚ₂).initDealer ∧
      (K ℚ₁).initDealerMsgs = (K ℚ₂).initDealerMsgs) ∧
    (K ℚ₁).next p = (K ℚ₂).next p ∧
    (K ℚ₁).send p = (K ℚ₂).send p ∧
    (K ℚ₁).out p = (K ℚ₂).out p

/-- Characterization of `IsLocalQuorumProtocol`. -/
theorem isLocalQuorumProtocol_iff {P S M V : Type*} {dealer : P}
    {K : KnownQuorumsProtocol P S M V dealer} :
    IsLocalQuorumProtocol K ↔
      ∀ (ℚ₁ ℚ₂ : AsymmetricQuorum P) (p : P), ℚ₁ p = ℚ₂ p →
        (K ℚ₁).init p = (K ℚ₂).init p ∧
        (K ℚ₁).initMsgs p = (K ℚ₂).initMsgs p ∧
        (p = dealer → (K ℚ₁).initDealer = (K ℚ₂).initDealer ∧
          (K ℚ₁).initDealerMsgs = (K ℚ₂).initDealerMsgs) ∧
        (K ℚ₁).next p = (K ℚ₂).next p ∧
        (K ℚ₁).send p = (K ℚ₂).send p ∧
        (K ℚ₁).out p = (K ℚ₂).out p :=
  Iff.rfl

/-- Every unknown-quorums protocol embeds as a local known-quorums protocol (`main.tex:460`). -/
theorem UnknownQuorumsProtocol.toKnownQuorumsProtocol_isLocal {P S M V : Type*} {dealer : P}
    (u : UnknownQuorumsProtocol P S M V dealer) :
    IsLocalQuorumProtocol u.toKnownQuorumsProtocol := by
  rw [isLocalQuorumProtocol_iff]
  intro ℚ₁ ℚ₂ p hp
  refine ⟨by simp only [toKnownQuorumsProtocol, hp],
    by simp only [toKnownQuorumsProtocol, hp],
    fun hpd => by subst hpd; simp only [toKnownQuorumsProtocol, hp, and_self],
    by simp only [toKnownQuorumsProtocol, hp],
    by simp only [toKnownQuorumsProtocol, hp],
    by simp only [toKnownQuorumsProtocol, hp]⟩

/-! ### Definition 3.6 (`def:consistent-broadcast`): Asymmetric consistent broadcast -/

/-- Structural at-most-once delivery (Integrity) holds for every `AsyncByzantine.Protocol`
because `ProcState.out` is write-once (`omega_procDecided_stable`). -/
theorem protocol_integrity_at_most_once {P S M V : Type*} {dealer : P}
    [DecidableEq P] [DecidableEq M]
    (π : Protocol P S M V dealer) {F : Finset P}
    {ss : ωSequence (State P S M V)} {xs : ωSequence (Action P M)}
    (hexec : (π.lts F).OmegaExecution ss xs)
    {p : P} {k₁ k₂ : ℕ} {m₁ m₂ : V}
    (h₁ : (ss k₁).ProcDecided p m₁) (h₂ : (ss k₂).ProcDecided p m₂) :
    m₁ = m₂ := by
  have hm₁ := π.omega_procDecided_stable hexec (le_max_left k₁ k₂) h₁
  have hm₂ := π.omega_procDecided_stable hexec (le_max_right k₁ k₂) h₂
  exact Option.some.inj (hm₁.symm.trans hm₂)

/-- Depth-characterized asymmetric Byzantine consistent broadcast $\mathrm{CB}[d]$
(Definition 3.6, `main.tex:474-481`): Validity, Consistency, and Integrity for all processes
of depth at least `d`. -/
structure SolvesAsymmetricCB {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    (π : Protocol P S M V dealer) (ℚ : AsymmetricQuorum P) (d : ℕ) : Prop where
  /-- Validity: if a correct sender broadcasts `m`, then every process with depth `d` eventually
  delivers `m` in every admissible run. -/
  validity : ∀ (F : Finset P), dealer ∉ F →
    ∀ (m : V) (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)),
      π.AdmissibleRun F (some m) ss xs → ∀ p, HasDepth ℚ F d p → ∃ k, (ss k).ProcDecided p m
  /-- Consistency: if two processes with depth `d` deliver `m₁` and `m₂`, then `m₁ = m₂`. -/
  consistency : ∀ (F : Finset P) (input : Option V) (s : State P S M V),
    π.Reachable F input s → ∀ p q, HasDepth ℚ F d p → HasDepth ℚ F d q →
      ∀ m₁ m₂, s.ProcDecided p m₁ → s.ProcDecided q m₂ → m₁ = m₂
  /-- Integrity: every process with depth `d` delivers at most one value along any
  admissible run. -/
  integrity : ∀ (F : Finset P) (input : Option V)
    (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)),
    π.AdmissibleRun F input ss xs → ∀ p, HasDepth ℚ F d p →
      ∀ k₁ k₂ m₁ m₂, (ss k₁).ProcDecided p m₁ → (ss k₂).ProcDecided p m₂ → m₁ = m₂

/-- Admissible-run consistency across arbitrary time steps `k₁, k₂` follows from reachable-state
consistency. -/
theorem SolvesAsymmetricCB.consistency_admissible {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    {π : Protocol P S M V dealer} {ℚ : AsymmetricQuorum P} {d : ℕ}
    (h : SolvesAsymmetricCB π ℚ d) {F : Finset P} {input : Option V}
    {ss : ωSequence (State P S M V)} {xs : ωSequence (Action P M)}
    (ha : π.AdmissibleRun F input ss xs)
    {p q : P} (hp : HasDepth ℚ F d p) (hq : HasDepth ℚ F d q)
    {k₁ k₂ : ℕ} {m₁ m₂ : V}
    (h₁ : (ss k₁).ProcDecided p m₁) (h₂ : (ss k₂).ProcDecided q m₂) :
    m₁ = m₂ := by
  let k := max k₁ k₂
  exact h.consistency F input (ss k) (π.admissibleRun_reachable ha k) p q hp hq m₁ m₂
    (π.omega_procDecided_stable ha.2.1 (le_max_left k₁ k₂) h₁)
    (π.omega_procDecided_stable ha.2.1 (le_max_right k₁ k₂) h₂)

/-- Solving $\mathrm{CB}[d_1]$ implies solving $\mathrm{CB}[d_2]$ for every $d_2 \ge d_1$. -/
theorem SolvesAsymmetricCB.mono_depth {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    {π : Protocol P S M V dealer} {ℚ : AsymmetricQuorum P} {d₁ d₂ : ℕ}
    (h : SolvesAsymmetricCB π ℚ d₁) (hle : d₁ ≤ d₂) :
    SolvesAsymmetricCB π ℚ d₂ where
  validity F hd m ss xs ha p hp := h.validity F hd m ss xs ha p (hp.mono hle)
  consistency F input s hr p q hp hq := h.consistency F input s hr p q (hp.mono hle) (hq.mono hle)
  integrity F input ss xs ha p hp := h.integrity F input ss xs ha p (hp.mono hle)

/-! ### Authenticated-echo consistent broadcast solving $\mathrm{CB}[1]$ (unknown quorums) -/

/-- Message type for authenticated-echo consistent broadcast (`send` from sender, `echo` from
all processes). -/
inductive EchoCBMsg (V : Type*) where
  /-- Initial broadcast message from the sender. -/
  | send (v : V)
  /-- Echo vote endorsing value `v`. -/
  | echo (v : V)
  deriving DecidableEq

/-- Local state of a process in the authenticated-echo consistent broadcast protocol. -/
@[ext]
structure EchoCBState (P V : Type*) where
  /-- The unique value (if any) that this process has echoed. -/
  sentEcho : Option V
  /-- The first echoed value (if any) received from each process `q : P`. -/
  echoFrom : P → Option V

/-- Processes from which local state `st` has recorded an echo for value `v`. -/
def echoSenders {P V : Type*} [Fintype P] [DecidableEq V]
    (st : EchoCBState P V) (v : V) : Finset P :=
  Finset.univ.filter fun q => st.echoFrom q = some v

/-- Membership characterization for `echoSenders`. -/
theorem mem_echoSenders_iff {P V : Type*} [Fintype P] [DecidableEq V]
    {st : EchoCBState P V} {v : V} {q : P} :
    q ∈ echoSenders st v ↔ st.echoFrom q = some v := by
  simp only [echoSenders, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Initial local state for the echo consistent broadcast protocol. -/
def echoCBInit (P V : Type*) : EchoCBState P V where
  sentEcho := none
  echoFrom _ := none

/-- Local state transition for `echoCBUnknownProtocol`. -/
def echoCBNext {P V : Type*} [DecidableEq P] (dealer : P)
    (st : EchoCBState P V) (src : P) : EchoCBMsg V → EchoCBState P V
  | .send v =>
    if src = dealer ∧ st.sentEcho.isNone then { st with sentEcho := some v } else st
  | .echo v =>
    { st with echoFrom := fun q =>
        if q = src ∧ st.echoFrom src = none then some v else st.echoFrom q }

/-- Outgoing messages emitted by a process on receiving a message in `echoCBUnknownProtocol`. -/
def echoCBSend {P V : Type*} [Fintype P] [DecidableEq P] (dealer : P)
    (st : EchoCBState P V) (src : P) : EchoCBMsg V → Multiset (P × EchoCBMsg V)
  | .send v =>
    if src = dealer ∧ st.sentEcho.isNone then broadcastAll P (.echo v) else 0
  | .echo _ => 0

/-- Delivery condition for `echoCBUnknownProtocol`: deliver `v` as soon as echoes for `v` have
been received from all members of some local quorum `Q ∈ qs.quorums`. -/
def echoCBOut {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V] (dealer : P)
    (qs : QuorumSystem P) (st : EchoCBState P V) (src : P) : EchoCBMsg V → Option V
  | .send _ => none
  | .echo v =>
    let st' := echoCBNext dealer st src (.echo v)
    if ∃ Q ∈ qs.quorums, Q ⊆ echoSenders st' v then some v else none

/-- Authenticated-echo asymmetric consistent broadcast protocol operating purely in the
unknown-quorums setting (each process consults only its own local quorum system `qs`). -/
def echoCBUnknownProtocol (P V : Type*) [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) : UnknownQuorumsProtocol P (EchoCBState P V) (EchoCBMsg V) V dealer where
  init _ _ := echoCBInit P V
  initDealer _ _ := echoCBInit P V
  initMsgs _ _ := 0
  initDealerMsgs _
    | none => 0
    | some v => broadcastAll P (.send v)
  next _ _ ps src msg := echoCBNext dealer ps.state src msg
  send _ _ ps src msg := echoCBSend dealer ps.state src msg
  out _ qs ps src msg := echoCBOut dealer qs ps.state src msg

/-- Reachable-state invariant for `echoCBUnknownProtocol` instantiated on `ℚ`. -/
private def echoCBInv {P V : Type*} {dealer : P} (ℚ : AsymmetricQuorum P)
    (F : Finset P) (input : Option V) (s : State P (EchoCBState P V) (EchoCBMsg V) V) : Prop :=
  (∀ e ∈ s.msgs, e.src ∉ F) ∧
  (∀ e ∈ s.msgs, ∀ v : V, e.body = .echo v → (s.proc e.src).state.sentEcho = some v) ∧
  (∀ p ∉ F, ∀ r ∉ F, ∀ v : V,
    (s.proc p).state.echoFrom r = some v → (s.proc r).state.sentEcho = some v) ∧
  (∀ p ∉ F, ∀ v : V,
    s.ProcDecided p v → ∃ Q ∈ (ℚ p).quorums, ∀ q ∈ Q, (s.proc p).state.echoFrom q = some v) ∧
  (dealer ∉ F →
    (∀ e ∈ s.msgs, ∀ v : V, e.body = .send v → input = some v) ∧
    (∀ r ∉ F, ∀ v : V, (s.proc r).state.sentEcho = some v → input = some v))

private lemma echoCBNext_sentEcho_stable {P V : Type*} [DecidableEq P] {dealer : P}
    {st : EchoCBState P V} {src : P} {msg : EchoCBMsg V} {v : V}
    (h : st.sentEcho = some v) : (echoCBNext dealer st src msg).sentEcho = some v := by
  cases msg with
  | send w =>
    simp only [echoCBNext, h, Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte]
  | echo w => exact h

private lemma echoCBNext_echoFrom_stable {P V : Type*} [DecidableEq P] {dealer : P}
    {st : EchoCBState P V} {src q : P} {msg : EchoCBMsg V} {v : V}
    (h : st.echoFrom q = some v) : (echoCBNext dealer st src msg).echoFrom q = some v := by
  cases msg with
  | send w =>
    simp only [echoCBNext]
    split_ifs <;> exact h
  | echo w =>
    simp only [echoCBNext]
    split_ifs with hc
    · rw [hc.1] at h
      rw [hc.2] at h
      cases h
    · exact h

private lemma echoCBInv_start {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} (ℚ : AsymmetricQuorum P) (F : Finset P) (input : Option V) :
    echoCBInv (dealer := dealer) ℚ F input
      (((echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ).start F input) := by
  set π := (echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ
  have hmem_send : ∀ e ∈ (π.start F input).msgs,
      e.src = dealer ∧ dealer ∉ F ∧ ∃ v, input = some v ∧ e.body = .send v := by
    intro e he
    simp only [Protocol.start, Protocol.initSend, π, UnknownQuorumsProtocol.toKnownQuorumsProtocol,
      echoCBUnknownProtocol, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ, true_and] at he
    obtain ⟨p, hp⟩ := he
    split_ifs at hp with hpF hpd
    · simp at hp
    · subst hpd
      cases input with
      | none => simp at hp
      | some v =>
        obtain ⟨qm, hqm, rfl⟩ := Multiset.mem_map.mp hp
        obtain ⟨q, _, rfl⟩ := Multiset.mem_map.mp hqm
        exact ⟨rfl, hpF, v, rfl, rfl⟩
    · simp at hp
  refine ⟨fun e he => (hmem_send e he).1 ▸ (hmem_send e he).2.1,
    fun e he v hv => ?_,
    fun p _ r _ v hv => by
      simp [Protocol.start, Protocol.initState, π, UnknownQuorumsProtocol.toKnownQuorumsProtocol,
        echoCBUnknownProtocol, echoCBInit] at hv,
    fun p _ v hv => by simp [State.ProcDecided, Protocol.start] at hv,
    fun _ => ⟨fun e he v hv => ?_, fun r _ v hv => by
      simp [Protocol.start, Protocol.initState, π, UnknownQuorumsProtocol.toKnownQuorumsProtocol,
        echoCBUnknownProtocol, echoCBInit] at hv⟩⟩
  · obtain ⟨_, _, w, _, hw⟩ := hmem_send e he
    rw [hw] at hv
    cases hv
  · obtain ⟨_, _, w, hinput, hw⟩ := hmem_send e he
    rw [hw] at hv
    cases hv
    exact hinput

private lemma echoCBInv_tr {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} (ℚ : AsymmetricQuorum P) (F : Finset P) (input : Option V) :
    (((echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ).lts F).TrInv
      (echoCBInv (dealer := dealer) ℚ F input) := by
  set π := (echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ
  intro s a s' htr hinv
  obtain ⟨hsrc, hecho_msg, hecho_from, hdec, hhon_send⟩ := hinv
  have hcore : ∀ {src dest : P} {body : EchoCBMsg V}
      {msgsBase : Multiset (Envelope P (EchoCBMsg V))},
      (∀ e ∈ msgsBase, e ∈ s.msgs) →
      dest ∉ F →
      (∀ v, body = .echo v → src ∉ F → (s.proc src).state.sentEcho = some v) →
      (dealer ∉ F → ∀ v, body = .send v → src = dealer → input = some v) →
      echoCBInv (dealer := dealer) ℚ F input (π.recvCore src dest body msgsBase s) := by
    intro src dest body msgsBase hbase hdest hbody_echo hbody_send
    have hsent_mono : ∀ r v, (s.proc r).state.sentEcho = some v →
        ((π.recvCore src dest body msgsBase s).proc r).state.sentEcho = some v := by
      intro r v hr
      simp only [Protocol.recvCore, Protocol.updateProc, π,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
      by_cases hrd : r = dest
      · subst hrd
        simp only [↓reduceIte]
        exact echoCBNext_sentEcho_stable hr
      · simp only [hrd, ↓reduceIte]
        exact hr
    have hfrom_mono : ∀ p q v, (s.proc p).state.echoFrom q = some v →
        ((π.recvCore src dest body msgsBase s).proc p).state.echoFrom q = some v := by
      intro p q v hpq
      simp only [Protocol.recvCore, Protocol.updateProc, π,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
      by_cases hpd : p = dest
      · subst hpd
        simp only [↓reduceIte]
        exact echoCBNext_echoFrom_stable hpq
      · simp only [hpd, ↓reduceIte]
        exact hpq
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro e he
      simp only [Protocol.recvCore, Multiset.mem_add, Multiset.mem_map] at he
      rcases he with he | ⟨qm, _, rfl⟩
      · exact hsrc e (hbase e he)
      · exact hdest
    · intro e he v hv
      simp only [Protocol.recvCore, Multiset.mem_add, Multiset.mem_map] at he
      rcases he with he | ⟨qm, hqm, rfl⟩
      · exact hsent_mono e.src v (hecho_msg e (hbase e he) v hv)
      · simp only [tagSender_src, tagSender_body] at hv ⊢
        simp only [π, UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hqm
        cases body with
        | send w =>
          simp only [echoCBSend] at hqm
          split_ifs at hqm with hc
          · obtain ⟨q, _, hqeq⟩ := Multiset.mem_map.mp hqm
            have hvw : w = v := by
              have := congrArg Prod.snd hqeq
              rw [hv] at this
              exact EchoCBMsg.echo.inj this
            subst hvw
            simp only [Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
              UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol, echoCBNext,
              hc, and_self]
          · simp at hqm
        | echo w => simp [echoCBSend] at hqm
    · intro p hp r hr v hv
      simp only [Protocol.recvCore, Protocol.updateProc, π,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hv
      by_cases hpd : p = dest
      · subst hpd
        simp only [↓reduceIte] at hv
        cases body with
        | send w =>
          simp only [echoCBNext] at hv
          split_ifs at hv
          · exact hsent_mono r v (hecho_from p hp r hr v hv)
          · exact hsent_mono r v (hecho_from p hp r hr v hv)
        | echo w =>
          simp only [echoCBNext] at hv
          split_ifs at hv with hc
          · obtain ⟨rfl, _⟩ := hc
            obtain rfl := (Option.some.inj hv).symm
            exact hsent_mono r v (hbody_echo v rfl hr)
          · exact hsent_mono r v (hecho_from p hp r hr v hv)
      · simp only [hpd, ↓reduceIte] at hv
        exact hsent_mono r v (hecho_from p hp r hr v hv)
    · intro p hp v hv
      simp only [State.ProcDecided, Protocol.recvCore, Protocol.updateProc, π,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hv
      by_cases hpd : p = dest
      · subst hpd
        simp only [↓reduceIte] at hv
        cases hcur : (s.proc p).out with
        | none =>
          simp only [hcur, Option.isNone_none, ↓reduceIte] at hv
          cases body with
          | send w => simp [echoCBOut] at hv
          | echo w =>
            simp only [echoCBOut] at hv
            split_ifs at hv with hq
            · obtain rfl := Option.some.inj hv
              obtain ⟨Q, hQ, hQsub⟩ := hq
              refine ⟨Q, hQ, fun q hqQ => ?_⟩
              have hqmem := mem_echoSenders_iff.mp (hQsub hqQ)
              simpa only [Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
                UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] using hqmem
        | some v' =>
          simp only [hcur, Option.isNone_some, Bool.false_eq_true, ↓reduceIte] at hv
          obtain rfl := Option.some.inj hv
          obtain ⟨Q, hQ, hQmem⟩ := hdec p hp v' hcur
          exact ⟨Q, hQ, fun q hqQ => hfrom_mono p q v' (hQmem q hqQ)⟩
      · simp only [hpd, ↓reduceIte] at hv
        obtain ⟨Q, hQ, hQmem⟩ := hdec p hp v (by simpa only [State.ProcDecided] using hv)
        exact ⟨Q, hQ, fun q hqQ => hfrom_mono p q v (hQmem q hqQ)⟩
    · intro hd
      obtain ⟨hsend_msg, hsent_val⟩ := hhon_send hd
      constructor
      · intro e he v hv
        simp only [Protocol.recvCore, Multiset.mem_add, Multiset.mem_map] at he
        rcases he with he | ⟨qm, hqm, rfl⟩
        · exact hsend_msg e (hbase e he) v hv
        · simp only [tagSender_body] at hv
          simp only [π, UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hqm
          cases body with
          | send w =>
            simp only [echoCBSend] at hqm
            split_ifs at hqm with hc
            · obtain ⟨q, _, hqeq⟩ := Multiset.mem_map.mp hqm
              have := congrArg Prod.snd hqeq
              rw [hv] at this
              cases this
            · simp at hqm
          | echo w => simp [echoCBSend] at hqm
      · intro r hr v hv
        simp only [Protocol.recvCore, Protocol.updateProc, π,
          UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hv
        by_cases hrd : r = dest
        · subst hrd
          simp only [↓reduceIte] at hv
          cases body with
          | send w =>
            simp only [echoCBNext] at hv
            split_ifs at hv with hc
            · obtain rfl := (Option.some.inj hv).symm
              exact hbody_send hd v rfl hc.1
            · exact hsent_val r hr v hv
          | echo w => exact hsent_val r hr v hv
        · simp only [hrd, ↓reduceIte] at hv
          exact hsent_val r hr v hv
  cases a with
  | deliver e =>
    obtain ⟨hemem, hedest, rfl⟩ := htr
    exact hcore (fun _ => Multiset.mem_of_mem_erase) hedest
      (fun v hv _ => hecho_msg e hemem v hv)
      (fun hd v hv _ => (hhon_send hd).1 e hemem v hv)
  | byzRecv src dest body =>
    obtain ⟨hsrcF, hdest, rfl⟩ := htr
    exact hcore (fun _ => id) hdest
      (fun _ _ hnotF => absurd hsrcF hnotF)
      (fun hd _ _ heqd => absurd (heqd ▸ hsrcF) hd)
  | stutter =>
    exact htr ▸ ⟨hsrc, hecho_msg, hecho_from, hdec, hhon_send⟩

private lemma echoCBInv_reachable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {ℚ : AsymmetricQuorum P} {F : Finset P} {input : Option V}
    {s : State P (EchoCBState P V) (EchoCBMsg V) V}
    (hr : ((echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ).Reachable F input s) :
    echoCBInv (dealer := dealer) ℚ F input s := by
  obtain ⟨xl, hxl⟩ := hr
  exact LTS.mtrInv_of_trInv (echoCBInv_tr ℚ F input) _ _ _ hxl (echoCBInv_start ℚ F input)

/-- Stability of `echoFrom` along any execution of `echoCBUnknownProtocol`. -/
private lemma echoCB_omega_echoFrom_stable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {ℚ : AsymmetricQuorum P} {F : Finset P}
    {ss : ωSequence (State P (EchoCBState P V) (EchoCBMsg V) V)}
    {xs : ωSequence (Action P (EchoCBMsg V))}
    (hexec : (((echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ).lts F).OmegaExecution
      ss xs)
    {k j : ℕ} (hkj : k ≤ j) {p q : P} {v : V}
    (h : ((ss k).proc p).state.echoFrom q = some v) :
    ((ss j).proc p).state.echoFrom q = some v := by
  induction j, hkj using Nat.le_induction with
  | base => exact h
  | succ j _ ih =>
    have htr := hexec j
    cases hxj : xs j with
    | deliver e =>
      rw [hxj] at htr
      obtain ⟨_, _, hnext⟩ := htr
      rw [hnext]
      simp only [Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
      by_cases hpe : p = e.dest
      · subst hpe
        simp only [↓reduceIte]
        exact echoCBNext_echoFrom_stable ih
      · simp only [hpe, ↓reduceIte]
        exact ih
    | byzRecv src dest body =>
      rw [hxj] at htr
      obtain ⟨_, _, hnext⟩ := htr
      rw [hnext]
      simp only [Protocol.recvByz, Protocol.recvCore, Protocol.updateProc,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
      by_cases hpd : p = dest
      · subst hpd
        simp only [↓reduceIte]
        exact echoCBNext_echoFrom_stable ih
      · simp only [hpd, ↓reduceIte]
        exact ih
    | stutter =>
      rw [hxj] at htr
      exact htr ▸ ih

/-- Main protocol realization theorem: on every $B^3$-satisfying canonical asymmetric quorum
system `ℚ`, the unknown-quorums authenticated-echo protocol `echoCBUnknownProtocol` solves
depth-1 asymmetric Byzantine consistent broadcast $\mathrm{CB}[1]$ (Definition 3.6 and Table 1,
`main.tex:474-498`), using Corollary 4.1 (`not_inter_subset_of_hasDepth_one`) for Consistency. -/
theorem solvesAsymmetricCB_echo_one {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    SolvesAsymmetricCB
      ((echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ) ℚ 1 := by
  set π := (echoCBUnknownProtocol P V dealer).toKnownQuorumsProtocol ℚ
  refine ⟨?_, ?_, ?_⟩
  · -- Validity
    intro F hd m ss xs ha p hp
    obtain ⟨hpF, Q, hQ, hQdisj⟩ := hasDepth_one_iff_exists_disjoint.mp hp
    have hQne : Q.Nonempty := by
      simpa only [Finset.inter_self] using hb3.inter_nonempty hQ hQ
    -- Step 1: every q ∈ Q eventually has ⟨q, p, .echo m⟩ delivered to p.
    have hdeliv_echo : ∀ q ∈ Q, ∃ j : ℕ, xs j = .deliver ⟨q, p, .echo m⟩ := by
      intro q hqQ
      have hqF : q ∉ F := Finset.disjoint_left.mp hQdisj hqQ
      -- Sender's initial .send m envelope to q is in (ss 0).msgs.
      have hsend0 : (⟨dealer, q, .send m⟩ : Envelope P (EchoCBMsg V)) ∈ (ss 0).msgs := by
        rw [ha.1]
        refine Multiset.mem_bind.mpr ⟨dealer, Finset.mem_univ dealer, ?_⟩
        simp only [hd, ↓reduceIte, Protocol.initSend, π,
          UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
        exact mem_broadcastAll_tag dealer q (EchoCBMsg.send m)
      -- By fairness, q delivers ⟨dealer, q, .send m⟩ at some step kq.
      obtain ⟨kq, _, hkq⟩ := ha.2.2 ⟨dealer, q, .send m⟩ hqF 0 hsend0
      -- Therefore q has sentEcho = some m at step kq + 1.
      have hsent_kq : ((ss (kq + 1)).proc q).state.sentEcho = some m := by
        have htr := ha.2.1 kq
        rw [hkq] at htr
        obtain ⟨_, _, hnext⟩ := htr
        rw [hnext]
        simp only [Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
          UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol, echoCBNext]
        cases hcur : ((ss kq).proc q).state.sentEcho with
        | none => simp only [Option.isNone_none, and_self, ↓reduceIte]
        | some v =>
          have hinv := echoCBInv_reachable (π.admissibleRun_reachable ha kq)
          have hvm := Option.some.inj ((hinv.2.2.2.2 hd).2 q hqF v hcur)
          subst hvm
          simp only [Option.isNone_some, Bool.false_eq_true, and_false, ↓reduceIte, hcur]
      -- Find the earliest step k₀ where q's sentEcho is `some m`.
      classical
      have hex_sent : ∃ k, ((ss k).proc q).state.sentEcho = some m := ⟨kq + 1, hsent_kq⟩
      let k₀ := Nat.find hex_sent
      have hk₀_spec : ((ss k₀).proc q).state.sentEcho = some m := Nat.find_spec hex_sent
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, ha.1] at hk₀_spec
        simp [Protocol.start, Protocol.initState, π, UnknownQuorumsProtocol.toKnownQuorumsProtocol,
          echoCBUnknownProtocol, echoCBInit] at hk₀_spec
      obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk₀_pos)
      have hprev_ne : ((ss k').proc q).state.sentEcho ≠ some m :=
        Nat.find_min hex_sent (show k' < k₀ by omega)
      have hprev_none : ((ss k').proc q).state.sentEcho = none := by
        cases hcur : ((ss k').proc q).state.sentEcho with
        | none => rfl
        | some v =>
          have hinv := echoCBInv_reachable (π.admissibleRun_reachable ha k')
          have hvm := Option.some.inj ((hinv.2.2.2.2 hd).2 q hqF v hcur)
          exact absurd (hvm ▸ hcur) hprev_ne
      -- At step k', q transitions sentEcho from none to some m, emitting ⟨q, p, .echo m⟩.
      have hecho_mem : (⟨q, p, .echo m⟩ : Envelope P (EchoCBMsg V)) ∈ (ss (k' + 1)).msgs := by
        have htr := ha.2.1 k'
        have hpost : ((ss (k' + 1)).proc q).state.sentEcho = some m := by
          rw [show k' + 1 = k₀ from hk'.symm]
          exact hk₀_spec
        have hstep_emit : ∀ {src dest : P} {body : EchoCBMsg V}
            {msgsBase : Multiset (Envelope P (EchoCBMsg V))},
            ss (k' + 1) = π.recvCore src dest body msgsBase (ss k') →
            (⟨q, p, .echo m⟩ : Envelope P (EchoCBMsg V)) ∈ (ss (k' + 1)).msgs := by
          intro src dest body msgsBase hnext
          rw [hnext] at hpost ⊢
          simp only [Protocol.recvCore, Protocol.updateProc, π,
            UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] at hpost
          by_cases hqd : q = dest
          · subst hqd
            simp only [↓reduceIte] at hpost
            cases body with
            | send w =>
              simp only [echoCBNext, hprev_none, Option.isNone_none, and_true] at hpost
              split_ifs at hpost with hsd
              · obtain rfl := (Option.some.inj hpost).symm
                simp only [Protocol.recvCore, Multiset.mem_add, π,
                  UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol, echoCBSend,
                  hsd, hprev_none, Option.isNone_none, and_self, ↓reduceIte]
                exact Or.inr (mem_broadcastAll_tag q p (EchoCBMsg.echo m))
              · rw [hprev_none] at hpost; cases hpost
            | echo w =>
              simp only [echoCBNext, hprev_none] at hpost; cases hpost
          · simp only [hqd, ↓reduceIte, hprev_none] at hpost; cases hpost
        cases hxk : xs k' with
        | deliver e =>
          rw [hxk] at htr
          exact hstep_emit htr.2.2
        | byzRecv src dest body =>
          rw [hxk] at htr
          exact hstep_emit htr.2.2
        | stutter =>
          rw [hxk] at htr
          rw [htr, hprev_none] at hpost
          cases hpost
      -- By fairness, p eventually delivers ⟨q, p, .echo m⟩.
      obtain ⟨j, _, hj⟩ := ha.2.2 ⟨q, p, .echo m⟩ hpF (k' + 1) hecho_mem
      exact ⟨j, hj⟩
    -- Step 2: pick the last delivery step j* among q ∈ Q.
    classical
    have hex_j : ∀ q : P, ∃ j : ℕ, q ∈ Q → xs j = .deliver ⟨q, p, .echo m⟩ := fun q =>
      if hq : q ∈ Q then (hdeliv_echo q hq).imp fun _ h _ => h else ⟨0, fun h => absurd h hq⟩
    choose jOf hjOf using hex_j
    obtain ⟨qStar, hqStarQ, hqStarMax⟩ := Finset.exists_max_image Q jOf hQne
    set jStar := jOf qStar
    -- After every j_q + 1, p has recorded echoFrom q = some m.
    have hechofrom_after : ∀ q ∈ Q, ((ss (jOf q + 1)).proc p).state.echoFrom q = some m := by
      intro q hqQ
      have htr := ha.2.1 (jOf q)
      rw [hjOf q hqQ] at htr
      obtain ⟨_, _, hnext⟩ := htr
      rw [hnext]
      simp only [Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
        UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol, echoCBNext]
      split_ifs with hnone
      · rfl
      · cases hcur : ((ss (jOf q)).proc p).state.echoFrom q with
        | none => exact absurd ⟨trivial, hcur⟩ hnone
        | some v =>
          have hinv := echoCBInv_reachable (π.admissibleRun_reachable ha (jOf q))
          have hqF : q ∉ F := Finset.disjoint_left.mp hQdisj hqQ
          have hsent := hinv.2.2.1 p hpF q hqF v hcur
          have hvm := Option.some.inj ((hinv.2.2.2.2 hd).2 q hqF v hsent)
          exact congrArg some hvm.symm
    -- Step 3: at step jStar, p receives ⟨qStar, p, .echo m⟩ and delivers m at jStar + 1.
    refine ⟨jStar + 1, ?_⟩
    have htr := ha.2.1 jStar
    have hxs_star : xs jStar = .deliver ⟨qStar, p, .echo m⟩ := hjOf qStar hqStarQ
    rw [hxs_star] at htr
    obtain ⟨_, _, hnext⟩ := htr
    rw [State.ProcDecided, hnext]
    simp only [Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
      UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol]
    cases hout : ((ss jStar).proc p).out with
    | some v =>
      -- If p already delivered v, honest-sender integrity implies v = m.
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte]
      have hinv := echoCBInv_reachable (π.admissibleRun_reachable ha jStar)
      obtain ⟨Q', hQ', hQ'echo⟩ := hinv.2.2.2.1 p hpF v hout
      have hnot_sub := not_inter_subset_of_hasDepth_one hb3 hp hp hQ' hQ
      have hex_r : ∃ r ∈ Q' ∩ Q, r ∉ F := by
        by_contra hno
        push Not at hno
        exact hnot_sub hno
      obtain ⟨r, hr, hrF⟩ := hex_r
      have hsent := hinv.2.2.1 p hpF r hrF v (hQ'echo r (Finset.mem_inter.mp hr).1)
      have hvm := Option.some.inj ((hinv.2.2.2.2 hd).2 r hrF v hsent)
      exact congrArg some hvm.symm
    | none =>
      simp only [Option.isNone_none, ↓reduceIte, echoCBOut]
      have hQsub : Q ⊆
          echoSenders (echoCBNext dealer ((ss jStar).proc p).state qStar (.echo m)) m := by
        intro q hqQ
        rw [mem_echoSenders_iff]
        by_cases hqq : q = qStar
        · subst hqq
          have hstar := hechofrom_after q hqQ
          change ((ss (jStar + 1)).proc p).state.echoFrom q = some m at hstar
          rw [hnext] at hstar
          simpa only [Protocol.recvHonest, Protocol.recvCore, Protocol.updateProc, ↓reduceIte, π,
            UnknownQuorumsProtocol.toKnownQuorumsProtocol, echoCBUnknownProtocol] using hstar
        · have hj_ne : jOf q ≠ jStar := by
            intro heq
            have h1 := hjOf q hqQ
            rw [heq, hxs_star] at h1
            have h2 := Action.deliver.inj h1
            exact hqq (congrArg Envelope.src h2).symm
          have hj_lt : jOf q < jStar := Nat.lt_of_le_of_ne (hqStarMax q hqQ) hj_ne
          have hst := echoCB_omega_echoFrom_stable ha.2.1 (Nat.succ_le_of_lt hj_lt)
            (hechofrom_after q hqQ)
          exact echoCBNext_echoFrom_stable hst
      have hexQ : ∃ Q₀ ∈ (ℚ p).quorums,
          Q₀ ⊆ echoSenders (echoCBNext dealer ((ss jStar).proc p).state qStar (.echo m)) m :=
        ⟨Q, hQ, hQsub⟩
      simp only [hexQ, ↓reduceIte]
  · -- Consistency (using Corollary 4.1 `not_inter_subset_of_hasDepth_one`)
    intro F input s hr p q hp hq m₁ m₂ hm₁ hm₂
    have hinv := echoCBInv_reachable hr
    obtain ⟨Q₁, hQ₁, hQ₁echo⟩ := hinv.2.2.2.1 p hp.correct m₁ hm₁
    obtain ⟨Q₂, hQ₂, hQ₂echo⟩ := hinv.2.2.2.1 q hq.correct m₂ hm₂
    have hnot_sub := not_inter_subset_of_hasDepth_one hb3 hp hq hQ₁ hQ₂
    have hex_r : ∃ r ∈ Q₁ ∩ Q₂, r ∉ F := by
      by_contra hno
      push Not at hno
      exact hnot_sub hno
    obtain ⟨r, hr_int, hrF⟩ := hex_r
    obtain ⟨hrQ₁, hrQ₂⟩ := Finset.mem_inter.mp hr_int
    have h1 := hinv.2.2.1 p hp.correct r hrF m₁ (hQ₁echo r hrQ₁)
    have h2 := hinv.2.2.1 q hq.correct r hrF m₂ (hQ₂echo r hrQ₂)
    exact Option.some.inj (h1.symm.trans h2)
  · -- Integrity
    intro F input ss xs ha p _ k₁ k₂ m₁ m₂ h₁ h₂
    exact protocol_integrity_at_most_once π ha.2.1 h₁ h₂

/-! ### Section 5 (`sec:impact-known`): Known-quorums protocol compilation via $\mathcal{DC}$ -/

/-- Symmetric Byzantine consistent broadcast specification with respect to a fail-prone family
`ℱ`: Validity, Consistency, and Integrity hold for **all** correct processes (`p ∉ F`) whenever
`F ∈ ℱ` (`main.tex:472, 678`). -/
structure SolvesSymmetricCB {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    (π : Protocol P S M V dealer) (ℱ : Set (Finset P)) : Prop where
  /-- Validity for every correct process under every `F ∈ ℱ`. -/
  validity : ∀ F ∈ ℱ, dealer ∉ F →
    ∀ (m : V) (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)),
      π.AdmissibleRun F (some m) ss xs → ∀ p ∉ F, ∃ k, (ss k).ProcDecided p m
  /-- Consistency across all correct processes under every `F ∈ ℱ`. -/
  consistency : ∀ F ∈ ℱ, ∀ (input : Option V) (s : State P S M V),
    π.Reachable F input s → ∀ p ∉ F, ∀ q ∉ F,
      ∀ m₁ m₂, s.ProcDecided p m₁ → s.ProcDecided q m₂ → m₁ = m₂
  /-- Integrity for every correct process under every `F ∈ ℱ`. -/
  integrity : ∀ F ∈ ℱ, ∀ (input : Option V)
    (ss : ωSequence (State P S M V)) (xs : ωSequence (Action P M)),
    π.AdmissibleRun F input ss xs → ∀ p ∉ F,
      ∀ k₁ k₂ m₁ m₂, (ss k₁).ProcDecided p m₁ → (ss k₂).ProcDecided p m₂ → m₁ = m₂

/-- Compiling a symmetric protocol family `sym : QuorumSystem P → Protocol ...` through
`compilerDC` yields a protocol in the known-quorums setting (Section 5, `main.tex:678`). -/
def compileSymmetricProtocol {P S M V : Type*} {dealer : P} [Fintype P] [DecidableEq P]
    (sym : QuorumSystem P → Protocol P S M V dealer) :
    KnownQuorumsProtocol P S M V dealer :=
  fun ℚ => sym (compilerDC ℚ)

/-- Section 5 (`sec:impact-known`, `main.tex:678`): if `sym` solves symmetric consistent broadcast
for every `(qs, ℱ)` with `IsSymmetricBQS qs ℱ`, then `compileSymmetricProtocol sym` solves
symmetric consistent broadcast for **all** correct processes (including depth 0 and depth 1)
under every depth-2 failure scenario `F ∈ depthFailures ℚ 2` (using Lemma 4.2
`compilerDC_implements_C2`). -/
theorem compileSymmetricProtocol_solves_all_correct_depth_two {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    {sym : QuorumSystem P → Protocol P S M V dealer}
    (hsym : ∀ (qs : QuorumSystem P) (ℱ : Set (Finset P)),
      IsSymmetricBQS qs ℱ → SolvesSymmetricCB (sym qs) ℱ)
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    SolvesSymmetricCB (compileSymmetricProtocol sym ℚ)
      (depthFailures ℚ 2 : Set (Finset P)) :=
  hsym (compilerDC ℚ) (depthFailures ℚ 2 : Set (Finset P))
    (implementsCompiler_iff.mp compilerDC_implements_C2 ℚ hb3)

/-- Corollary of Section 5 compilation (`main.tex:678`): any symmetric consistent broadcast
protocol compiled via $\mathcal{DC}$ solves $\mathrm{CB}[2]$ on every $B^3$-satisfying canonical
asymmetric quorum system. -/
theorem compileSymmetricProtocol_solvesAsymmetricCB_two {P S M V : Type*} {dealer : P}
    [Fintype P] [DecidableEq P] [DecidableEq M]
    {sym : QuorumSystem P → Protocol P S M V dealer}
    (hsym : ∀ (qs : QuorumSystem P) (ℱ : Set (Finset P)),
      IsSymmetricBQS qs ℱ → SolvesSymmetricCB (sym qs) ℱ)
    {ℚ : AsymmetricQuorum P} (hb3 : SatisfiesB3Quorum ℚ) :
    SolvesAsymmetricCB (compileSymmetricProtocol sym ℚ) ℚ 2 := by
  have hcb := compileSymmetricProtocol_solves_all_correct_depth_two hsym hb3
  refine ⟨?_, ?_, ?_⟩
  · intro F hd m ss xs ha p hp
    have hF : F ∈ (depthFailures ℚ 2 : Set (Finset P)) :=
      Finset.mem_coe.mpr (mem_depthFailures_iff.mpr ⟨p, hp⟩)
    exact hcb.validity F hF hd m ss xs ha p hp.correct
  · intro F input s hr p q hp hq m₁ m₂ hm₁ hm₂
    have hF : F ∈ (depthFailures ℚ 2 : Set (Finset P)) :=
      Finset.mem_coe.mpr (mem_depthFailures_iff.mpr ⟨p, hp⟩)
    exact hcb.consistency F hF input s hr p hp.correct q hq.correct m₁ m₂ hm₁ hm₂
  · intro F input ss xs ha p hp k₁ k₂ m₁ m₂ h₁ h₂
    have hF : F ∈ (depthFailures ℚ 2 : Set (Finset P)) :=
      Finset.mem_coe.mpr (mem_depthFailures_iff.mpr ⟨p, hp⟩)
    exact hcb.integrity F hF input ss xs ha p hp.correct k₁ k₂ m₁ m₂ h₁ h₂

/-- Non-degenerate joint non-vacuity witness for `SolvesAsymmetricCB` and `UnknownQuorumsProtocol`
on the 5-process asymmetric system `example41Quorum` (with binary message space `Bool`). -/
theorem nonvacuity_solvesAsymmetricCB_example41 :
    IsLocalQuorumProtocol (echoCBUnknownProtocol (Fin 5) Bool 0).toKnownQuorumsProtocol ∧
      SolvesAsymmetricCB
        ((echoCBUnknownProtocol (Fin 5) Bool 0).toKnownQuorumsProtocol example41Quorum)
        example41Quorum 1 :=
  ⟨(echoCBUnknownProtocol (Fin 5) Bool 0).toKnownQuorumsProtocol_isLocal,
    solvesAsymmetricCB_echo_one 0 satisfiesB3Quorum_example41⟩

end Papers.arxiv_2607_04887
