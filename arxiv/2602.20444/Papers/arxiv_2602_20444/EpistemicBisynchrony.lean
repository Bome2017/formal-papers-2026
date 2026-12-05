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

public import Cslib.Foundations.Semantics.LTS.Bisimulation
public import Mathlib.Logic.Relation
import Mathlib.Data.Set.Basic

/-!
# Halpern–Moses Common Knowledge, Two Generals, and Bisynchrony (`arXiv:2602.20444`, §4 & §6)

This module formalizes the epistemic foundations, Two Generals impossibility, OAE Shannon Slot
bilateral reconciliation model, three-tier communication taxonomy (Asynchronous < Synchronous <
Bisynchronous), and Milner bisimulation symmetry from Paul Borrill's *"Circumventing the FLP
Impossibility Result with Open Atomic Ethernet"* (`arXiv:2602.20444`, §§4.1, 4.3, 4.4, 5, 6):

* **Halpern–Moses Interpreted Systems (`main.tex:317, 372`):** multi-agent runs, S5 knowledge
  `Knows` (`knows_K`, `knows_T`, `knows_4`, `knows_5`), iterated group knowledge `IterKnows`,
  common knowledge `CommonKnowledge`, the infinite-regress equivalence
  `commonKnowledge_iff_forall_iterKnows`, the fixed-point characterization
  `commonKnowledge_fixedPoint`, and the self-evidence induction rule `commonKnowledge_induction`.
* **Asynchronous Non-Gain & Two Generals Impossibility (`main.tex:317, 420, 424`):**
  * `asynchronous_commonKnowledge_time_invariant`: in any interleaving asynchronous system where
    each step leaves at least one agent's local view unchanged, common knowledge cannot be gained
    in finite time.
  * `twoGenerals_no_commonKnowledge`: over a lossy link (even with synchronized rounds), no
    deterministic protocol can ever attain common knowledge of `attack = true` in finite time.
* **Three-Tier Taxonomy & OAE Bisynchrony (`main.tex:307–317, 334–341, 355–383`):**
  * `oaeShannonSlot_isBisynchronous` and `oaeShannonSlot_commonKnowledge_outcome`: OAE Shannon
    Slot bilateral register reconciliation achieves bounded completion `Δ`, informative silence,
    bilateral resolution `(M, M)` vs `(∅, ∅)` (zero ambiguous intermediate ownership), and
    Halpern–Moses common knowledge of slot outcome at every slot boundary.
  * `bisynchronous_implies_synchronous` and `exists_synchronous_not_bisynchronous`: bisynchrony is
    strictly stronger than synchrony alone — an explicit synchronous unilateral-send link
    guarantees bounded delivery and informative silence yet exhibits asymmetric knowledge states
    (the sender knows it sent, not whether the receiver committed).
  * `oaeSwap_alice_bob_bisimilar`: Alice's and Bob's endpoint transition systems are bisimilar
    under `Cslib.LTS.Bisimilarity` (`main.tex:380`).

All proofs use strictly standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2602_20444

/-! ### Part A: Halpern–Moses Interpreted Systems and Common Knowledge (`main.tex:317, 372`) -/

/-- A Halpern–Moses interpreted system over agents `Agent`, global states `GState`, and local
views `LState`: each agent observes a local projection `localState i` of the global state, and
`runs` specifies the set of admissible infinite executions `ℕ → GState`. -/
@[ext]
structure EpistemicSystem (Agent GState LState : Type*) where
  /-- Local view of agent `i` in global state `g`. -/
  localState : Agent → GState → LState
  /-- Set of admissible infinite global-state runs. -/
  runs : Set (ℕ → GState)

/-- A space-time point `(run, time)` in an interpreted system. -/
@[ext]
structure EpistemicPoint (GState : Type*) where
  /-- Global-state execution trace. -/
  run : ℕ → GState
  /-- Discrete time step along `run`. -/
  time : ℕ

namespace EpistemicSystem

variable {Agent GState LState : Type*}

/-- A point `pt` is admissible in `sys` if its underlying run belongs to `sys.runs`. -/
def Admissible (sys : EpistemicSystem Agent GState LState) (pt : EpistemicPoint GState) : Prop :=
  pt.run ∈ sys.runs

/-- Agent `i` considers two admissible points `pt₁, pt₂` indistinguishable iff `i` has the same
local state at both points. -/
def Indist (sys : EpistemicSystem Agent GState LState) (i : Agent)
    (pt₁ pt₂ : EpistemicPoint GState) : Prop :=
  sys.Admissible pt₁ ∧ sys.Admissible pt₂ ∧
    sys.localState i (pt₁.run pt₁.time) = sys.localState i (pt₂.run pt₂.time)

/-- Group indistinguishability relation for a set of agents `G`: some agent `i ∈ G` cannot
distinguish `pt₁` from `pt₂`. -/
def GroupIndist (sys : EpistemicSystem Agent GState LState) (G : Set Agent)
    (pt₁ pt₂ : EpistemicPoint GState) : Prop :=
  ∃ i ∈ G, sys.Indist i pt₁ pt₂

/-- Epistemic knowledge operator `K_i φ`: `φ` holds at all points indistinguishable to agent `i`
from `pt`. -/
def Knows (sys : EpistemicSystem Agent GState LState) (i : Agent)
    (φ : EpistemicPoint GState → Prop) (pt : EpistemicPoint GState) : Prop :=
  ∀ pt', sys.Indist i pt pt' → φ pt'

/-- Mutual knowledge operator `E_G φ` ("everyone in `G` knows `φ`"). -/
def EveryoneKnows (sys : EpistemicSystem Agent GState LState) (G : Set Agent)
    (φ : EpistemicPoint GState → Prop) (pt : EpistemicPoint GState) : Prop :=
  ∀ i ∈ G, sys.Knows i φ pt

/-- Iterated mutual knowledge `E_G^n φ` ("everyone knows that everyone knows … `n` times"). -/
def IterKnows (sys : EpistemicSystem Agent GState LState) (G : Set Agent) :
    ℕ → (EpistemicPoint GState → Prop) → EpistemicPoint GState → Prop
  | 0, φ, pt => φ pt
  | n + 1, φ, pt => sys.EveryoneKnows G (sys.IterKnows G n φ) pt

/-- Common knowledge operator `C_G φ`: `φ` holds at every point reachable from `pt` along a finite
chain of group-indistinguishable points (`Relation.ReflTransGen (sys.GroupIndist G)`). -/
def CommonKnowledge (sys : EpistemicSystem Agent GState LState) (G : Set Agent)
    (φ : EpistemicPoint GState → Prop) (pt : EpistemicPoint GState) : Prop :=
  ∀ pt', Relation.ReflTransGen (sys.GroupIndist G) pt pt' → φ pt'

/-- `Indist i` is reflexive on admissible points. -/
theorem indist_refl (sys : EpistemicSystem Agent GState LState) (i : Agent)
    {pt : EpistemicPoint GState} (hadm : sys.Admissible pt) :
    sys.Indist i pt pt :=
  ⟨hadm, hadm, rfl⟩

/-- `Indist i` is symmetric. -/
theorem indist_symm (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {pt₁ pt₂ : EpistemicPoint GState} (h : sys.Indist i pt₁ pt₂) :
    sys.Indist i pt₂ pt₁ :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- `Indist i` is transitive. -/
theorem indist_trans (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {pt₁ pt₂ pt₃ : EpistemicPoint GState} (h₁ : sys.Indist i pt₁ pt₂) (h₂ : sys.Indist i pt₂ pt₃) :
    sys.Indist i pt₁ pt₃ :=
  ⟨h₁.1, h₂.2.1, h₁.2.2.trans h₂.2.2⟩

/-- S5 distribution axiom (K): knowledge distributes over implication. -/
theorem knows_K (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {φ ψ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState}
    (himp : sys.Knows i (fun p ↦ φ p → ψ p) pt) (hφ : sys.Knows i φ pt) :
    sys.Knows i ψ pt :=
  fun pt' hind ↦ himp pt' hind (hφ pt' hind)

/-- S5 truth axiom (T): what is known at an admissible point is true. -/
theorem knows_T (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {φ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState}
    (hadm : sys.Admissible pt) (hk : sys.Knows i φ pt) : φ pt :=
  hk pt (sys.indist_refl i hadm)

/-- S5 positive introspection (4): if agent `i` knows `φ`, then `i` knows that `i` knows `φ`. -/
theorem knows_4 (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {φ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState}
    (hk : sys.Knows i φ pt) : sys.Knows i (sys.Knows i φ) pt :=
  fun _ h₁ _ h₂ ↦ hk _ (sys.indist_trans h₁ h₂)

/-- S5 negative introspection (5): if agent `i` does not know `φ`, then `i` knows that `i` does
not know `φ`. -/
theorem knows_5 (sys : EpistemicSystem Agent GState LState) {i : Agent}
    {φ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState}
    (hnk : ¬ sys.Knows i φ pt) : sys.Knows i (fun p ↦ ¬ sys.Knows i φ p) pt :=
  fun _ h₁ hk' ↦ hnk fun _ h₂ ↦ hk' _ (sys.indist_trans (sys.indist_symm h₁) h₂)

/-- **Infinite-regress characterization of common knowledge** ([Halpern–Moses 1990];
`main.tex:317`): `C_G φ` holds at `pt` iff every finite level `E_G^n φ` of iterated mutual
knowledge holds at `pt`. -/
theorem commonKnowledge_iff_forall_iterKnows (sys : EpistemicSystem Agent GState LState)
    {G : Set Agent} {φ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState} :
    sys.CommonKnowledge G φ pt ↔ ∀ n, sys.IterKnows G n φ pt := by
  constructor
  · intro hck n
    induction n generalizing pt with
    | zero => exact hck pt Relation.ReflTransGen.refl
    | succ n ih =>
      intro i hi pt' hind
      exact ih fun pt'' hrt ↦ hck pt'' (Relation.ReflTransGen.head ⟨i, hi, hind⟩ hrt)
  · intro hall pt' hrt
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hall 0
    | head hstep _ ih =>
      obtain ⟨i, hi, hind⟩ := hstep
      exact ih fun n ↦ hall (n + 1) i hi _ hind

/-- **Fixed-point characterization of common knowledge** ([Halpern–Moses 1990]): `C_G φ` holds
iff `φ` holds and everyone in `G` knows `C_G φ`. -/
theorem commonKnowledge_fixedPoint (sys : EpistemicSystem Agent GState LState)
    {G : Set Agent} {φ : EpistemicPoint GState → Prop} {pt : EpistemicPoint GState} :
    sys.CommonKnowledge G φ pt ↔ φ pt ∧ sys.EveryoneKnows G (sys.CommonKnowledge G φ) pt := by
  constructor
  · intro hck
    refine ⟨hck pt Relation.ReflTransGen.refl, fun i hi pt' hind pt'' hrt ↦ ?_⟩
    exact hck pt'' (Relation.ReflTransGen.head ⟨i, hi, hind⟩ hrt)
  · rintro ⟨hφ, hek⟩ pt' hrt
    rcases Relation.ReflTransGen.cases_head hrt with rfl | ⟨pt₁, ⟨i, hi, hind⟩, hrest⟩
    · exact hφ
    · exact hek i hi pt₁ hind pt' hrest

/-- **Halpern–Moses Induction Rule:** if `ψ` implies `φ` and `ψ` is self-evident to group `G`
(`∀ p, ψ p → E_G ψ p`), then `ψ` implies common knowledge `C_G φ`. -/
theorem commonKnowledge_induction (sys : EpistemicSystem Agent GState LState)
    {G : Set Agent} {ψ φ : EpistemicPoint GState → Prop}
    (himp : ∀ p, ψ p → φ p) (hself : ∀ p, ψ p → sys.EveryoneKnows G ψ p)
    {pt : EpistemicPoint GState} (hψ : ψ pt) :
    sys.CommonKnowledge G φ pt := by
  intro pt' hrt
  have hψ' : ψ pt' := by
    induction hrt using Relation.ReflTransGen.head_induction_on with
    | refl => exact hψ
    | head hstep _ ih =>
      obtain ⟨i, hi, hind⟩ := hstep
      exact ih (hself _ hψ i hi _ hind)
  exact himp pt' hψ'

/-- **Asynchronous Non-Gain of Common Knowledge** ([Halpern–Moses 1990], §6; `main.tex:317`):
in any asynchronous interleaving system where every step `t → t + 1` preserves at least one
agent's local view in `G` (no simultaneous joint transitions), common knowledge is invariant in
time along every admissible run: `C_G φ` holds at `(r, t)` iff it already held at `(r, 0)`. -/
theorem asynchronous_commonKnowledge_time_invariant (sys : EpistemicSystem Agent GState LState)
    {G : Set Agent}
    (hasync : ∀ r ∈ sys.runs, ∀ t : ℕ,
      ∃ i ∈ G, sys.localState i (r (t + 1)) = sys.localState i (r t))
    {r : ℕ → GState} (hr : r ∈ sys.runs) (t : ℕ) (φ : EpistemicPoint GState → Prop) :
    sys.CommonKnowledge G φ ⟨r, t⟩ ↔ sys.CommonKnowledge G φ ⟨r, 0⟩ := by
  have hreach_fwd : ∀ k, Relation.ReflTransGen (sys.GroupIndist G) ⟨r, 0⟩ ⟨r, k⟩ := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      obtain ⟨i, hi, heq⟩ := hasync r hr k
      exact ih.tail ⟨i, hi, show sys.Admissible ⟨r, k⟩ from hr,
        show sys.Admissible ⟨r, k + 1⟩ from hr, heq.symm⟩
  have hreach_bwd : ∀ k, Relation.ReflTransGen (sys.GroupIndist G) ⟨r, k⟩ ⟨r, 0⟩ := by
    intro k
    induction k with
    | zero => exact Relation.ReflTransGen.refl
    | succ k ih =>
      obtain ⟨i, hi, heq⟩ := hasync r hr k
      exact Relation.ReflTransGen.head ⟨i, hi, show sys.Admissible ⟨r, k + 1⟩ from hr,
        show sys.Admissible ⟨r, k⟩ from hr, heq⟩ ih
  exact ⟨fun h pt' hrt ↦ h pt' ((hreach_bwd t).trans hrt),
    fun h pt' hrt ↦ h pt' ((hreach_fwd t).trans hrt)⟩

end EpistemicSystem

/-! ### Part B: Two Generals Impossibility over Lossy Links (`main.tex:420, 424`) -/

/-- The two symmetric endpoints of a point-to-point link (Alice and Bob). -/
inductive Endpoint where
  /-- First link endpoint (Alice). -/
  | alice
  /-- Second link endpoint (Bob). -/
  | bob
  deriving @[expose] DecidableEq

/-- A deterministic Two Generals message-passing protocol over message alphabet `M`: in each round
Alice sends a message determined by her initial `attack : Bool` bit and her received message
history, while Bob sends a message determined solely by his received message history. -/
structure TwoGeneralsProtocol (M : Type*) where
  /-- Message Alice transmits given her initial bit and history of messages received from Bob. -/
  aliceSend : Bool → List (Option M) → M
  /-- Message Bob transmits given his history of messages received from Alice. -/
  bobSend : List (Option M) → M

/-- Global state of the Two Generals system after `t` rounds: Alice's initial `attack` bit and
each general's list of received messages (or `none` for dropped rounds). -/
@[ext]
structure TwoGeneralsState (M : Type*) where
  /-- Alice's initial decision bit (`true` = attack). -/
  attack : Bool
  /-- Messages received by Alice from Bob in rounds `0, …, t - 1`. -/
  histA : List (Option M)
  /-- Messages received by Bob from Alice in rounds `0, …, t - 1`. -/
  histB : List (Option M)

/-- Local view of a general in the Two Generals system: Alice sees `some attack` plus `histA`,
while Bob sees `none` plus `histB`. -/
@[ext]
structure TwoGeneralsView (M : Type*) where
  /-- Initial bit visible to the endpoint (`some attack` for Alice, `none` for Bob). -/
  initBit : Option Bool
  /-- Ordered history of messages (or drops) received by this endpoint. -/
  received : List (Option M)

/-- Deterministic execution of a Two Generals protocol `prot` with initial bit `attack` under an
arbitrary lossy delivery schedule `sched : ℕ → Bool × Bool` (`(deliverAtoB t, deliverBtoA t)`). -/
def tgRun {M : Type*} (prot : TwoGeneralsProtocol M) (attack : Bool)
    (sched : ℕ → Bool × Bool) : ℕ → TwoGeneralsState M
  | 0 => ⟨attack, [], []⟩
  | t + 1 =>
      let prev := tgRun prot attack sched t
      let mA := prot.aliceSend attack prev.histA
      let mB := prot.bobSend prev.histB
      let recA := if (sched t).2 then some mB else none
      let recB := if (sched t).1 then some mA else none
      ⟨attack, prev.histA ++ [recA], prev.histB ++ [recB]⟩

/-- Halpern–Moses interpreted system for Two Generals over an unreliable (lossy) link. -/
def twoGeneralsSystem {M : Type*} (prot : TwoGeneralsProtocol M) :
    EpistemicSystem Endpoint (TwoGeneralsState M) (TwoGeneralsView M) where
  localState
    | .alice, st => ⟨some st.attack, st.histA⟩
    | .bob, st => ⟨none, st.histB⟩
  runs := { r | ∃ (attack : Bool) (sched : ℕ → Bool × Bool), r = tgRun prot attack sched }

private theorem tgRun_attack {M : Type*} (prot : TwoGeneralsProtocol M) (attack : Bool)
    (sched : ℕ → Bool × Bool) (t : ℕ) :
    (tgRun prot attack sched t).attack = attack := by
  cases t <;> rfl

private theorem tgRun_eq_of_sched_eq_lt {M : Type*} (prot : TwoGeneralsProtocol M) (attack : Bool)
    {s₁ s₂ : ℕ → Bool × Bool} {t : ℕ} (h : ∀ j < t, s₁ j = s₂ j) :
    tgRun prot attack s₁ t = tgRun prot attack s₂ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have ht := h t (Nat.lt_succ_self t)
    simp only [tgRun, hprev, ht]

private theorem tgRun_histA_eq_of_dropAtoB {M : Type*} (prot : TwoGeneralsProtocol M)
    (attack : Bool) {s : ℕ → Bool × Bool} {k : ℕ}
    (hsilent : ∀ j > k, s j = (false, false)) :
    let s' : ℕ → Bool × Bool := fun j ↦ if j = k then (false, (s k).2) else s j
    ∀ t, (tgRun prot attack s t).histA = (tgRun prot attack s' t).histA := by
  intro s' t
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases lt_trichotomy t k with hlt | rfl | hgt
    · have heq := tgRun_eq_of_sched_eq_lt prot attack (s₁ := s) (s₂ := s') (t := t)
        fun j hj ↦ by simp [s', Nat.ne_of_lt (lt_trans hj hlt)]
      simp [tgRun, heq, s', Nat.ne_of_lt hlt]
    · have heq := tgRun_eq_of_sched_eq_lt prot attack (s₁ := s) (s₂ := s') (t := t)
        fun j hj ↦ by simp [s', Nat.ne_of_lt hj]
      simp [tgRun, heq, s']
    · have hs_t : s t = (false, false) := hsilent t hgt
      have hs'_t : s' t = (false, false) := by simp [s', Nat.ne_of_gt hgt, hs_t]
      simp [tgRun, ih, hs_t, hs'_t]

private theorem tgRun_histB_eq_of_dropBtoA {M : Type*} (prot : TwoGeneralsProtocol M)
    (attack : Bool) {s : ℕ → Bool × Bool} {k : ℕ}
    (hAzero : (s k).1 = false) (hsilent : ∀ j > k, s j = (false, false)) :
    let s' : ℕ → Bool × Bool := fun j ↦ if j = k then (false, false) else s j
    ∀ t, (tgRun prot attack s t).histB = (tgRun prot attack s' t).histB := by
  intro s' t
  induction t with
  | zero => rfl
  | succ t ih =>
    rcases lt_trichotomy t k with hlt | rfl | hgt
    · have heq := tgRun_eq_of_sched_eq_lt prot attack (s₁ := s) (s₂ := s') (t := t)
        fun j hj ↦ by simp [s', Nat.ne_of_lt (lt_trans hj hlt)]
      simp [tgRun, heq, s', Nat.ne_of_lt hlt]
    · have heq := tgRun_eq_of_sched_eq_lt prot attack (s₁ := s) (s₂ := s') (t := t)
        fun j hj ↦ by simp [s', Nat.ne_of_lt hj]
      simp [tgRun, heq, s', hAzero]
    · have hs_t : s t = (false, false) := hsilent t hgt
      have hs'_t : s' t = (false, false) := by simp [s', Nat.ne_of_gt hgt, hs_t]
      simp [tgRun, ih, hs_t, hs'_t]

private theorem tgRun_silent_histB {M : Type*} (prot : TwoGeneralsProtocol M)
    (a₁ a₂ : Bool) (t : ℕ) :
    (tgRun prot a₁ (fun _ ↦ (false, false)) t).histB =
      (tgRun prot a₂ (fun _ ↦ (false, false)) t).histB := by
  induction t with
  | zero => rfl
  | succ t ih => simp [tgRun, ih]

/-- **Two Generals Impossibility Theorem** ([Gray 1978]; [Halpern–Moses 1990], §3;
`arXiv:2602.20444`, §6 `main.tex:420, 424`): over an unreliable lossy link, even with
synchronized rounds, no deterministic protocol can ever establish common knowledge of
`attack = true` in any finite number of rounds `T`. -/
theorem twoGenerals_no_commonKnowledge {M : Type*} (prot : TwoGeneralsProtocol M)
    (sched : ℕ → Bool × Bool) (T : ℕ) :
    ¬ (twoGeneralsSystem prot).CommonKnowledge Set.univ
        (fun pt ↦ (pt.run pt.time).attack = true)
        ⟨tgRun prot true sched, T⟩ := by
  intro hck
  let sys := twoGeneralsSystem prot
  let dropFrom : ℕ → (ℕ → Bool × Bool) := fun k j ↦ if j < k then sched j else (false, false)
  have hreach_drop : ∀ k,
      Relation.ReflTransGen (sys.GroupIndist Set.univ)
        ⟨tgRun prot true (dropFrom k), T⟩
        ⟨tgRun prot true (fun _ ↦ (false, false)), T⟩ := by
    intro k
    induction k with
    | zero =>
      have hfun : dropFrom 0 = fun _ ↦ (false, false) := by
        funext j
        simp [dropFrom]
      rw [hfun]
    | succ k ih =>
      let s := dropFrom (k + 1)
      let s₁ : ℕ → Bool × Bool := fun j ↦ if j = k then (false, (s k).2) else s j
      let s₂ : ℕ → Bool × Bool := fun j ↦ if j = k then (false, false) else s₁ j
      have hs_silent : ∀ j > k, s j = (false, false) := by
        intro j hj
        simp only [s, dropFrom]
        rw [ite_eq_right_iff]
        intro hlt
        omega
      have hs₁_silent : ∀ j > k, s₁ j = (false, false) := by
        intro j hj
        have hne : j ≠ k := Nat.ne_of_gt hj
        simp only [s₁, hne, ↓reduceIte]
        exact hs_silent j hj
      have hs₁_A : (s₁ k).1 = false := by simp [s₁]
      have hstep₁ : sys.GroupIndist Set.univ
          ⟨tgRun prot true s, T⟩ ⟨tgRun prot true s₁, T⟩ := by
        refine ⟨.alice, trivial, ⟨true, s, rfl⟩, ⟨true, s₁, rfl⟩, ?_⟩
        simp only [sys, twoGeneralsSystem, tgRun_attack]
        congr 1
        exact tgRun_histA_eq_of_dropAtoB prot true hs_silent T
      have hstep₂ : sys.GroupIndist Set.univ
          ⟨tgRun prot true s₁, T⟩ ⟨tgRun prot true s₂, T⟩ := by
        refine ⟨.bob, trivial, ⟨true, s₁, rfl⟩, ⟨true, s₂, rfl⟩, ?_⟩
        simp only [sys, twoGeneralsSystem]
        congr 1
        exact tgRun_histB_eq_of_dropBtoA prot true hs₁_A hs₁_silent T
      have hs₂_eq : s₂ = dropFrom k := by
        funext j
        by_cases hjk : j = k
        · subst hjk
          simp [s₂, dropFrom]
        · simp only [s₂, s₁, hjk, ↓reduceIte, s, dropFrom]
          split_ifs <;> first | rfl | omega
      rw [hs₂_eq] at hstep₂
      exact Relation.ReflTransGen.head hstep₁ (Relation.ReflTransGen.head hstep₂ ih)
  have hstart : sys.GroupIndist Set.univ
      ⟨tgRun prot true sched, T⟩ ⟨tgRun prot true (dropFrom T), T⟩ := by
    refine ⟨.alice, trivial, ⟨true, sched, rfl⟩, ⟨true, dropFrom T, rfl⟩, ?_⟩
    have heq := tgRun_eq_of_sched_eq_lt prot true (s₁ := sched) (s₂ := dropFrom T) (t := T)
      fun j hj ↦ by simp [dropFrom, hj]
    simp [sys, twoGeneralsSystem, heq]
  have hflip : sys.GroupIndist Set.univ
      ⟨tgRun prot true (fun _ ↦ (false, false)), T⟩
      ⟨tgRun prot false (fun _ ↦ (false, false)), T⟩ := by
    refine ⟨.bob, trivial, ⟨true, _, rfl⟩, ⟨false, _, rfl⟩, ?_⟩
    simp only [sys, twoGeneralsSystem]
    congr 1
    exact tgRun_silent_histB prot true false T
  have hchain : Relation.ReflTransGen (sys.GroupIndist Set.univ)
      ⟨tgRun prot true sched, T⟩ ⟨tgRun prot false (fun _ ↦ (false, false)), T⟩ :=
    (Relation.ReflTransGen.head hstart (hreach_drop T)).tail hflip
  have hfalse := hck _ hchain
  dsimp only at hfalse
  rw [tgRun_attack] at hfalse
  exact Bool.false_ne_true hfalse

/-! ### Part C: OAE Shannon Slots, Bilateral Swap & Three-Tier Taxonomy (`main.tex:292–383`) -/

/-- Outcome of a single Shannon Slot bilateral register reconciliation (`main.tex:312, 336–339`):
either committed with payload `m` (registers `(some m, some m)`) or aborted (`(none, none)`). -/
inductive SlotOutcome (M : Type*) where
  /-- Both endpoint registers hold `some m`; transaction committed. -/
  | committed (m : M)
  /-- Neither endpoint register holds a message; transaction aborted. -/
  | aborted
  deriving @[expose] DecidableEq

/-- Paired endpoint registers `(regA, regB)` across a point-to-point link (`main.tex:307`). -/
@[ext]
structure RegisterPair (M : Type*) where
  /-- Alice's link register contents. -/
  regA : Option M
  /-- Bob's link register contents. -/
  regB : Option M
  deriving @[expose] DecidableEq

/-- Bilateral resolution predicate (`main.tex:312, 336–341`): both endpoint registers agree in
holding either `(some m, some m)` or `(none, none)`, with zero ambiguous intermediate ownership. -/
def RegisterPair.IsResolved {M : Type*} (rp : RegisterPair M) : Prop :=
  (∃ m : M, rp.regA = some m ∧ rp.regB = some m) ∨ (rp.regA = none ∧ rp.regB = none)

/-- Bilateral resolution holds iff the two endpoint registers are equal (ruling out asymmetric
states `(some m, none)`, `(none, some m)`, or mismatched payloads `(some m₁, some m₂)`). -/
theorem RegisterPair.isResolved_iff_eq {M : Type*} (rp : RegisterPair M) :
    rp.IsResolved ↔ rp.regA = rp.regB := by
  constructor
  · rintro (⟨m, ha, hb⟩ | ⟨ha, hb⟩) <;> rw [ha, hb]
  · intro heq
    cases ha : rp.regA with
    | none => exact Or.inr ⟨ha, heq.symm.trans ha⟩
    | some m => exact Or.inl ⟨m, ha, heq.symm.trans ha⟩

/-- Canonical register pair corresponding to a `SlotOutcome`: `(some m, some m)` for `committed m`
and `(none, none)` for `aborted`. -/
@[expose]
def SlotOutcome.toRegisterPair {M : Type*} : SlotOutcome M → RegisterPair M
  | .committed m => ⟨some m, some m⟩
  | .aborted => ⟨none, none⟩

/-- Every canonical `SlotOutcome` produces a bilaterally resolved register pair. -/
theorem SlotOutcome.isResolved_toRegisterPair {M : Type*} (o : SlotOutcome M) :
    o.toRegisterPair.IsResolved := by
  cases o with
  | committed m => exact Or.inl ⟨m, rfl, rfl⟩
  | aborted => exact Or.inr ⟨rfl, rfl⟩

/-- Global state of a two-endpoint link protocol with paired registers, sender initiation flag,
current slot index, and current slot outcome. -/
@[ext]
structure LinkGlobalState (M : Type*) where
  /-- Paired endpoint registers across the link. -/
  registers : RegisterPair M
  /-- Whether Alice initiated transmission in the current slot. -/
  aliceSent : Bool
  /-- Completed slot index. -/
  slotIndex : ℕ
  /-- Actual commit/abort outcome of the slot. -/
  outcome : SlotOutcome M

/-- Local view observed by an endpoint of a link protocol. -/
@[ext]
structure LinkLocalView (M : Type*) where
  /-- Contents of this endpoint's own register. -/
  ownReg : Option M
  /-- Whether this endpoint initiated a send (relevant for unilateral-send protocols). -/
  initiated : Bool
  /-- Current slot index observed by this endpoint. -/
  slotIndex : ℕ

/-- **Tier 2 — Synchronous Link (`main.tex:376`):** a link protocol is *synchronous* with known
time bound `Δ > 0` if every slot completes by boundary `(k + 1) * Δ` and silence is informative
(whenever Alice did not initiate in slot `k`, Bob knows at `(k + 1) * Δ` that `aliceSent = false`).
Synchronous links may still permit asymmetric knowledge of commit/abort outcomes. -/
structure IsSynchronousLink {M : Type*} (Δ : ℕ)
    (sys : EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M)) : Prop where
  /-- Strictly positive known bounded slot duration `Δ`. -/
  delta_pos : 0 < Δ
  /-- Slot index reaches `k + 1` at boundary `(k + 1) * Δ`. -/
  bounded_completion : ∀ r ∈ sys.runs, ∀ k : ℕ, (r ((k + 1) * Δ)).slotIndex = k + 1
  /-- Informative silence: absence of transmission within `Δ` is known to Bob at the boundary. -/
  informative_silence : ∀ r ∈ sys.runs, ∀ k : ℕ,
    (r ((k + 1) * Δ)).aliceSent = false →
    sys.Knows .bob (fun pt ↦ (pt.run pt.time).aliceSent = false) ⟨r, (k + 1) * Δ⟩

/-- **Tier 3 — Bisynchronous Link (`main.tex:224, 363, 377`):** a link protocol is *bisynchronous*
with bound `Δ > 0` if it is synchronous AND at every slot boundary `(k + 1) * Δ` both registers
reach bilateral resolution (`(M, M)` or `(∅, ∅)`) and both endpoints obtain Halpern–Moses common
knowledge of the slot outcome. -/
structure IsBisynchronousLink {M : Type*} (Δ : ℕ)
    (sys : EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M)) : Prop
    extends IsSynchronousLink Δ sys where
  /-- Bilateral resolution: no ambiguous intermediate ownership at any slot boundary. -/
  bilateral_resolution : ∀ r ∈ sys.runs, ∀ k : ℕ, (r ((k + 1) * Δ)).registers.IsResolved
  /-- Bilateral epistemic symmetry: both endpoints attain common knowledge of the slot outcome at
  every slot boundary. -/
  common_knowledge_outcome : ∀ r ∈ sys.runs, ∀ k : ℕ,
    sys.CommonKnowledge Set.univ
      (fun pt ↦ (pt.run pt.time).outcome = (r ((k + 1) * Δ)).outcome)
      ⟨r, (k + 1) * Δ⟩

/-- Every bisynchronous link protocol is synchronous (`main.tex:224, 363, 377`). -/
theorem bisynchronous_implies_synchronous {M : Type*} {Δ : ℕ}
    {sys : EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M)}
    (h : IsBisynchronousLink Δ sys) : IsSynchronousLink Δ sys :=
  h.toIsSynchronousLink

/-- Global execution of an OAE Shannon Slot link with slot duration `Δ > 0` and slot outcome
sequence `outcomes : ℕ → SlotOutcome M`: at every boundary `(k + 1) * Δ` (and throughout slot
`k + 1` until the next reconciliation), both registers hold `outcomes k` symmetrically. -/
def oaeSlotRun {M : Type*} (Δ : ℕ) (outcomes : ℕ → SlotOutcome M) (t : ℕ) : LinkGlobalState M :=
  let slot := t / Δ
  match slot with
  | 0 => ⟨⟨none, none⟩, false, 0, .aborted⟩
  | k + 1 =>
      let o := outcomes k
      let sent := match o with | .committed _ => true | .aborted => false
      ⟨o.toRegisterPair, sent, k + 1, o⟩

/-- Halpern–Moses interpreted system for OAE Shannon Slot bilateral register reconciliation
(`main.tex:307–317, 334–341`). Each endpoint observes its own register and slot counter. -/
def oaeShannonSlotSystem (Δ : ℕ) (M : Type*) :
    EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M) where
  localState
    | .alice, st => ⟨st.registers.regA, st.aliceSent, st.slotIndex⟩
    | .bob, st => ⟨st.registers.regB, false, st.slotIndex⟩
  runs := { r | ∃ outcomes : ℕ → SlotOutcome M, r = oaeSlotRun Δ outcomes }

private theorem oaeSlotRun_outcome_eq_of_regA {M : Type*} {Δ : ℕ}
    {o₁ o₂ : ℕ → SlotOutcome M} {t₁ t₂ : ℕ}
    (hreg : (oaeSlotRun Δ o₁ t₁).registers.regA = (oaeSlotRun Δ o₂ t₂).registers.regA) :
    (oaeSlotRun Δ o₁ t₁).outcome = (oaeSlotRun Δ o₂ t₂).outcome := by
  simp only [oaeSlotRun] at hreg ⊢
  cases h₁ : t₁ / Δ <;> cases h₂ : t₂ / Δ
  · rfl
  · rename_i k₂
    simp only [h₁, h₂] at hreg ⊢
    cases ho : o₂ k₂ with
    | committed m => simp [SlotOutcome.toRegisterPair, ho] at hreg
    | aborted => rfl
  · rename_i k₁
    simp only [h₁, h₂] at hreg ⊢
    cases ho : o₁ k₁ with
    | committed m => simp [SlotOutcome.toRegisterPair, ho] at hreg
    | aborted => rfl
  · rename_i k₁ k₂
    simp only [h₁, h₂] at hreg ⊢
    cases ho₁ : o₁ k₁ <;> cases ho₂ : o₂ k₂
    · simp only [SlotOutcome.toRegisterPair, ho₁, ho₂, Option.some.injEq] at hreg
      exact congrArg SlotOutcome.committed hreg
    · simp [SlotOutcome.toRegisterPair, ho₁, ho₂] at hreg
    · simp [SlotOutcome.toRegisterPair, ho₁, ho₂] at hreg
    · rfl

private theorem oaeSlotRun_outcome_eq_of_regB {M : Type*} {Δ : ℕ}
    {o₁ o₂ : ℕ → SlotOutcome M} {t₁ t₂ : ℕ}
    (hreg : (oaeSlotRun Δ o₁ t₁).registers.regB = (oaeSlotRun Δ o₂ t₂).registers.regB) :
    (oaeSlotRun Δ o₁ t₁).outcome = (oaeSlotRun Δ o₂ t₂).outcome := by
  simp only [oaeSlotRun] at hreg ⊢
  cases h₁ : t₁ / Δ <;> cases h₂ : t₂ / Δ
  · rfl
  · rename_i k₂
    simp only [h₁, h₂] at hreg ⊢
    cases ho : o₂ k₂ with
    | committed m => simp [SlotOutcome.toRegisterPair, ho] at hreg
    | aborted => rfl
  · rename_i k₁
    simp only [h₁, h₂] at hreg ⊢
    cases ho : o₁ k₁ with
    | committed m => simp [SlotOutcome.toRegisterPair, ho] at hreg
    | aborted => rfl
  · rename_i k₁ k₂
    simp only [h₁, h₂] at hreg ⊢
    cases ho₁ : o₁ k₁ <;> cases ho₂ : o₂ k₂
    · simp only [SlotOutcome.toRegisterPair, ho₁, ho₂, Option.some.injEq] at hreg
      exact congrArg SlotOutcome.committed hreg
    · simp [SlotOutcome.toRegisterPair, ho₁, ho₂] at hreg
    · simp [SlotOutcome.toRegisterPair, ho₁, ho₂] at hreg
    · rfl

/-- **OAE Shannon Slots satisfy Bisynchrony** (`main.tex:307–317, 363, 377`): for any `Δ > 0` and
message alphabet `M`, the OAE Shannon Slot bilateral-swap system is bisynchronous, guaranteeing
bounded completion, informative silence, zero ambiguous intermediate ownership, and Halpern–Moses
common knowledge of every slot outcome at every round boundary `(k + 1) * Δ`. -/
theorem oaeShannonSlot_isBisynchronous {Δ : ℕ} (hΔ : 0 < Δ) (M : Type*) :
    IsBisynchronousLink Δ (oaeShannonSlotSystem Δ M) := by
  refine ⟨⟨hΔ, ?_, ?_⟩, ?_, ?_⟩
  · rintro r ⟨outcomes, rfl⟩ k
    simp [oaeSlotRun, Nat.mul_div_cancel _ hΔ]
  · rintro r ⟨outcomes, rfl⟩ k hns ⟨r', t'⟩ ⟨_, ⟨outcomes', hr'⟩, hloc⟩
    dsimp only at hr' hloc ⊢
    subst hr'
    have hregB : (oaeSlotRun Δ outcomes ((k + 1) * Δ)).registers.regB =
        (oaeSlotRun Δ outcomes' t').registers.regB := congrArg LinkLocalView.ownReg hloc
    have hout := oaeSlotRun_outcome_eq_of_regB hregB
    simp only [oaeSlotRun, Nat.mul_div_cancel _ hΔ] at hns hout ⊢
    cases ho : outcomes k with
    | committed m => simp [ho] at hns
    | aborted =>
      rw [ho] at hout
      cases hdiv : t' / Δ with
      | zero => rfl
      | succ k' =>
        simp only [hdiv] at hout ⊢
        rw [← hout]
  · rintro r ⟨outcomes, rfl⟩ k
    simp only [oaeSlotRun, Nat.mul_div_cancel _ hΔ]
    exact (outcomes k).isResolved_toRegisterPair
  · rintro r ⟨outcomes, rfl⟩ k
    let target : SlotOutcome M := (oaeSlotRun Δ outcomes ((k + 1) * Δ)).outcome
    let selfEv : EpistemicPoint (LinkGlobalState M) → Prop :=
      fun pt ↦ (oaeShannonSlotSystem Δ M).Admissible pt ∧ (pt.run pt.time).outcome = target
    refine (oaeShannonSlotSystem Δ M).commonKnowledge_induction (ψ := selfEv)
      (fun _ h ↦ h.2) ?_ ⟨⟨outcomes, rfl⟩, rfl⟩
    rintro ⟨r₁, t₁⟩ ⟨⟨o₁, hr₁⟩, hout₁⟩ ep _ ⟨r₂, t₂⟩ ⟨_, ⟨o₂, hr₂⟩, hloc⟩
    dsimp only at hr₁ hr₂ hout₁ hloc ⊢
    subst hr₁
    subst hr₂
    refine ⟨⟨o₂, rfl⟩, ?_⟩
    cases ep with
    | alice =>
      have hregA := congrArg LinkLocalView.ownReg hloc
      exact (oaeSlotRun_outcome_eq_of_regA hregA).symm.trans hout₁
    | bob =>
      have hregB := congrArg LinkLocalView.ownReg hloc
      exact (oaeSlotRun_outcome_eq_of_regB hregB).symm.trans hout₁

/-- **Common knowledge of OAE slot outcome at every slot boundary** (`main.tex:317, 363`):
for every outcome sequence `outcomes` and slot `k`, both Alice and Bob achieve Halpern–Moses
common knowledge that the slot outcome is `outcomes k` at time `(k + 1) * Δ`. -/
theorem oaeShannonSlot_commonKnowledge_outcome {Δ : ℕ} (hΔ : 0 < Δ) {M : Type*}
    (outcomes : ℕ → SlotOutcome M) (k : ℕ) :
    (oaeShannonSlotSystem Δ M).CommonKnowledge Set.univ
      (fun pt ↦ (pt.run pt.time).outcome = outcomes k)
      ⟨oaeSlotRun Δ outcomes, (k + 1) * Δ⟩ := by
  have hbis := (oaeShannonSlot_isBisynchronous hΔ M).common_knowledge_outcome
    (oaeSlotRun Δ outcomes) ⟨outcomes, rfl⟩ k
  simpa [oaeSlotRun, Nat.mul_div_cancel _ hΔ] using hbis

/-- **No ambiguous intermediate ownership** (`main.tex:312, 336–341`): at every OAE slot boundary,
Alice's and Bob's registers are strictly equal (`(some m, some m)` or `(none, none)`). -/
theorem oaeShannonSlot_no_ambiguous_ownership {Δ : ℕ} (hΔ : 0 < Δ) {M : Type*}
    (outcomes : ℕ → SlotOutcome M) (k : ℕ) :
    (oaeSlotRun Δ outcomes ((k + 1) * Δ)).registers.regA =
      (oaeSlotRun Δ outcomes ((k + 1) * Δ)).registers.regB :=
  (RegisterPair.isResolved_iff_eq _).mp
    ((oaeShannonSlot_isBisynchronous hΔ M).bilateral_resolution _ ⟨outcomes, rfl⟩ k)

/-! #### Strict Separation: Synchronous Does Not Imply Bisynchronous (`main.tex:361, 376–377`) -/

/-- Run of a synchronous unilateral-send link (`Δ = 1`) where Alice sends `sent k : Option M` in
slot `k` (guaranteed to arrive at Bob within `Δ = 1`, making silence informative), while Bob
independently commits iff `bobCommits k = true` (modeling bounded delivery with asymmetric
commit knowledge as described at `main.tex:361`). -/
def unilateralSyncRun {M : Type*} (sent : ℕ → Option M) (bobCommits : ℕ → Bool) :
    ℕ → LinkGlobalState M
  | 0 => ⟨⟨none, none⟩, false, 0, .aborted⟩
  | k + 1 =>
      match sent k with
      | none => ⟨⟨none, none⟩, false, k + 1, .aborted⟩
      | some m =>
          let o := if bobCommits k then SlotOutcome.committed m else .aborted
          let rB := if bobCommits k then some m else none
          ⟨⟨some m, rB⟩, true, k + 1, o⟩

/-- Halpern–Moses interpreted system for the synchronous unilateral-send link (`Δ = 1`):
Alice knows what she sent (`regA`, `aliceSent`, `slotIndex`), while Bob knows what he received
(signaling `aliceSent` whenever `sent k = some m`, hence informative silence), yet Alice cannot
observe whether Bob committed (`bobCommits k`). -/
def unilateralSyncLinkSystem (M : Type*) :
    EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M) where
  localState
    | .alice, st => ⟨st.registers.regA, st.aliceSent, st.slotIndex⟩
    | .bob, st => ⟨st.registers.regB, st.aliceSent, st.slotIndex⟩
  runs :=
    { r | ∃ (sent : ℕ → Option M) (bobCommits : ℕ → Bool), r = unilateralSyncRun sent bobCommits }

/-- The unilateral-send link system satisfies **synchronous** bounded completion (`Δ = 1`) and
informative silence (`main.tex:361, 376`). -/
theorem unilateralSyncLink_isSynchronous (M : Type*) :
    IsSynchronousLink 1 (unilateralSyncLinkSystem M) := by
  refine ⟨Nat.one_pos, ?_, ?_⟩
  · rintro r ⟨sent, bobCommits, rfl⟩ k
    simp only [Nat.mul_one, unilateralSyncRun]
    cases sent k <;> rfl
  · rintro r ⟨sent, bobCommits, rfl⟩ k hns ⟨r', t'⟩ ⟨_, ⟨sent', bobCommits', hr'⟩, hloc⟩
    dsimp only at hr' hloc ⊢
    subst hr'
    have hinit := congrArg LinkLocalView.initiated hloc
    exact hinit.symm.trans hns

/-- **Strict Separation of Bisynchrony from Synchrony** (`main.tex:224, 361–363, 376–377`):
for any nonempty message alphabet `M`, `unilateralSyncLinkSystem M` is synchronous (`Δ = 1`)
yet **not** bisynchronous — when Alice sends `m` and Bob commits, Alice cannot distinguish the
committed run from the aborted run where Bob failed to commit, so common knowledge of outcome
fails at the round boundary. -/
theorem unilateralSyncLink_not_bisynchronous {M : Type*} [Nonempty M] :
    ¬ IsBisynchronousLink 1 (unilateralSyncLinkSystem M) := by
  intro hbis
  obtain ⟨m⟩ := ‹Nonempty M›
  let rCommit := unilateralSyncRun (fun _ ↦ some m) (fun _ ↦ true)
  let rAbort := unilateralSyncRun (fun _ ↦ some m) (fun _ ↦ false)
  have hck := hbis.common_knowledge_outcome rCommit ⟨fun _ ↦ some m, fun _ ↦ true, rfl⟩ 0
  have hind : (unilateralSyncLinkSystem M).Indist .alice ⟨rCommit, 1⟩ ⟨rAbort, 1⟩ := by
    refine ⟨⟨fun _ ↦ some m, fun _ ↦ true, rfl⟩, ⟨fun _ ↦ some m, fun _ ↦ false, rfl⟩, ?_⟩
    simp [unilateralSyncLinkSystem, rCommit, rAbort, unilateralSyncRun]
  have heq := hck ⟨rAbort, 1⟩ (Relation.ReflTransGen.single ⟨.alice, trivial, hind⟩)
  simp [rCommit, rAbort, unilateralSyncRun] at heq

/-- **Combined Strict Taxonomy Theorem** (`main.tex:374–378`): bisynchrony strictly implies
synchrony — every bisynchronous link is synchronous, OAE Shannon Slots inhabit bisynchrony, and
there exists a genuine synchronous link (for any nonempty `M`) that is not bisynchronous. -/
theorem exists_synchronous_not_bisynchronous (M : Type*) [Nonempty M] :
    ∃ sys : EpistemicSystem Endpoint (LinkGlobalState M) (LinkLocalView M),
      IsSynchronousLink 1 sys ∧ ¬ IsBisynchronousLink 1 sys :=
  ⟨unilateralSyncLinkSystem M, unilateralSyncLink_isSynchronous M,
    unilateralSyncLink_not_bisynchronous⟩

/-! ### Part D: Milner Bisimulation Symmetry of OAE Bilateral Swap (`main.tex:380`) -/

/-- Endpoint epistemic view state of a single OAE Shannon Slot swap (`idle` before reconciliation,
or `resolved o` after bilateral reconciliation to `(M, M)` or `(∅, ∅)`). -/
inductive OaeEndpointState (M : Type*) where
  /-- Pre-reconciliation slot state. -/
  | idle
  /-- Post-reconciliation state holding the shared register contents (`some m` or `none`). -/
  | resolved (reg : Option M)
  deriving @[expose] DecidableEq

/-- Labeled transition system (`Cslib.LTS`) for one endpoint's view of an OAE bilateral swap
reconciliation labeled by `SlotOutcome M`. -/
@[expose]
def oaeEndpointLTS (M : Type*) : Cslib.LTS (OaeEndpointState M) (SlotOutcome M) where
  Tr
    | .idle, .committed m, .resolved (some m') => m = m'
    | .idle, .aborted, .resolved none => True
    | .resolved _, .committed m, .resolved (some m') => m = m'
    | .resolved _, .aborted, .resolved none => True
    | _, _, _ => False

/-- Bilateral swap transition system coupling Alice and Bob (`main.tex:323–341, 380`): every
reconciliation step updates both endpoints simultaneously to the same resolved register state. -/
@[expose]
def oaeBilateralLTS (M : Type*) :
    Cslib.LTS (OaeEndpointState M × OaeEndpointState M) (SlotOutcome M) where
  Tr s o s' :=
    (oaeEndpointLTS M).Tr s.1 o s'.1 ∧
    (oaeEndpointLTS M).Tr s.2 o s'.2 ∧
    s'.1 = s'.2

/-- **Milner bisimulation parallel** (`main.tex:380`): the symmetric-state relation
`fun p q ↦ p.1 = p.2 ∧ p.1 = q` is a `Cslib.LTS.IsBisimulation` between the bilateral swap
system `oaeBilateralLTS M` and each endpoint's local LTS `oaeEndpointLTS M`, witnessing exact
step-for-step bilateral symmetry between Alice and Bob. -/
theorem oaeSwap_bilateral_isBisimulation (M : Type*) :
    Cslib.LTS.IsBisimulation (oaeBilateralLTS M) (oaeEndpointLTS M)
      (fun s e ↦ s.1 = s.2 ∧ s.1 = e) := by
  intro s e ⟨h12, h1e⟩ o
  constructor
  · intro s' ⟨htr1, _, h12'⟩
    refine ⟨s'.1, ?_, h12', rfl⟩
    simpa [h1e] using htr1
  · intro e' htr
    refine ⟨(e', e'), ⟨?_, ?_, rfl⟩, rfl, rfl⟩
    · simpa [h1e] using htr
    · simpa [h12.symm.trans h1e] using htr

/-- **Alice–Bob Bisimilarity** (`main.tex:380`): from the initial paired state `(idle, idle)`,
the OAE bilateral swap LTS and each endpoint's projected LTS are bisimilar under
`Cslib.LTS.Bisimilarity`. -/
theorem oaeSwap_alice_bob_bisimilar (M : Type*) :
    Cslib.LTS.Bisimilarity (oaeBilateralLTS M) (oaeEndpointLTS M)
      (.idle, .idle) .idle :=
  (oaeSwap_bilateral_isBisimulation M).le_bisimilarity _ _ ⟨rfl, rfl⟩

/-! ### Unconditional Non-Degenerate Witnesses (`M = Bool`, `Δ = 1`) -/

/-- Unconditional non-degenerate witness on `M = Bool`, `Δ = 1`: OAE Shannon Slots are
bisynchronous and establish common knowledge of `committed true` at boundary `t = 1`, while
the unilateral synchronous link is synchronous yet fails bisynchrony, and Two Generals fails
common knowledge at `T = 2`. -/
theorem epistemic_bisynchrony_witness_bool :
    IsBisynchronousLink 1 (oaeShannonSlotSystem 1 Bool) ∧
    (oaeShannonSlotSystem 1 Bool).CommonKnowledge Set.univ
      (fun pt ↦ (pt.run pt.time).outcome = .committed true)
      ⟨oaeSlotRun 1 (fun _ ↦ .committed true), 1⟩ ∧
    (IsSynchronousLink 1 (unilateralSyncLinkSystem Bool) ∧
      ¬ IsBisynchronousLink 1 (unilateralSyncLinkSystem Bool)) ∧
    ¬ (twoGeneralsSystem ⟨fun b _ ↦ b, fun _ ↦ true⟩).CommonKnowledge Set.univ
      (fun pt ↦ (pt.run pt.time).attack = true)
      ⟨tgRun ⟨fun b _ ↦ b, fun _ ↦ true⟩ true (fun _ ↦ (true, true)), 2⟩ :=
  ⟨oaeShannonSlot_isBisynchronous Nat.one_pos Bool,
    oaeShannonSlot_commonKnowledge_outcome Nat.one_pos (fun _ ↦ .committed true) 0,
    ⟨unilateralSyncLink_isSynchronous Bool, unilateralSyncLink_not_bisynchronous⟩,
    twoGenerals_no_commonKnowledge ⟨fun b _ ↦ b, fun _ ↦ true⟩ (fun _ ↦ (true, true)) 2⟩

end Papers.arxiv_2602_20444
