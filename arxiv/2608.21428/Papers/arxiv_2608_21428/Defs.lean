module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syed Asad Shah, A. Yavuz Oruc, "On the
   Reachability Problem in Quantum Petri Nets", arXiv:2608.21428,
   https://arxiv.org/abs/2608.21428. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Mathlib.Data.Sym.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Quantum Petri Nets, Reachability, and Marking-Space Bounds

Formalizes Definitions 1, 2, and 3 of Shah and Oruc, *On the Reachability Problem in Quantum Petri
Nets* (`arXiv:2608.21428`, `main.tex:72-142`):

## Main definitions

* `Papers.arxiv_2608_21428.Arc`: directed weighted arcs between places and transitions.
* `Papers.arxiv_2608_21428.QPNNet`: the finite place-transition-arc net underlying a Quantum
  Petri Net, with derived pre/post weights, marking deltas, and token conservation.
* `Papers.arxiv_2608_21428.TokenMarking`, `Papers.arxiv_2608_21428.QubitAssignment`, and
  `Papers.arxiv_2608_21428.QuantumPetriNet`: the full 6-tuple $(D, P, T, E, \mu_t, v_t)$ of
  Definition 1 (`main.tex:72-82`), assigning normalized `Cslib.Quantum.Qubits` states to $q$-tokens.
* `Papers.arxiv_2608_21428.QPNNet.FiresSeq`, `Papers.arxiv_2608_21428.QPNNet.Reachable`, and
  `Papers.arxiv_2608_21428.QPNNet.ReachableWithin`: firing sequences and (bounded) reachability
  of Definition 2 (`main.tex:126-137`).
* `Papers.arxiv_2608_21428.maxMarkings` and `Papers.arxiv_2608_21428.ConservativeMarking`:
  the stars-and-bars bound $L = \binom{n + m - 1}{m - 1}$ of Definition 3 (`main.tex:141-142`).

## Main results

* `Papers.arxiv_2608_21428.sum_cardMarking_of_isPartition`: partitioning token markings have
  cardinality sum equal to the number of $q$-tokens.
* `Papers.arxiv_2608_21428.QPNNet.sum_eq_of_firesSeq`: conservative nets preserve total token
  count along every firing sequence.
* `Papers.arxiv_2608_21428.card_conservativeMarking`: exact stars-and-bars count
  $|\mathrm{ConservativeMarking}(P, n)| = \binom{n + m - 1}{m - 1}$ (Definition 3).
* `Papers.arxiv_2608_21428.QPNNet.reachable_iff_reachableWithin_maxMarkings_sub_one`: in any
  conservative QPN, every reachable marking is reachable within $L - 1$ steps (and hence within
  $p \le L$ iterations of Phase I, Definition 3).
-/

public section

namespace Papers.arxiv_2608_21428

open Finset

universe u v w

/-- A directed, weighted arc in a Quantum Petri Net connecting a place in `P` with a transition in
`T`, carrying the number of $q$-tokens required to fire (`incoming`) or produced upon firing
(`outgoing`) (Definition 1, item 4, `main.tex:78`). -/
inductive Arc (P : Type u) (T : Type v) : Type (max u v)
  /-- Incoming arc from `place` to `trans` consuming `weight` $q$-tokens. -/
  | incoming (place : P) (trans : T) (weight : ℕ)
  /-- Outgoing arc from `trans` to `place` producing `weight` $q$-tokens. -/
  | outgoing (trans : T) (place : P) (weight : ℕ)
  deriving DecidableEq

/-- The underlying finite place-transition-arc net `(P, T, E)` of a Quantum Petri Net
(Definition 1, items 2–4, `main.tex:76-78`), with finite nonempty sets of places, transitions, and
directed weighted arcs. -/
@[ext]
structure QPNNet (P : Type u) (T : Type v) [Fintype P] [Fintype T]
    [DecidableEq P] [DecidableEq T] where
  /-- Nonemptiness of the place set ($m \ge 1$). -/
  nonemptyPlace : Nonempty P
  /-- Nonemptiness of the transition set ($k \ge 1$). -/
  nonemptyTrans : Nonempty T
  /-- Finite set of directed, weighted arcs ($E$). -/
  arcs : Finset (Arc P T)
  /-- Nonemptiness of the arc set ($z \ge 1$). -/
  arcs_nonempty : arcs.Nonempty

section NetDynamics

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Total number of $q$-tokens consumed from place `p` when transition `t` fires. -/
def QPNNet.preWeight (N : QPNNet P T) (t : T) (p : P) : ℕ :=
  ∑ a ∈ N.arcs, match a with
    | Arc.incoming p' t' w => if p' = p ∧ t' = t then w else 0
    | Arc.outgoing _ _ _ => 0

/-- Formula for `N.preWeight t p` as a sum over `N.arcs`. -/
theorem QPNNet.preWeight_eq_sum (N : QPNNet P T) (t : T) (p : P) :
    N.preWeight t p = ∑ a ∈ N.arcs, match a with
      | Arc.incoming p' t' w => if p' = p ∧ t' = t then w else 0
      | Arc.outgoing _ _ _ => 0 := by rfl

/-- Total number of $q$-tokens placed into place `p` when transition `t` fires. -/
def QPNNet.postWeight (N : QPNNet P T) (t : T) (p : P) : ℕ :=
  ∑ a ∈ N.arcs, match a with
    | Arc.incoming _ _ _ => 0
    | Arc.outgoing t' p' w => if t' = t ∧ p' = p then w else 0

/-- Formula for `N.postWeight t p` as a sum over `N.arcs`. -/
theorem QPNNet.postWeight_eq_sum (N : QPNNet P T) (t : T) (p : P) :
    N.postWeight t p = ∑ a ∈ N.arcs, match a with
      | Arc.incoming _ _ _ => 0
      | Arc.outgoing t' p' w => if t' = t ∧ p' = p then w else 0 := by rfl

/-- Net token-count change $\Delta_t(p) = \mathrm{post}(t, p) - \mathrm{pre}(t, p)$ caused by
firing transition `t` (`main.tex:195-197`). -/
def QPNNet.delta (N : QPNNet P T) (t : T) (p : P) : ℤ :=
  (N.postWeight t p : ℤ) - (N.preWeight t p : ℤ)

/-- A Quantum Petri Net is conservative if every transition consumes and produces the exact same
total number of $q$-tokens (`main.tex:62, 84`). -/
def QPNNet.IsConservative (N : QPNNet P T) : Prop :=
  ∀ t : T, ∑ p : P, N.preWeight t p = ∑ p : P, N.postWeight t p

/-- Characterization of `N.IsConservative`. -/
theorem QPNNet.isConservative_iff (N : QPNNet P T) :
    N.IsConservative ↔ ∀ t : T, ∑ p : P, N.preWeight t p = ∑ p : P, N.postWeight t p :=
  Iff.rfl

/-- A transition `t` is enabled under cardinality marking `μ` iff every place `p` holds at least
`N.preWeight t p` tokens (`main.tex:78, 195`). -/
def QPNNet.IsEnabled (N : QPNNet P T) (t : T) (μ : P → ℕ) : Prop :=
  ∀ p : P, N.preWeight t p ≤ μ p

/-- Characterization of `N.IsEnabled t μ`. -/
theorem QPNNet.isEnabled_iff (N : QPNNet P T) (t : T) (μ : P → ℕ) :
    N.IsEnabled t μ ↔ ∀ p : P, N.preWeight t p ≤ μ p :=
  Iff.rfl

instance QPNNet.instDecidableIsEnabled (N : QPNNet P T) (t : T) (μ : P → ℕ) :
    Decidable (N.IsEnabled t μ) :=
  inferInstanceAs (Decidable (∀ p : P, N.preWeight t p ≤ μ p))

/-- The cardinality marking obtained by firing transition `t` from marking `μ`. -/
def QPNNet.fire (N : QPNNet P T) (t : T) (μ : P → ℕ) : P → ℕ :=
  fun p ↦ μ p - N.preWeight t p + N.postWeight t p

/-- Pointwise evaluation of `N.fire t μ`. -/
theorem QPNNet.fire_apply (N : QPNNet P T) (t : T) (μ : P → ℕ) (p : P) :
    N.fire t μ p = μ p - N.preWeight t p + N.postWeight t p := by rfl

/-- Updating a marking by an enabled transition `t` adds the integer delta `N.delta t p` at every
place `p`. -/
theorem QPNNet.fire_int_eq (N : QPNNet P T) {t : T} {μ : P → ℕ}
    (hen : N.IsEnabled t μ) (p : P) :
    (N.fire t μ p : ℤ) = (μ p : ℤ) + N.delta t p := by
  have hle : N.preWeight t p ≤ μ p := hen p
  simp only [QPNNet.fire, QPNNet.delta]
  omega

/-- Single-step firing relation $\mu \xrightarrow{t} \mu'$: `t` is enabled at `μ` and
`μ' = N.fire t μ`. -/
def QPNNet.FiresStep (N : QPNNet P T) (t : T) (μ μ' : P → ℕ) : Prop :=
  N.IsEnabled t μ ∧ μ' = N.fire t μ

/-- Characterization of single-step firing `N.FiresStep t μ μ'`. -/
theorem QPNNet.firesStep_iff (N : QPNNet P T) (t : T) (μ μ' : P → ℕ) :
    N.FiresStep t μ μ' ↔ N.IsEnabled t μ ∧ μ' = N.fire t μ :=
  Iff.rfl

/-- Finite firing-sequence relation $\mu_0 \xrightarrow{\sigma} \mu_d$ (Definition 2,
`main.tex:133-137`). -/
inductive QPNNet.FiresSeq (N : QPNNet P T) : (P → ℕ) → List T → (P → ℕ) → Prop
  /-- Empty firing sequence leaves the marking unchanged. -/
  | nil (μ : P → ℕ) : FiresSeq N μ [] μ
  /-- Prepending a valid transition step `t` to a firing sequence `σ`. -/
  | cons {t : T} {σ : List T} {μ μ₁ μ₂ : P → ℕ} :
      N.FiresStep t μ μ₁ → FiresSeq N μ₁ σ μ₂ → FiresSeq N μ (t :: σ) μ₂

/-- Target marking `μ_d` is reachable from `μ₀` iff there exists a finite firing sequence `σ` with
$\mu_0 \xrightarrow{\sigma} \mu_d$ (Definition 2, `main.tex:126-137`). -/
def QPNNet.Reachable (N : QPNNet P T) (μ₀ μ_d : P → ℕ) : Prop :=
  ∃ σ : List T, N.FiresSeq μ₀ σ μ_d

/-- Characterization of reachability `N.Reachable μ₀ μ_d`. -/
theorem QPNNet.reachable_iff (N : QPNNet P T) (μ₀ μ_d : P → ℕ) :
    N.Reachable μ₀ μ_d ↔ ∃ σ : List T, N.FiresSeq μ₀ σ μ_d :=
  Iff.rfl

/-- Target marking `μ_d` is reachable from `μ₀` within at most `p` transition firings
(Theorem 1, `main.tex:296-297`). -/
def QPNNet.ReachableWithin (N : QPNNet P T) (p : ℕ) (μ₀ μ_d : P → ℕ) : Prop :=
  ∃ σ : List T, σ.length ≤ p ∧ N.FiresSeq μ₀ σ μ_d

/-- Characterization of bounded reachability `N.ReachableWithin p μ₀ μ_d`. -/
theorem QPNNet.reachableWithin_iff (N : QPNNet P T) (p : ℕ) (μ₀ μ_d : P → ℕ) :
    N.ReachableWithin p μ₀ μ_d ↔ ∃ σ : List T, σ.length ≤ p ∧ N.FiresSeq μ₀ σ μ_d :=
  Iff.rfl

/-- Concatenation of two valid firing sequences is a valid firing sequence. -/
theorem QPNNet.FiresSeq.append {N : QPNNet P T} {μ₀ μ₁ μ₂ : P → ℕ} {σ₁ σ₂ : List T}
    (h₁ : N.FiresSeq μ₀ σ₁ μ₁) (h₂ : N.FiresSeq μ₁ σ₂ μ₂) :
    N.FiresSeq μ₀ (σ₁ ++ σ₂) μ₂ := by
  induction h₁ with
  | nil _ => exact h₂
  | cons hstep _ ih => exact .cons hstep (ih h₂)

/-- A single firing step is a length-1 firing sequence. -/
theorem QPNNet.FiresSeq.singleton {N : QPNNet P T} {t : T} {μ μ' : P → ℕ}
    (h : N.FiresStep t μ μ') : N.FiresSeq μ [t] μ' :=
  .cons h (.nil _)

/-- Bounded reachability implies general reachability. -/
theorem QPNNet.ReachableWithin.reachable {N : QPNNet P T} {p : ℕ} {μ₀ μ_d : P → ℕ}
    (h : N.ReachableWithin p μ₀ μ_d) : N.Reachable μ₀ μ_d :=
  let ⟨σ, _, hσ⟩ := h; ⟨σ, hσ⟩

/-- Bounded reachability is monotone in the iteration bound `p`. -/
theorem QPNNet.ReachableWithin.mono {N : QPNNet P T} {p₁ p₂ : ℕ} {μ₀ μ_d : P → ℕ}
    (hp : p₁ ≤ p₂) (h : N.ReachableWithin p₁ μ₀ μ_d) : N.ReachableWithin p₂ μ₀ μ_d :=
  let ⟨σ, hlen, hσ⟩ := h; ⟨σ, hlen.trans hp, hσ⟩

/-- Firing an enabled transition in a conservative QPN preserves the total number of tokens. -/
theorem QPNNet.sum_fire_eq {N : QPNNet P T} (hcons : N.IsConservative) {t : T} {μ : P → ℕ}
    (hen : N.IsEnabled t μ) :
    ∑ p : P, N.fire t μ p = ∑ p : P, μ p := by
  have h1 : ∀ p : P, N.fire t μ p + N.preWeight t p = μ p + N.postWeight t p := by
    intro p
    have hle := hen p
    simp only [QPNNet.fire]
    omega
  have hsum : ∑ p : P, (N.fire t μ p + N.preWeight t p) =
      ∑ p : P, (μ p + N.postWeight t p) :=
    Finset.sum_congr rfl fun p _ ↦ h1 p
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcons t] at hsum
  exact Nat.add_right_cancel hsum

/-- Every firing sequence in a conservative QPN preserves the total token count. -/
theorem QPNNet.sum_eq_of_firesSeq {N : QPNNet P T} (hcons : N.IsConservative)
    {μ₀ μ : P → ℕ} {σ : List T} (h : N.FiresSeq μ₀ σ μ) :
    ∑ p : P, μ p = ∑ p : P, μ₀ p := by
  induction h with
  | nil _ => rfl
  | cons hstep _ ih =>
    rw [ih, hstep.2, N.sum_fire_eq hcons hstep.1]

/-- In a conservative QPN, every reachable marking has the same total token count as `μ₀`. -/
theorem QPNNet.sum_eq_of_reachable {N : QPNNet P T} (hcons : N.IsConservative)
    {μ₀ μ : P → ℕ} (h : N.Reachable μ₀ μ) :
    ∑ p : P, μ p = ∑ p : P, μ₀ p :=
  let ⟨_, hσ⟩ := h; N.sum_eq_of_firesSeq hcons hσ

/-- In a conservative QPN, every place count in a reachable marking is bounded by the total token
count `∑ q, μ₀ q`. -/
theorem QPNNet.marking_le_sum_of_reachable {N : QPNNet P T} (hcons : N.IsConservative)
    {μ₀ μ : P → ℕ} (h : N.Reachable μ₀ μ) (p : P) :
    μ p ≤ ∑ q : P, μ₀ q := by
  rw [← N.sum_eq_of_reachable hcons h]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)

end NetDynamics

section FullQPN

/-- A set-valued token marking $\mu_t : P \to \mathcal{P}(D)$ assigning the set of $q$-tokens
residing in each place (Definition 1, item 5, `main.tex:79`). -/
abbrev TokenMarking (D : Type w) (P : Type u) := P → Finset D

/-- A token marking partitions the finite token set `D` across the places `P`: distinct places
hold disjoint token sets and every token resides in some place (`main.tex:62, 84`). -/
def IsPartitionMarking {D : Type w} {P : Type u} [Fintype D] [Fintype P] [DecidableEq D]
    (μ : TokenMarking D P) : Prop :=
  Pairwise (Function.onFun Disjoint μ) ∧ Finset.univ.biUnion μ = Finset.univ

/-- Characterization of `IsPartitionMarking μ`. -/
theorem isPartitionMarking_iff {D : Type w} {P : Type u} [Fintype D] [Fintype P] [DecidableEq D]
    (μ : TokenMarking D P) :
    IsPartitionMarking μ ↔
      Pairwise (Function.onFun Disjoint μ) ∧ Finset.univ.biUnion μ = Finset.univ :=
  Iff.rfl

/-- The cardinality marking vector associated to a set-valued token marking
(`main.tex:172-174, 454`). -/
def cardMarking {D : Type w} {P : Type u} (μ : TokenMarking D P) : P → ℕ :=
  fun p ↦ (μ p).card

/-- The sum of place cardinalities of a partitioning token marking equals the total number of
$q$-tokens `|D|`. -/
theorem sum_cardMarking_of_isPartition {D : Type w} {P : Type u} [Fintype D] [Fintype P]
    [DecidableEq D] {μ : TokenMarking D P} (h : IsPartitionMarking μ) :
    ∑ p : P, cardMarking μ p = Fintype.card D := by
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset P) μ := fun p _ q _ hpq ↦ h.1 hpq
  calc
    ∑ p : P, cardMarking μ p = (Finset.univ.biUnion μ).card :=
      (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset D).card := by rw [h.2]
    _ = Fintype.card D := Finset.card_univ

/-- An assignment $v_t(P_i)$ of normalized `q`-qubit quantum states (`Cslib.Quantum.Qubits q`) to
the $q$-tokens present in each place under marking `μ` (Definition 1, item 6, `main.tex:81`). -/
@[ext]
structure QubitAssignment (D : Type w) (P : Type u) (q : ℕ) (μ : TokenMarking D P) where
  /-- Quantum state assigned to token `d` residing in place `p`. -/
  state : ∀ (p : P) (d : D), d ∈ μ p → Cslib.Quantum.Qubits q
  /-- Every assigned multi-qubit state is a unit vector in `Cslib.Quantum.Qubits q`. -/
  norm_state : ∀ (p : P) (d : D) (hd : d ∈ μ p), ‖state p d hd‖ = 1

/-- Full 6-tuple $(D, P, T, E, \mu_t, v_t)$ defining a Quantum Petri Net with `q`-qubit $q$-tokens
(Definition 1, `main.tex:72-82`). -/
@[ext]
structure QuantumPetriNet (D : Type w) (P : Type u) (T : Type v) (q : ℕ)
    [Fintype D] [Fintype P] [Fintype T] [DecidableEq D] [DecidableEq P] [DecidableEq T] where
  /-- Nonemptiness of the $q$-token set ($n \ge 1$). -/
  nonemptyToken : Nonempty D
  /-- Underlying finite place-transition-arc net `(P, T, E)`. -/
  net : QPNNet P T
  /-- Time-indexed token markings $\mu_t : P \to \mathcal{P}(D)$ ($t = 0, 1, 2, \dots$). -/
  marking : ℕ → TokenMarking D P
  /-- Each marking partitions the conserved token set `D` across the places `P`. -/
  marking_partition : ∀ step : ℕ, IsPartitionMarking (marking step)
  /-- Time-indexed qubit assignments $v_t(P_i)$ on the tokens in each place. -/
  qubits : ∀ step : ℕ, QubitAssignment D P q (marking step)

section QuantumPetriNetAPI

variable {D : Type w} {P : Type u} {T : Type v}
  [Fintype D] [Fintype P] [Fintype T] [DecidableEq D] [DecidableEq P] [DecidableEq T]

/-- The initial cardinality marking $\mu_0$ of a Quantum Petri Net (`main.tex:171-175`). -/
def QuantumPetriNet.initCardMarking {q : ℕ} (Q : QuantumPetriNet D P T q) : P → ℕ :=
  cardMarking (Q.marking 0)

/-- Pointwise evaluation of `Q.initCardMarking`. -/
theorem QuantumPetriNet.initCardMarking_apply {q : ℕ} (Q : QuantumPetriNet D P T q) (p : P) :
    Q.initCardMarking p = (Q.marking 0 p).card := by rfl

/-- The initial cardinality marking of a Quantum Petri Net sums to `Fintype.card D`. -/
theorem QuantumPetriNet.sum_initCardMarking {q : ℕ} (Q : QuantumPetriNet D P T q) :
    ∑ p : P, Q.initCardMarking p = Fintype.card D :=
  sum_cardMarking_of_isPartition (Q.marking_partition 0)

end QuantumPetriNetAPI

end FullQPN

section MarkingBound

/-- The maximum number of possible cardinality markings for `n` tokens distributed among `m`
places, $L = \binom{n + m - 1}{m - 1}$ (Definition 3, `main.tex:141-142`). -/
def maxMarkings (n m : ℕ) : ℕ :=
  Nat.choose (n + m - 1) (m - 1)

/-- Binomial formula for `maxMarkings n m`. -/
theorem maxMarkings_eq (n m : ℕ) : maxMarkings n m = Nat.choose (n + m - 1) (m - 1) := by rfl

/-- For $m \ge 1$ places, the maximum number of markings $L = \binom{n + m - 1}{m - 1}$ is
strictly positive. -/
theorem maxMarkings_pos {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : 0 < maxMarkings n m := by
  unfold maxMarkings
  exact Nat.choose_pos (by omega)

/-- A cardinality marking on `P` with fixed total token count `n`. -/
@[ext]
structure ConservativeMarking (P : Type u) [Fintype P] (n : ℕ) where
  /-- Number of tokens in each place. -/
  count : P → ℕ
  /-- Conservation invariant: total tokens across all places equals `n`. -/
  sum_eq : ∑ p : P, count p = n

/-- Canonical bijection between conservative markings on `P` with `n` tokens and unordered
`n`-element multisets `Sym P n` (stars and bars). -/
def conservativeMarkingEquivSym (P : Type u) [Fintype P] [DecidableEq P] (n : ℕ) :
    ConservativeMarking P n ≃ Sym P n where
  toFun μ :=
    ⟨Finset.univ.val.bind fun p ↦ Multiset.replicate (μ.count p) p, by
      rw [Multiset.card_bind]
      simpa [Multiset.card_replicate] using μ.sum_eq⟩
  invFun s :=
    ⟨fun p ↦ Multiset.count p s.val, by
      calc
        ∑ p : P, Multiset.count p s.val = ∑ p ∈ s.val.toFinset, Multiset.count p s.val :=
          (Finset.sum_subset (Finset.subset_univ _) fun p _ hp ↦ by
            simp only [Multiset.mem_toFinset] at hp
            exact Multiset.count_eq_zero.mpr hp).symm
        _ = s.val.card := Multiset.toFinset_sum_count_eq s.val
        _ = n := s.2⟩
  left_inv μ := by
    ext p
    change Multiset.count p (Finset.univ.val.bind fun q ↦ Multiset.replicate (μ.count q) q) =
      μ.count p
    rw [Multiset.count_bind]
    have hmap :
        (Finset.univ.val.map fun q ↦ Multiset.count p (Multiset.replicate (μ.count q) q)).sum =
          ∑ q : P, if q = p then μ.count q else 0 :=
      Finset.sum_congr rfl fun q _ ↦ Multiset.count_replicate p q (μ.count q)
    rw [hmap, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]
  right_inv s := by
    ext p
    change Multiset.count p
        (Finset.univ.val.bind fun q ↦ Multiset.replicate (Multiset.count q s.val) q) =
      Multiset.count p s.val
    rw [Multiset.count_bind]
    have hmap : (Finset.univ.val.map fun q ↦
        Multiset.count p (Multiset.replicate (Multiset.count q s.val) q)).sum =
        ∑ q : P, if q = p then Multiset.count q s.val else 0 :=
      Finset.sum_congr rfl fun q _ ↦ Multiset.count_replicate p q (Multiset.count q s.val)
    rw [hmap, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true]

instance instFintypeConservativeMarking (P : Type u) [Fintype P] [DecidableEq P] (n : ℕ) :
    Fintype (ConservativeMarking P n) :=
  Fintype.ofEquiv (Sym P n) (conservativeMarkingEquivSym P n).symm

/-- **Definition 3 (Exact Marking Count)** (`main.tex:141-142`): for any finite nonempty place set
`P` of cardinality $m = |P| \ge 1$ and any $n \in \mathbb{N}$, the number of cardinality markings
with total token count $n$ is exactly $L = \binom{n + m - 1}{m - 1}$. -/
theorem card_conservativeMarking (P : Type u) [Fintype P] [DecidableEq P] [Nonempty P] (n : ℕ) :
    Fintype.card (ConservativeMarking P n) = maxMarkings n (Fintype.card P) := by
  have hm : 1 ≤ Fintype.card P := Fintype.card_pos
  rw [Fintype.card_congr (conservativeMarkingEquivSym P n), Sym.card_sym_eq_choose]
  unfold maxMarkings
  have h1 : Fintype.card P + n - 1 = n + Fintype.card P - 1 := by omega
  have h2 : n ≤ n + Fintype.card P - 1 := by omega
  have h3 : n + Fintype.card P - 1 - n = Fintype.card P - 1 := by omega
  rw [h1, ← Nat.choose_symm h2, h3]

section ShortestPath

variable {P : Type u} {T : Type v} [Fintype P] [Fintype T] [DecidableEq P] [DecidableEq T]

/-- Intermediate marking after executing the first `i` steps of a firing sequence `σ` from `μ₀`
(for `i ≤ σ.length`). -/
private def traceAt (N : QPNNet P T) (μ₀ : P → ℕ) : List T → ℕ → P → ℕ
  | _, 0 => μ₀
  | [], _ + 1 => μ₀
  | t :: σ, i + 1 => traceAt N (N.fire t μ₀) σ i

private theorem firesSeq_take_drop {N : QPNNet P T} {μ₀ μ_d : P → ℕ} {σ : List T}
    (h : N.FiresSeq μ₀ σ μ_d) {i : ℕ} (hi : i ≤ σ.length) :
    N.FiresSeq μ₀ (σ.take i) (traceAt N μ₀ σ i) ∧
      N.FiresSeq (traceAt N μ₀ σ i) (σ.drop i) μ_d := by
  induction h generalizing i with
  | nil μ =>
    have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
    subst hi0
    exact ⟨.nil μ, .nil μ⟩
  | cons hstep hrest ih =>
    cases i with
    | zero =>
      exact ⟨.nil _, .cons hstep hrest⟩
    | succ i =>
      have hi' : i ≤ _ := Nat.le_of_succ_le_succ hi
      obtain ⟨htake, hdrop⟩ := ih hi'
      refine ⟨?_, ?_⟩
      · simpa [traceAt, hstep.2] using QPNNet.FiresSeq.cons hstep htake
      · simpa [traceAt, hstep.2] using hdrop

/-- **Definition 3 (Iteration Upper Bound, Sharp Form)** (`main.tex:141-142`): in any conservative
QPN with initial marking `μ₀` having total token count `n = ∑ p, μ₀ p` across `m = |P|` places, a
target marking `μ_d` is reachable from `μ₀` iff it is reachable within at most `L - 1` steps,
where $L = \binom{n + m - 1}{m - 1}$. -/
theorem QPNNet.reachable_iff_reachableWithin_maxMarkings_sub_one
    (N : QPNNet P T) (hcons : N.IsConservative) (μ₀ μ_d : P → ℕ) :
    N.Reachable μ₀ μ_d ↔
      N.ReachableWithin (maxMarkings (∑ p, μ₀ p) (Fintype.card P) - 1) μ₀ μ_d := by
  have : Nonempty P := N.nonemptyPlace
  set n := ∑ p : P, μ₀ p
  set L := maxMarkings n (Fintype.card P)
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun h ↦ h.reachable⟩
  suffices ∀ k : ℕ, ∀ σ : List T, σ.length = k → N.FiresSeq μ₀ σ μ_d →
      N.ReachableWithin (L - 1) μ₀ μ_d from this σ.length σ rfl hσ
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro σ hk hseq
    by_cases hle : k ≤ L - 1
    · exact ⟨σ, hk ▸ hle, hseq⟩
    · have hLlt : L < k + 1 := by
        have hLpos : 0 < L := maxMarkings_pos Fintype.card_pos n
        omega
      let f : Fin (k + 1) → ConservativeMarking P n := fun i ↦
        ⟨traceAt N μ₀ σ i.1, by
          have hi : i.1 ≤ σ.length := by omega
          exact N.sum_eq_of_firesSeq hcons (firesSeq_take_drop hseq hi).1⟩
      have hcard : Fintype.card (ConservativeMarking P n) < Fintype.card (Fin (k + 1)) := by
        rw [card_conservativeMarking, Fintype.card_fin]
        exact hLlt
      obtain ⟨i, j, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hcount_eq : traceAt N μ₀ σ i.1 = traceAt N μ₀ σ j.1 :=
        congrArg ConservativeMarking.count hfeq
      have hsplit : ∀ a b : Fin (k + 1), a.1 < b.1 →
          traceAt N μ₀ σ a.1 = traceAt N μ₀ σ b.1 → N.ReachableWithin (L - 1) μ₀ μ_d := by
        intro a b hab heq
        have ha : a.1 ≤ σ.length := by omega
        have hb : b.1 ≤ σ.length := by omega
        have h1 := (firesSeq_take_drop hseq ha).1
        have h2 := (firesSeq_take_drop hseq hb).2
        rw [← heq] at h2
        have hshort := h1.append h2
        have hlen : (σ.take a.1 ++ σ.drop b.1).length < k := by
          rw [List.length_append, List.length_take, List.length_drop]
          omega
        exact ih _ hlen _ rfl hshort
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact hsplit i j hlt hcount_eq
      · exact hsplit j i hgt hcount_eq.symm

/-- **Definition 3 (Iteration Upper Bound)** (`main.tex:141-142`): in any conservative QPN,
reachability is equivalent to reachability within $L = \binom{n + m - 1}{m - 1}$ steps. -/
theorem QPNNet.reachable_iff_reachableWithin_maxMarkings
    (N : QPNNet P T) (hcons : N.IsConservative) (μ₀ μ_d : P → ℕ) :
    N.Reachable μ₀ μ_d ↔
      N.ReachableWithin (maxMarkings (∑ p, μ₀ p) (Fintype.card P)) μ₀ μ_d := by
  rw [N.reachable_iff_reachableWithin_maxMarkings_sub_one hcons]
  exact ⟨fun h ↦ h.mono (Nat.sub_le _ _), fun h ↦ by
    rw [← N.reachable_iff_reachableWithin_maxMarkings_sub_one hcons]
    exact h.reachable⟩

end ShortestPath

end MarkingBound

end Papers.arxiv_2608_21428
