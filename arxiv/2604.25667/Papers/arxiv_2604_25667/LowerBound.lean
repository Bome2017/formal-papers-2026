module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jesper Larsson Träff, "Two Efficient
   Message-passing Exclusive Scan Algorithms", arXiv:2604.25667,
   https://arxiv.org/abs/2604.25667. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2604_25667.Defs
import Mathlib.Data.Fintype.Fin

/-!
# One-Ported Round Lower Bounds and Straight Doubling Inclusive Scan

This module formalizes the communication-round lower bounds and the baseline straight doubling
inclusive scan algorithm from Sections 1–2 of Jesper Larsson Träff, *"Two Efficient
Message-passing Exclusive Scan Algorithms"* (`arXiv:2604.25667`).

## Main definitions

* `Papers.arxiv_2604_25667.OnePortStep`, `OnePortProtocol`: general synchronous one-ported
  message-passing protocols with arbitrary local computation.
* `Papers.arxiv_2604_25667.causalKnowledge`: the set of processors whose initial input can
  causally influence a given processor after a sequence of one-ported rounds.
* `Papers.arxiv_2604_25667.straightDoublingSpecs`, `straightDoublingRun`: the straight
  doubling inclusive scan algorithm (`main.tex:319-338`, skips `s_k = 2^k`).

## Main results

* `Papers.arxiv_2604_25667.causalKnowledge_card_le`: after `k` one-ported rounds, each processor
  has information from at most `2^k` processors (`main.tex:186-188`).
* `Papers.arxiv_2604_25667.inclusiveScan_round_lower_bound`: any one-ported protocol solving the
  inclusive scan problem over a nontrivial cancellative semigroup requires at least
  `⌈log₂ p⌉` rounds (`main.tex:89-90, 184-188`).
* `Papers.arxiv_2604_25667.exclusiveScan_round_lower_bound`: any one-ported protocol solving the
  exclusive scan problem for `p ≥ 2` over a nontrivial cancellative semigroup requires at least
  `⌈log₂ (p - 1)⌉` rounds (`main.tex:89-91, 203-205`).
* `Papers.arxiv_2604_25667.straightDoubling_correct`: straight doubling computes the inclusive
  scan in `⌈log₂ p⌉` rounds with at most `⌈log₂ p⌉` operator applications per processor
  (`main.tex:319-338`).
-/

public section

namespace Papers.arxiv_2604_25667

/-! ### General One-Ported Message-Passing Protocols and Causal Cones -/

/-- One synchronous one-ported communication round of a general message-passing protocol with
local state type `S` and message type `M`. -/
structure OnePortStep (p : ℕ) (S M : Type*) where
  /-- One-ported send-receive topology for this round. -/
  topo : OnePortTopology p
  /-- Local message formation at processor `r` from its current local state. -/
  sendMsg : Fin p → S → M
  /-- Local state transition at processor `r` from its current state and received message. -/
  update : Fin p → S → Option M → S

/-- A synchronous one-ported message-passing protocol on `p` processors with inputs in `α`,
arbitrary local state space `S`, and arbitrary message alphabet `M`. -/
structure OnePortProtocol (p : ℕ) (α S M : Type*) where
  /-- Initial local state at processor `r` as a function of its own input `V r`. -/
  init : Fin p → α → S
  /-- Sequence of one-ported synchronous communication rounds. -/
  steps : List (OnePortStep p S M)
  /-- Final output extraction at processor `r` from its final local state. -/
  output : Fin p → S → α

/-- Execute one round of a general one-ported protocol across all `p` processors. -/
def execStep {p : ℕ} {S M : Type*} (step : OnePortStep p S M) (st : Fin p → S) : Fin p → S :=
  fun r ↦
    let incoming := match step.topo.recvFrom r with
      | some f => some (step.sendMsg f (st f))
      | none => none
    step.update r (st r) incoming

/-- Final local states produced by running a list of one-ported steps from initial state `st`. -/
def execSteps {p : ℕ} {S M : Type*} (steps : List (OnePortStep p S M)) (st : Fin p → S) :
    Fin p → S :=
  steps.foldl (fun cur step ↦ execStep step cur) st

/-- Output computed by processor `r` under `prot` on input vector `V`. -/
def OnePortProtocol.eval {p : ℕ} {α S M : Type*} (prot : OnePortProtocol p α S M)
    (V : Fin p → α) (r : Fin p) : α :=
  prot.output r (execSteps prot.steps (fun i ↦ prot.init i (V i)) r)

/-- Pointwise evaluation of `execStep`. -/
theorem execStep_apply {p : ℕ} {S M : Type*} (step : OnePortStep p S M) (st : Fin p → S)
    (r : Fin p) :
    execStep step st r =
      step.update r (st r)
        (match step.topo.recvFrom r with
        | some f => some (step.sendMsg f (st f))
        | none => none) := by
  rfl

@[simp]
theorem execSteps_nil {p : ℕ} {S M : Type*} (st : Fin p → S) :
    execSteps ([] : List (OnePortStep p S M)) st = st := by
  rfl

@[simp]
theorem execSteps_cons {p : ℕ} {S M : Type*} (step : OnePortStep p S M)
    (steps : List (OnePortStep p S M)) (st : Fin p → S) :
    execSteps (step :: steps) st = execSteps steps (execStep step st) := by
  rfl

/-- Characterization of `OnePortProtocol.eval` in terms of `execSteps`. -/
theorem OnePortProtocol.eval_eq {p : ℕ} {α S M : Type*} (prot : OnePortProtocol p α S M)
    (V : Fin p → α) (r : Fin p) :
    prot.eval V r = prot.output r (execSteps prot.steps (fun i ↦ prot.init i (V i)) r) := by
  rfl

/-- Causal knowledge propagation: `causalKnowledgeAux topos init r` is the set of processor ranks
whose initial inputs can reach processor `r` after the rounds `topos`. -/
private def causalKnowledgeAux {p : ℕ} :
    List (OnePortTopology p) → (Fin p → Finset (Fin p)) → Fin p → Finset (Fin p)
  | [], K => K
  | topo :: rest, K =>
    causalKnowledgeAux rest (fun r ↦
      match topo.recvFrom r with
      | some f => K r ∪ K f
      | none => K r)

/-- The set of processors whose initial inputs can causally influence processor `r` after executing
a sequence of one-ported topologies `topos`. -/
def causalKnowledge {p : ℕ} (topos : List (OnePortTopology p)) : Fin p → Finset (Fin p) :=
  causalKnowledgeAux topos (fun r ↦ {r})

private theorem causalKnowledgeAux_card_le {p : ℕ} (topos : List (OnePortTopology p))
    (K : Fin p → Finset (Fin p)) (c : ℕ) (hK : ∀ r, (K r).card ≤ c) :
    ∀ r, (causalKnowledgeAux topos K r).card ≤ c * 2 ^ topos.length := by
  induction topos generalizing K c with
  | nil =>
    intro r
    simpa [causalKnowledgeAux] using hK r
  | cons topo rest ih =>
    intro r
    have hstep : ∀ u, (match topo.recvFrom u with
        | some f => K u ∪ K f
        | none => K u).card ≤ c * 2 := by
      intro u
      cases topo.recvFrom u with
      | none =>
        dsimp only
        have := hK u
        omega
      | some f =>
        dsimp only
        have hu := hK u
        have hf := hK f
        have hunion := Finset.card_union_le (K u) (K f)
        omega
    have hrec := ih _ (c * 2) hstep r
    simpa [causalKnowledgeAux, List.length_cons, pow_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using hrec

/-- After `k` one-ported communication rounds, any processor can have information from at most
`2^k` processors (`main.tex:186-188`). -/
theorem causalKnowledge_card_le {p : ℕ} (topos : List (OnePortTopology p)) (r : Fin p) :
    (causalKnowledge topos r).card ≤ 2 ^ topos.length := by
  have hinit : ∀ u : Fin p, ({u} : Finset (Fin p)).card ≤ 1 := fun u ↦ by simp
  have h := causalKnowledgeAux_card_le topos (fun u ↦ {u}) 1 hinit r
  simpa [causalKnowledge] using h

private theorem execSteps_congr_on_causalKnowledgeAux {p : ℕ} {α S M : Type*}
    (steps : List (OnePortStep p S M)) (K : Fin p → Finset (Fin p))
    (st₁ st₂ : Fin p → S) (V₁ V₂ : Fin p → α)
    (hagree : ∀ r, (∀ i ∈ K r, V₁ i = V₂ i) → st₁ r = st₂ r) :
    ∀ r, (∀ i ∈ causalKnowledgeAux (steps.map OnePortStep.topo) K r, V₁ i = V₂ i) →
      execSteps steps st₁ r = execSteps steps st₂ r := by
  induction steps generalizing K st₁ st₂ with
  | nil =>
    intro r hr
    exact hagree r hr
  | cons step rest ih =>
    intro r hr
    let K' : Fin p → Finset (Fin p) := fun u ↦
      match step.topo.recvFrom u with
      | some f => K u ∪ K f
      | none => K u
    apply ih K' (execStep step st₁) (execStep step st₂)
    · intro u hu
      simp only [execStep]
      cases hrecv : step.topo.recvFrom u with
      | none =>
        simp only [K', hrecv] at hu
        rw [hagree u hu]
      | some f =>
        simp only [K', hrecv] at hu
        have hu' : ∀ i ∈ K u, V₁ i = V₂ i := fun i hi ↦ hu i (Finset.mem_union_left _ hi)
        have hf' : ∀ i ∈ K f, V₁ i = V₂ i := fun i hi ↦ hu i (Finset.mem_union_right _ hi)
        dsimp only
        rw [hagree u hu', hagree f hf']
    · simpa [K', List.map_cons, causalKnowledgeAux] using hr

/-- Indistinguishability lemma: if two input vectors agree on processor `r`'s causal knowledge set,
then `prot` produces the exact same output at processor `r`. -/
theorem OnePortProtocol.eval_congr_on_causalKnowledge {p : ℕ} {α S M : Type*}
    (prot : OnePortProtocol p α S M) (V₁ V₂ : Fin p → α) (r : Fin p)
    (hV : ∀ i ∈ causalKnowledge (prot.steps.map OnePortStep.topo) r, V₁ i = V₂ i) :
    prot.eval V₁ r = prot.eval V₂ r := by
  simp only [OnePortProtocol.eval]
  congr 1
  apply execSteps_congr_on_causalKnowledgeAux prot.steps (fun u ↦ {u})
    (fun i ↦ prot.init i (V₁ i)) (fun i ↦ prot.init i (V₂ i)) V₁ V₂
  · intro u hu
    have : V₁ u = V₂ u := hu u (Finset.mem_singleton_self u)
    rw [this]
  · exact hV

/-- Modifying a single coordinate `i ∈ [lo, hi]` strictly changes `rangeProd` in any cancellative
semigroup. -/
private theorem rangeProd_ne_of_single_change {α : Type*} [Semigroup α] [IsCancelMul α]
    {p : ℕ} {a b : α} (hab : a ≠ b) {lo hi : ℕ} (hlo : lo ≤ hi) (hhi : hi < p)
    (i : Fin p) (hi_lo : lo ≤ i.1) (hi_hi : i.1 ≤ hi) :
    rangeProd (fun _ : Fin p ↦ a) lo hi hlo hhi ≠
      rangeProd (fun j : Fin p ↦ if j = i then b else a) lo hi hlo hhi := by
  let Va : Fin p → α := fun _ ↦ a
  let Vb : Fin p → α := fun j ↦ if j = i then b else a
  change rangeProd Va lo hi hlo hhi ≠ rangeProd Vb lo hi hlo hhi
  intro heq
  by_cases h1 : lo = i.1
  · by_cases h2 : i.1 = hi
    · have hlo' : lo = hi := by omega
      rw [rangeProd_congr_bounds Va hlo' rfl hlo hhi le_rfl hhi, rangeProd_self,
        rangeProd_congr_bounds Vb hlo' rfl hlo hhi le_rfl hhi, rangeProd_self] at heq
      have hfi : (⟨hi, hhi⟩ : Fin p) = i := Fin.ext h2.symm
      simp only [Va, Vb, hfi, ↓reduceIte] at heq
      exact hab heq
    · have hleft : rangeProd Va lo i.1 (by omega) i.2 *
          rangeProd Va (i.1 + 1) hi (by omega) hhi =
          rangeProd Vb lo i.1 (by omega) i.2 *
          rangeProd Vb (i.1 + 1) hi (by omega) hhi := by
        rw [rangeProd_append Va (by omega) (by omega) hhi,
          rangeProd_append Vb (by omega) (by omega) hhi]
        exact heq
      have hright : rangeProd Va (i.1 + 1) hi (by omega) hhi =
          rangeProd Vb (i.1 + 1) hi (by omega) hhi := by
        refine rangeProd_congr (by omega) hhi fun j hj1 _ ↦ ?_
        have hne : j ≠ i := fun hji ↦ by omega
        simp [Va, Vb, hne]
      rw [hright] at hleft
      have hcancel := mul_right_cancel hleft
      rw [rangeProd_congr_bounds Va h1 rfl (by omega) i.2 le_rfl i.2, rangeProd_self,
        rangeProd_congr_bounds Vb h1 rfl (by omega) i.2 le_rfl i.2, rangeProd_self] at hcancel
      simp only [Va, Vb, ↓reduceIte] at hcancel
      exact hab hcancel
  · by_cases h2 : i.1 = hi
    · have hsplit : rangeProd Va lo (i.1 - 1) (by omega) (by omega) *
          rangeProd Va i.1 hi (by omega) hhi =
          rangeProd Vb lo (i.1 - 1) (by omega) (by omega) *
          rangeProd Vb i.1 hi (by omega) hhi := by
        have hinc : (i.1 - 1) + 1 = i.1 := by omega
        rw [rangeProd_congr_bounds Va hinc.symm rfl (by omega) hhi (by omega) hhi,
          rangeProd_append Va (by omega) (by omega) hhi,
          rangeProd_congr_bounds Vb hinc.symm rfl (by omega) hhi (by omega) hhi,
          rangeProd_append Vb (by omega) (by omega) hhi]
        exact heq
      have hpref : rangeProd Va lo (i.1 - 1) (by omega) (by omega) =
          rangeProd Vb lo (i.1 - 1) (by omega) (by omega) := by
        refine rangeProd_congr (by omega) (by omega) fun j _ hj2 ↦ ?_
        have hne : j ≠ i := fun hji ↦ by omega
        simp [Va, Vb, hne]
      rw [hpref] at hsplit
      have hcancel := mul_left_cancel hsplit
      rw [rangeProd_congr_bounds Va h2 rfl (by omega) hhi le_rfl hhi, rangeProd_self,
        rangeProd_congr_bounds Vb h2 rfl (by omega) hhi le_rfl hhi, rangeProd_self] at hcancel
      have hfi : (⟨hi, hhi⟩ : Fin p) = i := Fin.ext h2.symm
      simp only [Va, Vb, hfi, ↓reduceIte] at hcancel
      exact hab hcancel
    · have hsplit1 : rangeProd Va lo i.1 (by omega) i.2 *
          rangeProd Va (i.1 + 1) hi (by omega) hhi =
          rangeProd Vb lo i.1 (by omega) i.2 *
          rangeProd Vb (i.1 + 1) hi (by omega) hhi := by
        rw [rangeProd_append Va (by omega) (by omega) hhi,
          rangeProd_append Vb (by omega) (by omega) hhi]
        exact heq
      have hright : rangeProd Va (i.1 + 1) hi (by omega) hhi =
          rangeProd Vb (i.1 + 1) hi (by omega) hhi := by
        refine rangeProd_congr (by omega) hhi fun j hj1 _ ↦ ?_
        have hne : j ≠ i := fun hji ↦ by omega
        simp [Va, Vb, hne]
      rw [hright] at hsplit1
      have hmid := mul_right_cancel hsplit1
      have hinc : i.1 = (i.1 - 1) + 1 := by omega
      rw [rangeProd_congr_bounds Va rfl hinc (by omega) i.2 (by omega) (by omega),
        rangeProd_succ Va (by omega) (by omega),
        rangeProd_congr_bounds Vb rfl hinc (by omega) i.2 (by omega) (by omega),
        rangeProd_succ Vb (by omega) (by omega)] at hmid
      have hpref : rangeProd Va lo (i.1 - 1) (by omega) (by omega) =
          rangeProd Vb lo (i.1 - 1) (by omega) (by omega) := by
        refine rangeProd_congr (by omega) (by omega) fun j _ hj2 ↦ ?_
        have hne : j ≠ i := fun hji ↦ by omega
        simp [Va, Vb, hne]
      rw [hpref] at hmid
      have hcancel := mul_left_cancel hmid
      have hfi : (⟨(i.1 - 1) + 1, by omega⟩ : Fin p) = i := Fin.ext hinc.symm
      simp only [Va, Vb, hfi, ↓reduceIte] at hcancel
      exact hab hcancel

/-- Communication-round lower bound for the inclusive scan problem: any synchronous one-ported
message-passing protocol solving the inclusive scan for all `p`-processor inputs over a nontrivial
cancellative semigroup requires at least `⌈log₂ p⌉` rounds (`main.tex:89-90, 184-188`). -/
theorem inclusiveScan_round_lower_bound {p : ℕ} {α S M : Type*}
    [Semigroup α] [IsCancelMul α] [Nontrivial α]
    (prot : OnePortProtocol p α S M)
    (hsolves : ∀ (V : Fin p → α) (r : Fin p), prot.eval V r = inclusiveScan V r) :
    Nat.clog 2 p ≤ prot.steps.length := by
  by_cases hp : p = 0
  · subst hp
    simp
  · obtain ⟨a, b, hab⟩ := exists_pair_ne α
    let last : Fin p := ⟨p - 1, by omega⟩
    let K := causalKnowledge (prot.steps.map OnePortStep.topo) last
    have hmem : ∀ i : Fin p, i ∈ K := by
      intro i
      by_contra hnot
      let Va : Fin p → α := fun _ ↦ a
      let Vb : Fin p → α := fun j ↦ if j = i then b else a
      have hagree : ∀ j ∈ K, Va j = Vb j := by
        intro j hj
        have hne : j ≠ i := fun hji ↦ hnot (hji ▸ hj)
        simp [Va, Vb, hne]
      have heval := prot.eval_congr_on_causalKnowledge Va Vb last hagree
      rw [hsolves Va last, hsolves Vb last, inclusiveScan_eq_rangeProd,
        inclusiveScan_eq_rangeProd] at heval
      exact rangeProd_ne_of_single_change hab (Nat.zero_le _) last.2 i (Nat.zero_le _)
        (by dsimp [last]; omega) heval
    have hcard : p ≤ K.card := by
      have huniv : Finset.univ ⊆ K := fun i _ ↦ hmem i
      have := Finset.card_le_card huniv
      simpa using this
    have hbound : K.card ≤ 2 ^ prot.steps.length := by
      simpa [K] using causalKnowledge_card_le (prot.steps.map OnePortStep.topo) last
    exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (le_trans hcard hbound)

/-- Communication-round lower bound for the exclusive scan problem: any synchronous one-ported
message-passing protocol solving the exclusive scan for `p ≥ 2` processors over a nontrivial
cancellative semigroup requires at least `⌈log₂ (p - 1)⌉` rounds (`main.tex:89-91, 203-205`). -/
theorem exclusiveScan_round_lower_bound {p : ℕ} {α S M : Type*}
    [Semigroup α] [IsCancelMul α] [Nontrivial α]
    (hp : 2 ≤ p) (prot : OnePortProtocol p α S M)
    (hsolves : ∀ (V : Fin p → α) (r : Fin p) (hr : 0 < r.1),
      prot.eval V r = exclusiveScan V r hr) :
    Nat.clog 2 (p - 1) ≤ prot.steps.length := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let last : Fin p := ⟨p - 1, by omega⟩
  have hlast : 0 < last.1 := by dsimp [last]; omega
  let K := causalKnowledge (prot.steps.map OnePortStep.topo) last
  let S : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ i.1 < p - 1)
  have hsub : S ⊆ K := by
    intro i hi
    have hi_lt : i.1 < p - 1 := (Finset.mem_filter.mp hi).2
    by_contra hnot
    let Va : Fin p → α := fun _ ↦ a
    let Vb : Fin p → α := fun j ↦ if j = i then b else a
    have hagree : ∀ j ∈ K, Va j = Vb j := by
      intro j hj
      have hne : j ≠ i := fun hji ↦ hnot (hji ▸ hj)
      simp [Va, Vb, hne]
    have heval := prot.eval_congr_on_causalKnowledge Va Vb last hagree
    rw [hsolves Va last hlast, hsolves Vb last hlast, exclusiveScan_eq_rangeProd,
      exclusiveScan_eq_rangeProd] at heval
    exact rangeProd_ne_of_single_change hab (Nat.zero_le _) (by omega) i (Nat.zero_le _)
      (by dsimp [last]; omega) heval
  have hScard : S.card = p - 1 := by
    let emb : Fin (p - 1) ↪ Fin p :=
      ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ by
        dsimp only at h
        exact Fin.ext (congrArg (Fin.val : Fin p → ℕ) h)⟩
    have hbij : S = (Finset.univ : Finset (Fin (p - 1))).map emb := by
      ext x
      simp only [S, emb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hx
        exact ⟨⟨x.1, hx⟩, rfl⟩
      · rintro ⟨y, rfl⟩
        exact y.2
    rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hcard : p - 1 ≤ K.card := by
    rw [← hScard]
    exact Finset.card_le_card hsub
  have hbound : K.card ≤ 2 ^ prot.steps.length := by
    simpa [K] using causalKnowledge_card_le (prot.steps.map OnePortStep.topo) last
  exact (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr (le_trans hcard hbound)

/-! ### Baseline Straight Doubling Inclusive Scan (`main.tex:319-338`) -/

/-- Round schedule for the straight doubling inclusive scan (`s_k = 2^k` for `0 ≤ k < ⌈log₂ p⌉`).
-/
def straightDoublingSpecs (p : ℕ) (α : Type*) [Semigroup α] : List (OnePortRoundSpec p α) :=
  (List.range (Nat.clog 2 p)).map (fun k ↦ straightDoublingSpec p (2 ^ k) α)

/-- Execution of the straight doubling inclusive scan algorithm (`main.tex:319-338`). -/
def straightDoublingRun {p : ℕ} {α : Type*} [Semigroup α] (V : Fin p → α) : ScanState p α :=
  execRounds (straightDoublingSpecs p α) V (initInclusiveState V)

/-- Number of communication rounds of straight doubling inclusive scan is `⌈log₂ p⌉`. -/
theorem straightDoublingSpecs_length (p : ℕ) (α : Type*) [Semigroup α] :
    (straightDoublingSpecs p α).length = Nat.clog 2 p := by
  simp [straightDoublingSpecs]

/-- Characterization of `straightDoublingRun` as executing `straightDoublingSpecs`. -/
theorem straightDoublingRun_eq_execRounds {p : ℕ} {α : Type*} [Semigroup α] (V : Fin p → α) :
    straightDoublingRun V = execRounds (straightDoublingSpecs p α) V (initInclusiveState V) := by
  rfl

private theorem execRounds_straightDoubling_inv {p : ℕ} {α : Type*} [Semigroup α]
    (V : Fin p → α) (m : ℕ) :
    (∀ r : Fin p,
      (execRounds ((List.range m).map (fun k ↦ straightDoublingSpec p (2 ^ k) α))
        V (initInclusiveState V)).buf r =
        some (rangeProd V (r.1 + 1 - 2 ^ m) r.1
          (by have := Nat.one_le_two_pow (n := m); omega) r.2)) ∧
    (∀ r : Fin p,
      (execRounds ((List.range m).map (fun k ↦ straightDoublingSpec p (2 ^ k) α))
        V (initInclusiveState V)).opCount r ≤ m) := by
  induction m with
  | zero =>
    constructor
    · intro r
      simp only [List.range_zero, List.map_nil, execRounds_nil, initInclusiveState_buf, pow_zero]
      congr 1
      have hlo : r.1 + 1 - 1 = r.1 := by omega
      rw [rangeProd_congr_bounds V hlo rfl (by omega) r.2 le_rfl r.2, rangeProd_self]
    · intro r
      simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, execRounds_append,
      execRounds_cons, execRounds_nil]
    constructor
    · intro r
      have hstep := execOnePortRound_straightDoubling_inv (Nat.one_le_two_pow (n := m)) V _ ih.1 r
      rw [hstep]
      congr 1
      have hpow : 2 * 2 ^ m = 2 ^ (m + 1) := by rw [pow_succ, Nat.mul_comm]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      exact rangeProd_congr_bounds V (by rw [hpow]) rfl (by omega) r.2 (by omega) r.2
    · intro r
      have hstep := execOnePortRound_straightDoubling_opCount_le (p := p) (s := 2 ^ m) V
        (execRounds ((List.range m).map (fun k ↦ straightDoublingSpec p (2 ^ k) α))
          V (initInclusiveState V)) r
      have hprev := ih.2 r
      omega

/-- Correctness, round count, and operator bound for the straight doubling inclusive scan
algorithm (`main.tex:319-338`): computes `inclusiveScan V r` for all `0 ≤ r < p` in `⌈log₂ p⌉`
send-receive communication rounds with at most `⌈log₂ p⌉` applications of `⊕` per processor. -/
theorem straightDoubling_correct {p : ℕ} {α : Type*} [Semigroup α] (V : Fin p → α) :
    (straightDoublingSpecs p α).length = Nat.clog 2 p ∧
    (∀ r : Fin p, (straightDoublingRun V).buf r = some (inclusiveScan V r)) ∧
    (∀ r : Fin p, (straightDoublingRun V).opCount r ≤ Nat.clog 2 p) := by
  refine ⟨straightDoublingSpecs_length p α, ?_, ?_⟩
  · intro r
    have hinv := (execRounds_straightDoubling_inv V (Nat.clog 2 p)).1 r
    have hpow : p ≤ 2 ^ Nat.clog 2 p := Nat.le_pow_clog Nat.one_lt_two p
    rw [straightDoublingRun, straightDoublingSpecs, hinv, inclusiveScan_eq_rangeProd]
    congr 1
    exact rangeProd_congr_bounds V (by omega) rfl (by omega) r.2 (Nat.zero_le _) r.2
  · intro r
    exact (execRounds_straightDoubling_inv V (Nat.clog 2 p)).2 r

end Papers.arxiv_2604_25667
