module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangxu Yang, Jiapeng Zhang, "Exponential
   Separation of Quantum and Classical One-Way Numbers-on-Forehead Communication",
   arXiv:2603.22795, https://arxiv.org/abs/2603.22795. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Communication.NOF.Discrepancy
public import CslibFrontier.Computability.Communication.NOF.Protocol
public import CslibFrontier.Computability.RandomizedCost
public import CslibFrontier.Probability.Entropy
public import CslibFrontier.Probability.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Hamming
import CslibFrontier.Probability.Divergence
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for One-Way NOF Communication and Information Theory

This module formalizes Section 2 (`Preliminaries.tex`, arXiv:2603.22795) on top of canonical
`Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- Two-party and multiparty one-way Numbers-on-Forehead (NOF) communication models for search
  problems (`OneWayTwoPartyProtocol`, `OneWayNOFProtocol`), together with the generalized model
  (`PlayerOneOnceNOFProtocol`, abstract of `main.tex`) where Player 1 speaks once and the
  remaining players communicate freely, and Yao's minimax averaging principle via
  `Cslib.RandomizedCost`.
- Cylinder intersections (`IsCylinder`, `IsCylinderIntersection`), Shannon and conditional
  entropy (`shannonEntropy`, `condEntropy`), base-2 binary entropy (`binaryEntropy`), mutual
  information (`mutualInfo`), Hamming distance (`hammingDistance`), and total variation distance
  (`tvDistance`).
- Subadditivity of entropy for `d` random variables (`entropy_subadditivity`, Lemma `subadditivity`
  at `Preliminaries.tex:33-38`) and the Data Processing Inequality for finite Markov chains
  (`data_processing_inequality`, Lemma `data_process` at `Preliminaries.tex:48-53`).
-/

public section

namespace Papers.arxiv_2603_22795

open Cslib Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal Cslib.Probability.PMF

universe u v w

/-! ### Communication complexity models (`Preliminaries.tex:4-15`) -/

/-- A deterministic two-party one-way communication protocol for a search problem on `X × Y` with
answers in `Z`: Alice sends a message of length `msgLen` bits depending on `x : X`, and Bob
outputs `bobOut y m : Z` (`Preliminaries.tex:4-6`). -/
@[ext]
structure OneWayTwoPartyProtocol (X : Type u) (Y : Type v) (Z : Type w) where
  /-- Length in bits of Alice's single message. -/
  msgLen : ℕ
  /-- Alice's message function. -/
  aliceMsg : X → BitString msgLen
  /-- Bob's output function given his input and Alice's message. -/
  bobOut : Y → BitString msgLen → Z

namespace OneWayTwoPartyProtocol

variable {X : Type u} {Y : Type v} {Z : Type w}

/-- The output of a deterministic two-party one-way protocol on input `(x, y)`. -/
def run (p : OneWayTwoPartyProtocol X Y Z) (xy : X × Y) : Z :=
  p.bobOut xy.2 (p.aliceMsg xy.1)

/-- Deterministic two-party one-way protocols packaged as a `Cslib.RandomizedCost` model
(`Preliminaries.tex:4-8`). -/
def randomizedCost (X : Type u) (Y : Type v) (Z : Type w) :
    RandomizedCost (OneWayTwoPartyProtocol X Y Z) (X × Y) Z :=
  ⟨run, msgLen⟩

/-- A public-coin randomized two-party one-way communication protocol: a distribution over
deterministic one-way protocols (`Preliminaries.tex:4-6`). -/
abbrev PublicCoin (X : Type u) (Y : Type v) (Z : Type w) : Type (max u v w) :=
  PMF (OneWayTwoPartyProtocol X Y Z)

/-- Randomized one-way two-party communication complexity of a search problem `R` with error `δ`
(`Preliminaries.tex:4-6`). -/
noncomputable def randomizedComplexity (δ : ℝ) (R : X × Y → Z → Prop) : ℕ∞ :=
  (randomizedCost X Y Z).ecomplexity δ R Set.univ

/-- Distributional one-way two-party communication complexity of `R` under `ν` with error `δ`
(`Preliminaries.tex:8`). -/
noncomputable def distributionalComplexity (δ : ℝ) (R : X × Y → Z → Prop) (ν : PMF (X × Y)) :
    ℕ∞ :=
  (randomizedCost X Y Z).distributionalComplexity δ R ν

/-- Yao's minimax averaging bound for two-party one-way protocols (`Preliminaries.tex:8`):
the distributional complexity under any input distribution `ν` is at most the public-coin
randomized complexity. -/
theorem distributionalComplexity_le_randomizedComplexity (δ : ℝ) (R : X × Y → Z → Prop)
    (ν : PMF (X × Y)) :
    distributionalComplexity δ R ν ≤ randomizedComplexity δ R :=
  (randomizedCost X Y Z).distributionalComplexity_le_ecomplexity fun _ _ => trivial

end OneWayTwoPartyProtocol

/-- A deterministic `(k + 1)`-party one-way Numbers-on-Forehead (NOF) communication protocol
for a search problem on `∀ i : Fin (k + 1), X i` with outputs in `Z` (`Preliminaries.tex:10-12`).
Players `0, 1, ..., k - 1` each send a single message in order based on their NOF view and all
previously sent messages; the last player `Fin.last k` then outputs an answer in `Z`. -/
@[ext]
structure OneWayNOFProtocol {k : ℕ} (X : Fin (k + 1) → Type v) (Z : Type w) where
  /-- Length in bits of the message sent by player `i : Fin k`. -/
  msgLen : Fin k → ℕ
  /-- Message sent by player `i : Fin k` given their NOF view `x_{-i}` and all prior messages. -/
  send : (i : Fin k) → NOF.View X i.castSucc →
    ((j : Fin k) → j.val < i.val → BitString (msgLen j)) → BitString (msgLen i)
  /-- Answer output by the last player `Fin.last k` given their NOF view and all messages. -/
  decide : NOF.View X (Fin.last k) → ((j : Fin k) → BitString (msgLen j)) → Z

namespace OneWayNOFProtocol

variable {k : ℕ} {X : Fin (k + 1) → Type v} {Z : Type w}

/-- Auxiliary recursion computing the prefix of messages sent by players with index `< t`. -/
private def transcriptAux (p : OneWayNOFProtocol X Z) (x : ∀ i, X i) :
    (t : ℕ) → (j : Fin k) → j.val < t → BitString (p.msgLen j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | t + 1, j, hj =>
      if hlt : j.val < t then
        transcriptAux p x t j hlt
      else
        p.send j (NOF.view j.castSucc x) fun j' hj' =>
          transcriptAux p x t j' (by omega)

private theorem transcriptAux_eq_of_lt (p : OneWayNOFProtocol X Z) (x : ∀ i, X i) :
    ∀ {t₁ t₂ : ℕ}, t₁ ≤ t₂ → ∀ (j : Fin k) (hj₁ : j.val < t₁) (hj₂ : j.val < t₂),
      transcriptAux p x t₁ j hj₁ = transcriptAux p x t₂ j hj₂ := by
  intro t₁ t₂ ht
  induction ht with
  | refl => intro _ _ _; rfl
  | @step m hle ih =>
      intro j hj₁ hj₂
      have hlt : j.val < m := lt_of_lt_of_le hj₁ hle
      rw [ih j hj₁ hlt]
      simp [transcriptAux, hlt]

/-- The message sent by player `i : Fin k` on input `x`. -/
def transcript (p : OneWayNOFProtocol X Z) (x : ∀ i, X i) (i : Fin k) :
    BitString (p.msgLen i) :=
  transcriptAux p x k i i.isLt

/-- Unfolding equation for the `i`-th message in a one-way NOF protocol. -/
theorem transcript_apply (p : OneWayNOFProtocol X Z) (x : ∀ i, X i) (i : Fin k) :
    p.transcript x i =
      p.send i (NOF.view i.castSucc x) (fun j _ => p.transcript x j) := by
  have h1 : p.transcript x i = transcriptAux p x (i.val + 1) i (Nat.lt_succ_self _) :=
    (transcriptAux_eq_of_lt p x i.isLt i (Nat.lt_succ_self _) i.isLt).symm
  rw [h1]
  simp only [transcriptAux, lt_irrefl, ↓reduceDIte]
  congr 1
  funext j hj
  exact transcriptAux_eq_of_lt p x (le_of_lt i.isLt) j hj j.isLt

/-- The output of a deterministic one-way NOF protocol on input `x`. -/
def run (p : OneWayNOFProtocol X Z) (x : ∀ i, X i) : Z :=
  p.decide (NOF.view (Fin.last k) x) (p.transcript x)

/-- Total communication cost (sum of message lengths of the first `k` players). -/
def cost (p : OneWayNOFProtocol X Z) : ℕ :=
  ∑ i : Fin k, p.msgLen i

/-- Deterministic one-way NOF protocols packaged as a `Cslib.RandomizedCost` model. -/
def randomizedCost (X : Fin (k + 1) → Type v) (Z : Type w) :
    RandomizedCost (OneWayNOFProtocol X Z) (∀ i, X i) Z :=
  ⟨run, cost⟩

/-- A public-coin randomized one-way NOF protocol (`Preliminaries.tex:10-12`). -/
abbrev PublicCoin (X : Fin (k + 1) → Type v) (Z : Type w) : Type (max v w) :=
  PMF (OneWayNOFProtocol X Z)

/-- Public-coin randomized one-way NOF communication complexity of a search problem `R` with
worst-case error `δ` (`Preliminaries.tex:10-12`). -/
noncomputable def randomizedComplexity (δ : ℝ) (R : (∀ i, X i) → Z → Prop) : ℕ∞ :=
  (randomizedCost X Z).ecomplexity δ R Set.univ

/-- Distributional one-way NOF communication complexity of `R` under `ν` with error `δ`. -/
noncomputable def distributionalComplexity (δ : ℝ) (R : (∀ i, X i) → Z → Prop)
    (ν : PMF (∀ i, X i)) : ℕ∞ :=
  (randomizedCost X Z).distributionalComplexity δ R ν

/-- Yao's minimax averaging bound for one-way NOF protocols (`Preliminaries.tex:8`). -/
theorem distributionalComplexity_le_randomizedComplexity (δ : ℝ) (R : (∀ i, X i) → Z → Prop)
    (ν : PMF (∀ i, X i)) :
    distributionalComplexity δ R ν ≤ randomizedComplexity δ R :=
  (randomizedCost X Z).distributionalComplexity_le_ecomplexity fun _ _ => trivial

end OneWayNOFProtocol

/-- Generalized `(p + 1)`-party NOF model from the abstract (`main.tex:98`), in which Player `0`
speaks once (`firstLen` bits depending on `x_{-0}`), and the remaining `p` players (`1, ..., p`)
may communicate interactively and freely (with depth at most `restCost`, seeing `x_0` in addition
to their NOF views), after which the last player outputs an answer in `Z` using their NOF view. -/
structure PlayerOneOnceNOFProtocol {p : ℕ} (hp : 0 < p) (X : Fin (p + 1) → Type v)
    (Z : Type w) where
  /-- Number of bits sent by Player `0`. -/
  firstLen : ℕ
  /-- Single message sent by Player `0`, depending only on `x_{-0}`. -/
  firstMsg : NOF.View X 0 → BitString firstLen
  /-- Upper bound on the communication depth of the remaining `p` players. -/
  restCost : ℕ
  /-- Interactive NOF protocol run by players `1, ..., p` after seeing `m₁` and `x_0`; its leaves
      return a decision rule for the last player `⟨p - 1, hp⟩` given their NOF view of the
      remaining coordinates. -/
  rest : BitString firstLen → X 0 →
    NOF.Protocol (fun i : Fin p => X i.succ)
      (NOF.View (fun i : Fin p => X i.succ) ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ → Z)
  /-- Depth bound on the interactive protocol of players `1, ..., p`. -/
  rest_depth_le : ∀ m₁ x₀, (rest m₁ x₀).depth ≤ restCost

namespace PlayerOneOnceNOFProtocol

variable {p : ℕ} {hp : 0 < p} {X : Fin (p + 1) → Type v} {Z : Type w}

/-- The output of a generalized Player-1-once NOF protocol on input `x`. -/
def run (π : PlayerOneOnceNOFProtocol hp X Z) (x : ∀ i, X i) : Z :=
  let m₁ := π.firstMsg (NOF.view 0 x)
  let xTail : ∀ i : Fin p, X i.succ := fun i => x i.succ
  ((π.rest m₁ (x 0)).run xTail) (NOF.view ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ xTail)

/-- Evaluation equation for `PlayerOneOnceNOFProtocol.run`. -/
theorem run_eq (π : PlayerOneOnceNOFProtocol hp X Z) (x : ∀ i, X i) :
    π.run x = ((π.rest (π.firstMsg (NOF.view 0 x)) (x 0)).run (fun i : Fin p => x i.succ))
      (NOF.view (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p) (fun i : Fin p => x i.succ)) := by
  rfl

/-- Total communication cost `firstLen + restCost`. -/
def cost (π : PlayerOneOnceNOFProtocol hp X Z) : ℕ :=
  π.firstLen + π.restCost

/-- Total communication cost equals `firstLen + restCost`. -/
theorem cost_eq (π : PlayerOneOnceNOFProtocol hp X Z) :
    π.cost = π.firstLen + π.restCost := by
  rfl

/-- Generalized Player-1-once NOF protocols as a `Cslib.RandomizedCost` model. -/
def randomizedCost (hp : 0 < p) (X : Fin (p + 1) → Type v) (Z : Type w) :
    RandomizedCost (PlayerOneOnceNOFProtocol hp X Z) (∀ i, X i) Z :=
  ⟨run, cost⟩

/-- Unfolding lemma for distributional error in the Player-1-once NOF model. -/
theorem distributionalError_eq (π : PlayerOneOnceNOFProtocol hp X Z) (ν : PMF (∀ i, X i))
    (R : (∀ i, X i) → Z → Prop) :
    (randomizedCost hp X Z).distributionalError π ν R =
      PMF.errorProb (fun x (q : PlayerOneOnceNOFProtocol hp X Z) => R x (q.run x)) ν π := by
  rfl

/-- Unfolding lemma for cost in the Player-1-once NOF model. -/
theorem randomizedCost_cost_eq (π : PlayerOneOnceNOFProtocol hp X Z) :
    (randomizedCost hp X Z).cost π = π.cost := by
  rfl

/-- Public-coin randomized Player-1-once NOF protocol. -/
abbrev PublicCoin (hp : 0 < p) (X : Fin (p + 1) → Type v) (Z : Type w) : Type (max v w) :=
  PMF (PlayerOneOnceNOFProtocol hp X Z)

/-- Public-coin randomized communication complexity in the Player-1-once NOF model. -/
noncomputable def randomizedComplexity (hp : 0 < p) (δ : ℝ) (R : (∀ i, X i) → Z → Prop) : ℕ∞ :=
  (randomizedCost hp X Z).ecomplexity δ R Set.univ

/-- Distributional communication complexity in the Player-1-once NOF model. -/
noncomputable def distributionalComplexity (hp : 0 < p) (δ : ℝ) (R : (∀ i, X i) → Z → Prop)
    (ν : PMF (∀ i, X i)) : ℕ∞ :=
  (randomizedCost hp X Z).distributionalComplexity δ R ν

/-- Characterization of `distributionalComplexity ≤ c` by existence of a deterministic
Player-1-once protocol with distributional error at most `δ` and cost at most `c`. -/
theorem distributionalComplexity_le_iff (hp : 0 < p) (δ : ℝ)
    (R : (∀ i, X i) → Z → Prop) (ν : PMF (∀ i, X i)) (c : ℕ) :
    distributionalComplexity hp δ R ν ≤ c ↔
      ∃ π : PlayerOneOnceNOFProtocol hp X Z,
        (randomizedCost hp X Z).distributionalError π ν R ≤ δ ∧ π.cost ≤ c := by
  rw [distributionalComplexity, RandomizedCost.distributionalComplexity_le_iff]
  rfl

/-- Yao's minimax averaging bound for Player-1-once NOF protocols. -/
theorem distributionalComplexity_le_randomizedComplexity (hp : 0 < p) (δ : ℝ)
    (R : (∀ i, X i) → Z → Prop) (ν : PMF (∀ i, X i)) :
    distributionalComplexity hp δ R ν ≤ randomizedComplexity hp δ R :=
  (randomizedCost hp X Z).distributionalComplexity_le_ecomplexity fun _ _ => trivial

end PlayerOneOnceNOFProtocol

/-! ### Embedding one-way NOF protocols into Player-1-once NOF protocols -/

namespace OneWayNOFProtocol

/-- Transport a NOF view across an equality of player indices. -/
private def castView {ι : Type u} {X : ι → Type v} {i j : ι} (h : i = j) (v : NOF.View X i) :
    NOF.View X j :=
  h ▸ v

private theorem castView_view {ι : Type u} {X : ι → Type v} {i j : ι} (h : i = j)
    (x : ∀ k, X k) : castView h (NOF.view i x) = NOF.view j x := by
  subst h
  rfl

/-- Reconstruct Player `i.succ`'s full NOF view from `x₀` and Player `i`'s tail view. -/
private def liftTailView {p : ℕ} {X : Fin (p + 1) → Type v} (x₀ : X 0)
    (i : Fin p) (v : NOF.View (fun j : Fin p => X j.succ) i) :
    NOF.View X i.succ := fun j =>
  Fin.cases (motive := fun k => k ≠ i.succ → X k) (fun _ => x₀)
    (fun k hk => v ⟨k, fun h => hk (congrArg Fin.succ h)⟩) j.1 j.2

private theorem liftTailView_view {p : ℕ} {X : Fin (p + 1) → Type v} (x : ∀ i, X i) (i : Fin p) :
    liftTailView (x 0) i (NOF.view i (fun j : Fin p => x j.succ)) = NOF.view i.succ x := by
  funext ⟨j, hj⟩
  induction j using Fin.cases with
  | zero => rfl
  | succ k => rfl

/-- Build the interactive NOF tree for players `1, ..., p - 1` simulating a one-way NOF protocol
from stage `s` (`1 ≤ s ≤ p`) onward. -/
private def buildRest {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) (x₀ : X 0) :
    (s : ℕ) → (hs : s ≤ p) → (hs1 : 1 ≤ s) →
    ((j : Fin p) → j.val < s → BitString (π.msgLen j)) →
    NOF.Protocol (fun i : Fin p => X i.succ)
      (NOF.View (fun i : Fin p => X i.succ) ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ → Z)
  | s, hs, hs1, prev =>
      if hlt : s < p then
        let idx : Fin p := ⟨s, hlt⟩
        let playerTail : Fin p := ⟨s - 1, by omega⟩
        have hcast : playerTail.succ = idx.castSucc := by
          ext; simp [playerTail, idx]; omega
        NOF.Protocol.sendBits playerTail (π.msgLen idx)
          (fun v => π.send idx (castView hcast (liftTailView x₀ playerTail v)) prev)
          (fun m =>
            buildRest hp π x₀ (s + 1) hlt (by omega) fun j hj =>
              if hjlt : j.val < s then prev j hjlt
              else
                have heq : j = idx := by ext; simp [idx]; omega
                heq ▸ m)
      else
        NOF.Protocol.output fun vLast =>
          have hlast : (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p).succ = Fin.last p := by
            ext; simp; omega
          π.decide (castView hlast (liftTailView x₀ ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ vLast))
            (fun j => prev j (by omega))
termination_by s => p - s

private theorem buildRest_run {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) (x : ∀ i, X i) :
    ∀ (s : ℕ) (hs : s ≤ p) (hs1 : 1 ≤ s)
      (prev : (j : Fin p) → j.val < s → BitString (π.msgLen j)),
      (∀ j hj, prev j hj = π.transcript x j) →
      (buildRest hp π (x 0) s hs hs1 prev).run (fun i : Fin p => x i.succ)
        (NOF.view ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ (fun i : Fin p => x i.succ)) = π.run x := by
  intro s hs hs1 prev hprev
  unfold buildRest
  split_ifs with hlt
  · simp only [NOF.Protocol.run_sendBits]
    refine buildRest_run hp π x (s + 1) hlt (by omega) _ ?_
    intro j hj
    split_ifs with hjlt
    · exact hprev j hjlt
    · have heq : j = ⟨s, hlt⟩ := by ext; simp; omega
      subst heq
      have hcast : (⟨s - 1, by omega⟩ : Fin p).succ = (⟨s, hlt⟩ : Fin p).castSucc := by
        ext; simp; omega
      dsimp only
      rw [liftTailView_view, castView_view hcast, π.transcript_apply x ⟨s, hlt⟩]
      congr 1
      funext j' hj'
      exact hprev j' hj'
  · simp only [NOF.Protocol.run_output, run]
    have hlast : (⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ : Fin p).succ = Fin.last p := by
      ext; simp; omega
    rw [liftTailView_view, castView_view hlast]
    congr 1
    funext j
    exact hprev j (by omega)
termination_by s => p - s

private theorem buildRest_depth_le {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) (x₀ : X 0) :
    ∀ (s : ℕ) (hs : s ≤ p) (hs1 : 1 ≤ s)
      (prev : (j : Fin p) → j.val < s → BitString (π.msgLen j)),
      (buildRest hp π x₀ s hs hs1 prev).depth ≤
        ∑ j : Fin p with s ≤ j.val, π.msgLen j := by
  intro s hs hs1 prev
  unfold buildRest
  split_ifs with hlt
  · have hsum : ∑ j : Fin p with s ≤ j.val, π.msgLen j =
        π.msgLen ⟨s, hlt⟩ + ∑ j : Fin p with s + 1 ≤ j.val, π.msgLen j := by
      have hset : (Finset.univ.filter fun j : Fin p => s ≤ j.val) =
          insert ⟨s, hlt⟩ (Finset.univ.filter fun j : Fin p => s + 1 ≤ j.val) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      rw [hset, Finset.sum_insert]
      simp
    rw [hsum]
    exact NOF.Protocol.depth_sendBits_le fun m =>
      buildRest_depth_le hp π x₀ (s + 1) hlt (by omega) _
  · simp [NOF.Protocol.depth_output]
termination_by s => p - s

/-- Every `(p + 1)`-party one-way NOF protocol embeds into a generalized Player-1-once NOF
protocol with identical output on every input and identical communication cost. -/
def toPlayerOneOnce {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) : PlayerOneOnceNOFProtocol hp X Z where
  firstLen := π.msgLen ⟨0, hp⟩
  firstMsg := fun v => π.send ⟨0, hp⟩ v fun _ hj => absurd hj (Nat.not_lt_zero _)
  restCost := ∑ j : Fin p with 1 ≤ j.val, π.msgLen j
  rest := fun m₁ x₀ =>
    buildRest hp π x₀ 1 hp le_rfl fun j hj =>
      have hj0 : j = ⟨0, hp⟩ := by ext; simp; omega
      hj0 ▸ m₁
  rest_depth_le := fun m₁ x₀ => buildRest_depth_le hp π x₀ 1 hp le_rfl _

/-- Embedding preserves outputs on every input. -/
@[simp]
theorem run_toPlayerOneOnce {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) (x : ∀ i, X i) :
    (π.toPlayerOneOnce hp).run x = π.run x := by
  dsimp only [PlayerOneOnceNOFProtocol.run, toPlayerOneOnce]
  refine buildRest_run hp π x 1 hp le_rfl _ ?_
  intro j hj
  have hj0 : j = ⟨0, hp⟩ := by ext; simp; omega
  subst hj0
  dsimp only
  rw [π.transcript_apply x ⟨0, hp⟩]
  congr 1
  funext j' hj'
  exact absurd hj' (Nat.not_lt_zero _)

/-- Embedding preserves total communication cost exactly. -/
@[simp]
theorem cost_toPlayerOneOnce {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v} {Z : Type w}
    (π : OneWayNOFProtocol X Z) :
    (π.toPlayerOneOnce hp).cost = π.cost := by
  dsimp only [PlayerOneOnceNOFProtocol.cost, toPlayerOneOnce, cost]
  have hsplit : (Finset.univ : Finset (Fin p)) =
      insert ⟨0, hp⟩ (Finset.univ.filter fun j : Fin p => 1 ≤ j.val) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Fin.ext_iff, Finset.mem_filter, true_and]
    exact ⟨fun _ => by omega, fun _ => trivial⟩
  conv_rhs => rw [hsplit]
  rw [Finset.sum_insert]
  simp

/-- Public-coin randomized complexity in the generalized Player-1-once NOF model is at most that
of the one-way NOF model. -/
theorem playerOneOnce_randomizedComplexity_le {p : ℕ} (hp : 0 < p) {X : Fin (p + 1) → Type v}
    {Z : Type w} (δ : ℝ) (R : (∀ i, X i) → Z → Prop) :
    PlayerOneOnceNOFProtocol.randomizedComplexity hp δ R ≤ randomizedComplexity δ R := by
  rw [PlayerOneOnceNOFProtocol.randomizedComplexity, randomizedComplexity,
    RandomizedCost.le_ecomplexity_iff]
  intro μ hμ
  refine le_trans (RandomizedCost.ecomplexity_le_maxCost
    (μ := μ.map (toPlayerOneOnce hp)) ?_) ?_
  · intro x hx
    have hEq : (PlayerOneOnceNOFProtocol.randomizedCost hp X Z).errorProb
        (μ.map (toPlayerOneOnce hp)) R x = (randomizedCost X Z).errorProb μ R x := by
      simp only [RandomizedCost.errorProb, randomizedCost, PlayerOneOnceNOFProtocol.randomizedCost,
        PMF.errorProb, PMF.toOuterMeasure_map_apply]
      congr 2
      ext π
      simp
    rw [hEq]
    exact hμ x hx
  · rw [PMF.maxCost_le_iff]
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨π, hπ, rfl⟩ := hq
    simpa [PlayerOneOnceNOFProtocol.randomizedCost, randomizedCost] using
      PMF.le_maxCost (cost := OneWayNOFProtocol.cost) hπ

end OneWayNOFProtocol

/-! ### Cylinders, information theory, Hamming and TV distance (`Preliminaries.tex:14-64`) -/

/-- A cylinder in the `i`-th coordinate (`Preliminaries.tex:14-15`), recalling
`Cslib.Communication.NOF.IsCylinder`. -/
abbrev IsCylinder {ι : Type u} {X : ι → Type v} [DecidableEq ι] (i : ι)
    (C : Set (∀ j, X j)) : Prop :=
  NOF.IsCylinder i C

/-- A cylinder intersection (`Preliminaries.tex:14-15`), recalling
`Cslib.Communication.NOF.IsCylinderIntersection`. -/
abbrev IsCylinderIntersection {ι : Type u} {X : ι → Type v} [DecidableEq ι]
    (C : Set (∀ j, X j)) : Prop :=
  NOF.IsCylinderIntersection C

/-- Shannon entropy in bits (`Preliminaries.tex:20-24`), recalling
`Cslib.Probability.PMF.entropy`. -/
noncomputable abbrev shannonEntropy {α : Type*} [Finite α] (p : PMF α) : ℝ :=
  PMF.entropy p

/-- Conditional Shannon entropy `H(X | Y)` in bits (`Preliminaries.tex:25-29`), where the
conditioning variable `Y` is the first component (`Cslib.Probability.PMF.conditionalEntropy`). -/
noncomputable abbrev condEntropy {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  PMF.conditionalEntropy joint

/-- Mutual information `I(X; Y)` in bits (`Preliminaries.tex:40-45`), recalling
`Cslib.Probability.PMF.mutualInfo`. -/
noncomputable abbrev mutualInfo {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) : ℝ :=
  PMF.mutualInfo joint

/-- Hamming distance between bit strings (`Preliminaries.tex:55-60`), recalling Mathlib's
`hammingDist`. -/
abbrev hammingDistance {n : ℕ} (x y : BitString n) : ℕ :=
  hammingDist x y

/-- Total variation distance between discrete distributions (`Preliminaries.tex:62-64`), recalling
`Cslib.Probability.PMF.instMetricSpace`'s `dist`, which equals
`(1 / 2) * ∑ ω, |(p ω).toReal - (q ω).toReal|`. -/
noncomputable abbrev tvDistance {α : Type*} [Fintype α] (p q : PMF α) : ℝ :=
  dist p q

/-- The uniform distribution `U_m` over the Boolean hypercube `{0, 1}^m`
(`Preliminaries.tex:63`). -/
noncomputable abbrev uniformBitString (m : ℕ) : PMF (BitString m) :=
  PMF.uniformOfFintype (BitString m)

/-- Base-2 binary entropy function `H_2(p) = -p log₂ p - (1 - p) log₂ (1 - p)`
(`Preliminaries.tex:31`). -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  Real.binEntropy p / Real.log 2

/-- Base-2 binary entropy agrees with the Shannon entropy of a Bernoulli distribution with
parameter `p ∈ [0, 1]`. -/
theorem entropy_bool_eq_binaryEntropy (q : PMF Bool) :
    shannonEntropy q = binaryEntropy (q true).toReal := by
  rw [shannonEntropy, PMF.entropy_eq_sum, binaryEntropy,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  congr 1
  have hsum : (q false).toReal + (q true).toReal = 1 := by
    have := PMF.sum_toReal q
    simpa [Fintype.sum_bool, add_comm] using this
  have hfalse : (q false).toReal = 1 - (q true).toReal := by linarith
  simp [hfalse]

/-- Base-2 binary entropy is concave on `[0, 1]` (`Preliminaries.tex:31`). -/
theorem concaveOn_binaryEntropy : ConcaveOn ℝ (Set.Icc 0 1) binaryEntropy := by
  have hlog : 0 ≤ (Real.log 2)⁻¹ := by positivity
  have hfun : binaryEntropy = fun x => (Real.log 2)⁻¹ • Real.binEntropy x := by
    ext x
    simp [binaryEntropy, div_eq_mul_inv, mul_comm]
  rw [hfun]
  exact Real.strictConcave_binEntropy.concaveOn.smul hlog

/-- Base-2 binary entropy is monotone on `[0, 1/2]`. -/
theorem monotoneOn_binaryEntropy_Icc_half :
    MonotoneOn binaryEntropy (Set.Icc 0 (1 / 2 : ℝ)) := by
  intro x hx y hy hxy
  have hmono : Real.binEntropy x ≤ Real.binEntropy y := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (Real.binEntropy_strictMonoOn (by simpa [one_div] using hx)
        (by simpa [one_div] using hy) hlt).le
  exact div_le_div_of_nonneg_right hmono (Real.log_nonneg (by norm_num))

/-- Explicit rational upper bound `H_2(1/4) < 7/8`, proved from `2^3 = 8 < 9 = 3^2`. -/
theorem binaryEntropy_quarter_lt_seven_eighths : binaryEntropy (1 / 4 : ℝ) < 7 / 8 := by
  rw [binaryEntropy, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have h89 : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by norm_num
  have hlog : 3 * Real.log 2 < 2 * Real.log 3 := by
    have h := Real.log_lt_log (by positivity) h89
    simpa [Real.log_pow] using h
  have h1 : Real.negMulLog (1 / 4 : ℝ) = (1 / 2 : ℝ) * Real.log 2 := by
    rw [Real.negMulLog, show (1 / 4 : ℝ) = ((2 : ℝ) ^ (2 : ℕ))⁻¹ by norm_num, Real.log_inv,
      Real.log_pow]
    ring
  have h2 : Real.negMulLog (1 - (1 / 4 : ℝ)) =
      (3 / 2 : ℝ) * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 := by
    rw [Real.negMulLog, show (1 - (1 / 4 : ℝ)) = 3 / ((2 : ℝ) ^ (2 : ℕ)) by norm_num,
      Real.log_div (by norm_num) (by positivity), Real.log_pow]
    ring
  rw [h1, h2]
  linarith

/-- **Subadditivity of Entropy** (Lemma `subadditivity` at `Preliminaries.tex:33-38`):
for any `d` finite random variables `(X_1, ..., X_d)`,
`H(X_1, ..., X_d) ≤ ∑_{i=1}^d H(X_i)`. -/
theorem entropy_subadditivity :
    ∀ {d : ℕ} {X : Fin d → Type*} [∀ i, Finite (X i)] (p : PMF (∀ i, X i)),
      shannonEntropy p ≤ ∑ i : Fin d, shannonEntropy (p.map fun x => x i)
  | 0, X, _, p => by
      have hsub : p.support.Subsingleton := fun a _ b _ => Subsingleton.elim a b
      simp [shannonEntropy, PMF.entropy_eq_zero_of_subsingleton_support p hsub]
  | d + 1, X, _, p => by
      let e : (∀ i : Fin (d + 1), X i) ≃ X 0 × (∀ i : Fin d, X i.succ) :=
        ⟨fun x => (x 0, fun i => x i.succ),
         fun q => Fin.cons q.1 q.2,
         fun x => Fin.cons_self_tail x,
         fun ⟨a, b⟩ => Prod.ext (Fin.cons_zero a b) (Fin.tail_cons a b)⟩
      have heq : shannonEntropy p = shannonEntropy (p.map e) :=
        (PMF.entropy_map_of_injective p e.injective).symm
      have hpair := PMF.entropy_le_entropy_map_fst_add_entropy_map_snd (p.map e)
      have hfst : (p.map e).map Prod.fst = p.map (fun x => x 0) := by
        rw [PMF.map_comp]; rfl
      have hsnd : (p.map e).map Prod.snd = p.map (fun x => fun i : Fin d => x i.succ) := by
        rw [PMF.map_comp]; rfl
      have ih := entropy_subadditivity (p := p.map fun x (i : Fin d) => x i.succ)
      have hmaps : ∀ i : Fin d,
          (p.map fun x (j : Fin d) => x j.succ).map (fun y => y i) = p.map (fun x => x i.succ) :=
        fun i => by rw [PMF.map_comp]; rfl
      simp only [hmaps] at ih
      rw [heq, Fin.sum_univ_succ]
      rw [hfst, hsnd] at hpair
      linarith

/-- Symmetry of mutual information: `I(B; A) = I(A; B)`. -/
theorem mutualInfo_swap {α β : Type*} [Finite α] [Finite β] (q : PMF (α × β)) :
    mutualInfo (q.map Prod.swap) = mutualInfo q := by
  have h1 : q.map Prod.swap = q.map fun x => (x.2, x.1) := rfl
  have h2 : q = q.map fun x => (x.1, x.2) := (PMF.map_id q).symm
  dsimp only [mutualInfo]
  conv_lhs => rw [h1, PMF.mutualInfo_map]
  conv_rhs => rw [h2, PMF.mutualInfo_map]
  have he : PMF.entropy (q.map fun x => (x.2, x.1)) = PMF.entropy (q.map fun x => (x.1, x.2)) :=
    PMF.entropy_map_eq_of_comp q (e := Prod.swap) Prod.swap_injective fun _ _ => rfl
  rw [he]
  ring

/-- Finite random variables `(X, Y, Z)` form a Markov chain `X → Y → Z` when `X` and `Z` are
conditionally independent given `Y`, i.e., `I(X; Z | Y) = 0` (`Preliminaries.tex:48-53`). -/
def IsMarkovChain {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) : Prop :=
  PMF.condMutualInfo (joint.map fun t => (t.2.1, t.1, t.2.2)) = 0

/-- Any joint distribution generated by sampling `(X, Y)` from `pXY` and then `Z` from a Markov
kernel `K : β → PMF γ` depending only on `Y` forms a Markov chain `X → Y → Z`. -/
theorem isMarkovChain_of_kernel {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (pXY : PMF (α × β)) (K : β → PMF γ) :
    IsMarkovChain (pXY.bind fun xy => (K xy.2).map fun z => (xy.1, xy.2, z)) := by
  classical
  let joint := pXY.bind fun xy => (K xy.2).map fun z => (xy.1, xy.2, z)
  have hmap : joint.map (fun t => (t.2.1, t.1, t.2.2)) =
      pXY.bind fun xy => (K xy.2).map fun z => (xy.2, xy.1, z) := by
    simp only [joint, PMF.map_bind, PMF.map_comp]
    rfl
  rw [IsMarkovChain, hmap]
  refine PMF.condMutualInfo_eq_zero_of_apply_eq_mul _ (fun y x => pXY (x, y)) (fun y z => K y z) ?_
  intro y x z
  rw [PMF.bind_apply, tsum_eq_single (x, y)]
  · rw [PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'
      simp [Ne.symm hz']
  · rintro ⟨x', y'⟩ hne
    have hne' : ∀ z', (y, x, z) ≠ (y', x', z') := fun z' heq => by
      simp only [Prod.mk.injEq] at heq
      exact hne (Prod.ext heq.2.1.symm heq.1.symm)
    simp [PMF.map_apply, hne']

/-- **Data Processing Inequality** (Lemma `data_process` at `Preliminaries.tex:48-53`):
if `(X, Y, Z)` form a Markov chain `X → Y → Z`, then `I(X; Y) ≥ I(X; Z)`. -/
theorem data_processing_inequality {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (α × β × γ)) (h : IsMarkovChain joint) :
    mutualInfo (joint.map fun t => (t.1, t.2.2)) ≤
      mutualInfo (joint.map fun t => (t.1, t.2.1)) := by
  have h1 := PMF.mutualInfo_map_prodMk_eq_add joint (fun t => t.2.1) (fun t => t.2.2)
    (fun t => t.1)
  have h2 := PMF.mutualInfo_map_prodMk_eq_add joint (fun t => t.2.2) (fun t => t.2.1)
    (fun t => t.1)
  have hswap := PMF.mutualInfo_map_swap_left joint (fun t => t.2.1) (fun t => t.2.2)
    (fun t => t.1)
  have hXY : PMF.mutualInfo (joint.map fun t => (t.2.1, t.1)) =
      mutualInfo (joint.map fun t => (t.1, t.2.1)) := by
    simpa [PMF.map_comp, Function.comp_def] using
      mutualInfo_swap (joint.map fun t => (t.1, t.2.1))
  have hXZ : PMF.mutualInfo (joint.map fun t => (t.2.2, t.1)) =
      mutualInfo (joint.map fun t => (t.1, t.2.2)) := by
    simpa [PMF.map_comp, Function.comp_def] using
      mutualInfo_swap (joint.map fun t => (t.1, t.2.2))
  have hcm1 : PMF.condMutualInfo (joint.map fun t => (t.2.1, t.2.2, t.1)) = 0 := by
    have hsw : PMF.condMutualInfo (joint.map fun t => (t.2.1, t.2.2, t.1)) =
        PMF.condMutualInfo (joint.map fun t => (t.2.1, t.1, t.2.2)) := by
      rw [PMF.condMutualInfo_map, PMF.condMutualInfo_map]
      have e : PMF.entropy (joint.map fun t => (t.2.1, t.2.2, t.1)) =
          PMF.entropy (joint.map fun t => (t.2.1, t.1, t.2.2)) :=
        PMF.entropy_map_eq_of_comp joint (e := Prod.map id Prod.swap)
          (Function.injective_id.prodMap Prod.swap_injective) (fun _ _ => rfl)
      linarith
    rw [hsw]
    exact h
  have hcm2 : 0 ≤ PMF.condMutualInfo (joint.map fun t => (t.2.2, t.2.1, t.1)) :=
    PMF.condMutualInfo_nonneg _
  rw [hXY, hcm1, add_zero] at h1
  rw [hXZ] at h2
  linarith

end Papers.arxiv_2603_22795

end
