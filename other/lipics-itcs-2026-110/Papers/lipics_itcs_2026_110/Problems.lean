module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Distributional
public import CslibFrontier.Computability.Communication.Operations
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.Perm.Cycle.Concrete

import CslibFrontier.Foundations.Data.ENat.IInf

/-!
# Communication Complexity Models and Problem Definitions

This module defines bounded-round communication protocols (both two-player-output `Protocol`
and one-player-output `OneSidedProtocol`) built on `Cslib.Communication`, together with the
communication problems studied in the paper:
- `PC`: full pointer chasing on a `(k + 1)`-layered graph (`Definition 4`)
- `bPC`: bit-version (parity) pointer chasing (`Definition 5`)
- `HamCycle`: bipartite Hamiltonian cycle (`Definition 6`)
- `GraphConn`: two-party graph connectivity `Conn_n`
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication Cslib.Probability

/-! ### Bounded-Round Communication Complexity -/

/-- The two communicating parties. -/
inductive Player : Type where
  | alice : Player
  | bob : Player
  deriving DecidableEq

namespace Player

/-- The other player. -/
@[expose] def other : Player → Player
  | .alice => .bob
  | .bob => .alice

@[simp] theorem other_alice : Player.alice.other = .bob := rfl
@[simp] theorem other_bob : Player.bob.other = .alice := rfl
@[simp] theorem other_other (p : Player) : p.other.other = p := by cases p <;> rfl

end Player

section ProtocolRounds

variable {X Y Z : Type*}

/-- The worst-case number of alternating rounds used by a deterministic `Protocol`, assuming
`curr` is the next speaker allowed to send without starting a new round. -/
@[expose] def roundsStartingWith : Player → Protocol X Y Z → ℕ
  | _, .output _ => 0
  | .alice, .alice _ p₀ p₁ =>
      max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁))
  | .bob, .alice _ p₀ p₁ =>
      1 + max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁))
  | .bob, .bob _ p₀ p₁ =>
      max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁))
  | .alice, .bob _ p₀ p₁ =>
      1 + max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁))

/-- Minimum number of rounds of a deterministic `Protocol` over either starting player. -/
@[expose] def protocolRounds (p : Protocol X Y Z) : ℕ :=
  min (roundsStartingWith .alice p) (roundsStartingWith .bob p)

@[simp] theorem roundsStartingWith_output (c : Player) (z : Z) :
    roundsStartingWith c (.output z : Protocol X Y Z) = 0 := rfl

@[simp] theorem roundsStartingWith_alice_alice (f : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    roundsStartingWith .alice (.alice f p₀ p₁) =
      max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁)) := rfl

@[simp] theorem roundsStartingWith_bob_alice (f : X → Bool) (p₀ p₁ : Protocol X Y Z) :
    roundsStartingWith .bob (.alice f p₀ p₁) =
      1 + max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁)) := rfl

@[simp] theorem roundsStartingWith_bob_bob (g : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    roundsStartingWith .bob (.bob g p₀ p₁) =
      max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁)) := rfl

@[simp] theorem roundsStartingWith_alice_bob (g : Y → Bool) (p₀ p₁ : Protocol X Y Z) :
    roundsStartingWith .alice (.bob g p₀ p₁) =
      1 + max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁)) := rfl

theorem roundsStartingWith_swapPlayers (c : Player) (p : Protocol X Y Z) :
    roundsStartingWith c.other p.swapPlayers = roundsStartingWith c p := by
  induction p generalizing c with
  | output z => rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .alice
      have h1 := ih₁ .alice
      simp only [Player.other_alice] at h0 h1
      cases c <;> simp [Protocol.swapPlayers, roundsStartingWith, h0, h1]
  | bob _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .bob
      have h1 := ih₁ .bob
      simp only [Player.other_bob] at h0 h1
      cases c <;> simp [Protocol.swapPlayers, roundsStartingWith, h0, h1]

theorem roundsStartingWith_comap (c : Player) {X' Y' : Type*} (a : X' → X) (b : Y' → Y)
    (p : Protocol X Y Z) :
    roundsStartingWith c (p.comap a b) = roundsStartingWith c p := by
  induction p generalizing c with
  | output z => rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [Protocol.comap, roundsStartingWith, ih₀ .alice, ih₁ .alice]
  | bob _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [Protocol.comap, roundsStartingWith, ih₀ .bob, ih₁ .bob]

theorem roundsStartingWith_map (c : Player) {Z' : Type*} (g : Z → Z') (p : Protocol X Y Z) :
    roundsStartingWith c (p.map g) = roundsStartingWith c p := by
  induction p generalizing c with
  | output z => rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [Protocol.map, roundsStartingWith, ih₀ .alice, ih₁ .alice]
  | bob _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [Protocol.map, roundsStartingWith, ih₀ .bob, ih₁ .bob]

/-- Deterministic `r`-round communication complexity of computing `f` with `first` starting,
requiring both players to know the output. -/
noncomputable def detEcomplexityRoundsFrom (first : Player) (r : ℕ) (f : X → Y → Z) : ℕ∞ :=
  ⨅ p : {p : Protocol X Y Z // p.run = f ∧ roundsStartingWith first p ≤ r}, (p.1.depth : ℕ∞)

/-- Public-coin `r`-round communication complexity of computing `f` with error `ε` and `first`
starting, requiring both players to know the output. -/
noncomputable def pubEcomplexityRoundsFrom (first : Player) (r : ℕ) (ε : ℝ)
    (f : X → Y → Z) : ℕ∞ :=
  ⨅ μ : {μ : PublicCoin X Y Z //
    μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ ∧
      ∀ p ∈ μ.support, roundsStartingWith first p ≤ r}, μ.1.depth

/-- Public-coin `r`-round communication complexity of computing `f` with error `ε` (either
player may start). -/
noncomputable def pubEcomplexityRounds (r : ℕ) (ε : ℝ) (f : X → Y → Z) : ℕ∞ :=
  min (pubEcomplexityRoundsFrom .alice r ε f) (pubEcomplexityRoundsFrom .bob r ε f)

theorem le_detEcomplexityRoundsFrom_iff {first : Player} {r : ℕ} {f : X → Y → Z} {k : ℕ∞} :
    k ≤ detEcomplexityRoundsFrom first r f ↔
      ∀ p : Protocol X Y Z, p.run = f → roundsStartingWith first p ≤ r → k ≤ p.depth :=
  ⟨fun h p hp hr => h.trans (iInf_le (fun w : {p : Protocol X Y Z //
      p.run = f ∧ roundsStartingWith first p ≤ r} => (w.1.depth : ℕ∞)) ⟨p, hp, hr⟩),
   fun h => le_iInf fun ⟨p, hp, hr⟩ => h p hp hr⟩

theorem detEcomplexityRoundsFrom_le_depth {first : Player} {r : ℕ} {f : X → Y → Z}
    {p : Protocol X Y Z} (hp : p.run = f) (hr : roundsStartingWith first p ≤ r) :
    detEcomplexityRoundsFrom first r f ≤ p.depth :=
  iInf_le (fun w : {p : Protocol X Y Z //
      p.run = f ∧ roundsStartingWith first p ≤ r} => (w.1.depth : ℕ∞)) ⟨p, hp, hr⟩

theorem le_pubEcomplexityRoundsFrom_iff {first : Player} {r : ℕ} {ε : ℝ} {f : X → Y → Z}
    {k : ℕ∞} :
    k ≤ pubEcomplexityRoundsFrom first r ε f ↔
      ∀ μ : PublicCoin X Y Z, μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ →
        (∀ p ∈ μ.support, roundsStartingWith first p ≤ r) → k ≤ μ.depth :=
  ⟨fun h μ hμ hr => h.trans (iInf_le (fun w : {μ : PublicCoin X Y Z //
      μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ ∧
        ∀ p ∈ μ.support, roundsStartingWith first p ≤ r} => w.1.depth) ⟨μ, hμ, hr⟩),
   fun h => le_iInf fun ⟨μ, hμ, hr⟩ => h μ hμ hr⟩

theorem pubEcomplexityRoundsFrom_le_depth {first : Player} {r : ℕ} {ε : ℝ} {f : X → Y → Z}
    {μ : PublicCoin X Y Z} (hμ : μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ)
    (hr : ∀ p ∈ μ.support, roundsStartingWith first p ≤ r) :
    pubEcomplexityRoundsFrom first r ε f ≤ μ.depth :=
  iInf_le (fun w : {μ : PublicCoin X Y Z //
      μ.Solves ε (fun x y z => f x y = z) Set.univ Set.univ ∧
        ∀ p ∈ μ.support, roundsStartingWith first p ≤ r} => w.1.depth) ⟨μ, hμ, hr⟩

theorem pubEcomplexityRoundsFrom_comap_le {X' Y' : Type*} (first : Player) (r : ℕ) (ε : ℝ)
    (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    pubEcomplexityRoundsFrom first r ε (fun x y => f (a x) (b y)) ≤
      pubEcomplexityRoundsFrom first r ε f := by
  refine le_pubEcomplexityRoundsFrom_iff.mpr fun μ hμ hr => ?_
  let μ' : PublicCoin X' Y' Z := μ.map (Protocol.comap a b)
  have hsol : μ'.Solves ε (fun x y z => f (a x) (b y) = z) Set.univ Set.univ := by
    intro x _ y _
    simpa [μ', PublicCoin.errorProb, PMF.errorProb, Protocol.run_comap] using
      hμ (a x) trivial (b y) trivial
  have hrounds : ∀ q ∈ μ'.support, roundsStartingWith first q ≤ r := by
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [roundsStartingWith_comap]
    exact hr p hp
  have hdepth : μ'.depth ≤ μ.depth := by
    refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    simpa [Protocol.depth_comap] using PublicCoin.depth_le_depth hp
  exact (pubEcomplexityRoundsFrom_le_depth hsol hrounds).trans hdepth

end ProtocolRounds

/-! ### One-Player-Output Protocols (`HamCycle`, `Conn_n`) -/

/-- A deterministic two-party protocol where, upon reaching a leaf, only one of the players
(Alice or Bob) needs to know and output the answer. -/
inductive OneSidedProtocol (X Y Z : Type*) : Type _ where
  | aliceOut (out : X → Z) : OneSidedProtocol X Y Z
  | bobOut (out : Y → Z) : OneSidedProtocol X Y Z
  | alice (send : X → Bool) (ifFalse ifTrue : OneSidedProtocol X Y Z) : OneSidedProtocol X Y Z
  | bob (send : Y → Bool) (ifFalse ifTrue : OneSidedProtocol X Y Z) : OneSidedProtocol X Y Z

namespace OneSidedProtocol

variable {X Y X' Y' Z : Type*}

/-- Output of a `OneSidedProtocol` on inputs `x` and `y`. -/
@[expose] def run : OneSidedProtocol X Y Z → X → Y → Z
  | .aliceOut f, x, _ => f x
  | .bobOut g, _, y => g y
  | .alice send p₀ p₁, x, y => cond (send x) (p₁.run x y) (p₀.run x y)
  | .bob send p₀ p₁, x, y => cond (send y) (p₁.run x y) (p₀.run x y)

/-- Number of communicated bits in the worst case. -/
@[expose] def depth : OneSidedProtocol X Y Z → ℕ
  | .aliceOut _ => 0
  | .bobOut _ => 0
  | .alice _ p₀ p₁ => max p₀.depth p₁.depth + 1
  | .bob _ p₀ p₁ => max p₀.depth p₁.depth + 1

/-- Worst-case number of alternating rounds starting with `curr`. -/
@[expose] def roundsStartingWith : Player → OneSidedProtocol X Y Z → ℕ
  | _, .aliceOut _ => 0
  | _, .bobOut _ => 0
  | .alice, .alice _ p₀ p₁ =>
      max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁))
  | .bob, .alice _ p₀ p₁ =>
      1 + max 1 (max (roundsStartingWith .alice p₀) (roundsStartingWith .alice p₁))
  | .bob, .bob _ p₀ p₁ =>
      max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁))
  | .alice, .bob _ p₀ p₁ =>
      1 + max 1 (max (roundsStartingWith .bob p₀) (roundsStartingWith .bob p₁))

/-- Exchange Alice and Bob. -/
@[expose] def swapPlayers : OneSidedProtocol X Y Z → OneSidedProtocol Y X Z
  | .aliceOut f => .bobOut f
  | .bobOut g => .aliceOut g
  | .alice send p₀ p₁ => .bob send p₀.swapPlayers p₁.swapPlayers
  | .bob send p₀ p₁ => .alice send p₀.swapPlayers p₁.swapPlayers

@[simp] theorem run_swapPlayers (p : OneSidedProtocol X Y Z) (y : Y) (x : X) :
    p.swapPlayers.run y x = p.run x y := by
  induction p with
  | aliceOut _ | bobOut _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ => simp [swapPlayers, run, ih₀, ih₁]

@[simp] theorem depth_swapPlayers (p : OneSidedProtocol X Y Z) :
    p.swapPlayers.depth = p.depth := by
  induction p with
  | aliceOut _ | bobOut _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ => simp [swapPlayers, depth, ih₀, ih₁]

theorem roundsStartingWith_swapPlayers (c : Player) (p : OneSidedProtocol X Y Z) :
    p.swapPlayers.roundsStartingWith c.other = p.roundsStartingWith c := by
  induction p generalizing c with
  | aliceOut _ | bobOut _ => cases c <;> rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .alice
      have h1 := ih₁ .alice
      simp only [Player.other_alice] at h0 h1
      cases c <;> simp [swapPlayers, roundsStartingWith, h0, h1]
  | bob _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .bob
      have h1 := ih₁ .bob
      simp only [Player.other_bob] at h0 h1
      cases c <;> simp [swapPlayers, roundsStartingWith, h0, h1]

/-- Precompose Alice's and Bob's inputs. -/
@[expose] def comap (a : X' → X) (b : Y' → Y) :
    OneSidedProtocol X Y Z → OneSidedProtocol X' Y' Z
  | .aliceOut f => .aliceOut (f ∘ a)
  | .bobOut g => .bobOut (g ∘ b)
  | .alice send p₀ p₁ => .alice (send ∘ a) (p₀.comap a b) (p₁.comap a b)
  | .bob send p₀ p₁ => .bob (send ∘ b) (p₀.comap a b) (p₁.comap a b)

@[simp] theorem run_comap (a : X' → X) (b : Y' → Y) (p : OneSidedProtocol X Y Z)
    (x : X') (y : Y') : (p.comap a b).run x y = p.run (a x) (b y) := by
  induction p with
  | aliceOut _ | bobOut _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ => simp [comap, run, ih₀, ih₁]

@[simp] theorem depth_comap (a : X' → X) (b : Y' → Y) (p : OneSidedProtocol X Y Z) :
    (p.comap a b).depth = p.depth := by
  induction p with
  | aliceOut _ | bobOut _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ => simp [comap, depth, ih₀, ih₁]

theorem roundsStartingWith_comap (c : Player) (a : X' → X) (b : Y' → Y)
    (p : OneSidedProtocol X Y Z) :
    (p.comap a b).roundsStartingWith c = p.roundsStartingWith c := by
  induction p generalizing c with
  | aliceOut _ | bobOut _ => rfl
  | alice _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [comap, roundsStartingWith, ih₀ .alice, ih₁ .alice]
  | bob _ p₀ p₁ ih₀ ih₁ =>
      cases c <;> simp [comap, roundsStartingWith, ih₀ .bob, ih₁ .bob]

/-- Convert a Boolean `OneSidedProtocol` into a standard `Protocol` (where both players learn
the output) by having the outputting player send the final bit. -/
@[expose] def toProtocol : OneSidedProtocol X Y Bool → Protocol X Y Bool
  | .aliceOut f => .alice f (.output false) (.output true)
  | .bobOut g => .bob g (.output false) (.output true)
  | .alice send p₀ p₁ => .alice send p₀.toProtocol p₁.toProtocol
  | .bob send p₀ p₁ => .bob send p₀.toProtocol p₁.toProtocol

@[simp] theorem run_toProtocol (p : OneSidedProtocol X Y Bool) (x : X) (y : Y) :
    p.toProtocol.run x y = p.run x y := by
  induction p with
  | aliceOut f => cases h : f x <;> simp [toProtocol, run, h]
  | bobOut g => cases h : g y <;> simp [toProtocol, run, h]
  | alice _ p₀ p₁ ih₀ ih₁ => simp [toProtocol, run, ih₀, ih₁]
  | bob _ p₀ p₁ ih₀ ih₁ => simp [toProtocol, run, ih₀, ih₁]

theorem depth_toProtocol_le (p : OneSidedProtocol X Y Bool) : p.toProtocol.depth ≤ p.depth + 1 := by
  induction p with
  | aliceOut _ | bobOut _ => simp [toProtocol, depth]
  | alice _ p₀ p₁ ih₀ ih₁ | bob _ p₀ p₁ ih₀ ih₁ =>
      simp only [toProtocol, depth, Protocol.depth]
      omega

theorem roundsStartingWith_toProtocol_le (c : Player) (p : OneSidedProtocol X Y Bool) :
    Papers.lipics_itcs_2026_110.roundsStartingWith c p.toProtocol ≤
      max 2 (p.roundsStartingWith c + 1) := by
  induction p generalizing c with
  | aliceOut _ =>
      cases c <;> simp [toProtocol, Papers.lipics_itcs_2026_110.roundsStartingWith,
        roundsStartingWith]
  | bobOut _ =>
      cases c <;> simp [toProtocol, Papers.lipics_itcs_2026_110.roundsStartingWith,
        roundsStartingWith]
  | alice _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .alice
      have h1 := ih₁ .alice
      cases c <;>
        simp only [toProtocol, Papers.lipics_itcs_2026_110.roundsStartingWith,
          roundsStartingWith] at h0 h1 ⊢ <;> omega
  | bob _ p₀ p₁ ih₀ ih₁ =>
      have h0 := ih₀ .bob
      have h1 := ih₁ .bob
      cases c <;>
        simp only [toProtocol, Papers.lipics_itcs_2026_110.roundsStartingWith,
          roundsStartingWith] at h0 h1 ⊢ <;> omega

@[simp] theorem roundsStartingWith_bob_bob (s : Y → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (bob s p₀ p₁).roundsStartingWith .bob =
      max 1 (max (p₀.roundsStartingWith .bob) (p₁.roundsStartingWith .bob)) := rfl

@[simp] theorem run_aliceOut (f : X → Z) (x : X) (y : Y) :
    (aliceOut f : OneSidedProtocol X Y Z).run x y = f x := rfl

@[simp] theorem run_bobOut (g : Y → Z) (x : X) (y : Y) :
    (bobOut g : OneSidedProtocol X Y Z).run x y = g y := rfl

@[simp] theorem run_alice (s : X → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) (x : X) (y : Y) :
    (alice s p₀ p₁).run x y = cond (s x) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem run_bob (s : Y → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) (x : X) (y : Y) :
    (bob s p₀ p₁).run x y = cond (s y) (p₁.run x y) (p₀.run x y) := rfl

@[simp] theorem depth_aliceOut (f : X → Z) :
    (aliceOut f : OneSidedProtocol X Y Z).depth = 0 := rfl

@[simp] theorem depth_bobOut (g : Y → Z) :
    (bobOut g : OneSidedProtocol X Y Z).depth = 0 := rfl

@[simp] theorem depth_alice (s : X → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (alice s p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem depth_bob (s : Y → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (bob s p₀ p₁).depth = max p₀.depth p₁.depth + 1 := rfl

@[simp] theorem roundsStartingWith_aliceOut (c : Player) (f : X → Z) :
    (aliceOut f : OneSidedProtocol X Y Z).roundsStartingWith c = 0 := by cases c <;> rfl

@[simp] theorem roundsStartingWith_bobOut (c : Player) (g : Y → Z) :
    (bobOut g : OneSidedProtocol X Y Z).roundsStartingWith c = 0 := by cases c <;> rfl

@[simp] theorem roundsStartingWith_alice_alice (s : X → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (alice s p₀ p₁).roundsStartingWith .alice =
      max 1 (max (p₀.roundsStartingWith .alice) (p₁.roundsStartingWith .alice)) := rfl

@[simp] theorem roundsStartingWith_bob_alice (s : X → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (alice s p₀ p₁).roundsStartingWith .bob =
      1 + max 1 (max (p₀.roundsStartingWith .alice) (p₁.roundsStartingWith .alice)) := rfl

@[simp] theorem roundsStartingWith_alice_bob (s : Y → Bool) (p₀ p₁ : OneSidedProtocol X Y Z) :
    (bob s p₀ p₁).roundsStartingWith .alice =
      1 + max 1 (max (p₀.roundsStartingWith .bob) (p₁.roundsStartingWith .bob)) := rfl

end OneSidedProtocol

/-- Public-coin distribution over `OneSidedProtocol`s. -/
abbrev OneSidedPublicCoin (X Y Z : Type*) : Type _ := PMF (OneSidedProtocol X Y Z)

namespace OneSidedPublicCoin

variable {X Y Z : Type*}

/-- Worst-case communication cost over the support of `μ`. -/
@[expose] noncomputable def depth (μ : OneSidedPublicCoin X Y Z) : ℕ∞ :=
  PMF.maxCost OneSidedProtocol.depth μ

/-- Probability that `μ` fails to compute `f x y`. -/
@[expose] noncomputable def errorProb (μ : OneSidedPublicCoin X Y Z) (f : X → Y → Z)
    (x : X) (y : Y) : ℝ :=
  PMF.errorProb (fun (p : OneSidedProtocol X Y Z) (q : X × Y) => f q.1 q.2 = p.run q.1 q.2)
    μ (x, y)

theorem errorProb_eq (μ : OneSidedPublicCoin X Y Z) (f : X → Y → Z) (x : X) (y : Y) :
    μ.errorProb f x y =
      PMF.errorProb (fun (p : OneSidedProtocol X Y Z) (q : X × Y) => f q.1 q.2 = p.run q.1 q.2)
        μ (x, y) := rfl

/-- `μ` computes `f` with worst-case error at most `ε`. -/
@[expose] def Solves (μ : OneSidedPublicCoin X Y Z) (ε : ℝ) (f : X → Y → Z) : Prop :=
  ∀ x y, μ.errorProb f x y ≤ ε

/-- Public-coin `r`-round one-sided communication complexity of `f` with `first` starting. -/
noncomputable def ecomplexityRoundsFrom (first : Player) (r : ℕ) (ε : ℝ)
    (f : X → Y → Z) : ℕ∞ :=
  ⨅ μ : {μ : OneSidedPublicCoin X Y Z //
    μ.Solves ε f ∧ ∀ p ∈ μ.support, p.roundsStartingWith first ≤ r}, μ.1.depth

/-- Public-coin `r`-round one-sided communication complexity of `f` (either player may start). -/
noncomputable def ecomplexityRounds (r : ℕ) (ε : ℝ) (f : X → Y → Z) : ℕ∞ :=
  min (ecomplexityRoundsFrom .alice r ε f) (ecomplexityRoundsFrom .bob r ε f)

theorem le_ecomplexityRoundsFrom_iff {first : Player} {r : ℕ} {ε : ℝ} {f : X → Y → Z}
    {k : ℕ∞} :
    k ≤ ecomplexityRoundsFrom first r ε f ↔
      ∀ μ : OneSidedPublicCoin X Y Z, μ.Solves ε f →
        (∀ p ∈ μ.support, p.roundsStartingWith first ≤ r) → k ≤ μ.depth :=
  ⟨fun h μ hμ hr => h.trans (iInf_le (fun w : {μ : OneSidedPublicCoin X Y Z //
      μ.Solves ε f ∧ ∀ p ∈ μ.support, p.roundsStartingWith first ≤ r} => w.1.depth)
      ⟨μ, hμ, hr⟩),
   fun h => le_iInf fun ⟨μ, hμ, hr⟩ => h μ hμ hr⟩

theorem ecomplexityRoundsFrom_le_depth {first : Player} {r : ℕ} {ε : ℝ} {f : X → Y → Z}
    {μ : OneSidedPublicCoin X Y Z} (hμ : μ.Solves ε f)
    (hr : ∀ p ∈ μ.support, p.roundsStartingWith first ≤ r) :
    ecomplexityRoundsFrom first r ε f ≤ μ.depth :=
  iInf_le (fun w : {μ : OneSidedPublicCoin X Y Z //
    μ.Solves ε f ∧ ∀ p ∈ μ.support, p.roundsStartingWith first ≤ r} => w.1.depth) ⟨μ, hμ, hr⟩

theorem ecomplexityRoundsFrom_comap_le {X' Y' : Type*} (first : Player) (r : ℕ) (ε : ℝ)
    (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    ecomplexityRoundsFrom first r ε (fun x y => f (a x) (b y)) ≤
      ecomplexityRoundsFrom first r ε f := by
  refine le_ecomplexityRoundsFrom_iff.mpr fun μ hμ hr => ?_
  let μ' : OneSidedPublicCoin X' Y' Z := μ.map (OneSidedProtocol.comap a b)
  have hsol : μ'.Solves ε (fun x y => f (a x) (b y)) := by
    intro x y
    simpa [μ', errorProb, PMF.errorProb, OneSidedProtocol.run_comap] using hμ (a x) (b y)
  have hrounds : ∀ q ∈ μ'.support, q.roundsStartingWith first ≤ r := by
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    rw [OneSidedProtocol.roundsStartingWith_comap]
    exact hr p hp
  have hdepth : μ'.depth ≤ μ.depth := by
    refine PMF.maxCost_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    simpa [OneSidedProtocol.depth_comap, depth] using PMF.le_maxCost hp
  exact (ecomplexityRoundsFrom_le_depth hsol hrounds).trans hdepth

theorem ecomplexityRounds_comap_le {X' Y' : Type*} (r : ℕ) (ε : ℝ)
    (f : X → Y → Z) (a : X' → X) (b : Y' → Y) :
    ecomplexityRounds r ε (fun x y => f (a x) (b y)) ≤ ecomplexityRounds r ε f :=
  min_le_min
    (ecomplexityRoundsFrom_comap_le .alice r ε f a b)
    (ecomplexityRoundsFrom_comap_le .bob r ε f a b)

theorem ecomplexityRoundsFrom_swapPlayers {r : ℕ} {ε : ℝ} (f : X → Y → Z) :
    ecomplexityRoundsFrom .alice r ε f =
      ecomplexityRoundsFrom .bob r ε (fun y x => f x y) := by
  have hle₁ : ecomplexityRoundsFrom .alice r ε f ≤
      ecomplexityRoundsFrom .bob r ε (fun y x => f x y) := by
    refine le_ecomplexityRoundsFrom_iff.mpr fun μ hμ hr => ?_
    let μ' : OneSidedPublicCoin X Y Z := μ.map OneSidedProtocol.swapPlayers
    have hsol : μ'.Solves ε f := by
      intro x y
      simpa [μ', errorProb, PMF.errorProb, OneSidedProtocol.run_swapPlayers] using hμ y x
    have hrounds : ∀ q ∈ μ'.support, q.roundsStartingWith .alice ≤ r := by
      intro q hq
      rw [PMF.mem_support_map_iff] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simpa [← OneSidedProtocol.roundsStartingWith_swapPlayers .bob p] using hr p hp
    have hdepth : μ'.depth ≤ μ.depth := by
      refine PMF.maxCost_le_iff.mpr fun q hq => ?_
      rw [PMF.mem_support_map_iff] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simpa [OneSidedProtocol.depth_swapPlayers, depth] using PMF.le_maxCost hp
    exact (ecomplexityRoundsFrom_le_depth hsol hrounds).trans hdepth
  have hle₂ : ecomplexityRoundsFrom .bob r ε (fun y x => f x y) ≤
      ecomplexityRoundsFrom .alice r ε f := by
    refine le_ecomplexityRoundsFrom_iff.mpr fun μ hμ hr => ?_
    let μ' : OneSidedPublicCoin Y X Z := μ.map OneSidedProtocol.swapPlayers
    have hsol : μ'.Solves ε (fun y x => f x y) := by
      intro y x
      simpa [μ', errorProb, PMF.errorProb, OneSidedProtocol.run_swapPlayers] using hμ x y
    have hrounds : ∀ q ∈ μ'.support, q.roundsStartingWith .bob ≤ r := by
      intro q hq
      rw [PMF.mem_support_map_iff] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simpa [← OneSidedProtocol.roundsStartingWith_swapPlayers .alice p] using hr p hp
    have hdepth : μ'.depth ≤ μ.depth := by
      refine PMF.maxCost_le_iff.mpr fun q hq => ?_
      rw [PMF.mem_support_map_iff] at hq
      rcases hq with ⟨p, hp, rfl⟩
      simpa [OneSidedProtocol.depth_swapPlayers, depth] using PMF.le_maxCost hp
    exact (ecomplexityRoundsFrom_le_depth hsol hrounds).trans hdepth
  exact le_antisymm hle₁ hle₂

/-- Any `r`-round (`1 ≤ r`) Boolean `OneSidedPublicCoin` protocol starting with `first` yields
an `(r + 1)`-round `PublicCoin` protocol (both players output) costing at most 1 extra bit. -/
theorem pubEcomplexityRoundsFrom_succ_le_oneSided (first : Player) (r : ℕ) (hr : 1 ≤ r)
    (ε : ℝ) (f : X → Y → Bool) :
    pubEcomplexityRoundsFrom first (r + 1) ε f ≤
      ecomplexityRoundsFrom first r ε f + 1 := by
  by_cases htop : ecomplexityRoundsFrom first r ε f = ⊤
  · simp [htop]
  let k : ℕ := (ecomplexityRoundsFrom first r ε f).toNat
  have hk : (k : ℕ∞) = ecomplexityRoundsFrom first r ε f := ENat.natCast_toNat htop
  rw [← hk, ← ENat.natCast_one, ← Nat.cast_add]
  have hlt : ecomplexityRoundsFrom first r ε f < ((k + 1 : ℕ) : ℕ∞) := by
    rw [← hk]
    exact_mod_cast Nat.lt_succ_self k
  rw [ecomplexityRoundsFrom, iInf_lt_iff] at hlt
  obtain ⟨⟨μ, hμ, hrm⟩, hμlt⟩ := hlt
  let μ' : PublicCoin X Y Bool := μ.map OneSidedProtocol.toProtocol
  have hsol : μ'.Solves ε (fun x y z => f x y = z) Set.univ Set.univ := by
    intro x _ y _
    simpa [μ', PublicCoin.errorProb, errorProb, PMF.errorProb,
      OneSidedProtocol.run_toProtocol] using hμ x y
  have hrounds : ∀ q ∈ μ'.support, roundsStartingWith first q ≤ r + 1 := by
    intro q hq
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    exact (OneSidedProtocol.roundsStartingWith_toProtocol_le first p).trans (by
      have := hrm p hp; omega)
  have hdepth : μ'.depth ≤ ((k + 1 : ℕ) : ℕ∞) := by
    refine PublicCoin.depth_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_map_iff] at hq
    rcases hq with ⟨p, hp, rfl⟩
    have h1 : (p.toProtocol.depth : ℕ∞) ≤ (p.depth : ℕ∞) + 1 := by
      exact_mod_cast p.depth_toProtocol_le
    have hlt' : (p.depth : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) :=
      (PMF.le_maxCost hp).trans_lt (by simpa [depth] using hμlt)
    have hnat : p.depth < k + 1 := by exact_mod_cast hlt'
    have hnat' : p.depth + 1 ≤ k + 1 := Nat.succ_le_of_lt hnat
    exact h1.trans (by exact_mod_cast hnat')
  exact (pubEcomplexityRoundsFrom_le_depth hsol hrounds).trans hdepth

/-- Any 2-round Boolean `OneSidedPublicCoin` protocol starting with Bob yields a 3-round
Bob-starting `PublicCoin` protocol (both players output) costing at most 1 extra bit. -/
theorem pubEcomplexityRoundsFrom_three_le_oneSided_two (ε : ℝ) (f : X → Y → Bool) :
    pubEcomplexityRoundsFrom .bob 3 ε f ≤
      ecomplexityRoundsFrom .bob 2 ε f + 1 :=
  pubEcomplexityRoundsFrom_succ_le_oneSided .bob 2 (by omega) ε f

end OneSidedPublicCoin

/-! ### Problem Definitions (Definitions 4, 5, 6 and Graph Connectivity) -/

/-- Pointer chasing vertex at depth `t` starting from `v₀` under Alice's layered permutations
`fA` and Bob's layered permutations `fB` (`Definition 4`). -/
@[expose] def chaseStep (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) : ℕ → Fin n
  | 0 => v₀
  | t + 1 =>
      if h : t < k then
        if hpar : t % 2 = 0 then
          fA ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t)
        else
          fB ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t)
      else chaseStep n k v₀ fA fB t

/-- Full-version pointer chasing `PC(n, k)` (`Definition 4`). -/
@[expose] def pcFun (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) : Fin n :=
  chaseStep n k v₀ fA fB k

/-- Parity / least significant bit of a vertex in `[n]` (`1`-indexed: `v.val + 1`). -/
@[expose] def vertexParity {n : ℕ} (v : Fin n) : Bool :=
  decide ((v.val + 1) % 2 = 1)

/-- Bit-version pointer chasing `bPC(n, k)` (`Definition 5`). -/
@[expose] def bpcFun (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) : Bool :=
  vertexParity (pcFun n k v₀ fA fB)

/-- Bipartite Hamiltonian cycle (`Definition 6`): Alice holds `σA : Perm (Fin n)`, Bob holds
`σB : Perm (Fin n)`, and they decide whether `σB * σA` acts transitively (forms a single
`n`-cycle). -/
@[expose] noncomputable def hamCycleFun (n : ℕ) (σA σB : Equiv.Perm (Fin n)) : Bool :=
  @decide (∀ x y : Fin n, ∃ t : ℕ, ((σB * σA) ^ t) x = y) (Classical.propDecidable _)

/-- Two-party graph connectivity `Conn_n`: Alice holds edges `gA` and Bob holds edges `gB` on
`n` vertices (`Fin n`), and they decide if `gA ⊔ gB` is connected. -/
@[expose] noncomputable def graphConnFun (n : ℕ) (gA gB : SimpleGraph (Fin n)) : Bool :=
  @decide (gA ⊔ gB).Connected (Classical.propDecidable _)

@[simp] theorem chaseStep_zero (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    chaseStep n k v₀ fA fB 0 = v₀ := rfl

theorem chaseStep_succ (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (t : ℕ) :
    chaseStep n k v₀ fA fB (t + 1) =
      if h : t < k then
        if hpar : t % 2 = 0 then fA ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t)
        else fB ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t)
      else chaseStep n k v₀ fA fB t := rfl

theorem pcFun_eq_chaseStep (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    pcFun n k v₀ fA fB = chaseStep n k v₀ fA fB k := rfl

theorem vertexParity_eq {n : ℕ} (v : Fin n) :
    vertexParity v = decide ((v.val + 1) % 2 = 1) := rfl

theorem bpcFun_eq (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    bpcFun n k v₀ fA fB = vertexParity (pcFun n k v₀ fA fB) := rfl

theorem hamCycleFun_eq_true_iff (n : ℕ) (σA σB : Equiv.Perm (Fin n)) :
    hamCycleFun n σA σB = true ↔ ∀ x y : Fin n, ∃ t : ℕ, ((σB * σA) ^ t) x = y := by
  classical
  simp [hamCycleFun]

theorem graphConnFun_eq_true_iff (n : ℕ) (gA gB : SimpleGraph (Fin n)) :
    graphConnFun n gA gB = true ↔ (gA ⊔ gB).Connected := by
  classical
  simp [graphConnFun]

theorem hamCycleFun_swap (n : ℕ) (σA σB : Equiv.Perm (Fin n)) :
    hamCycleFun n σB σA = hamCycleFun n σA σB := by
  classical
  simp only [hamCycleFun, decide_eq_decide]
  have hconj1 (t : ℕ) (x : Fin n) :
      σA (((σB * σA) ^ t) x) = ((σA * σB) ^ t) (σA x) := by
    induction t with
    | zero => simp
    | succ t ih => simp [pow_succ', Equiv.Perm.mul_apply, ih]
  have hconj2 (t : ℕ) (x : Fin n) :
      σB (((σA * σB) ^ t) x) = ((σB * σA) ^ t) (σB x) := by
    induction t with
    | zero => simp
    | succ t ih => simp [pow_succ', Equiv.Perm.mul_apply, ih]
  constructor
  · intro h x y
    obtain ⟨t, ht⟩ := h (σA x) (σA y)
    refine ⟨t, σA.injective ?_⟩
    rw [hconj1, ht]
  · intro h x y
    obtain ⟨t, ht⟩ := h (σB x) (σB y)
    refine ⟨t, σB.injective ?_⟩
    rw [hconj2, ht]

theorem oneSided_hamCycle_symm (r : ℕ) (ε : ℝ) (n : ℕ) :
    OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun n) =
      OneSidedPublicCoin.ecomplexityRoundsFrom .bob r ε (hamCycleFun n) := by
  rw [OneSidedPublicCoin.ecomplexityRounds, OneSidedPublicCoin.ecomplexityRoundsFrom_swapPlayers]
  have hfun : (fun y x => hamCycleFun n x y) = hamCycleFun n := by
    funext y x
    exact hamCycleFun_swap n y x
  rw [hfun, min_self]

end Papers.lipics_itcs_2026_110
