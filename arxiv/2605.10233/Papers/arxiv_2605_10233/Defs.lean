module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vince Knight, "The Vote-Left Equilibrium: A
   Deterministic Coordination Strategy for the Faithful in The Traitors", arXiv:2605.10233 (v1),
   https://arxiv.org/abs/2605.10233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.Derangements.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic

/-!
# The Traitors Game Model and the Vote-Left Protocol

This module formalizes Section 2 (`sec:model`) of Vince Knight, *"The Vote-Left Equilibrium:
A Deterministic Coordination Strategy for the Faithful in The Traitors"* (`arXiv:2605.10233v1`):

* **Section 2 (`sec:model`)**: The Traitors Game $\mathrm{TG}(n, m)$ state space (`GameState`),
  player roles (`TraitorsGameConfig`), individual winning-probability maximization
  (**Assumption 1**), parity win condition $|T| \ge |F|$ ($2m \ge n$) vs. Migdał's strict-majority
  win condition $2m > n$ (**Remark 1**, `rem:boundary`), and day-phase plurality voting with
  uniform random tie-breaking (`voteCount`, `maxVoteCount`, `tiedWinners`, `banishProb`,
  `subsetBanishProb`).
* **Definition 1 & Observation 1 (`obs:main`)**: Cyclic voting protocols (`IsCyclicVotingProtocol`)
  prescribing targets via a shared fixed single-cycle permutation (derangement) of surviving
  players, the Vote-Left protocol $L(i) = (i + 1) \bmod n$ (`voteLeftPerm`, `voteLeftProfile`),
  (i) uniform vote count $C_j = 1$ and uniform $1/n$ banishment probability under full compliance
  (matching mutual random voting), and (ii) immediate public identifiability of deviations
  (`deviatorSet`), together with the exact vote-count signature of a unilateral deviation (Figure
  1E–F).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

/-! ## Section 2: Traitors Game State Space and Win Conditions -/

/-- Aggregate state $(n, m)$ of the Traitors Game $\mathrm{TG}(n, m)$, where `n` is the total
number of surviving players and `m` is the number of surviving Traitors (so $n - m$ is the number
of surviving Faithful).

Source correspondence: Section 2 (`sec:model`, lines 148–161). -/
@[ext]
structure GameState where
  /-- Total number of surviving players $n$. -/
  n : ℕ
  /-- Number of surviving Traitors $m$. -/
  m : ℕ
  deriving DecidableEq, Repr

/-- Number of surviving Faithful players $n - m$ in state $s = (n, m)$.

Source correspondence: Section 2 (`sec:model`, line 150). -/
def GameState.faithfulCount (s : GameState) : ℕ :=
  s.n - s.m

@[simp]
theorem GameState.faithfulCount_apply (n m : ℕ) :
    (GameState.mk n m).faithfulCount = n - m := by
  rfl

theorem GameState.faithfulCount_def (s : GameState) :
    s.faithfulCount = s.n - s.m := by
  rfl

/-- Concrete configuration of the Traitors Game $\mathrm{TG}(n, m)$ on `Fin n` (arranged in the
standard cyclic ordering $0, 1, \dots, n - 1$), specifying the subset $T \subseteq \mathrm{Fin}\,n$
of $m$ Traitors and its complement $F = \mathrm{univ} \setminus T$ of $n - m$ Faithful.

Source correspondence: Section 2 (`sec:model`, lines 148–156). -/
structure TraitorsGameConfig (n m : ℕ) where
  /-- The subset $T$ of surviving players assigned the Traitor role. -/
  traitors : Finset (Fin n)
  /-- Exactly $m$ of the $n$ players are Traitors. -/
  card_traitors : traitors.card = m

/-- The subset $F = \{0, \dots, n - 1\} \setminus T$ of Faithful players in a configuration of
$\mathrm{TG}(n, m)$.

Source correspondence: Section 2 (`sec:model`, line 150). -/
def TraitorsGameConfig.faithful {n m : ℕ} (cfg : TraitorsGameConfig n m) : Finset (Fin n) :=
  Finset.univ \ cfg.traitors

@[simp]
theorem TraitorsGameConfig.mem_faithful_iff {n m : ℕ} (cfg : TraitorsGameConfig n m) (i : Fin n) :
    i ∈ cfg.faithful ↔ i ∉ cfg.traitors := by
  simp [TraitorsGameConfig.faithful]

theorem TraitorsGameConfig.card_faithful {n m : ℕ} (cfg : TraitorsGameConfig n m) :
    cfg.faithful.card = n - m := by
  rw [TraitorsGameConfig.faithful, card_sdiff_of_subset (subset_univ _), Finset.card_fin,
    cfg.card_traitors]

theorem TraitorsGameConfig.card_traitors_le {n m : ℕ} (cfg : TraitorsGameConfig n m) : m ≤ n := by
  rw [← cfg.card_traitors]
  simpa using cfg.traitors.card_le_univ

theorem TraitorsGameConfig.nonempty_of_le {n m : ℕ} (hmn : m ≤ n) :
    Nonempty (TraitorsGameConfig n m) := by
  have hle : m ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hmn
  rcases Finset.exists_subset_card_eq hle with ⟨T, _, hT⟩
  exact ⟨⟨T, hT⟩⟩

/-- Faithful win condition: all Traitors have been banished ($m = 0$).

Source correspondence: Section 2 (`sec:model`, lines 154–155). -/
def isFaithfulWin (_n m : ℕ) : Prop :=
  m = 0

instance instDecidableIsFaithfulWin (n m : ℕ) : Decidable (isFaithfulWin n m) :=
  inferInstanceAs (Decidable (m = 0))

@[simp]
theorem isFaithfulWin_iff (n m : ℕ) : isFaithfulWin n m ↔ m = 0 :=
  Iff.rfl

/-- Traitor parity win condition for *The Traitors*: $|T| \ge |F|$ (when $m > 0$), equivalently
$n \le 2m$ (with $m > 0$).

Source correspondence: Section 2 (`sec:model`, lines 155–156) and Remark 1 (`rem:boundary`,
lines 187–194). -/
def isTraitorParityWin (n m : ℕ) : Prop :=
  m ≠ 0 ∧ n ≤ 2 * m

instance instDecidableIsTraitorParityWin (n m : ℕ) : Decidable (isTraitorParityWin n m) :=
  inferInstanceAs (Decidable (m ≠ 0 ∧ n ≤ 2 * m))

@[simp]
theorem isTraitorParityWin_iff (n m : ℕ) :
    isTraitorParityWin n m ↔ m ≠ 0 ∧ n ≤ 2 * m :=
  Iff.rfl

/-- Active (non-terminal) interior game state: $m > 0$ and $n > 2m$ ($|F| > |T| > 0$).

Source correspondence: Section 2 (`sec:model`, lines 187–194, 219–223). -/
def isActiveGameState (n m : ℕ) : Prop :=
  0 < m ∧ 2 * m < n

instance instDecidableIsActiveGameState (n m : ℕ) : Decidable (isActiveGameState n m) :=
  inferInstanceAs (Decidable (0 < m ∧ 2 * m < n))

@[simp]
theorem isActiveGameState_iff (n m : ℕ) :
    isActiveGameState n m ↔ 0 < m ∧ 2 * m < n :=
  Iff.rfl

/-- Migdał's strict-majority Traitor win condition $|T| > |F|$, i.e., $m > n - m$ (when $m \le n$,
equivalently $n < 2m$).

Source correspondence: Remark 1 (`rem:boundary`, lines 189–191). -/
def isMigdalStrictMajority (n m : ℕ) : Prop :=
  n - m < m

instance instDecidableIsMigdalStrictMajority (n m : ℕ) :
    Decidable (isMigdalStrictMajority n m) :=
  inferInstanceAs (Decidable (n - m < m))

@[simp]
theorem isMigdalStrictMajority_iff (n m : ℕ) :
    isMigdalStrictMajority n m ↔ n - m < m :=
  Iff.rfl

/-- **Remark 1 (`rem:boundary`)**: The parity win condition $|T| \ge |F|$ ($n \le 2m$) and
Migdał's strict-majority condition $|T| > |F|$ ($m > n - m$) agree for all odd $n$, and for even
$n$ differ only at exact ties $n = 2m$.

Source correspondence: Remark 1 (`rem:boundary`, lines 187–194). -/
theorem parity_iff_strictMajority_of_odd {n m : ℕ} (hodd : Odd n) :
    n ≤ 2 * m ↔ isMigdalStrictMajority n m := by
  rw [isMigdalStrictMajority_iff]
  rcases hodd with ⟨k, rfl⟩
  omega

/-- **Remark 1 (`rem:boundary`, even case)**: For any $n, m \in \mathbb{N}$, the parity condition
$n \le 2m$ holds if and only if either strict majority $m > n - m$ holds or an exact tie
$m = n - m$ ($n = 2m$) occurs.

Source correspondence: Remark 1 (`rem:boundary`, lines 187–194). -/
theorem parity_iff_strictMajority_or_tie (n m : ℕ) :
    n ≤ 2 * m ↔ isMigdalStrictMajority n m ∨ n = 2 * m := by
  rw [isMigdalStrictMajority_iff]
  omega

/-! ## Assumption 1: Individual Winning-Probability Maximization -/

/-- **Assumption 1 (Individual maximisation)**: A player's preference ordering over strategy
profiles is determined by maximizing their individual winning probability
$u_i(\sigma) \in \mathbb{Q}$: a unilateral deviation $\sigma'_i$ from a profile $\sigma$ is
profitable for player $i$ if and only if it yields a strictly higher individual winning
probability than compliance with $\sigma$.

Source correspondence: Assumption 1 (`sec:model`, lines 183–185) and Section 3.2 (lines 303–310). -/
def IsProfitableDeviation {Profile : Type*} (winProb : Profile → ℚ)
    (σ σ' : Profile) : Prop :=
  winProb σ < winProb σ'

@[simp]
theorem isProfitableDeviation_iff {Profile : Type*} (winProb : Profile → ℚ)
    (σ σ' : Profile) :
    IsProfitableDeviation winProb σ σ' ↔ winProb σ < winProb σ' :=
  Iff.rfl

/-- Under Assumption 1, player $i$ has no profitable deviation from $\sigma$ within a family of
unilateral deviations `deviations` if every $\sigma' \in \text{deviations}$ yields expected winning
probability at most `winProb σ`.

Source correspondence: Assumption 1 (`sec:model`, lines 183–185) and Lemmas 1–2 (lines 306–326). -/
def HasNoProfitableDeviation {Profile : Type*} (winProb : Profile → ℚ)
    (σ : Profile) (deviations : Set Profile) : Prop :=
  ∀ σ' ∈ deviations, ¬ IsProfitableDeviation winProb σ σ'

@[simp]
theorem hasNoProfitableDeviation_iff {Profile : Type*} (winProb : Profile → ℚ)
    (σ : Profile) (deviations : Set Profile) :
    HasNoProfitableDeviation winProb σ deviations ↔
      ∀ σ' ∈ deviations, winProb σ' ≤ winProb σ := by
  simp [HasNoProfitableDeviation, IsProfitableDeviation]

/-! ## Day-Phase Voting, Plurality Winners, and Tie-Breaking -/

/-- An admissible day-phase voting profile on $n$ surviving players: each player
$i \in \mathrm{Fin}\,n$ casts a vote $v(i) \in \mathrm{Fin}\,n$ for a surviving player other than
themselves ($v(i) \ne i$).

Source correspondence: Section 2 (`sec:model`, lines 152–154, 196–198). -/
def IsAdmissibleVoteProfile {n : ℕ} (v : Fin n → Fin n) : Prop :=
  ∀ i : Fin n, v i ≠ i

@[simp]
theorem isAdmissibleVoteProfile_iff {n : ℕ} (v : Fin n → Fin n) :
    IsAdmissibleVoteProfile v ↔ ∀ i : Fin n, v i ≠ i :=
  Iff.rfl

/-- The vote count $C_j(v) = |\{i \in \mathrm{Fin}\,n : v(i) = j\}|$ received by player $j$ under
voting profile $v$.

Source correspondence: Section 2 (`sec:model`, lines 152–154) and Section 4.1 (lines 413–420). -/
def voteCount {n : ℕ} (v : Fin n → Fin n) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => v i = j).card

@[simp]
theorem voteCount_apply {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    voteCount v j = (Finset.univ.filter fun i : Fin n => v i = j).card := by
  rfl

theorem voteCount_def {n : ℕ} (v : Fin n → Fin n) :
    voteCount v = fun j => (Finset.univ.filter fun i : Fin n => v i = j).card := by
  rfl

/-- Total votes cast across all players equals $n$. -/
theorem sum_voteCount {n : ℕ} (v : Fin n → Fin n) :
    ∑ j : Fin n, voteCount v j = n := by
  simp only [voteCount_apply]
  have h := sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
    (t := (Finset.univ : Finset (Fin n))) (g := v)
  simpa using h

/-- Maximum vote count $M(v) = \max_{j \in \{0, \dots, n-1\}} C_j(v)$ received by any player under
profile $v$ (returning $0$ when $n = 0$).

Source correspondence: Section 2 (`sec:model`, lines 152–154) and Section 4.1 (lines 422–425). -/
def maxVoteCount {n : ℕ} (v : Fin n → Fin n) : ℕ :=
  Finset.univ.sup (voteCount v)

theorem maxVoteCount_def {n : ℕ} (v : Fin n → Fin n) :
    maxVoteCount v = Finset.univ.sup (voteCount v) := by
  rfl

theorem voteCount_le_maxVoteCount {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    voteCount v j ≤ maxVoteCount v :=
  Finset.le_sup (f := voteCount v) (mem_univ j)

theorem exists_voteCount_eq_maxVoteCount {n : ℕ} [NeZero n] (v : Fin n → Fin n) :
    ∃ j : Fin n, voteCount v j = maxVoteCount v := by
  rcases Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) univ_nonempty (voteCount v) with
    ⟨j, _, hj⟩
  exact ⟨j, hj.symm⟩

/-- The set of tied plurality winners $W(v) = \{j \in \mathrm{Fin}\,n : C_j(v) = M(v)\}$ under
voting profile $v$.

Source correspondence: Section 2 (`sec:model`, lines 152–154) and Section 4.1 (lines 426–429). -/
def tiedWinners {n : ℕ} (v : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => voteCount v j = maxVoteCount v

@[simp]
theorem mem_tiedWinners_iff {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    j ∈ tiedWinners v ↔ voteCount v j = maxVoteCount v := by
  simp [tiedWinners]

theorem tiedWinners_nonempty {n : ℕ} [NeZero n] (v : Fin n → Fin n) :
    (tiedWinners v).Nonempty := by
  rcases exists_voteCount_eq_maxVoteCount v with ⟨j, hj⟩
  exact ⟨j, (mem_tiedWinners_iff v j).mpr hj⟩

theorem card_tiedWinners_pos {n : ℕ} [NeZero n] (v : Fin n → Fin n) :
    0 < (tiedWinners v).card :=
  Finset.card_pos.mpr (tiedWinners_nonempty v)

/-- If player $j^*$ receives strictly more votes than every other player $j \ne j^*$, then $j^*$
is the unique plurality winner: $W(v) = \{j^*\}$. -/
theorem tiedWinners_eq_singleton_of_strict_max {n : ℕ} (v : Fin n → Fin n) (jStar : Fin n)
    (hstrict : ∀ j : Fin n, j ≠ jStar → voteCount v j < voteCount v jStar) :
    tiedWinners v = {jStar} := by
  have : NeZero n := ⟨Nat.ne_of_gt (Fin.pos jStar)⟩
  have hmax : maxVoteCount v = voteCount v jStar := by
    rcases exists_voteCount_eq_maxVoteCount v with ⟨j, hj⟩
    by_cases hjj : j = jStar
    · subst hjj; exact hj.symm
    · exfalso
      have h1 := hstrict j hjj
      have h2 := voteCount_le_maxVoteCount v jStar
      omega
  ext j
  rw [mem_tiedWinners_iff, mem_singleton, hmax]
  constructor
  · intro hj
    by_contra hne
    exact Nat.ne_of_lt (hstrict j hne) hj
  · rintro rfl; rfl

/-- Under uniform random tie-breaking, the probability that player $j$ is banished under voting
profile $v$ is $1 / |W(v)|$ if $j \in W(v)$ and $0$ otherwise.

Source correspondence: Section 2 (`sec:model`, lines 152–154) and Observation 1 (`obs:main`,
lines 266–267). -/
def banishProb {n : ℕ} (v : Fin n → Fin n) (j : Fin n) : ℚ :=
  if j ∈ tiedWinners v then (1 : ℚ) / (tiedWinners v).card else 0

@[simp]
theorem banishProb_apply {n : ℕ} (v : Fin n → Fin n) (j : Fin n) :
    banishProb v j = if j ∈ tiedWinners v then (1 : ℚ) / (tiedWinners v).card else 0 := by
  rfl

/-- If $W(v) = \{j^*\}$, then player $j^*$ is banished with probability $1$. -/
theorem banishProb_eq_one_of_tiedWinners_eq_singleton {n : ℕ} (v : Fin n → Fin n) (jStar : Fin n)
    (hW : tiedWinners v = {jStar}) :
    banishProb v jStar = 1 := by
  simp [banishProb, hW]

/-- Under uniform random tie-breaking, the conditional probability that the banished player belongs
to a subset $S \subseteq \mathrm{Fin}\,n$ (e.g., the Faithful set $F$) under voting profile $v$ is
$|W(v) \cap S| / |W(v)|$.

Source correspondence: Section 2 (`sec:model`, lines 231–234) and Section 4.1 (lines 433–439). -/
def subsetBanishProb {n : ℕ} (v : Fin n → Fin n) (S : Finset (Fin n)) : ℚ :=
  ((tiedWinners v ∩ S).card : ℚ) / ((tiedWinners v).card : ℚ)

@[simp]
theorem subsetBanishProb_apply {n : ℕ} (v : Fin n → Fin n) (S : Finset (Fin n)) :
    subsetBanishProb v S = ((tiedWinners v ∩ S).card : ℚ) / ((tiedWinners v).card : ℚ) := by
  rfl

theorem sum_banishProb_subset {n : ℕ} (v : Fin n → Fin n) (S : Finset (Fin n)) :
    ∑ j ∈ S, banishProb v j = subsetBanishProb v S := by
  simp only [banishProb_apply, subsetBanishProb_apply]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one_div,
    Finset.filter_mem_eq_inter, Finset.inter_comm]

theorem banishProb_nonneg {n : ℕ} (v : Fin n → Fin n) (j : Fin n) : 0 ≤ banishProb v j := by
  rw [banishProb_apply]
  split_ifs <;> positivity

theorem sum_banishProb_univ {n : ℕ} [NeZero n] (v : Fin n → Fin n) :
    ∑ j : Fin n, banishProb v j = 1 := by
  rw [sum_banishProb_subset v Finset.univ, subsetBanishProb_apply, Finset.inter_univ]
  have hpos : (tiedWinners v).card ≠ 0 := Nat.ne_of_gt (card_tiedWinners_pos v)
  exact div_self (Nat.cast_ne_zero.mpr hpos)

/-! ## Definition 1 & Observation 1: Cyclic Voting Protocols and Vote-Left -/

/-- **Definition 1 (Cyclic voting protocol)**: A cyclic voting protocol on $n \ge 2$ surviving
players is determined by a shared fixed single-cycle permutation
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$ that is a derangement ($\pi(i) \ne i$ for all $i$, so
every player is prescribed a distinct target other than themselves).

Source correspondence: Definition 1 (lines 257–262) and Section 1 (lines 80–82). -/
def IsCyclicVotingProtocol {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  π ∈ derangements (Fin n) ∧ (n ≥ 2 → π.IsCycle)

@[simp]
theorem isCyclicVotingProtocol_iff {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsCyclicVotingProtocol π ↔ π ∈ derangements (Fin n) ∧ (n ≥ 2 → π.IsCycle) :=
  Iff.rfl

/-- The cyclic successor map $L(i) = (i + 1) \bmod n$ on `Fin n` (the next surviving player after
$i$ in the fixed cyclic ordering), defined as a permutation of `Fin n`.

Source correspondence: Section 2 (lines 197–198) and Definition 1 (lines 257–262). -/
def voteLeftPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(i.1 + 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨(i.1 + n - 1) % n, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    ext
    dsimp
    have hi : i.1 < n := i.2
    by_cases hlast : i.1 + 1 = n
    · have h1 : (i.1 + 1) % n = 0 := by rw [hlast, Nat.mod_self]
      rw [h1, zero_add]
      have h2 : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt h2]
      omega
    · have hlt : i.1 + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt]
      have h2 : i.1 + 1 + n - 1 = i.1 + n := by omega
      rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp
    have hi : i.1 < n := i.2
    by_cases hzero : i.1 = 0
    · simp only [hzero, zero_add]
      have h1 : n - 1 < n := by omega
      rw [Nat.mod_eq_of_lt h1]
      have h2 : n - 1 + 1 = n := by omega
      rw [h2, Nat.mod_self]
    · have hlt : i.1 + n - 1 = (i.1 - 1) + n := by omega
      have hlt2 : i.1 - 1 < n := by omega
      rw [hlt, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
      have h3 : i.1 - 1 + 1 = i.1 := by omega
      rw [h3, Nat.mod_eq_of_lt hi]

/-- The Vote-Left target $L(i)$ of player $i \in \mathrm{Fin}\,n$, i.e., the next surviving player
in the cyclic ordering.

Source correspondence: Section 2 (lines 197–198) and Definition 1 (lines 260–261). -/
def voteLeftTarget {n : ℕ} (i : Fin n) : Fin n :=
  voteLeftPerm n i

@[simp]
theorem voteLeftTarget_apply {n : ℕ} (i : Fin n) :
    voteLeftTarget i = voteLeftPerm n i := by
  rfl

theorem voteLeftTarget_val {n : ℕ} (i : Fin n) :
    (voteLeftTarget i).1 = (i.1 + 1) % n := by
  rfl

/-- The Vote-Left voting profile $v_{\mathrm{VL}}(i) = L(i)$ under full compliance.

Source correspondence: Definition 1 (lines 257–262). -/
def voteLeftProfile (n : ℕ) : Fin n → Fin n :=
  voteLeftPerm n

@[simp]
theorem voteLeftProfile_apply {n : ℕ} (i : Fin n) :
    voteLeftProfile n i = voteLeftPerm n i := by
  rfl

@[simp]
theorem voteLeftPerm_val {n : ℕ} (i : Fin n) :
    (voteLeftPerm n i).1 = (i.1 + 1) % n := by
  rfl

/-- For $n \ge 2$, the Vote-Left permutation $L$ has no fixed points ($L(i) \ne i$ for all $i$),
so `voteLeftProfile n` is an admissible voting profile (a derangement). -/
theorem voteLeftPerm_mem_derangements {n : ℕ} (hn : 2 ≤ n) :
    voteLeftPerm n ∈ derangements (Fin n) := by
  intro i hi
  have hval : (i.1 + 1) % n = i.1 := congrArg Fin.val hi
  have hilt : i.1 < n := i.2
  by_cases hlast : i.1 + 1 = n
  · rw [hlast, Nat.mod_self] at hval
    omega
  · have hlt : i.1 + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt] at hval
    omega

theorem isAdmissibleVoteProfile_voteLeftProfile {n : ℕ} (hn : 2 ≤ n) :
    IsAdmissibleVoteProfile (voteLeftProfile n) :=
  voteLeftPerm_mem_derangements hn

/-- Iterating `voteLeftPerm n` $k$ times shifts the player index by $+ k \pmod n$. -/
theorem voteLeftPerm_pow_val (n : ℕ) (k : ℕ) (i : Fin n) :
    (((voteLeftPerm n) ^ k) i).1 = (i.1 + k) % n := by
  induction k generalizing i with
  | zero =>
    simp [Nat.mod_eq_of_lt i.2]
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, voteLeftPerm_val, ih i]
    have h : (i.1 + k) % n + 1 ≡ i.1 + (k + 1) [MOD n] := by
      calc
        (i.1 + k) % n + 1 ≡ (i.1 + k) + 1 [MOD n] :=
          (Nat.mod_modEq (i.1 + k) n).add_right 1
        _ = i.1 + (k + 1) := by omega
    exact h

/-- For $n \ge 2$, `voteLeftPerm n` is a single cycle of length $n$, and therefore satisfies
`IsCyclicVotingProtocol`.

Source correspondence: Section 1 (lines 80–82) and Definition 1 (lines 257–262). -/
theorem isCycle_voteLeftPerm {n : ℕ} (hn : 2 ≤ n) :
    (voteLeftPerm n).IsCycle := by
  refine ⟨⟨0, by omega⟩, ?_, ?_⟩
  · exact voteLeftPerm_mem_derangements hn ⟨0, by omega⟩
  · intro y _
    refine ⟨y.1, ?_⟩
    rw [zpow_natCast]
    ext
    rw [voteLeftPerm_pow_val, zero_add, Nat.mod_eq_of_lt y.2]

theorem isCyclicVotingProtocol_voteLeftPerm {n : ℕ} (hn : 2 ≤ n) :
    IsCyclicVotingProtocol (voteLeftPerm n) :=
  ⟨voteLeftPerm_mem_derangements hn, fun _ => isCycle_voteLeftPerm hn⟩

/-! ### Observation 1(i): Uniform Vote Count and Uniform $1/n$ Marginal under Compliance -/

/-- **Observation 1(i) (`obs:main`, general cyclic protocol)**: Under full compliance with any
permutation voting protocol $\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$, every surviving player $j$
receives exactly one vote ($C_j(\pi) = 1$, namely from $\pi^{-1}(j)$).

Source correspondence: Observation 1(i) (`obs:main`, lines 264–267) and Figure 1E (`fig:game`). -/
theorem voteCount_perm {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin n) :
    voteCount (⇑π) j = 1 := by
  rw [voteCount_apply]
  have hfilter :
      (Finset.univ.filter fun i : Fin n => π i = j) = {π.symm j} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => by rw [← h, Equiv.symm_apply_apply],
      fun h => by rw [h, Equiv.apply_symm_apply]⟩
  rw [hfilter, card_singleton]

theorem voteCount_voteLeftProfile {n : ℕ} (j : Fin n) :
    voteCount (voteLeftProfile n) j = 1 :=
  voteCount_perm (voteLeftPerm n) j

@[simp]
theorem maxVoteCount_perm {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    maxVoteCount (⇑π) = 1 := by
  rcases exists_voteCount_eq_maxVoteCount (⇑π) with ⟨j, hj⟩
  rw [← hj, voteCount_perm]

@[simp]
theorem maxVoteCount_voteLeftProfile {n : ℕ} [NeZero n] :
    maxVoteCount (voteLeftProfile n) = 1 :=
  maxVoteCount_perm (voteLeftPerm n)

/-- **Observation 1(i) (`obs:main`, all players tied)**: Under full compliance with any permutation
voting protocol $\pi$ (in particular, Vote-Left), the plurality winner set is the entire set of
surviving players: $W(\pi) = \mathrm{univ}$.

Source correspondence: Observation 1(i) (`obs:main`, lines 264–267). -/
@[simp]
theorem tiedWinners_perm {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) :
    tiedWinners (⇑π) = Finset.univ := by
  ext j
  rw [mem_tiedWinners_iff, voteCount_perm, maxVoteCount_perm]
  simp

@[simp]
theorem tiedWinners_voteLeftProfile {n : ℕ} [NeZero n] :
    tiedWinners (voteLeftProfile n) = Finset.univ :=
  tiedWinners_perm (voteLeftPerm n)

/-- **Observation 1(i) (`obs:main`, uniform $1/n$ banishment probability)**: Under full compliance
with Vote-Left (or any cyclic voting protocol $\pi$), every surviving player $j \in \mathrm{Fin}\,n$
has uniform banishment probability $1 / n$, identical to mutual random voting.

Source correspondence: Observation 1(i) (`obs:main`, lines 266–267). -/
theorem banishProb_perm {n : ℕ} [NeZero n] (π : Equiv.Perm (Fin n)) (j : Fin n) :
    banishProb (⇑π) j = 1 / (n : ℚ) := by
  simp [banishProb]

theorem banishProb_voteLeftProfile {n : ℕ} [NeZero n] (j : Fin n) :
    banishProb (voteLeftProfile n) j = 1 / (n : ℚ) :=
  banishProb_perm (voteLeftPerm n) j

/-- **Observation 1(i) (`obs:main`, Faithful and Traitor day-banishment probabilities)**: Under full
compliance with Vote-Left in any configuration of $\mathrm{TG}(n, m)$ ($n > 0$), the probability
that a Faithful is banished in the day phase is $(n - m) / n$ and the probability that a Traitor
is banished is $m / n$.

Source correspondence: Observation 1(i) (`obs:main`, lines 266–267) and Section 1 (lines 82–83). -/
theorem subsetBanishProb_voteLeftProfile_faithful {n m : ℕ} [NeZero n]
    (cfg : TraitorsGameConfig n m) :
    subsetBanishProb (voteLeftProfile n) cfg.faithful = ((n - m : ℕ) : ℚ) / (n : ℚ) := by
  simp [subsetBanishProb, voteLeftProfile, cfg.card_faithful]

theorem subsetBanishProb_voteLeftProfile_traitors {n m : ℕ} [NeZero n]
    (cfg : TraitorsGameConfig n m) :
    subsetBanishProb (voteLeftProfile n) cfg.traitors = (m : ℚ) / (n : ℚ) := by
  simp [subsetBanishProb, voteLeftProfile, cfg.card_traitors]

/-! ### Observation 1(ii): Public Observability of Deviations and Unilateral Deviation Signature -/

/-- The publicly observable set of players who deviated from a prescribed deterministic protocol
$\pi : \mathrm{Fin}\,n \to \mathrm{Fin}\,n$ in the cast voting profile $v$:
$\mathrm{Deviators}(\pi, v) = \{i \in \mathrm{Fin}\,n : v(i) \ne \pi(i)\}$.

Source correspondence: Observation 1(ii) (`obs:main`, lines 267–269) and Definition 2 (`def:equil`,
lines 287–292). -/
def deviatorSet {n : ℕ} (π v : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => v i ≠ π i

@[simp]
theorem mem_deviatorSet_iff {n : ℕ} (π v : Fin n → Fin n) (i : Fin n) :
    i ∈ deviatorSet π v ↔ v i ≠ π i := by
  simp [deviatorSet]

@[simp]
theorem deviatorSet_self {n : ℕ} (π : Fin n → Fin n) :
    deviatorSet π π = ∅ := by
  ext i
  simp

/-- **Observation 1(ii) (`obs:main`, exact deviation detection)**: The observed deviator set is
empty if and only if every player complied with the prescribed deterministic protocol ($v = \pi$),
and is nonempty if and only if at least one player deviated ($v \ne \pi$).

Source correspondence: Observation 1(ii) (`obs:main`, lines 267–269). -/
theorem deviatorSet_eq_empty_iff {n : ℕ} (π v : Fin n → Fin n) :
    deviatorSet π v = ∅ ↔ v = π := by
  rw [Finset.eq_empty_iff_forall_notMem, funext_iff]
  simp

theorem deviatorSet_nonempty_iff {n : ℕ} (π v : Fin n → Fin n) :
    (deviatorSet π v).Nonempty ↔ v ≠ π := by
  rw [Finset.nonempty_iff_ne_empty, ne_eq, deviatorSet_eq_empty_iff]

/-- The voting profile resulting when a single player `i` unilaterally deviates from protocol $\pi$
by voting for target `k` instead of $\pi(i)$, while all other players $i' \ne i$ vote for $\pi(i')$.

Source correspondence: Figure 1F (`fig:game`, lines 176–178) and Section 3.2 (lines 313–315,
329–330). -/
def unilateralDeviationProfile {n : ℕ} (π : Fin n → Fin n) (i k : Fin n) : Fin n → Fin n :=
  Function.update π i k

@[simp]
theorem unilateralDeviationProfile_same {n : ℕ} (π : Fin n → Fin n) (i k : Fin n) :
    unilateralDeviationProfile π i k i = k := by
  simp [unilateralDeviationProfile]

@[simp]
theorem unilateralDeviationProfile_of_ne {n : ℕ} (π : Fin n → Fin n) {i k i' : Fin n}
    (hne : i' ≠ i) :
    unilateralDeviationProfile π i k i' = π i' := by
  simp [unilateralDeviationProfile, hne]

/-- **Observation 1(ii) (`obs:main`, unique identification of a unilateral deviator)**: When a
single player $i$ deviates from $\pi$ by voting for $k \ne \pi(i)$, the publicly observed deviator
set is the singleton $\{i\}$, uniquely identifying $i$ as the deviator.

Source correspondence: Observation 1(ii) (`obs:main`, lines 267–269) and Figure 1F (`fig:game`). -/
theorem deviatorSet_unilateralDeviationProfile {n : ℕ} (π : Fin n → Fin n) (i k : Fin n)
    (hk : k ≠ π i) :
    deviatorSet π (unilateralDeviationProfile π i k) = {i} := by
  ext i'
  rw [mem_deviatorSet_iff, mem_singleton]
  by_cases h : i' = i
  · subst h
    simp [hk]
  · simp [h]

/-- **Figure 1F vote-count signature of a unilateral deviation**: Under any permutation protocol
$\pi \in \mathrm{Perm}(\mathrm{Fin}\,n)$ (in particular, Vote-Left), if player $i$ unilaterally
deviates by voting for $k \ne \pi(i)$:
1. $i$'s prescribed target $\pi(i)$ receives $0$ votes;
2. $i$'s chosen target $k$ receives $2$ votes (one from $\pi^{-1}(k) \ne i$ and one from $i$);
3. every other player $j \notin \{k, \pi(i)\}$ receives $1$ vote.

Source correspondence: Figure 1F (`fig:game`, lines 176–178). -/
theorem voteCount_unilateralDeviationProfile_prescribed {n : ℕ} (π : Equiv.Perm (Fin n))
    (i k : Fin n) (hk : k ≠ π i) :
    voteCount (unilateralDeviationProfile (⇑π) i k) (π i) = 0 := by
  rw [voteCount_apply, card_eq_zero, eq_empty_iff_forall_notMem]
  intro i' hi'
  rw [mem_filter] at hi'
  by_cases h : i' = i
  · subst h
    simp only [unilateralDeviationProfile_same] at hi'
    exact hk hi'.2
  · simp only [unilateralDeviationProfile_of_ne (⇑π) h] at hi'
    exact h (π.injective hi'.2)

theorem voteCount_unilateralDeviationProfile_target {n : ℕ} (π : Equiv.Perm (Fin n))
    (i k : Fin n) (hk : k ≠ π i) :
    voteCount (unilateralDeviationProfile (⇑π) i k) k = 2 := by
  rw [voteCount_apply]
  have hne : π.symm k ≠ i := by
    intro h
    apply hk
    rw [← h, Equiv.apply_symm_apply]
  have hfilter :
      (Finset.univ.filter fun i' : Fin n =>
        unilateralDeviationProfile (⇑π) i k i' = k) = {i, π.symm k} := by
    ext i'
    rw [mem_filter, mem_insert, mem_singleton]
    by_cases h : i' = i
    · subst h
      simp
    · simp only [mem_univ, unilateralDeviationProfile_of_ne (⇑π) h, h, false_or, true_and]
      exact ⟨fun h' => by rw [← h', Equiv.symm_apply_apply],
        fun h' => by rw [h', Equiv.apply_symm_apply]⟩
  rw [hfilter, card_pair hne.symm]

theorem voteCount_unilateralDeviationProfile_other {n : ℕ} (π : Equiv.Perm (Fin n))
    (i k j : Fin n) (hjk : j ≠ k) (hjπ : j ≠ π i) :
    voteCount (unilateralDeviationProfile (⇑π) i k) j = 1 := by
  rw [voteCount_apply]
  have hne : π.symm j ≠ i := by
    intro h
    apply hjπ
    rw [← h, Equiv.apply_symm_apply]
  have hfilter :
      (Finset.univ.filter fun i' : Fin n =>
        unilateralDeviationProfile (⇑π) i k i' = j) = {π.symm j} := by
    ext i'
    rw [mem_filter, mem_singleton]
    by_cases h : i' = i
    · subst h
      simp [hjk.symm, hne.symm]
    · simp only [mem_univ, unilateralDeviationProfile_of_ne (⇑π) h, true_and]
      exact ⟨fun h' => by rw [← h', Equiv.symm_apply_apply],
        fun h' => by rw [h', Equiv.apply_symm_apply]⟩
  rw [hfilter, card_singleton]

/-- Under a unilateral deviation by player $i$ to $k \ne \pi(i)$, the target $k$ is the unique
plurality winner ($W = \{k\}$ with $2$ votes) and is banished with probability $1$ in that day
phase. -/
theorem tiedWinners_unilateralDeviationProfile {n : ℕ} (π : Equiv.Perm (Fin n))
    (i k : Fin n) (hk : k ≠ π i) :
    tiedWinners (unilateralDeviationProfile (⇑π) i k) = {k} := by
  apply tiedWinners_eq_singleton_of_strict_max
  intro j hjk
  rw [voteCount_unilateralDeviationProfile_target π i k hk]
  by_cases hjπ : j = π i
  · subst hjπ
    rw [voteCount_unilateralDeviationProfile_prescribed π i k hk]
    omega
  · rw [voteCount_unilateralDeviationProfile_other π i k j hjk hjπ]
    omega

end Papers.arxiv_2605_10233

end
