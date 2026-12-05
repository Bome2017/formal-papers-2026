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

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Papers.arxiv_2605_10233.Migdal
import Mathlib.Tactic

/-!
# Late-Game Structure and Collusion Banishment Probability (Section 4.1, Lemma 3)

This module formalizes the opening of Section 4 (`sec:timing`, lines 351–373) and Section 4.1
(`sec:collusion-banishment`, Lemma 3 `lemma:collusion`, lines 374–474) of Vince Knight,
*"The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The
Traitors"* (`arXiv:2605.10233v1`):

* **Late-game structure (`sec:timing`, lines 351–373)**: In the late-game phase $n_t \le 2 m_t + 2$
  (`isLateGamePhase`, complementary to the main-game equilibrium phase `isMainGamePhase`
  $n_t > 2 m_t + 2$), after a night murder at most $n_t - 2 - m_t \le m_t$ Faithful remain
  (`lateGame_faithful_le_traitors`), so the Faithful can no longer outvote the Traitors in a
  punishment round (`traitor_collusion_blocks_punishment_in_lateGame`). We also formalize the
  optimal late-game strategy $\sigma^\dagger$ (`SigmaDaggerAction`, `sigmaDaggerDecision`) and its
  televised thresholds $n_t \le 6, 8, 10$ for $m_t \in \{2, 3, 4\}$ (`lateGameThreshold`).
* **Random voting with collusion ($\sigma^\ddagger$, RV+C) and Lemma 3 (`lemma:collusion`, Equation
  `eq:coll_banish`)**: The canonical Faithful set $F = \{0, \dots, n - m - 1\}$
  (`canonicalFaithfulSet`), the colluding Traitor target $T^* = 0$, the space $\Omega(n, m)$ of
  admissible non-self Faithful voting profiles (`admissibleFaithfulProfiles`) with exact cardinality
  $|\Omega(n, m)| = (n - 1)^{n - m}$ (`card_admissibleFaithfulProfiles`), the vote count
  $C_j(v) = m \mathbf{1}_{\{j = T^*\}} + \sum_{i \in F} \mathbf{1}_{\{v_i = j\}}$
  (`collusionVoteCount`) and its equivalence with the full $n$-player voting profile
  (`voteCount_collusionFullProfile`), the tied winner set $W(v)$ (`collusionTiedWinners`), and the
  derivation of Equation (2) (`eq:coll_banish`):
  $$p_F^\ddagger(n, m) = \frac{1}{|\Omega|} \sum_{v \in \Omega} \frac{|W(v) \cap F|}{|W(v)|}$$
  from the uniform distribution $\mathbb{P}(v) = 1 / |\Omega|$ on $\Omega(n, m)$
  (`lemma3_collusion_banishment_probability`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

/-! ## Section 4: Late-Game Structure and Optimal Deviation Timing ($\sigma^\dagger$) -/

/-- Main-game equilibrium phase: $n > 2m + 2$, in which Theorem 1 (`thm:pbe`) guarantees that
Vote-Left with Punishment $\sigma^*$ is a Bayesian Nash Equilibrium.

Source correspondence: Section 3 (Theorem 1, lines 340–343) and Section 4 (lines 353–354). -/
def isMainGamePhase (n m : ℕ) : Prop :=
  2 * m + 2 < n

instance instDecidableIsMainGamePhase (n m : ℕ) : Decidable (isMainGamePhase n m) :=
  inferInstanceAs (Decidable (2 * m + 2 < n))

@[simp]
theorem isMainGamePhase_iff (n m : ℕ) :
    isMainGamePhase n m ↔ 2 * m + 2 < n :=
  Iff.rfl

/-- Late-game phase: $n \le 2m + 2$, the complement of `isMainGamePhase`, in which the Faithful no
longer have enough members to guarantee punishment of a deviating Traitor after a night murder.

Source correspondence: Section 4 (`sec:timing`, lines 354–364). -/
def isLateGamePhase (n m : ℕ) : Prop :=
  n ≤ 2 * m + 2

instance instDecidableIsLateGamePhase (n m : ℕ) : Decidable (isLateGamePhase n m) :=
  inferInstanceAs (Decidable (n ≤ 2 * m + 2))

@[simp]
theorem isLateGamePhase_iff (n m : ℕ) :
    isLateGamePhase n m ↔ n ≤ 2 * m + 2 :=
  Iff.rfl

theorem not_isMainGamePhase_iff_isLateGamePhase (n m : ℕ) :
    ¬ isMainGamePhase n m ↔ isLateGamePhase n m := by
  simp [isMainGamePhase_iff, isLateGamePhase_iff]

/-- Late-game threshold $2m + 2$ on the total player count $n$ below or at which Traitor collusion
replaces Vote-Left compliance under $\sigma^\dagger$.

Source correspondence: Section 4 (`sec:timing`, lines 366–371) and Section 6 (line 734). -/
def lateGameThreshold (m : ℕ) : ℕ :=
  2 * m + 2

@[simp]
theorem lateGameThreshold_apply (m : ℕ) :
    lateGameThreshold m = 2 * m + 2 := by
  rfl

/-- For the televised Traitor counts $m_t \in \{2, 3, 4\}$, the late-game threshold is $n_t \le 6$,
$8$, or $10$ respectively.

Source correspondence: Section 4 (`sec:timing`, lines 368–371). -/
theorem lateGameThreshold_televised_range :
    lateGameThreshold 2 = 6 ∧
      lateGameThreshold 3 = 8 ∧
      lateGameThreshold 4 = 10 := by
  decide

/-- **Late-game structure (`sec:timing`, lines 359–364)**: When $n \le 2m + 2$, after the day
banishment of a Faithful and the following night murder of a Faithful, the post-murder state
$(n - 2, m)$ has at most $n - 2 - m \le m$ surviving Faithful players: the Faithful no longer
outnumber the $m$ Traitors.

Source correspondence: Section 4 (`sec:timing`, lines 359–364). -/
theorem lateGame_faithful_le_traitors {n m : ℕ} (hlate : isLateGamePhase n m) :
    (GameState.mk (n - 2) m).faithfulCount ≤ m := by
  rw [isLateGamePhase_iff] at hlate
  simp only [GameState.faithfulCount_apply]
  omega

/-- **Breakdown of punishment credibility in the late-game phase (`sec:timing`, lines 359–364)**:
In a punishment round with $N$ surviving players, a Faithful subset $F \subseteq \mathrm{Fin}\,N$,
and Traitor complement $T = \mathrm{univ} \setminus F$ with $|F| \le |T|$ (which holds at
$N = n - 2$ whenever $n \le 2m + 2$ and $|T| = m$), if the Faithful all vote for a detected
Traitor deviator $j \in T$ while the Traitors all collude by voting for a single Faithful target
$k \in F$ ($k \ne j$), then:
1. $k$ receives at least $|T| \ge |F|$ votes while $j$ receives $|F|$ votes, so $k \in W(v)$ is a
   plurality winner;
2. $j$'s banishment probability is at most $1/2 < 1$ (and if $|F| < |T|$, i.e., $n < 2m + 2$, then
   $j \notin W(v)$ and `banishProb v j = 0`).
Thus the Faithful cannot force $j$'s banishment with probability $1$.

Source correspondence: Section 4 (`sec:timing`, lines 359–364). -/
theorem traitor_collusion_blocks_punishment_in_lateGame {N : ℕ} (F : Finset (Fin N))
    (j k : Fin N) (v : Fin N → Fin N)
    (hkj : k ≠ j)
    (hF_vote : ∀ i ∈ F, v i = j)
    (hT_vote : ∀ i ∉ F, v i = k)
    (hlate_card : F.card ≤ N - F.card) :
    voteCount v j = F.card ∧
      voteCount v k = N - F.card ∧
      k ∈ tiedWinners v ∧
      banishProb v j < 1 := by
  have : NeZero N := ⟨Nat.ne_of_gt (Fin.pos j)⟩
  have hj_filter : (Finset.univ.filter fun i : Fin N => v i = j) = F := by
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hv
      by_contra hiF
      exact hkj ((hT_vote i hiF).symm.trans hv)
    · exact hF_vote i
  have hk_filter : (Finset.univ.filter fun i : Fin N => v i = k) = Finset.univ \ F := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_sdiff]
    constructor
    · intro hv hiF
      exact hkj (hv.symm.trans (hF_vote i hiF))
    · intro hiF
      exact hT_vote i hiF
  have hj_count : voteCount v j = F.card := by
    rw [voteCount_apply, hj_filter]
  have hk_count : voteCount v k = N - F.card := by
    rw [voteCount_apply, hk_filter, card_sdiff_of_subset (subset_univ F), card_fin]
  have hother : ∀ x : Fin N, x ≠ j → x ≠ k → voteCount v x = 0 := by
    intro x hxj hxk
    rw [voteCount_apply, card_eq_zero, eq_empty_iff_forall_notMem]
    intro i hi
    rw [mem_filter] at hi
    by_cases hiF : i ∈ F
    · exact hxj (hi.2.symm.trans (hF_vote i hiF))
    · exact hxk (hi.2.symm.trans (hT_vote i hiF))
  have hmax : maxVoteCount v = N - F.card := by
    rcases exists_voteCount_eq_maxVoteCount v with ⟨x, hx⟩
    rw [← hx]
    by_cases hxj : x = j
    · subst hxj
      have hle := voteCount_le_maxVoteCount v k
      omega
    · by_cases hxk : x = k
      · subst hxk; exact hk_count
      · have h0 := hother x hxj hxk
        have hle := voteCount_le_maxVoteCount v k
        omega
  have hk_mem : k ∈ tiedWinners v := by
    rw [mem_tiedWinners_iff, hk_count, hmax]
  refine ⟨hj_count, hk_count, hk_mem, ?_⟩
  rw [banishProb_apply]
  split_ifs with hj_mem
  · have hpair : {j, k} ⊆ tiedWinners v := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hj_mem
      · exact hk_mem
    have hcard2 : 2 ≤ (tiedWinners v).card := by
      have h1 := card_le_card hpair
      rw [card_pair hkj.symm] at h1
      exact h1
    have h2 : (2 : ℚ) ≤ ((tiedWinners v).card : ℚ) := by exact_mod_cast hcard2
    rw [div_lt_iff₀ (by linarith)]
    linarith
  · norm_num

/-- Strategic regime selected by the optimal Traitor strategy $\sigma^\dagger$ in state $(n, m)$:
comply with Vote-Left when $n > 2m + 2$, and deviate via full collusion when $n \le 2m + 2$.

Source correspondence: Section 4 (`sec:timing`, lines 366–368). -/
inductive SigmaDaggerRegime where
  /-- Comply with the cyclic Vote-Left protocol ($n > 2m + 2$). -/
  | complyVoteLeft : SigmaDaggerRegime
  /-- Deviate via full Traitor collusion on a single Faithful target ($n \le 2m + 2$). -/
  | collude : SigmaDaggerRegime
  deriving DecidableEq, Repr

/-- **Optimal late-game strategy $\sigma^\dagger$ (`sec:timing`, lines 366–368)**: complies with
Vote-Left whenever $n > 2m + 2$ (`isMainGamePhase n m`) and deviates via full collusion when
$n \le 2m + 2$ (`isLateGamePhase n m`).

Source correspondence: Section 4 (`sec:timing`, lines 366–368) and Figure 5
(`fig:strategy_progression`). -/
def sigmaDaggerDecision (n m : ℕ) : SigmaDaggerRegime :=
  if 2 * m + 2 < n then .complyVoteLeft else .collude

@[simp]
theorem sigmaDaggerDecision_of_mainGame {n m : ℕ} (h : 2 * m + 2 < n) :
    sigmaDaggerDecision n m = .complyVoteLeft := by
  simp [sigmaDaggerDecision, h]

@[simp]
theorem sigmaDaggerDecision_of_lateGame {n m : ℕ} (h : n ≤ 2 * m + 2) :
    sigmaDaggerDecision n m = .collude := by
  have hnot : ¬ (2 * m + 2 < n) := by omega
  simp [sigmaDaggerDecision, hnot]

/-! ## Section 4.1: Lemma 3 (Collusion Banishment Probability under $\sigma^\ddagger$) -/

/-- The canonical Faithful set $F = \{0, \dots, n - m - 1\} \subseteq \mathrm{Fin}\,n$ of
Lemma 3 (`lemma:collusion`, lines 391–395).

Source correspondence: Lemma 3 (`lemma:collusion`, lines 391–395). -/
def canonicalFaithfulSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => j.1 < n - m

@[simp]
theorem mem_canonicalFaithfulSet_iff {n m : ℕ} (j : Fin n) :
    j ∈ canonicalFaithfulSet n m ↔ j.1 < n - m := by
  simp [canonicalFaithfulSet]

/-- The canonical Traitor set $T = \{n - m, \dots, n - 1\} \subseteq \mathrm{Fin}\,n$, i.e., the
complement of `canonicalFaithfulSet n m`.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 390–397). -/
def canonicalTraitorSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n => n - m ≤ j.1

@[simp]
theorem mem_canonicalTraitorSet_iff {n m : ℕ} (j : Fin n) :
    j ∈ canonicalTraitorSet n m ↔ n - m ≤ j.1 := by
  simp [canonicalTraitorSet]

theorem card_canonicalFaithfulSet {n m : ℕ} (hmn : m ≤ n) :
    (canonicalFaithfulSet n m).card = n - m := by
  have hbij :
      (canonicalFaithfulSet n m).card = (Finset.univ : Finset (Fin (n - m))).card := by
    refine Finset.card_bij (fun (j : Fin n) (hj : j ∈ canonicalFaithfulSet n m) =>
      (⟨j.1, (mem_canonicalFaithfulSet_iff j).mp hj⟩ : Fin (n - m))) ?_ ?_ ?_
    · intro j hj
      exact mem_univ _
    · intro a ha b hb hab
      simpa [Fin.ext_iff] using hab
    · intro b _
      refine ⟨⟨b.1, by omega⟩, ?_, ?_⟩
      · rw [mem_canonicalFaithfulSet_iff]
        exact b.2
      · ext; rfl
  rw [hbij, card_fin]

theorem card_canonicalTraitorSet {n m : ℕ} (hmn : m ≤ n) :
    (canonicalTraitorSet n m).card = m := by
  have hcomp : canonicalTraitorSet n m = Finset.univ \ canonicalFaithfulSet n m := by
    ext j
    simp only [mem_canonicalTraitorSet_iff, mem_sdiff, mem_univ, true_and,
      mem_canonicalFaithfulSet_iff, not_lt]
  rw [hcomp, card_sdiff_of_subset (subset_univ _), card_fin, card_canonicalFaithfulSet hmn]
  omega

/-- Canonical `TraitorsGameConfig n m` realizing Lemma 3's partition of `Fin n` into
$F = \{0, \dots, n - m - 1\}$ and $T = \{n - m, \dots, n - 1\}$.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 390–397). -/
def canonicalTraitorsGameConfig {n m : ℕ} (hmn : m ≤ n) : TraitorsGameConfig n m where
  traitors := canonicalTraitorSet n m
  card_traitors := card_canonicalTraitorSet hmn

theorem canonicalTraitorsGameConfig_faithful {n m : ℕ} (hmn : m ≤ n) :
    (canonicalTraitorsGameConfig hmn).faithful = canonicalFaithfulSet n m := by
  ext j
  simp only [TraitorsGameConfig.mem_faithful_iff, canonicalTraitorsGameConfig,
    mem_canonicalTraitorSet_iff, mem_canonicalFaithfulSet_iff, not_le]

/-- **Sample space $\Omega(n, m)$ of admissible Faithful voting profiles (Lemma 3, lines 399–411)**:
$$\Omega = \left\{v = (v_i)_{i \in F} \in \{0, \dots, n - 1\}^{n - m} :
  v_i \ne i \text{ for all } i \in F\right\}.$$

Source correspondence: Lemma 3 (`lemma:collusion`, lines 399–411). -/
def admissibleFaithfulProfiles (n m : ℕ) : Finset (Fin (n - m) → Fin n) :=
  Finset.univ.filter fun v : Fin (n - m) → Fin n =>
    ∀ i : Fin (n - m), (v i).1 ≠ i.1

@[simp]
theorem mem_admissibleFaithfulProfiles_iff {n m : ℕ} (v : Fin (n - m) → Fin n) :
    v ∈ admissibleFaithfulProfiles n m ↔ ∀ i : Fin (n - m), (v i).1 ≠ i.1 := by
  simp [admissibleFaithfulProfiles]

/-- For each Faithful player $i \in \mathrm{Fin}\,(n - m)$, the set of admissible
targets $\{j \in \mathrm{Fin}\,n : j.1 \ne i.1\}$ has cardinality $n - 1$. -/
private theorem card_nonSelfTargets {n m : ℕ} (i : Fin (n - m)) :
    (Finset.univ.filter fun j : Fin n => j.1 ≠ i.1).card = n - 1 := by
  have hi : i.1 < n := Nat.lt_of_lt_of_le i.2 (Nat.sub_le n m)
  have hfilter :
      (Finset.univ.filter fun j : Fin n => j.1 ≠ i.1) =
        Finset.univ.erase (⟨i.1, hi⟩ : Fin n) := by
    ext j
    simp [Fin.ext_iff]
  rw [hfilter, card_erase_of_mem (mem_univ _), card_fin]

/-- **Cardinality of $\Omega(n, m)$ (Proof of Lemma 3, lines 443–450)**: Since each of the $n - m$
Faithful players independently chooses among the $n - 1$ surviving players other than themselves,
$$|\Omega(n, m)| = (n - 1)^{n - m}.$$

Source correspondence: Lemma 3 and Proof (`lemma:collusion`, lines 399–411, 443–450). -/
theorem card_admissibleFaithfulProfiles {n m : ℕ} (_hmn : m ≤ n) :
    (admissibleFaithfulProfiles n m).card = (n - 1) ^ (n - m) := by
  have hpi :
      admissibleFaithfulProfiles n m =
        Fintype.piFinset (fun i : Fin (n - m) =>
          Finset.univ.filter fun j : Fin n => j.1 ≠ i.1) := by
    ext v
    simp [admissibleFaithfulProfiles, Fintype.mem_piFinset]
  rw [hpi, Fintype.card_piFinset]
  simp [card_nonSelfTargets]

theorem admissibleFaithfulProfiles_nonempty {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) :
    (admissibleFaithfulProfiles n m).Nonempty := by
  rw [← Finset.card_pos, card_admissibleFaithfulProfiles hmn]
  exact Nat.pow_pos (by omega)

/-- **Vote count $C_j(v)$ under $\sigma^\ddagger$ (Lemma 3, lines 413–420)**:
For a Faithful voting profile $v \in \Omega(n, m)$ and any player $j \in \mathrm{Fin}\,n$,
$$C_j(v) = m \mathbf{1}_{\{j = T^*\}} + \sum_{i \in F} \mathbf{1}_{\{v_i = j\}},$$
where $T^* = 0$ is the Faithful target of the colluding Traitor bloc.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 413–420, 453–463). -/
def collusionVoteCount (n m : ℕ) (v : Fin (n - m) → Fin n) (j : Fin n) : ℕ :=
  (if j.1 = 0 then m else 0) +
    (Finset.univ.filter fun i : Fin (n - m) => v i = j).card

@[simp]
theorem collusionVoteCount_apply (n m : ℕ) (v : Fin (n - m) → Fin n) (j : Fin n) :
    collusionVoteCount n m v j =
      (if j.1 = 0 then m else 0) +
        (Finset.univ.filter fun i : Fin (n - m) => v i = j).card := by
  rfl

/-- Extension of a Faithful voting profile $v : \mathrm{Fin}\,(n - m) \to \mathrm{Fin}\,n$ to the
full $n$-player voting profile under $\sigma^\ddagger$ (when $n \ge 1$), where every Faithful player
$i < n - m$ votes for $v(i)$ and every Traitor player $i \ge n - m$ colludes by voting for
$T^* = 0 \in \mathrm{Fin}\,n$.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 396–420). -/
def collusionFullProfile {n m : ℕ} [NeZero n] (v : Fin (n - m) → Fin n) : Fin n → Fin n :=
  fun i =>
    if h : i.1 < n - m then
      v ⟨i.1, h⟩
    else
      ⟨0, NeZero.pos n⟩

/-- Equivalence between the Section 2 full-profile `voteCount` on `collusionFullProfile v` and the
closed-form `collusionVoteCount` formula $C_j(v) = m \mathbf{1}_{\{j = 0\}} + \sum_{i \in F}
\mathbf{1}_{\{v_i = j\}}$ of Lemma 3.

Source correspondence: Proof of Lemma 3 (`lemma:collusion`, lines 453–463). -/
theorem voteCount_collusionFullProfile {n m : ℕ} [NeZero n] (hmn : m ≤ n)
    (v : Fin (n - m) → Fin n) (j : Fin n) :
    voteCount (collusionFullProfile v) j = collusionVoteCount n m v j := by
  rw [voteCount_apply, collusionVoteCount_apply]
  have huniv : (Finset.univ : Finset (Fin n)) =
      canonicalFaithfulSet n m ∪ canonicalTraitorSet n m := by
    ext i
    simp only [mem_univ, mem_union, mem_canonicalFaithfulSet_iff, mem_canonicalTraitorSet_iff,
      true_iff]
    omega
  have hdisj : Disjoint (canonicalFaithfulSet n m) (canonicalTraitorSet n m) := by
    rw [Finset.disjoint_left]
    intro i hiF hiT
    rw [mem_canonicalFaithfulSet_iff] at hiF
    rw [mem_canonicalTraitorSet_iff] at hiT
    omega
  rw [huniv, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), add_comm]
  congr 1
  · split_ifs with hj0
    · have hT :
          (Finset.filter (fun i : Fin n => collusionFullProfile v i = j)
            (canonicalTraitorSet n m)) = canonicalTraitorSet n m := by
        ext i
        rw [mem_filter, and_iff_left_iff_imp, mem_canonicalTraitorSet_iff]
        intro hi
        have hnot : ¬ (i.1 < n - m) := by omega
        ext
        simp [collusionFullProfile, hnot, hj0]
      rw [hT, card_canonicalTraitorSet hmn]
    · have hT :
          (Finset.filter (fun i : Fin n => collusionFullProfile v i = j)
            (canonicalTraitorSet n m)) = ∅ := by
        ext i
        simp only [mem_filter, mem_canonicalTraitorSet_iff, notMem_empty, iff_false, not_and]
        intro hi
        have hnot : ¬ (i.1 < n - m) := by omega
        simp [collusionFullProfile, hnot, Fin.ext_iff, Ne.symm hj0]
      rw [hT, card_empty]
  · refine Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.filter
        (fun i : Fin n => collusionFullProfile v i = j) (canonicalFaithfulSet n m)) =>
      (⟨i.1, (mem_canonicalFaithfulSet_iff i).mp (mem_filter.mp hi).1⟩ : Fin (n - m))) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      rcases hi with ⟨hiF, hv⟩
      have hlt : i.1 < n - m := (mem_canonicalFaithfulSet_iff i).mp hiF
      simp only [collusionFullProfile, hlt, ↓reduceDIte] at hv
      exact ⟨mem_univ _, hv⟩
    · intro a ha b hb hab
      simpa [Fin.ext_iff] using hab
    · intro b hb
      rw [mem_filter] at hb
      refine ⟨⟨b.1, by omega⟩, ?_, ?_⟩
      · rw [mem_filter, mem_canonicalFaithfulSet_iff]
        refine ⟨b.2, ?_⟩
        simp [collusionFullProfile, b.2, hb.2]
      · ext; rfl

/-- **Maximum vote count $M(v) = \max_{j \in \{0, \dots, n - 1\}} C_j(v)$ (Lemma 3, lines 422–425)**
under Faithful voting profile $v \in \Omega(n, m)$.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 422–425). -/
def collusionMaxVoteCount (n m : ℕ) (v : Fin (n - m) → Fin n) : ℕ :=
  Finset.univ.sup (collusionVoteCount n m v)

theorem maxVoteCount_collusionFullProfile {n m : ℕ} [NeZero n] (hmn : m ≤ n)
    (v : Fin (n - m) → Fin n) :
    maxVoteCount (collusionFullProfile v) = collusionMaxVoteCount n m v := by
  simp only [maxVoteCount_def, collusionMaxVoteCount]
  congr 1
  ext j
  exact voteCount_collusionFullProfile hmn v j

/-- **Set of tied plurality winners $W(v) = \{j \in \mathrm{Fin}\,n : C_j(v) = M(v)\}$ (Lemma 3,
lines 426–429)** under Faithful voting profile $v \in \Omega(n, m)$.

Source correspondence: Lemma 3 (`lemma:collusion`, lines 426–429, 465–469). -/
def collusionTiedWinners (n m : ℕ) (v : Fin (n - m) → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n =>
    collusionVoteCount n m v j = collusionMaxVoteCount n m v

@[simp]
theorem mem_collusionTiedWinners_iff {n m : ℕ} (v : Fin (n - m) → Fin n) (j : Fin n) :
    j ∈ collusionTiedWinners n m v ↔
      collusionVoteCount n m v j = collusionMaxVoteCount n m v := by
  simp [collusionTiedWinners]

theorem tiedWinners_collusionFullProfile {n m : ℕ} [NeZero n] (hmn : m ≤ n)
    (v : Fin (n - m) → Fin n) :
    tiedWinners (collusionFullProfile v) = collusionTiedWinners n m v := by
  ext j
  rw [mem_tiedWinners_iff, mem_collusionTiedWinners_iff,
    voteCount_collusionFullProfile hmn v j, maxVoteCount_collusionFullProfile hmn v]

/-- Conditional probability $|W(v) \cap F| / |W(v)|$ that the banished player is Faithful given
Faithful voting profile $v \in \Omega(n, m)$ under uniform random tie-breaking.

Source correspondence: Lemma 3 and Proof (`lemma:collusion`, lines 431–439, 469–472). -/
def condFaithfulBanishProb (n m : ℕ) (v : Fin (n - m) → Fin n) : ℚ :=
  (((collusionTiedWinners n m v ∩ canonicalFaithfulSet n m).card : ℕ) : ℚ) /
    (((collusionTiedWinners n m v).card : ℕ) : ℚ)

@[simp]
theorem condFaithfulBanishProb_apply (n m : ℕ) (v : Fin (n - m) → Fin n) :
    condFaithfulBanishProb n m v =
      (((collusionTiedWinners n m v ∩ canonicalFaithfulSet n m).card : ℕ) : ℚ) /
        (((collusionTiedWinners n m v).card : ℕ) : ℚ) := by
  rfl

theorem subsetBanishProb_collusionFullProfile {n m : ℕ} [NeZero n] (hmn : m ≤ n)
    (v : Fin (n - m) → Fin n) :
    subsetBanishProb (collusionFullProfile v) (canonicalFaithfulSet n m) =
      condFaithfulBanishProb n m v := by
  rw [subsetBanishProb_apply, condFaithfulBanishProb_apply,
    tiedWinners_collusionFullProfile hmn v]

theorem condFaithfulBanishProb_nonneg (n m : ℕ) (v : Fin (n - m) → Fin n) :
    0 ≤ condFaithfulBanishProb n m v := by
  rw [condFaithfulBanishProb_apply]
  positivity

theorem condFaithfulBanishProb_le_one (n m : ℕ) (v : Fin (n - m) → Fin n) :
    condFaithfulBanishProb n m v ≤ 1 := by
  rw [condFaithfulBanishProb_apply]
  by_cases h0 : (collusionTiedWinners n m v).card = 0
  · simp [h0]
  · rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h0), one_mul]
    exact_mod_cast card_le_card inter_subset_left

/-- Uniform probability $\mathbb{P}(v) = 1 / |\Omega(n, m)|$ of each admissible Faithful voting
profile $v \in \Omega(n, m)$ under $\sigma^\ddagger$.

Source correspondence: Proof of Lemma 3 (`lemma:collusion`, lines 443–451). -/
def uniformOmegaProb (n m : ℕ) (_v : Fin (n - m) → Fin n) : ℚ :=
  1 / ((admissibleFaithfulProfiles n m).card : ℚ)

theorem sum_uniformOmegaProb {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) :
    ∑ v ∈ admissibleFaithfulProfiles n m, uniformOmegaProb n m v = 1 := by
  have hpos : 0 < (admissibleFaithfulProfiles n m).card :=
    Finset.card_pos.mpr (admissibleFaithfulProfiles_nonempty hn hmn)
  have hne : ((admissibleFaithfulProfiles n m).card : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  simp only [uniformOmegaProb, Finset.sum_const, nsmul_eq_mul, one_div]
  exact mul_inv_cancel₀ hne

/-- **Lemma 3 (`lemma:collusion`, Equation `eq:coll_banish`)**: The probability $p_F^\ddagger(n, m)$
that the eliminated player in the day phase is Faithful under random voting with Traitor collusion
($\sigma^\ddagger$, RV+C):
$$p_F^\ddagger(n, m) = \frac{1}{|\Omega|} \sum_{v \in \Omega} \frac{|W(v) \cap F|}{|W(v)|}.$$

Source correspondence: Lemma 3 (`lemma:collusion`, Equation `eq:coll_banish`, lines 389–440). -/
def collusionFaithfulBanishProb (n m : ℕ) : ℚ :=
  (1 / ((admissibleFaithfulProfiles n m).card : ℚ)) *
    ∑ v ∈ admissibleFaithfulProfiles n m,
      (((collusionTiedWinners n m v ∩ canonicalFaithfulSet n m).card : ℕ) : ℚ) /
        (((collusionTiedWinners n m v).card : ℕ) : ℚ)

@[simp]
theorem collusionFaithfulBanishProb_apply (n m : ℕ) :
    collusionFaithfulBanishProb n m =
      (1 / ((admissibleFaithfulProfiles n m).card : ℚ)) *
        ∑ v ∈ admissibleFaithfulProfiles n m, condFaithfulBanishProb n m v := by
  rfl

/-- **Proof of Lemma 3 (`lemma:collusion`, Equation `eq:coll_banish`, lines 442–474)**:
Taking the expectation of the full-profile conditional Faithful banishment probability
`subsetBanishProb (collusionFullProfile v) (canonicalFaithfulSet n m)` over all admissible Faithful
voting profiles $v \in \Omega(n, m)$ weighted by the uniform probability
$\mathbb{P}(v) = 1 / |\Omega(n, m)|$ yields Equation (2) (`collusionFaithfulBanishProb n m`), with
$|\Omega(n, m)| = (n - 1)^{n - m}$.

Source correspondence: Lemma 3 and Proof (`lemma:collusion`, lines 389–474). -/
theorem lemma3_collusion_banishment_probability {n m : ℕ} [NeZero n] (hmn : m ≤ n) :
    (∑ v ∈ admissibleFaithfulProfiles n m,
        uniformOmegaProb n m v *
          subsetBanishProb (collusionFullProfile v) (canonicalFaithfulSet n m)) =
      collusionFaithfulBanishProb n m ∧
    (admissibleFaithfulProfiles n m).card = (n - 1) ^ (n - m) := by
  refine ⟨?_, card_admissibleFaithfulProfiles hmn⟩
  rw [collusionFaithfulBanishProb_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [uniformOmegaProb, subsetBanishProb_collusionFullProfile hmn v]

/-- For every state $(n, m)$ with $2 \le n$ and $m \le n$, the collusion Faithful banishment
probability satisfies $0 \le p_F^\ddagger(n, m) \le 1$. -/
theorem collusionFaithfulBanishProb_bounds {n m : ℕ} (hn : 2 ≤ n) (hmn : m ≤ n) :
    0 ≤ collusionFaithfulBanishProb n m ∧ collusionFaithfulBanishProb n m ≤ 1 := by
  rw [collusionFaithfulBanishProb_apply]
  have hcard_pos : (0 : ℚ) < ((admissibleFaithfulProfiles n m).card : ℚ) := by
    exact_mod_cast Finset.card_pos.mpr (admissibleFaithfulProfiles_nonempty hn hmn)
  constructor
  · apply mul_nonneg (by positivity)
    exact Finset.sum_nonneg fun v _ => condFaithfulBanishProb_nonneg n m v
  · have hsum_le :
        (∑ v ∈ admissibleFaithfulProfiles n m, condFaithfulBanishProb n m v) ≤
          ((admissibleFaithfulProfiles n m).card : ℚ) := by
      calc
        (∑ v ∈ admissibleFaithfulProfiles n m, condFaithfulBanishProb n m v)
          ≤ ∑ _v ∈ admissibleFaithfulProfiles n m, (1 : ℚ) :=
            Finset.sum_le_sum fun v _ => condFaithfulBanishProb_le_one n m v
        _ = ((admissibleFaithfulProfiles n m).card : ℚ) := by simp
    rw [one_div, inv_mul_le_iff₀ hcard_pos, mul_one]
    exact hsum_le

/-- For every state $(n, m)$ with $n \ge 2$ and $m < n$ (at least one surviving Faithful player),
the collusion Faithful banishment probability is strictly positive: $0 < p_F^\ddagger(n, m)$.

Source correspondence: Lemma 3 (`lemma:collusion`) and Proposition 2 (`prop:rvc`). -/
theorem collusionFaithfulBanishProb_pos {n m : ℕ} (hn : 2 ≤ n) (hmn : m < n) :
    0 < collusionFaithfulBanishProb n m := by
  have hcard_pos : (0 : ℚ) < ((admissibleFaithfulProfiles n m).card : ℚ) := by
    exact_mod_cast card_pos.mpr (admissibleFaithfulProfiles_nonempty hn hmn.le)
  rw [collusionFaithfulBanishProb_apply]
  refine mul_pos (one_div_pos.mpr hcard_pos) ?_
  have : NeZero n := ⟨by omega⟩
  by_cases hm0 : m = 0
  · subst hm0
    rcases admissibleFaithfulProfiles_nonempty hn (Nat.zero_le n) with ⟨v, hv⟩
    have hv_pos : 0 < condFaithfulBanishProb n 0 v := by
      have hF : canonicalFaithfulSet n 0 = Finset.univ := by ext j; simp
      have hne : (collusionTiedWinners n 0 v).Nonempty := by
        rcases exists_mem_eq_sup (Finset.univ : Finset (Fin n)) univ_nonempty
          (collusionVoteCount n 0 v) with ⟨j, _, hj⟩
        exact ⟨j, (mem_collusionTiedWinners_iff v j).mpr hj.symm⟩
      rw [condFaithfulBanishProb_apply, hF, inter_univ]
      exact div_pos (by exact_mod_cast card_pos.mpr hne) (by exact_mod_cast card_pos.mpr hne)
    exact hv_pos.trans_le (single_le_sum (fun w _ => condFaithfulBanishProb_nonneg n 0 w) hv)
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
    let j0 : Fin n := ⟨0, by omega⟩
    let v : Fin (n - m) → Fin n := fun i => if i.1 = 0 then ⟨1, by omega⟩ else j0
    have hv_mem : v ∈ admissibleFaithfulProfiles n m := by
      rw [mem_admissibleFaithfulProfiles_iff]; intro i
      by_cases hi : i.1 = 0 <;> simp [v, j0, hi, Ne.symm]
    have hj0_count : m ≤ collusionVoteCount n m v j0 := by
      rw [collusionVoteCount_apply]; dsimp [j0]; omega
    have hother_le : ∀ j : Fin n, collusionVoteCount n m v j ≤ collusionVoteCount n m v j0 := by
      intro j
      by_cases hj : j = j0
      · subst hj; exact le_rfl
      · have hj0 : j.1 ≠ 0 := fun h => hj (Fin.ext h)
        have hsub : (Finset.univ.filter fun i : Fin (n - m) => v i = j) ⊆
            {(⟨0, by omega⟩ : Fin (n - m))} := by
          intro i hi; rw [mem_filter] at hi; rw [mem_singleton]; ext; by_contra hi0
          dsimp [v] at hi; simp only [hi0, ↓reduceIte] at hi; exact hj hi.2.symm
        rw [collusionVoteCount_apply]; simp only [hj0, ↓reduceIte, zero_add]
        exact le_trans ((card_le_card hsub).trans (card_singleton _).le) (le_trans hm1 hj0_count)
    have hj0_W : j0 ∈ collusionTiedWinners n m v :=
      (mem_collusionTiedWinners_iff v j0).mpr (le_antisymm
        (Finset.le_sup (mem_univ j0)) (Finset.sup_le fun j _ => hother_le j))
    have hj0_F : j0 ∈ canonicalFaithfulSet n m := by
      rw [mem_canonicalFaithfulSet_iff]; dsimp [j0]; omega
    have hv_pos : 0 < condFaithfulBanishProb n m v := by
      rw [condFaithfulBanishProb_apply]
      exact div_pos (by exact_mod_cast card_pos.mpr ⟨j0, mem_inter.mpr ⟨hj0_W, hj0_F⟩⟩)
        (by exact_mod_cast card_pos.mpr ⟨j0, hj0_W⟩)
    exact hv_pos.trans_le
      (single_le_sum (fun w _ => condFaithfulBanishProb_nonneg n m w) hv_mem)

/-- Exact collusion Faithful banishment probability at $(n, m) = (3, 1)$:
$p_F^\ddagger(3, 1) = \frac{1}{4}\bigl(1 + \frac{2}{3} + 1 + 0\bigr) = \frac{2}{3}$.

Source correspondence: Lemma 3 (`lemma:collusion`) at $(3, 1)$. -/
theorem collusionFaithfulBanishProb_3_1 : collusionFaithfulBanishProb 3 1 = 2 / 3 := by
  let prof (a b : Fin 3) : Fin 2 → Fin 3 := fun i => if i.1 = 0 then a else b
  let S : Finset (Fin 2 → Fin 3) := {prof 1 0, prof 1 2, prof 2 0, prof 2 2}
  have hadm : admissibleFaithfulProfiles 3 1 = S := by
    ext v; rw [mem_admissibleFaithfulProfiles_iff]
    change (∀ i : Fin 2, (v i).1 ≠ i.1) ↔ v ∈ S
    rw [Fin.forall_fin_two]; simp only [S, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h0, h1⟩
      have hv : v = prof (v 0) (v 1) := funext fun i => by fin_cases i <;> rfl
      have ha : v 0 = 1 ∨ v 0 = 2 := by
        have := (v 0).2; simp only [Fin.ext_iff]; change (v 0).1 = 1 ∨ (v 0).1 = 2; omega
      have hb : v 1 = 0 ∨ v 1 = 2 := by
        have := (v 1).2; simp only [Fin.ext_iff]; change (v 1).1 = 0 ∨ (v 1).1 = 2; omega
      rw [hv]; rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
    · rintro (rfl | rfl | rfl | rfl) <;> decide
  have h10 : prof 1 0 ∉ ({prof 1 2, prof 2 0, prof 2 2} : Finset (Fin 2 → Fin 3)) := by
    simp only [mem_insert, mem_singleton, funext_iff, prof]
    rintro (h | h | h) <;> [have := h 1; have := h 0; have := h 0] <;> simp at this
  have h12 : prof 1 2 ∉ ({prof 2 0, prof 2 2} : Finset (Fin 2 → Fin 3)) := by
    simp only [mem_insert, mem_singleton, funext_iff, prof]
    rintro (h | h) <;> have := h 0 <;> simp at this
  have h20 : prof 2 0 ∉ ({prof 2 2} : Finset (Fin 2 → Fin 3)) := by
    simp only [mem_singleton, funext_iff, prof]; intro h; have := h 1; simp at this
  have hvc (v : Fin 2 → Fin 3) (j : Fin 3) : collusionVoteCount 3 1 v j =
      (if j.1 = 0 then 1 else 0) + ((if v 0 = j then 1 else 0) + (if v 1 = j then 1 else 0)) := by
    rw [collusionVoteCount_apply, card_filter, Fin.sum_univ_two]
  have hmax (v : Fin 2 → Fin 3) : collusionMaxVoteCount 3 1 v =
      collusionVoteCount 3 1 v 0 ⊔ (collusionVoteCount 3 1 v 1 ⊔ collusionVoteCount 3 1 v 2) := by
    have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by ext j; fin_cases j <;> simp
    rw [collusionMaxVoteCount, hu, sup_insert, sup_insert, sup_singleton]
  have hcond (v : Fin 2 → Fin 3) : condFaithfulBanishProb 3 1 v =
      (((if collusionVoteCount 3 1 v 0 = collusionMaxVoteCount 3 1 v then 1 else 0) +
        (if collusionVoteCount 3 1 v 1 = collusionMaxVoteCount 3 1 v then 1 else 0) : ℕ) : ℚ) /
      ((((if collusionVoteCount 3 1 v 0 = collusionMaxVoteCount 3 1 v then 1 else 0) +
         (if collusionVoteCount 3 1 v 1 = collusionMaxVoteCount 3 1 v then 1 else 0) +
         (if collusionVoteCount 3 1 v 2 = collusionMaxVoteCount 3 1 v then 1 else 0)) : ℕ) :
        ℚ) := by
    rw [condFaithfulBanishProb_apply, collusionTiedWinners, card_filter, Fin.sum_univ_three,
      show (Finset.univ.filter fun j : Fin 3 =>
          collusionVoteCount 3 1 v j = collusionMaxVoteCount 3 1 v) ∩ canonicalFaithfulSet 3 1 =
        Finset.univ.filter (fun j : Fin 3 =>
          collusionVoteCount 3 1 v j = collusionMaxVoteCount 3 1 v ∧ j.1 < 2) from by
        ext j; simp [mem_canonicalFaithfulSet_iff],
      card_filter, Fin.sum_univ_three]
    simp
  rw [collusionFaithfulBanishProb_apply, card_admissibleFaithfulProfiles (by omega), hadm]
  simp only [S, sum_insert h10, sum_insert h12, sum_insert h20, sum_singleton,
    hcond, hmax, hvc, prof]
  norm_num

end Papers.arxiv_2605_10233

end
