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

public import Papers.arxiv_2605_10233.Defs
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

/-!
# Random-Voting Equivalence and Migdał Recurrence (Section 2.1, Proposition 1)

This module formalizes the random-voting marginal equivalence of Observation 1(i), Proposition 1
(`prop:migdal`, Equation `eq:migdal`), and the individual compliance winning probabilities for
Faithful and Traitor players in Vince Knight, *"The Vote-Left Equilibrium: A Deterministic
Coordination Strategy for the Faithful in The Traitors"* (`arXiv:2605.10233v1`):

* **Observation 1(i) (`obs:main`, random voting equivalence)**: Under uniform random voting over
  all admissible non-self-voting profiles `admissibleAllVoteProfiles n` (size $(n - 1)^n$),
  conjugation symmetry under `Equiv.Perm (Fin n)` forces every player $j \in \mathrm{Fin}\,n$ to
  have marginal banishment probability $1/n$ (`randomVotingBanishProb_eq_inv`), matching full
  Vote-Left compliance (`banishProb_voteLeftProfile_eq_randomVoting`).
* **Proposition 1 (`prop:migdal`, Equation `eq:migdal`)**: The adapted Migdał recurrence
  $w(n, m)$ (`migdalWinProb`) under the parity win condition $n \le 2m$, its derivation from the
  day-banishment and night-murder transition law (`migdalWinProb_eq_day_night_expectation` and
  `migdalWinProb_eq_voteLeft_day_night_expectation`), probability bounds $0 \le w(n, m) \le 1$,
  strict positivity/non-certainty, the 13 exact rational values from Table 1 (`tab:paramsweep`),
  and the Section 1 approximations $w(25, 3) \in (0.624, 0.625)$ and $w(22, 4) \in (0.864, 0.865)$.
* **Individual compliance winning probabilities**: Exact recurrences, positivity, bounds, and
  explicit lower/exact values for a specific surviving Faithful player
  (`faithfulIndividualWinProb`, `faithfulComplianceWinProb`, `faithfulIndividualWinProb_one_ge`)
  and a specific surviving Traitor player (`traitorIndividualWinProb`).
-/

public section

namespace Papers.arxiv_2605_10233

open Finset

/-! ## Observation 1(i): Uniform Random Voting Marginal Equivalence -/

/-- The finite set of all admissible non-self-voting day-phase profiles on $n$ surviving players:
$\{v : \mathrm{Fin}\,n \to \mathrm{Fin}\,n \mid \forall i,\, v(i) \ne i\}$.

Source correspondence: Section 2 (`sec:model`, lines 152–154) and Observation 1(i) (`obs:main`,
lines 266–267). -/
def admissibleAllVoteProfiles (n : ℕ) : Finset (Fin n → Fin n) :=
  Finset.univ.filter fun v => ∀ i : Fin n, v i ≠ i

@[simp]
theorem mem_admissibleAllVoteProfiles_iff {n : ℕ} (v : Fin n → Fin n) :
    v ∈ admissibleAllVoteProfiles n ↔ ∀ i : Fin n, v i ≠ i := by
  simp [admissibleAllVoteProfiles]

/-- There are exactly $(n - 1)^n$ admissible non-self-voting profiles on $n$ players. -/
theorem card_admissibleAllVoteProfiles (n : ℕ) :
    (admissibleAllVoteProfiles n).card = (n - 1) ^ n := by
  have heq :
      admissibleAllVoteProfiles n =
        Fintype.piFinset (fun i : Fin n => (Finset.univ : Finset (Fin n)).erase i) := by
    ext v; simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset]
  have hcard : ∀ i : Fin n, ((Finset.univ : Finset (Fin n)).erase i).card = n - 1 := fun i => by
    rw [Finset.card_erase_of_mem (mem_univ i), Finset.card_fin]
  simp [hcard]

/-- Marginal banishment probability of player $j$ under uniform random voting across all
admissible non-self-voting profiles.

Source correspondence: Observation 1(i) (`obs:main`, lines 266–267). -/
def randomVotingBanishProb (n : ℕ) (j : Fin n) : ℚ :=
  (1 / ((admissibleAllVoteProfiles n).card : ℚ)) *
    ∑ v ∈ admissibleAllVoteProfiles n, banishProb v j

@[simp]
theorem randomVotingBanishProb_apply (n : ℕ) (j : Fin n) :
    randomVotingBanishProb n j =
      (1 / ((admissibleAllVoteProfiles n).card : ℚ)) *
        ∑ v ∈ admissibleAllVoteProfiles n, banishProb v j := by
  rfl

/-- Conjugating a voting profile by $\tau \in \mathrm{Perm}(\mathrm{Fin}\,n)$ equivariantly
transports vote counts: $C_{\tau(j)}(\tau \circ v \circ \tau^{-1}) = C_j(v)$. -/
theorem voteCount_conj {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin n) (j : Fin n) :
    voteCount (fun i => τ (v (τ.symm i))) (τ j) = voteCount v j := by
  rw [voteCount_apply, voteCount_apply]
  refine Finset.card_bij (fun i _ => τ.symm i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    exact τ.injective hi
  · intro a _ b _ hab
    exact τ.symm.injective hab
  · intro b hb
    simp only [mem_filter, mem_univ, true_and] at hb
    exact ⟨τ b, by simp [hb], τ.symm_apply_apply b⟩

/-- Maximum vote count is invariant under permutation conjugation. -/
theorem maxVoteCount_conj {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin n) :
    maxVoteCount (fun i => τ (v (τ.symm i))) = maxVoteCount v := by
  apply le_antisymm <;> rw [maxVoteCount_def] <;> refine Finset.sup_le fun k _ => ?_
  · rw [← τ.apply_symm_apply k, voteCount_conj]
    exact voteCount_le_maxVoteCount v (τ.symm k)
  · rw [← voteCount_conj τ v k]
    exact voteCount_le_maxVoteCount (fun i => τ (v (τ.symm i))) (τ k)

/-- Conjugating a voting profile by $\tau$ maps the tied plurality winner set equivariantly. -/
theorem mem_tiedWinners_conj_iff {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin n)
    (j : Fin n) :
    τ j ∈ tiedWinners (fun i => τ (v (τ.symm i))) ↔ j ∈ tiedWinners v := by
  rw [mem_tiedWinners_iff, mem_tiedWinners_iff, voteCount_conj, maxVoteCount_conj]

/-- Conjugation preserves the number of tied plurality winners. -/
theorem card_tiedWinners_conj {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin n) :
    (tiedWinners (fun i => τ (v (τ.symm i)))).card = (tiedWinners v).card := by
  refine Finset.card_bij (fun k _ => τ.symm k) ?_ ?_ ?_
  · intro k hk
    rw [← mem_tiedWinners_conj_iff τ v (τ.symm k), τ.apply_symm_apply]
    exact hk
  · intro a _ b _ hab
    exact τ.symm.injective hab
  · intro j hj
    exact ⟨τ j, (mem_tiedWinners_conj_iff τ v j).mpr hj, τ.symm_apply_apply j⟩

/-- Banishment probability under uniform random tie-breaking is conjugation-invariant. -/
theorem banishProb_conj {n : ℕ} (τ : Equiv.Perm (Fin n)) (v : Fin n → Fin n) (j : Fin n) :
    banishProb (fun i => τ (v (τ.symm i))) (τ j) = banishProb v j := by
  simp only [banishProb_apply, mem_tiedWinners_conj_iff, card_tiedWinners_conj]

/-- Permutation invariance of the random-voting marginal banishment probability. -/
theorem randomVotingBanishProb_perm_invariant {n : ℕ} (τ : Equiv.Perm (Fin n)) (j : Fin n) :
    randomVotingBanishProb n (τ j) = randomVotingBanishProb n j := by
  simp only [randomVotingBanishProb_apply]
  congr 1
  refine Finset.sum_bij (fun v _ => fun i => τ.symm (v (τ i))) ?_ ?_ ?_ ?_
  · intro v hv
    rw [mem_admissibleAllVoteProfiles_iff] at hv ⊢
    intro i hi
    exact hv (τ i) (by simpa using congrArg τ hi)
  · intro v₁ _ v₂ _ hEq
    funext i
    have h1 := congrFun hEq (τ.symm i)
    simpa using τ.symm.injective h1
  · intro w hw
    rw [mem_admissibleAllVoteProfiles_iff] at hw
    refine ⟨fun i => τ (w (τ.symm i)), ?_, ?_⟩
    · rw [mem_admissibleAllVoteProfiles_iff]
      intro i hi
      exact hw (τ.symm i) (τ.injective (by simpa using hi))
    · ext i; simp
  · intro v _
    have hconj := banishProb_conj τ (fun i => τ.symm (v (τ i))) j
    have hprof : (fun i => τ (τ.symm (v (τ (τ.symm i))))) = v := by ext i; simp
    rw [hprof] at hconj
    exact hconj

/-- **Observation 1(i) (`obs:main`, random voting marginal)**: For every $n \ge 2$, uniform
random voting across all $(n - 1)^n$ admissible profiles gives every player $j \in \mathrm{Fin}\,n$
marginal banishment probability $1 / n$.

Source correspondence: Observation 1(i) (`obs:main`, lines 266–267). -/
theorem randomVotingBanishProb_eq_inv {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    randomVotingBanishProb n j = 1 / (n : ℚ) := by
  have : NeZero n := ⟨by omega⟩
  have hconst : ∀ k : Fin n, randomVotingBanishProb n k = randomVotingBanishProb n j := fun k => by
    simpa [Equiv.swap_apply_left] using
      randomVotingBanishProb_perm_invariant (Equiv.swap j k) j
  have hcard_pos : 0 < (admissibleAllVoteProfiles n).card := by
    rw [card_admissibleAllVoteProfiles]
    exact pow_pos (by omega) n
  have hcard_ne : ((admissibleAllVoteProfiles n).card : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt hcard_pos)
  have hsum : ∑ k : Fin n, randomVotingBanishProb n k = 1 := by
    simp only [randomVotingBanishProb_apply]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner :
        ∑ v ∈ admissibleAllVoteProfiles n, ∑ k : Fin n, banishProb v k =
          ((admissibleAllVoteProfiles n).card : ℚ) := by
      rw [Finset.sum_congr rfl (fun v _ => sum_banishProb_univ v), Finset.sum_const, nsmul_eq_mul,
        mul_one]
    rw [hinner, one_div_mul_cancel hcard_ne]
  have hsum_const :
      ∑ k : Fin n, randomVotingBanishProb n k = (n : ℚ) * randomVotingBanishProb n j := by
    rw [Finset.sum_congr rfl (fun k _ => hconst k), Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact eq_div_of_mul_eq hn_ne (by linarith)

/-- **Observation 1(i) (`obs:main`, equivalence with Vote-Left)**: For every $n \ge 2$ and every
player $j \in \mathrm{Fin}\,n$, full compliance with Vote-Left yields the exact same marginal
banishment probability $1 / n$ as uniform random voting.

Source correspondence: Observation 1(i) (`obs:main`, lines 266–267). -/
theorem banishProb_voteLeftProfile_eq_randomVoting {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    banishProb (voteLeftProfile n) j = randomVotingBanishProb n j := by
  have : NeZero n := ⟨by omega⟩
  rw [banishProb_voteLeftProfile j, randomVotingBanishProb_eq_inv hn j]

/-! ## Section 2.1: Proposition 1 (Migdał Recurrence, Adapted) -/

/-- **Proposition 1 (`prop:migdal`, Equation `eq:migdal`)**: The Traitor win probability $w(n, m)$
under mutual random play (or full Vote-Left compliance) from state $(n, m)$ using the parity win
condition ($n \le 2m$):
$$
w(n, m) = \begin{cases}
  0 & \text{if } m = 0, \\
  1 & \text{if } m > 0 \text{ and } n \le 2m, \\
  \dfrac{n - m}{n} w(n - 2, m) + \dfrac{m}{n} w(n - 2, m - 1) & \text{if } n > 2m.
\end{cases}
$$

Source correspondence: Proposition 1 (`prop:migdal`, Equation `eq:migdal`, lines 215–225). -/
def migdalWinProb : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) then
      1
    else
      ((n - (m + 1) : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) (m + 1) +
        (((m + 1 : ℕ) : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) m
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem migdalWinProb_zero_right (n : ℕ) : migdalWinProb n 0 = 0 := by
  unfold migdalWinProb; rfl

theorem migdalWinProb_of_le_two_mul {n m : ℕ} (hm : m ≠ 0) (hle : n ≤ 2 * m) :
    migdalWinProb n m = 1 := by
  cases m with
  | zero => contradiction
  | succ m => unfold migdalWinProb; simp [hle]

/-- **Proposition 1 (`prop:migdal`, interior recurrence `eq:migdal`)**: For every state $(n, m)$
with $n > 2m$, $w(n, m) = \frac{n - m}{n} w(n - 2, m) + \frac{m}{n} w(n - 2, m - 1)$.

Source correspondence: Proposition 1 (`prop:migdal`, Equation `eq:migdal`, lines 215–225). -/
theorem migdalWinProb_of_two_mul_lt {n m : ℕ} (hlt : 2 * m < n) :
    migdalWinProb n m =
      ((n - m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) m +
        ((m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) (m - 1) := by
  cases m with
  | zero => simp
  | succ m =>
    have hnotle : ¬ n ≤ 2 * (m + 1) := by omega
    conv_lhs => unfold migdalWinProb
    simp [hnotle]

/-- Full piecewise characterization of `migdalWinProb` matching Equation (1) (`eq:migdal`).

Source correspondence: Proposition 1 (`prop:migdal`, Equation `eq:migdal`, lines 218–224). -/
theorem migdalWinProb_eq_piecewise (n m : ℕ) :
    migdalWinProb n m =
      if m = 0 then 0
      else if n ≤ 2 * m then 1
      else ((n - m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) m +
        ((m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) (m - 1) := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_cases hle : n ≤ 2 * m
    · simp [hm, hle, migdalWinProb_of_le_two_mul hm hle]
    · simp [hm, hle, migdalWinProb_of_two_mul_lt (Nat.lt_of_not_ge hle)]

/-! ### Proof of Proposition 1 from Two-Phase Day/Night Markov Transition -/

/-- Post-day continuation value (Figure 3 and Figure 4): after banishing one player in the day
phase to reach $(n_1, m_1)$, returns $0$ if $m_1 = 0$, $1$ if $m_1 > 0$ and $n_1 \le 2m_1$, and
$w(n_1 - 1, m_1)$ otherwise.

Source correspondence: Proof of Proposition 1 (`prop:migdal`, lines 227–243), Figure 3
(`fig:migdal_recursion`), and Figure 4 (`fig:simulation`). -/
def postDayContinuationValue (w : ℕ → ℕ → ℚ) (n₁ m₁ : ℕ) : ℚ :=
  if m₁ = 0 then 0 else if n₁ ≤ 2 * m₁ then 1 else w (n₁ - 1) m₁

@[simp]
theorem postDayContinuationValue_apply (w : ℕ → ℕ → ℚ) (n₁ m₁ : ℕ) :
    postDayContinuationValue w n₁ m₁ =
      if m₁ = 0 then 0 else if n₁ ≤ 2 * m₁ then 1 else w (n₁ - 1) m₁ := by
  rfl

theorem postDayContinuationValue_banish_faithful {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    postDayContinuationValue migdalWinProb (n - 1) m = migdalWinProb (n - 2) m := by
  unfold postDayContinuationValue
  simp only [hm, ↓reduceIte]
  by_cases hle : n - 1 ≤ 2 * m
  · simp [hle, migdalWinProb_of_le_two_mul hm (by omega : n - 2 ≤ 2 * m)]
  · have heq : n - 1 - 1 = n - 2 := by omega
    simp [hle, heq]

theorem postDayContinuationValue_banish_traitor {n m : ℕ} (hlt : 2 * m < n) :
    postDayContinuationValue migdalWinProb (n - 1) (m - 1) = migdalWinProb (n - 2) (m - 1) := by
  unfold postDayContinuationValue
  by_cases hm1 : m - 1 = 0
  · simp [hm1]
  · have hnotle : ¬ (n - 1 ≤ 2 * (m - 1)) := by omega
    have heq : n - 1 - 1 = n - 2 := by omega
    simp [hm1, hnotle, heq]

/-- **Derivation of Proposition 1 (`prop:migdal`) from the two-phase day/night Markov chain**:
taking the expectation over uniform day-phase banishment followed by night murder yields
`migdalWinProb n m`.

Source correspondence: Proposition 1 and Proof (`prop:migdal`, lines 215–243). -/
theorem migdalWinProb_eq_day_night_expectation {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    ((n - m : ℚ) / (n : ℚ)) * postDayContinuationValue migdalWinProb (n - 1) m +
      ((m : ℚ) / (n : ℚ)) * postDayContinuationValue migdalWinProb (n - 1) (m - 1) =
    migdalWinProb n m := by
  rw [postDayContinuationValue_banish_faithful hm hlt,
    postDayContinuationValue_banish_traitor hlt, ← migdalWinProb_of_two_mul_lt hlt]

/-- Coupling the Vote-Left day-phase banishment probabilities (`subsetBanishProb`) with
`postDayContinuationValue` reproduces `migdalWinProb n m` for every interior configuration.

Source correspondence: Observation 1(i) (`obs:main`) and Proposition 1 (`prop:migdal`). -/
theorem migdalWinProb_eq_voteLeft_day_night_expectation {n m : ℕ} [NeZero n] (hm : m ≠ 0)
    (hlt : 2 * m < n) (cfg : TraitorsGameConfig n m) :
    subsetBanishProb (voteLeftProfile n) cfg.faithful *
        postDayContinuationValue migdalWinProb (n - 1) m +
      subsetBanishProb (voteLeftProfile n) cfg.traitors *
        postDayContinuationValue migdalWinProb (n - 1) (m - 1) =
      migdalWinProb n m := by
  rw [subsetBanishProb_voteLeftProfile_faithful cfg,
    subsetBanishProb_voteLeftProfile_traitors cfg, Nat.cast_sub (by omega)]
  exact migdalWinProb_eq_day_night_expectation hm hlt

/-! ### Probability Bounds and Positivity of $w(n, m)$ -/

/-- For every state $(n, m)$, the Migdał Traitor win probability satisfies $0 \le w(n, m) \le 1$. -/
theorem migdalWinProb_bounds (n : ℕ) :
    ∀ m : ℕ, 0 ≤ migdalWinProb n m ∧ migdalWinProb n m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hle : n ≤ 2 * m
      · rw [migdalWinProb_of_le_two_mul hm hle]; exact ⟨by norm_num, by norm_num⟩
      · have hlt : 2 * m < n := Nat.lt_of_not_ge hle
        have h1 := ih (n - 2) (by omega) m
        have h2 := ih (n - 2) (by omega) (m - 1)
        rw [migdalWinProb_of_two_mul_lt hlt]
        have hnm : (0 : ℚ) ≤ (n - m : ℚ) / (n : ℚ) :=
          div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : m ≤ n))) (Nat.cast_nonneg n)
        have hmn : (0 : ℚ) ≤ (m : ℚ) / (n : ℚ) := by positivity
        have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hsum : (n - m : ℚ) / (n : ℚ) + (m : ℚ) / (n : ℚ) = 1 := by
          rw [← add_div, sub_add_cancel, div_self hn0]
        refine ⟨add_nonneg (mul_nonneg hnm h1.1) (mul_nonneg hmn h2.1), ?_⟩
        calc
          ((n - m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) m +
              ((m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) (m - 1)
            ≤ ((n - m : ℚ) / (n : ℚ)) * 1 + ((m : ℚ) / (n : ℚ)) * 1 := by
              gcongr; exacts [h1.2, h2.2]
          _ = 1 := by linarith

theorem migdalWinProb_nonneg (n m : ℕ) : 0 ≤ migdalWinProb n m :=
  (migdalWinProb_bounds n m).1

theorem migdalWinProb_le_one (n m : ℕ) : migdalWinProb n m ≤ 1 :=
  (migdalWinProb_bounds n m).2

/-- Whenever $m \ge 1$, the Traitor win probability under compliance is strictly positive. -/
theorem migdalWinProb_pos (n : ℕ) :
    ∀ {m : ℕ}, 0 < m → 0 < migdalWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    by_cases hle : n ≤ 2 * m
    · rw [migdalWinProb_of_le_two_mul (Nat.ne_of_gt hm) hle]; norm_num
    · have hlt : 2 * m < n := Nat.lt_of_not_ge hle
      rw [migdalWinProb_of_two_mul_lt hlt]
      have hpos1 : 0 < migdalWinProb (n - 2) m := ih (n - 2) (by omega) hm
      have hcoeff1 : (0 : ℚ) < (n - m : ℚ) / (n : ℚ) :=
        div_pos (sub_pos.mpr (by exact_mod_cast (by omega : m < n)))
          (by exact_mod_cast (by omega : 0 < n))
      have hnonneg2 : (0 : ℚ) ≤ ((m : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) (m - 1) :=
        mul_nonneg (by positivity) (migdalWinProb_nonneg (n - 2) (m - 1))
      linarith [mul_pos hcoeff1 hpos1]

/-- Whenever $n > 2m$, the Faithful team win probability $1 - w(n, m)$ under compliance is strictly
positive, i.e., $w(n, m) < 1$. -/
theorem migdalWinProb_lt_one (n : ℕ) :
    ∀ {m : ℕ}, 2 * m < n → migdalWinProb n m < 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hlt
    cases m with
    | zero => rw [migdalWinProb_zero_right]; norm_num
    | succ m =>
      rw [migdalWinProb_of_two_mul_lt hlt]
      simp only [Nat.add_sub_cancel]
      have hlt2 : migdalWinProb (n - 2) m < 1 := ih (n - 2) (by omega) (by omega)
      have hle1 : migdalWinProb (n - 2) (m + 1) ≤ 1 := migdalWinProb_le_one (n - 2) (m + 1)
      have hnm : (0 : ℚ) ≤ (n - ↑(m + 1) : ℚ) / (n : ℚ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : m + 1 ≤ n))) (Nat.cast_nonneg n)
      have hmn : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) / (n : ℚ) :=
        div_pos (by exact_mod_cast (by omega : 0 < m + 1)) (by exact_mod_cast (by omega : 0 < n))
      have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      have hsum : (n - ↑(m + 1) : ℚ) / (n : ℚ) + ((m + 1 : ℕ) : ℚ) / (n : ℚ) = 1 := by
        rw [← add_div, sub_add_cancel, div_self hn0]
      linarith [mul_le_mul_of_nonneg_left hle1 hnm, mul_lt_mul_of_pos_left hlt2 hmn]

/-- Closed-form formula for $m = 1$: for every $n \ge 3$,
$w(n, 1) = \frac{n - 1}{n} w(n - 2, 1)$, and $w(3, 1) = 2 / 3$, $w(4, 1) = 3 / 4$. -/
theorem migdalWinProb_one_right {n : ℕ} (hn : 2 < n) :
    migdalWinProb n 1 = ((n - 1 : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) 1 := by
  rw [migdalWinProb_of_two_mul_lt (by omega)]; simp

theorem migdalWinProb_3_1 : migdalWinProb 3 1 = 2 / 3 := by
  rw [migdalWinProb_one_right (by omega), migdalWinProb_of_le_two_mul (by omega) (by omega)]
  norm_num

theorem migdalWinProb_4_1 : migdalWinProb 4 1 = 3 / 4 := by
  rw [migdalWinProb_one_right (by omega), migdalWinProb_of_le_two_mul (by omega) (by omega)]
  norm_num

/-- Uniform upper bound $w(n, 1) \le 5 / 8$ for all $n \ge 5$ (so $1 - w(n, 1) \ge 3 / 8$). -/
theorem migdalWinProb_one_le_five_eighths :
    ∀ {n : ℕ}, 5 ≤ n → migdalWinProb n 1 ≤ 5 / 8 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases h5 : n = 5
    · subst h5; rw [migdalWinProb_one_right (by omega), migdalWinProb_3_1]; norm_num
    · by_cases h6 : n = 6
      · subst h6; rw [migdalWinProb_one_right (by omega), migdalWinProb_4_1]; norm_num
      · rw [migdalWinProb_one_right (by omega)]
        have ih_sub := ih (n - 2) (by omega) (by omega)
        have hcoeff_le : (n - 1 : ℚ) / (n : ℚ) ≤ 1 := by
          rw [div_le_iff₀ (by exact_mod_cast (by omega : 0 < n))]; linarith
        calc
          ((n - 1 : ℚ) / (n : ℚ)) * migdalWinProb (n - 2) 1
            ≤ 1 * (5 / 8) := mul_le_mul hcoeff_le ih_sub (migdalWinProb_nonneg _ _) zero_le_one
          _ = 5 / 8 := one_mul _

/-! ### Exact Televised Values Cited in Section 1 and Table 1 -/

/-- Exact rational values of $w(n, m)$ across the parameter sweep in Table 1 (`tab:paramsweep`),
culminating in $w(25, 3) = 2{,}110{,}959 / 3{,}380{,}195$ and $w(22, 4) = 311{,}471 / 360{,}448$
cited in Section 1 (lines 125–127).

Source correspondence: Section 1 (Introduction, lines 125–127) and Table 1 (`tab:paramsweep`). -/
theorem migdalWinProb_7_2 : migdalWinProb 7 2 = 27 / 35 := by norm_num [migdalWinProb]
theorem migdalWinProb_8_2 : migdalWinProb 8 2 = 27 / 32 := by norm_num [migdalWinProb]
theorem migdalWinProb_9_3 : migdalWinProb 9 3 = 31 / 35 := by norm_num [migdalWinProb]
theorem migdalWinProb_10_3 : migdalWinProb 10 3 = 149 / 160 := by norm_num [migdalWinProb]
theorem migdalWinProb_11_3 : migdalWinProb 11 3 = 193 / 231 := by norm_num [migdalWinProb]
theorem migdalWinProb_11_5 : migdalWinProb 11 5 = 685 / 693 := by norm_num [migdalWinProb]
theorem migdalWinProb_15_2 : migdalWinProb 15 2 = 3667 / 6435 := by norm_num [migdalWinProb]
theorem migdalWinProb_20_3 : migdalWinProb 20 3 = 254191 / 327680 := by norm_num [migdalWinProb]
theorem migdalWinProb_22_3 : migdalWinProb 22 3 = 33901 / 45056 := by norm_num [migdalWinProb]
theorem migdalWinProb_24_3 : migdalWinProb 24 3 = 766611 / 1048576 := by norm_num [migdalWinProb]
theorem migdalWinProb_25_3 : migdalWinProb 25 3 = 2110959 / 3380195 := by norm_num [migdalWinProb]
theorem migdalWinProb_22_4 : migdalWinProb 22 4 = 311471 / 360448 := by norm_num [migdalWinProb]
theorem migdalWinProb_25_4 : migdalWinProb 25 4 = 510015 / 676039 := by norm_num [migdalWinProb]

theorem migdalWinProb_25_3_approx :
    624 / 1000 < migdalWinProb 25 3 ∧ migdalWinProb 25 3 < 625 / 1000 := by
  rw [migdalWinProb_25_3]; norm_num

theorem migdalWinProb_22_4_approx :
    864 / 1000 < migdalWinProb 22 4 ∧ migdalWinProb 22 4 < 865 / 1000 := by
  rw [migdalWinProb_22_4]; norm_num

/-! ## Individual Compliance Winning Probabilities (Faithful and Traitor) -/

/-- Individual survival and winning probability `faithfulIndividualWinProb n m` of a specific
surviving Faithful player $i \in F$ under full compliance with $\sigma^*$ from state $(n, m)$.

Source correspondence: Definition 2 (`def:equil`, lines 281–298) and Proof of Lemma 1
(`lemma:faithful`, lines 312–320). -/
def faithfulIndividualWinProb : ℕ → ℕ → ℚ
  | _, 0 => 1
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) then
      0
    else
      let pBanishTraitor : ℚ :=
        if m = 0 then
          1 / (n : ℚ)
        else
          (((m + 1 : ℕ) : ℚ) / (n : ℚ)) *
            (((n - (m + 1) - 1 : ℕ) : ℚ) / ((n - (m + 1) : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) m
      let pBanishOtherFaithful : ℚ :=
        if n ≤ 2 * (m + 1) + 1 then
          0
        else
          (((n - (m + 1) - 1 : ℕ) : ℚ) / (n : ℚ)) *
            (((n - (m + 1) - 2 : ℕ) : ℚ) / ((n - (m + 1) - 1 : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) (m + 1)
      pBanishTraitor + pBanishOtherFaithful
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem faithfulIndividualWinProb_zero_right (n : ℕ) :
    faithfulIndividualWinProb n 0 = 1 := by
  unfold faithfulIndividualWinProb; rfl

theorem faithfulIndividualWinProb_of_le_two_mul {n m : ℕ} (hm : m ≠ 0) (hle : n ≤ 2 * m) :
    faithfulIndividualWinProb n m = 0 := by
  cases m with
  | zero => contradiction
  | succ m => unfold faithfulIndividualWinProb; simp [hle]

/-- Interior recurrence for `faithfulIndividualWinProb n m` when $m \ne 0$ and $n > 2m$. -/
theorem faithfulIndividualWinProb_of_two_mul_lt {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    faithfulIndividualWinProb n m =
      (if m = 1 then 1 / (n : ℚ)
      else
        ((m : ℚ) / (n : ℚ)) *
          (((n - m - 1 : ℕ) : ℚ) / ((n - m : ℕ) : ℚ)) *
          faithfulIndividualWinProb (n - 2) (m - 1)) +
      (if n ≤ 2 * m + 1 then 0
      else
        (((n - m - 1 : ℕ) : ℚ) / (n : ℚ)) *
          (((n - m - 2 : ℕ) : ℚ) / ((n - m - 1 : ℕ) : ℚ)) *
          faithfulIndividualWinProb (n - 2) m) := by
  cases m with
  | zero => contradiction
  | succ m =>
    have hnotle : ¬ n ≤ 2 * (m + 1) := by omega
    conv_lhs => unfold faithfulIndividualWinProb
    simp [hnotle]

/-- Recurrence for `faithfulIndividualWinProb n 1` when $n \ge 4$. -/
theorem faithfulIndividualWinProb_one_right {n : ℕ} (hn : 3 < n) :
    faithfulIndividualWinProb n 1 =
      1 / (n : ℚ) + (((n - 3 : ℕ) : ℚ) / (n : ℚ)) * faithfulIndividualWinProb (n - 2) 1 := by
  have h1 : ¬ n ≤ 2 := by omega
  have h2 : ¬ n ≤ 3 := by omega
  conv_lhs => unfold faithfulIndividualWinProb
  simp only [h1, h2, ↓reduceIte, Nat.zero_add]
  have hne : ((n - 1 - 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (by omega : n - 1 - 1 ≠ 0)
  have hsub2 : n - 1 - 2 = n - 3 := by omega
  congr 1
  rw [mul_comm (((n - 1 - 1 : ℕ) : ℚ) / (n : ℚ)), div_mul_div_cancel₀ hne, hsub2]

theorem faithfulIndividualWinProb_3_1 : faithfulIndividualWinProb 3 1 = 1 / 3 := by
  norm_num [faithfulIndividualWinProb]

theorem faithfulIndividualWinProb_4_1 : faithfulIndividualWinProb 4 1 = 1 / 4 := by
  rw [faithfulIndividualWinProb_one_right (by omega),
    faithfulIndividualWinProb_of_le_two_mul (by omega) (by omega)]
  norm_num

/-- For every state $(n, m)$, `0 ≤ faithfulIndividualWinProb n m`. -/
theorem faithfulIndividualWinProb_nonneg (n : ℕ) :
    ∀ m : ℕ, 0 ≤ faithfulIndividualWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      unfold faithfulIndividualWinProb
      by_cases hle : n ≤ 2 * (m + 1)
      · simp [hle]
      · simp only [hle, ↓reduceIte]
        have h1 := ih (n - 2) (by omega) m
        have h2 := ih (n - 2) (by omega) (m + 1)
        refine add_nonneg ?_ ?_ <;> split_ifs
        · positivity
        · exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) h1
        · rfl
        · exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) h2

/-- For every active state $(n, m)$ with $n > 2m$, a surviving Faithful player's individual
winning probability under compliance is strictly positive.

Source correspondence: Proof of Lemma 1 (`lemma:faithful`, lines 318–319). -/
theorem faithfulIndividualWinProb_pos (n : ℕ) :
    ∀ {m : ℕ}, 2 * m < n → 0 < faithfulIndividualWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hlt
    cases m with
    | zero => simp
    | succ m =>
      unfold faithfulIndividualWinProb
      have hnotle : ¬ n ≤ 2 * (m + 1) := by omega
      simp only [hnotle, ↓reduceIte]
      have h1 : 0 <
          if m = 0 then (1 : ℚ) / (n : ℚ)
          else (((m + 1 : ℕ) : ℚ) / (n : ℚ)) *
            (((n - (m + 1) - 1 : ℕ) : ℚ) / ((n - (m + 1) : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) m := by
        split_ifs with hm0
        · exact div_pos one_pos (by exact_mod_cast (by omega : 0 < n))
        · exact mul_pos (mul_pos (div_pos (by exact_mod_cast (by omega : 0 < m + 1))
              (by exact_mod_cast (by omega : 0 < n)))
            (div_pos (by exact_mod_cast (by omega : 0 < n - (m + 1) - 1))
              (by exact_mod_cast (by omega : 0 < n - (m + 1)))))
            (ih (n - 2) (by omega) (by omega))
      have h2 : 0 ≤
          if n ≤ 2 * (m + 1) + 1 then (0 : ℚ)
          else (((n - (m + 1) - 1 : ℕ) : ℚ) / (n : ℚ)) *
            (((n - (m + 1) - 2 : ℕ) : ℚ) / ((n - (m + 1) - 1 : ℕ) : ℚ)) *
            faithfulIndividualWinProb (n - 2) (m + 1) := by
        split_ifs
        · rfl
        · exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
            (faithfulIndividualWinProb_nonneg (n - 2) (m + 1))
      linarith

/-- Uniform lower bound `7 / 24 ≤ faithfulIndividualWinProb n 1` for every $n \ge 5$. -/
theorem faithfulIndividualWinProb_one_ge {n : ℕ} (hn : 5 ≤ n) :
    7 / 24 ≤ faithfulIndividualWinProb n 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h5 : n = 5
    · subst h5; rw [faithfulIndividualWinProb_one_right (by omega), faithfulIndividualWinProb_3_1]
      norm_num
    · by_cases h6 : n = 6
      · subst h6; rw [faithfulIndividualWinProb_one_right (by omega), faithfulIndividualWinProb_4_1]
        norm_num
      · have hih := ih (n - 2) (by omega) (by omega)
        rw [faithfulIndividualWinProb_one_right (by omega)]
        have hstep :
            1 / (n : ℚ) + (((n - 3 : ℕ) : ℚ) / (n : ℚ)) * (7 / 24) ≤
              1 / (n : ℚ) + (((n - 3 : ℕ) : ℚ) / (n : ℚ)) *
                faithfulIndividualWinProb (n - 2) 1 := by
          gcongr
        have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hsub : ((n - 3 : ℕ) : ℚ) = (n : ℚ) - 3 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        have hbase : 7 / 24 ≤ 1 / (n : ℚ) + (((n - 3 : ℕ) : ℚ) / (n : ℚ)) * (7 / 24) := by
          rw [hsub, ← sub_nonneg]
          have hident :
              1 / (n : ℚ) + (((n : ℚ) - 3) / (n : ℚ)) * (7 / 24) - 7 / 24 =
                3 / (24 * (n : ℚ)) := by
            field_simp; ring
          rw [hident]; positivity
        exact hbase.trans hstep

/-- Faithful compliance winning probability in the team-payoff model ($1 - w(n, m)$). -/
def faithfulComplianceWinProb (n m : ℕ) : ℚ :=
  1 - migdalWinProb n m

@[simp]
theorem faithfulComplianceWinProb_apply (n m : ℕ) :
    faithfulComplianceWinProb n m = 1 - migdalWinProb n m := by
  rfl

theorem faithfulComplianceWinProb_pos {n m : ℕ} (hlt : 2 * m < n) :
    0 < faithfulComplianceWinProb n m := by
  rw [faithfulComplianceWinProb_apply, sub_pos]
  exact migdalWinProb_lt_one n hlt

/-- Individual survival and winning probability `traitorIndividualWinProb n m` of a specific
surviving Traitor player $i \in T$ under full compliance with $\sigma^*$ from state $(n, m)$:
a Traitor wins precisely when the Traitor team reaches parity while $i$ has not been banished.

Source correspondence: Definition 2 (`def:equil`, lines 281–298) and Proof of Lemma 2
(`lemma:traitor`, lines 336–337). -/
def traitorIndividualWinProb : ℕ → ℕ → ℚ
  | _, 0 => 0
  | n, m + 1 =>
    if n ≤ 2 * (m + 1) then
      1
    else
      ((n - (m + 1) : ℚ) / (n : ℚ)) *
          (if n - 1 ≤ 2 * (m + 1) then 1 else traitorIndividualWinProb (n - 2) (m + 1)) +
        ((m : ℚ) / (n : ℚ)) * traitorIndividualWinProb (n - 2) m
termination_by n _ => n
decreasing_by
  all_goals omega

@[simp]
theorem traitorIndividualWinProb_zero_right (n : ℕ) :
    traitorIndividualWinProb n 0 = 0 := by
  unfold traitorIndividualWinProb; rfl

theorem traitorIndividualWinProb_of_le_two_mul {n m : ℕ} (hm : m ≠ 0) (hle : n ≤ 2 * m) :
    traitorIndividualWinProb n m = 1 := by
  cases m with
  | zero => contradiction
  | succ m => unfold traitorIndividualWinProb; simp [hle]

theorem traitorIndividualWinProb_of_two_mul_lt {n m : ℕ} (hm : m ≠ 0) (hlt : 2 * m < n) :
    traitorIndividualWinProb n m =
      ((n - m : ℚ) / (n : ℚ)) *
          (if n - 1 ≤ 2 * m then 1 else traitorIndividualWinProb (n - 2) m) +
        (((m - 1 : ℕ) : ℚ) / (n : ℚ)) * traitorIndividualWinProb (n - 2) (m - 1) := by
  cases m with
  | zero => contradiction
  | succ m =>
    have hnotle : ¬ n ≤ 2 * (m + 1) := by omega
    conv_lhs => unfold traitorIndividualWinProb
    simp [hnotle]

private theorem traitorIndividualWinProb_step_le {n m : ℕ} (hlt : 2 * (m + 1) < n)
    (h1 : 0 ≤ traitorIndividualWinProb (n - 2) (m + 1) ∧
      traitorIndividualWinProb (n - 2) (m + 1) ≤ 1)
    (h2 : 0 ≤ traitorIndividualWinProb (n - 2) m ∧
      traitorIndividualWinProb (n - 2) m ≤ 1) :
    0 ≤ traitorIndividualWinProb n (m + 1) ∧
      traitorIndividualWinProb n (m + 1) ≤ (n - 1 : ℚ) / (n : ℚ) := by
  rw [traitorIndividualWinProb_of_two_mul_lt (by omega) hlt]
  simp only [Nat.add_sub_cancel]
  have hA0 : 0 ≤ if n - 1 ≤ 2 * (m + 1) then (1 : ℚ)
      else traitorIndividualWinProb (n - 2) (m + 1) := by split_ifs <;> linarith [h1.1]
  have hA1 : (if n - 1 ≤ 2 * (m + 1) then (1 : ℚ)
      else traitorIndividualWinProb (n - 2) (m + 1)) ≤ 1 := by split_ifs <;> linarith [h1.2]
  have hnm : (0 : ℚ) ≤ (n - ↑(m + 1) : ℚ) / (n : ℚ) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : m + 1 ≤ n))) (Nat.cast_nonneg n)
  have hmn : (0 : ℚ) ≤ (m : ℚ) / (n : ℚ) := by positivity
  have hsum : (n - ↑(m + 1) : ℚ) / (n : ℚ) + (m : ℚ) / (n : ℚ) = (n - 1 : ℚ) / (n : ℚ) := by
    rw [← add_div]; push_cast; ring
  refine ⟨add_nonneg (mul_nonneg hnm hA0) (mul_nonneg hmn h2.1), ?_⟩
  linarith [mul_le_mul_of_nonneg_left hA1 hnm, mul_le_mul_of_nonneg_left h2.2 hmn]

/-- For every state $(n, m)$, `0 ≤ traitorIndividualWinProb n m ≤ 1`. -/
theorem traitorIndividualWinProb_bounds (n : ℕ) :
    ∀ m : ℕ, 0 ≤ traitorIndividualWinProb n m ∧ traitorIndividualWinProb n m ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m
    cases m with
    | zero => simp
    | succ m =>
      by_cases hle : n ≤ 2 * (m + 1)
      · rw [traitorIndividualWinProb_of_le_two_mul (by omega) hle]
        exact ⟨by norm_num, by norm_num⟩
      · have hstep := traitorIndividualWinProb_step_le (Nat.lt_of_not_ge hle)
          (ih (n - 2) (by omega) (m + 1)) (ih (n - 2) (by omega) m)
        have hlt1 : (n - 1 : ℚ) / (n : ℚ) ≤ 1 := by
          rw [div_le_one (by exact_mod_cast (by omega : 0 < n))]; linarith
        exact ⟨hstep.1, hstep.2.trans hlt1⟩

theorem traitorIndividualWinProb_nonneg (n m : ℕ) : 0 ≤ traitorIndividualWinProb n m :=
  (traitorIndividualWinProb_bounds n m).1

theorem traitorIndividualWinProb_le_one (n m : ℕ) : traitorIndividualWinProb n m ≤ 1 :=
  (traitorIndividualWinProb_bounds n m).2

/-- Whenever $m > 0$, a surviving Traitor player's individual winning probability under
compliance is strictly positive. -/
theorem traitorIndividualWinProb_pos (n : ℕ) :
    ∀ {m : ℕ}, 0 < m → 0 < traitorIndividualWinProb n m := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    cases m with
    | zero => omega
    | succ m =>
      by_cases hle : n ≤ 2 * (m + 1)
      · rw [traitorIndividualWinProb_of_le_two_mul (by omega) hle]; norm_num
      · rw [traitorIndividualWinProb_of_two_mul_lt (by omega) (Nat.lt_of_not_ge hle)]
        simp only [Nat.add_sub_cancel]
        have hpos_coeff : (0 : ℚ) < (n - ↑(m + 1) : ℚ) / (n : ℚ) :=
          div_pos (sub_pos.mpr (by exact_mod_cast (by omega : m + 1 < n)))
            (by exact_mod_cast (by omega : 0 < n))
        have hpos_val : 0 <
            if n - 1 ≤ 2 * (m + 1) then (1 : ℚ)
            else traitorIndividualWinProb (n - 2) (m + 1) := by
          split_ifs
          · norm_num
          · exact ih (n - 2) (by omega) (Nat.succ_pos m)
        have hnonneg2 : (0 : ℚ) ≤ ((m : ℚ) / (n : ℚ)) * traitorIndividualWinProb (n - 2) m :=
          mul_nonneg (by positivity) (traitorIndividualWinProb_nonneg (n - 2) m)
        linarith [mul_pos hpos_coeff hpos_val]

/-- Whenever $n > 2m$, a surviving Traitor player's individual winning probability under
compliance is strictly less than $1$. -/
theorem traitorIndividualWinProb_lt_one {n m : ℕ} (hlt : 2 * m < n) :
    traitorIndividualWinProb n m < 1 := by
  cases m with
  | zero => simp
  | succ m =>
    have hstep := traitorIndividualWinProb_step_le hlt
      (traitorIndividualWinProb_bounds (n - 2) (m + 1))
      (traitorIndividualWinProb_bounds (n - 2) m)
    have hlt1 : (n - 1 : ℚ) / (n : ℚ) < 1 := by
      rw [div_lt_one (by exact_mod_cast (by omega : 0 < n))]; linarith
    exact hstep.2.trans_lt hlt1

end Papers.arxiv_2605_10233

end
