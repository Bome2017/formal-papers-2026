# The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The Traitors

- **Author**: Vince Knight (`main.tex`: Vincent Knight)
- **Source**: `arXiv:2605.10233v1` (https://arxiv.org/abs/2605.10233)
- **Lean 4 Umbrella**: `Papers.arxiv_2605_10233` (`Papers/arxiv-2605.10233.lean`)

## Scope

This directory formalizes the mathematical model, definitions, observations, lemmas, propositions,
theorem, and closed-form recurrences of `arXiv:2605.10233v1` in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Empirical television win-rate data (Section 1
Figure 1), Monte Carlo simulation columns (`RV`, `RV+C`, `VL+Opt` in Section 5 / Table 1), and
simulation-based win-rate ratios (~3x for $m = 3$, $> 40\times$ for $m = 4$) are empirical or
simulation artifacts; all closed-form recurrences (Propositions 1–3) and exact rational values in
Section 1 (`migdalWinProb 25 3 = 2110959 / 3380195`, truncating to `0.624` in Section 1 prose and
rounding to `0.625` in Table 1; `migdalWinProb 22 4 = 311471 / 360448`) and Table 1
(`tab:paramsweep`) columns $w$ and $w_\dagger$ (both literal Equation 4 and uniform-target
$w_{\dagger,\mathrm{unif}}$ across all 13 rows, alongside exact `rvcWinProb 3 1 = 2 / 3` for
$w_\ddagger$ rather than brute-forcing up to $10^8$ profiles in `admissibleFaithfulProfiles`) are
formalized and verified by exact rational computation. Two minor discrepancies between literal
text and Figure 4 / Table 1 are documented with formal counterexamples and repairs in `## Formalization Notes`.

## Module Map

| Module | Sections Covered | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2605.10233/Defs.lean` | Sections 1–2 (`sec:model`) | `GameState`, `TraitorsGameConfig`, Assumption 1 (`IsProfitableDeviation`, `HasNoProfitableDeviation`), Remark 1 (`rem:boundary`, `parity_iff_strictMajority_of_odd`, `parity_iff_strictMajority_or_tie`), day-phase plurality voting and uniform tie-breaking (`voteCount`, `maxVoteCount`, `tiedWinners`, `banishProb`, `subsetBanishProb`), Definition 1 (`IsCyclicVotingProtocol`, `voteLeftPerm`, `voteLeftProfile`), and Observation 1 (`obs:main`, uniform $1/n$ marginal `banishProb_voteLeftProfile` and deviation detection `deviatorSet`, `tiedWinners_unilateralDeviationProfile`). |
| `Papers/arxiv-2605.10233/Migdal.lean` | Section 2 (`obs:main`) & Section 2.1 (`prop:migdal`) | Uniform random voting marginal equivalence (`admissibleAllVoteProfiles`, `card_admissibleAllVoteProfiles`, `randomVotingBanishProb_eq_inv`, `banishProb_voteLeftProfile_eq_randomVoting`), Proposition 1 (`prop:migdal`, `migdalWinProb`, Markov derivation `migdalWinProb_eq_day_night_expectation` and `migdalWinProb_eq_voteLeft_day_night_expectation`, bounds $0 < w(n, m) < 1$, and exact Table 1 / Section 1 values), and individual compliance winning probabilities (`faithfulIndividualWinProb`, `faithfulComplianceWinProb`, `traitorIndividualWinProb`). |
| `Papers/arxiv-2605.10233/EquilibriumGame.lean` | Section 3.1–3.2 (`def:equil`, `fig:simulation`) | Public state transitions (`PublicState`, `smallestDeviator`, `nextPublicState`), punishment voting profiles (`unanimousPunishProfile`, `admissiblePunishProfile`, `tiedWinners_of_faithful_majority_punish`, `tiedWinners_admissiblePunishProfile_unilateralDeviation`), admissible player actions (`PlayerAction`, `actionVoteProfile`), and mechanistic round-1-to-round-2 payoffs under deferred next-day punishment (`round2Continuation`, `postDayBanishPayoff`, `nextDayVoteConfigPayoff`, `nextDayConfigPayoff`, `faithfulNextDayExpectedPayoff`) and Figure 4 immediate same-day punishment (`immediatePunishVoteConfigPayoff`, `immediatePunishConfigPayoff`, `faithfulImmediateExpectedPayoff`). |
| `Papers/arxiv-2605.10233/Equilibrium.lean` | Section 3.2 (`sec:equilibrium`) | Exact mechanistic payoff reductions (`nextDayConfigPayoff_traitor_comply`, `nextDayConfigPayoff_faithful_comply`, `nextDayConfigPayoff_traitor_deviate_of_mainGame`), Lemma 1 (`lemma:faithful`, `lemma1_faithful_incentive_compatibility`, deferred-punishment counterexamples `lemma1_counterexample_nextDayPunish_3_1`, `lemma1_counterexample_nextDayPunish_4_1`, and repair `lemma1_repaired_nextDayPunish_no_profitable_deviation`), Lemma 2 (`lemma:traitor`, `lemma2_traitor_incentive_compatibility`, `lemma2_traitor_lateGame_profitable_deviation`), and Theorem 1 (`thm:pbe`, `IsBayesianNashEquilibriumSigmaStar`, `theorem1_voteLeft_is_BNE` via `GameTheory.IsNashEquilibriumOn`, `punish_state_sequentially_rational`, `theorem1_immediatePunish_is_BNE`). |
| `Papers/arxiv-2605.10233/Collusion.lean` | Section 4 & Section 4.1 (`sec:collusion-banishment`) | Late-game phase $n \le 2m + 2$ (`isMainGamePhase`, `isLateGamePhase`, `lateGameThreshold_televised_range`, `lateGame_faithful_le_traitors`), breakdown of punishment credibility (`traitor_collusion_blocks_punishment_in_lateGame`), optimal late-game strategy $\sigma^\dagger$ (`sigmaDaggerDecision`), and Lemma 3 (`lemma:collusion`, `admissibleFaithfulProfiles`, `card_admissibleFaithfulProfiles`, `collusionVoteCount`, `voteCount_collusionFullProfile`, `collusionFaithfulBanishProb`, `lemma3_collusion_banishment_probability`). |
| `Papers/arxiv-2605.10233/Recurrences.lean` | Section 4.2 (`sec:recurrences`) | Proposition 2 (`prop:rvc`, `rvcWinProb`, `rvcWinProb_eq_piecewise`, `rvcWinProb_eq_day_night_expectation`, `rvcWinProb_bounds`, `rvcWinProb_pos`, `rvcWinProb_3_1`) and Proposition 3 (`prop:vlopt`, `vlOptWinProb`, `voteLeft_collusion_forces_faithful_banishment`, `vlOptWinProb_eq_piecewise`, `proposition3_late_game_absorption`, `vlOptWinProb_bounds`, `migdalWinProb_le_vlOptWinProb`, `prop3_vlOptWinProb_exact_values`). |
| `Papers/arxiv-2605.10233/TimingAndNumerical.lean` | Section 5 (`sec:sim`), Section 6 (`sec:discussion`), Section 7 | Combinatorial derivation of uniform-target single-Traitor late-game banishment (`uniformTargetSingleTraitorDayBanishProb_eq`), Table 1 recurrence (`vlOptUniformTargetWinProb`, `migdalWinProb_le_vlOptUniformTargetWinProb_and_le_vlOptWinProb`, `table1_vlOptUniformTargetWinProb_small_configs`, `table1_vlOptUniformTargetWinProb_televised_configs`, `table1_decimal_rounding_check`, `table1_uniformTarget_strictly_lt_prop3`), Section 7 gain (`televised_lateGame_traitor_gain_six_to_eleven_percent`), and Section 6 recruitment threshold (`postRecruitmentState`, `recruitment_preserves_BNE`, `late_recruitment_triggers_collusion`). |

## Fidelity Table

| Paper Item | Source Location | Lean Declaration | Module | Status | Axioms | Notes |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Assumption 1 (Individual maximisation) | `main.tex:183-185` | `IsProfitableDeviation`, `HasNoProfitableDeviation` | `Defs.lean` | Verified | Standard Lean axioms | Preferences over profiles ordered by individual winning probability |
| Remark 1 (`rem:boundary`) | `main.tex:187-194` | `parity_iff_strictMajority_of_odd`, `parity_iff_strictMajority_or_tie` | `Defs.lean` | Verified | Standard Lean axioms | Parity $2m \ge n$ vs. strict majority $m > n - m$ |
| Proposition 1 (`prop:migdal`, `eq:migdal`) | `main.tex:215-243` | `migdalWinProb`, `migdalWinProb_eq_piecewise`, `migdalWinProb_eq_day_night_expectation`, `migdalWinProb_25_3`, `migdalWinProb_22_4` | `Migdal.lean` | Verified | Standard Lean axioms | Includes televised values $w(25,3) = 2110959/3380195$ and $w(22,4) = 311471/360448$ |
| Definition 1 (Cyclic voting protocol / Vote-Left) | `main.tex:257-262` | `IsCyclicVotingProtocol`, `voteLeftPerm`, `isCyclicVotingProtocol_voteLeftPerm` | `Defs.lean` | Verified | Standard Lean axioms | Single-cycle derangement on `Fin n` |
| Observation 1 (`obs:main`) | `main.tex:264-271` | `voteCount_voteLeftProfile`, `banishProb_voteLeftProfile`, `randomVotingBanishProb_eq_inv`, `banishProb_voteLeftProfile_eq_randomVoting`, `deviatorSet_eq_empty_iff`, `deviatorSet_unilateralDeviationProfile`, `tiedWinners_unilateralDeviationProfile` | `Defs.lean`, `Migdal.lean` | Verified | Standard Lean axioms | (i) Conjugation-symmetry $1/n$ random-voting marginal equivalence and (ii) public identifiability of deviations |
| Definition 2 (`def:equil`, Vote-Left with Punishment $\sigma^*$) | `main.tex:281-298` | `PublicState`, `smallestDeviator`, `nextPublicState`, `unanimousPunishProfile`, `admissiblePunishProfile`, `round2Continuation`, `nextDayConfigPayoff`, `immediatePunishConfigPayoff` | `EquilibriumGame.lean` | Verified | Standard Lean axioms | Public state transition, smallest-index deviator selection, and mechanistic payoffs |
| Lemma 1 (`lemma:faithful`) | `main.tex:306-320` | `lemma1_faithful_incentive_compatibility`, `lemma1_counterexample_nextDayPunish_3_1`, `lemma1_counterexample_nextDayPunish_4_1`, `lemma1_repaired_nextDayPunish_no_profitable_deviation` | `Equilibrium.lean` | Verified | Standard Lean axioms | Immediate punishment and deferred next-day punishment for $n > 2m + 2$ (see `## Formalization Notes`) |
| Lemma 2 (`lemma:traitor`) | `main.tex:322-338` | `traitor_punishment_faithful_strict_majority`, `lemma2_traitor_incentive_compatibility`, `lemma2_traitor_lateGame_profitable_deviation` | `Equilibrium.lean` | Verified | Standard Lean axioms | Faithful strict majority $n - 2 - m > m$ outvotes Traitors when $n > 2m + 2$ |
| Theorem 1 (`thm:pbe`) | `main.tex:340-349` | `IsBayesianNashEquilibriumSigmaStar`, `theorem1_voteLeft_is_BNE`, `punish_state_sequentially_rational`, `theorem1_immediatePunish_is_BNE` | `Equilibrium.lean` | Verified | Standard Lean axioms | Uses `GameTheory.IsNashEquilibriumOn` (`PaperLib.Optimization.GameTheory.Basic`) and sequential rationality in `.punish j` |
| Lemma 3 (`lemma:collusion`, `eq:coll_banish`) | `main.tex:389-474` | `admissibleFaithfulProfiles`, `card_admissibleFaithfulProfiles`, `collusionVoteCount`, `collusionFaithfulBanishProb`, `lemma3_collusion_banishment_probability` | `Collusion.lean` | Verified | Standard Lean axioms | Exact expectation over $\Omega(n, m)$ with $|\Omega(n, m)| = (n - 1)^{n - m}$ |
| Proposition 2 (`prop:rvc`, `eq:rvc`) | `main.tex:485-509` | `rvcWinProb`, `rvcWinProb_eq_piecewise`, `rvcWinProb_eq_day_night_expectation`, `rvcWinProb_bounds`, `rvcWinProb_3_1` | `Recurrences.lean` | Verified | Standard Lean axioms | Recurrence for Traitor win probability under $\sigma^\ddagger$ |
| Proposition 3 (`prop:vlopt`, `eq:vlopt`) & Table 1 (`tab:paramsweep`) | `main.tex:511-536`, `tab_paramsweep.tex:1-20` | `vlOptWinProb`, `vlOptWinProb_eq_piecewise`, `voteLeft_collusion_forces_faithful_banishment`, `prop3_vlOptWinProb_exact_values`, `uniformTargetSingleTraitorDayBanishProb_eq`, `vlOptUniformTargetWinProb`, `table1_vlOptUniformTargetWinProb_small_configs`, `table1_vlOptUniformTargetWinProb_televised_configs`, `table1_decimal_rounding_check`, `table1_uniformTarget_strictly_lt_prop3` | `Recurrences.lean`, `TimingAndNumerical.lean` | Verified | Standard Lean axioms | Both Equation (4) and uniform-target Table 1 exact rational values formalized (see `## Formalization Notes`) |
| Section 7 Late-Game Gain (6–11 pp) | `main.tex:754-757` | `televised_lateGame_traitor_gain_six_to_eleven_percent` | `TimingAndNumerical.lean` | Verified | Standard Lean axioms | $0.06 \le w_{\dagger,\mathrm{unif}}(n,m) - w(n,m) \le 0.11$ across all 6 televised $(n, m)$ rows with $m \in \{3, 4\}$ |
| Section 6 Recruitment Threshold | `main.tex:698-712` | `postRecruitmentState`, `recruitment_preserves_BNE`, `late_recruitment_triggers_collusion` | `TimingAndNumerical.lean` | Verified | Standard Lean axioms | Post-recruitment compliance condition $n_t > 2(m_t + 1) + 2$ |

## Formalization Notes

This document records two minor mathematical discrepancies identified during the Lean 4
formalization of Vincent Knight, *"The Vote-Left Equilibrium: A Deterministic Coordination Strategy
for the Faithful in The Traitors"* (`arXiv:2605.10233v1`), together with their formal
counterexamples and adjusted formulations.

---

### 1. Section 3.2, Lemma 1 (`lemma:faithful`, `main.tex:306-320`): Deferred Next-Day Punishment at $(n, m) = (3, 1)$ and $(4, 1)$

- **Compiled claim and proof location**: Section 3.2, Lemma 1 (`lemma:faithful`, `main.tex:306-310`)
  states without a lower bound on $n$ that under $\sigma^*$, a Faithful player has no profitable
  deviation in any state. In the proof (`main.tex:312-320`), lines 315–317 write:
  *"The state transitions to $\mathtt{punish}(i)$, and in the next day phase all players vote for
  $i$, so $i$ is banished with probability $1$."*
- **Issue under deferred next-day punishment when $m = 1$ and $n \in \{3, 4\}$**:
  If punishment is deferred to the *next* day phase (rather than replacing the current day's
  banishment as in Figure 4, `fig:simulation`, `main.tex:554-557`), a Faithful player $i$ who
  unilaterally deviates in the current day phase by voting for $k \ne L(i)$ causes $k$ to receive
  $2$ votes while $L(i)$ receives $0$ votes and all other players receive $1$ vote
  (`tiedWinners_unilateralDeviationProfile`). Consequently, $k$ is banished in the *current* day
  phase. When $m = 1$ in an active state $(n, 1)$ ($n \ge 3$), player $i$ knows their own role is
  Faithful, so the target $k \ne i$ is the sole Traitor with prior probability $1 / (n - 1)$. If $k$
  is the sole Traitor, the game terminates immediately at the end of the current day phase in a
  Faithful victory ($m_1 = 0$) before the next day phase's punishment vote ever occurs.
  At $(n, m) = (3, 1)$ and $(n, m) = (4, 1)$ (both of which lie in the late-game complement
  $n \le 2m + 2 = 4$ of Theorem 1), this round-1 win probability $1 / (n - 1)$ ($1/2$ at $n = 3$,
  $1/3$ at $n = 4$) strictly exceeds the compliance winning probability $1 - w(n, 1) = 1/n$
  ($1/3$ at $n = 3$, $1/4$ at $n = 4$).
- **Formal counterexample and adjusted formulation**:
  - Counterexamples at $(3, 1)$ and $(4, 1)$ under deferred next-day punishment:
    `Papers.arxiv_2605_10233.lemma1_counterexample_nextDayPunish_3_1` and
    `Papers.arxiv_2605_10233.lemma1_counterexample_nextDayPunish_4_1` in
    `Papers/arxiv-2605.10233/Equilibrium.lean`.
  - Adjusted formulations:
    1. Under Figure 4's immediate same-day punishment (`main.tex:554-557`), any detected deviator
       $i$ is banished with probability $1$ in the current day phase for all active states
       $n > 2m$ (`Papers.arxiv_2605_10233.lemma1_faithful_incentive_compatibility`).
    2. Under deferred next-day punishment in Theorem 1's equilibrium region $n > 2m + 2$
       (which gives $n \ge 5$ when $m = 1$, where $1/(n - 1) \le 1/4 < 3/8 \le 1 - w(n, 1)$, and
       guarantees $m - 1 \ge 1$ when $m \ge 2$), no Faithful player has a profitable deviation
       (`Papers.arxiv_2605_10233.lemma1_repaired_nextDayPunish_no_profitable_deviation`).

---

### 2. Section 4.2, Proposition 3 (`prop:vlopt`, `main.tex:511-536`) vs. Section 5, Table 1 (`tab:paramsweep`, `tab_paramsweep.tex:5-18`): Single-Traitor Late-Game Target Selection

- **Compiled claim location**: Section 4.2, Proposition 3 (`prop:vlopt`, Equation `eq:vlopt`,
  `main.tex:516-525`) sets the late-game boundary condition $w_\dagger(n, m) = 1$ for all
  $n \le 2m + 2$ (with $m > 0$), and Table 1 (`tab:paramsweep`, `main.tex:647-661`,
  `tab_paramsweep.tex:5-18`) reports exact decimal values of $w_\dagger(n, m)$ (e.g.,
  $w_\dagger(7, 2) = 0.905$, $w_\dagger(8, 2) = 0.941$, $w_\dagger(9, 3) = 0.968$,
  $w_\dagger(15, 2) = 0.685$).
- **Note**:
  Evaluating Equation (4) (`eq:vlopt`) literally with $w_\dagger(3, 1) = w_\dagger(4, 1) = 1$ yields
  $w_\dagger(7, 2) = \frac{5}{7} \cdot 1 + \frac{2}{7} \cdot \frac{4}{5} = \frac{33}{35} \approx
  0.943$ and $w_\dagger(8, 2) = \frac{6}{8} \cdot 1 + \frac{2}{8} \cdot \frac{5}{6} =
  \frac{23}{24} \approx 0.958$ (`prop3_vlOptWinProb_exact_values`), rather than the Table 1 values
  $0.905$ ($19/21$) and $0.941$ ($271/288$).
  The reason is that when $m = 1$ in a late-game state $n \in \{3, 4\}$ ($2m < n \le 2m + 2$), there
  is only a single surviving Traitor $t$. If $t$ chooses an *off-protocol* Faithful target
  $T^* \in F \setminus \{L(t)\}$, then $T^*$ receives $2$ votes ($1$ from $L^{-1}(T^*) \in F$ and
  $1$ from $t$) and is banished with probability $1$, giving Equation (4)'s boundary value
  $w_\dagger(3, 1) = w_\dagger(4, 1) = 1$ (`voteLeft_collusion_forces_faithful_banishment`).
  However, in the uniform-target collusion implementation used to compute Table 1 and the Monte
  Carlo `VL+Opt` column, the Traitor coalition selects a Faithful target $T^* \in F$ *uniformly at
  random* among all $n - m$ Faithful players. When $m = 1$, this uniform draw selects $t$'s own
  prescribed Vote-Left target $T^* = L(t) \in F$ with probability $1 / (n - 1)$, resulting in
  unintentional compliance with Vote-Left (where every player receives $1$ vote and a Faithful is
  banished with probability $(n - 1)/n$), and selects $T^* \ne L(t)$ with probability
  $(n - 2)/(n - 1)$ (banishing $T^*$ with probability $1$). This yields the single-Traitor late-game
  win probability
  $$\frac{1}{n - 1} \cdot \frac{n - 1}{n} + \frac{n - 2}{n - 1} \cdot 1
    = 1 - \frac{1}{n(n - 1)},$$
  i.e., $w_{\dagger,\mathrm{unif}}(3, 1) = 5/6$ and $w_{\dagger,\mathrm{unif}}(4, 1) = 11/12$
  (`uniformTargetSingleTraitorLateWinProb_3`, `uniformTargetSingleTraitorLateWinProb_4`).
- **Formalization of both recurrences**:
  In `Papers/arxiv-2605.10233/Recurrences.lean` and `Papers/arxiv-2605.10233/TimingAndNumerical.lean`,
  we formalize both Equation (4) as stated (`vlOptWinProb` and `prop3_vlOptWinProb_exact_values`
  in `Recurrences.lean`) and the uniform-target late-game recurrence (`vlOptUniformTargetWinProb`
  in `TimingAndNumerical.lean`), proving that `vlOptUniformTargetWinProb` reproduces all 13 rows of
  Table 1 (`table1_vlOptUniformTargetWinProb_small_configs`,
  `table1_vlOptUniformTargetWinProb_televised_configs`, `table1_decimal_rounding_check`), exhibits
  the strict gap against Equation (4) on the 12 rows with $m < 5$
  (`table1_uniformTarget_strictly_lt_prop3`), and satisfies the global sandwich inequality
  $w(n, m) \le w_{\dagger,\mathrm{unif}}(n, m) \le w_\dagger(n, m)$
  (`migdalWinProb_le_vlOptUniformTargetWinProb_and_le_vlOptWinProb`).

## Source & Attribution

- **Title**: *The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The Traitors*
- **Author(s)**: Vince Knight
- **Copyright**: Copyright © 2026 Vince Knight (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10233 (`arXiv:2605.10233v1`); arXiv cs.GT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
