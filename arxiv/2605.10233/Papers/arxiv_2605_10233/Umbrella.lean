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
public import Papers.arxiv_2605_10233.Migdal
public import Papers.arxiv_2605_10233.EquilibriumGame
public import Papers.arxiv_2605_10233.Equilibrium
public import Papers.arxiv_2605_10233.Collusion
public import Papers.arxiv_2605_10233.Recurrences
public import Papers.arxiv_2605_10233.TimingAndNumerical

/-!
# The Vote-Left Equilibrium: A Deterministic Coordination Strategy for the Faithful in The Traitors

Lean 4 formalization of Vince Knight, *"The Vote-Left Equilibrium: A Deterministic Coordination
Strategy for the Faithful in The Traitors"* (`arXiv:2605.10233v1`), verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* `Papers.«arxiv-2605.10233».Defs`: Section 2 (`sec:model`) — the Traitors Game $\mathrm{TG}(n, m)$
  state space and configurations, Assumption 1 (individual winning-probability maximization),
  Remark 1 (`rem:boundary`, parity vs. strict-majority win condition), Definition 1 (cyclic voting
  protocols and the Vote-Left protocol $L(i) = (i + 1) \bmod n$), and Observation 1 (`obs:main`,
  uniform $1/n$ banishment probability under compliance and public identifiability of deviations).
* `Papers.«arxiv-2605.10233».Migdal`: Section 2 (`obs:main`) and Section 2.1 (`prop:migdal`) —
  conjugation invariance of uniform random voting (`randomVotingBanishProb_eq_inv`), Proposition 1
  (`prop:migdal`, adapted Migdał recurrence $w(n, m)$, Markov transition derivation, bounds, and
  exact Table 1 / Section 1 values), and individual compliance winning probabilities.
* `Papers.«arxiv-2605.10233».EquilibriumGame`: Section 3.1–3.2 (`def:equil`, `fig:simulation`) —
  public state transitions (`PublicState`, `smallestDeviator`, `nextPublicState`), punishment
  voting profiles (`admissiblePunishProfile`, `tiedWinners_of_faithful_majority_punish`),
  admissible actions (`PlayerAction`), and mechanistic round-1-to-round-2 payoffs under deferred
  next-day punishment and Figure 4 immediate same-day punishment.
* `Papers.«arxiv-2605.10233».Equilibrium`: Section 3.2 (`sec:equilibrium`) — exact mechanistic
  payoff evaluations, Lemma 1 (`lemma:faithful`, immediate-punishment IC for all $n > 2m$, the
  $(3, 1)$ and $(4, 1)$ deferred-punishment counterexamples, and repair for $n > 2m + 2$), Lemma 2
  (`lemma:traitor`, Traitor IC for $n > 2m + 2$), and Theorem 1 (`thm:pbe`, BNE via
  `GameTheory.IsNashEquilibriumOn` and sequential rationality in `.punish j`).
* `Papers.«arxiv-2605.10233».Collusion`: Section 4 and Section 4.1 (`sec:collusion-banishment`) —
  late-game phase $n \le 2m + 2$ and breakdown of punishment credibility, optimal late-game
  strategy $\sigma^\dagger$, random voting with collusion $\sigma^\ddagger$, and Lemma 3
  (`lemma:collusion`, Equation `eq:coll_banish` for $p_F^\ddagger(n, m)$ over $\Omega(n, m)$ with
  $|\Omega(n, m)| = (n - 1)^{n - m}$).
* `Papers.«arxiv-2605.10233».Recurrences`: Section 4.2 (`sec:recurrences`) — Proposition 2
  (`prop:rvc`, recurrence for $w_\ddagger(n, m)$) and Proposition 3 (`prop:vlopt`, recurrence for
  $w_\dagger(n, m)$, combinatorial proof of late-game Faithful banishment under Vote-Left collusion,
  bounds, dominance $w(n, m) \le w_\dagger(n, m)$, and exact Equation (4) values).
* `Papers.«arxiv-2605.10233».TimingAndNumerical`: Section 5 (`sec:sim`), Section 6
  (`sec:discussion`), and Section 7 — combinatorial derivation of uniform-target single-Traitor
  late-game banishment (`uniformTargetSingleTraitorDayBanishProb_eq`), `vlOptUniformTargetWinProb`
  reproducing all 13 rows of Table 1 (`tab:paramsweep`), the hierarchy
  $w(n, m) \le w_{\dagger,\mathrm{unif}}(n, m) \le w_\dagger(n, m)$, the 6–11 percentage-point
  late-game Traitor gain across televised configurations, and Section 6 recruitment thresholds.
-/

public section

namespace Papers.arxiv_2605_10233

end Papers.arxiv_2605_10233

end
