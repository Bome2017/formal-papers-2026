# Finite Invariant Sets with Bridging Points in Logistic IFS (`arXiv:2604.13124v2`)

A complete Lean 4 formalization of the mathematical results and derivations in *Finite Invariant Sets with Bridging Points in Logistic IFS* by Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita (`arXiv:2604.13124v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Finite Invariant Sets with Bridging Points in Logistic IFS*
- **Author(s)**: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, Yasumasa Sugita
- **Copyright**: Copyright © 2026 Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, Yasumasa Sugita (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.13124 (`arXiv:2604.13124v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations live inside `namespace Papers.arxiv_2604_13124` and are proved under standard Lean axioms without `sorry` or custom axioms. The formalization covers:

1. **Two-map IFS invariance, toss-and-catch dynamics, and bridging points (`main.tex`, Section I)**:
   - Set invariance $\Lambda = g(\Lambda) \cup h(\Lambda)$ (`IsTwoMapIFSInvariant`) and equivalence with a fixed point of the set-level Hutchinson operator (`isTwoMapIFSInvariant_iff_setHutchinsonOp`).
   - One-step transitions (`TwoMapStep`), positive-length reachability (`IsTwoMapStronglyConnected`), finite strongly connected invariant sets (`IsTossAndCatch`, `IsNPointTossAndCatch`), and bridging points $\Lambda \setminus (\Lambda_g \cup \Lambda_h)$ (`bridgingPoints`, `IsBridgingPoint`).
   - Derivatives, half-open branch identities on $[0, 1)$, nontrivial fixed points, minimal-period-$2$ orbits, and Cardano depressed-cubic root characterizations for the logistic family $L_\gamma(x) = \gamma x(1 - x)$ and tent family $T_\mu(x) = \mu \min(x, 1 - x)$.

2. **Logistic IFS (`main.tex`, Sections II–III; `SI.tex`, Sections I.A.1–I.A.2 and Section II)**:
   - **2-point toss-and-catch `(Cond. 2)`**: necessary and sufficient condition $\alpha = \beta / (\beta - 1)$ ($\beta \neq 1$) on $\{x_\alpha^*, x_\beta^*\}$ (`isNPointTossAndCatch_two_logistic_iff_logisticCondC2`), absence of bridging points (`bridgingPoints_logistic_twoPoint_eq_empty`), benchmark $(\alpha, \beta) = (3/2, 3)$ on $\{1/3, 2/3\}$, unique stationary distribution $(p, 1 - p)$, closed-form expected Lyapunov exponent $E[\lambda_p]$, and symmetric ($p = 1/2$) instability threshold $\alpha > (5 + \sqrt{5}) / 2$ for $\alpha > 2$.
   - **3-point periodic-only obstruction (`SI.tex`, Section II; `main.tex`, Section IV)**: proof that no 3-element set $\{x_\alpha^*, x_1, x_2\}$ formed by a nontrivial fixed point of $L_\alpha$ and a minimal-period-$2$ orbit $\{x_1, x_2\}$ of $L_\beta$ ($\alpha \neq \beta$) can be forward invariant under $L_\alpha$ or form a 3-point toss-and-catch set (`not_mapsTo_logistic_threePoint_fixed_periodTwo`, `not_isNPointTossAndCatch_three_logistic_fixed_periodTwo`).
   - **3-point toss-and-catch `(Cond. 3)`**: exact Cardano radical parameters `logisticAlphaC3` and `logisticBetaC3`, rational enclosures $\alpha \in (2.3247, 2.3248)$ and $\beta \in (3.0795, 3.0797)$, unique solvability of `(Cond. 3a)`–`(Cond. 3c)` for $\beta > 3$ (`logisticCondC3_iff_eq`), 3-point toss-and-catch realization (`isNPointTossAndCatch_three_logisticC3`), unique bridging point $\{1 / \alpha\}$ (`bridgingPoints_logisticThreePointSet`), unique stationary distribution, and strict negativity $E[\lambda_p] < 0$ for all $p \in [0, 1]$ (`twoMapLyapunov_logisticThreePoint_neg`).
   - **5-point toss-and-catch `(Cond. 5)`**: exact Cardano radical parameters `logisticAlphaC5` and `logisticBetaC5`, rational enclosures $\alpha \in (2.1914, 2.1915)$ and $\beta \in (3.3829, 3.3830)$, unique solvability of `(Cond. 5a)`–`(Cond. 5e)` for $\alpha \neq 0$, $\beta > 3$ (`logisticCondC5_iff_eq`), 5-point toss-and-catch realization (`isNPointTossAndCatch_five_logisticC5`), unique bridging point $\{1 / \beta\}$ (`bridgingPoints_logisticFivePointSet`), unique stationary distribution, and strict negativity $E[\lambda_p] < 0$ for all $p \in [0, 1]$ (`twoMapLyapunov_logisticFivePoint_neg`).

3. **Logistic-Tent IFS (`main.tex`, Section IV; `SI.tex`, Sections I.B.1–I.B.3)**:
   - Exact characterizations of 1-point `(Cond. 1': γ = 1 + μ)`, 2-point `(Cond. 2': γ = (1 + μ)/μ)`, and 3-point `(Cond. 3': γ = (1 + μ²)/μ)` toss-and-catch structures for $\mu > 1$, absence of bridging points in all three cases, nontrivial interior intersections of $L_{(1 + \mu^2)/\mu}$ and $T_\mu$ in $(0, 1)$ (`logisticTent_nontrivial_intersections`), benchmarks at $\mu = 1.4$, unique stationary distributions, exact expected Lyapunov exponents, instability thresholds $\mu > (1 + \sqrt{5}) / 2$ (1-point) and $\mu > 2$ (2-point) at $p = 1/2$, and sign change across $\mu \in (1.81, 1.82)$ (3-point, $p = 1/2$).

4. **One-Dimensional Greedy $\varepsilon$-Ball Attractor Covering (`main.tex`, Sections I, II, and IV; `SI.tex`, Section III and Fig. S1)**:
   - Formalization of the ascending-sort greedy $[x, x + 2\varepsilon]$ covering algorithm (`greedyEpsCoverLeftEndpoints`, `greedyEpsCoverSortedList`), dual-packing optimality (`greedyEpsCoverCount_eq_minClosedBallCoverCard`), exact $n$-point resolution under pairwise separation $> 2\varepsilon$ (`minClosedBallCoverCard_eq_card_of_pairwise_sep`), and concrete 3-point benchmarks.

*Note on empirical figures*: Numerical bifurcation diagrams and parameter-space heatmaps (`fig:bif_compare`, `fig: phase-diagram`, `fig:bif-lgs-tent`, `fig:phase-diagram-lt`) are simulation plots rather than theorem statements; the exact parameter curves and $\varepsilon$-ball cover optimality underlying them are formalized above.

## Module Structure

- `Papers/arxiv_2604_13124.lean` — Top-level umbrella import module.
- `Papers/arxiv_2604_13124/Defs.lean` — Two-map IFS invariance, reachability, toss-and-catch, bridging points, logistic/tent calculus & periodic orbits, and depressed-cubic lemmas.
- `Papers/arxiv_2604_13124/MarkovLyapunov.lean` — Finite-state Markov transition matrices, irreducibility, primitivity, stationary measure uniqueness, and expected Lyapunov exponents.
- `Papers/arxiv_2604_13124/AttractorCover.lean` — One-dimensional greedy $\varepsilon$-ball covering algorithm, optimality, and $n$-point stabilization.
- `Papers/arxiv_2604_13124/LogisticTwoThreePoint.lean` — Two-point logistic toss-and-catch `(Cond. 2)`, three-point periodic-only obstruction, and three-point logistic toss-and-catch `(Cond. 3)` with bridging point $\{1 / \alpha\}$.
- `Papers/arxiv_2604_13124/LogisticFivePoint.lean` — Five-point logistic toss-and-catch `(Cond. 5)` with bridging point $\{1 / \beta\}$.
- `Papers/arxiv_2604_13124/LogisticLyapunov.lean` — Stationary probability distributions and expected Lyapunov exponents for 2-, 3-, and 5-point logistic toss-and-catch.
- `Papers/arxiv_2604_13124/LogisticTentIFS.lean` — One-, two-, and three-point logistic-tent toss-and-catch `(Cond. 1')`–`(Cond. 3')`, nontrivial intersections, stationary distributions, and expected Lyapunov exponents.

## Formalization Notes

1. **Probability convention in 3-point and 5-point logistic Markov chains (`SI.tex` Sections I.A.1–I.A.2 vs. `main.tex` eqs. (1)/(3))**:
   In `main.tex` eqs. (1) and (3), the two-map logistic IFS selects $g = f_\alpha$ with probability $p$ and $h = f_\beta$ with probability $1 - p$. In `SI.tex` Sections I.A.1 and I.A.2, the displayed transition matrices $P$ and stationary vectors $\pi$ use the opposite $p \leftrightarrow 1 - p$ assignment (effectively assigning $1 - p$ to $g = f_\alpha$ and $p$ to $h = f_\beta$). In `Papers/arxiv_2604_13124/LogisticLyapunov.lean`, `twoMapTransitionMatrix_logisticThreePoint`, `logisticThreePointStationary`, `twoMapTransitionMatrix_logisticFivePoint`, and `logisticFivePointStationary` align with `main.tex` eqs. (1)/(3) ($p$ for $g = f_\alpha$, $1 - p$ for $h = f_\beta$), yielding:
   - 3-point logistic chain: transition matrix rows $(0, p, 1 - p)$, $(0, p, 1 - p)$, $(p, 1 - p, 0)$ and stationary distribution $\pi(p) = \frac{1}{2 - p}\bigl(p(1 - p),\, 1 - p(1 - p),\, 1 - p\bigr)$;
   - 5-point logistic chain: stationary distribution $\pi(p) = \frac{1}{3 - 2p}\bigl(p(1 - p),\, 1 - p,\, p,\, (1 - p)^2,\, 1 - p\bigr)$.
   Because $p \in [0, 1]$ is symmetric under $p \leftrightarrow 1 - p$, the global negativity results `twoMapLyapunov_logisticThreePoint_neg` and `twoMapLyapunov_logisticFivePoint_neg` ($E[\lambda_p] < 0$ for all $p \in [0, 1]$) hold equivalently under either convention.

2. **State-ordering convention for the 3-point logistic-tent Markov chain (`SI.tex` Section I.B.3)**:
   In `Papers/arxiv_2604_13124/LogisticTentIFS.lean`, `logisticTentThreePointTuple μ` orders the three states in ascending order $\bigl(\frac{\mu}{1 + \mu^2},\, 1 - \frac{1}{\gamma},\, \frac{\mu^2}{1 + \mu^2}\bigr)$, matching the point-set listing in `SI.tex` Section I.B.3, whereas the transition matrix $P$ displayed in `SI.tex` Section I.B.3 orders the rows and columns in reverse $\bigl(\frac{\mu^2}{1 + \mu^2},\, 1 - \frac{1}{\gamma},\, \frac{\mu}{1 + \mu^2}\bigr)$. Because the stationary distribution $\pi(p) = \frac{1}{2 - p}(1 - p,\, p,\, 1 - p)$ is palindromic, `logisticTentThreePointStationary p` is identical under both orderings.
