# Formalization of *How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard* (`arXiv:2610.14076v1`)

## Source & Attribution

- **Title**: *How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard*
- **Author(s)**: Pragyaan Gaur
- **Copyright**: Copyright © 2026 Pragyaan Gaur (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.14076 (`arXiv:2610.14076v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This directory contains a Lean 4 formalization of the analytical theorems and propositions in Pragyaan Gaur, *How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard* (`arXiv:2610.14076v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2610_14076`.

### Formalized Results

1. **Uno Rules & 108-Card Deck (`Papers/arxiv_2610_14076/Rules.lean`)**:
   - Exact model of the 108-card Uno deck (`standardDeck`): four colours (`Red`, `Yellow`, `Green`, `Blue`), each with one `0`, two each of `1`–`9`, two each of `Skip`, `Reverse`, and `Draw Two`, plus four `Wild` and four `Wild Draw Four` cards (`standardDeck_card`, `standardDeck_count_drawTwo`, `standardDeck_count_wildDrawFour`, `standardDeck_count_reverse`, `standardDeck_count_turnReturningTwoPlayer`, `standardDeck_count_skipOrDrawTwo`).
   - Exact single-turn and multi-turn transition relations (`TurnStep`, `MultiStep`, `ValidRound`) incorporating colour/rank matching, the `N = 2` Reverse-acts-as-Skip rule, Draw Two / Wild Draw Four penalties, the official Wild Draw Four colour-absence restriction, voluntary vs. forced draw, and stock reshuffling.

2. **Shortest Rounds (`Papers/arxiv_2610_14076/ShortestRound.lean`)**:
   - **Proposition 1**:
     - `twoPlayer_min_turns`: every finished round with `N = 2` and initial hand size `M` takes at least `M` turns.
     - `threeOrMore_min_turns`: every finished round with `N ≥ 3` and initial hand size `M` takes at least `2M - 1` turns.
     - `twoPlayer_min_turns_attained`: on the 108-card deck (`N = 2`), the `M`-turn bound is attained for every `M ≤ 25` via a 24-card chain of turn-returning action cards plus one matching card.
     - `threeOrMore_min_turns_attained`: on the 108-card deck (`N ≥ 3`, `M ≤ 5`, `N * M + 1 ≤ 108`), the `(2M - 1)`-turn bound is attained via Reverse exchanges between the winner and the preceding neighbour.
   - **Remark 2**: `threePlayer_skip_relay_attained` (`N = 3`, `M ≤ 9`) and `fourPlayer_skip_drawTwo_relay_attained` (`N = 4`, `M ≤ 9`) formalize the additional relay constructions on the 108-card deck.

3. **Unbounded Round Length (`Papers/arxiv_2610_14076/LongestRound.lean`)**:
   - **Section 4**: `official_round_length_unbounded` proves that under the official rules (permitting voluntary draw and discard-pile reshuffling), for every `K : ℕ` there exists a legal trajectory lasting at least `K` turns without terminating.

4. **The Infinite-Deck Counting Law & Wild Draw Four Hoard (`Papers/arxiv_2610_14076/CountingLaw.lean`)**:
   - Construction of `infiniteDeckMeasure : MeasureTheory.Measure Card` as a probability measure (`IsProbabilityMeasure infiniteDeckMeasure`) with `p_{D2} = 8/108` and `p_{D4} = 4/108`, together with a stopped i.i.d. card-count expectation identity (`wald_stopped_count_expectation`).
   - **Theorem 3**: `counting_law_penalty` and `counting_law_turns` prove that when every turn is a play, every held card is played, and drawn cards are i.i.d. from the infinite deck independently of pre-stopping indicators, the expected penalty cards drawn equal `(8 / 19) * N * M` and the expected round length equals `(27 / 19) * N * M`.
   - **Proposition 4**: `wildDrawFour_hoard_penalty`, `wildDrawFour_hoard_played`, and `wildDrawFour_hoard_size` prove that under the official Wild Draw Four restriction before hands run out of coloured cards, each player receives `(4 / 23) * M` penalty cards, plays `(26 / 23) * M` cards, and retains a hoard of `(1 / 23) * M` Wild Draw Fours in expectation.

5. **Endgame Limits & Strategy Space (`Papers/arxiv_2610_14076/Endgame.lean`)**:
   - **Equation (1) (`\eqref{eq:limit}`)**: `round_length_limit_formula` proves `T / (N * M) → 26 / 23 + E / (23 * N)` as `M → ∞`.
   - **Proposition 5**: `even_players_endgame_exact_turns`, `even_players_endgame_rate`, and `even_players_total_limit` prove that in the pure-hoard endgame for even `N = 2k ≥ 2`, the round ends in exact turn count `(h - 1) * (N / 2) + 1`, giving `E = N / 2` and `T / (N * M) → 53 / 46`, and `even_players_loser_average_cards` establishes the average loser hand size `(5 * N) / (46 * (N - 1)) * M` (`(5 / 23) * M` when `N = 2`).
   - **Section 6**: `StrategyProfile` and `strategyProfile_card` define the five-parameter strategy family and prove `Fintype.card StrategyProfile = 48`.

### Empirical Figures & Computational Experiments

The empirical Monte Carlo plots (`Figures 1–3`), IDA*/BFS shortest-round search counts (`Tables 1–2`), numerical simulations for odd-`N` endgame constants (`Table 3`), and linear-programming payoff-matrix evaluations (`Section 6`) are computational experiments rather than analytical theorems.
