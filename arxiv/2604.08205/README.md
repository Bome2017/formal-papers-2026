# Competitive Transaction Admission in PCNs: Online Knapsack with Positive and Negative Items (`arXiv:2604.08205`)

Lean 4 (`v4.36.0`) formalization of all theoretical results (Sections 3–6: Algorithm 1, Theorems 1–4, and Lemmas 1–5) from Marcin Bienkowski, Julien Dallot, Dominik Danelski, Maciej Pacut, and Stefan Schmid, *Competitive Transaction Admission in PCNs: Online Knapsack with Positive and Negative Items* (`arXiv:2604.08205`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 8 (Evaluations) consists of empirical Lightning Network simulations and plots rather than formal theorems and is outside the scope of formalization. Three compiled statements require slight hypothesis or constant refinements (with compiling counterexamples and sharp repairs detailed in [Formalization Notes](#formalization-notes)): the divisibility condition for the exact ratio `m` in Theorem 1, the capacity threshold `B ≥ 4.1` (instead of `4.01`) in Theorem 2, and the single-phase upper bound `B · 2^(-q+2)` (instead of `B · 2^(-q+1)`) in Lemma 5.

## Source & Attribution

- **Title**: *Competitive Transaction Admission in PCNs: Online Knapsack with Positive and Negative Items*
- **Author(s)**: Marcin Bienkowski, Julien Dallot, Dominik Danelski, Maciej Pacut, Stefan Schmid
- **Copyright**: Copyright © 2026 Marcin Bienkowski, Julien Dallot, Dominik Danelski, Maciej Pacut, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.08205 (`arXiv:2604.08205`, v1)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache License 2.0 (`Apache-2.0`) (https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2604_08205/Model.lean` — Signed online knapsack model (`ValidItem`, `ValidSeq`, `ValidState`), offline feasibility and optimum (`ValidSchedule`, `optGain`), history-dependent deterministic online algorithms (`DetAlg`, `DetAlg.ofMemoryless`), randomized online algorithms against an oblivious adversary (`RandAlg := PMF (DetAlg B m)`, `RandAlg.expectedGain`), and maximization competitive ratio definitions (`IsCompetitiveFrom`, `IsCompetitive`).
- `Papers/arxiv_2604_08205/Greedy.lean` — Greedy online algorithm (`greedyAlg`), counterexample showing `greedyAlg 120 100` is `94`-competitive, exact `c ≥ m` lower bound under divisibility (`B = k · m`, `B ∈ ℕ`, `s₀ = 0`), and universal `Ω(m)` lower bound (`⌊2B - 1⌋₊ / ⌈2B / m⌉₊`, hence `≥ m / 3` for `B ≥ 2`).
- `Papers/arxiv_2604_08205/SeriesBound.lean` — Recurrence `expSeries` (`U₀ = 1`, `U_{n+1} = U_n · exp(1 / U_n)`), Lemma 1 (`lem_series_bound`), and analytic logarithm bounds for `B ≥ 4.1` and `B = 4.01`.
- `Papers/arxiv_2604_08205/ExpAlgorithm.lean` — Algorithm 1 (`expRule`, `expAlg`), counterexamples at `B = 4.01`, repaired Theorem 2 (`expRule_maintains_bounds`, `expRule_maintains_bounds_of_ge_4_1`), Lemma 2 (`lem_minimum_profit`), potential function (`optDist`, `expPotential`, `expPotential_step`), and Theorem 3 (`thm_det_logB`, `thm_det_logB_explicit`, `thm_det_logB_zero_init`).
- `Papers/arxiv_2604_08205/LowerBound.lean` — Hard phase distribution `π_n` (`lbQ`, `lbS`, `posPhase`, `negPhase`, `phaseSeq`, `phaseProb`, `piWeight`), Lemma 3 (`lem_phase_gain`, `lem_phase_gain_neg`), Lemma 4 (`lem_lb_off_bound`), counterexample and sharp repair for Lemma 5 (`lem_lb_det_bound_counterexample`, `lem_lb_det_single_phase`, `lem_lb_det_total`), and Theorem 4 (`thm_rand_lb_q`, `thm_rand_lb`, `thm_rand_lb_logB`).
- `Papers/arxiv_2604_08205.lean` — Public umbrella module re-exporting all submodules.

## Main Results

All declarations live in `namespace Papers.arxiv_2604_08205`.

| Source item (`main.tex`) | Lean declaration(s) | Status |
| :--- | :--- | :--- |
| Section 3 (`sec:model`, L297–342) | `ValidItem`, `ValidSeq`, `ValidState`, `ValidSchedule`, `optGain`, `DetAlg`, `RandAlg`, `IsCompetitiveFrom`, `IsCompetitive` | Faithful |
| Theorem 1 (`thm:greedy_lineary_cr`, L351–355) | `greedy_isCompetitive_94_at_120_100`, `not_greedy_competitive_ratio_ge_m_unqualified`, `greedy_competitive_ratio_ge_m_of_divisible`, `greedy_competitive_ratio_lower_bound`, `greedy_competitive_ratio_ge_m_div_three` | Repaired (see Notes) |
| Algorithm 1 (`alg:det_logB`, L391–397) | `scaleParam`, `expThreshold`, `expRule`, `expAlg` | Faithful |
| Theorem 2 (`thm:correctness`, L405–408) | `expRule_violates_capacity_at_4_01`, `expRule_violates_capacity_at_4_01_from_shat`, `expRule_maintains_bounds`, `expRule_maintains_bounds_of_ge_4_1` | Repaired (see Notes) |
| Lemma 1 (`lem:series_bound`, L466–473) | `expSeries`, `expSeries_ge_add_one`, `expSeries_le`, `le_expSeries`, `lem_series_bound` | Faithful |
| Lemma 2 (`lem:minimum_profit`, L513–521) | `lem_minimum_profit` | Faithful |
| Theorem 3 (`thm:det-logB`, L540–543) | `optDist`, `expPotential`, `expPotential_step`, `thm_det_logB_explicit`, `thm_det_logB`, `thm_det_logB_zero_init` | Faithful (for `B ≥ 4.1`) |
| Lemma 3 (`lem:phase_gain`, L686–689) | `lem_phase_gain`, `lem_phase_gain_neg` | Faithful |
| Lemma 4 (`lem:lb_off_bound`, L698–704) | `lem_lb_off_bound` | Faithful |
| Lemma 5 (`lem:lb_det_bound`, L730–733) | `lem_lb_det_bound_counterexample`, `lem_lb_det_single_phase`, `lem_lb_det_total` | Repaired (see Notes) |
| Theorem 4 (`thm:rand_lb`, L758–762) | `thm_rand_lb_q`, `thm_rand_lb`, `thm_rand_lb_logB` | Faithful |

## Formalization Notes

Three compiled statements in `arXiv:2604.08205` (`main.tex`) require minor hypothesis or constant adjustments when formalized literally. In each case, we provide both a compiling counterexample theorem under standard Lean axioms and the sharp repaired theorem, and all downstream results remain valid. We also note the modeling convention used for randomized online algorithms below.

1. **Theorem 1 (`main.tex:351-355`, `arXiv:2604.08205`) — Divisibility condition for the exact ratio `m`.**
   The theorem states that for knapsack capacity `B` and maximum item size `m ∈ [1, B]`, the competitive ratio of the greedy algorithm is at least `m`, while the proof (`main.tex:358`) assumes `B` is divisible by `m` and `s₀ = 0`. Without divisibility, the exact constant `m` need not hold: at `B = 120` and `m = 100` (satisfying `1 ≤ m ≤ B`), a 5-region potential function shows that `greedyAlg 120 100` is `94`-competitive uniformly across all initial states `s₀ ∈ [-120, 120]`, with `94 < 100` (`Papers.arxiv_2604_08205.greedy_isCompetitive_94_at_120_100` and `Papers.arxiv_2604_08205.not_greedy_competitive_ratio_ge_m_unqualified`). We formalize both the exact `c ≥ m` lower bound under the proof's divisibility assumptions `B = N = k · m` with `s₀ = 0` (`Papers.arxiv_2604_08205.greedy_competitive_ratio_ge_m_of_divisible`) and an unconditional `Ω(m)` lower bound `c ≥ max 1 (⌊2B - 1⌋₊ / ⌈2B / m⌉₊)` (and `c ≥ m / 3` for `B ≥ 2`) holding for all real `1 ≤ m ≤ B` and all `s₀ ∈ [-B, B]` (`Papers.arxiv_2604_08205.greedy_competitive_ratio_lower_bound`, `Papers.arxiv_2604_08205.greedy_competitive_ratio_ge_m_div_three`).

2. **Theorem 2 (`main.tex:405-424`, `arXiv:2604.08205`) — Capacity threshold `B ≥ 4.1` vs `B ≥ 4.01`.**
   The theorem and proof (`main.tex:407, 423`) assert that `1 - B · ln(ln B) / ln B ≤ 0` for all `B ≥ 4.01` and hence Algorithm 1 (`Exp`) keeps the knapsack state within `[-B, B]`. However, `4.01 · ln(ln 4.01) / ln 4.01 ≈ 0.9483 < 1` (`Papers.arxiv_2604_08205.mul_log_log_lt_log_4_01`), and the exact root of `B · ln(ln B) / ln B = 1` is `B₀ ≈ 4.09926`. Consequently, at `B = 4.01` with `m = 2.02 ≤ 4.01 / ln 4.01` starting from `s₀ = 0`, Algorithm 1 accepts the valid 3-item sequence `[2.02, 1, 1]` and exits `[-4.01, 4.01]` to state `4.02` (`Papers.arxiv_2604_08205.expRule_violates_capacity_at_4_01`); similarly, starting from the valid state `ŝ = 4.01 · (1 - ln(ln 4.01) / ln 4.01)`, Algorithm 1 accepts the unit item `[1]` for any `m ∈ [1, b]` and exceeds `4.01` (`Papers.arxiv_2604_08205.expRule_violates_capacity_at_4_01_from_shat`). Replacing `4.01` by `4.1` (or the exact condition `B > e ∧ ln B ≤ B · ln(ln B)`) restores correctness in full (`Papers.arxiv_2604_08205.expRule_maintains_bounds`, `Papers.arxiv_2604_08205.expRule_maintains_bounds_of_ge_4_1`), and Theorem 3 (`Papers.arxiv_2604_08205.thm_det_logB`) holds for all `B ≥ 4.1`.
   (In the proof of Theorem 3, `main.tex:604, 640` also writes `e⁻¹` where `1 / f(s_i) = (1 / b) · e^{|s_i| / b} ≤ e / b`, and `main.tex:654` writes `β = 4B` which holds for `s₀ = 0`; our proof establishes the exact step inequality `16 · ln B · Exp(i) ≥ OPT(i) + Φ(i) - Φ(i - 1)` for all valid steps with `β = 3 B ln B` uniformly over `s₀ ∈ [-B, B]` and `β = 4B` for `s₀ = 0`.)

3. **Lemma 5 (`main.tex:730-755`, `arXiv:2604.08205`) — Factor-of-2 tail sum `B · 2^(-q + 2)` vs `B · 2^(-q + 1)`.**
   The lemma states that for every starting state and deterministic strategy, the single-phase expected gain is at most `B · 2^(-q + 1)`, using the tail sum `(2^(-j) - 2^(-q)) / (1 - 2^(-q))` in `main.tex:750`. Because `∑_{i=j}^q 2^(-i) = 2^(1 - j) - 2^(-q)` rather than `2^(-j) - 2^(-q)`, the literal bound is off by a factor of `2`: at `B = 4, m = 4` (`q = 1, s = 4`) starting from valid state `-4`, the greedy deterministic strategy collects all `8` items of size `1` in the first positive phase, giving expected gain `8 > 4 = B · 2^(-q + 1)` (`Papers.arxiv_2604_08205.lem_lb_det_bound_counterexample`). With the exact tail bound `(2^(1 - j) - 2^(-q)) / (1 - 2^(-q)) ≤ 2^(1 - j)`, the sharp single-phase upper bound is `B · 2^(-q + 2)` (`Papers.arxiv_2604_08205.lem_lb_det_single_phase`), yielding `B · 2^(-q + 3) · n` across `2n` phases (`Papers.arxiv_2604_08205.lem_lb_det_total`) and competitive ratio lower bound `q / 8` (`Papers.arxiv_2604_08205.thm_rand_lb_q`), matching the ratio `q / 8` stated in the Section 6 overview (`main.tex:668-670`) and proving Theorem 4 (`Papers.arxiv_2604_08205.thm_rand_lb`, `Papers.arxiv_2604_08205.thm_rand_lb_logB`).

4. **Modeling of randomized online algorithms (`Papers.arxiv_2604_08205.RandAlg`).**
   Randomized online algorithms against an oblivious adversary are formalized as `RandAlg B m := PMF (DetAlg B m)`, i.e., countably-supported probability mixtures of deterministic online algorithms. This matches the discrete Yao minimax framework used in Section 6 (Theorem 4). Note that atomless per-step coin-flipping distributions over unbounded horizons are not directly inhabitants of `PMF (DetAlg B m)`, even though the underlying deterministic bound `Papers.arxiv_2604_08205.lem_lb_det_total` holds for all deterministic algorithms.
