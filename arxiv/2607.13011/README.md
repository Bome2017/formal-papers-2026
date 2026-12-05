# Testing the Independent Set Property in Hypergraphs (`arXiv:2607.13011`)

Lean 4 (`v4.36.0`) formalization of Elena Grigorescu, Shreya Nasa, and Cameron Seth, *"Testing the Independent Set Property in Hypergraphs"* (`arXiv:2607.13011`, 2026), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorem axioms.

All declarations live in `namespace Papers.arxiv_2607_13011` and reuse canonical upstream carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TauCeti.UniformHypergraph`, `TauCeti.UniformHypergraph.IsStrongIndep`, `TauCeti.UniformHypergraph.induce`, `TauCeti.UniformHypergraph.degree`, `TauCeti.Probability.hypergeometricMeasure`, and `Finset.map_card_inter_uniformOn_powersetCard`).

## Source & Attribution

- **Title**: *Testing the Independent Set Property in Hypergraphs*
- **Author(s)**: Elena Grigorescu, Shreya Nasa, Cameron Seth
- **Copyright**: Copyright © 2026 Elena Grigorescu, Shreya Nasa, Cameron Seth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.13011 (`arXiv:2607.13011`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_2607_13011.lean` — Root umbrella importing all submodules.
- `Papers/arxiv_2607_13011/Defs.lean` — Core property-testing definitions (`HasRhoIndepSet`, `IsFarFromRhoIndep`, `sampleAcceptProb`, `IsRhoIndepTester`, `naturalIndepAccept`), non-triviality upper bounds on `ε`, and **Proposition 1** (`standardAveragingBound`).
- `Papers/arxiv_2607_13011/HypergeometricBounds.lean` — **Lemma 2** (`hypergeometric_chernoff_upper`), Cantelli inequalities (`hypergeometric_cantelli_upper`, `hypergeometric_cantelli_lower`), fourth central moment bound (`hypergeometric_fourth_central_moment_le`), universal completeness anticoncentration (`hypergeometric_ge_floor_mean_ge_one_sixteenth`), and non-asymptotic hypergeometric upper-tail anticoncentration (`hypergeometric_upper_tail_lower_bound`).
- `Papers/arxiv_2607_13011/ContainerAlgorithm.lean` — **Algorithm 1** (`innerLoop`, `cappedMaxDeg`, `bestCappedSubset`, `containerState`, `containerFingerprint`, `containerSet`), chain invariants (`containerState_invariants`), **Uniqueness of Containers** (`containerSet_containerFingerprint_eq`), **Claim** (`innerLoop_card_edges_le`), and **Proposition 2** (`max_degree_le_of_containerSet`).
- `Papers/arxiv_2607_13011/ContainerLemma.lean` — Harmonic bound (`harmonic_le_log_add_seven_tenths`) and **Lemma 1 (New Container Lemma)** (`newContainerLemma_of_nat_mul` for integer `ρ n` and `newContainerLemma` for general real `ρ ∈ (0, 1)`).
- `Papers/arxiv_2607_13011/UpperBound.lean` — Subset-intersection hypergeometric bridge, double-counting union bound (`sampleProb_exists_fingerprint_le`), completeness (`naturalTester_completeness`), small-`ε` soundness (`naturalTester_soundness_core`), and **Theorem 1** (`sampleComplexity_upperBound`).
- `Papers/arxiv_2607_13011/LowerBound.lean` — Langberg's planted-IS hypergraph (`plantedIndepHypergraph`), **Appendix A Part 1** (`plantedIndepHypergraph_isFarFromRhoIndep`), **Remark 1** (`containerLemma_tightness_example`), sharp repaired **Appendix A lower bounds** (`appendix_lowerBound_repaired`, `appendix_lowerBound_repaired_general`), and concrete non-vacuity witnesses (`nonvacuity_witness_graph_fin6`, `nonvacuity_witness_hypergraph3_fin6`).
- `Papers/arxiv_2607_13011/AppendixCounterexamples.lean` — Unconditional counterexamples (`appendix_construction_prob_lt_exp_neg_half`, `appendix_literal_counterexample_near_one`) supporting the Appendix A formalization notes below.

## Correspondence with Source Claims (`main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2607_13011` | Notes |
| :--- | :--- | :--- |
| Property definitions (`main.tex:137-140`) | `HasRhoIndepSet`, `IsFarFromRhoIndep`, `sampleAcceptProb`, `IsRhoIndepTester`, `naturalIndepAccept` | Exact formalization on `TauCeti.UniformHypergraph` |
| Algorithm 1 & chain properties (`main.tex:256-291`) | `innerLoop`, `cappedMaxDeg`, `bestCappedSubset`, `containerState`, `containerFingerprint`, `containerSet`, `containerState_invariants` | Tie-breaking via `LinearOrder V` and `Colex` |
| Uniqueness of Containers (`main.tex:294-301`) | `containerState_containerFingerprint_eq_of_le`, `containerSet_containerFingerprint_eq`, `containerFingerprint_idem` | Proved for all `q = r + 1 ≥ 2` and all independent sets `I` |
| Proposition 1 (`prop1`, `main.tex:305-320`) | `standardAveragingBound_on`, `standardAveragingBound` | Exact strict averaging inequality |
| Claim (`eqn1`, `main.tex:342-348`) | `innerLoop_card_edges_le` | Explicit `ρ n < 2 (M - r)` form of Footnote 3 (`q = o(ρ n)`) |
| Proposition 2 (`prop2`, `main.tex:324-391`) | `max_degree_le_of_containerSet` | All `(≤ cap)`-induced subhypergraphs of `H[C_t(I)]` |
| Lemma 1 (`lem1`, `main.tex:397-464`) | `newContainerLemma_of_nat_mul`, `newContainerLemma` | Exact `e^(-8) ρ^(q-1) / (q-1)!` threshold |
| Remark 1 (`remark:containerLemmaTightness`, `main.tex:466-473`) | `containerLemma_tightness_example` | Both `t ≤ 1 / (2 ρ)` and `t > 1 / (2 ρ)` regimes on Langberg's hypergraph |
| Remark 2 (`remark:oldApproachWeakness`, `main.tex:475-498`) | *(informal discussion)* | Heuristic comparison with standard hypergraph containers (no formal theorem statement) |
| Lemma 2 (`lem2`, `main.tex:505-509`) | `hypergeometric_chernoff_upper` | Unconditional proof via hypergeometric factorial moments |
| Theorem 1 (`thm1`, `main.tex:158-161, 511-543`) | `naturalTester_completeness`, `naturalTester_soundness_core`, `sampleComplexity_upperBound` | Explicit constant `4096 e^18`, completeness `≥ 1/16`, soundness `≤ 1/32` |
| Appendix A Proposition (`appendix1`, `main.tex:560-615`) | `plantedIndepHypergraph_isFarFromRhoIndep`, `appendix_lowerBound_repaired`, `appendix_lowerBound_repaired_general` | Repaired (see `## Formalization Notes` below) |

## Formalization Notes

During formalization of `arXiv:2607.13011` (`main.tex`), we identified two repairable quantitative discrepancies in the literal statement of the **Appendix A Proposition** (`main.tex:560-571`), while its Part 1 (`ε`-farness of Langberg's planted-IS hypergraph, `main.tex:574-600`) and its asymptotic sample-complexity lower bound `Ω(ρ^(2q-1) / ((q-1)!^2 ε^2))` (for `ρ` bounded away from `1`) hold as intended:

1. **Probability threshold `e^(-1/2)` in Appendix A (`main.tex:568`)**: The proposition statement asserts that on a random sample of size `s = ρ^(2q-1) / (8 (q-1)!^2 ε^2)`, the induced subhypergraph contains an independent set of size `ρ s` with probability at least `e^(-1/2) ≈ 0.6065`, whereas the proof (`main.tex:608-612`) only argues a constant lower bound `≥ Pr[N(0,1) > 3/2] ≥ 1/20`. In fact, on the paper's exact planted-independent-set construction `H = plantedIndepHypergraph (r + 1) A` (`main.tex:574-580`) with `|A| ≤ (1 - 4 r! ε / ρ^(r+1)) ρ n` and `s = ⌊ρ^(2r+1) / (8 (r!)^2 ε^2)⌋₊`, the mean deficit `ρ s - E[|S ∩ A|]` exceeds `√((15/8) ρ s)` while `Var(|S ∩ A|) ≤ ρ s`, so Cantelli's inequality bounds the probability strictly below `e^(-1/2)` (specifically `≤ 8 / 23 ≈ 0.3478`). This is formally proved under standard Lean axioms in `Papers.arxiv_2607_13011.appendix_construction_prob_lt_exp_neg_half` (`Papers/arxiv_2607_13011/AppendixCounterexamples.lean`).

2. **Behavior as `ρ → 1` in Appendix A (`main.tex:561-570`)**: The proposition lists three asymptotic conditions (`ε ≪ ρ^q / (2 q!)`, `ρ^(2q-1) / ε^2 ≪ n`, `q^2 ≪ ρ n`) without an upper bound keeping `ρ` bounded away from `1` (or an explicit `(1 - ρ)` factor in `s`). When `1 - ρ` is sufficiently small relative to `ε^2` (for example `ρ = 1 - ε^3` at `q = 2`), all three conditions can hold with an arbitrarily large ratio `M > 0`, yet `(1 - ρ) s < 1`, forcing any `ρ s`-independent set in an `s`-sample `S` to be all of `S` (zero edges in `H[S]`). For **every** `ε`-far graph on `n` vertices, the probability that `H[S]` is edgeless is then strictly less than `1 / 20` (and hence strictly less than `e^(-1/2)`). This is formally proved under standard Lean axioms in `Papers.arxiv_2607_13011.appendix_literal_counterexample_near_one` (`Papers/arxiv_2607_13011/AppendixCounterexamples.lean`).

3. **Sharp repairs formalized**:
   - `Papers.arxiv_2607_13011.appendix_lowerBound_repaired` proves the Appendix A lower bound at the paper's exact sample size `s = ⌊ρ^(2q-1) / (8 (q-1)!^2 ε^2)⌋₊` under explicit non-asymptotic hypotheses together with `ρ ≤ 1 / 2`, obtaining an explicit positive constant probability `(3 / 20) * exp (-25)` via non-asymptotic hypergeometric anticoncentration (`hypergeometric_upper_tail_lower_bound`).
   - `Papers.arxiv_2607_13011.appendix_lowerBound_repaired_general` extends this to **all** `ρ ∈ (0, 1)` by restoring the exact `(1 - ρ)` variance factor in the sample size `s = ⌊ρ^(2q-1) (1 - ρ) / (8 (q-1)!^2 ε^2)⌋₊`.
