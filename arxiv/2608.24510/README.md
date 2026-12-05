# Designing Caterpillars for Graphs: Approximation and Hardness (`arXiv:2608.24510`)

Lean 4 (`v4.36.0`) formalization of:

> Leon Kullmann, Phuoc Lucky Trinh, Leon Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid,
> *"Designing Caterpillars for Graphs: Approximation and Hardness"*, `arXiv:2608.24510`.

All definitions, structural lemmas, approximation guarantees, polynomial-time reductions, and
NP-hardness theorems are proved unconditionally under standard Lean axioms inside
`namespace Papers.arxiv_2608_24510`, exported through [Papers/arxiv_2608_24510.lean](Papers/arxiv_2608_24510/).

## Source & Attribution

- **Title**: *Designing Caterpillars for Graphs: Approximation and Hardness*
- **Author(s)**: Leon Kullmann, Phuoc Lucky Trinh, Leon Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid
- **Copyright**: Copyright © 2026 Leon Kullmann, Phuoc Lucky Trinh, Leon Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.24510 (`arXiv:2608.24510`); arXiv:2608.24510
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Upstream Reuse

This formalization covers every compiled definition, lemma, claim, theorem, corollary, and remark
in `main.tex` (with two minor source-statement refinements documented
in `## Formalization Notes` below, each accompanied by a compiling counterexample theorem under
standard Lean axioms and a sharp repair).

- **Upstream `Mathlib` carriers**: `SimpleGraph`, `SimpleGraph.IsTree`, `SimpleGraph.dist`,
  `SimpleGraph.starGraph`, `SimpleGraph.hypercubeGraph`, `SimpleGraph.Iso`, `SimpleGraph.interedges`.
- **Upstream `Cslib` & `CslibFrontier` complexity carriers**: `Cslib.Complexity.Graph`,
  `Cslib.Complexity.NPHard`, `Cslib.Complexity.SimpleMaxCut`, `Cslib.Complexity.SimpleMaxCut_npHard`,
  `Cslib.Complexity.ThreeExactCover`, `Cslib.Complexity.ThreeExactCover_npHard`,
  `Cslib.Complexity.ApproxPreservingReducible`, `Turing.MultiTapeTM.ComputableInPolyTime`, and the
  binary/unary polynomial-time encoding combinators (`encGraph`, `encNat`, `encUnary`, `encList`,
  `encPair`, `enc_structure`).
- **Self-contained complexity foundations**: Because unary 3-Partition NP-hardness is not present
  as a standalone theorem upstream, `ThreePartitionSetup.lean` and `ThreePartition.lean` prove
  strong (unary) NP-hardness of 3-Partition (`threePartition_unary_npHard`) from scratch via a
  polynomial-time reduction from `Cslib.Complexity.ThreeExactCover`. Similarly, `HypercubeMLA.lean`
  proves Harper's optimality of the binary ordering for hypercube MLA (`isOptimalMLA_hypercubeGraph_binary`)
  from scratch using discrete vertex-isoperimetry / Macaulay compression, yielding an unconditional
  factor-`(4 - 2 / (Δ - 1))` approximation on hypercubes (`starfy_hypercube_factor_4_approx`).
- **Algorithmic lifting for external MLA algorithms**: For external polynomial-time MLA algorithms
  cited as black boxes in Corollaries `corollary:starfy` (Feige–Lee) and `corollary:factor-4-approx`
  (Chung, Mitchison–Durbin, Rao–Richa), `ApproxPolyTime.lean` formalizes the executable polynomial-time
  `Starfy` algorithm (`starfyAlg`, `computableInPolyTime_starfyAlg`), its approximation-preserving
  reduction (`starfy_approxPreservingReducible`), and the general algorithmic lifting theorems
  (`corollary_class_approx`, `corollary_starfy`, `corollary_factor_4_approx`) taking any
  polynomial-time MLA algorithm as input, while the hypercube case is instantiated unconditionally
  in `HypercubeMLA.lean`.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Core graph embedding cost (`graphCost`, `optCost`, `IsOptimalFor`), MLA (`LinearArrangement`, `mlaCost`, `optMLA`, `IsOptimalMLA`, `IsApproxMLA`), caterpillar classes (`IsCaterpillar`, `IsDegreeCaterpillar`, `IsLeggedCaterpillar`, `IsFullDegreeCaterpillar`, `IsFullLeggedCaterpillar`), `CaterpillarLayout`, and decision problems (`GiC`, `GiCFixed`, `TiC`, `TiCLegged`, `TiCFixedHost`). |
| `Caterpillar.lean` | Bidirectional equivalence between `IsCaterpillar` and `CaterpillarLayout`, exact distance formulas, leg/spine swaps, and layout degree/leg bounds. |
| `StructuralLemmas.lean` | Spine-Degree-Lemma (`lm:degree_lemma`), exact star-in-path excess `sigma` with counterexample to the literal even-case formula, and optimal star-in-path embeddings (`lm:star_into_path`). |
| `Approx.lean` | `Starfy` construction (`lem:starfy`), counterexample to literal greedy flattening and repaired spine-ordered flattening (`lem:flatten`), and additive/multiplicative approximation bounds (`thm:starfy`). |
| `HypercubeMLA.lean` | Self-contained proof of Harper's optimal MLA for hypercubes (`isOptimalMLA_hypercubeGraph_binary`) and unconditional factor-`(4 - 2/(Δ - 1))` caterpillar approximation on `Q_d`. |
| `ApproxPolyTime.lean` | Executable `starfyAlg`, polynomial-time computability (`computableInPolyTime_starfyAlg`), approximation-preserving reduction (`starfy_approxPreservingReducible`), and Corollaries `corollary:starfy` and `corollary:factor-4-approx`. |
| `CliqueOptBase.lean`, `CliqueOpt.lean` | Full degree-`Δ` caterpillar optimality characterization for cliques (`prop:opt_clique`) and closed-form optimal cost `fullCliqueCost`. |
| `GiCHardnessSetup.lean`, `GiCHardnessClaim1.lean`, `GiCHardnessClaim2.lean`, `GiCHardness.lean` | Section 2.2 NP-hardness of `GiCFixed Δ` (every fixed `Δ ≥ 2`) and `GiC` (`thm:gec-NP-hardness`) via polynomial-time reduction from `Cslib.Complexity.SimpleMaxCut`. |
| `ThreePartitionSetup.lean`, `ThreePartition.lean` | Self-contained strong (unary) NP-hardness of 3-Partition (`threePartition_unary_npHard`) from `Cslib.Complexity.ThreeExactCover`. |
| `TiCHardnessSetup.lean`, `TiCHardnessHost.lean`, `TiCHardnessClaimB.lean`, `TiCHardnessBackward.lean`, `TiCHardnessGraphs.lean`, `TiCHardness.lean` | Section 3 NP-hardness of `TiCLegged`, `TiC` (Remark 1), and `TiCFixedHost` (Remark 2) (`thm:Tree-into-Caterpillar`, Lemmas `lm:Tree-into-Caterpillar_=>` and `lm:Tree-into-Caterpillar_<=`, Claims (a)–(f)) via polynomial-time reduction from unary 3-Partition. |
| `Witnesses.lean` | Unconditional non-degenerate joint-hypothesis witnesses (`n ≥ 4` graphs and `n = 2` 6-item 3-Partition instances) for all core predicates, structures, and decision problems. |

## Formalization Notes

During formalization of `arXiv:2608.24510`, two localized statement discrepancies in the compiled
source `main.tex` were identified, verified by compiling
counterexample theorems strictly under standard Lean axioms, and repaired so that all downstream
results hold in full generality:

1. **Flattening distance inequality (`lem:flatten`, `main.tex:535-557`, `arXiv:2608.24510`)**:
   The proof sketch of Lemma `lem:flatten` constructs a linear arrangement `π'` by placing all
   leaves of a segment consecutively after (or before) their spine vertex (`flattenArrangement`).
   When `Δ = 3` and `H` is the 4-vertex star `K_{1,3}` (a valid degree-3 caterpillar with a
   1-vertex spine and 3 legs), placing the center before all 3 leaves assigns the center `c` and
   its farthest leaf `v` graph distance `dist_H(c, v) = 1` while `dist_{π'}(c, v) = 3 > (Δ - 1) · dist_H(c, v) = 2`. This is witnessed unconditionally by
   `Papers.arxiv_2608_24510.flatten_star_counterexample` (`Approx.lean`). Replacing greedy
   one-sided leaf placement with balanced spine-ordered flattening (splitting an outer segment's
   legs across both sides of its spine vertex, or placing at most `Δ - 2` legs on one side of an
   endpoint spine vertex) restores the exact inequality `dist_{π'}(u, v) ≤ (Δ - 1) · dist_H(u, v)`
   for every degree-`Δ` caterpillar (`Δ ≥ 2`) and every pair of vertices `u, v`, proved in
   `Papers.arxiv_2608_24510.exists_flattened_arrangement` and
   `Papers.arxiv_2608_24510.starfyBlockCost_le_mlaCost`. Theorem `thm:starfy` and both
   corollaries follow without change.

2. **Even-case formula for `σ(n)` (`main.tex:1082`, `arXiv:2608.24510`)**:
   In Section 3 (`main.tex:1082`), the extra star-in-path embedding cost `σ(n)` is written with
   even-case expression `(n - 1)^2 / 4` alongside odd-case `(n - 1)(n - 3) / 4`. For every even
   integer `n = 2m`, `(2m - 1)^2` is odd, so `(n - 1)^2 / 4` is never an integer (e.g., `1/4` at
   `n = 2` vs true excess `0`, and `9/4` at `n = 4` vs true excess `1`), as verified by
   `Papers.arxiv_2608_24510.sigma_literal_even_counterexample` (`StructuralLemmas.lean`). The
   sharp integer excess `optMLA(K_{1,n-1}) - (n - 1)` is `((n - 2) / 2)^2 = (m - 1)^2` when
   `n = 2m` and `m(m - 1)` when `n = 2m + 1`, formalized as `Papers.arxiv_2608_24510.sigma`
   (`sigma_even`, `sigma_odd`), which matches Lemma `lm:star_into_path` and every cost calculation
   in Section 3.

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| `lem:starfy` (`main.tex:481`) | `Papers.arxiv_2608_24510.starfyGraph_isDegreeCaterpillar`, `Papers.arxiv_2608_24510.starfy_cost_le` | Source: finite graph `G`, `Δ ≥ 2`, linear arrangement `π`. Lean: `[Fintype V] [Nonempty V]`, `G : SimpleGraph V`, `[DecidableRel G.Adj]`, `hΔ : 2 ≤ Δ`, `π : LinearArrangement V`; every binder is standard and inferable. | Source & Lean both prove that `starfyGraph G hΔ π` is a degree-`Δ` caterpillar of cost at most `starfyBlockCost G Δ π + (2 - 2 / (Δ - 1)) · \lvert E(G) \rvert`. | Canonical `SimpleGraph`, `LinearArrangement`, `IsDegreeCaterpillar`, `graphCost`, `starfyGraph`, `starfyBlockCost`. | Jointly inhabited on `Q_2` (`starfy_hypercube_2_witness`); `Δ ≥ 2` guards division by `(Δ : ℝ) - 1`; standard Lean axioms only. | `FAITHFUL` |
| `lem:flatten` (`main.tex:535`) | `Papers.arxiv_2608_24510.flatten_star_counterexample`, `Papers.arxiv_2608_24510.exists_flattened_arrangement`, `Papers.arxiv_2608_24510.starfyBlockCost_le_mlaCost` | Source: `Δ ≥ 2`, degree-`Δ` caterpillar `H` on `V`. Lean: `[Fintype V]`, `hΔ : 2 ≤ Δ`, `hH : IsDegreeCaterpillar Δ H`; exact match with zero invented binders. | Counterexample disproves greedy one-sided flattening on `K_{1,3}`; repaired theorem constructs `π` with `dist_{π}(u, v) ≤ (Δ - 1) · dist_H(u, v)` for all `u, v` and derives `starfyBlockCost G Δ π ≤ mlaCost G π / (Δ - 1) + \lvert E(G) \rvert`. | Canonical `SimpleGraph`, `IsDegreeCaterpillar`, `LinearArrangement`, `pathOfArrangement`, `mlaCost`. | Counterexample verified under standard Lean axioms on non-degenerate `Fin 4` star `K_{1,3}`; repaired inequality holds for all `Δ ≥ 2`. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| `thm:starfy` (`main.tex:561`) | `Papers.arxiv_2608_24510.starfy_approx_additive`, `Papers.arxiv_2608_24510.starfy_approx_multiplicative` | Source: graph `G`, `Δ ≥ 2`, `α`-approx MLA `π`, optimal degree-`Δ` caterpillar `H*`. Lean: `[Fintype V] [Nonempty V]`, `hΔ : 2 ≤ Δ`, `hα : 0 ≤ α`, `hπ : IsApproxMLA α G π`, `hHstar : IsOptimalFor (degreeCaterpillars V Δ) G Hstar`. | Both prove additive bound `graphCost G (starfyGraph G hΔ π) ≤ α · graphCost G Hstar + (3 - 2 / (Δ - 1)) · \lvert E(G) \rvert` and multiplicative factor `α + 3 - 2 / (Δ - 1)`. | Canonical `SimpleGraph`, `IsApproxMLA`, `IsOptimalFor`, `degreeCaterpillars`, `starfyGraph`. | Non-vacuous on `Q_2` (`hypercube_2_isOptimalMLA`, `starfy_hypercube_2_witness`); `Δ ≥ 2` guards real division. | `FAITHFUL` |
| `corollary:starfy` (`main.tex:617`) | `Papers.arxiv_2608_24510.starfy_approxPreservingReducible`, `Papers.arxiv_2608_24510.corollary_starfy` | Source: `Δ ≥ 2` plus Feige–Lee MLA approximation algorithm. Lean: `Δ ≥ 2` plus any polynomial-time `α`-approximation algorithm `A_mla` for MLA (`ComputableInPolyTime`, `IsApprox α A_mla`). | Constructs an executable polynomial-time `GiC` algorithm `A_gic` achieving approximation ratio `α(G) + 3 - 2 / (Δ - 1)` via `ApproxPreservingReducible` from `minGiCClass` to `minMLAClass`. | `Cslib.Complexity.Graph`, `ApproxPreservingReducible`, `ComputableInPolyTime`, `starfyAlg`. | Executable `starfyAlg` proved poly-time via `CslibFrontier` multi-tape TM combinators; standard Lean axioms only. | `GENERALIZES` |
| `corollary:factor-4-approx` (`main.tex:629`) | `Papers.arxiv_2608_24510.isOptimalMLA_hypercubeGraph_binary`, `Papers.arxiv_2608_24510.starfy_hypercube_factor_4_approx`, `Papers.arxiv_2608_24510.corollary_factor_4_approx`, `Papers.arxiv_2608_24510.corollary_class_approx` | Source: `Δ ≥ 2` and graph class `P` with poly-time exact (trees, hypercubes, grids) or `O(\log\log n)`-approx (planar) MLA. Lean: general lifting for any class `P` with poly-time exact/approx MLA, plus unconditional Harper optimality on `hypercubeGraph d`. | General theorem yields poly-time `(4 - 2 / (Δ - 1))`-approx (exact MLA) or `(α + 3 - 2 / (Δ - 1))`-approx; hypercube theorem proves factor `(4 - 2 / (Δ - 1))` unconditionally on `Q_d`. | `SimpleGraph.hypercubeGraph`, `hypercubeBinaryArrangement`, `IsOptimalMLA`, `starfyAlg`, `ComputableInPolyTime`. | Unconditional hypercube witness on `Q_2` (`hypercube_2_isOptimalMLA`); all real divisions guarded by `2 ≤ Δ`. | `GENERALIZES` |
| `prop:opt_clique` (`main.tex:842`) | `Papers.arxiv_2608_24510.isFullDegreeCaterpillar_of_isOptimal_top`, `Papers.arxiv_2608_24510.isOptimal_top_of_isFullDegreeCaterpillar`, `Papers.arxiv_2608_24510.optCost_top_eq_fullCliqueCost` | Source: complete graph `K_N`, `Δ ≥ 2`. Lean: `[Fintype V]`, `hΔ : 2 ≤ Δ`, `C : SimpleGraph V` (plus `[Nonempty V]` for `optCost_top_eq_fullCliqueCost`). | Proves full bidirectional characterization: `C` is optimal for `K_N` in `degreeCaterpillars V Δ` iff `C` is a full degree-`Δ` caterpillar, with optimal cost `fullCliqueCost Δ N`. | Canonical `SimpleGraph` (`⊤`), `IsOptimalFor`, `IsFullDegreeCaterpillar`, `degreeCaterpillars`, `fullCliqueCost`. | Witnessed on non-degenerate 5-vertex `K_5` (`witnessCat_isFullDegreeCaterpillar`, `witnessCat_isOptimal_top`). | `FAITHFUL` |
| `thm:gec-NP-hardness` Claims 1–3 (`main.tex:868`, `917`, `946`) | `Papers.arxiv_2608_24510.claim1_le_clique_segments`, `Papers.arxiv_2608_24510.claim2_zero_middle`, `Papers.arxiv_2608_24510.gic_backward_core` | Source: `Δ ≥ 2`, `G` with `n ≥ 1` vertices, clique-augmented graph `G'`, degree-`Δ` caterpillar `C₀` within budget `W`. Lean: exact matching hypotheses on `V ⊕ Fin (gicR Δ (Fintype.card V))`. | Proves Claim 1 (bounded number of clique segments), Claim 2 (extremal caterpillar has `m(C*) = 0`), Claim 3 (bipartition `S_1, S_2` of `V`), and backward extraction of a `≥ k`-edge cut in `G`. | `SimpleGraph.interedges`, `CaterpillarLayout`, `IsDegreeCaterpillar`, `fullCliqueCost`, `embedG`. | Every hypothesis matches the source; wired directly into `gicFixed_npHard` and `gic_npHard`. | `FAITHFUL` |
| `thm:gec-NP-hardness` (`main.tex:728`) | `Papers.arxiv_2608_24510.gicFixed_npHard`, `Papers.arxiv_2608_24510.gic_npHard` | Source: fixed `Δ ≥ 2` (for fixed-degree `GiC`) and general `GiC`. Lean: `Δ : ℕ`, `hΔ : 2 ≤ Δ` for `gicFixed_npHard`; no extra hypotheses for `gic_npHard`. | Proves `NPHard encGiCFixed (GiCFixed Δ)` for every `Δ ≥ 2` and `NPHard encGiC GiC` via explicit polynomial-time reduction from `Cslib.Complexity.SimpleMaxCut`. | `Cslib.Complexity.NPHard`, `Cslib.Complexity.SimpleMaxCut`, `GiC`, `GiCFixed`, `encGiC`, `encGiCFixed`. | Non-degenerate 5-vertex YES/NO witnesses (`gic_witness_yes`, `gic_witness_no`, `gicFixed_witness_yes`, `gicFixed_witness_no`); standard Lean axioms only. | `FAITHFUL` |
| `sigma` formula (`main.tex:1082`) | `Papers.arxiv_2608_24510.sigma`, `Papers.arxiv_2608_24510.sigma_even`, `Papers.arxiv_2608_24510.sigma_odd`, `Papers.arxiv_2608_24510.sigma_literal_even_counterexample` | Source: integer `n`. Lean: `n : ℕ` (and `m : ℕ` for even/odd closed forms). | Counterexample shows literal even formula `(n - 1)^2 / 4` is non-integral for all even `n` (`1/4 ≠ 0` at `n = 2`, `9/4 ≠ 1` at `n = 4`); sharp `sigma` gives `(m - 1)^2` for `2m` and `m(m - 1)` for `2m + 1`. | `ℕ`, `ℚ`, `sigma`, `sigmaLiteralRat`. | Counterexample verified in `ℚ` under standard Lean axioms; repaired `sigma` matches `lm:star_into_path` and Section 3 costs. | `SOURCE_NOTE_REPAIRED (with counterexample in README.md ## Formalization Notes)` |
| `lm:degree_lemma` (`main.tex:1566`) | `Papers.arxiv_2608_24510.spine_degree_lemma` | Source: graph `G`, optimal caterpillar `C` in degree- or leg-bounded class, segment `i`. Lean: isomorphism-closed class `ℋ`, `G : SimpleGraph V`, optimal layout `L`, segment `i`. | Proves every vertex `v` in segment `i` satisfies `G.degree v ≤ G.degree (L.spineVert i)`, and equality preserves optimality under swapping `v` with the spine vertex. | `IsOptimalFor`, `CaterpillarLayout`, `SimpleGraph.degree`, `CaterpillarLayout.swapVerts`. | Generalizes cleanly to any isomorphism-closed host class `ℋ` (instantiated for both `degreeCaterpillars` and `leggedCaterpillars`). | `GENERALIZES` |
| `lm:star_into_path` (`main.tex:1581`) | `Papers.arxiv_2608_24510.mlaCost_starGraph`, `Papers.arxiv_2608_24510.isOptimalMLA_starGraph_iff`, `Papers.arxiv_2608_24510.sum_dist_injective_ge_and_eq` | Source: `n`-vertex star embedded into a path (or injective map into `ℕ`). Lean: `c : Fin n`, `π : LinearArrangement (Fin n)` (and injective `f : Fin m → ℕ`). | Proves exact MLA cost, iff characterization of optimal center positions (`⌊n/2⌋` for odd `n`, `n/2 - 1` or `n/2` for even `n`), and tight lower bound `(m - 1) + sigma m` with contiguous-interval equality characterization. | `SimpleGraph.starGraph`, `mlaCost`, `IsOptimalMLA`, `sigma`. | Witnessed on `K_{1,3}` (`starGraph_4_isOptimalMLA`, optimal cost 4); handles both even and odd `n`. | `FAITHFUL` |
| `lm:Tree-into-Caterpillar_=>` (`main.tex:1290`) | `Papers.arxiv_2608_24510.tic_forward_core` | Source: 3-Partition YES-instance (`n ≥ 1`, positive scaled weights `a`, partition `f` into `n` triples of sum `B`). Lean: exact matching binders `hn`, `ha_pos`, `hB3`, `f`, `hf_card`, `hf_sum`. | Constructs `ticIntendedLayout hn a B f` and proves it is a `Δ`-legged (and `(Δ + 2)`-degree) caterpillar with exact embedding cost `ticTargetW n B`. | `TiCV`, `ticTree`, `ticIntendedLayout`, `IsLeggedCaterpillar`, `IsDegreeCaterpillar`, `graphCost`. | Wired directly into `toTiCLegged_mem_iff`, `toTiC_mem_iff`, and `toTiCFixedHost_mem_iff`. | `FAITHFUL` |
| `lm:Tree-into-Caterpillar_<=` & Claims (a)–(f) (`main.tex:1606`, `1633`, `1648`, `1666`, `1684`, `1699`, `1716`) | `Papers.arxiv_2608_24510.exists_opt_layout_B_leaves_together`, `Papers.arxiv_2608_24510.tic_backward_degree_core`, `Papers.arxiv_2608_24510.tic_backward_legged_core` | Source: scaled 3-Partition instance (`n ≥ 1`, sum `n · B`, item bounds) and degree-`(Δ + 2)` or `Δ`-legged caterpillar `C₀` of cost `≤ W`. Lean: exact scaled hypotheses on `ticTree hn a B`. | Proves Claims (a)–(b) (`exists_opt_layout_B_leaves_together`) and Claims (c)–(f) (`tic_backward_degree_core`, `tic_backward_legged_core`), extracting a valid 3-partition `f : Fin (3 * n) → Fin n`. | `TiCV`, `ticTree`, `CaterpillarLayout`, `IsDegreeCaterpillar`, `IsLeggedCaterpillar`, `graphCost`. | Proved directly for the stronger degree-`(Δ + 2)` bound (covering Remark 1) and specialized to `Δ`-legged caterpillars via `isDegreeCaterpillar_add_two_of_isLeggedCaterpillar`. | `FAITHFUL` |
| `thm:Tree-into-Caterpillar` & Remarks 1–2 (`main.tex:1064`, `1733`, `1742`) | `Papers.arxiv_2608_24510.threePartition_unary_npHard`, `Papers.arxiv_2608_24510.ticLegged_npHard`, `Papers.arxiv_2608_24510.tic_npHard`, `Papers.arxiv_2608_24510.ticFixedHost_npHard` | Source: unconditional NP-hardness of `TiC` (`Δ`-legged, degree-`Δ`, and fixed-host variants). Lean: zero extra hypotheses. | Proves `NPHard encGiC TiCLegged`, `NPHard encGiC TiC`, and `NPHard encTiCFixedHost TiCFixedHost` unconditionally via polynomial-time reductions from unary 3-Partition (`threePartition_unary_npHard`). | `Cslib.Complexity.NPHard`, `ThreePartition`, `TiCLegged`, `TiC`, `TiCFixedHost`, `ticTreeGraph`, `ticHostGraph`. | Non-degenerate 5-vertex YES/NO witnesses for all 3 variants and 6-item YES/NO witnesses for `ThreePartition` (`Witnesses.lean`); standard Lean axioms only. | `FAITHFUL` |
