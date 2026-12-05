# Bichromatic Geometric Spanners (`arXiv:2607.10062v2`)

Lean 4 formalization of the paper *Bichromatic Geometric Spanners* by Theodore Fung and Csaba D. Tóth (`arXiv:2607.10062v2`, cs.CG / math.CO).

## Source & Attribution

- **Title**: *Bichromatic Geometric Spanners*
- **Author(s)**: Theodore Fung, Csaba D. Tóth
- **Copyright**: Copyright © 2026 Theodore Fung, Csaba D. Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10062 (`arXiv:2607.10062v2`); arXiv cs.CG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, constructions, lemmas, propositions, and theorems in `arXiv:2607.10062v2` (`thm:main`, `thm:LB`, `thm:SteinerLB`, `thm:Steiner`, `lem:stretch`, `lem:type1-pre`, `lem:type1`, `lem:type2-pre`, `lem:type2`, `lem:genstretch`, `lem:onethree`, `lem:y9h`, `obs:height`, `lem:manym`, `lem:Ei`, `cor:basic`, `pro:tight`, `prop:3`, `prop:1D`, and the higher-dimensional `d ≥ 2` generalization) are formalized in `Papers/arxiv_2607_10062/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems. Statement adjustments and formal counterexamples identified during formalization are documented in [Formalization Notes](#formalization-notes). Runtime analysis in Section 2.5 is represented combinatorially via canonical active Type-2 nodes (`activeType2Nodes2D`) on `tileNodes2D`, Type-2 pair retention (`mem_augmentedNonatree2D_of_type2PairEdges`), and the linear augmented-nonatree node-count bound (`card_augmentedNonatree2D_activeType2_le`, proving `≤ 61416 * (R ∪ B).card` per phase and shift).

## Module Map

Root entry point: [`Papers/arxiv_2607_10062.lean`](Papers/arxiv_2607_10062/).

| Module | Paper Section | Key Declarations |
|---|---|---|
| [`Basic.lean`](Papers/arxiv_2607_10062/Basic.lean) | Sec. 1, Preliminaries | `walkWeight`, `IsWeightedSpanner`, `IsEuclideanSpanner`, `bipartitePointGraph`, `multipartitePointGraph`, `IsSteinerSpanner`, `IsBipartiteSteinerSpanner`, `bose_lower_bound` |
| [`Tiling.lean`](Papers/arxiv_2607_10062/Tiling.lean) | Sec. 2.1 (`def:tiling`, `lemma:spacing`) | `delta`, `rotCW`, `tile`, `shiftedTile`, `angleSet`, `scaleFactor`, `spacing_lemma`, `literal_spacing_counterexample` |
| [`PlanarSpanner.lean`](Papers/arxiv_2607_10062/PlanarSpanner.lean) | Sec. 2.2 (`subsec:construct`) | `genTile`, `genTileNeighborhood`, `pairEdges`, `bichromaticSpanner`, `bichromaticSpannerLiteral`, `literal_spanner_counterexample` |
| [`PlanarStretch.lean`](Papers/arxiv_2607_10062/PlanarStretch.lean) | Sec. 2.3 (`lem:stretch`) | `bichromaticSpanner_isSpanner` |
| [`PlanarSparsity.lean`](Papers/arxiv_2607_10062/PlanarSparsity.lean) | Sec. 2.4 (`lem:type1-pre`, `lem:type1`) | `scaleRange2D`, `bichromaticSpannerEdgeFinset`, `card_angleSet_le`, `planar_type1_scale_gap`, `planar_type1_edges_card_le` |
| [`PlanarSparsityType2.lean`](Papers/arxiv_2607_10062/PlanarSparsityType2.lean) | Sec. 2.4 (`lem:type2-pre`, `lem:type2`) | `phaseScale2D`, `tileNodes2D`, `childrenOf2D`, `anchors2D`, `card_anchors2D_le`, `activeTilePairs2D`, `card_activeTilePairs2D_le`, `planar_type2_anchor_bound`, `planar_type2_edges_card_le` |
| [`PlanarMain.lean`](Papers/arxiv_2607_10062/PlanarMain.lean) | Sec. 1, Sec. 2.5 (`thm:main`, `ssec:runtime`) | `augmentedNonatree2D`, `activeType2Nodes2D`, `mem_augmentedNonatree2D_of_type2PairEdges`, `card_activeType2Nodes2D_le`, `card_augmentedNonatree2D_activeType2_le`, `literal_runtime_depth_counterexample`, `card_bichromaticSpanner_edges_le`, `exists_planar_bichromatic_three_add_eps_spanner`, `exists_planar_bichromatic_three_add_eps_spanner_all` |
| [`Multichromatic.lean`](Papers/arxiv_2607_10062/Multichromatic.lean) | Sec. 2.6 (`ssec:multichromatic`, `lem:genstretch`) | `multiTile`, `multiTileNeighborhood`, `multiPairEdges`, `multiSpanner`, `multiSpanner_isSpanner` |
| [`MultiSparsity.lean`](Papers/arxiv_2607_10062/MultiSparsity.lean) | Sec. 2.6 (`ssec:multichromatic` sparsity) | `card_multiAngleSet_le`, `multi_type1_scale_gap`, `multi_type1_edges_card_le`, `multi_type2_anchor_bound`, `multi_type2_edges_card_le`, `card_multiSpanner_edges_le`, `exists_planar_multichromatic_three_add_eps_spanner`, `exists_planar_multichromatic_three_add_eps_spanner_all`, `literal_multi_case3_diam_counterexample` |
| [`HigherDimTiles.lean`](Papers/arxiv_2607_10062/HigherDimTiles.lean) | Sec. 2.6 (`ssec:dspace` tilings & net) | `deltaD`, `alignFirstAxis`, `dTile`, `dTileNeighborhood`, `directionNet`, `card_directionNet_bound`, `spacing_lemma_d` |
| [`HigherDimSpanner.lean`](Papers/arxiv_2607_10062/HigherDimSpanner.lean) | Sec. 2.6 (`ssec:dspace` spanner & stretch) | `dSpaceSpanner`, `dSpaceSpanner_le_multipartitePointGraph`, `dSpaceSpanner_isSpanner` |
| [`HigherDimSparsity.lean`](Papers/arxiv_2607_10062/HigherDimSparsity.lean) | Sec. 2.6 (`ssec:dspace` sparsity) | `card_dSpaceSpanner_edges_le`, `exists_dspace_three_add_eps_spanner`, `exists_dspace_three_add_eps_spanner_all`, `exists_dspace_bichromatic_three_add_eps_spanner`, `exists_dspace_bichromatic_three_add_eps_spanner_all` |
| [`PlanarLowerBoundLemmas.lean`](Papers/arxiv_2607_10062/PlanarLowerBoundLemmas.lean) | Sec. 3 (`lem:onethree`, `lem:y9h`, `obs:height`) | `IsUnitSquareOppositeSides`, `bipartite_walk_length_one_or_three`, `walk_vert_y_dist_lt_three_mul`, `lbCount`, `lbBasicRed`, `lbBasicBlue`, `card_lbBasicRed_Ico_ge`, `card_lbBasicRed_Icc_le`, `literal_obs_height_counterexample` |
| [`PlanarLowerBound.lean`](Papers/arxiv_2607_10062/PlanarLowerBound.lean) | Sec. 3.1 (`lem:manym`, `lem:Ei`, `cor:basic`, `thm:LB`) | `lbH`, `lbT`, `lbTau`, `lbMaxLevel`, `lbMaxLevel_omega`, `lbEdgeLevel`, `card_lbEdgeLevel_ge`, `planar_lb_basic`, `exists_planar_bichromatic_three_add_eps_spanner_lower_bound` |
| [`PlanarTight.lean`](Papers/arxiv_2607_10062/PlanarTight.lean) | Sec. 3.2 (`pro:tight`) | `tightCount`, `tightRed`, `tightBlue`, `tightSpanner`, `tightSpanner_isSpanner`, `card_tightSpanner_edges_le`, `exists_planar_tight_opposite_sides_three_add_eps_spanner` |
| [`SteinerLowerBound.lean`](Papers/arxiv_2607_10062/SteinerLowerBound.lean) | Sec. 4.1 (`thm:SteinerLB`) | `steinerLBRed`, `steinerLBBlue`, `one_lt_dist_steinerLB`, `two_lt_walkWeight_steinerLB_same_color`, `exists_steiner_two_sub_eps_lower_bound` |
| [`SteinerSpanner.lean`](Papers/arxiv_2607_10062/SteinerSpanner.lean) | Sec. 4.2 (`ssec:SteinerUB` construction & stretch) | `SteinerVertex`, `steinerEmbed`, `steinerPairType1Edges`, `steinerPairType2Edges`, `steinerSpanner`, `steinerWeight`, `steinerSpanner_isBipartite`, `steinerSpanner_noncontracting`, `steinerSpanner_isBipartiteSteinerSpanner`, `literal_steiner_spanner_counterexample` |
| [`SteinerSparsity.lean`](Papers/arxiv_2607_10062/SteinerSparsity.lean) | Sec. 4.2 (`thm:Steiner` sparsity & main theorem) | `steiner_type1_edges_card_le`, `steiner_type2_edges_card_le`, `card_steinerSpanner_edges_le`, `exists_planar_bichromatic_steiner_two_add_eps_spanner`, `exists_planar_bichromatic_steiner_two_add_eps_spanner_all` |
| [`OneDimThreeSpanner.lean`](Papers/arxiv_2607_10062/OneDimThreeSpanner.lean) | Sec. 5 (`onedim.tex`, `prop:3`) | `oneDimThreeSpanner`, `card_oneDimThreeSpanner_edges_le`, `oneDimThreeSpanner_isSpanner`, `exists_oneDim_three_spanner`, `bose_lower_bound_oneDim` |
| [`OneDimMST.lean`](Papers/arxiv_2607_10062/OneDimMST.lean) | Sec. 5 (`onedim.tex`, `prop:1D` upper bound) | `IsMinBichromaticSpanningTree`, `exists_minBichromaticSpanningTree`, `oneDim_mst_is_seven_spanner` |
| [`OneDimMSTLowerBound.lean`](Papers/arxiv_2607_10062/OneDimMSTLowerBound.lean) | Sec. 5 (`onedim.tex`, `prop:1D` lower bound) | `oneDim_mst_stretch_lower_bound` |

## Formalization Notes

This section documents mathematical discrepancies and parameter refinements encountered when formalizing *Bichromatic Geometric Spanners* (`arXiv:2607.10062v2`) in Lean 4. Each statement-level discrepancy (#1, #2, #4, #5, #6, #7) is paired with a formal counterexample theorem and a proved repair; #3 records the induced Type-1 scale-gap adjustment under `μ = 11`.

### 1. Section 2.1 (`lemma:spacing`): Fixed Column Offset

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:259-265`, Section 2.1, `subsec:tiling`, `lemma:spacing`)**: States a fixed horizontal column offset `i + μ + 1` (`10` when `μ = 9`) rather than `s ∈ {μ, μ + 1}`. (In `v2`, `arxiv-main.tex:244` already defines the shifted tiling with vertical translation `(0, δ / 2)`.)
- **Counterexample**: [`literal_spacing_counterexample`](Papers/arxiv_2607_10062/Tiling.lean) constructs `a = mkR2 (1 / 10000) 0` and `b = mkR2 (902 / 100) 0` for `ε = 7 / 100` and `μ = 9`, proving that no discrete angle `θ`, scale `p`, and tile indices `i, j` place `a` and `b` at horizontal column offset `10` in either `tile` or `shiftedTile`.
- **Repair**: [`spacing_lemma`](Papers/arxiv_2607_10062/Tiling.lean) holds for all `1 ≤ μ ≤ 14` with `s ∈ {μ, μ + 1}` across `tile` and `shiftedTile`.

### 2. Sections 2.2–2.3 (`subsec:construct`, `lem:stretch`): Column Offsets and `μ = 11`

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:296-465`, Sections 2.2–2.3)**: Uses `μ = 9` with fixed column offset `i + 10` across `T_{θ, λ}` and `T'_{θ, λ}`. Under `eq:scale` and `s ∈ {9, 10}`, horizontal separation can be `8 λ` rather than `9 λ`; moreover, in `eq:case2`, `r ∈ T(i, j)` and `b* ∈ N(i + 10, j)` span horizontal width `12` (`(i + 11) - (i - 1)`, miscounted as `11`), so even `μ = 10` (`s = 11`, separation `9 λ`) yields a Case 2 bound `(28 + 47 ε / 7) λ > (3 + ε) · 9 λ` for small `ε`.
- **Counterexample**: [`literal_spanner_counterexample`](Papers/arxiv_2607_10062/PlanarSpanner.lean) shows that for `ε = 7 / 100`, `R = {mkR2 (1 / 10000) 0}`, and `B = {mkR2 (902 / 100) 0}`, `bichromaticSpannerLiteral R B ε = ⊥` (even when summing over both unshifted and shifted tiles at `μ = 9`, offset `10`) and fails to be a `(3 + ε)`-spanner of `bipartitePointGraph R B`.
- **Repair**: [`bichromaticSpanner`](Papers/arxiv_2607_10062/PlanarSpanner.lean) and [`bichromaticSpanner_isSpanner`](Papers/arxiv_2607_10062/PlanarStretch.lean) include both unshifted and half-height shifted tilings, offsets `s ∈ {11, 12}`, and `μ = 11` (giving `10 λ` horizontal separation, where the worst-case Case 2 `(29 + 47 ε / 7) λ` and Case 3 `(27 + 81 ε / 14) λ` bounds are both at most `(3 + ε) · 10 λ`).

### 3. Section 2.4 (`lem:type1-pre`): Type-1 Scale-Gap Adjustment under `μ = 11`

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:486-501`, Section 2.4, `lem:type1-pre`)**: Under `μ = 9` (`γ = 3^{1/11}`), concludes `p' < p + 26` (`3^{26/11} > 13`). Under the repaired `μ = 11` (`γ = 3^{1/13}`), the corresponding window has horizontal span `14 λ` and requires `γ^Δ ≥ 15`.
- **Repair**: [`planar_type1_scale_gap`](Papers/arxiv_2607_10062/PlanarSparsity.lean) establishes `p' < p + 33` (`3^{33} > 15^{13}`) for `μ = 11`, yielding [`planar_type1_edges_card_le`](Papers/arxiv_2607_10062/PlanarSparsity.lean).

### 4. Section 2.5 (`ssec:runtime`): Augmented Nonatree Depth Bound

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:587`, Section 2.5, `ssec:runtime`)**: Asserts that every active Type-2 tile node lies within depth `≤ 5` below some anchor of the compressed nonatree. Two closely spaced opposite-color points can instead share an unbranched single-child chain of length greater than `5` before reaching a branching or root anchor.
- **Counterexample**: [`literal_runtime_depth_counterexample`](Papers/arxiv_2607_10062/PlanarMain.lean) constructs a 5-point disjoint bichromatic set at `ε = 1 / 2`, `θ = 0`, `shift = false`, `σ = 0` in which the Type-2 active node `w = (0, (3^9, 1))` has `isType2Pair2D R B ε false 0 0 (3^9) 1 11`, yet `ancIter2D false m w` is non-anchor for every `m ≤ 9` and first reaches an anchor at depth `10 > 5`.
- **Repair**: Defining `augmentedNonatree2D` to retain canonical active Type-2 nodes [`activeType2Nodes2D`](Papers/arxiv_2607_10062/PlanarMain.lean) on `tileNodes2D` alongside depth-`≤ 4` descendants of anchors ensures every Type-2 edge pair's endpoints are retained ([`mem_augmentedNonatree2D_of_type2PairEdges`](Papers/arxiv_2607_10062/PlanarMain.lean)) while preserving the linear `O(n)` node-count bound in [`card_activeType2Nodes2D_le`](Papers/arxiv_2607_10062/PlanarMain.lean) (`≤ 2368 * (R ∪ B).card`) and [`card_augmentedNonatree2D_activeType2_le`](Papers/arxiv_2607_10062/PlanarMain.lean) (`≤ 61416 * (R ∪ B).card` per phase and shift).

### 5. Section 2.6 (`ssec:multichromatic`, Case 3b): `3 × 3` Neighborhood Width and `μ = 14`

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:592,647`, Section 2.6, `ssec:multichromatic`, Case 3b)**: Sets `μ = 12` (`s = 13`, with `3 diam(T) = √(3^2 + (3δ)^2)` at `:647`). Under `s ∈ {μ, μ + 1}`, `μ = 12` only guarantees `11 λ` separation at `s = 12`, and the `3 × 3` tile neighborhoods `N(i, j)` and `N(i + 13, j)` span horizontal width `(i + 14) - (i - 2) = 16` (`(15 + 9 ε / 14) + 7 (3 + ε) (1 + ε / 14) > 11 (3 + ε)` at `ε = 1 / 10` for `s = 12`, and `(16 + 9 ε / 14) + 7 (3 + ε) (1 + ε / 14) > 12 (3 + ε)` for `s = 13` and even `μ = 13`).
- **Counterexample**: [`literal_multi_case3_diam_counterexample`](Papers/arxiv_2607_10062/MultiSparsity.lean) exhibits `mkR2 (-2) 0 ∈ multiTileNeighborhood false ε 0 1 0 0` and `mkR2 14 0 ∈ multiTileNeighborhood false ε 0 1 13 0` at distance `16` for all `0 < ε < 1`, and verifies the Case 3b excesses at `ε = 1 / 10` for `s ∈ {12, 13, 14}`.
- **Repair**: [`multiSpanner`](Papers/arxiv_2607_10062/Multichromatic.lean), [`multiSpanner_isSpanner`](Papers/arxiv_2607_10062/Multichromatic.lean), [`exists_planar_multichromatic_three_add_eps_spanner`](Papers/arxiv_2607_10062/MultiSparsity.lean), and [`exists_planar_multichromatic_three_add_eps_spanner_all`](Papers/arxiv_2607_10062/MultiSparsity.lean) take `μ = 14` and `s ∈ {14, 15}` (yielding `13 λ` separation and bridge span `≤ 18`).

### 6. Section 3.1 (`obs:height`): Strip Density Floor Equality

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:732-734`, Section 3.1, `obs:height`)**: Asserts that every horizontal strip `[0, 1] × I` of height `h` contains exactly `⌊h / (3 √ε)⌋` red points (and likewise blue points). For `ε = 1 / 100` (`3 √ε = 3 / 10`, `⌊1 / (3 √ε)⌋ = 3`), no 3-point set on `{0} × [0, 1]` can contain exactly `1` point in every closed subinterval of length `3 / 10`.
- **Counterexample**: [`literal_obs_height_counterexample`](Papers/arxiv_2607_10062/PlanarLowerBoundLemmas.lean) proves that at `ε = 1 / 100`, no 3-element subset `R ⊆ {0} × [0, 1]` satisfies `(R.filter (fun r ↦ a ≤ r 1 ∧ r 1 ≤ b)).card = ⌊(b - a) / (3 √(1 / 100))⌋` for all `0 ≤ a ≤ b ≤ 1`.
- **Repair**: Midpoint-spaced points `lbBasicRed` and `lbBasicBlue` (with `m = lbCount ε = ⌊1 / (3 √ε)⌋` points per side) satisfy sharp strip density bounds `⌊m (b - a)⌋ ≤ |R ∩ ([0, 1] × [a, b))| ≤ |R ∩ ([0, 1] × [a, b])| ≤ ⌊m (b - a)⌋ + 1` ([`card_lbBasicRed_Ico_ge`](Papers/arxiv_2607_10062/PlanarLowerBoundLemmas.lean), [`card_lbBasicRed_Icc_ge`](Papers/arxiv_2607_10062/PlanarLowerBoundLemmas.lean), [`card_lbBasicRed_Icc_le`](Papers/arxiv_2607_10062/PlanarLowerBoundLemmas.lean)), which suffice for `lem:Ei`, `cor:basic`, and `thm:LB`.

### 7. Section 4.2 (`ssec:SteinerUB`, `thm:Steiner`): Fixed Offset and `μ = 14`

- **Compiled claim (`arXiv:2607.10062v2`, `arxiv-main.tex:993-1066`, Section 4.2, `ssec:SteinerUB`)**: Uses `μ = 12` and fixed column offset `i + 13`. Under `lemma:spacing`, `μ = 12` permits column offset `s = 12` (horizontal separation `11 λ`), where fixed offset `i + 13` misses point pairs and Case 3 can require bridge length `> (2 + ε) · 11` for small `ε` (e.g., `23 > (2 + 1 / 20) * 11`).
- **Counterexample**: [`literal_steiner_spanner_counterexample`](Papers/arxiv_2607_10062/SteinerSpanner.lean) proves that for `ε = 7 / 100`, `R = {mkR2 (1 / 10000) 0}`, and `B = {mkR2 (1201 / 100) 0}`, no `(shift, θ, p, i, j)` makes both `genTile shift ε θ (scaleFactor 12 p) i j` and `(i + 13) j` nonempty, and verifies `(23 : ℝ) > (2 + 1 / 20) * 11`.
- **Repair**: [`steinerSpanner`](Papers/arxiv_2607_10062/SteinerSpanner.lean), [`steinerSpanner_isBipartiteSteinerSpanner`](Papers/arxiv_2607_10062/SteinerSpanner.lean), [`exists_planar_bichromatic_steiner_two_add_eps_spanner`](Papers/arxiv_2607_10062/SteinerSparsity.lean), and [`exists_planar_bichromatic_steiner_two_add_eps_spanner_all`](Papers/arxiv_2607_10062/SteinerSparsity.lean) take `μ = 14` and `s ∈ {14, 15}`, achieving both bipartite noncontraction and `(2 + ε)`-stretch with `O(√(1 / ε) · n)` edges.
