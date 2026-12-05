# Swapping Compatible Words (`arXiv:2610.31967v1`)

## Source & Attribution

- **Title**: *Swapping Compatible Words*
- **Author(s)**: Ramin Naimi
- **Copyright**: Copyright © 2026 Ramin Naimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.31967v1 (`arXiv:2610.31967v1`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory contains a complete, `0`-`sorry` Lean 4 formalization of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967v1`), inside `namespace Papers.arxiv_2610_31967`,
proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Words over an arbitrary alphabet `A : Type*` are represented canonically as `List A`, with 0-based
half-open contiguous slices `wordSlice w i j := (w.take j).drop i`. Every compiled definition,
lemma, observation, and theorem of `WS-arxiv-2026-10-22.tex` is formalized (the three `\formyself`
blocks at lines 1772–1824, 6515–6547, and 6565–6613—including the unused Lemma 4—are suppressed in
TeX via `\newcommand{\formyself}[1]{}` at line 136). Seven source edge-case discrepancies
discovered during formalization are documented with explicit machine-checked counterexample
theorems and sharp repairs in [Formalization Notes](#formalization-notes).

---

## Module Architecture

The formalization is organized into 21 modules re-exported by `Papers/arxiv_2610_31967.lean`:

| Module | Description |
| :--- | :--- |
| `Basic.lean` | Contiguous slices, powers, merges, `{p, q}`-borders, compatibility, `pflp`/`sflp`/`flp`/`mflp`, 2-way borders, and unifixes (Section 2). |
| `Patterns.lean` | Compatible borders (Lemma 1), 2-Pattern (Lemma 2), 4-Pattern (Lemma 3), and Unifix lemmas (Lemmas 5–6, Section 3). |
| `PositionedWords.lean` | Positioned slices (`IsSliceAt`), overlap/intersection/containment relations, `spanInter`, `spanBetween`, and `{p, q}`-swaps (`IsPqSwap`). |
| `AlternatingPeriods.lean` | Alternating period powers, `TwoPeriodSwapSymm`, `FourPeriodAny`, and swap-symmetry of 4-patterns (`four_pattern_swapSymm`). |
| `Overlaps.lean` | Self-border and cross-border overlap equations (Lemmas 13–14) and empty-`b` counterexamples (Section 4). |
| `SuffixSequences.lean` | `{p, q}`-suffix sequences, flips, complementary sequences, tightness, Lemmas 7–10, and strict-inequality counterexample (Sections 2 & 3). |
| `Swap.lean` | Positioned suffix-sequence elements, subwords in `{p, q}` inside `Y_C` (Lemma 11), and the Swap Lemma (Lemma 12, Section 3). |
| `PrefixSequences.lean` | Reversal duality `revWordSeq`, `{p, q}`-prefix sequences, mutations, tightness, and Lemma 21 (`IsTightSufSeq.flip`, `IsTightPreSeq.flip`). |
| `AffixCoflip.lean` | Unified `{p, q}`-affix sequences (`IsAffixSeq`, `IsTightAffixSeqAt`), minimal tight extensions, and coflipping (`SlicesCoflip`, `AffixSeqsCoflip`, `AllowsCoflips`, `AllowsTightCoflips`). |
| `Tripartitions.lean` | `{p, q}`-tripartitions, dual tripartitions, bridges, dual bridges, tunnels, capped/extendable/capped-bridged/blocked sequences, and Lemmas 23–24. |
| `SufSeqCoflip.lean` | Coflipping of same-polarity affix sequences (Lemma 17) and element-containment coflipping (Lemma 18, Section 5). |
| `BetaFlipBounds.lean` | Shift bounds, decomposition helpers, and Step 1 (`|v| < |β|` impossibility) of the `β`-Flip Lemma (Section 4). |
| `BetaFlipSteps.lean` | Steps 2 and 3 of the `β`-Flip Lemma (`|β| ≤ |v|` and `|γ| = |l_α| < |α|`, Section 4). |
| `Bridges.lean` | Full `β`-Flip Lemma (Lemma 15), Dual Bridge Lemma (Lemma 16 + nil-`β` counterexample), Coflip-or-Tunnel (Lemma 19), and Lemma 20 (Sections 4 & 5). |
| `OverlappingBridges.lean` | Lemma 22 (+ non-tight counterexample), `bridgeFlipGap`, bridge-independence for overlapping bridges (Lemma 25 + non-dual counterexample, Section 6). |
| `Blocked.lean` | `HasNoAffixSeq` and Lemma 26 parts (a)/(b)/dual (+ non-tight counterexample, Section 6). |
| `BridgeFlipCapped.lean` | Non-extendability and non-dual cappedness after bridge-flipping (Lemma 27 Steps 1–2, Section 6). |
| `CappedBridged.lean` | Dual cappedness after bridge-flipping (Lemma 27 Step 3) and Lemma 28 parts (a)/(b) + round-trip `bridge_after_bridgeFlipGap` (Section 6). |
| `Islands.lean` | Word domain `InWordDomain`, islands (`IsIsland`, `flipIsland`), island covering (`exists_island_covering`), span uniqueness (`IsIsland.eq_span_of_intersect`), and `wordFlip` + `wordFlip_reverse` (Section 7.1). |
| `IslandFlip.lean` | Island bridges (`IsIslandBridge`), Observation (`L6334–6344`), Lemma 30 (`IsIsland.wordFlip`), and unconditional swap theorem `wordFlip_isPqSwap` (Section 7.1). |
| `MainTheorem.lean` | Repaired Lemma 31, `wordFlip_involutive_of_allowsTightCoflips`, `InBijectionDomain`, `main_theorem_no_dual`/`wordFlipPermOfNoDual`, `main_theorem`/`wordFlipEquiv` (Theorem 29), and `everypqas_and_wordDomain_counterexample` (Section 7.2). |

---

## Complete TeX ↔ Lean Correspondence Table

| Source Item (`WS-arxiv-2026-10-22.tex`) | Lines | Lean Declaration(s) (`Papers.arxiv_2610_31967`) | Module |
| :--- | :--- | :--- | :--- |
| Definitions: borders, similarity, border-commuting, compatibility | L484–555 | `IsBorder`, `IsProperBorder`, `IsAnyBorder`, `IsSimilar`, `BorderCommutes`, `IsCompatible` | `Basic.lean` |
| Definitions: `pflp`, `sflp`, 2-way border, `flp`, `mflp`, unifix | L556–620, L1860–1890 | `pflp`, `sflp`, `IsTwoWayBorder`, `flp`, `mflp`, `IsUnifix` | `Basic.lean` |
| Definitions: `{p, q}`-swap, suffix/prefix/affix sequences, flips, complementary seq, tightness | L621–922 | `IsPqSwap`, `IsSufSeq`, `flipSufSeq`, `compSeq`, `IsTightSufSeq`, `IsPreSeq`, `flipPreSeq`, `IsTightPreSeq`, `IsAffixSeq` | `PositionedWords.lean`, `SuffixSequences.lean`, `PrefixSequences.lean`, `AffixCoflip.lean` |
| Definitions: `{p, q}`-tripartition, dual tripartition, bridge, dual bridge, tunnel, capped, extendable, capped-bridged, blocked | L923–1370, L4895–4935, L5235–5310 | `IsTripartition`, `IsDualTripartitionWith`, `HasDualTripartition`, `IsBridge`, `IsDualBridgeWith`, `IsTunnelWith`, `IsCappedSufSeq`, `IsCappedPreSeq`, `IsExtendableSufSeq`, `IsCappedBridgedWith`, `IsBlockedSufSeq`, `IsBlockedPreSeq` | `Tripartitions.lean` |
| Definitions: coflipping, allows coflips | L1255–1345, L5195–5206 | `SlicesCoflip`, `WordsCoflipAt`, `AffixSeqsCoflip`, `AllowsCoflips`, `AllowsTightCoflips` | `AffixCoflip.lean` |
| Lemma 1 (`lem-compatibleBorders`) | L1410–1464 | `IsCompatible.isCompatible_border` | `Patterns.lean` |
| Lemma 2: 2-Pattern Lemma (`lem-2-pattern`) | L1519–1582 | `two_pattern_lemma` | `Patterns.lean` |
| Lemma 3: 4-Pattern Lemma (`lem-4-pattern`) | L1679–1763 | `four_pattern_lemma`, `four_pattern_swapSymm` | `Patterns.lean`, `AlternatingPeriods.lean` |
| Lemma 5: Unifix Lemma (`lem-unifix`) | L1895–2215 | `isUnifix_of_border` | `Patterns.lean` |
| Lemma 6: Second Unifix Lemma (`lem-2ndUnifix`) | L2266–2309 | `isUnifix_of_border_right` | `Patterns.lean` |
| Lemma 7 (`lem-xjyj`) | L2459–2549 | `IsSufSeq.compWord_isAnyBorder`, `IsSufSeq.compWord_isSuffix_prev`, `IsSufSeq.compOverlap_isUnifix` | `SuffixSequences.lean` |
| Lemma 8 (`lem-aboutxj`) | L2575–2654 | `IsSufSeq.about_compWord` | `SuffixSequences.lean` |
| Lemma 9 (`lem-flipSufSeqIsSufSeq`) | L2667–2688 | `IsSufSeq.flip`, `IsPreSeq.flip`, `IsAffixSeq.flip` | `SuffixSequences.lean`, `PrefixSequences.lean`, `AffixCoflip.lean` |
| Lemma 10: Mutation Lemma (`lem-mutation`) | L2716–2746 | `IsSufSeq.mutation`, `IsPreSeq.mutation` | `SuffixSequences.lean`, `PrefixSequences.lean` |
| Lemma 11 (`lem-tInsideYcc-v2`) | L2806–2921 | `IsSufSeq.tInsideYcc_overlap`, `IsSufSeq.tInsideYcc_inside`, `IsSufSeq.tInsideYcc_pairInside` | `Swap.lean` |
| Lemma 12: Swap Lemma (`lem-swap`) | L2943–3059 | `IsSufSeq.swap`, `IsPreSeq.swap`, `IsAffixSeq.swap` | `Swap.lean`, `PrefixSequences.lean`, `AffixCoflip.lean` |
| Lemma 13 (`lem-OLOL-selfborder`) | L3133–3171 | `overlap_self_border` (+ `overlap_self_border_counterexample`) | `Overlaps.lean` |
| Lemma 14 (`lem-OLOL-crossborder`) | L3270–3357 | `overlap_cross_border`, `overlap_twoWay_borders` (+ `overlap_cross_border_counterexample`) | `Overlaps.lean` |
| Lemma 15: `β`-Flip Lemma (`lem-betaflip`) | L3390–4519 | `beta_flip_lemma`, `beta_flip_lemma_borders` | `Bridges.lean` |
| Lemma 16: Dual Bridge Lemma (`lem-dualbridge`) | L4527–4599 | `dual_bridge_iff`, `IsDualBridgeWith.exists_slice`, `dual_bridge_of_slice`, `IsDualBridgeWith.eq_of_slice` (+ `dualBridge_counterexample_nil_beta`) | `Bridges.lean` |
| Lemma 17 (`lem-SufSeqsCoflip`) | L4659–4789 | `sufSeqs_coflip`, `preSeqs_coflip` | `SufSeqCoflip.lean` |
| Lemma 18 (`lem-coflipIfInside`) | L4804–4825 | `coflip_of_elem_inside_prefix`, `coflip_of_elem_inside_suffix` | `SufSeqCoflip.lean` |
| Lemma 19 (`lem-coflipORtunnel`) | L4942–5141 | `coflip_or_tunnel` | `Bridges.lean` |
| Lemma 20 (`lem-coflipIfNoTripartition`) | L5209–5227 | `allowsCoflips_of_not_hasDualTripartition` | `Bridges.lean` |
| Lemma 21 (`lem-tightAfterFlip`) | L5322–5347 | `IsTightSufSeq.flip`, `IsTightPreSeq.flip`, `IsTightAffixSeq.flip` (+ `tightSufSeq_strict_ineq_counterexample`) | `PrefixSequences.lean`, `AffixCoflip.lean`, `SuffixSequences.lean` |
| Lemma 22 (`lem-betaCleanOrBridge`) | L5361–5396 | `beta_clean_or_bridge` (+ `betaCleanOrBridge_counterexample_nonTight`) | `OverlappingBridges.lean` |
| Lemma 23 (`lem-counterpartIsDualpqbridge`) | L5410–5469 | `IsDualTripartitionWith.counterpart`, `IsDualTripartitionWith.eq_of_beta_ne_nil`, `IsDualTripartitionWith.not_flip_isDualTripartition_of_ne` | `Tripartitions.lean` |
| Lemma 24 (`lem-BridgeAfterFlip`) | L5486–5526 | `IsBridge.flip`, `IsDualBridgeWith.counterpart` | `Tripartitions.lean` |
| Lemma 25 (`lem-overlappingBridges`) | L5541–5567 | `IsBridge.mflp_eq_of_beta_eq`, `IsBridge.isDualBridge_iff_of_beta_eq`, `IsDualBridgeWith.eq_bridge_of_beta_eq`, `IsBridge.bridgeFlipGap_eq_of_beta_eq` (+ `overlappingBridges_counterexample`) | `OverlappingBridges.lean` |
| Lemma 26 (`lem-blockedAfterYZFlip`) | L5598–5758 | `blocked_after_yz_flip`, `blocked_after_y_flip`, `blocked_after_z_flip` (+ `blockedAfterFlip_counterexample_nonTight`) | `Blocked.lean` |
| Lemma 27 (`lem-IsolatedAfterBridgeFlip`) | L5790–5991 | `capped_after_bridge_flip_nondual`, `capped_after_bridge_flip_dual`, `capped_after_bridge_flip` | `BridgeFlipCapped.lean`, `CappedBridged.lean` |
| Lemma 28 (`lem-bridgeAfterbridgeflip`) | L6020–6128 | `bridge_after_bridge_flip_nondual`, `bridge_after_bridge_flip_dual`, `bridge_after_bridgeFlipGap` | `CappedBridged.lean` |
| Definitions: `W(p, q)`, islands, Word Flip `Φ`, island bridge | L6195–6283, L6326–6330 | `InWordDomain`, `IsIsland`, `flipIsland`, `exists_island_covering`, `wordFlip`, `IsIslandBridge` | `Islands.lean`, `IslandFlip.lean` |
| Lemma 30 (`lem-islandFlipIsIsland`) | L6298–6314 | `IsIsland.wordFlip`, `IsIsland.wordFlip_of_inWordDomain` | `IslandFlip.lean` |
| Observation (`Φ(w) = w` outside islands and island bridges) | L6334–6344 | `wordFlip_slice_eq_of_no_island_no_bridge`, `wordFlip_slice_eq_of_no_island_ge_p` | `IslandFlip.lean` |
| Lemma 31 (`lem-everypqasIsAccountedFor`) | L6354–6389 | `tightAffixSeq_accounted_for`, `tightAffixSeq_accounted_for_of_not_hasDualTripartition` (+ `everypqas_and_wordDomain_counterexample`) | `MainTheorem.lean` |
| Theorem 29: Main Theorem (`thm-main`) | L6203–6214, L6417–6494 | `wordFlip_isPqSwap`, `wordFlip_involutive_of_allowsTightCoflips`, `main_theorem_no_dual`, `wordFlipPermOfNoDual`, `InBijectionDomain`, `inBijectionDomain_maximal`, `main_theorem`, `wordFlipEquiv` (+ `everypqas_and_wordDomain_counterexample`) | `IslandFlip.lean`, `MainTheorem.lean` |

## Formalization Notes

During the line-by-line Lean 4 formalization of Ramin Naimi, *Swapping compatible words*
(`WS-arxiv-2026-10-22.tex`, `arXiv:2610.31967v1`), seven mathematical
edge-case discrepancies in the source text were identified. Every discrepancy is verified by an
explicit, machine-checked public counterexample theorem in `namespace Papers.arxiv_2610_31967`
and accompanied by the sharp mathematical repair needed for the downstream theory.

---

### 1. Lemma 13 (`lem-OLOL-selfborder`, `WS-arxiv-2026-10-22.tex`, lines 3133–3144)

- **Source statement**: For the self-border overlap configuration of $x, y$ with $z$ along overlap
  $a$ and overlap/border $b$ (allowing $b = \emptyset$), the lemma asserts the biconditional
  $|b| = 0 \iff |x| + |y| = |z|$ alongside the self-border conclusions.
- **Discrepancy**:
  1. Line 3142 omits the hypothesis $a \ne \emptyset$ (which the proof at line 3150 explicitly
     uses).
  2. When $b = \emptyset$ and $a \ne \emptyset$, the forward implication
     $b = \emptyset \implies |x| + |y| = |z|$ fails in general, whereas the reverse implication
     $|x| + |y| = |z| \implies b = \emptyset$ holds.
- **Lean counterexample**: `Papers.arxiv_2610_31967.overlap_self_border_counterexample`
  (`Papers/arxiv_2610_31967/Overlaps.lean`):
  with $z = [0, 0, 0, 0]$, $x = [0, 0]$, $y = [0, 0, 0]$, and $b = []$, all self-border overlap
  hypotheses (including $a \ne []$) hold yet $|x| + |y| = 5 \ne 4 = |z|$.
- **Sharp repair**: `Papers.arxiv_2610_31967.overlap_self_border` adds `a ≠ []` and proves the
  valid direction `x.length + y.length = z.length → b = []`, which suffices for all downstream
  uses.

---

### 2. Lemma 14 (`lem-OLOL-crossborder`, `WS-arxiv-2026-10-22.tex`, lines 3270–3280)

- **Source statement**: For the cross-border overlap configuration of $x, y$ with $z$ along nonempty
  overlap $a$ and overlap/border $b$ (allowing $b = \emptyset$), the lemma asserts the biconditional
  $b = \emptyset \iff |x| + |y| = |z|$ alongside the cross-border conclusions.
- **Discrepancy**: As in Lemma 13 (`lem-OLOL-selfborder`), the forward implication
  $b = \emptyset \implies |x| + |y| = |z|$ fails in general, whereas the reverse implication
  $|x| + |y| = |z| \implies b = \emptyset$ holds.
- **Lean counterexample**: `Papers.arxiv_2610_31967.overlap_cross_border_counterexample`
  (`Papers/arxiv_2610_31967/Overlaps.lean`):
  with $z = [0, 1, 0, 1]$, $x = [0, 1, 0]$, $y = [0, 1]$, and $b = []$, all cross-border overlap
  hypotheses hold yet $|x| + |y| = 5 \ne 4 = |z|$.
- **Sharp repair**: `Papers.arxiv_2610_31967.overlap_cross_border` and
  `Papers.arxiv_2610_31967.overlap_twoWay_borders` prove the valid direction
  `x.length + y.length = z.length → b = []` together with the cross-border conclusions, which
  suffices for all downstream uses.

---

### 3. Strict 1-based boundary inequality in tightness (`WS-arxiv-2026-10-22.tex`, line 852)

- **Source definition**: Line 852 defines a $\{p, q\}$-suffix sequence $Y = (y_0, \dots, y_n)$ to
  be tight if, for each $j \in \{1, \dots, n\}$, there is no $t \in \{p, q\}$ inside
  $\sflp{y}_0 \cdots \sflp{y}_{j-1} y_j$ with
  $\mathrm{beg}(t) < \mathrm{beg}(y_j) < \mathrm{end}(t) < \mathrm{end}(y_j)$.
- **Discrepancy**: In 1-based inclusive indexing, a subword $t \in \{p, q\}$ overlapping $y_j$ in
  a single letter has $\mathrm{beg}(y_j) = \mathrm{end}(t)$, which is excluded by the strict
  inequality $\mathrm{beg}(y_j) < \mathrm{end}(t)$. This misclassifies the paper's own non-tight
  example $Y_2 = (111, 22)$ (for $p = 111$, $q = 222$, immediately following line 852) as "tight",
  and causes Lemma 21 (`lem-tightAfterFlip`) to fail under the literal strict inequality. The
  intended condition is 1-based $\mathrm{beg}(t) < \mathrm{beg}(y_j) \le \mathrm{end}(t) < \mathrm{end}(y_j)$,
  corresponding in 0-based half-open intervals to
  `i < prefFlip.length ∧ prefFlip.length < i + t.length ∧ i + t.length < (prefFlip ++ y_j).length`.
- **Lean counterexample**: `Papers.arxiv_2610_31967.tightSufSeq_strict_ineq_counterexample`
  (`Papers/arxiv_2610_31967/SuffixSequences.lean`):
  for $p = [1, 1, 1]$, $q = [2, 2, 2]$, and $Y = [[1, 1, 1], [2, 2]]$, the subword $t = [2, 2, 2]$
  inside $\sflp{y}_0 y_1 = [2, 2, 2, 2, 2]$ at 0-based index `i = 1` overlaps $y_1 = [2, 2]$ in 1
  letter (1-based $\mathrm{beg}(y_1) = 4 = \mathrm{end}(t)$), so $Y$ would be classified as tight
  under the strict 1-based inequality $\mathrm{beg}(y_j) < \mathrm{end}(t)$ even though $Y$ is the
  paper's canonical non-tight example.
- **Sharp repair**: `Papers.arxiv_2610_31967.IsTightSufSeq` and `IsTightPreSeq` use exact
  0-based half-open intersection
  `i < prefFlip.length ∧ prefFlip.length < i + t.length ∧ i + t.length < w.length`, under which
  `IsTightSufSeq.flip` (Lemma 21, `lem-tightAfterFlip`) holds unconditionally.

---

### 4. Dual Bridge Lemma 16 (`lem-dualbridge`) when $\beta = \emptyset$ (`WS-arxiv-2026-10-22.tex`, lines 4527–4538)

- **Source statement**: Suppose $\{p, q\}$ is compatible and $(\alpha, \beta, \gamma)$ is a bridge
  from $Y$ to $Z$. There is $t \in \{p, q\}$ inside $Y'_C \breve{\beta} Z'_C$ intersecting both
  $Y'_C$ and $Z'_C$ iff $(\alpha, \beta, \gamma)$ is a dual bridge (and $t$ is unique).
- **Discrepancy**: The definitions of `{p, q}`-tripartition (`L1147`) and bridge (`L1184`) permit
  $\beta = \emptyset$ (provided $\alpha \ne \bar{\alpha}$ and $\gamma \ne \bar{\gamma}$), whereas
  the proof of Lemma 16 (`lem-dualbridge`, `L4558`) invokes the $\beta$-Flip Lemma (Lemma 15,
  `lem-betaflip`, `L3398`), which requires $\beta \ne \breve{\beta}$ (hence $\beta \ne \emptyset$).
  When $\beta = \emptyset$, the forward implication fails.
- **Lean counterexample**: `Papers.arxiv_2610_31967.dualBridge_counterexample_nil_beta`
  (`Papers/arxiv_2610_31967/Bridges.lean`):
  for $p = [0, 1, 0]$, $q = [1, 0, 1]$, $Y = [[1, 0, 1], [1]]$, $Z = [[0, 1, 0]]$,
  $([0], [], [1, 0])$ is a bridge from $Y$ to $Z$ and $t = [0, 1, 0]$ inside $Y'_C Z'_C$ intersects
  both $Y'_C$ and $Z'_C$, yet $([0], [], [1, 0])$ is not a dual bridge.
- **Sharp repair**: `Papers.arxiv_2610_31967.dual_bridge_iff` and
  `IsDualBridgeWith.eq_of_slice` add `β ≠ []`, while `IsDualBridgeWith.exists_slice` (the reverse
  implication) holds unconditionally and `IsCappedBridgedWith.beta_ne_nil` proves `β ≠ []` for all
  capped-bridged pairs.

---

### 5. Lemma 25 (`lem-overlappingBridges`, `WS-arxiv-2026-10-22.tex`, lines 5541–5567)

- **Source statement**: Suppose $(\alpha, \beta, \gamma)$ and $(\alpha_1, \beta_1, \gamma_1)$ are
  bridges from $Y$ to $Z$ with $\beta_1 = \beta$. Asserts
  $(\alpha_1, \beta_1, \gamma_1) = (\alpha, \beta, \gamma)$.
- **Discrepancy**: For non-dual bridges from $Y$ to $Z$ with $\beta_1 = \beta \ne \emptyset$,
  $\alpha = \alpha_1$ and $\gamma = \gamma_1$ need not hold (the proof at line 5563 invokes
  Lemma 17, `lem-SufSeqsCoflip`, which does not force uniqueness of $(\alpha, \gamma)$ for non-dual
  bridges). However, $\breve{\beta} = \mathrm{mflp}\; \beta$, dual-bridge status (for
  $\beta \ne \emptyset$), and dual bridges themselves (for $\beta \ne \emptyset$) *are* uniquely
  determined, so the Word Flip gap `bridgeFlipGap` is bridge-independent and bridge-flipping
  remains well-defined.
- **Lean counterexample**: `Papers.arxiv_2610_31967.overlappingBridges_counterexample`
  (`Papers/arxiv_2610_31967/OverlappingBridges.lean`):
  for $p = [1, 1, 2, 2, 1]$, $q = [2, 2, 1, 1, 2]$, $Y = [q]$, $Z = [p]$, $\beta = [1]$ inside
  $\Omega = q \mathbin{+\!\!+} [1] \mathbin{+\!\!+} p$, $(Y, Z)$ is tight and capped-bridged via
  both $([1], [1], [2, 2, 1])$ and $([2, 2, 1], [1], [2])$ with $[1] \ne [2, 2, 1]$ (both have
  $\breve{\beta} = [2]$).
- **Sharp repair**: `IsBridge.mflp_eq_of_beta_eq`, `IsBridge.isDualBridge_iff_of_beta_eq`,
  `IsDualBridgeWith.eq_bridge_of_beta_eq` (exact uniqueness when dual and $\beta \ne []$), and
  `IsBridge.bridgeFlipGap_eq_of_beta_eq` (`Papers/arxiv_2610_31967/OverlappingBridges.lean`).

---

### 6. Implicit tightness of $Y, Z$ in Section 6 (`WS-arxiv-2026-10-22.tex`, lines 5361, 5598, 5790, 6020)

- **Source statements**: Lemmas 22 (`lem-betaCleanOrBridge`, `L5361`), 26 (`lem-blockedAfterYZFlip`,
  `L5598`), 27 (`lem-IsolatedAfterBridgeFlip`, `L5790`), and 28 (`lem-bridgeAfterbridgeflip`,
  `L6020`) state hypotheses on capped/blocked/capped-bridged $(Y, Z)$ without writing "tight",
  while their proofs use that cappedness (`L5244`, defined against *tight* $\{p, q\}$-affix
  sequences) implies non-extendability (`L5264`, Remark at `L5268–5271`, which requires $Y, Z$
  themselves to be tight; in Section 7 all island entries are tight by definition).
- **Lean counterexamples**:
  - `Papers.arxiv_2610_31967.betaCleanOrBridge_counterexample_nonTight`
    (`Papers/arxiv_2610_31967/OverlappingBridges.lean`): $p = [0, 0, 0]$, $q = [1, 1, 1]$,
    non-tight $Y = [[0, 0, 0], [1, 1]]$, $Z = [[0, 0, 0]]$, $\beta = [0, 2]$.
  - `Papers.arxiv_2610_31967.blockedAfterFlip_counterexample_nonTight`
    (`Papers/arxiv_2610_31967/Blocked.lean`): same $p, q, Y$ with $\delta = [0]$.
- **Sharp repair**: Explicitly require `IsTightSufSeq p q Y` and `IsTightPreSeq p q Z` in
  `beta_clean_or_bridge`, `blocked_after_yz_flip`, `blocked_after_y_flip`, `blocked_after_z_flip`,
  `capped_after_bridge_flip`, and `bridge_after_bridgeFlipGap`.

---

### 7. Lemma 31 (`lem-everypqasIsAccountedFor`, `L6354–6389`) and Domain Closure in Theorem 29 (`thm-main`, `L6203–6214`) when `HasDualTripartition p q`

- **Source statements**:
  - Lemma 31 (`lem-everypqasIsAccountedFor`, `L6354–6359`): For compatible $\{p, q\}$,
    $\Omega \in W(p, q)$, and tight $\{p, q\}$-affix sequence $S$, if $S'$ is inside $\Phi(\Omega)$,
    then $S$ is inside $\Omega$ at the same position.
  - Theorem 29 (`thm-main`, `L6203–6214`): For compatible $\{p, q\}$, $\Phi : W(p, q) \to W(p, q)$
    maps $W(p, q)$ into $W(p, q)$ and satisfies $\Phi(\Phi(\Omega)) = \Omega$.
- **Discrepancy**: In the proof of Lemma 31 (`L6385–6387`), after showing
  $S'_C \subseteq (I'_0)_C$ inside $\Phi(\Omega)$, the paper concludes $\Phi^{-1}(S'_C) = S_C$
  inside $\Omega$ by citing that *$\Omega$ allows coflips*. However, $S'$ and the entries of $I'_0$
  sit inside $\Phi(\Omega)$, so opposite-polarity coflipping between $S'$ and $I'_0$ requires
  $\Phi(\Omega)$ to allow tight coflips. When $\{p, q\}$ has a dual tripartition, $\Omega \in W(p, q)$
  does *not* imply that $\Phi(\Omega)$ allows tight coflips (nor $\Phi(\Omega) \in W(p, q)$)!
- **Lean counterexample**: `Papers.arxiv_2610_31967.everypqas_and_wordDomain_counterexample`
  (`Papers/arxiv_2610_31967/MainTheorem.lean`):
  Let
  $$p = [1, 2, 1, 4, 3, 3, 4, 3, 3, 4, 1, 2, 1], \qquad q = [3, 4, 3, 3, 4, 1, 2, 1, 4, 3, 3, 4, 3],$$
  and $\Omega = q \mathbin{+\!\!+} [2, 1, 4, 3] \mathbin{+\!\!+} q$ ($|\Omega| = 30$).
  1. $\{p, q\}$ is compatible and has dual tripartition $([1], [2, 1, 4, 3], [3, 4, 3, 3, 4, 1, 2, 1])$
     with counterpart $([1, 2, 1, 4, 3, 3, 4, 3], [3, 4, 1, 2], [1])$.
  2. Every $\{p, q\}$-affix sequence in $\Omega$ is one of $([q], 0, 13)$, $([q, p.\mathrm{drop}\;1], 0, 25)$
     (suffix), or $([q], 17, 30)$, whose flips all agree with
     $\Phi(\Omega) = p \mathbin{+\!\!+} [4, 3, 3, 4] \mathbin{+\!\!+} p$; hence $\Omega \in W(p, q)$.
  3. $S = [p.\mathrm{take}\;12, q]$ is a tight $\{p, q\}$-prefix sequence whose flip
     $S' = [q.\mathrm{take}\;12, p]$ sits inside $\Phi(\Omega)$ at $[5, 30)$, yet $S$ does **not**
     sit inside $\Omega$ at $[5, 30)$ ($\Omega[16] = 3 \ne 2 = S_C[11]$), refuting literal
     Lemma 31 (`lem-everypqasIsAccountedFor`).
  4. In $\Phi(\Omega)$, tight suffix sequence $[p, q.\mathrm{drop}\;1]$ at $[0, 25)$ and tight
     prefix sequence $[q.\mathrm{take}\;12, p]$ at $[5, 30)$ disagree on their flips at index $13$
     ($2 \ne 3$), so $\Phi(\Omega)$ fails `AllowsTightCoflips` and $\Phi(\Omega) \notin W(p, q)$,
     refuting literal $\Phi(W(p, q)) \subseteq W(p, q)$.
- **Sharp repair**:
  1. Both `IsIsland.wordFlip` (Lemma 30, `lem-islandFlipIsIsland`) and `wordFlip_isPqSwap`
     (`IsPqSwap p q Ω (wordFlip p q Ω)`) are proved **unconditionally** for all
     $\Omega \in W(p, q)$ (`IslandFlip.lean`)!
  2. When $\neg \mathrm{HasDualTripartition}\; p\; q$, `tightAffixSeq_accounted_for_of_not_hasDualTripartition`,
     `main_theorem_no_dual`, and `wordFlipPermOfNoDual` hold **unconditionally** on all finite words
     `List A`.
  3. For general compatible $\{p, q\}$, `tightAffixSeq_accounted_for` and
     `wordFlip_involutive_of_allowsTightCoflips` add `AllowsTightCoflips p q (wordFlip p q Ω)`, and
     `main_theorem` + `wordFlipEquiv` establish the self-inverse bijection on
     `InBijectionDomain p q Ω := InWordDomain p q Ω ∧ InWordDomain p q (wordFlip p q Ω)`, proved in
     `inBijectionDomain_maximal` to be the unique largest `wordFlip`-invariant subdomain of $W(p, q)$
     (and equal to all of `List A` when $\neg \mathrm{HasDualTripartition}\; p\; q$).

---

### Additional Convention Note: Coflipping Predicates (`AffixCoflip.lean`)

Section 2.2 (`WS-arxiv-2026-10-22.tex`, line 1345) defines the domain $W(p, q)$ using tight affix
sequences (`AllowsTightCoflips`), whereas Section 6 (line 5203) and Section 8 (line 6199) phrase
coflipping for all affix sequences (`AllowsCoflips`). Both predicates are provided in
`Papers/arxiv_2610_31967/AffixCoflip.lean`, with `AllowsCoflips.allowsTightCoflips` relating them.
