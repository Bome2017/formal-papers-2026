# Tighter Bounds for Wheeler Determinization

Lean 4 (`v4.36.0`) formalization of Philip Bille, Inge Li Gørtz, Máximo Pérez-López, and
Simon R. Tarnow, *Tighter Bounds for Wheeler Determinization* (`arXiv:2607.01007`).

Every compiled definition, combinatorial bound, data structure, Word-RAM algorithm, and tight-family
lower bound in `main.tex` (Sections 1–5, Figures 1–2, and
Appendices A–B) is formalized unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Overview and Upstream Reuse

The formalization sits strictly under `namespace Papers.arxiv_2607_01007` and reuses upstream
interfaces from `Mathlib`, `Cslib`, and `CslibFrontier`:

- **Automata and languages**: `Cslib.Automata.NA.FinAcc`, `Cslib.Automata.Acceptor.language`,
  and `Cslib.LTS.MTr` (via `Automaton.toCslibNA` in `Wheeler.lean`).
- **Abstract data structure interface**: `Cslib.DataStructure.StateTransitionSpec` (used for the
  prefix/suffix dynamic set specification `prefixSuffixSetSpec` in `DynamicSet.lean`).
- **Word-RAM machine model and program verification**: `Cslib.WordRAM` (`Code`, `Program`, `Data`,
  `Exec`, `ExecWithin`, `ExecutesList`, `outputList`, `Fits`, `Block`, `Modifies`, `Code.rename`,
  `Data.extend`/`comap`, `ExecWithin.loop_count`, `ExecWithin.loop_potential`, `WP`, `wram_exec`)
  from `CslibFrontier.Computability.WordRAM.*`.

All Word-RAM bounds are proved on concrete executable `Cslib.WordRAM.Code .standard` programs with
explicit constant factors, including an unconditional `O(n)`-time / `O(n)`-space preprocessing and
`O(1)`-time Word-RAM Range Minimum/Maximum Query (`RMQ`) engine (`RMQBase.lean`, `RMQMasks.lean`,
`RMQPreproc.lean`, `RMQ.lean`) powering Muthukrishnan's colored range queries.

## Main Results (1:1 Mapping to Source Paper)

| Source paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2607_01007.*`) | Module |
| --- | --- | --- |
| Wheeler graphs, WNFAs, WDFAs (§2, `main.tex:140–147`) | `Automaton.IsWheeler`, `Automaton.IsWheelerNFA`, `Automaton.IsWheelerDFA` | `Wheeler.lean` |
| Path coherence (§2, `main.tex:145`) | `path_coherence`, `reachSet_isInterval` | `Wheeler.lean` |
| Prefix/suffix family bound `≤ 2n - 1` (§2, §3.1, `main.tex:176`) | `reachableIntervals_isPrefixSuffix`, `IsPrefixSuffixFamily.card_le` | `Wheeler.lean` |
| Wheeler determinization `D` & language equivalence (§2, `main.tex:147`) | `wheelerDet`, `wheelerDet_language`, `wheelerDet_isWheelerDFA`, `reachableIntervals_eq_prefLanguage` | `Wheeler.lean` |
| Vertex bound `n_D ≤ 2 n_A - 1 - σ` (§2, `main.tex:149`) | `wheelerDet_card_vertices_le`, `wheelerDet_card_vertices_le_full` | `Wheeler.lean` |
| Edge bound `m_W = O(n_W σ)` & `|D| = O(n_A σ)` (§2, §4, `main.tex:145,210`) | `Automaton.wheeler_card_edges_le`, `wheelerDet_size_le` | `Wheeler.lean` |
| Rank-space relabelling order (§2, `main.tex:158–160`) | `rankSpace_head_lt_of_label_lt`, `rankSpace_label_le_of_head_le` | `Wheeler.lean` |
| Appendix B final-state rank criterion (`main.tex:387–388`) | `wheelerDet_final_iff_rank`, `detAcceptRank_lt_iff` | `Wheeler.lean`, `DetCode.lean` |
| `O(n)`-time/`O(n)`-space, `O(1)`-query RMQ (§2, App. A, `main.tex:156,379`) | `rmqPreprocCode_spec`, `rmqQueryCode_spec`, `rmq_end_to_end_witness` | `RMQPreproc.lean`, `RMQ.lean` |
| **Theorem 2** (`thm:muthukrishnan`, `main.tex:171–173`, App. A `main.tex:374–385`) | `thm_muthukrishnan`, `crqLast_spec`, `thm_muthukrishnan_witness` | `ColoredRange.lean` |
| **Lemma 1** (`lemma:dynamic_set`, §3.1, `main.tex:180–182`) | `lemma_dynamic_set`, `prefixSuffixSetSpec`, `dynamic_set_nonvacuous` | `DynamicSet.lean` |
| **Lemma 2** (`lemma:edge_discovery`, §3.2, `main.tex:194–196`) | `lemma_edge_discovery`, `edgeDiscQueryCode_spec`, `lemma_edge_discovery_witness` | `EdgeDiscovery.lean` |
| **Theorem 1** (`thm:determinization`, `main.tex:119–121`, §4 `main.tex:198–210`, App. B) | `thm_determinization`, `WDFAOutputDecoding.language_eq`, `WDFAOutputDecoding.isWheelerDFA`, `thm_determinization_witness` | `Determinization.lean` |
| `O(n_A σ)` and constant-alphabet `O(n_A)` corollaries (§4, `main.tex:210`) | `thm_determinization_time_n_sigma`, `thm_determinization_linear_const_alphabet` | `Determinization.lean` |
| Tight WNFA family `A_{k,r}` & exact language (§5, Figs. 1–2, `main.tex:211–318`) | `tightWNFA`, `tightWNFA_isWheelerNFA`, `tightWNFA_mem_language_iff`, `figure1_tight_witness` | `TightFamily.lean` |
| Tight family determinization size `m_D = Θ(n_A σ)` (§5, `main.tex:211–318`) | `tightWNFA_detNumVertices`, `tightWNFA_detNumEdges`, `tightWNFA_detNumEdges_theta` | `TightFamily.lean` |
| WDFA minimality of `D` (vertices and edges, §5, `main.tex:126,211–318`) | `tightWNFA_wdfa_minimal_vertices`, `tightWNFA_wdfa_minimal_edges` | `TightFamily.lean` |

## Module Structure

- `Papers/arxiv_2607_01007.lean` — Root export module.
- `Wheeler.lean` — Automata, `Cslib.Automata.NA.FinAcc` bridge, Wheeler axioms, path coherence,
  prefix/suffix families, Wheeler determinization `wheelerDet`, vertex/edge bounds, rank-space
  properties, and Appendix B rank characterization.
- `FormalizationNotes.lean` — Compiling counterexample witnesses under standard Lean axioms for
  the source-text clarifications noted below.
- `TightFamily.lean` — Parametric tight family `tightWNFA` (specializing to Figures 1 and 2 at
  `k = 4, r = 4`), exact `n_D`/`m_D` counts, `m_D = Θ(n_A σ)`, and WDFA minimality.
- `DynamicSet.lean` — Bit-packed `2n - 1`-bit Word-RAM dynamic set for prefix/suffix families
  (`search`, `insert`, `delete` in `O(1)` worst-case instructions; Lemma 1).
- `RMQBase.lean`, `RMQMasks.lean`, `RMQPreproc.lean`, `RMQ.lean` — Self-contained `O(n)`-time,
  `O(n)`-space preprocessing and `O(1)`-time query Word-RAM RMQ (both min and max) using
  Cartesian-tree block masks and a sparse table over block optima.
- `ColoredRangePreproc.lean`, `ColoredRange.lean` — Muthukrishnan's `O(n)`-time/`O(n)`-space
  predecessor/successor preprocessing and explicit-stack `O(1 + occ)` colored range queries
  (Theorem 2, Appendix A, and last-occurrence dual).
- `EdgeSortBase.lean`, `EdgeSort.lean`, `EdgeDiscoveryPreproc.lean`, `EdgeDiscovery.lean` —
  Linear-time radix sorting by `(head, tail)` for rank-space relabelling, CSR layout construction,
  and `O(1 + occ)` edge-discovery queries without inter-query cleanup (Lemma 2).
- `DetCode.lean`, `Determinization.lean` — Full end-to-end `O(|A| + |D|)` Word-RAM Wheeler
  determinization program `wheelerDetProgram`, BFS potential-function time analysis, Appendix B
  accepting-state output, decoding isomorphism proofs, and `O(n_A σ)` / `O(n_A)` corollaries
  (Theorem 1).

## Formalization Notes

During formalization of `arXiv:2607.01007`, two points in the compiled TeX were clarified and
verified with explicit witnesses under standard Lean axioms in `FormalizationNotes.lean`:

1. **Strict inequality in Axiom W1 (`main.tex:142`, `arXiv:2607.01007`)**: `main.tex:142` writes
   `W1` with a non-strict inequality (`a ≺ a' ⟹ v ≤ v'`). With `v ≤ v'`, two distinct labels can
   share the same head vertex, which invalidates input-consistency, the `n_D ≤ 2 n_A - 1 - σ`
   bound (`main.tex:149`), and rank-space sorting by `(head, tail)` (`main.tex:159`), as witnessed
   by `Papers.arxiv_2607_01007.weak_W1_counterexample`. The formalization adopts the standard
   strict `W1` (`a < a' → v < v'`) from Gagie et al. (2017) and Alanko et al. (2020, 2021).
2. **Edge-discovery bitvector index formulas (`main.tex:189–190`, `arXiv:2607.01007`)**: In
   Section 3.2, `main.tex:189` writes `i_e = rank_0(select_1(i - 1, O) + 1, O)`, which is off by
   one when `v_i` has out-degree `0` (including the previous vertex's last edge instead of the
   empty range `rank_0(select_1(i - 1, O), O) + 1 > j_e`), and `main.tex:190` writes
   `rank_1(select_0(w, O), O) + 1`, which recovers the *tail* vertex of edge `w` rather than its
   *head* vertex. Both formulas are witnessed in
   `Papers.arxiv_2607_01007.edge_discovery_formula_counterexamples`. In `EdgeDiscoveryPreproc.lean`
   and `EdgeDiscovery.lean`, the data structure uses the exact CSR offset range
   `[off[i], off[j + 1])` and the sorted edge-head array `Head[w]` directly, achieving the stated
   `O(|A|)` preprocessing time/space and `O(1 + occ)` query time of Lemma 2.

## Source & Attribution

- **Title**: *Tighter Bounds for Wheeler Determinization*
- **Author(s)**: Philip Bille, Inge Li Gørtz, Máximo Pérez-López, Simon R. Tarnow
- **Copyright**: Copyright © 2026 Philip Bille, Inge Li Gørtz, Máximo Pérez-López, Simon R. Tarnow (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.01007 (`arXiv:2607.01007`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
