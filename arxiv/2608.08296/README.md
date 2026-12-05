# Truly Work-efficient Parallel Deterministic $(\Delta+1)$-coloring and Maximal Independent Set

Complete, unconditional Lean 4 formalization of Chase Hutton and Adam Melrod, *"Truly Work-efficient Parallel Deterministic $(\Delta+1)$-coloring and Maximal Independent Set"* (`arXiv:2608.08296`), proving every compiled theorem, lemma, and corollary under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Truly Work-efficient Parallel Deterministic $(Δ+1)$-coloring and Maximal Independent Set*
- **Author(s)**: Chase Hutton, Adam Melrod
- **Copyright**: Copyright © 2026 Chase Hutton, Adam Melrod (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.08296 (`arXiv:2608.08296`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalized Results

All public declarations live in `namespace Papers.arxiv_2608_08296` and operate on an explicit, executable big-step word-PRAM operational semantics (`PRAMProg`, `Eval`, tracking exact work `W`, depth `D`, memory reads `R`, writes `T`, word-width fit `WExpr.Fits`, and CREW vs. COMMON CRCW concurrency constraints) together with Mathlib's `SimpleGraph (Fin n)` encoded in CSR adjacency-array format (`CSRGraph`).

| Paper claim (`main.tex`) | Lean declaration (`Papers.arxiv_2608_08296.*`) | Model & complexity proved |
| :--- | :--- | :--- |
| Theorem 1.1 (`\label{thm:intro-mis}`, L156–159) | `intro_mis` (`LubyMIS.lean`) | Strict CREW PRAM; `O(n + m + 1)` work, `O(log^{29}(n + 2))` depth; outputs Mathlib `Maximal G.IsIndepSet I` |
| Theorem 1.2 (`\label{thm:intro-coloring}`, L161–165) | `intro_coloring` (`LubyColoring.lean`) | COMMON CRCW PRAM; `O(n + m + 1)` work, `O(log^{20}(n + 2))` depth; outputs Mathlib `G.Coloring (Fin (G.maxDegree + 1))` with `(col v).1 < G.degree v + 1` |
| Lemma 2.1 (`\label{lem:small-range-sort}`, L214–228) | `small_range_sort` (`Sorting.lean`) | Strict CREW PRAM; `O(m + R + 1)` work, `O(R + log m + 1)` depth; stable sort permutation `IsStableSortPerm` |
| Lemma 2.2 (`\label{lem:degree-sort}`, L230–240) | `degree_sort` (`DegreeSort.lean`) | Strict CREW PRAM; `O(n + m + 1)` work, `O(log n + 1)` depth; built on full strict-CREW Cole's merge sort (`ColeSort.lean`) |
| Section 3.1 (`thm:monomial-linear`, L246–255; cited L403, 407, 418) | `monomial_linear` (`Benefit.lean`), `bitPair_linear` (`BitPair.lean`) | Strict CREW PRAM; `O(n + m + 1)` work, `O((log(n + 1) + 1) * (log m + 1))` depth; produces `IsGoodPoint` |
| Lemma 4.1 (`\label{lem:two-graph-sparsification}`, L264–269) | `two_graph_sparsification` (`Sparsification.lean`) | Strict CREW PRAM; `O(n + m + 1)` work, `O((log(n + 1) + 1) * (log(2m) + 1))` depth; both induced subgraphs have `≤ (5/12)m` edges |
| Theorem 4.2 (`\label{cor:aggregate-sparsification}`, L273–306) | `aggregate_sparsification` (`AggregateSparsification.lean`) | Strict CREW PRAM; `O(n + m + k^5 + 1)` work, `O(log k * (log n * log(2m) + log k))` depth; produces `OrderedSparsePartition` with `P ≤ 16 k^4` parts and `≤ m / k` internal edges |
| Lemma 4.3 (`\label{lem:split-pair-balancing}`, L331–361) | `split_pair_balancing` (`SparsificationMath.lean`) | Exact combinatorial inequality `|m_1 - m_2| ≤ Δ / 2` for any degree-paired involution `σ` with `σ V_1 = V_2` |
| Theorem 5.1 (`\label{thm:extendable-linear}`, L428–471) | `extendable_linear` (`Bootstrapping.lean`) | Polymorphic over `PRAMMode` (`.crew` or `.commonCRCW`); `O(n + m + 1)` work, `O((log(n + 2))^{4a + max(dA, dB) + 3})` depth |
| Corollary 5.2 (`\label{cor:mis-linear}`, L472–477) | `mis_linear` (`LubyMIS.lean`) | Strict CREW PRAM; `O(n + m + 1)` work, `O((log(n + 2))^{29})` depth |
| Corollary 5.3 (`\label{cor:coloring-linear}`, L479–488) | `coloring_linear` (`LubyColoring.lean`) | COMMON CRCW PRAM; `O(n + m + 1)` work, `O((log(n + 2))^{20})` depth |

## Architecture & Implementation Notes

- **Executable PRAM Model (`PRAM.lean`, `GraphCSR.lean`, `Primitives.lean`)**: Programs are concrete ASTs (`PRAMProg`) evaluated under `Eval mode w prog s s' W D R T`, enforcing strict CREW (no concurrent writes to the same `(aid, idx)`) or COMMON CRCW (concurrent writes must write equal values) and `w`-bit word bounds on all intermediate arithmetic (`WExpr.Fits`). Graphs are `Mathlib`'s `SimpleGraph (Fin n)` stored in CSR arrays (`CSRGraph`).
- **Self-Contained Classical Subroutines**: Rather than axiomatizing external parallel algorithms cited in the paper, the formalization proves all required subroutines from first principles under standard Lean axioms:
  - **Cole's pipelined merge sort (`ColeCover.lean` – `ColeSort.lean`)**: strict-CREW `O(n log n)`-work, `O(log n)`-depth stable sort used to implement `degree_sort` (`Lemma 2.2`).
  - **Linear-work bit-pair and XOR benefit solvers (`BenefitMath.lean` – `BitPair.lean`)**: Section 3.1 ends after introducing Han's XOR-grouping method, while lines 403, 407, and 418 of `main.tex` cite `\ref{thm:monomial-linear}` (whose theorem environment is omitted from the source TeX). Both the XOR monomial form (`monomial_linear`) and the general bit-pair benefit problem (`bitPair_linear`) are formalized and proved in full.
  - **Luby's deterministic sorted `(deg + 1)`-list coloring subroutine (`LubyColoringMath.lean` – `LubyColoringSub.lean`)**: strict-CREW deterministic derandomization achieving `O((n' + m') log^3 n + 1)` work and `O(log^5 n)` depth for Property (B) of `coloring_linear`.
  - **Luby's deterministic MIS subroutine (`LubyMISMath.lean` – `LubyMISSub.lean`)**: strict-CREW 2D degree-bucketing and bit-fixing parity-search derandomization achieving `O((n' + m') log^5 n + 1)` work and `O(log^6 n)` depth for Property (B) of `mis_linear`.
- **Non-Degenerate Witnesses (`Witnesses.lean`)**: Provides compiling, `native_decide`-free joint-hypothesis witnesses for every headline theorem on concrete non-trivial instances (including the 5-cycle `C_5` and the non-regular 4-vertex paw graph).
