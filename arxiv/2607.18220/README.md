# Approximate Envy-Freeness and Pareto Optimality Beyond Additivity (`arXiv:2607.18220`)

Lean 4 (`v4.36.0`) formalization of **Harish Chandramouleeswaran** and **Prajakta Nimbhorkar**,
*Approximate Envy-Freeness and Pareto Optimality Beyond Additivity* (compiled source title:
*Nonexistence of Simultaneously EF1 and Pareto Optimal Allocations for Submodular Valuations*,
`arXiv:2607.18220`). All definitions, claims, and theorems are proved unconditionally under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), building on `Mathlib` and
`CslibFrontier` fair-division, submodular-function, and polynomial-time complexity libraries.

## Source & Attribution

- **Title**: *Approximate Envy-Freeness and Pareto Optimality Beyond Additivity*
- **Author(s)**: Harish Chandramouleeswaran, Prajakta Nimbhorkar
- **Copyright**: Copyright © 2026 Harish Chandramouleeswaran, Prajakta Nimbhorkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.18220 (`arXiv:2607.18220`); arXiv:2607.18220
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Modules

Every compiled definition, claim, and theorem in `main.tex` is
formalized inside `namespace Papers.arxiv_2607_18220` and exported by `Papers/arxiv_2607_18220.lean`:

| Module | Source section | Contents |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2607_18220/Defs.lean) | Section 2 (Preliminaries) | Unweighted coverage, subadditivity, matroid-rank valuations, exact `EF1` equivalence with `CslibFrontier`, chore `EF1`/`PO`, and `StrictMono` scalar transfer (`ℕ → ℝ≥0`). |
| [Nonexistence.lean](Papers/arxiv_2607_18220/Nonexistence.lean) | Sections 3 & 4 | Table 1 (`tab:valuations`) unweighted coverage valuations, indicator formulas, Claims 3.1–3.2, Theorem 1 (goods), Claims 4.1–4.3, and Theorem 2 (chores), plus `ℝ≥0` corollaries. |
| [IdenticalSubmodular.lean](Papers/arxiv_2607_18220/IdenticalSubmodular.lean) | Appendix A (`sec:identical`) | Benabbou–Chakraborty–Igarashi–Zick transferability lemma, leximin optimality, and Theorem 4 (every leximin allocation is `EF1 + PO` for identical monotone submodular valuations). |
| [BalancedVertexCover.lean](Papers/arxiv_2607_18220/BalancedVertexCover.lean) | Section 5 (`def:halfvc`) | `BalancedVertexCover`, `EvenBalancedVertexCover`, and polynomial-time reduction from `Cslib.Complexity.VertexCover` proving `NP`-completeness of both languages. |
| [Hardness.lean](Papers/arxiv_2607_18220/Hardness.lean) | Section 5 (`sec:hardness-goods`) | Explicit `ThreeAgentCoverageInstance` carrier and binary encoding, `ExistEF1PO3`, Section 5 reduction `G ↦ I(G)`, Claim 5.2, exact `2\|S\| ≤ n + 1` characterization, `K₃` counterexample and even-`n` repair for Claim 5.3, and Theorem 3 (`NP`-hardness). |

## Source-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_18220.*`) |
| :--- | :--- |
| Table 1 (`tab:valuations`, L174–198) | `tableCover`, `tableValuation`, `tableValuation_isSubmodularProfile`, `tableValuation_val_zero_eq`, `tableValuation_val_one_eq` |
| Claim 3.1 (`clm:val75`, L223–225) | `table_claim_val75`, `table_disjoint_claim_val75` |
| Claim 3.2 (`clm:val66`, L231–233) | `table_claim_val66`, `table_disjoint_claim_val66` |
| Goods PO characterization (L239) | `table_goods_paretoOptimal_iff` |
| Theorem 1 (`thm:nonexistance`, L200–202) | `table_no_ef1_po_goods`, `exists_submodular_no_ef1_po_goods_nnreal` |
| Claim 4.1 (`clm:valuebelow5`, L265–267) | `table_chore_claim_valuebelow5` |
| Claim 4.2 (`clm:value6`, L271–273) | `table_chore_claim_value6` |
| Claim 4.3 (`clm:value5`, L280–282) | `table_chore_claim_value5_bound`, `table_chore_claim_value5_unique_and_po` |
| Theorem 2 (`thm:chores`, L258–260) | `table_no_ef1_po_chores`, `exists_submodular_no_ef1_po_chores_nnreal` |
| Definition 5.1 (`def:halfvc`, L314–316) | `BalancedVertexCover`, `EvenBalancedVertexCover`, `balancedVertexCover_npComplete`, `evenBalancedVertexCover_npComplete` |
| Claim 5.2 (`clm:forward`, L328–330) | `claim_forward` |
| Claim 5.3 (`clm:reverse`, L335–337) | `claim_reverse_counterexample_K3` (odd-`n` counterexample), `reduceGraphToEF1PO_mem_iff` (exact `2\|S\| ≤ n + 1`), `claim_reverse_of_even` (even-`n` repair) |
| Theorem 3 (`thm:hardness`, L307–309) | `existEF1PO3_npHard`, `polyTimeReducible_vertexCover_existEF1PO3` |
| Transferability lemma (L372–374) | `transferability_of_monotone_submodular` |
| Theorem 4 (`thm:identical-submodular-ef1-po`, L358–363) | `identical_submodular_leximin_ef1_po`, `exists_ef1_po_identical_submodular` |

## Upstream Libraries Reused

- **Fair division**: `Cslib.GameTheory.FairDivision.Indivisible.BundleAllocation` (`IsComplete`,
  `ofAssignment`, `transferGood`, `completeAllocationList`) and `MonotoneValuation` (`IsEF1`,
  `IsParetoOptimal`) from `CslibFrontier.GameTheory.FairDivision.Indivisible.Basic`.
- **Submodular & coverage valuations**: `Cslib.Algorithms.Lean.Submodular.IsSubmodular`,
  `weightedCoverage`, `weightedCoverage_empty`, `monotone_weightedCoverage`,
  `isSubmodular_weightedCoverage`, and `IsSubmodular.insert_add_le_of_monotone` from
  `CslibFrontier.Algorithms.Lean.Submodular.Basic`.
- **Computational complexity**: `Cslib.Complexity.Graph`, `encGraph`, `VertexCoverInstance`,
  `VertexCover`, `VertexCover_npHard`, `PolyTimeReducible`, `NPHard`, `NPComplete`, and
  `Turing.MultiTapeTM.ComputableInPolyTime` from `CslibFrontier.Computability.Complexity.*`.

## Formalization Notes

- **Claim 5.3 (`clm:reverse`, `main.tex:335-337`, `arXiv:2607.18220`) — parity refinement for odd
  vertex counts**: Claim 5.3 asserts for a graph $G = (V, E)$ on $n$ vertices that if the reduced
  three-agent instance $\mathcal{I}(G)$ admits an $\mathrm{EF1}+\mathrm{PO}$ allocation, then $G$
  has a vertex cover of size at most $n/2$. In the proof (`main.tex:340`), agent $a_3$'s valuation
  is $w_3(X) = |X \cap P|$, so when $|X_1 \cap P| = k$ and $|X_3 \cap P| = n - k$, removing one
  item from $X_1 \cap P$ eliminates agent $a_3$'s envy whenever $k - 1 \le n - k$, i.e.,
  $2k \le n + 1$ ($k \le \lceil n/2 \rceil$). When $n$ is odd, $k = (n+1)/2 > n/2$ still satisfies
  $\mathrm{EF1}$. We prove the concrete counterexample `Papers.arxiv_2607_18220.claim_reverse_counterexample_K3`
  under standard Lean axioms on $G = K_3$ ($n = 3$, $|E| = 3$): the instance $\mathcal{I}(K_3)$
  admits an $\mathrm{EF1}+\mathrm{PO}$ allocation (assigning $\{q, r', g_0, g_1\}$ to $a_1$,
  $\{p_1, p_2, p_3, r\}$ to $a_2$, and $\{g_2\}$ to $a_3$, with utilities $(18, 21, 1)$), while
  every vertex cover of $K_3$ has size at least $2 > 3/2$. The sharp characterization for all
  graphs is proved in `Papers.arxiv_2607_18220.reduceGraphToEF1PO_mem_iff` ($2|S| \le n + 1$),
  and Claim 5.3 holds verbatim whenever $n$ is even (`Papers.arxiv_2607_18220.claim_reverse_of_even`).
  Theorem 3 (`Papers.arxiv_2607_18220.existEF1PO3_npHard`) is unaffected and holds
  unconditionally, because the Conitzer–Sandholm reduction `vcToEvenBVC` always produces graphs
  with an even number of vertices (`vcToEvenBVC_even_card`).
