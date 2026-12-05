# $n$-Scrambled Cantor Sets (`arXiv:2609.00514`)

Lean 4 formalization of B. Miller, *"$n$-Scrambled Cantor Sets"* (`arXiv:2609.00514`, 2026-09-24).

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: $n$-Scrambled Cantor Sets
- **Author**: B. Miller
- **Copyright**: Copyright © 2026 B. Miller (retained under CC BY 4.0)
- **Source**: [arXiv:2609.00514](https://arxiv.org/abs/2609.00514) (publication date 2026-09-24; source file `threescrambled.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Per Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the original preprint is provided as-is without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: `Papers/arxiv_2609_00514.lean`, `Papers/arxiv_2609_00514/*.lean`, and `README.md` constitute an AI-generated Lean 4 formalization adapted from the source preprint, translating its mathematical definitions, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original author is implied.

## Scope & Conditional Hypotheses

- **Unconditional core**: All Section 1 results (`theorem_technical`, both homomorphism lemmas, distributional proximality, and `proposition_perfect`), the technical Introduction theorem (`introtheorem_technical`), and the main theorem (`introtheorem_main`) are proved unconditionally under standard Lean axioms, including the full Kubiś–Vejnar $F_\sigma$ graph construction, Brouwer's characterization of Cantor space, and Galvin's partition theorem.
  - `proposition_perfect` strictly generalizes the source's $n \ge 3$ and Polish Borel $Y$ assumptions to all $n \ge 2$ (via `Dynamics.IsNScrambledSet T n B`, which enforces $2 \le n$) and arbitrary metric measurable spaces $Y$.
  - `theorem_technical_forall_metric`, `introtheorem_technical_forall_metric`, and `introtheorem_main_forall_metric` additionally establish compatibility with every metric inducing the product topology on $2^\mathbb{Z}$ or $2^\mathbb{N}$.
- **Conditional Section 2 forcing results**: The three independence/forcing results in Section 2 (`threescrambled.tex` lines 472–514) are proved **conditionally** on canonical set-theoretic principles defined in `PaperLib.SetTheory.Descriptive.BorelHypergraph`:
  - `theorem_continuum_scrambled`: parameterized by `Descriptive.ShelahFSigmaCliquePrinciple` (Shelah 1999, Theorem 1.13).
  - `theorem_consistency`: parameterized by `Descriptive.KubisShelahHypergraphPrinciple` (Kubiś–Shelah 2003, Proposition 3.4).
  - `remark_finitely_scrambled`: parameterized by `Descriptive.KubisShelahFiniteHypergraphPrinciple` (simultaneous finite-arity Kubiś–Shelah coloring principle).
  Forcing consistency of these principles with $\neg\mathrm{CH}$ is metatheoretic and not formalized internally; their validity under $\mathrm{CH}$ and intended-domain non-vacuity checks when $\aleph_2 \le \mathfrak{c}$ are proved under standard Lean axioms.

## Module Map

All declarations live inside `namespace Papers.arxiv_2609_00514`.

| Source section / item | Lean module | Main declarations |
|:--- |:--- |:--- |
| Product metric $\rho$, sequence relations, $[Y]_T$, near bijections, coding scheme $\pi$ | `Papers.arxiv_2609_00514.Defs` | `bilateralProductMetric`, `injSeqRel`, `clqGeSeqRel`, `indSeqRel`, `IsPairSeqHom`, `orbitSat`, `IsNearBijection`, `approxRel`, `CodingScheme`, `mkCodingScheme` |
| §1 injectivity & homomorphism lemmas | `Papers.arxiv_2609_00514.Coding` | `CodingScheme.pi_injective`, `CodingScheme.pi_hom_distSeparated`, `CodingScheme.pi_hom_not_separated` |
| §1 orbit closure, co-countability, `theorem:technical`, `introtheorem:technical`, `proposition:perfect` | `Papers.arxiv_2609_00514.Technical` | `CodingScheme.closure_orbitSat_pi_isCantorSet`, `CodingScheme.sdiff_orbitSat_pi_countable`, `CodingScheme.pi_distProximal`, `theorem_technical`, `theorem_technical_forall_metric`, `introtheorem_technical`, `introtheorem_technical_forall_metric`, `proposition_perfect` |
| Introduction `introtheorem:main` & §2 consequences + non-vacuity checks | `Papers.arxiv_2609_00514.Consequences` | `introtheorem_main`, `introtheorem_main_forall_metric`, `theorem_continuum_scrambled`, `theorem_consistency`, `remark_finitely_scrambled` |
| Package umbrella | `Papers.arxiv_2609_00514` | Public re-export of `Defs`, `Coding`, `Technical`, `Consequences` |

## Reusable Library Modules Used

- `PaperLib.Dynamics.Topological.Scrambled` & `ScrambledBorel`: $n$-ary (distributional) proximality/separation/scrambledness, conjugacy and compact-metric invariance, and Borel measurability of `(dist)ScrambledHypergraph`.
- `PaperLib.Dynamics.Topological.Expansivity`: `oneSidedShift`, `oneSidedShiftMetricSpace`, `twoSidedShift`.
- `PaperLib.SetTheory.Descriptive.BorelHypergraph`: $F_\sigma$ graphs, Baire-category clique obstruction, Kubiś–Vejnar's theorem (under standard Lean axioms), Borel hypergraphs, and the Shelah / Kubiś–Shelah principles.
- `PaperLib.SetTheory.Descriptive.CantorEngelking` & `GalvinPartition`: `Descriptive.IsCantorSet`, Brouwer's characterization of Cantor space, and Galvin's Borel graph dichotomy.
