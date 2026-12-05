# On Eternal Connected Vertex Cover (`arXiv:2609.39103`)

Lean 4 formalization of **Rajat Adak and Saraswati Girish Nanoti**, *"On Eternal Connected Vertex Cover"*, `arXiv:2609.39103`.

## Formalization Notes

See `## Formalization Notes` (`None.`).

## Source & Attribution

- **Title**: *On Eternal Connected Vertex Cover*
- **Author(s)**: Rajat Adak, Saraswati Girish Nanoti
- **Copyright**: Copyright © 2026 Rajat Adak, Saraswati Girish Nanoti (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39103 (`arXiv:2609.39103`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, and graph constructions in `arXiv:2609.39103` — including the cited theorem of Plummer (1968, Corollary 2a) on degree-two vertices in cycles of minimally $2$-connected graphs — are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific declarations reside in `namespace Papers.arxiv_2609_39103` on canonical `SimpleGraph` carriers.

## Section-to-Module Mapping

| Paper Section | Source Labels | Lean Module | Highlights |
|:--- |:--- |:--- |:--- |
| Section 1 — Introduction | Unnumbered Fujito–Nakamura lemma, vertex-membership necessity, degree-one observation | `Papers/arxiv_2609_39103/Defs.lean` | `IsConnectedVertexCover`, `IsMinConnectedVertexCover`, `cvc`, `IsLegalGuardMove`, `IsEternallyWinning`, `ecvc`, $\mathrm{cvc}(G) \le \mathrm{ecvc}(G) \le \mathrm{cvc}(G) + 1$, vertex-membership necessity, degree-one exclusion |
| Section 2 — Insufficiency of the vertex-membership condition | `sec:Counter-example`, `fig:counterexample`, `lem:triangle`, `lem:minthree`, `lem:sizethree`, `lem:cvc`, `lem:sizefour`, `lem:four-types-G`, `lem:typeconfig`, `lem:attack`, `counterexamplethm` | `Papers/arxiv_2609_39103/Counterexample.lean` | $32$-vertex, $60$-edge graph $G$ (`counterexampleGraph`), classification of size-$19$ connected vertex covers into Types A–D, vertex-membership witness for every vertex, two-move attacker win proving $\mathrm{cvc}(G) = 19 < 20 = \mathrm{ecvc}(G)$ |
| Section 3 — Modification of the counterexample | `sec:modified-example`, `lem:cvcnew`, `lem:sizefournew`, `lem:typeconfignew`, `lem:lemma13`, `lem:type-A-loses-Gprime` | `Papers/arxiv_2609_39103/ModifiedExample.lean` | One-edge deletion $G' = G - q_1 z_{13}$ (`modifiedGraph`), classification into Types A–E, eternal winning defense within Types B–E proving $\mathrm{ecvc}(G') = \mathrm{cvc}(G') = 19$, and refutation of Type A covers |
| Section 4 — A structural criterion for equality | `sec:structural-criterion`, `counting-bound`, `cvc-lower-bound`, `thm:equality-F`, `tree-cover-condition`, `subsec:forest-test`, `prop:forest-test` | `Papers/arxiv_2609_39103/StructuralCriterion.lean` | Sharp bound $\mathrm{cvc}(G) \ge 2\lvert V(G)\rvert - \lvert E(G)\rvert - 1$, tight class $\mathcal{F}$ (`InTightClass`), diamond benchmark $K_4 - e$, three-way `List.TFAE` equivalence within $\mathcal{F}$ (with every minimum cover eternally winning), and high-degree forest recognition test |
| Section 5.3 prerequisite — Minimally $2$-connected graphs | `minimally-2-connected` (Plummer 1968, Corollary 2a) | `Papers/arxiv_2609_39103/MinimallyTwoConnected.lean` | `IsMinimallyTwoConnected`, Dirac–Plummer chordless-cycles theorem, Plummer's theorem giving two nonadjacent degree-two vertices on every cycle for $\lvert V(G)\rvert \ge 4$ (and at least two on every cycle unconditionally), $K_{2,3}$ and $K_4$ benchmarks |
| Section 5 — Applications | `sec:applications`, `sec:subdivisions`, `thm:full-subdivision`, `subsec:subdivided-counterexample`, `eq:subdivided-counterexample`, `minimally-2-connected`, `thm:minimally-2-connected` | `Papers/arxiv_2609_39103/Applications.lean` | Full subdivisions `H.oneSubdivision` ($\mathrm{ecvc} = \mathrm{cvc} = 2\lvert V(H)\rvert - 1$), subdivided counterexample $\mathrm{ecvc}(S(G_0)) = \mathrm{cvc}(S(G_0)) = 63$ with explicit $31$-edge spanning tree $T_0$ and non-$2$-connectivity, and minimally $2$-connected formula $\mathrm{ecvc}(G) = \mathrm{cvc}(G) = 2\lvert V(G)\rvert - \lvert E(G)\rvert - 1$ |
