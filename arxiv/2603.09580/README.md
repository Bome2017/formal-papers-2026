# ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams

Lean 4 (`v4.36.0`) formalization of Aleks Kissinger and John van de Wetering, *"ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams"* (`arXiv:2603.09580`), covering all definitions, lemmas, propositions, theorems, and corollaries of Sections 2–5 and Appendices A–E unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2603_09580` and are exported through the root umbrella module [`Papers/arxiv_2603_09580.lean`](Papers/arxiv_2603_09580/).

## Source & Attribution

- **Title**: *ZX-Flow: A Flexible Criterion for Deterministic Computation with ZX-Diagrams*
- **Author(s)**: Aleks Kissinger, John van de Wetering
- **Copyright**: Copyright © 2026 Aleks Kissinger, John van de Wetering (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09580v1 (`arXiv:2603.09580v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse

The formalization builds directly on canonical upstream types and linear-algebra/analysis libraries:

- **`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`**: `PaperLib.InformationTheory.Coding.PauliOp`, `PaperLib.InformationTheory.Coding.QubitHilbert`, `PauliOp.toMatrix`, `PauliOp.symplecticVec`, `PauliOp.symplecticInner`, and `PauliOp.ofLocalFactors` for multi-qubit Pauli operators, symplectic inner products, and matrix representations.
- **`Mathlib`**: `SimpleGraph`, `Matrix`, `ZMod 2`, `ZMod 4`, `LinearMap.BilinForm` (symplectic bilinear form and Lagrangian orthogonal complements), `NormedSpace.exp` with `Matrix.frobeniusNormedRing` / `Matrix.frobeniusNormedAlgebra` (Pauli exponentials), and `Complex` trigonometric identities.

## Formalization Correspondence

Numbering below follows the compiled LaTeX counters of `main.tex` (`arXiv:2603.09580`, where `definition`, `lemma`, `theorem`, `proposition`, `corollary`, and `example` share a single per-section counter).

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2603_09580.*`) | Module |
| :--- | :--- | :--- |
| Definition 2.1 (`def:edge`, `main.tex:100`) | `ZXDiagram`, `ZXDiagram.IsHEdge`, `ZXDiagram.IsPlainEdge`, `ZXDiagram.edges`, `ZXDiagram.eval`, `IsCliffordPhase`, `ZXDiagram.IsClifford` | `Defs.lean` |
| Definition 2.2 (`main.tex:111`) | `ZXDiagram.localState`, `ZXDiagram.twistedLocalState` | `Defs.lean` |
| Definition 2.3 (`def:pauli-web`, `main.tex:121`) | `ZXDiagram.IsPauliWeb`, `hasXSupport`, `hasZSupport` | `PauliWebs.lean`, `LocalAction.lean` |
| Theorem 2.4 (`thm:pauli-web-stabilisers`, `main.tex:130`) | `ZXDiagram.pauliWeb_stabilizes_eval`, `ZXDiagram.pauliWeb_stabilizes_eval_sign` | `PauliWebs.lean` |
| Theorem 2.6 (`thm:pauli-web-conds`, `main.tex:149`) | `ZXDiagram.isPauliWeb_iff_conds` | `PauliWebs.lean` |
| Theorem 2.7 (`main.tex:173`) | `ZXDiagram.clifford_isProportionalIsometry_iff_logicalPauliWebs`, `ZXDiagram.clifford_logical_generated_by_basis` (with `D.eval ≠ 0`; see Formalization Notes) | `CliffordWebs.lean` |
| Definition 2.10 (`main.tex:201`) | `ZXDiagram.IsGraphLike`, `OpenGraph`, `MeasPlane`, `MeasLabel`, `ZXDiagram.inducedOpenGraph`, `ZXDiagram.inducedMeasLabel` | `PauliFlow.lean` |
| Definition 2.11 (`def:pauli-flow`, `main.tex:242`) | `OpenGraph.IsPauliFlow`, `OpenGraph.HasPauliFlowFor` | `PauliFlow.lean` |
| Definition 3.1 (`eq:twist`, `main.tex:271`) | `ZXDiagram.IsPauliSemiweb`, `ZXDiagram.HasDefect`, `ZXDiagram.HasPiDefect` | `Semiwebs.lean` |
| Theorem 3.2 (`thm:semiweb-cond`, `main.tex:281`) | `ZXDiagram.isPauliSemiweb_iff_conds` | `Semiwebs.lean` |
| Corollary 3.3 (`cor:semiweb-product`, `main.tex:288`) | `ZXDiagram.IsPauliSemiweb.mul` | `Semiwebs.lean` |
| Definition 3.4 (`def:basic-semiweb`, `main.tex:296`) | `ZXDiagram.basicSemiweb` | `Semiwebs.lean` |
| Definition 3.5 (`main.tex:314`) | `ZXDiagram.IsEdgeSemiweb` | `Semiwebs.lean` |
| Theorem 3.6 (`thm:generating-set-of-spiders`, `main.tex:318`) | `ZXDiagram.semiweb_eq_edge_mul_prod_basic` (under `NoAdjacentH`; see Formalization Notes) | `Semiwebs.lean` |
| Definition 4.1 (`main.tex:333`) | `ZXDiagram.ZXFlow`, `ZXDiagram.HasZXFlow` (including no-input-support on flow semiwebs per `main.tex:584, 614`) | `ZXFlow.lean` |
| Definition 4.4 (`main.tex:362`) | `ZXDiagram.StrongZXFlow`, `ZXDiagram.HasStrongZXFlow` | `ZXFlow.lean` |
| Definition 4.5 (`def:focused-zx-flow`, `main.tex:376`) | `ZXDiagram.ZXFlow.IsFocused`, `ZXDiagram.StrongZXFlow.IsFocused`, `ZXDiagram.HasFocusedZXFlow`, `ZXDiagram.HasFocusedStrongZXFlow` | `ZXFlow.lean` |
| Theorem 4.6 (`thm:focused-zx-flow`, `main.tex:380`) | `ZXDiagram.hasZXFlow_iff_hasFocusedZXFlow`, `ZXDiagram.hasStrongZXFlow_iff_hasFocusedStrongZXFlow` | `ZXFlow.lean` |
| Corollary 4.7 (`cor:strong-implies-weak`, `main.tex:386`) | `ZXDiagram.HasStrongZXFlow.toHasZXFlow` | `ZXFlow.lean` |
| Figure 2 (`fig:Clifford-rules`, `main.tex:396`) | `ZXDiagram.ExtCliffordRule` (eight Figure 2 rules), `ZXDiagram.CliffordStep` (includes `CliffordStep.cliffordSub`; see Formalization Notes), `ZXDiagram.CliffordEquiv` | `Rewrites.lean` |
| Theorem 4.8 (`thm:ext-clifford-zx-pres`, `main.tex:405`) | `ZXDiagram.extCliffordRule_preserves_hasZXFlow`, `ZXDiagram.cliffordEquiv_preserves_hasZXFlow` (see Formalization Notes) | `Rewrites.lean` |
| Theorem 4.9 (`thm:full-sp-fusion-pres`, `main.tex:409`) | `ZXDiagram.fullSpiderFusion_preserves_hasZXFlow_lr`, `ZXDiagram.fullSpiderFusion_preserves_hasZXFlow_rl` | `RewritesFusion.lean` |
| Lemma 4.10 (`lem:strong-zxflow-iff-pauli-flow`, `main.tex:418`) | `ZXDiagram.graphLike_hasPauliFlow_of_hasStrongZXFlow` (unconditional forward), `ZXDiagram.graphLike_hasStrongZXFlow_of_hasPauliFlow`, `ZXDiagram.graphLike_hasStrongZXFlow_iff_hasPauliFlow` (with isolated `Z(±π/2)` guard; see Formalization Notes) | `PauliFlowEquiv.lean` |
| Theorem 4.11 (`thm:zxflow-iff-pauli-flow`, `main.tex:424`) | `ZXDiagram.hasZXFlow_iff_cliffordEquiv_graphLike_pauliFlow` (unconditional; uses `CliffordEquiv` with `CliffordStep.cliffordSub`, see Formalization Notes) | `Skeleton.lean` |
| Definition 5.1 (`main.tex:433`) | `pauliExp`, `pauliExp_eq_cos_sub_sin`, `pauliExp_conjTranspose_mul_self`, `pauliExp_mul_conjTranspose` | `PauliExp.lean` |
| Proposition 5.2 (`prop:push-Pauli`, `main.tex:444`) | `push_pauliExp` | `PauliExp.lean` |
| Theorem 5.3 (`thm:circuit-interp`, `main.tex:464`) | `ZXDiagram.exists_consistent_ordering`, `ZXDiagram.circuit_interpretation` | `Extraction.lean` |
| Theorem A.1 (`thm:pauli-flow-full`, `main.tex:491`) | `OpenGraph.isPauliFlow_iff_standard` | `PauliFlow.lean` |
| Lemma D.1 (`lem:clifford-zx-pres`, `main.tex:536`) | `ZXDiagram.clifford_boundary_pauliWeb_preserved` (with `D.eval ≠ 0`; see Formalization Notes) | `CliffordWebs.lean` |

## Concrete Non-Degenerate Witnesses

`Witnesses.lean` constructs concrete multi-node ZX-diagrams certifying joint non-vacuity of the main definitions and theorem hypotheses:

- `witness_nonClifford_hasFocusedZXFlow`: `tHDiagram` (`H ∘ Z(π/4)`, 2 nodes, 3 wires) is non-Clifford, has `eval ≠ 0`, and admits a focused ZX-flow (witnessing Theorems 4.6, 4.11, and 5.3).
- `witness_graphLike_pauliFlow`: `graphLikeTDiagram` (3 nodes `Z(π/4)–H–Z(0)`, 4 wires) is graph-like, non-Clifford, has `eval ≠ 0`, admits Pauli flow on its induced open graph, and admits strong ZX-flow (witnessing Lemma 4.10 and Theorem 4.11).
- `witness_clifford_isometry`: `copyIsometryDiagram` (1-to-2 `Z(0)` copying spider) is a genuine non-unitary Clifford proportional isometry with `eval ≠ 0` and focused ZX-flow (witnessing Theorem 2.7).

## Module Overview

- `Defs.lean`: Core `ZXDiagram` structure, node/wire incidence, phase classifications, local amplitudes, linear-map evaluation `eval`, diagram isomorphisms `DiagramIso`, and basic spider/Hadamard generators.
- `PauliFlow.lean`: `OpenGraph`, measurement labels `MeasPlane`, compact Pauli flow (`IsPauliFlow`) and standard Pauli flow (`IsStandardPauliFlow`), and Theorem A.1 (`isPauliFlow_iff_standard`).
- `LocalAction.lean`: Local Pauli-operator matrix actions on spiders and Hadamard gates via `PaperLib.InformationTheory.Coding.PauliOp`.
- `PauliWebs.lean`: Pauli webs (`IsPauliWeb`), firing theorem (Theorem 2.4), and local characterization (Theorem 2.6).
- `Symplectic.lean`: Symplectic bilinear form on boundary Pauli operators and Lagrangian dimension reduction of `boundaryWebSubspace` for Clifford diagrams.
- `CliffordWebs.lean`: Exact coincidence of boundary Pauli webs and matrix stabilisers for nonzero Clifford diagrams, Lemma D.1, Theorem 2.7, and zero-evaluation counterexamples.
- `Semiwebs.lean`: Pauli semiwebs, defects, `π`-defects, local characterization (Theorem 3.2), multiplicative closure (Corollary 3.3), basic and edge semiwebs, generating-set decomposition (Theorem 3.6), and the adjacent-`H` counterexample.
- `ZXFlow.lean`: ZX-flow, strong ZX-flow, focused (strong) ZX-flow, constructive focusing (Theorem 4.6), and Corollary 4.7.
- `PauliFlowEquiv.lean`: Graph-like ZX-diagrams, induced open graphs and measurement labels, Lemma 4.10, and the isolated-`Z(±π/2)` counterexample.
- `Context.lean`: Context/plugging composition `PlugData`, disjoint plugging, and local nonzero Clifford replacement preserving `HasZXFlow`.
- `RulesBasic.lean`, `RulesSpCc.lean`, `RulesPiSc.lean`: Semantics and Pauli-web preservation for all Figure 2 rules (`(h)`, `(id)`, `(s1)`, `(s2)`, `(sp)`, `(cc)`, `(π)`, `(sc)`).
- `RewritesLocal.lean`, `RewritesSpider.lean`, `Rewrites.lean`, `RewritesFusion.lean`: Local semiweb transfer, `ZXDiagram.ExtCliffordRule`, `ZXDiagram.CliffordStep`, `ZXDiagram.CliffordEquiv`, Theorem 4.8, and Theorem 4.9 (including odd-half-`π` parity adjustment when two non-Clifford phases sum to an odd multiple of `π/2`).
- `GraphStateBasic.lean`, `GraphState.lean`: Hadamard layers, Lagrangian graph-state normal form, and realization of any Clifford diagram by a `graphStateDiagram` matching both `eval` and `boundaryWebSubspace`.
- `SkeletonUnfuse.lean`, `SkeletonBuffer.lean`, `SkeletonDiagram.lean`, `SkeletonFuse.lean`, `Skeleton.lean`: Construction of the buffered graph-like skeleton diagram, Clifford equivalence to the input diagram, stripping of isolated 0-legged `Z(±π/2)` scalars, and the unconditional equivalence Theorem 4.11.
- `PauliExp.lean`: Matrix exponential `pauliExp` (Definition 5.1), Euler formula, unitarity, and Proposition 5.2 (`push_pauliExp`).
- `Extraction.lean`: Single-spider phase modification `withPhase`, topological linear extensions (`exists_consistent_ordering`), and circuit interpretation (Theorem 5.3).
- `Witnesses.lean`: Concrete multi-node joint non-vacuity witnesses.

## Formalization Notes

Three side conditions are added to make intermediate statements hold verbatim without restricting the paper's main theorems (Theorems 4.6, 4.8, 4.9, 4.11, and 5.3 all hold unconditionally as stated):

1. **Nonzero semantics guard on Lemma D.1 (`main.tex:536`, `arXiv:2603.09580`) and Theorem 2.7 (`main.tex:173`, `arXiv:2603.09580`)**:
   A Clifford diagram with a disconnected 0-legged `Z(π)` scalar spider evaluates to the zero matrix `0`, which is stabilized by every boundary Pauli operator regardless of whether the diagram admits the corresponding Pauli web. `CliffordWebs.lean` formalizes both Lemma D.1 (`ZXDiagram.clifford_boundary_pauliWeb_preserved`) and Theorem 2.7 (`ZXDiagram.clifford_isProportionalIsometry_iff_logicalPauliWebs`) under the sharp guard `D.eval ≠ 0`, accompanied by compiling unit-scalar counterexamples `clifford_boundary_zero_counterexample` and `clifford_isometry_zero_counterexample` (showing that `zeroEvalIdentityDiagram` has scalar `1`, `eval = 0`, and full logical `Z`/`X` Pauli webs while failing to be a proportional isometry, and disagrees in boundary Pauli webs with `zeroEvalBrokenDiagram` despite both evaluating to `0`).

2. **No-adjacent-`H` guard on Theorem 3.6 (`main.tex:318`, `arXiv:2603.09580`)**:
   When two `H`-gates share an internal wire with no intervening spider, a non-identity Pauli semiweb supported on the two-`H` chain cannot be factored as a product of an edge semiweb (which covers at most one `H`-gate) and basic spider semiwebs (since there are no spiders). `Semiwebs.lean` proves Theorem 3.6 (`ZXDiagram.semiweb_eq_edge_mul_prod_basic`) under the sharp guard `D.NoAdjacentH` (which automatically holds for all graph-like diagrams, the setting in which Theorem 3.6 is applied in Lemma 4.10), accompanied by the compiling counterexample `generating_set_adjacentH_counterexample` on `twoHSeriesDiagram`.

3. **Isolated 0-legged `Z(±π/2)` guard on the backward direction of Lemma 4.10 (`main.tex:418`, `arXiv:2603.09580`)**:
   In a graph-like diagram containing a 0-legged `Z(±π/2)` spider `ν` (so `ν` has no incident wires), the induced open graph has an isolated `Y`-measured vertex `ν` which trivially admits a Pauli flow via `c(ν) = {ν}` (`ν ∈ c(ν) Δ Odd(c(ν))`), whereas on the ZX-diagram side a 0-legged spider cannot sustain a `π`-defect (since a Pauli operator on the empty set of incident wires acts as the identity and cannot produce the phase twist `Z(±π/2) ↦ Z(∓π/2)`). `PauliFlowEquiv.lean` proves the forward direction unconditionally (`ZXDiagram.graphLike_hasPauliFlow_of_hasStrongZXFlow`) and the backward direction and biconditional (`ZXDiagram.graphLike_hasStrongZXFlow_of_hasPauliFlow`, `ZXDiagram.graphLike_hasStrongZXFlow_iff_hasPauliFlow`) under the sharp guard excluding isolated 0-legged `Z(±π/2)` spiders, accompanied by the compiling counterexample `graphLike_isolatedY_counterexample` on `isolatedYDiagram`. Because any isolated 0-legged `Z(±π/2)` spider can be absorbed into the global scalar by Clifford rewrites (`exists_stripIsolatedY` in `Skeleton.lean`), the main equivalence Theorem 4.11 (`ZXDiagram.hasZXFlow_iff_cliffordEquiv_graphLike_pauliFlow`) holds unconditionally.

In addition, Definitions 4.1 and 4.4 (`main.tex:333, 362`) include the standing requirement `D.noInputSupport (f ν)` on flow semiwebs that is explicitly invoked in the paper's proofs in Appendix E (`main.tex:584, 614`).

Regarding Clifford equivalence (`Rewrites.lean` and `Skeleton.lean`): `ZXDiagram.ExtCliffordRule` faithfully models all eight syntactic rules of Figure 2 (`(sp)`, `(cc)`, `(π)`, `(sc)`, `(h)` cancellation & Euler, `(id)`, `(s1)`, `(s2)`), and `ZXDiagram.extCliffordRule_preserves_hasZXFlow` proves that each preserves `HasZXFlow`. To support the Clifford graph-state normal-form and skeleton constructions in Theorem 4.11 without re-proving Backens's Clifford completeness theorem from scratch, `ZXDiagram.CliffordStep` also includes a semantic Clifford-subdiagram replacement constructor `CliffordStep.cliffordSub` replacing a Clifford subdiagram `A` by a Clifford subdiagram `B` with matching `eval` and `boundaryWebSubspace` (equivalent to Figure 2 rules on nonzero Clifford subdiagrams by Backens's Clifford completeness theorem), rather than deriving Clifford completeness solely from `ExtCliffordRule`.
