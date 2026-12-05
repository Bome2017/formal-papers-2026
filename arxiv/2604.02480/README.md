# Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements

Lean 4 formalization of Pragnya Das, *Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480v1`, 2026-04-02), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Pragnya Das, *Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements* (`arXiv:2604.02480v1`, 2026-04-02, `main.tex`). Each entry cites the exact compiled source location, states a compiling Lean counterexample on genuine carriers satisfying the source's assumptions, and records the amended Lean theorem.

---

### 1. Local Realizability and Overlap Compatibility in Theorem 3.5

- **Source location**: Section 3.2 (`lines 271–325`, Theorem 3.5, `arXiv:2604.02480v1`).
- **Note**: Theorem 3.5 assumes only that the arrangement fan `\Sigma(A)` is simplicial and that the indicator set `V_\sigma = \{1_S \in \sigma : S \subseteq [n]\}` affinely spans `\mathbb{R}^n` for every full-dimensional cone `\sigma`, and concludes that every `F \in \mathcal{F}_A` is realized by some `f \in \mathcal{V}_A` (`f(1_S) = F(S)`). Three obstructions arise:
  1. **Local affine realizability**: If `|V_\sigma| > n + 1`, a function `F \in \mathcal{F}_A` need not agree with any single affine function on `V_\sigma` even on `n = 3, k = 2`. On `coordPlusSumArr` (`x_0 = 0`, `x_1 = 0`, `x_0 + x_1 = 0`, which is `A(3, 2)`), the positive quadrant chamber closure `{x | 0 \le x_0 \land 0 \le x_1}` contains all `8` indicator vectors, yet `zetaIndicator {0, 1} \in \mathrm{unifCircuitSpace}\; 3\; 2` violates the affine parallelogram identity `F({0, 1}) - F({0}) - F({1}) + F(\emptyset) = 0`.
  2. **Overlap compatibility**: Even when every full-dimensional chamber closure has `V_\sigma` affinely spanning `\mathbb{R}^n` and admits local affine interpolants, `V_{\sigma_1 \cap \sigma_2}` need not affinely span `\sigma_1 \cap \sigma_2`. On the single-hyperplane arrangement `3x_0 - 2x_1 - 2x_2 = 0` in `\mathbb{R}^3`, both closed half-spaces have `V_\sigma` affinely spanning `\mathbb{R}^3`, while the separating hyperplane contains only `1_\emptyset = 0` among indicator vectors; consequently `F(S) = 1_{S \in \{\{0\}, \{0,1\}\}} \in \mathrm{unifCircuitSpace}\; 3\; 2` admits local affine interpolants `g_1, g_2` on the two chambers that disagree at `(2, 3, 0)` on the overlap.
  3. **Codomain mismatch (`\mathcal{V}_A \to \mathcal{F}_A`)**: `f \in \mathcal{V}_A` need not satisfy `setFunOf f \in \mathcal{F}_A` when indicator cubes straddle hyperplanes. On `braidThreeArr` (`A(3, 2)`), `maxCoordThree` and `minCoordThree` lie in `arrangementCPWLSubmodule braidThreeArr`, yet `\alpha_{\{0,1,2\}}(setFunOf maxCoordThree) = 1 \neq 0` and `\alpha_{\{0,1,2\}}(setFunOf minCoordThree) = 1 \neq 0`.
- **Lean counterexamples** (`ArrangementCounterexamples.lean`):
  - `Papers.arxiv_2604_02480.not_exists_realization_zetaIndicator_pair_coordPlusSumArr`
  - `Papers.arxiv_2604_02480.overlapObstructionFan_counterexample`
  - `Papers.arxiv_2604_02480.setFunOf_maxCoordThree_notMem_unifCircuitSpace`, `Papers.arxiv_2604_02480.setFunOf_minCoordThree_notMem_unifCircuitSpace`
- **Amended theorems** (`ArrangementRealization.lean`):
  - `Papers.arxiv_2604_02480.exists_arrangementCompatible_realization`, `Papers.arxiv_2604_02480.exists_arrangementCompatible_realization_of_affineBasis`, and `Papers.arxiv_2604_02480.exists_fanCompatible_realization` add explicit local affine realizability on each chamber closure `closure K.1.1` and indicator-spanning on pairwise overlaps `closure K_1.1.1 \cap closure K_2.1.1`.

---

### 2. Dimension Bound for `\mathcal{V}_A` in Theorems 3.7 and 3.9

- **Source location**: Section 3.3 (`lines 354–384`, Theorem 3.7 and Theorem 3.9, `arXiv:2604.02480v1`).
- **Note**: Theorem 3.7 claims `\dim(\mathcal{V}_A) \le \dim(\mathcal{F}_A)` via `f \mapsto F`, and Theorem 3.9 claims `\dim(\mathcal{V}_{\mathcal{A}}) \le \sum_{i=0}^k \binom{n}{i}` whenever all circuits have size `k + 1`. On `braidThreeArr` (`IsDiscriminantalArrangement 3 2 braidThreeArr`), `setFunOfLinearMap 3` maps `arrangementCPWLSubmodule braidThreeArr` surjectively onto all of `Finset (Fin 3) → ℝ`, so `8 \le \dim(\mathcal{V}_{braidThreeArr})` whereas `\sum_{i=0}^2 \binom{3}{i} = 7`.
- **Lean counterexamples** (`ArrangementCounterexamples.lean`):
  - `Papers.arxiv_2604_02480.surjective_setFunOf_braidThreeArr`
  - `Papers.arxiv_2604_02480.eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr`
  - `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_braidThreeArr_gt_bound`
- **Amended theorems** (`ArrangementRealization.lean`):
  - `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_le_circuitSpace` (under `setFunOf` landing in `circuitSpace M` and full chamber indicator span) and `Papers.arxiv_2604_02480.finrank_arrangementCPWLSubmodule_le_of_indepSupport` (under `setFunOf` landing in `indepSupportSpace (discriminantalMatroid n k)` and full chamber indicator span).

---

### 3. Circuit Vanishing Versus Dependent-Set Vanishing (Theorem 4.6, Theorem 4.7, Corollary 4.8, Theorem 4.9, and Lemma 6.2)

- **Source location**: Section 4.2 (`lines 437–498`, Theorem 4.6, Theorem 4.7, Corollary 4.8, and Theorem 4.9) and Section 6.1 (`lines 701–709`, Lemma 6.2, `arXiv:2604.02480v1`).
- **Note**: Defining `F_M = \{F : 2^{[n]} \to \mathbb{R} \mid \alpha_C(F) = 0\ \forall C \in \mathcal{C}\}` constrains the Möbius transform `\widehat{F}(C)` only on minimal dependent sets (circuits) `C`, not on proper supersets of circuits. By Boolean-lattice Möbius inversion, `\mathrm{circuitSpace}\; M` is linearly isomorphic to `\mathbb{R}^{\neg\mathcal{C}}` of dimension `2^n - |\mathcal{C}_{\mathrm{fin}}(M)|` (`2^n - \binom{n}{k+1}` for `\mathcal{M}_{n,k}`), rather than `\mathbb{R}^{\mathcal{I}(M)}` of dimension `|\mathcal{I}(M)|`:
  1. On `U_{2,4}` (`discriminantalMatroid 4 2`), `topIndicatorFinFour` (`1` on `Finset.univ`, `0` elsewhere) lies in `unifCircuitSpace 4 2`, yet `mobiusTransform topIndicatorFinFour Finset.univ = 1 \neq 0` on the dependent set `Finset.univ`, refuting Lemma 6.2 and Theorem 4.7, and `\dim(\mathrm{unifCircuitSpace}\; 4\; 2) = 12 \neq 11 = |\mathcal{I}(U_{2,4})|`, refuting Theorem 4.6 and Theorem 4.9. Similarly for `U_{1,3}`, `\dim(\mathrm{unifCircuitSpace}\; 3\; 1) = 5 \neq 4`.
  2. Moreover, in Corollary 4.8 (`lines 477–482`), the hypothesis "all circuits have size `k + 1`" holds vacuously on the free matroid `U_{3,3}` (`discriminantalMatroid 3 3`) for `k = 1`, where `\dim(\mathrm{circuitSpace}\; U_{3,3}) = 8 \neq 4 = \sum_{i=0}^1 \binom{3}{i}`.
- **Lean counterexamples** (`MatroidStructure.lean`, `NeuralNetworkCounterexamples.lean`):
  - `Papers.arxiv_2604_02480.circuitSpaceEquiv`, `Papers.arxiv_2604_02480.finrank_unifCircuitSpace`
  - `Papers.arxiv_2604_02480.topIndicatorFinFour_mem_unifCircuitSpace`, `Papers.arxiv_2604_02480.mobiusTransform_topIndicatorFinFour_univ`
  - `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_four_two_ne_card_indep`
  - `Papers.arxiv_2604_02480.finrank_free_three_vacuous_circuits`
  - `Papers.arxiv_2604_02480.not_forall_mem_circuitSpace_mobiusTransform_dep_zero`
- **Amended theorems** (`IndepSupportSpace.lean`, `ExpressivityLimitation.lean`):
  - `Papers.arxiv_2604_02480.indepSupportSpace` (requiring `mobiusTransform F S = 0` on all dependent subsets of `M.E`), proved equivalent to shifted circuit vanishing `alphaOp C (fun T ↦ F (T ∪ R)) = 0` for all circuits `C` and disjoint `R` when `M.E = Set.univ` (`mem_indepSupportSpace_iff_shifted_circuits`, `mobiusTransform_eq_zero_of_dep_indepSupport`), coinciding with `circuitSpace M` when every finite dependent set is a circuit (`circuitSpace_eq_indepSupportSpace_of_dep_eq_isCircuit`, `unifCircuitSpace_eq_indepSupportSpace_of_le`).
  - `Papers.arxiv_2604_02480.indepSupportEquiv`, `Papers.arxiv_2604_02480.indepSupportBasis`, `Papers.arxiv_2604_02480.finrank_indepSupportSpace`, `Papers.arxiv_2604_02480.finrank_indepSupportSpace_unif`, `Papers.arxiv_2604_02480.existsUnique_indepSupport_decomposition`.

---

### 4. Higher-Order Reduction (Lemma 5.2), `k = 2` Characterization (Theorem 5.3), and Dimension Bound (Theorem 5.4)

- **Source location**: Sections 5.3–5.5 (`lines 614–661`, Lemma 5.2, Theorem 5.3, and Theorem 5.4, `arXiv:2604.02480v1`).
- **Note**: On the unshifted space `\mathcal{F}_{A(n,2)}` for `n \ge 4`, Lemma 5.2 invokes shifted triple relations `F(S) = F(S \setminus \{k\}) + \cdots + F(S \setminus \{i,j,k\})` which are not consequences of `\alpha_C(F) = 0` when `S \setminus \{i, j, k\} \neq \emptyset`. For `n = 4`, `topIndicatorFinFour` and `0` both lie in `unifCircuitSpace 4 2` and agree on every subset of size `\le 2` while differing on `Finset.univ` (refuting Lemma 5.2 and Theorem 5.3), and `\dim(\mathrm{unifCircuitSpace}\; 4\; 2) = 12 > 11 = 1 + 4 + \binom{4}{2}` (refuting Theorem 5.4).
- **Lean counterexamples** (`K2Structure.lean`):
  - `Papers.arxiv_2604_02480.topIndicatorFinFour_eqOn_card_le_two`
  - `Papers.arxiv_2604_02480.not_determined_by_card_le_two_unifCircuitSpace_four`
  - `Papers.arxiv_2604_02480.finrank_unifCircuitSpace_four_two_gt_bound`
- **Amended theorems** (`K2Structure.lean`):
  - `Papers.arxiv_2604_02480.shifted_triple_identity`
  - `Papers.arxiv_2604_02480.indepSupport_unifTwo_eval_eq_of_eqOn`
  - `Papers.arxiv_2604_02480.indepSupport_unifTwo_eq_of_eqOn`, `Papers.arxiv_2604_02480.indepSupportUnifTwoRestrictEquiv`
  - `Papers.arxiv_2604_02480.finrank_indepSupportSpace_unifTwo`, `Papers.arxiv_2604_02480.indepSupport_unifTwo_quadratic_expansion`.

---

### 5. Pointwise Maximum Closure in Proposition 6.4

- **Source location**: Section 6.2 (`lines 763–771`, Proposition 6.4, `arXiv:2604.02480v1`).
- **Note**: Proposition 6.4 asserts that the class of CPWL functions compatible with a fixed arrangement `\mathcal{A}` is closed under pointwise maximum. However, two functions affine on a chamber `F` can cross along a new hyperplane passing through the interior of `F`. On `braidThreeArr` (`A(3, 2)`), `0` and `x \mapsto x_0` lie in `arrangementCPWLSubmodule braidThreeArr`, yet `x \mapsto \max(0, x_0)` breaks along `{x_0 = 0}` inside the open chamber `{x_0 > x_1 > x_2}`.
- **Lean counterexample** (`NeuralNetworkCore.lean`):
  - `Papers.arxiv_2604_02480.not_closed_sup_arrangementCPWLSubmodule_braidThreeArr`
- **Amended theorems** (`NeuralNetworkCore.lean`):
  - `Papers.arxiv_2604_02480.isArrangementCompatible_sup_of_comparable` and `Papers.arxiv_2604_02480.isArrangementCompatible_inf_of_comparable` establish closure under pointwise `max` and `min` whenever `f_1` and `f_2` are comparable on every full-dimensional face of `A`.

---

### 6. Conforming Neural Networks: Expressivity Limitation (Theorem 6.3), `k = 2` (Theorem 6.6), and Dimensional Collapse (Corollary 6.8)

- **Source location**: Sections 6.1, 6.4, and 6.6 (`lines 710–759`, `795–831`, Theorem 6.3, Theorem 6.6, and Corollary 6.8, `arXiv:2604.02480v1`).
- **Note**: `A`-conformance of a ReLU or maxout network implies only that its output belongs to `arrangementCPWLSubmodule A` (Corollary 6.5), which does not force `setFunOf` to lie in `unifCircuitSpace n k` or `indepSupportSpace (discriminantalMatroid n k)`:
  1. On `fourTwoCounterArr` (a central discriminantal arrangement `A(4, 2)` in `\mathbb{R}^4`), the 2-hidden-layer conforming ReLU network `netFourTwo` evaluates to `3` on `{0, 1, 2}` and `0` on every other subset of `Fin 4`. Its Möbius transform at `{0, 1, 2}` is `3 \neq 0`, giving a counterexample to verbatim Theorem 6.3 even on `unifCircuitSpace 4 2`, and giving a counterexample to verbatim Theorem 6.6 (determination by subsets of size `\le 2`).
  2. On `braidThreeArr` (`A(3, 2)`), explicit conforming ReLU (`netBraidRelu` + seven 0/1-hidden-layer networks) and maxout (`netBraidMaxout` + seven 0/1-hidden-layer networks) networks span an `\ge 8`-dimensional subspace, exceeding the bound `\sum_{i=0}^2 \binom{3}{i} = 7` in Corollary 6.8.
- **Lean counterexamples** (`NeuralNetworkCounterexamples.lean`, `DimensionalCollapse.lean`):
  - `Papers.arxiv_2604_02480.isDiscriminantalArrangement_fourTwoCounterArr`, `Papers.arxiv_2604_02480.isConformingReLUNetwork_netFourTwo`, `Papers.arxiv_2604_02480.setFunOf_netFourTwo_notMem_unifCircuitSpace`, `Papers.arxiv_2604_02480.netFourTwo_not_determined_by_card_le_two`
  - `Papers.arxiv_2604_02480.isConformingReLUNetwork_netBraidRelu`, `Papers.arxiv_2604_02480.eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr`, `Papers.arxiv_2604_02480.finrank_conformingReLUFunSubmodule_braidThreeArr_gt_bound`
  - `Papers.arxiv_2604_02480.isConformingMaxoutNetwork_netBraidMaxout`, `Papers.arxiv_2604_02480.eight_le_finrank_conformingMaxoutFunSubmodule_braidThreeArr`, `Papers.arxiv_2604_02480.finrank_conformingMaxoutFunSubmodule_braidThreeArr_gt_bound`
- **Amended theorems** (`ExpressivityLimitation.lean`, `DimensionalCollapse.lean`):
  - `Papers.arxiv_2604_02480.repaired_expressivity_limitation`, `Papers.arxiv_2604_02480.repaired_expressivity_limitation_of_chamber`, and `Papers.arxiv_2604_02480.repaired_expressivity_limitation_of_chamber_maxout` (assuming shifted `(k + 1)`-circuit cubes lie in full-dimensional chamber closures, verified non-vacuously on `coordPlusSumArr` and `netCoordPlusSum`),
  - `Papers.arxiv_2604_02480.repaired_k2_network_characterization` and `Papers.arxiv_2604_02480.repaired_k2_network_characterization_maxout` (with concrete instantiation `netCoordPlusSum_eq_of_eqOn_card_le_two`),
  - `Papers.arxiv_2604_02480.finrank_conformingReLUFunSubmodule_le` and `Papers.arxiv_2604_02480.finrank_conformingMaxoutFunSubmodule_le`.
- Note: Theorem 6.7 (Strict expressivity reduction, `lines 813–817`) holds unconditionally for every finite arrangement in `\mathbb{R}^n` with `k < n` (`Papers.arxiv_2604_02480.strict_expressivity_reduction_relu`, `Papers.arxiv_2604_02480.strict_expressivity_reduction_maxout`).

## Source & Attribution

- **Title**: Piecewise Linear Functions and Neural Network Expressivity via Discriminantal Arrangements
- **Author**: Pragnya Das (Department of Mathematics, IIIT Kota, India)
- **Copyright**: Copyright © 2026 Pragnya Das (retained under the Creative Commons license below)
- **Source**: [arXiv:2604.02480](https://arxiv.org/abs/2604.02480) (`arXiv:2604.02480v1`, Publication Date: 2026-04-02)
- **Source Paper License**: Creative Commons Attribution 4.0 International ([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/); [legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source preprint is licensed under CC BY 4.0 and provided as-is without warranties (see Section 5 of the [CC BY 4.0 legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2604_02480/` and `Papers/arxiv_2604_02480.lean`, along with `Papers/arxiv_2604_02480/README.md`, are an AI-generated Lean 4 formalization adapted from the source preprint, translating its definitions, theorems, and proofs and supplying compiling counterexamples and repaired statements where source hypotheses needed strengthening. No endorsement by or affiliation with the original author is implied.

## Scope

- **Coverage**: All formalizable definitions, propositions, lemmas, theorems, corollaries, and explicit examples across Sections 2–6 of `main.tex` (`lines 126–850`) are formalized faithfully or accompanied by compiling counterexamples and sharp amended theorems in Lean (see `## Formalization Notes`).
- **Mathematical Carriers**:
  - Hyperplane arrangements, sign vectors, faces, and face dimensions via `HyperplaneArrangement` (`PaperLib.Geometry.HyperplaneArrangement.Face`).
  - Polyhedral fans and continuous piecewise linear (CPWL) functions via `Convex.PolyhedralFan` (`PaperLib.Geometry.Convex.PolyhedralFan.Basic`) and `TauCeti.IsPiecewiseAffineOn` (`TauCeti` / `PaperLib.Topology.PL.*`).
  - Uniform and vector matroids via `Matroid.unif` and `Matroid.vectorMatroid` (`PaperLib.Combinatorics.Matroid.Representable`).
  - Boolean-lattice zeta and Möbius transforms via `Order.zetaLowerLinearEquiv` and `IncidenceAlgebra.mu` (`PaperLib.Order.MobiusInversion.*`).
  - Feedforward ReLU and maxout neural networks (`ReLUNetwork`, `MaxoutNetwork`) built directly from `ContinuousAffineMap` layers on `Fin d → ℝ`.

## Section-to-Module Mapping

| Source Section | `main.tex` Location | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2.1–2.3 | `lines 126–196` | `Preliminaries.lean` | `indicatorVec`, `setFunOf`, `discriminantalMatroid`, `arrangementMatroid`, `IsCentralArrangement`, `IsDiscriminantalArrangement`, `braidThreeArr`, `coordPlusSumArr` |
| §2.4, §3.1, §3.3 | `lines 198–227, 334–358` | `CircuitConstraints.lean` | `alphaOp`, `alphaOp_affine_eq_zero`, `circuitSpace`, `unifCircuitSpace`, `circuitConstraintMap`, `circuitSpace_eq_ker_circuitConstraintMap`, `finrank_circuitSpace_eq_sub_finrank_range` |
| §3.2 | `lines 229–270` | `ArrangementCPWL.lean` | `IsArrangementCompatible`, `arrangementCPWLSubmodule`, `IsFanCompatible`, `fanCPWLSubmodule`, `eqOn_of_affine_eqOn_simplicialCone`, `affineSpan_coneIndicatorSet_eq_top` |
| §3.2–3.3 | `lines 271–330, 354–384` | `ArrangementRealization.lean` | `isConvexPolyhedron_closure_face`, `iUnion_closure_faceOfDim_eq_univ`, `exists_arrangementCompatible_realization`, `exists_fanCompatible_realization`, `fanCPWLSubmodule_eq_arrangementCPWLSubmodule`, `finite_arrangementCPWLSubmodule`, `finrank_arrangementCPWLSubmodule_le_circuitSpace`, `finrank_arrangementCPWLSubmodule_le_of_indepSupport` |
| §3.2–3.3 (examples) | `lines 271–332, 354–384` | `ArrangementCounterexamples.lean` | `setFunOf_mem_unifCircuitSpace_of_coordPlusSumArr`, `not_exists_realization_zetaIndicator_pair_coordPlusSumArr`, `maxCoordThree`, `minCoordThree`, `surjective_setFunOf_braidThreeArr`, `eight_le_finrank_arrangementCPWLSubmodule_braidThreeArr`, `overlapObstructionFan_counterexample` |
| §4.1–4.2 | `lines 387–482` | `MatroidStructure.lean` | `zetaTransform`, `mobiusTransform`, `alphaOp_eq_mobiusTransform`, `circuitSpaceEquiv`, `finrank_circuitSpace`, `finrank_unifCircuitSpace`, `topIndicatorFinFour`, `finrank_unifCircuitSpace_four_two_ne_card_indep`, `finrank_free_three_vacuous_circuits` |
| §4.2, §6.1 | `lines 437–526, 701–709` | `IndepSupportSpace.lean` | `indepSupportSpace`, `mem_indepSupportSpace_iff_shifted_circuits`, `circuitSpace_eq_indepSupportSpace_of_dep_eq_isCircuit`, `indepSupportEquiv`, `indepSupportBasis`, `finrank_indepSupportSpace`, `existsUnique_indepSupport_decomposition` |
| §5.1–5.6 | `lines 527–686` | `K2Structure.lean` | `triple_circuit_identity`, `exampleThreeTwoSetFun`, `shifted_triple_identity`, `indepSupport_unifTwo_eval_eq_of_eqOn`, `indepSupportUnifTwoRestrictEquiv`, `finrank_indepSupportSpace_unifTwo`, `indepSupport_unifTwo_quadratic_expansion`, `not_determined_by_card_le_two_unifCircuitSpace_four` |
| §6.1–6.2 | `lines 691–700, 760–784` | `NeuralNetworkCore.lean` | `ReLUNetwork`, `IsConformingReLUNetwork`, `MaxoutNetwork`, `IsConformingMaxoutNetwork`, `isArrangementCompatible_posPart_hyperplane`, `isArrangementCompatible_affine_comp`, `not_closed_sup_arrangementCPWLSubmodule_braidThreeArr`, `isArrangementCompatible_sup_of_comparable`, `ReLUNetwork.eval_mem_arrangementCPWLSubmodule`, `MaxoutNetwork.eval_mem_arrangementCPWLSubmodule` |
| §6.1, §6.4, §6.6 (examples) | `lines 701–759, 795–831` | `NeuralNetworkCounterexamples.lean` | `not_forall_mem_circuitSpace_mobiusTransform_dep_zero`, `fourTwoCounterArr`, `isDiscriminantalArrangement_fourTwoCounterArr`, `netFourTwo`, `isConformingReLUNetwork_netFourTwo`, `setFunOf_netFourTwo_notMem_unifCircuitSpace`, `netFourTwo_not_determined_by_card_le_two`, `netBraidRelu`, `netBraidMaxout` |
| §6.1, §6.4 | `lines 701–759, 791–804` | `ExpressivityLimitation.lean` | `mobiusTransform_eq_zero_of_dep_indepSupport`, `repaired_expressivity_limitation`, `repaired_expressivity_limitation_of_chamber`, `coordPlusSumArr_shifted_cubes_in_chamber`, `netCoordPlusSum`, `repaired_k2_network_characterization`, `netCoordPlusSum_eq_of_eqOn_card_le_two` |
| §6.6 | `lines 809–842` | `DimensionalCollapse.lean` | `strict_expressivity_reduction_relu`, `strict_expressivity_reduction_maxout`, `conformingReLUFunSubmodule`, `conformingMaxoutFunSubmodule`, `finrank_finset_fun_eq_two_pow`, `eight_le_finrank_conformingReLUFunSubmodule_braidThreeArr`, `finrank_conformingReLUFunSubmodule_le`, `finrank_conformingMaxoutFunSubmodule_le` |

## Formalization Notes & Repaired Theorems

Several results in `arXiv:2604.02480v1` omit hypotheses needed for the stated conclusions (for instance, overlap spanning and local affine realizability in Theorem 3.5, shifted circuit / dependent-set vanishing vs. unshifted circuit vanishing across Sections 4–6, chamber-wise comparability for pointwise `max` closure in Proposition 6.4, and shifted-cube chamber containment for conforming neural networks in Section 6). Every discrepancy is accompanied by a compiling Lean counterexample on genuine arrangements/matroids/networks and a sharp amended theorem; see `## Formalization Notes` for full details.
