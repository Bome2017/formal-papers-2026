# An LP Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism

Lean 4 (`v4.36.0`) formalization of the mathematical theory, linear-programming lifting theorem, and polynomial-time counting algorithm of Jincheng Guan, Shuai Shao, and Ke Shi, *"An LP Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism"* (`arXiv:2607.27961`).

## Overview

For a complex-valued Eulerian orientation signature family $\mathcal{F}$ (even-arity functions supported on half-Hamming-weight inputs $\mathrm{HW}^=$), the paper resolves the tractable side of the $\#\mathrm{EO}$ dichotomy: whenever $\mathcal{F} \subseteq \mathrm{Pol}^\uparrow(\oplus_3)$ or $\mathcal{F} \subseteq \mathrm{Pol}^\downarrow(\oplus_3)$ and $\mathcal{F} \subseteq \mathrm{EO}^{\mathcal{A}}$ or $\mathcal{F} \subseteq \mathrm{EO}^{\mathcal{P}}$, $\#\mathrm{EO}(\mathcal{F})$ is solvable in deterministic polynomial time.

Rather than assuming external black-box solvers for rational linear programming or the tractable classes $\mathcal{A}$ and $\mathcal{P}$, this formalization proves **every algorithmic and structural component unconditionally under standard Lean axioms**:

1. **Quasi-polymorphism and cubic-potential LP lifting** (`Defs`, `Pairwise`, `CubicLP`): formalizes $\#\mathrm{EO}$ grids, polymorphisms via `Cslib.Logic.IsPolymorphism`, up-/down-polymorphisms $\mathrm{Pol}^\uparrow(\oplus_3)$ and $\mathrm{Pol}^\downarrow(\oplus_3)$, classes $\mathcal{A}$, $\mathcal{P}$, $\mathrm{EO}^{\mathcal{A}}$, $\mathrm{EO}^{\mathcal{P}}$, the Remark 2.16 counterexample, the arity-56 signature $f_{56}$, the LP relaxation $\mathsf{L}(\Omega)$ and polytope $\mathsf{P}(\Omega)$, and the full cubic-potential proof that every LP feasible support set $\mathcal{L}(f_v)$ is an affine linear subspace over $\mathbb{F}_2$ (Theorem 3.4 / Theorem 4.5).
2. **Unconditional polynomial-time rational LP solver** (`RoundedEllipsoid`, `KhachiyanLP`): proves `Cslib.Complexity.LPFeasibility ∈ Cslib.Complexity.P Cslib.Complexity.LPFeasibility.encSystem` on plain multi-tape Turing machines via a finite-precision fixed-point Khachiyan ellipsoid algorithm with rigorous Loewner-order rounding analysis and exact rational-perturbation reduction.
3. **Unconditional polynomial-time $\#\mathrm{EO}(\mathcal{A})$ and $\#\mathrm{EO}(\mathcal{P})$ solvers** (`QuadraticGaussSum`, `ClassABasis`, `TractableClassA`, `ClassPComponent`, `TractableClassP`): proves Theorem 2.12 directly on plain multi-tape Turing machines by constructing an exact polynomial-time quadratic Gauss sum evaluator over binary affine subspaces (`qgsEval`) for $\mathcal{A}$ and a connected-component factorization evaluator (`evalClassP`) for $\mathcal{P}$.
4. **Algorithm 1, Proposition 3.5, and Theorem 1.1** (`GridEncoding`, `LPQueries`, `Algorithm`): builds the homogenized integer LP queries (`O(n \cdot s)` calls), verifies exactness and polynomial runtime of Algorithm 1 (`lpBasedEOAlgA`, `lpBasedEOAlgP`), establishes Theorem 1.1 (`thm_main_tractable`), and verifies an unconditional non-degenerate joint-hypothesis witness (`witness_nonvacuity`, $n = 2, m = 4, \#\mathrm{EO} = 4 \neq 0$).

### Scope Note

All self-contained definitions, remarks, lemmas, propositions, algorithms, and the main tractability theorem proved in `arXiv:2607.27961` are formalized unconditionally under standard Lean axioms. The two externally cited $\#\mathrm{P}$-hardness context results mentioned in the paper—the prior $\mathrm{FP}^{\mathrm{NP}}$ vs. $\#\mathrm{P}$-hard dichotomy of Meng–Shao–Xu (cited as Theorem 2.17) and the odd-arity complex Holant reduction (stated as Corollary 1.2 by citing the external hardness theorem)—are external literature results and are not axiomatized here.

## Source & Attribution

- **Title**: *An LP Algorithm for Counting Eulerian Orientations Through the Lens of Quasi-polymorphism*
- **Author(s)**: Jincheng Guan, Shuai Shao, Ke Shi
- **Copyright**: Copyright © 2026 Jincheng Guan, Shuai Shao, Ke Shi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.27961 (`arXiv:2607.27961`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live under `namespace Papers.arxiv_2607_27961` and are re-exported by [arxiv-2607.27961.lean](Papers/arxiv_2607_27961/).

| Module | Contents |
|---|---|
| [Defs.lean](Papers/arxiv_2607_27961/Defs.lean) | Hamming-weight partition `hwEq`/`hwGt`/`hwLt`, `SignatureGrid`, `#EO` evaluation, `IsEffectiveOrientation`, `locallyEffectiveSupport`, `ttIndicator`, `IsPolXor3` (via `Cslib.Logic.IsPolymorphism`), `IsUpPolXor3`, `IsDownPolXor3`, `IsClassA`, `IsClassP`, `PerfectPairing`, `IsEOClassA`, `IsEOClassP`; Lemma 2.5, Remark 2.8, Lemma 2.9, Remark 2.11. |
| [Pairwise.lean](Papers/arxiv_2607_27961/Pairwise.lean) | Character orthogonality and constructive column-partition perfect pairing (Lemma 2.13), lifting affine subsets of `HW^=` to pairwise-opposite supersets in $\mathcal{A}$ and $\mathcal{P}$ (Lemma 2.15), and the 6-variable non-closure counterexample in $\mathcal{P}$ (Remark 2.16). |
| [CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean) | Linear system `InPolytope` / `polytope`, `lpFeasibleSupport` $\mathcal{L}(f_v)$, compactness and supremum equivalence (Lemma 3.1, Definition 3.2, Lemma 3.3), cubic potential $\Psi_v(\lambda)$ and lifting theorem (Lemma 4.1, Corollary 4.2, Lemma 4.3, Theorem 3.4 / Theorem 4.5), and the arity-56 signature `f56` (Section 1, Lemma 4.4). |
| [RoundedEllipsoid.lean](Papers/arxiv_2607_27961/RoundedEllipsoid.lean) | Loewner order monotonicity of determinant and inverse, inflated rounded central-cut containment and volume contraction, and exact perturbation equivalence for rational LP feasibility. |
| [KhachiyanLP.lean](Papers/arxiv_2607_27961/KhachiyanLP.lean) | Finite-precision fixed-point Khachiyan ellipsoid algorithm (`khachiyanDecide`), exact soundness and completeness (`khachiyanDecide_eq_true_iff`), and plain multi-tape Turing-machine proof `lpFeasibility_mem_P`. |
| [QuadraticGaussSum.lean](Papers/arxiv_2607_27961/QuadraticGaussSum.lean) | Exact polynomial-time evaluator (`qgsEval`) for quadratic Gauss sums $\sum_{Ax=b} i^{Q(x)}$ over binary affine subspaces (`giToComplex_qgsEval`, `computableInPolyTime_qgsEval`). |
| [GridEncoding.lean](Papers/arxiv_2607_27961/GridEncoding.lean) | Gaussian-rational arithmetic (`GaussRat`), discrete `#EO` grid encoding (`EncodedEOGrid`, `EncodedEOGrid.Represents`), executable Lemma 2.13 pairing finder (`findPairingList`), grid restriction (`restrictGridByPairings`), and polynomial-time proofs. |
| [ClassPComponent.lean](Papers/arxiv_2607_27961/ClassPComponent.lean) | Port-to-edge lookup (`portEdge`) and polynomial-time connected-component weight evaluation (`compWeight`, `sum_validEdgeAssign_eq_prod_compWeight`) for `#EO(\mathcal{P})`. |
| [LPQueries.lean](Papers/arxiv_2607_27961/LPQueries.lean) | Homogenized integer LP systems (`lpFeasibilitySystem`, `lpSupportQuery`), Farkas-lemma real-to-rational bridge (`lpFeasibility_of_exists_real`), exact equivalence with `polytope` and `lpFeasibleSupport`, query count bound `lpQueryCount_le`, and polynomial-time `lpFilterSupports`. |
| [ClassABasis.lean](Papers/arxiv_2607_27961/ClassABasis.lean) | Executable $\mathbb{F}_2$ RREF pivot basis (`rrefBasis`, `rrefBasis_spec`), Gaussian-rational phase decoders (`gaussRatToZ4`, `isNegOneGaussRat`), mod-4 quadratic phase decomposition (`isClassA_quad_decomp`), and polynomial-time certificates. |
| [TractableClassP.lean](Papers/arxiv_2607_27961/TractableClassP.lean) | Canonical factorization of $\mathcal{P}$ signatures (`isClassP_canonical_factorization`) and exact polynomial-time `#EO(\mathcal{P})` solver (`evalClassP`, `grToComplex_evalClassP`, `computableInPolyTime_evalClassP`; Theorem 2.12 for $\mathcal{P}$). |
| [TractableClassA.lean](Papers/arxiv_2607_27961/TractableClassA.lean) | Exact polynomial-time `#EO(\mathcal{A})` solver reducing to `qgsEval` (`evalClassA`, `grToComplex_evalClassA`, `computableInPolyTime_evalClassA`; Theorem 2.12 for $\mathcal{A}$). |
| [Algorithm.lean](Papers/arxiv_2607_27961/Algorithm.lean) | Algorithm 1 (`lpRestrictGrid`, `lpBasedEOAlgA`, `lpBasedEOAlgP`), Proposition 3.5 (`prop_algorithm_correctness_A`, `prop_algorithm_correctness_P`, `prop_algorithm_query_count`, `computableInPolyTime_lpBasedEOAlgA`, `computableInPolyTime_lpBasedEOAlgP`), Theorem 1.1 (`thm_main_tractable`), and non-degenerate witness (`witness_nonvacuity`). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) |
|---|---|
| Section 1, $f_{56}$ example | `R56`, `f56`, `f56_isEOSignature`, `f56_isUpPolXor3`, `f56_not_isPolXor3` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Theorem 1.1 (tractable side) | `thm_main_tractable` ([Algorithm.lean](Papers/arxiv_2607_27961/Algorithm.lean)) |
| Definitions 2.1–2.4, 2.6 | `hammingWeight`, `IsEOSignature`, `SignatureGrid`, `SignatureGrid.ceoEval`, `SignatureGrid.IsEffectiveOrientation`, `SignatureGrid.DecisionEO`, `SignatureGrid.locallyEffectiveSupport`, `SignatureGrid.ttIndicator` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Lemma 2.5 | `SignatureGrid.ceoEval_restrictGrid_eq` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Definition 2.7 & Remark 2.8 | `ternaryXor`, `IsPolXor3`, `IsUpPolXor3`, `IsDownPolXor3`, `IsAffineSet`, `isPolXor3_iff_isAffineSet` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Lemma 2.9 | `isAffineSet_locallyEffectiveSupport` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Definition 2.10 & Remark 2.11 | `AffineForm`, `IsClassA`, `PFactor`, `IsClassP`, `isAffineSet_support_of_isClassA`, `isAffineSet_support_of_isClassP` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Theorem 2.12 (tractability of $\mathcal{A}, \mathcal{P}$) | `grToComplex_evalClassA`, `computableInPolyTime_evalClassA` ([TractableClassA.lean](Papers/arxiv_2607_27961/TractableClassA.lean)); `grToComplex_evalClassP`, `computableInPolyTime_evalClassP` ([TractableClassP.lean](Papers/arxiv_2607_27961/TractableClassP.lean)) |
| Lemma 2.13 | `exists_perfectPairing_of_isAffine_hwEq`, `findPerfectPairing_spec` ([Pairwise.lean](Papers/arxiv_2607_27961/Pairwise.lean)); `findPairingList_spec`, `computableInPolyTime_findPairingList` ([GridEncoding.lean](Papers/arxiv_2607_27961/GridEncoding.lean)) |
| Definition 2.14 | `PerfectPairing`, `pairingSet`, `IsEOClassA`, `IsEOClassP` ([Defs.lean](Papers/arxiv_2607_27961/Defs.lean)) |
| Lemma 2.15 | `exists_superset_isClassP_of_isEOClassP`, `exists_superset_isClassA_of_isEOClassA`, `isClassA_restrict_of_isEOClassA` ([Pairwise.lean](Papers/arxiv_2607_27961/Pairwise.lean)) |
| Remark 2.16 | `remark216Sig_isClassP`, `remark216Sig_isEOClassP`, `remark216Subspace_isAffine`, `not_isClassP_restrict_remark216Sig` ([Pairwise.lean](Papers/arxiv_2607_27961/Pairwise.lean)) |
| Linear system $\mathsf{L}(\Omega)$ & Lemma 3.1 | `InPolytope`, `polytope`, `ttIndicator_inPolytope` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Definition 3.2 | `lpFeasibleSupport`, `mem_lpFeasibleSupport_iff_sSup_pos` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Lemma 3.3 | `locallyEffectiveSupport_subset_lpFeasibleSupport`, `lpFeasibleSupport_subset_support` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Theorem 3.4 / Theorem 4.5 | `isAffineSet_lpFeasibleSupport` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Algorithm 1 | `lpRestrictGrid`, `lpBasedEOAlgA`, `lpBasedEOAlgP` ([Algorithm.lean](Papers/arxiv_2607_27961/Algorithm.lean)) |
| Proposition 3.5 | `prop_algorithm_correctness_A`, `prop_algorithm_correctness_P`, `prop_algorithm_query_count`, `computableInPolyTime_lpBasedEOAlgA`, `computableInPolyTime_lpBasedEOAlgP` ([Algorithm.lean](Papers/arxiv_2607_27961/Algorithm.lean)) |
| Lemma 4.1 | `cubicPotential_eq_sum_delta`, `cubicPotential_nonneg_of_up`, `cubicPotential_nonpos_of_down` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Corollary 4.2 | `cubicPotential_eq_zero`, `cubicTerm_eq_zero` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Lemma 4.3 | `xor3_mem_support_of_mem_lpFeasibleSupport` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Lemma 4.4 | `card_lpFeasibleSupport_f56_le_two`, `isAffineSet_lpFeasibleSupport_f56` ([CubicLP.lean](Papers/arxiv_2607_27961/CubicLP.lean)) |
| Non-vacuity witness | `witness_nonvacuity` ([Algorithm.lean](Papers/arxiv_2607_27961/Algorithm.lean)) |
