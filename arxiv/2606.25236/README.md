# Notes on q-normed Spaces in Constructive Analysis (`arXiv:2606.25236`)

Lean 4 formalization of *Notes on q-normed Spaces in Constructive Analysis* by Douglas S. Bridges
(`arXiv:2606.25236` / `arXiv:2606.25236v1`, compiled TeX source `Q-normed_spaces_240626.tex`).

## Formalization Notes

The notes below record two minor formula discrepancies observed while formalizing Douglas S. Bridges,
*Notes on q-normed Spaces in Constructive Analysis*, `arXiv:2606.25236` (`arXiv:2606.25236v1`,
compiled source file `Q-normed_spaces_240626.tex`), together with the counterexamples and repaired
formulations verified in Lean 4.

### 1. Radius variable in the definition of the open ball `B(a, r)`

- **Source location**: Section "Introduction", `Q-normed_spaces_240626.tex`, lines 183–184 (and
  surrounding text on lines 189–194), `arXiv:2606.25236` (`arXiv:2606.25236v1`).
- **Source statement**: The open ball of center `a ∈ X` and radius `r > 0` is written as
  $$B(a, r) \equiv \left\{ x \in X : \exists_{r'}(0 < r' < r \wedge \forall_{i \in I}(\|x - a\|_i < r)) \right\},$$
  followed by the remarks that open and closed balls reduce to the standard ones when `X` is a
  normed space and that `τ_{qX}`-open sets are subsets `S` containing some `B(x, r)` around each
  `x ∈ S`.
- **Note**: In the inner inequality `\|x - a\|_i < r`, the final `r` is a typographic slip
  for `r'`, leaving the existential witness `0 < r' < r` unused. When `I` is infinite, requiring
  only `∀ i ∈ I, \|x - a\|_i < r` allows `sup_{i ∈ I} \|x - a\|_i = r`: on the one-dimensional
  q-normed space `(ℝ, (\|\cdot\|_n)_{n ≥ 0})` with `\|x\|_n = (1 - 1/(n + 2))|x|` (where every
  element is normable with q-norm `\|x\| = |x|`), the literal set `B_{\mathrm{lit}}(0, 1)` equals
  `[-1, 1]`, contains the boundary point `1` of q-norm `1`, and fails to be `τ_{qX}`-open (under
  either ball definition).
- **Lean counterexample and repair (`Basic.lean`)**:
  - Counterexample on the genuine q-normed space `asympUnitRealQNorm` (`instIsQNormAsympUnitRealQNorm`,
    `qnorm_asympUnitRealQNorm`): `one_mem_literalOpenBall_asympUnitRealQNorm`,
    `one_notMem_openBall_asympUnitRealQNorm`, `not_isQOpen_literalOpenBall_asympUnitRealQNorm`, and
    `not_exists_literalOpenBall_subset_asympUnitRealQNorm`.
  - Repair: `openBall` replaces `< r` with `< r'`, for which `isQOpen_openBall` and
    `mem_openBall_iff_qnorm_lt` hold unconditionally.

### 2. Second branch condition in the Brouwerian seminorm family on `ℝ`

- **Source location**: Section "Finite-dimensional q-normed spaces", `Q-normed_spaces_240626.tex`,
  lines 954–965 and 976–977, `arXiv:2606.25236` (`arXiv:2606.25236v1`).
- **Source statement**: Given an arbitrary binary sequence `(a_n)_{n ≥ 1}` with `a_1 = 0`, the
  seminorms `\|\cdot\|_n` (`n ≥ 1`) on `ℝ` are defined piecewise by `(1 - a_n)|x|` if `a_n = 0` or
  `a_{n-1} = 1`, and `2|x|` if `a_n = 1 - a_{n-1}`; lines 976–977 then infer `a_N = 1` from
  `a_N = 1 - a_{N-1}` when `\|1\|_N > 1`.
- **Note**: Without a monotonicity assumption on `(a_n)_{n ≥ 1}`, both branch conditions
  `a_n = 0 ∨ a_{n-1} = 1` and `a_n = 1 - a_{n-1}` hold simultaneously at any downward transition
  `(a_{n-1}, a_n) = (1, 0)` (since `0 = 1 - 1`), prescribing conflicting values `|x|` and `2|x|`
  for `x ≠ 0`, while `a_N = 1 - a_{N-1}` holds with `a_N = 0 ≠ 1`. For nondecreasing binary
  sequences `(a_n)`, `(1, 0)` cannot occur and `a_n = 1 - a_{n-1}` coincides with the upward
  transition `a_n = 1 ∧ a_{n-1} = 0`.
- **Lean counterexample and repair (`BrouwerianCounterexamples.lean`)**:
  - Counterexample on `oscillatingBinarySeq` (`a_1 = 0, a_2 = 1, a_3 = 0, ...`):
    `oscillatingBinarySeq_zero` and `literalBranches_overlap_and_conflict`, alongside equivalence
    on monotone binary sequences `literalBranch2_iff_of_monotone`.
  - Repair: `brouwerianCoeff` and `brouwerianQNorm` use the upward transition condition
    `a_n = 1 ∧ a_{n-1} = 0` for the `2|x|` branch, making the cases mutually exclusive and
    exhaustive for all binary sequences with `a_1 = 0` and preserving both Brouwerian arguments in
    full.

### Routine Constructive Conventions Made Explicit

The following standard conventions of Bishop's constructive analysis are encoded directly in the
Lean definitions and are not counted as discrepancies:

- **Inhabited index and approximation sets**: Seminorm index sets carry `Nonempty I` (`IsQNorm`),
  finitely enumerable sets satisfy `S.Nonempty ∧ S.Finite` (`IsFinitelyEnumerable`), and located
  subsets satisfy `S.Nonempty` (`IsQLocatedIn`), matching Bridges–Vîță (*Techniques of Constructive
  Analysis*, 2006, Sections 1.1 and 2.2) so that real suprema and infima exist without empty-set
  degeneracies.
- **Separated locally convex spaces and real scalars**: Equality `x = y ↔ ∀ i ∈ I, \|x - y\|_i = 0`
  (lines 130–131) corresponds to Hausdorffness (`T2Space`) in Theorem 15, and the
  dual space `X^*` uses real-valued bounded linear functionals (`DualQSpace`, matching Footnote 3's
  restriction to real linear spaces despite the notation `\mathcal{B}(X, \mathbf{C})` on line 379).

## Source & Attribution

- **Title**: *Notes on q-normed Spaces in Constructive Analysis*
- **Author(s)**: Douglas S. Bridges
- **Copyright**: Copyright © 2026 Douglas S. Bridges (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.25236 (`arXiv:2606.25236` / `arXiv:2606.25236v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero custom axioms, exported under `Papers/arxiv-2606.25236.lean` inside
`namespace Papers.arxiv_2606_25236`.

A **q-normed space** `(X, (\|\cdot\|_i)_{i \in I})` is a real vector space `X` equipped with a
pointwise bounded, separating family of seminorms (`SeminormFamily ℝ X I`, modeled by `IsQNorm`).
In Bishop's constructive analysis, pointwise boundedness of `\{\|x\|_i : i \in I\}` does not imply
the existence of the supremum norm `\|x\| = \sup_{i \in I} \|x\|_i`. Because Lean with standard
axioms includes classical choice on `ℝ`, a naive existential formalization would collapse
constructive normability and omniscience reductions to classical tautologies. To preserve both full
`Mathlib` compatibility and the constructive content of every argument in the preprint:

1. **Constructive witness chains**: Order-locatedness (`IsOrderLocatedAbove`), explicit interval
   trisection (`exists_isLUB_of_isOrderLocatedAbove`), singleton/finitely-enumerable locatedness
   equivalences, kernel locatedness characterizations (`isNormable_dual_iff_isQLocated_ker`), and
   total-boundedness partitions (`IsQTotallyBounded.of_isQLocatedIn`) are proved by following the
   paper's explicit witness constructions on general pointwise-bounded seminorm families without
   classical supremum shortcuts.
2. **Duality, uniform convexity, and Milman–Pettis**: Operator, dual, and bidual q-normed spaces
   (`BoundedQLinearMap`, `DualQSpace`, `DoubleDualQSpace`), strong uniqueness of norm-attaining unit
   vectors (`exists_normOne_apply_eq_qnorm_and_stronglyUnique`), pliancy (`IsPliant`), and the
   constructive Milman–Pettis theorem (`milman_pettis_qnormed`) are established and instantiated on
   both normed Hilbert spaces and a genuine infinite-dimensional multi-seminorm sequence space on
   `\ell^2(\mathbb{N}, \mathbb{R})` (`asympHilbertQNorm`).
3. **Brouwerian counterexamples via quantitative, topological, and Weihrauch reductions**: On the
   one-dimensional Brouwerian q-normed space `(ℝ, brouwerianQNorm a)`, we prove the exact
   quantitative witness-extraction lemmas (`1 < \|1\|_\infty \Rightarrow \exists N, a_N = 1`,
   `\|1\|_\infty < 2 \Rightarrow \forall n, a_n = 0`, and the `(1/4)`-approximation supremum bounds
   `\xi \le 1/2` vs `\xi > 3/4`), the direct cotransitive reductions to `LPO` and `WLPO`,
   unconditional Cantor-space discontinuity of norm and `(1/4)`-approximation selectors, and strong
   Weihrauch reductions from `Computability.lpoProblem` (`brouwerianNormOneProblem`,
   `brouwerianQuarterApproxSupProblem`).

See `## Formalization Notes` for two minor formula discrepancies repaired during
formalization (with compiling counterexamples). Sections "For the future" and "Disclaimer" contain
expository remarks without formal mathematical statements.

## Module Structure

| Module | Source Coverage (`Q-normed_spaces_240626.tex`) | Key Results |
|:--- |:--- |:--- |
| `Papers/arxiv-2606.25236/Basic.lean` | Section "Introduction" (lines 79–355, 428–493): Eq. (1), Propositions 1, 2, 3, 5, sequential lemmas | `IsQNorm`, `IsNormable`, `qnorm`, `openBall`, `qnormTopology`, locally convex continuity bridges, bounded linear maps TFAE, locatedness TFAE |
| `Papers/arxiv-2606.25236/Duality.lean` | Section "Introduction" (lines 364–426, 494–710): Eq. (2), Propositions 4, 6, 7, 8, Theorem 9 | `BoundedQLinearMap`, `DualQSpace`, `DoubleDualQSpace`, `isNormable_dual_iff_isQLocated_ker`, strong norm-attainment, `milman_pettis_qnormed`, `asympHilbertQNorm` |
| `Papers/arxiv-2606.25236/TotalBoundedness.lean` | Section "Total boundedness" (lines 712–845): Proposition 10, Corollaries 11, 12, Propositions 13, 14 | `IsEpsApprox`, `IsQTotallyBounded`, image preservation, constructive `sup`/`inf` attainment, locatedness equivalences |
| `Papers/arxiv-2606.25236/FiniteDimensional.lean` | Section "Finite-dimensional q-normed spaces" (lines 846–950): Theorem 15, Eq. (4), Corollary 16, Propositions 17, 18 | `canonicalCoordEquiv`, `nonempty_homeomorph_euclideanSpace_of_finrank`, `isQBiUniformContinuousUniv_canonicalCoordEquiv`, `coordFunctional`, `isQLocallyCompact_of_finiteDimensional` |
| `Papers/arxiv-2606.25236/BrouwerianCounterexamples.lean` | Section "Finite-dimensional q-normed spaces" (lines 952–1050): `LPO` and `WLPO` Brouwerian counterexamples | `brouwerianQNorm`, cotransitive `LPO`/`WLPO` reductions, Cantor-space discontinuity, `strongWeihrauchReducible_lpo_brouwerianNormOne`, `strongWeihrauchReducible_lpo_brouwerianQuarterApproxSup` |
| `Papers/arxiv-2606.25236.lean` | Paper umbrella | Re-exports all five modules above |
