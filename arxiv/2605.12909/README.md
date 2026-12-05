# The Mapping Index Through the Lens of the Cross-Index (`arXiv:2605.12909v1`)

Lean 4 formalization of Vuong Bui, Hamid Reza Daneshpajouh, and Roman Karasev, *"The mapping index
through the lens of the cross-index"* (`arXiv:2605.12909v1`), in
`namespace Papers.arxiv_2605_12909`.

## Formalization Notes

The notes below record two closely related statement discrepancies in Vuong Bui, Hamid Reza
Daneshpajouh, and Roman Karasev, *"The mapping index through the lens of the cross-index"*
(`arXiv:2605.12909v1`, compiled source `stabilmain.tex`), concerning the role of torsion in the
acting discrete group $G$ when passing from lower bounds involving $\mathrm{ind}_G(E_m G)$ to exact
equalities $\mathrm{ind}_G(\Delta Q) = m$. Both results hold as stated whenever $G$ contains a
nontrivial element of finite order (in particular for all nontrivial finite discrete groups), while
failing for torsion-free discrete groups such as $G = \mathbb{Z}$.

---

### 1. Theorem 1.6 (`stabilmain.tex:226–228`; proof `stabilmain.tex:663–674`)

#### Source statement

For every positive integer $n \ge 1$ and any nontrivial discrete group $G$, Theorem 1.6 asserts the
existence of a free $G$-poset $Q$ satisfying
$$\mathrm{xind}\,Q = 3n - 1 \qquad\text{and}\qquad \mathrm{ind}\,\Delta Q = 2n - 1.$$
In the proof (`stabilmain.tex:663–674`), the authors construct a continuous $G$-equivariant map
$E_{2n-1} G \to \Delta(P_G^{*n})$ and conclude on line 673 that
$$2n - 1 = \mathrm{ind}\,E_{2n-1} G \le \mathrm{ind}\,\Delta(P_G^{*n}).$$

#### Discrepancy on torsion-free discrete groups

As the authors themselves observe shortly afterward in Remark 3.9 (`stabilmain.tex:714–753`), when
$G$ is a nontrivial discrete free group such as $G = \mathbb{Z}$, its classifying space has a
$1$-dimensional free $G$-CW model, so $\mathrm{ind}_G(X) \le 1$ for every free $G$-space $X$ of
finite index; in particular $\mathrm{ind}_{\mathbb{Z}}(E_k \mathbb{Z}) = 1$ for all $k \ge 1$.
Consequently, for $G = \mathbb{Z}$ (`Multiplicative ℤ` with the discrete topology), every
$\mathbb{Z}$-poset $Q$ with finite cross-index satisfies
$$\mathrm{ind}_{\mathbb{Z}}(\Delta Q) \le 1,$$
so for every integer $n \ge 2$ (where $2n - 1 \ge 3$) no $\mathbb{Z}$-poset $Q$ can simultaneously
satisfy $\mathrm{xind}_{\mathbb{Z}} Q = 3n - 1$ and $\mathrm{ind}_{\mathbb{Z}}(\Delta Q) = 2n - 1$.

#### Formalized counterexample, non-vacuity witness, and repair

All declarations below are proved under standard Lean axioms in
`Papers/arxiv_2605_12909/LargeIndexGap.lean`:

* **Disproof for $G = \mathbb{Z}$ and $n \ge 2$**:
  `Papers.arxiv_2605_12909.not_exists_poset_large_gap_multiplicative_int` and
  `Papers.arxiv_2605_12909.not_exists_free_poset_large_gap_multiplicative_int`.
* **Non-vacuity witness**:
  `Papers.arxiv_2605_12909.nonvacuous_not_exists_poset_large_gap_multiplicative_int` (verifying
  that `Multiplicative ℤ` is a nontrivial discrete group admitting free posets of cross-index
  $3n - 1$ at $n = 2$).
* **Unconditional discrete-group inequalities**:
  `Papers.arxiv_2605_12909.xind_iteratedPosetJoin_exampleGapPoset`,
  `Papers.arxiv_2605_12909.topIndex_iteratedJoin_le_topInd_iteratedPosetJoin_exampleGapPoset`,
  and `Papers.arxiv_2605_12909.topInd_iteratedPosetJoin_exampleGapPoset_le`.
* **Amended theorems (groups with a nontrivial finite-order element, and nontrivial finite
  groups)**:
  `Papers.arxiv_2605_12909.exists_poset_large_gap_of_torsion` and
  `Papers.arxiv_2605_12909.exists_poset_large_gap_of_finite` (using Dold's equality
  `EquivariantMap.topIndex_iteratedJoin_of_torsion` proved in
  `PaperLib.Topology.BorsukUlam.DoldTheorem`).

---

### 2. Proposition 3.8 (`stabilmain.tex:693–695`; proof `stabilmain.tex:696–712`)

#### Source statement

Let $m, n \in \mathbb{N}$ satisfy $2 \le m < n$. Suppose $P$ is a connected $G$-poset satisfying
$\mathrm{xind}\,P = n - m + 1$ and $\mathrm{ind}\,\Delta P = 1$. Proposition 3.8 states that
$Q = P * Q_{m-2} G$ satisfies $\mathrm{ind}\,\Delta Q = m$ and $\mathrm{xind}\,Q = n$, invoking
$m = \mathrm{ind}\,E_m G \le \mathrm{ind}\,\Delta Q$ on line 709.

#### Discrepancy on torsion-free discrete groups

For $G = \mathbb{Z}$ (`Multiplicative ℤ`) and any integers $2 \le m < n$, the poset
$P = Q_{n - m + 1}\mathbb{Z}$ has path-connected (hence connected) order complex, free
$\mathbb{Z}$-action, $\mathrm{xind}_{\mathbb{Z}} P = n - m + 1$, and
$\mathrm{ind}_{\mathbb{Z}}(\Delta P) = 1$. However, for *every* connected $\mathbb{Z}$-poset $P$
satisfying the hypotheses of Proposition 3.8, the join $Q = P * Q_{m-2}\mathbb{Z}$ has
$\mathrm{xind}_{\mathbb{Z}} Q = n < \infty$ and therefore satisfies
$$\mathrm{ind}_{\mathbb{Z}}(\Delta Q) = 1 \ne m.$$

#### Formalized counterexample, non-vacuity witness, and repair

All declarations below are proved under standard Lean axioms in
`Papers/arxiv_2605_12909/LargeIndexGap.lean`:

* **Disproof for $G = \mathbb{Z}$ and $2 \le m < n$**:
  `Papers.arxiv_2605_12909.disproof_prop_poset_join_gap_multiplicative_int`.
* **Non-vacuity witness ($P = Q_{n - m + 1}\mathbb{Z}$)**:
  `Papers.arxiv_2605_12909.nonvacuous_disproof_prop_poset_join_gap_multiplicative_int`.
* **General discrete-group bounds**:
  `Papers.arxiv_2605_12909.prop_poset_join_gap_bounds` (proving $\mathrm{xind}\,Q = n$ and
  $\mathrm{ind}_G(E_m G) \le \mathrm{ind}_G(\Delta Q) \le m$ for every nontrivial discrete group
  $G$).
* **Amended propositions (groups with a nontrivial finite-order element, and nontrivial finite
  groups)**:
  `Papers.arxiv_2605_12909.prop_poset_join_gap_of_torsion` and
  `Papers.arxiv_2605_12909.prop_poset_join_gap_of_finite`.

## Source & Attribution

- **Title**: *The mapping index through the lens of the cross-index*
- **Author(s)**: Vuong Bui, Hamid Reza Daneshpajouh, Roman Karasev
- **Copyright**: Copyright © 2026 Vuong Bui, Hamid Reza Daneshpajouh, Roman Karasev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.12909 (`arXiv:2605.12909`, formalized version `arXiv:2605.12909v1`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Two statements in `arXiv:2605.12909v1` (`stabilmain.tex`) do not hold as stated for torsion-free discrete groups such as $G = \mathbb{Z}$ (`Multiplicative ℤ`), where $\mathrm{ind}_{\mathbb{Z}}(E_k \mathbb{Z}) = 1$ for all $k \ge 1$, while holding for all discrete groups containing a nontrivial element of finite order (in particular all nontrivial finite discrete groups):

* **Theorem 1.6 (`stabilmain.tex:226–228`, `arXiv:2605.12909v1`)**: Asserts that for every integer $n \ge 1$ and every nontrivial discrete group $G$, there exists a free $G$-poset $Q$ with $\mathrm{xind}\,Q = 3n - 1$ and $\mathrm{ind}\,\Delta Q = 2n - 1$. For $G = \mathbb{Z}$ (`Multiplicative ℤ`) and every $n \ge 2$, no such $\mathbb{Z}$-poset exists (`Papers.arxiv_2605_12909.not_exists_poset_large_gap_multiplicative_int`, `Papers.arxiv_2605_12909.not_exists_free_poset_large_gap_multiplicative_int`; standing-hypothesis non-vacuity witness `Papers.arxiv_2605_12909.nonvacuous_not_exists_poset_large_gap_multiplicative_int`). Repaired for discrete groups with a nontrivial finite-order element in `Papers.arxiv_2605_12909.exists_poset_large_gap_of_torsion` and `Papers.arxiv_2605_12909.exists_poset_large_gap_of_finite`. See `## Formalization Notes`.
* **Proposition 3.8 (`stabilmain.tex:693–695`, `arXiv:2605.12909v1`)**: Asserts that for $2 \le m < n$ and any connected $G$-poset $P$ with $\mathrm{xind}\,P = n - m + 1$ and $\mathrm{ind}\,\Delta P = 1$, $Q = P * Q_{m-2} G$ satisfies $\mathrm{ind}\,\Delta Q = m$ and $\mathrm{xind}\,Q = n$. For $G = \mathbb{Z}$ (`Multiplicative ℤ`) and every $2 \le m < n$, $\mathrm{ind}_{\mathbb{Z}}(\Delta Q) = 1 \ne m$ (`Papers.arxiv_2605_12909.disproof_prop_poset_join_gap_multiplicative_int`; non-vacuity witness `Papers.arxiv_2605_12909.nonvacuous_disproof_prop_poset_join_gap_multiplicative_int`). General bounds hold in `Papers.arxiv_2605_12909.prop_poset_join_gap_bounds`, and the equality $\mathrm{ind}_G(\Delta Q) = m$ is proved for discrete groups with a nontrivial finite-order element in `Papers.arxiv_2605_12909.prop_poset_join_gap_of_torsion` and `Papers.arxiv_2605_12909.prop_poset_join_gap_of_finite`. See `## Formalization Notes`.

No subsequent compiled statement in `stabilmain.tex` depends on the unrestricted torsion-free cases of Theorem 1.6 or Proposition 3.8; all other compiled definitions, lemmas, propositions, theorems, and corollaries in `arXiv:2605.12909v1` are formalized in full.

## Mathematical Scope and Notes

* **Topological join index and Dold's theorem**: Reusable equivariant foundations for the iterated
  topological join $E_n G = G^{*(n+1)}$ (`TopJoin.iteratedJoin`), the mapping index
  `EquivariantMap.topIndex`, Smith chain maps over $\mathbb{Z}/p\mathbb{Z}$, and Dold's equality
  $\mathrm{ind}_G(E_n G) = n$ for discrete groups containing a nontrivial finite-order element live
  in `PaperLib/Topology/BorsukUlam/{SimplexJoin,JoinIndex,LevelPosetSubdivision,ComparableChainComplex,SmithChain,DoldTheorem}.lean`.
* **Formalization notes on tacit assumptions and open questions**:
  * Cited Proposition 2.2 (`stabilmain.tex:266–271`, `[bui2023topological, Proposition 4]`) uses
    compactness of $|\mathcal{K}|$ for Lebesgue-number barycentric approximation, formalized with
    explicit `[Finite V]` / `[Finite P]` in
    `exists_barycentricSubdivision_xind_face_eq_topInd` and
    `exists_barycentricSubdivision_xind_eq_topInd`. For Corollary 3.12 (Schwarz's topological union
    inequality), `SimplicialComparison.lean` provides both the finite-complex proof via Proposition
    2.2 (`topInd_sup_le_of_finite`) and the unrestricted inequality on arbitrary, possibly infinite
    $G$-simplicial complexes (`topInd_sup_le`).
  * Proposition 2.3 (`stabilmain.tex:284–287`) tacitly assumes $G$ is nontrivial when concluding
    $\mathrm{sind}(K_{n+1} \times G) = n$, formalized with `[Nontrivial G]`.
  * Questions 1.2, 1.5, 3.7, and 4.1–4.4 are open research questions posed by the authors; the
    affirmative answer to Question 3.7 in the torsion-free case $G = \mathbb{Z}$ discussed in
    Remark 3.9 is formalized in `crossTarget_multiplicative_int_gap`.

## Module Overview

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2605_12909.lean` | Root umbrella re-exporting all leaf modules |
| `Papers/arxiv_2605_12909/Defs.lean` | `CrossTarget G n`, `xind`, `sind`, `topInd`, equivariant realizations of $\Delta(Q_n G)$ and $\mathrm{sd}(\mathcal{K})$, inequalities (2.1)–(2.4), zero-index equivalences |
| `Papers/arxiv_2605_12909/HeightCompactness.lean` | Poset height $h(P)$ (Prop. 2.7), dimension bound (Cor. 2.8), Tychonoff compactness principle (Thm. 2.10), $\mathrm{xind}\,Q_n G = n$ (Prop. 2.11), orbit-path index-zero criteria |
| `Papers/arxiv_2605_12909/PosetJoin.lean` | Poset join $P \oplus_\ell Q$ and $P^{*(k+1)}$, cross-index additivity (Prop. 3.2), simplicial and topological join/cover subadditivity (Eq. (3.1)) |
| `Papers/arxiv_2605_12909/ExampleGapPoset.lean` | Three-level gap poset $P_G$ (Ex. 3.3), $\mathrm{xind}\,P_G = 2$ (Lem. 3.4), explicit equivariant retraction and $\mathrm{ind}\,\Delta P_G = 1$ (Lem. 3.5), path-connectedness |
| `Papers/arxiv_2605_12909/LargeIndexGap.lean` | Equivariant join maps on order complexes, Thm. 1.6 and Prop. 3.8 (torsion/finite repairs + general bounds), Rem. 3.9 ($G = \mathbb{Z}$), Formalization Notes counterexamples |
| `Papers/arxiv_2605_12909/UnionDichotomy.lean` | Partition characterization of `xind` (Prop. 2.5), downward-closed union bound (Lem. 3.11), Thm. 1.3, $\mu(G) \le 2$ and $\mu(\mathbb{Z}_2) = 1$ (Def. 3.13, Thms. 3.14–3.15), move-down lemma (Lem. 3.16), Thm. 1.4, Ex. 3.17 |
| `Papers/arxiv_2605_12909/SimplicialComparison.lean` | Iterated subdivision sequence (Eq. (4.1)) and Lebesgue stabilization (Prop. 2.2), Schwarz union bound (Cor. 3.12), chromatic gap (Prop. 2.3, Rem. 2.9), `sind` partition (Prop. 2.4), Cor. 2.6 |
| `Papers/arxiv_2605_12909/SharpnessCounterexamples.lean` | 7-orbit counterexample poset (Fig. 4), $\mu(G) = 2$ and union sharpness for $|G| \ge 3$ (Thm. 3.18), unified union bound, Rems. 3.19–3.20 |

## Source-to-Lean Correspondence

| Preprint Item (`stabilmain.tex`) | Lean Declaration(s) in `Papers.arxiv_2605_12909` |
|:--- |:--- |
| Def. 1.1 (`CrossTarget`, $\mathrm{xind}$) | `CrossTarget`, `xind`, `xind_le_natCast_iff` |
| Thm. 1.3 | `xind_face_sup_le` |
| Thm. 1.4(a)–(b) | `xind_union_le_two_mul`, `xind_union_le_of_three_le_card`, `xind_union_le_of_card_eq_two`, `xind_union_le_zmod_two` |
| Thm. 1.6 | `exists_poset_large_gap_of_torsion`, `exists_poset_large_gap_of_finite`, `not_exists_poset_large_gap_multiplicative_int` |
| Def. 2.1 ($\mathrm{sind}$, $\mathrm{ind}$) | `EquivariantSimplicialMap`, `sind`, `topInd` |
| Eqs. (2.1)–(2.4) | `sind_orderComplex_le_xind`, `topInd_le_sind`, `topInd_orderComplex_le_xind`, `xind_face_le_sind` |
| Prop. 2.2 & Eq. (4.1) | `barycentricIndexSeq`, `antitone_barycentricIndexSeq`, `exists_barycentricSubdivision_xind_face_eq_topInd`, `exists_barycentricSubdivision_xind_eq_topInd`, `exists_barycentricIndexSeq_eq_topInd` |
| Prop. 2.3 | `graphProductComplex`, `sind_graphProductComplex_add_one_eq_chromaticNumber`, `sind_graphProductComplex_completeGraph`, `exists_free_complex_sind_eq_and_xind_face_le_one` |
| §2.1 zero-index equivalences & orbit paths | `topInd_eq_zero_iff_sind_eq_zero`, `topInd_orderComplex_eq_zero_iff_xind_eq_zero`, `sind_orderComplex_eq_zero_iff_xind_eq_zero`, `xind_eq_zero_iff_forall_comparability_orbit`, `sind_eq_zero_iff_forall_oneSkeleton_orbit` |
| Prop. 2.4 | `sind_orderComplex_le_natCast_iff_partition`, `sind_orderComplex_eq_natCast_iff_partition` |
| Prop. 2.5 | `xind_le_natCast_iff_partition`, `xind_eq_natCast_iff_partition` |
| Cor. 2.6 | `xind_eq_sind_of_card_eq_two`, `xind_eq_sind_zmod_two`, `xind_le_two_mul_sind`, `nat_ceil_half_xind_le_sind`, `sind_orderComplex_eq_top_iff_xind_eq_top` |
| Prop. 2.7 | `posetHeight`, `xind_le_posetHeight`, `xind_le_natCast_of_posetHeight_le` |
| Cor. 2.8 | `posetHeight_face_eq_dimension`, `topInd_le_dimension`, `topInd_le_dimension_of_face`, `topInd_le_of_dimension_le` |
| Rem. 2.9 | `dimension_graphProductComplex_le_one`, `exists_free_complex_sind_eq_and_dimension_le_one` |
| Thm. 2.10 (Compactness principle) | `xind_eq_iSup_finite_subMulAction`, `exists_finite_subMulAction_lt_of_lt` |
| Prop. 2.11 | `isEmpty_equivariantOrderHom_crossTarget_of_lt`, `xind_crossTarget` |
| Eq. (3.1), Def. 3.1, Prop. 3.2 | `instMulActionSumLex`, `xind_sumLex`, `IteratedPosetJoin`, `xind_iteratedPosetJoin`, `topInd_orderComplex_sumLex_le` |
| Ex. 3.3, Lem. 3.4, Lem. 3.5 | `ExampleGapPoset`, `posetHeight_exampleGapPoset`, `xind_exampleGapPoset`, `gapSubcomplex`, `exampleGapOrderComplexRetraction`, `topInd_exampleGapPoset` |
| Prop. 3.8 | `prop_poset_join_gap_bounds`, `prop_poset_join_gap_of_torsion`, `prop_poset_join_gap_of_finite`, `disproof_prop_poset_join_gap_multiplicative_int` |
| Rem. 3.9 ($G = \mathbb{Z}$) | `realToJoinInt`, `topIndex_real_int`, `topIndex_le_one_multiplicative_int_of_ne_top`, `crossTarget_multiplicative_int_gap` |
| Lem. 3.11 | `xind_union_le_of_isLowerSet`, `xind_sup_le_of_isLowerSet` |
| Cor. 3.12 (Schwarz union property) | `topInd_sup_le_of_finite`, `topInd_sup_le` |
| Def. 3.13, Thm. 3.14, Thm. 3.15 | `mu`, `xind_le_two_of_union_zero`, `mu_le_two`, `xind_le_one_of_union_zero_card_two`, `mu_eq_one_of_card_two`, `mu_multiplicative_zmod_two` |
| Lem. 3.16 | `exists_moveDown_decomposition` |
| Unified union inequality | `xind_union_le_mu` |
| Ex. 3.17 | `crossTargetLowerSubposet`, `crossTargetUpperSubposet`, `xind_crossTarget_split_eq`, `xind_crossTarget_split_eq_zmod_two` |
| Thm. 3.18 (Fig. 4) | `UnionCounterexPoset`, `xind_unionCounterexPoset`, `mu_eq_two_of_three_le_card`, `exists_union_sharp_of_three_le_card` |
| Rem. 3.19 | `posetHeight_unionCounterexPoset`, `topInd_unionCounterexPoset` |
| Rem. 3.20 | `sind_unionCounterexPoset`, `xind_and_sind_iteratedJoin_unionCounterexPoset`, `exists_poset_xind_minus_sind_ge` |
