# Closed Discrete Bases in Countable Boolean Topological Groups (`arXiv:2604.07948v3`)

A Lean 4 formalization of Ol'ga Sipacheva's paper proving that every countable $T_0$ (equivalently Hausdorff) Boolean topological group admits a closed discrete Boolean basis, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement refinements made while formalizing the Boolean topological group case (over $\mathbb{F}_2$) of Ol'ga Sipacheva's paper *Closed discrete bases in countable-dimensional topological vector spaces* (`arXiv:2604.07948v3`; earlier preprint version titled *Any countable Boolean topological group has a closed discrete basis*).

### 1. Cauchy Sequences in $G_{=1} = \mathscr{E}'$ (Lemma 5, `base.tex` lines 221–232)

- **Compiled source statement (`base.tex` lines 221–224)**:
  > **Lemma 5**. Each Cauchy sequence in $G_{=1} = \mathscr{E}'$ converges to $\mathbf{0}$.
- **Note**:
  Taken literally, an eventually constant sequence in $G_{=1} = \mathscr{E}'$, such as the constant sequence $u_k = e'_1$ for all $k \in \mathbb{N}$, is Cauchy in $G_{=1}$ and converges to $e'_1 \neq \mathbf{0}$ rather than $\mathbf{0}$. In the proof (`base.tex` line 229), the argument invokes the inequality $\|e'_{n_{k''}}\| \le \|e'_{n_{k'}} + e'_{n_{k''}}\|$ whenever $n_{k''} > n_{k'}$, which requires the sequence of basis indices $(n_k)_{k \in \mathbb{N}}$ to be unbounded (equivalently, the sequence $(e'_{n_k})_{k \in \mathbb{N}}$ in $G_{=1}$ is not eventually constant, or has infinitely many pairwise distinct terms).
- **Formalized counterexample**:
  In `Papers/arxiv-2604.07948/MinNormBasis.lean`, `Papers.arxiv_2604_07948.DyadicBooleanGroup` constructs the countably infinite non-discrete normed Boolean group $\bigoplus_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ with norm $\|f\| = \sum_{k \in \operatorname{supp}(f)} 2^{-(k+1)}$ (for which the inductive minimum-norm basis $\mathscr{E}'$ coincides with the standard basis $\mathscr{E}$), and `Papers.arxiv_2604_07948.exists_cauchySeq_mem_reducedLengthEqSet_one_not_tendsto_zero` exhibits a Cauchy sequence in $G_{=1} = \mathscr{E}'$ that does not converge to $0$.
- **Amended formalization**:
  In `Papers/arxiv-2604.07948/MinNormBasis.lean`, we formalize both the sharp dichotomy and the exact hypothesis needed by the main theorem:
  - `Papers.arxiv_2604_07948.eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis`: every Cauchy sequence in $G_{=1} = \mathscr{E}'$ is either eventually constant or converges to $0$.
  - `Papers.arxiv_2604_07948.tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const` (along with `tendsto_zero_of_cauchySeq_minNormBasis_of_infinite_range` and `tendsto_zero_of_cauchySeq_minNormBasis_of_injective`): every Cauchy sequence in $G_{=1} = \mathscr{E}'$ that is not eventually constant converges to $0$. Every application of Lemma 5 in the proof of the main theorem (`base.tex` lines 349, 351, 361) concerns a sequence in $G_{=1}$ converging to a point outside $G$ or having infinitely many distinct terms, where the amended hypothesis holds unconditionally.

## Source & Attribution

- **Title**: *Closed discrete bases in countable-dimensional topological vector spaces* (earlier preprint title: *Any countable Boolean topological group has a closed discrete basis*)
- **Author(s)**: Ol'ga Sipacheva
- **Copyright**: Copyright © 2026 Ol'ga Sipacheva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.07948 (`arXiv:2604.07948v3`); arXiv math.GN (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Standing Conventions

- **Axioms**: Every theorem in `Papers/arxiv-2604.07948/` and its supporting prerequisite module `PaperLib/Topology/Algebra/Group/ArhangelskiiCondensation.lean` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry` placeholders.
- **Separation convention**: Following standard topological-group conventions in Arhangel'skiĭ (1979) and Engelking (1989) cited in `base.tex`, topological groups are assumed to satisfy the $T_0$ separation axiom (`[T0Space G]`, which for topological groups is equivalent to Hausdorffness). Without $T_0$ separation—for instance, on $\mathbb{Z}/2\mathbb{Z}$ endowed with the indiscrete topology—no nontrivial closed subset exists and Arhangel'skiĭ's condensation theorem does not apply.
- **Statement refinement**: Lemma 5 (`base.tex` lines 221–232) is formalized in its sharp dichotomy and non-eventually-constant forms; see `## Formalization Notes` for the exact statement comparison and counterexample.

## Module Structure

- [`Papers/arxiv-2604.07948.lean`](Papers/arxiv_2604_07948/): Top-level re-export module for `Papers.arxiv_2604_07948`.
- [`Papers/arxiv-2604.07948/BooleanBasis.lean`](Papers/arxiv_2604_07948/BooleanBasis.lean): Equivalence between Boolean groups (`AddGroup.IsBooleanAddGroup`) and $\mathbb{F}_2$-vector spaces (`Module (ZMod 2)`), symmetric-difference subset sums, word cancellation reduction, Boolean bases (`IsBooleanBasis`, `IsBooleanBasisMul`), and unique strictly increasing basis expansions (`base.tex` lines 54–76, 148–150).
- [`Papers/arxiv-2604.07948/MinNormBasis.lean`](Papers/arxiv_2604_07948/MinNormBasis.lean): Inductive minimum-norm basis $\mathscr{E}'$ (`minNormBasis`), leading-index norm minimality (Lemma 1), exponential letter-norm estimates (Lemma 2), discreteness of exact reduced-length strata $G_{=n}$ (Lemma 3), closedness of bounded reduced-length strata $G_{\le k}$ (Lemma 4), and the Cauchy sequence dichotomy in $G_{=1} = \mathscr{E}'$ together with the `DyadicBooleanGroup` witness (Lemma 5).
- [`Papers/arxiv-2604.07948/ClosedDiscreteBasis.lean`](Papers/arxiv_2604_07948/ClosedDiscreteBasis.lean): Maximum-index map $\max : G \to \mathbb{N}$ (`maxBasisIndex`, `base.tex` lines 234–242), Sipacheva's shifted basis $\mathscr{E}''$ in the norm completion $\widehat{G}$, and the main theorem (`exists_closed_discrete_isBooleanBasis`, `exists_closed_discrete_isBooleanBasisMul`, `base.tex` lines 99–101 and 248–369).
- [`PaperLib/Topology/Algebra/Group/ArhangelskiiCondensation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Topology/Algebra/Group/ArhangelskiiCondensation.lean): Reusable general-topology prerequisites—Arhangel'skiĭ's condensation theorem for $T_0$ topological groups of countable network weight, Graev's continuous group-norm metrization theorem, and permanence of closed and discrete subsets under topology refinement.

## Key Declarations (`namespace Papers.arxiv_2604_07948`)

| Source item (`base.tex`) | Lean declaration |
|:--- |:--- |
| Boolean basis (`base.tex` lines 55–61) | `IsBooleanBasis`, `IsBooleanBasisMul`, `isBooleanBasis_iff_linearIndependent_and_span_eq_top` |
| Word reduction (`base.tex` lines 69–75) | `list_sum_cancel_dup_of_isBooleanAddGroup`, `exists_nodup_sublist_sum_eq_of_isBooleanAddGroup` |
| Lemma 1 (lines 120–131) | `minNormBasis`, `span_minNormBasisVec_le`, `isBooleanBasis_range_minNormBasis`, `norm_minNormBasis_max'_le_sum`, `norm_minNormBasis_last_le_sum` |
| Lemma 2 (lines 152–159) | `norm_minNormBasis_le_two_pow_mul`, `norm_minNormBasis_mem_le_two_pow_filter` |
| Lemma 3 (lines 184–187) | `isDiscrete_reducedLengthEqSet_minNormBasis`, `isDiscrete_range_minNormBasis` |
| Lemma 4 (lines 205–208) | `isClosed_reducedLengthLESet_minNormBasis` |
| Lemma 5 (lines 221–224) | `eventually_const_or_tendsto_zero_of_cauchySeq_minNormBasis`, `tendsto_zero_of_cauchySeq_minNormBasis_of_not_eventually_const` |
| Main Theorem (lines 99–101) | `exists_closed_discrete_isBooleanBasis_of_normed`, `exists_closed_discrete_isBooleanBasis`, `exists_closed_discrete_isBooleanBasisMul` |
