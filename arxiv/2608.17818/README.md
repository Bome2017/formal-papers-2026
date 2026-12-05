# Integer Quadratic Programming is $\mathrm{W}[1]$-Hard Parameterized by the Number of Variables

- **Author**: Anton Herrmann
- **Source**: `arXiv:2608.17818v1` (https://arxiv.org/abs/2608.17818)
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`)

## Scope and Formalization Summary

This directory contains a complete, `sorry`-free Lean 4 formalization of Anton Herrmann,
*Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of Variables*
(`arXiv:2608.17818v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with no additional axioms.

The formalization covers all definitions, geometric secant/tangent constructions (including
Figure 1), lemmas, and the main theorem of the paper:

1. **Integer Linear Programming, Integer Quadratic Programming, and Parameterized Complexity**:
   - Integer Linear Programming (`Papers.arxiv_2608_17818.ILPInstance`) and Integer Quadratic
     Programming (`Papers.arxiv_2608_17818.IQPInstance`,
     `Papers.arxiv_2608_17818.IQPDecisionInstance`) over integer vectors
     $x \in \mathbb{Z}^n$ (`Fin n → ℤ`) with symmetric quadratic form matrix
     $Q \in \mathbb{Z}^{n \times n}$ (`Matrix.IsSymm`), constraint matrix
     $A \in \mathbb{Z}^{m \times n}$, linear objective vector $c \in \mathbb{Z}^n$, right-hand side
     $b \in \mathbb{Z}^m$, and decision threshold $d \in \mathbb{Z}$.
   - Maximum coefficient magnitude $\alpha = \max(\max_{i,j} |Q_{ij}|, \max_{i,j} |A_{ij}|)$
     (`IQPInstance.maxCoeffAbs`), separable concave objective structure
     (`IQPInstance.IsSeparableConcave`), canonical embedding of ILP into IQP (`ILPInstance.toIQP`),
     and an injective binary list encoding (`encodeIQPDecision`, `encodeIQPDecision_injective`).
   - Fixed-parameter tractable time $f(k) \cdot |x|^{O(1)}$ on multi-stack Turing machines
     (`Papers.arxiv_2608_17818.ComputableInFPTTime`, `Papers.arxiv_2608_17818.IsFPT`),
     parameterized many-one reductions (`Papers.arxiv_2608_17818.ParameterizedReduction`),
     and $\mathrm{W}[1]$-hardness (`Papers.arxiv_2608_17818.IsW1Hard`) via parameterized
     reductions from the canonical $k$-Independent Set problem (`independentSetLanguage`,
     `independentSetParam`).

2. **Choice Constraints, Claims 1 and 2, Figure 1, and Lemma 1**:
   - Secant lines $h_r(x) = (2r + 1)x - r(r + 1)$ (`Papers.arxiv_2608_17818.secantFun`),
     including the Figure 1 intersection identities of
     $h_1(x) = 3x - 2$ and $h_2(x) = 5x - 6$ with $y = x^2$ at $(1, 1)$, $(2, 4)$, and $(3, 9)$
     (`Papers.arxiv_2608_17818.secantFun_one`, `Papers.arxiv_2608_17818.secantFun_two`,
     `Papers.arxiv_2608_17818.secantFun_fig1_intersections`).
   - **Claim 1** (`Papers.arxiv_2608_17818.sq_le_of_choiceConstraints`), **Claim 2**
     (`Papers.arxiv_2608_17818.choiceConstraints_of_sq`), and
     **Lemma 1** (`Papers.arxiv_2608_17818.indepSetIQPObj_nonneg_of_choiceConstraints`,
     `Papers.arxiv_2608_17818.indepSetIQPObj_eq_zero_iff_sq`,
     `Papers.arxiv_2608_17818.indepSetIQPObj_le_zero_iff_sq`,
     `Papers.arxiv_2608_17818.isLeast_indepSetIQPObj_of_pos`): for any integer solution
     satisfying the choice constraints $1 \le x_i \le n$ and $y_i \ge h_r(x_i)$ for all
     $r \in \{1, \ldots, n\}$, one has $y_i \ge x_i^2$ for all $i$, so the objective
     $f(x, y) = \sum_{i=1}^k (y_i - x_i^2)$ has minimum value $0$ and attains value $\le 0$ if and
     only if $(x_i, y_i) = (t_i, t_i^2)$ with $t_i \in [1, n]$ for every $i \in \{1, \ldots, k\}$.

3. **Independent Set Constraints (3) and (4) and Theorem 1**:
   - Tangent lines $\phi_v(x, y) = 2vx - y$ (`Papers.arxiv_2608_17818.tangentFun`) satisfying
     $\phi_v(t, t^2) = v^2 - (t - v)^2 \le v^2$ with equality if and only if $t = v$ and strict
     integer gap $\phi_v(t, t^2) \le v^2 - 1$ for $t \ne v$ (`tangentFun_sq_le_sub_one_iff`).
   - **Constraint (3)**
     (`Papers.arxiv_2608_17818.satisfiesIdentityConstraints_sq_iff_injective`):
     when $y_i = x_i^2$, the constraints $\phi_v(x_i, y_i) + \phi_v(x_j, y_j) \le 2v^2 - 1$ hold
     for all $i \ne j$ and $v \in [1, n]$ if and only if $i \mapsto x_i$ is injective.
   - **Constraint (4)**
     (`Papers.arxiv_2608_17818.satisfiesEdgeConstraints_sq_iff_not_adj`):
     when $y_i = x_i^2$, the constraints $\phi_u(x_i, y_i) + \phi_v(x_j, y_j) \le v^2 + u^2 - 1$
     hold for all $i \ne j$ and adjacent $\{u, v\} \in E(G)$ if and only if no two selected
     vertices ($i \ne j$) are adjacent.
   - **Theorem 1** (`Papers.arxiv_2608_17818.iqpDecisionLanguage_isW1Hard`): the
     polynomial-time parameterized reduction `indepSetToIQPDecision` maps an Independent Set
     instance $(G, k)$ to an equivalent Integer Quadratic Programming decision instance with $2k$
     variables, $2k + kn + k^2 n + k^2 n^2 = O(k^2 n^2)$ linear inequalities, separable concave
     objective, and coefficient magnitudes of order $O(n^2)$, establishing that Integer Quadratic
     Programming is $\mathrm{W}[1]$-hard parameterized by the number of variables.
   - The conditional non-FPT implication under $\mathrm{FPT} \ne \mathrm{W}[1]$ is formalized in
     `Papers.arxiv_2608_17818.iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`
     with the complexity assumption
     `¬ IsFPT encodeIndependentSet independentSetParam independentSetLanguage`
     supplied as an explicit hypothesis.

## Section-to-Module Mapping

| Paper Section / Result | Lean 4 Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: ILP, IQP, and Parameterized Complexity Preliminaries | `Papers/arxiv_2608_17818/Defs.lean` | `ILPInstance`, `IQPInstance`, `IQPDecisionInstance`, `iqpDecisionLanguage`, `encodeIQPDecision`, `ComputableInFPTTime`, `IsFPT`, `ParameterizedReduction`, `IsW1Hard` |
| Section 2 & Figure 1: Choice Constraints, Claims 1 & 2, and Lemma 1 | `Papers/arxiv_2608_17818/ChoiceConstraints.lean` | `indepSetIQPObj`, `secantFun`, `secantFun_fig1_intersections`, `SatisfiesChoiceConstraints`, `sq_le_of_choiceConstraints`, `choiceConstraints_of_sq`, `indepSetIQPObj_nonneg_of_choiceConstraints`, `indepSetIQPObj_eq_zero_iff_sq`, `indepSetIQPObj_le_zero_iff_sq`, `isLeast_indepSetIQPObj_of_pos` |
| Section 2: Independent Set Constraints (3) & (4) and Assembled IQP Reduction | `Papers/arxiv_2608_17818/Reduction.lean` | `tangentFun`, `SatisfiesIdentityConstraints`, `satisfiesIdentityConstraints_sq_iff_injective`, `SatisfiesEdgeConstraints`, `satisfiesEdgeConstraints_sq_iff_not_adj`, `indepSetToIQP`, `indepSetToIQPDecision`, `indepSetToIQP_isSeparableConcave`, `indepSetToIQP_maxCoeffAbs_le`, `indepSetToIQP_natAbs_b_le`, `exists_isNIndepSet_iff_attainsMinLe_zero`, `indepSetToIQPDecision_mem_iff` |
| Section 2: Polynomial-Time Computability, Theorem 1 ($\mathrm{W}[1]$-Hardness), and Concrete Witnesses | `Papers/arxiv_2608_17818/Hardness.lean` | `computableInPolyTime_indepSetToIQPDecision`, `polyTimeManyOneReducible_independentSet_iqpDecision`, `parameterizedReduction_independentSet_iqpDecision`, `iqpDecisionLanguage_isW1Hard`, `iqpDecisionLanguage_not_isFPT_of_not_isFPT_independentSet`, `indepSetToIQPDecision_yesWitness_mem`, `indepSetToIQPDecision_noWitness_not_mem` |

## Source & Attribution

- **Title**: *Integer Quadratic Programming is W[1]-Hard Parameterized by the Number of Variables*
- **Author**: Anton Herrmann
- **Source**: https://arxiv.org/abs/2608.17818 (`arXiv:2608.17818v1`)
- **Copyright**: Copyright © 2026 Anton Herrmann, retained under the Creative Commons Attribution 4.0 International license (`CC BY 4.0`).
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — canonical summary at https://creativecommons.org/licenses/by/4.0/ and full legal code at https://creativecommons.org/licenses/by/4.0/legalcode.
- **Disclaimer of Warranties**: The original work and this adaptation are provided on an "as-is" and "as-available" basis without representations or warranties of any kind, as set forth in Section 5 of the `CC BY 4.0` legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2608_17818/`, `Papers/arxiv_2608_17818.lean`, and `Papers/arxiv_2608_17818/README.md` constitute an AI-generated formalization adapted from the source preprint `arXiv:2608.17818v1` by translating its mathematical definitions, constructions, lemmas, and proofs into Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or may be construed as permission to assert or imply that Anton Herrmann or any other party is connected with, sponsors, endorses, or grants official status to this adaptation.
