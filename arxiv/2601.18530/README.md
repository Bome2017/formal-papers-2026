# Formalization of `arXiv:2601.18530`

Lean 4 formalization of Aliasghar Sarizadeh, *"Equicontinuity of the Hutchinson operator $F$ and sensitivity of $F_-$"* (`arXiv:2601.18530v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Proof of Theorem A (`arXiv:2601.18530v1`, `Sensitive_and_Equicontinuous_IFS.tex`, Section 2, lines 188–189)

#### Source Statement and Proof Step
In `arXiv:2601.18530v1` (`Sensitive_and_Equicontinuous_IFS.tex`, Section 2, lines 169–189), the proof of Theorem A takes a finite symmetric IFS $\mathcal{F}_0$ of circle homeomorphisms admitting an exceptional minimal Cantor set $K \subset S^1$ (with dense orbits on $S^1 \setminus K$) together with a circle homeomorphism $h$ satisfying $K \subsetneq h(K)$ and possessing an attracting fixed point $p \in S^1 \setminus K$. For the backward system $\mathcal{F}_- = \mathcal{F}_0 \cup \{h^{-1}\}$, lines 188–189 assert:
1. For every nonempty open subset $U \subseteq S^1$, there exists $n \in \mathbb{N}$ such that $F_-^n(U) = S^1$; and
2. The Hutchinson operator $F_-$ of $\mathcal{F}_-$ is globally sensitive on $S^1$ (i.e., there exists $\varepsilon > 0$ such that every nonempty open subset of $S^1$ has $d_{F_-}$-diameter at least $\varepsilon$).

#### Note
While $F_-$ fails to be equicontinuous on $S^1$ because every point of the invariant Cantor set $K$ is a sensitive point of $F_-$ (under $F_-$, points in $K$ remain trapped inside $K$, whereas arbitrarily close points outside $K$ are repelled away from $K$), the Hutchinson operator $F_-$ of the Section 2 symmetric-subfamily construction is **not** globally sensitive on $S^1$ (refuting line 189 of `Sensitive_and_Equicontinuous_IFS.tex`):
- **General obstruction** (`not_isSensitiveOp_of_symmetric_subIFS_dense`): Whenever a finite IFS $\mathcal{F}$ on a compact metric space $X$ contains a symmetric subfamily $\mathcal{F}_0$ whose even-length $\mathcal{F}_0$-orbit at a point $x_0 \in X$ is dense in $X$, finite covers by even/odd words of $\mathcal{F}_0$ stabilize under length-2 back-and-forth loops $g \circ g^{-1}$, forcing $x_0$ to be an **equicontinuous point** of $F_-$ (`IsEquicontinuousPoint`) and therefore preventing $F_-$ from being globally sensitive (`¬ IsSensitiveOp`).
- In particular, in any minimal realization $(\mathcal{F}_0, K, h)$ satisfying the standing hypotheses of the Section 2 construction where $\mathcal{F}_0$ acts transitively with dense orbits on $S^1 \setminus K$ and contains a symmetric pair $(g, g^{-1})$, every point $x_0 \in S^1 \setminus K$ with dense even-length $\mathcal{F}_0$-orbit is an equicontinuous point of $F_-$.
- **Scope of the refutation**: Both `not_isSensitiveOp_of_symmetric_subIFS_dense` and `fullTheoremA_backward_equicontinuous_outside_cantor` refute the Section 2 symmetric-subfamily construction (line 189 of `Sensitive_and_Equicontinuous_IFS.tex`), which relies on a symmetric subfamily $\mathcal{F}_0$ with dense orbits on $S^1 \setminus K$; they do **not** refute the general existential statement of Theorem A over arbitrary non-symmetric circle IFSs.

#### Formal Counterexample and Adjusted formulation
- **General Theorem and Concrete Counterexample**: [`not_isSensitiveOp_of_symmetric_subIFS_dense`](Papers/arxiv_2601_18530/TheoremA.lean) establishes the general topological obstruction on any compact metric space, and [`fullTheoremA_backward_equicontinuous_outside_cantor`](Papers/arxiv_2601_18530/TheoremA.lean) specializes it to the explicit minimal 9-generator circle IFS [`fullTheoremA_IFS`](Papers/arxiv_2601_18530/GapMobius.lean) ($\{a, a^{-1}, b, b^{-1}, c_2, c_2^{-1}, c_3, c_3^{-1}, h\}$), proving that $0 \in S^1 \setminus K$ is an equicontinuous point of $F_-$ and hence `¬ IsSensitiveOp (hutchinsonOpOfHomeo (invIFS fullTheoremA_IFS))`.
- **Formalization**: [`theorem_A_repaired`](Papers/arxiv_2601_18530/TheoremA.lean) proves the full forward and backward properties of `fullTheoremA_IFS` (`IsMinimalIFS`, `IsPhaseSpaceAttractor`, `IsEquicontinuousOp` for $F$), together with backward sensitivity at $1/4 \in K$ ([`fullTheoremA_backward_sensitive_at_cantor`](Papers/arxiv_2601_18530/TheoremA.lean)) yielding `¬ IsEquicontinuousOp` for $F_-$ ([`fullTheoremA_backward_not_equicontinuous`](Papers/arxiv_2601_18530/TheoremA.lean)), while establishing equicontinuity of $F_-$ at $0 \in S^1 \setminus K$ (`¬ IsSensitiveOp`).

## Source & Attribution

- **Title**: *Equicontinuity of the Hutchinson operator $F$ and sensitivity of $F_-$*
- **Author(s)**: Aliasghar Sarizadeh
- **Copyright**: Copyright © 2026 Aliasghar Sarizadeh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.18530 (`arXiv:2601.18530v1`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2601_18530` and are exported by [`Papers/arxiv_2601_18530.lean`](Papers/arxiv_2601_18530/):

- [`Papers/arxiv_2601_18530/Defs.lean`](Papers/arxiv_2601_18530/Defs.lean): Section 1 definitions (`invIFS`, `wordMap`, `invWordMap`, `hutchinsonOpOfHomeo`, `hutchinsonSupDist`, `WithHutchinsonDist`, `IsSensitivePoint`, `IsEquicontinuousPoint`, `eqSet`, `IsEquicontinuousOp`, `IsSensitiveOp`, `IsSymmetricIFS`, `IsPhaseSpaceAttractor`, `IsMinimalIFS`) and core metric/iterate properties.
- [`Papers/arxiv_2601_18530/Equicontinuity.lean`](Papers/arxiv_2601_18530/Equicontinuity.lean): General attractor and equicontinuity criteria for Hutchinson operators on compact metric spaces (`isEquicontinuousOp_of_uniform_dense`, `isPhaseSpaceAttractor_of_reflexive_minimal_isometry`, `isEquicontinuousOp_of_reflexive_minimal_isometry`, `isPhaseSpaceAttractor_of_minimal_attracting_fixed_point`, `isEquicontinuousOp_of_minimal_attracting_fixed_point`, capturing Sarizadeh 2025 Theorem A).
- [`Papers/arxiv_2601_18530/CantorIFS.lean`](Papers/arxiv_2601_18530/CantorIFS.lean): Explicit middle-third Cantor set $K \subseteq [1/4, 3/4]$ on $S^1$, symmetric Cantor-preserving piecewise-linear generators $a, b$, and expanding homeomorphism $h$ satisfying $K \subsetneq h(K)$ with attracting fixed point $7/8 \in S^1 \setminus K$.
- [`Papers/arxiv_2601_18530/GapMobius.lean`](Papers/arxiv_2601_18530/GapMobius.lean): Gap Möbius generators $c_2, c_3$, the 8-generator symmetric circle IFS `fullCantorSymmIFS`, the 9-generator minimal circle IFS `fullTheoremA_IFS`, Cantor invariance under $\mathcal{F}_-$, and dense gap orbits (`gapMobius_dense_in_gap`).
- [`Papers/arxiv_2601_18530/TheoremA_Proof.lean`](Papers/arxiv_2601_18530/TheoremA_Proof.lean): North–South dynamics of $h$ (`plH_north_south_attracting`), transport from $(0, 1)$ to arbitrary nonempty open subsets of $S^1$, and minimality of `fullTheoremA_IFS` (`fullTheoremA_IFS_isMinimal`).
- [`Papers/arxiv_2601_18530/TheoremA.lean`](Papers/arxiv_2601_18530/TheoremA.lean): Forward global attractivity (`fullTheoremA_forward_attractor`) and forward equicontinuity (`fullTheoremA_forward_equicontinuous`) for Theorem A, backward sensitivity at $1/4 \in K$ (`fullTheoremA_backward_sensitive_at_cantor`, `fullTheoremA_backward_not_equicontinuous`), general and concrete refutations of line 189 (`not_isSensitiveOp_of_symmetric_subIFS_dense`, `fullTheoremA_backward_equicontinuous_outside_cantor`), and the sharp amended Theorem A (`theorem_A_repaired`).
- [`Papers/arxiv_2601_18530/TheoremB.lean`](Papers/arxiv_2601_18530/TheoremB.lean): Explicit 4-generator non-symmetric circle IFS $\mathcal{F} = \{f_1, f_2, f_3, f_4\}$ with irrational rotation $f_1 = R_{\sqrt{2}}$ and piecewise-linear homeomorphisms $f_2, f_3, f_4$, proving $f_3 \circ f_4 \neq f_4 \circ f_3$ (`theoremB_f3_comp_f4_ne`), non-symmetry (`theoremB_not_isSymmetricIFS`), phase-space attractivity (`theoremB_forward_attractor`, `theoremB_backward_attractor`), and equicontinuity of both $F$ and $F_-$ (`theorem_B`, Theorem B).

## Verification Scope

- Every proof is verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.
- For the mathematical discrepancy identified in the proof of Theorem A (`arXiv:2601.18530v1`, `Sensitive_and_Equicontinuous_IFS.tex`, Section 2, lines 188–189) together with a general structural theorem, an explicit compiling counterexample on the minimal 9-generator IFS `fullTheoremA_IFS`, and the sharp amended statement, see `## Formalization Notes`.
