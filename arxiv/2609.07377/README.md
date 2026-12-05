# Classification of Rota–Baxter Operators on the Four-Dimensional Real Grassmann Algebra

This directory contains a complete, `sorry`-free Lean 4 formalization of **Kamran Shakoor and Noor-ul-Ain**, *The Classification of the Rota-Baxter Operators on Four-dimensional Grassmann Algebra* (`arXiv:2609.07377v2`, staged in `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero unproved open-conjecture assumptions.

All paper declarations live inside `namespace Papers.arxiv_2609_07377` (specifically under `Papers.arxiv_2609_07377.ExteriorAlgebra` and `Papers.arxiv_2609_07377.Matrix`).

## Formalization Notes

The pinned manuscript (`arXiv:2609.07377v2`, `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`) already incorporates the transpose correction in Theorem 3.1 and presents streamlined 3-branch (Theorem 4.1) and 8-branch (Theorem 5.1) classifications. The Lean formalization proves full `↔` equivalences for both:

- **Weight `0` (Theorem 4.1)**: Lean's 10-branch predicate `IsWeightZeroClassifiedMatrix` partitions the exact same solution set as the 3-branch form in `v2` (`isRotaBaxterOperator_zero_finTwo_iff_classified`).
- **Nonzero weight `λ ≠ 0` (Theorem 5.1)**: Lean's 20-branch predicate `IsNonzeroWeightClassifiedMatrix` characterizes the exact same set of matrices as the 8-branch form in `v2` (`isRotaBaxterOperator_ne_zero_finTwo_iff_classified`).

For historical completeness, the formalization also retains kernel-verified counterexamples on `ExteriorAlgebra ℝ (Fin 2 → ℝ)` documenting two discrepancies that were present in `arXiv:2609.07377v1` and subsequently resolved in `v2`:

1. **Historical `v1` Theorem 3.1 transpose**: In `v1`, the fourth matrix equation omitted the transpose on the middle factor $R_3$ (leaving `%^{T}` commented out), whereas `v2` restores $R_3^T$. `socleUnitOperator` (`isRotaBaxterOperator_zero_socleUnitOperator`, `not_isCompiledFourthMatrixEquation_socleUnitOperator`) witnesses why the transpose is required, and `IsFinTwoMatrixEquations` / `isRotaBaxterOperator_finTwo_iff_matrixEquations` formalize the exact `v2` equations.
2. **Historical `v1` Theorem 5.1 unconditioned `Reduce` branches**: In `v1`, 39 displayed branches included 19 weight-`0`-only branches and omitted parameter constraints (`p₁₁ ∈ {0, -λ}`, `p₂₂ ∈ {0, -λ}`, `p₃₃ ∈ {0, -λ}`, and rational expressions for `p₂₃`), whereas `v2` replaces them with 8 valid branches. `Papers/arxiv_2609_07377/NonzeroWeightCounterexamples.lean` formalizes the counterexamples refuting those `v1` branches (`not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero`, `not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample`, `not_isRotaBaxterOperator_ne_zero_branch9`, and `not_isRotaBaxterOperator_one_branch{14,24,27,28,29,33}_unconstrained`).

## Source & Attribution

- **Title**: *The Classification of the Rota-Baxter Operators on Four-dimensional Grassmann Algebra*
- **Authors / Creators**: Kamran Shakoor and Noor-ul-Ain (Abdus Salam School of Mathematical Sciences, GC University, Lahore, Pakistan)
- **Source**: https://arxiv.org/abs/2609.07377 (`arXiv:2609.07377v2`, updated 2026-10-09; staged LaTeX source in `The_Classification_of_the_R.-B._Operators_on_4-dim_Grassmann_Algebra.tex`)
- **License & Public-Domain Dedication**: Dedicated to the public domain by the authors under the **CC0 1.0 Universal (CC0 1.0) Public Domain Dedication** — canonical deed: https://creativecommons.org/publicdomain/zero/1.0/ ; legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
- **Disclaimer of Warranties**: The source work is provided "as-is", without warranties of any kind, as set forth in Section 4(c) (*Disclaimer of Warranties and Limitation of Liability*) of the CC0 1.0 Universal legal code.
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2609_07377/`, the umbrella module `Papers/arxiv_2609_07377.lean`, and the accompanying `README.md` form an AI-generated formalization adapted from `arXiv:2609.07377v2`, with the branch-partitioning and historical `v1` notes documented in `## Formalization Notes`.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies endorsement by the original authors or their institution.

## Mathematical Scope & Carrier Design

All statements are formulated directly on canonical algebraic carriers:

- **Four-dimensional Grassmann algebra $\bigwedge(\mathbb{R}^2)$**: modeled directly as Mathlib's exterior algebra `ExteriorAlgebra ℝ (Fin 2 → ℝ)` (with dimension-four basis and structure theory developed over arbitrary commutative rings `R` on `ExteriorAlgebra R (Fin 2 → R)` where characteristic-free).
- **Degenerate generalized quaternion algebra $\left(\frac{0,0}{\mathbb{R}}\right)$**: modeled as Mathlib's `QuaternionAlgebra R (0 : R) (0 : R) (0 : R)` (`ℍ[R, 0, 0]`), bridged to `ExteriorAlgebra R (Fin 2 → R)` via the canonical $R$-algebra equivalence `ExteriorAlgebra.finTwoQuaternionAlgEquiv`.
- **Rota–Baxter operators of weight $\lambda$**: modeled via `IsRotaBaxterOperator` and `RotaBaxterOperator` (`PaperLib.RingTheory.RotaBaxter.Basic`), linked to $4 \times 4$ coordinate matrices via `LinearMap.toMatrix (ExteriorAlgebra.finTwoBasis ℝ) (ExteriorAlgebra.finTwoBasis ℝ)`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Main Formalized Results |
|:--- |:--- |:--- |
| Section 2 (*Preliminaries*) | `Papers/arxiv_2609_07377/Preliminaries.lean` | Standard basis $\{e_0, e_1, e_2, e_3\}$ (`ExteriorAlgebra.finTwoBasis`), $\dim_{\mathbb{R}} \bigwedge(\mathbb{R}^2) = 4$ (`finrank_finTwo`), coordinate multiplication (`sum_smul_finTwoBasis_mul`), $\mathbb{Z}_2$-grading $A_{\bar 0} \oplus A_{\bar 1}$ and supercommutativity, nilpotency of $A_{\bar 1} \oplus \mathrm{span}\{e_3\}$, socle $\mathrm{span}\{e_3\}$, center $Z(\bigwedge(\mathbb{R}^2)) = \mathrm{span}\{e_0, e_3\}$, Remark 2.1 isomorphism $\bigwedge(R^2) \simeq_R \left(\frac{0,0}{R}\right)$ (`finTwoQuaternionAlgEquiv`), Rota–Baxter basis reduction (`isRotaBaxterOperator_finTwo_iff_forall_basis`), and $4$-fold block-diagonal matrix $M(4)$ (`Matrix.fourBlockDiag`, `Matrix.fourBlockCol`). |
| Section 3 (*The Rota-Baxter operators on $\bigwedge(\mathbb{R}^2)$*) | `Papers/arxiv_2609_07377/MatrixSystem.lean` | Structure-constant matrices $C$ (`finTwoProdMatrix`), $I_0, I_1, I_2, I_3$ (`finTwoLeftMulMatrix`, `finTwoLeftMulBlock`), and right-multiplication matrices (`finTwoRightMulMatrix1`–`3`); Lemma 3.1 (`finTwo_apply_mul_apply_eq`); Lemma 3.2 (`finTwo_basis_mul_apply_eq`, `finTwo_apply_mul_basis_one_eq`–`three_eq`); Section 3 Theorem 3.1 (`isRotaBaxterOperator_finTwo_iff_matrixEquations`, `isRotaBaxterOperator_finTwo_real_iff_matrixEquations`) and $55$-equation coordinate expansions (`isFinTwoMatrixEquations_iff_coord`, `isFinTwoMatrixEquations_zero_iff_coord`); historical `v1` counterexample to the untransposed fourth equation (`not_isCompiledFourthMatrixEquation_socleUnitOperator`). |
| Section 4 (*Rota-Baxter Operators with weight $0$*) | `Papers/arxiv_2609_07377/WeightZero.lean` | Polynomial system `(c1)`–`(c55)` (`IsWeightZeroSystem`, `isRotaBaxterOperator_zero_finTwo_iff_isWeightZeroSystem`), reduced algebraic characterization (`isWeightZeroSystem_real_iff_reduced`), all $10$ matrix families (`weightZeroBranch1`–`10`, `IsWeightZeroClassifiedMatrix`), complete weight-$0$ classification Theorem 4.1 (`isRotaBaxterOperator_zero_finTwo_iff_classified`, partitioning the exact same solution set as `v2`'s 3-branch form), and rank-$2$ witness (`weightZeroBranch9Witness`). |
| Section 1 & Section 5 (*Rota-Baxter Operators with non-zero weight $\lambda$*) | `Papers/arxiv_2609_07377/NonzeroWeight.lean`, `Papers/arxiv_2609_07377/NonzeroWeightCounterexamples.lean` | Polynomial system `(d1)`–`(d55)` (`IsWeightedSystem`, `isRotaBaxterOperator_finTwo_iff_isWeightedSystem`), quadratic identity $\mathcal{P}^2 + \lambda \mathcal{P} = 0$ and subalgebra splitting $\bigwedge(\mathbb{R}^2) = \mathrm{Im}(\mathcal{P}) \oplus \ker(\mathcal{P})$ for $\lambda \neq 0$ (`comp_self_add_smul_eq_zero_of_isRotaBaxterOperator_ne_zero`, `isCompl_range_ker_of_isRotaBaxterOperator_ne_zero`, `mul_mem_range_and_ker_of_isRotaBaxterOperator_ne_zero`), sharp $20$-branch nonzero-weight classification Theorem 5.1 (`IsNonzeroWeightClassifiedMatrix`, `isRotaBaxterOperator_ne_zero_finTwo_iff_classified`, characterizing the exact same matrix set as `v2`'s 8-branch form), non-degenerate witness (`nonzeroWeightBranch36Witness`), and historical `v1` counterexamples (`not_isRotaBaxterOperator_ne_zero_of_col_zero_ne_zero`, `not_isRotaBaxterOperator_ne_zero_nonzeroWeightBranch3Counterexample`, `not_isRotaBaxterOperator_ne_zero_branch9`, and unconstrained-parameter counterexamples). |
| Umbrella export | `Papers/arxiv_2609_07377.lean` | Public re-export of all five modules. |
