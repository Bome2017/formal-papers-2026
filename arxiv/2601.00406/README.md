# Large-Party Limit of Topological Entanglement Entropy in Chern-Simons Theory (`arXiv:2601.00406v2`)

Lean 4 formalization of all mathematical constructions, propositions, theorems, asymptotic analyses, identities, and explicit numerical tables from Simran Sain and Siddharth Dwivedi, *"Large-party limit of topological entanglement entropy in Chern-Simons theory"*.

## Source & Attribution

- **Title**: *Large-party limit of topological entanglement entropy in Chern-Simons theory*
- **Author(s)**: Simran Sain, Siddharth Dwivedi
- **Copyright**: Copyright © 2026 Simran Sain, Siddharth Dwivedi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.00406 (`arXiv:2601.00406v2`); DOI: https://doi.org/10.1007/JHEP05(2026)295; JHEP 05(2026)295
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All Lean declarations reside in `namespace Papers.arxiv_2601_00406` and are verified with zero `sorry`s strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external theorem postulates.

Scope notes relative to the physics exposition in `arXiv:2601.00406v2`:

1. **Quantum state and modular fusion ring setting (Sections 2–2.1)**: Starting from the modular-matrix expression Eq. (2.3) for the $d$-party torus link state $\ket{T_{dm,dn}}$ over a `CategoryTheory.ModularFusionRing I` with given Adams-operation matrix $X$ and twist power vector $T_{\mathrm{pow}}$, we formalize the unitary basis transformation $\mathcal{S}^{\otimes d}$, reduced density matrices for arbitrary nontrivial bipartitions via `TauCeti.QuantumSpin.partialTrace`, von Neumann entropy `Matrix.vonNeumannEntropy`, Result-1, and Result-2 ($0 \le \mathrm{EE}_{\mathrm{LP}} \le \ln |\mathrm{Abelian}|$). The generic `ModularFusionRing` forms of Result-1 and Result-2 carry the implicit nonvanishing denominator hypothesis `0 < abelianTotalWeight` ($\sum_{P \in \mathrm{Abelian}} M_P > 0$), which is discharged unconditionally for $SU(2)_k$ at all levels $k \ge 1$ (`su2M0_add_su2Mk_pos`, `abelianTotalWeight_sl2_pos`). Path-integral motivation for Eq. (2.3) and the general compact-group identification of Abelian anyons with the center $Z_G$ (which is instantiated explicitly as $N$ Abelian corners for $SU(N)_k$ at $k \ge 1$ and $2$ Abelian anyons for $SU(2)_k$ at $k \ge 1$) follow the paper's mathematical model on `ModularFusionRing`.
2. **$SU(2)_k$ at finite and large level (Sections 2.2, 2.2.1, 2.2.2)**: Built directly on `sl2ModularFusionRing k` (`sl2Alcove k`, `sl2SMatrixKP`, `sl2Twist`), including full proofs of nonvanishing $M_0 + M_k > 0$ for all $k \ge 1$, Result-3, Eq. (2.29), Eq. (2.31), Result-4 (Eq. (2.34); for all $n \ge 1$ and $0 \le r < n$), both parity identities, all 21 rows of Table 1, and Appendices A–B (Poisson summation on $[0,1]$ and quantitative stationary phase).
3. **Source discrepancies**: Four boundary/statement discrepancies in `arXiv:2601.00406v2`—concerning $\rho_{\mathrm{total}}$ diagonality (`Arxiv.tex:161`), the $k = 0$ level edge case in $SU(2)_0$ (`Arxiv.tex:74,207,223–227` and Figure 1), missing boundary-vanishing and index-shift conditions in Eq. (A.7) (`Arxiv.tex:437`), and a typographical denominator in Eq. (B.11) (`Arxiv.tex:494`)—are witnessed by compiling Lean counterexamples and repaired in the corresponding theorems; see [Formalization Notes](#formalization-notes).

## Formalization Notes

1. **Non-diagonality of the total density matrix $\rho_{\mathrm{total}}$ (`Arxiv.tex:161`, `arXiv:2601.00406v2`)**:
   Following the GHZ-type normalized expansion Eq. (2.8), `Arxiv.tex:161` writes that the total density matrix $\rho_{\mathrm{total}} = \ket{T_{dm,dn}}\bra{T_{dm,dn}}$ will be diagonal with only $n_0$ nonzero diagonal entries. Because $\ket{T_{dm,dn}}$ is a pure coherent superposition, the rank-1 projector $\rho_{\mathrm{total}}$ has nonzero off-diagonal entries whenever at least two sectors $P \neq Q$ have nonzero amplitudes; it is after taking the partial trace $\rho_A = \mathrm{Tr}_B(\rho_{\mathrm{total}})$ over any nontrivial bipartition $(A \mid B)$ that orthogonality $\langle f_P \mid f_Q \rangle_B = \delta_{PQ}$ cancels cross terms and makes $\rho_A$ diagonal.
   - Counterexamples: `Papers.arxiv_2601_00406.not_isDiag_pureStateDensityMatrix_of_two_nonzero` and the 2-party semion Hopf link witness `Papers.arxiv_2601_00406.semion_hopf_total_not_isDiag_and_reduced_isDiag` ([TorusLinkState.lean](Papers/arxiv_2601_00406/TorusLinkState.lean)).
   - Repaired derivation: `Papers.arxiv_2601_00406.partialTrace_normTorusLinkStateF_eq_diagonal` and `Papers.arxiv_2601_00406.vonNeumannEntropy_reducedDensityMatrixE` derive the diagonal form and bipartition-independent entropy of $\rho_A$ directly from `TauCeti.QuantumSpin.partialTrace`.

2. **Level $k = 0$ boundary case in $SU(2)_k$ (`Arxiv.tex:74, 207, 223–227`, Figure 1 `EEPLvsk.pdf`, `arXiv:2601.00406v2`)**:
   Line 74 specifies that $k$ is a non-negative integer, line 207 states that the Abelian anyons for $SU(2)_k$ are $R = [0]$ and $R = [k]$, lines 223–227 state **Result-3** ($\mathrm{EE}_{\mathrm{LP}} = \ln 2$ for odd $n$ and any value of $k$), and all four panels ($n = 2, 4, 6, 8$) of Figure 1 (`EEPLvsk.pdf`) plot $\mathrm{EE}_{\mathrm{LP}} = \ln 2$ at $k = 0$. At $k = 0$, the Weyl alcove of $SU(2)_0$ has only one representation $[0] = [k]$, so $|\mathrm{Abelian}| = 1$, $M_0 = 1$, $\lambda_0^{\mathrm{LP}} = 1$, and $\mathrm{EE}_{\mathrm{LP}} = 0 \ne \ln 2$ for every $n \in \mathbb{N}$.
   - Counterexample: `Papers.arxiv_2601_00406.su2_level_zero_counterexample` ([SU2FiniteLevel.lean](Papers/arxiv_2601_00406/SU2FiniteLevel.lean)).
   - Sharp repair: restricting to positive levels $k \ge 1$ ensures `[0] ≠ [k]` (`Papers.arxiv_2601_00406.card_abelianAnyons_sl2`), under which `Papers.arxiv_2601_00406.largePartyEntropy_su2_of_odd` and `Papers.arxiv_2601_00406.result3_su2_finiteLevel` hold unconditionally.

3. **Boundary-vanishing and index-shift conditions in Eq. (A.7) (`Arxiv.tex:437`, `arXiv:2601.00406v2`)**:
   Eq. (A.7) states $\sum_{a=0}^{K-2} f(a/K) e^{i K \phi(a/K)} = K \sum_{s=-\infty}^\infty \int_0^1 f(x) e^{i K \phi_s(x)} dx$ without boundary conditions on $f$ or the index shift $b = a + 1 \in \{1, \dots, K - 1\}$ used in Section 2.2.2 (`Arxiv.tex:250`). Without endpoint vanishing ($g(0) = g(1) = g'(0) = g'(1) = 0$ for $g(x) = f(x) e^{i K \phi(x)}$), zero-extension outside $[0, 1]$ is discontinuous and the unshifted LHS has $K - 1$ terms whereas the RHS integral sum counts $K$ lattice points.
   - Counterexample: `Papers.arxiv_2601_00406.exists_largeKformula_boundary_counterexample` ($f \equiv 1$, $\phi \equiv 0$, $K = 4$, giving $3 \ne 4$ in [PoissonSummation.lean](Papers/arxiv_2601_00406/PoissonSummation.lean)).
   - Repaired formulation: `Papers.arxiv_2601_00406.poisson_sum_unitInterval_hasSum` and `Papers.arxiv_2601_00406.poisson_sum_unitInterval_eq` prove exact Poisson summation for $g \in C^2([0, 1])$ with $g(0) = g(1) = g'(0) = g'(1) = 0$ over `Finset.Ico 1 K`, specialized to $f(x) = \sin^2(\pi x)$ in `Papers.arxiv_2601_00406.poisson_sum_sinSq_exp_hasSum` and `Papers.arxiv_2601_00406.poisson_sum_sinSq_exp_eq`.

4. **Typographical note in Eq. (B.11) (`Arxiv.tex:494`, `arXiv:2601.00406v2`)**:
   In Case 2 ($a < x_0 < b$) of Appendix B, the subleading $K^{-3/2}$ denominator of Eq. (B.11) is printed as $2\,\phi''(a)$ instead of $2\,\phi''(x_0)$, and for a general non-quadratic phase $\phi$ higher-order derivatives of $\phi$ beyond $\phi''(x_0)$ also contribute at order $K^{-3/2}$. The leading $K^{-1/2}$ interior term (`Papers.arxiv_2601_00406.tendsto_integral_stationaryPhase_interior`, `Papers.arxiv_2601_00406.tendsto_integral_quadPhase_interior`) and the vanishing-boundary $K^{-3/2}$ limits (`Papers.arxiv_2601_00406.tendsto_integral_quadPhase_left_vanishing`, `Papers.arxiv_2601_00406.tendsto_integral_quadPhase_right_vanishing`) used in Section 2.2.2 depend only on $\phi''(x_0)$ and $f(x_0)$ or $f''(x_0)$.

## Module Map

| File | Paper Coverage & Main Declarations |
| :--- | :--- |
| [Papers/arxiv_2601_00406.lean](Papers/arxiv_2601_00406/) | Root import exporting all 11 formalization modules. |
| [TorusLinkState.lean](Papers/arxiv_2601_00406/TorusLinkState.lean) | Section 2 & 2.1 (Eqs. (2.3)–(2.12)): `unitarySMatrix`, `torusLinkStateE`, `torusLinkStateF`, `tensorBasisChange`, `reducedDensityMatrixE`, `reducedDensityMatrixF`, `vonNeumannEntropy_reducedDensityMatrixE`, `semion_hopf_total_not_isDiag_and_reduced_isDiag`. |
| [LargePartyLimit.lean](Papers/arxiv_2601_00406/LargePartyLimit.lean) | Section 2.1 (Eqs. (2.12)–(2.16), Result-1, Result-2, Eq. (1.6)): `one_le_qdim`, `abelianAnyons`, `tendsto_eigenvalueDist_atTop`, `tendsto_vonNeumannEntropy_reducedDensityMatrixE`, `largePartyEntropy_le_log_card_abelian`, `suNIntegrableAlcove_card`, `card_image_suNAbelianCorner`, `finiteShannonEntropy_suN_le_log`. |
| [GaussSumPositivity.lean](Papers/arxiv_2601_00406/GaussSumPositivity.lean) | Unconditional nonvanishing of weighted quadratic Gauss sums (`evenResidueTrigSum_add_oddResidueTrigSum_pos`) supporting $M_0 + M_k > 0$ and $C + D > 0$. |
| [SU2FiniteLevel.lean](Papers/arxiv_2601_00406/SU2FiniteLevel.lean) | Section 2.2 & 2.2.1 (Eqs. (2.17)–(2.23), Result-3): `sl2QDim_eq_one_iff`, `abelianAnyons_sl2`, `su2TEntry`, `su2L0`, `su2Lk`, `su2M0`, `su2Mk`, `su2M0_add_su2Mk_pos`, `result3_su2_finiteLevel`, `su2_level_zero_counterexample`. |
| [PoissonSummation.lean](Papers/arxiv_2601_00406/PoissonSummation.lean) | Appendix A & two-IBP tail bound: `unitZeroExtend`, `poisson_sum_unitInterval_hasSum`, `poisson_sum_sinSq_exp_hasSum`, `exists_largeKformula_boundary_counterexample`, `nonstationary_ibp_two_norm_le`. |
| [QuadStationaryPhase.lean](Papers/arxiv_2601_00406/QuadStationaryPhase.lean) | Appendix B (quadratic phase): quantitative $O(K^{-1})$ error bounds (`norm_integral_quadPhase_*_sub_le`), leading $K^{-1/2}$ limits (`tendsto_integral_quadPhase_*`), and $K^{-3/2}$ vanishing-boundary limits (`tendsto_integral_quadPhase_*_vanishing`). |
| [StationaryPhase.lean](Papers/arxiv_2601_00406/StationaryPhase.lean) | Appendix B (general $C^3$ nondegenerate phase): `tendsto_integral_stationaryPhase_{left,right,interior}`. |
| [SU2Coefficients.lean](Papers/arxiv_2601_00406/SU2Coefficients.lean) | Section 2.2.2 (Eqs. (2.31), (2.34), parity identities): `su2LargeKC`, `su2LargeKD`, `su2AsympEntropy`, `su2LargeKC_add_su2LargeKD_pos`, `su2LargeKC_eq_su2LargeKD_of_odd`, `su2LargeKC_or_su2LargeKD_eq_zero_of_even_of_odd`. |
| [SU2Table.lean](Papers/arxiv_2601_00406/SU2Table.lean) | Verification of all 21 rows of Table 1 (`CDTable`): `table1_n1_n2`, `table1_n3`, `table1_n4`, `table1_n5`, `table1_n6`. |
| [SU2PoissonAsymptotics.lean](Papers/arxiv_2601_00406/SU2PoissonAsymptotics.lean) | Section 2.2.2 (Eqs. (2.24)–(2.28)): `su2Is`, `su2Js`, `su2L0_eq_tsum_su2Is`, `su2Lk_eq_tsum_su2Js`, `norm_tsum_su2Is_sub_sum_le`, `norm_tsum_su2Js_sub_sum_le`, termwise boundary/interior asymptotics. |
| [SU2LargeK.lean](Papers/arxiv_2601_00406/SU2LargeK.lean) | Section 2.2.2 (Eqs. (2.29), (2.32)–(2.34), Result-4): `su2M0_su2Mk_asymp`, `tendsto_lpEigenvalue_and_entropy_su2`, `result4_su2_largeK`, and large-$k$ parity corollaries. |
