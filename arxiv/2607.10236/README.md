# On $CC^0$ Lower Bounds for AND via Torus Polynomials (`arXiv:2607.10236`)

This directory contains a Lean 4 formalization of the mathematical definitions, lemmas, and
theorems of **Vaibhav Krishan and Jayalal Sarma**, *"On $CC^0$ Lower Bounds for AND via Torus
Polynomials"* (`arXiv:2607.10236`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Unconditional circuit and polynomial bounds (Theorems 1.1, 1.2,
1.3, 2.1, 3.1, 4.1, Theorem 5.1 / the Discussion Theorem, and all supporting lemmas) are proved
without extra hypotheses; the conditional constant-degree hypothesis consequences in Section 4 take
Conjectures 1.1 and 4.1 explicitly as `Prop` arguments.

## Source & Attribution

- **Title**: *On $CC^0$ Lower Bounds for AND via Torus Polynomials*
- **Author(s)**: Vaibhav Krishan, Jayalal Sarma
- **Copyright**: Copyright © 2026 Vaibhav Krishan, Jayalal Sarma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10236 (`arXiv:2607.10236`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2607_10236.TorusAndSuperlogConjecture` (Conjecture 1.1, `main.tex:147-150`) and `Papers.arxiv_2607_10236.AlphaTorusAndSuperlogConjecture` (Conjecture 4.1, `main.tex:564-567`) are defined as `Prop` predicates and passed explicitly as hypotheses in `Papers.arxiv_2607_10236.even_semiprime_cdh_superpoly_of_conjecture` and `Papers.arxiv_2607_10236.semiprime_cdh_superpoly_of_alpha_conjecture`.

## Module Structure & Main Formalized Results

All declarations live in `namespace Papers.arxiv_2607_10236` and are exported by
`Papers/arxiv_2607_10236.lean`:

| Source Item (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Definitions 2.2, 2.3 & 4.1 (Torus, $\Gamma$-symmetric, and $\alpha$-torus polynomials) | `IsTorusApprox`, `IsAlphaTorusApprox`, `IsGroupSymmetricPoly`, `isGroupSymmetricPoly_iff_coeff_eq`, `symTorusDegree` | `TorusPolynomial.lean` |
| Theorem 2.1 (`thm:symtoruslb`): symmetric torus degree $\widetilde{\Omega}(\sqrt{n})$ for $\mathsf{AND}_n$ | `sym_torus_approx_and_degree_lb`, `sym_torus_approx_and_degree_lb_of_lt`, `symTorusDegree_and_lb` | `TorusPolynomial.lean` |
| Theorem 5.1 (Discussion Theorem, `main.tex:633-671`): general torus degree $> \log_2(1/\varepsilon) - 1$ for $\mathsf{AND}_n$ | `torus_approx_and_nisan_szegedy_bound`, `torus_approx_and_degree_gt_log_inv_eps_sub_one`, `exists_torus_approx_and_deg_le_log_inv_eps_sub_one` | `TorusPolynomial.lean` |
| Conjectures 1.1 (`conj:2andlb`) & 4.1 (`conj:genandlb`) | `TorusAndSuperlogConjecture`, `AlphaTorusAndSuperlogConjecture`, `torusAndSuperlogConjecture_of_alpha` | `TorusPolynomial.lean` |
| Definitions 2.1, 3.1 & 3.2 ($CC^0[m]$, symmetric DAG & layered modular circuits, nested block trees $\mathcal{T}^{\mathbf{k}}_n$) | `CC0Mod`, `CC0`, `CC0_subset_iUnion_AC0Mod`, `ModularCircuit`, `LayeredModularCircuit`, `VarRestriction`, `CollapsesToSym`, `NestedBlockTree` | `Defs.lean` |
| Appendix A, Lemma 4.1 (`lem:alphatorus`) & Lemma 3.5 (`lem:modtorus`) | `catalanAmplifier`, `baseLiftPoly`, `eval_baseLiftPoly_spec`, `modGateBaseIntPoly_isIntBaseApprox`, `mod_primePow_exists_base_int_poly`, `mod_primePow_exists_int_poly_two` | `ModulusAmplifier.lean`, `ModGateApprox.lean` |
| Lemmas 3.4 (`lem:cczintpoly`), 3.3 (`lem:ccztorus`), 3.7 (`lem:permtorus`), 3.6 (`lem:symtorus`), Corollary 1 (`corr:symtorus`) & Lemma 5.2 (`lem:modmtorus`) | `layeredIntPoly_isIntBaseApprox`, `layeredTorusPoly_isTorusApprox`, `layered_exists_torus_approx`, `layeredTorusPoly_map_iso`, `layeredTorusPoly_isGroupSymmetric`, `layeredTorusPoly_isSymmetric`, `layered_linear_size_torus_approx` | `LayeredApprox.lean` |
| Lemma 3.2 (`lem:symcczconvert`), Lemma 3.1 (`lem:symccztorus`), Theorem 1.1 (`thm:symcczlb`), Open Problem 1, Theorem 3.1 (`thm:nestedsymlb`) & Lemma 5.1 (`lem:modmconvert`) | `cc0ToLayered`, `exists_layered_of_cc0`, `sym_cc0_exists_sym_torus_approx`, `sym_cc0_size_lb_and`, `pure_sym_cc0_size_lb_and`, `sym_cc0_not_poly_size_and`, `cc0_size_lb_and_of_collapsesToSym`, `nested_block_sym_cc0_size_lb_and`, `modm_exists_sym_layered_circuit` | `CircuitConversion.lean` |
| Theorem 4.1 (`thm:cdhapprox`), Theorem 1.3 (`thm:2cdhapprox`) & conditional CDH lower bounds | `SemiprimeCDHCircuit`, `semiprime_cdh_alpha_torus_approx`, `even_semiprime_cdh_torus_approx`, `semiprime_cdh_superpoly_of_alpha_conjecture`, `even_semiprime_cdh_superpoly_of_conjecture` | `MainResults.lean` |
| Theorem 1.2 (`introthm:periodapprox`): $\widetilde{O}(m)$ symmetric torus degree for period-$m$ symmetric functions | `HasWeightPeriod`, `periodic_sym_eq_modSetFun`, `periodic_sym_torus_approx`, `symTorusDegree_periodic_le` | `MainResults.lean` |

## Definitions & Conventions

- **Upstream Boolean analysis & circuit reuse**: Boolean functions (`Cslib.BooleanFunction`), Hamming weights (`Cslib.BitString.weight`), threshold gates (`Cslib.threshold n n` recalled as `andFun n`), non-zero-accepting modular gates (`Cslib.Circuits.Boolean.modGate`), uniform `AC^0[m]` circuit classes (`Cslib.Circuits.Boolean.AC0Mod`), subset Möbius inversion (`Cslib.BitString.subsetMobius`, `Cslib.Circuits.Boolean.SymAnd.exists_countP_modEq_of_mem_lowDegree`), Chebyshev/Markov-type coefficient bounds (`Cslib.Circuits.Boolean.abs_coeff_le_of_eval_le_on_Icc`), and Nisan–Szegedy block-sensitivity degree bounds (`Cslib.QueryComplexity.one_sub_two_mul_mul_blockSensitivity_le_of_mem_lowDegree`) are reused directly from `Cslib` and `CslibFrontier`.
- **Zero-accepting $\mathsf{MOD}_m$ and $\mathsf{MOD}_m^A$**: Following the intended case split in `main.tex:173-177` (where the second case prints $\sum_i x_i \bmod m \neq 1$ for the negation $\sum_i x_i \bmod m \neq 0$, consistent with De Morgan negation via fresh primes at `main.tex:299-307`) and `main.tex:605-611` (where $A \subseteq \{0, \dots, m - 1\}$ tests $\sum_i x_i \bmod m \in A$), `modZeroFun m n` and `modSetFun m A n` test residue membership modulo $m$, bridged to upstream `Cslib.Circuits.Boolean.modGate` via `modZeroFun_eq_not_modGate`.

## Formalization Notes

- **Asymptotic regime in Theorem 5.1 (Discussion Theorem, `main.tex:633-635, 669`, `arXiv:2607.10236`)**: The unnumbered theorem in the *Discussion and Open Problems* section (`main.tex:633-635`) states that any torus polynomial approximating $\mathsf{AND}_n$ within an error smaller than $\varepsilon$ has degree greater than $\log_2(1/\varepsilon) - 1$, and its final step (`main.tex:668-669`) invokes the real polynomial approximation degree lower bound $\Omega(\sqrt{n \log(1/\varepsilon)})$ for $\mathsf{AND}_n$ to rule out degree $d \le \log_2(1/\varepsilon) - 1$. That final step implicitly assumes $\varepsilon$ is in the regime where $d < \Omega(\sqrt{n})$ (for fixed $n$ and sufficiently small $\varepsilon < 2^{-(n+1)}$, the exact multilinear monomial $P(x) = \frac{1}{2}\prod_{i=1}^n x_i$ approximates $\mathsf{AND}_n$ with zero error and degree $n < \log_2(1/\varepsilon) - 1$, verified under standard Lean axioms in `Papers.arxiv_2607_10236.exists_torus_approx_and_deg_le_log_inv_eps_sub_one`). Making the Nisan–Szegedy block-sensitivity regime $2 (\log_2(1/\varepsilon))^2 \le (1 - 4\varepsilon) n$ explicit yields the unconditional bound `Papers.arxiv_2607_10236.torus_approx_and_degree_gt_log_inv_eps_sub_one` together with the core parameter-free exclusion `Papers.arxiv_2607_10236.torus_approx_and_nisan_szegedy_bound`.
