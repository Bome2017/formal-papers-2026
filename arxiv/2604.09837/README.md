# Planted-Solution SAT and Ising Benchmarks from Integer Factorization

Lean 4 formalization of the mathematical construction, scaling analysis, CNF compilation, Boolean
preprocessing soundness, Ising energy gadgets, Hamiltonian properties, and Appendix A worked
example from Itay Hen, *"Planted-solution SAT and Ising benchmarks from integer factorization"*
(`arXiv:2604.09837`).

## Source & Attribution

- **Title**: *Planted-solution SAT and Ising benchmarks from integer factorization*
- **Author(s)**: Itay Hen
- **Copyright**: Copyright © 2026 Itay Hen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.09837 (`arXiv:2604.09837`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

All analytical claims in Sections 2, 3, 5, and Appendix A of `arXiv:2604.09837` are formalized and
verified unconditionally under standard Lean axioms (zero `sorry`, zero `admit`, zero
`native_decide`). Two minor conventions in the source preprint (the upper summation index in
Eq. (2) and the sign/offset convention for $H(\mathbf{s}^\star)$ in Sec. 5.2) are documented in
[Formalization Notes](#formalization-notes) with compiling counterexample witnesses and sharp
repaired theorems.

Empirical solver runtimes in Section 4 (Kissat/CaDiCaL benchmark plots and least-squares fits in
Eqs. (16)–(17)) and software-specific post-preprocessing variable/clause counts in Table V
(`tab:app_summary`, right column) are empirical measurements rather than mathematical theorems and
are outside the formal proof scope; all pre-reduction counts, logical preprocessing soundness
rules, and Appendix A.5 variable deductions are proved in full.

## Upstream Libraries Reused

- **`CslibFrontier` / `Cslib`**: `Cslib.Logic.PL.Literal`, `Clause`, `CNF`, `CNF.eval`,
  `CNF.Satisfiable`, `CNF.relabel`, and `CNF.modelCount` (`CslibFrontier.Logics.Propositional.CNF`
  and `CslibFrontier.Logics.Propositional.CNF.ModelCount`) for DIMACS CNF semantics and exact model
  counting.
- **`Mathlib`**: `Asymptotics.IsEquivalent` (`~[Filter.atTop]`) for leading-order $\Theta(d^4)$
  scaling, `SimpleGraph` and `Sym2` for Ising interaction graphs, `ℤˣ` (`Units ℤ`) for spin
  variables `{-1, +1}`, and `Nat.Prime` / `Finset` / `Fintype` for arithmetic and counting.

## Module Structure

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2604_09837.lean` | Public umbrella exporting all seven submodules |
| `Papers/arxiv_2604_09837/Scaling.lean` | Partial-product counts, column recurrence `m_k`, three-phase closed forms, general & symmetric contraction totals, Table I / Eqs. (15), (25)–(26) formulas, and asymptotics |
| `Papers/arxiv_2604_09837/Binary.lean` | LSB-first binary representation, Formalization Note 1 (Eq. (2)), AND/XOR/pin constraint systems, and semiprime box factorization enumeration |
| `Papers/arxiv_2604_09837/Circuit.lean` | Concrete schoolbook half-adder multiplication circuit `mulSystem n_p n_q N`, exact Table I counts on the actual system, non-degeneracy, and arithmetic soundness |
| `Papers/arxiv_2604_09837/CNFAndPreprocessing.lean` | Tseitin CNF compilation onto `Cslib.Logic.PL.CNF`, pin cleanup, contiguous reindexing, Section 2.2 preprocessing & signed union-find soundness, and exact CNF `modelCount` |
| `Papers/arxiv_2604_09837/IsingGadgets.lean` | Spin bijection `Bool ≃ ℤˣ`, AND/XOR Boolean penalties and quadratic Ising gadgets (Table II), and `IsingHamiltonian` with `SimpleGraph` interaction graphs |
| `Papers/arxiv_2604_09837/Ising.lean` | Compiled Ising Hamiltonians, staircase penalty bounds, Formalization Note 2 (Sec. 5.2), ground-state degeneracy, exact spectral gap `Δ = 2`, merged `Θ(d^4)` coupling bounds, XOR auxiliary degree `3`, and column-locality |
| `Papers/arxiv_2604_09837/WorkedExample.lean` | Appendix A (`p = 11, q = 13, N = 143, d = 4`) binary expansions, Tables III–V pre-reduction values, Appendix A.5 deductions (`eq:app_equivs`), and intended-domain non-vacuity witnesses |

## Paper-to-Lean Coverage Map

All declarations live in `namespace Papers.arxiv_2604_09837`.

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Sec. 2, Eq. (1) (`main.tex:137`) | `bitsToNat`, `natToBits`, `bitsToNat_natToBits`, `natToBits_bitsToNat`, `mul_bitsToNat` |
| Sec. 2, Eq. (2) (`main.tex:144`) | `eq2_upper_bound_counterexample`, `product_binary_expansion_repaired` (see Formalization Note 1) |
| Sec. 2.1, Eq. (3) `eq:pp_k` (`main.tex:166`) | `partialProductCount`, `partialProductCount_eq_card`, `sum_partialProductCount` |
| Sec. 2.1, Eq. (4) `eq:half_adder` (`main.tex:175`) | `mulSystem`, `half_adder_arith`, `satisfies_mulSystem_iff`, `mulSystem_nonDegenerate` |
| Sec. 2.2 (`subsec:preprocessing`, `main.tex:197`) | `SignedRep`, `preprocessing_and_rules`, `preprocessing_xor_rules`, `preprocessing_cross_clause_rules`, `signed_union_find_sound` |
| Sec. 2.3, Eqs. (5)–(6) `eq:and_cnf`, `eq:xor_cnf` (`main.tex:262,272`) | `andClauseToCNF`, `xorClauseToCNF`, `eval_andClauseToCNF_eq_true_iff`, `eval_xorClauseToCNF_eq_true_iff`, `eval_toCNF_eq_true_iff` |
| Sec. 2.3 pin cleanup & reindexing (`main.tex:282`) | `simplifyClauseWithPins`, `simplifyCNFWithPins`, `eval_simplifyCNFWithPins`, `modelCount_relabel` |
| Sec. 3.1, Eq. (7) `eq:recurrence` (`main.tex:313`) | `columnPop`, `columnPop_zero`, `columnPop_succ`, `length_colEntries` |
| Sec. 3.2, Eqs. (8)–(11) `eq:mk_asc`, `eq:mk_desc`, `eq:peak`, `eq:kmax` (`main.tex:326–355`) | `columnPop_asc`, `columnPop_desc`, `columnPop_peak`, `columnPop_peak_expanded`, `columnPop_peak_expanded_int`, `columnPop_le_peak`, `columnPop_tail`, `columnPop_pos_iff`, `last_active_column_eq` |
| Sec. 3.3, Eqs. (12)–(14) `eq:C1`, `eq:C3`, `eq:Cd` (`main.tex:391–403`) | `contractions_phase1`, `contractions_phase2`, `contractions_phase3`, `totalContractions_symm`, `totalContractions_general`, `columnPop_pos_iff_general` |
| Sec. 3.4, Table I `tab:formulas` & Eq. (15) `eq:cnf_total` (`main.tex:418,468`) | `preRed*_eq`, `preRed*_isEquivalent`, `card_mulVar_symm`, `mulSystem_symm_counts`, `length_toRawCNF_mulSystem_symm` |
| Sec. 5, Eq. (18) `eq:ising_H` (`main.tex:569`) | `boolToSpin`, `IsingHamiltonian`, `IsingHamiltonian.eval_eq_ordered_sum` |
| Sec. 5.1, Eqs. (19)–(23) & Table II `tab:gadgets` (`main.tex:602–673`) | `boolToSpin_xor`, `andBoolPenalty`, `andGadget`, `andGadget_eq_four_mul_andBoolPenalty`, `andGadget_ge_four_of_ne_zero`, `xorBoolPenalty`, `xorAuxPlanted`, `xorGadget`, `xorGadget_eq_two_mul_sq`, `xorGadget_ge_two_of_ne_zero`, `min_xorGadget_eq_two_mul_xorBoolPenalty`, `edgeCard_andGadgetHamiltonian_eq`, `edgeCard_xorGadgetHamiltonian_eq` |
| Sec. 5.2, Eq. (24) `eq:H_sum` & ground-state properties (`main.tex:688–733,806–813`) | `compileIsing`, `compilePinnedIsing`, `eval_compileIsing_eq_gadgetSum`, `offset_compileIsing_of_nonDegenerate`, `eval_compileIsing_ge_staircase`, `spinEnergy_compileIsing_ge_staircase`, `ising_ground_energy_ne_offset_counterexample` (see Formalization Note 2), `ising_spectral_gap_exact`, `mulCNF_modelCount_{symm_primes,asymm_primes,sq_prime}`, `ising_groundStates_card_{symm_primes,asymm_primes,sq_prime}` |
| Sec. 5.3, Eqs. (25)–(26) `eq:coupling_count`, `eq:spin_count` (`main.tex:745–762`) | `card_isingSpin_mulSystem_symm`, `edgeCard_compileIsing_mulSystem_symm_le`, `three_mul_contractions_le_edgeCard_compileIsing`, `preRedIsingSpins_isEquivalent`, `preRedRawIsingCouplings_isEquivalent` |
| Sec. 5.4 (`subsec:graph_structure`, `main.tex:767`) | `neighborFinset_xorAux`, `degree_xorAux_eq_three`, `mulSystem_interaction_col_locality` |
| Appendix A, Eqs. (A1)–(A3) & Tables III–V (`main.tex:851–1175`) | `worked_primes_11_13`, `worked_bits_{11,13,143}`, `worked_partialProductCount`, `worked_partialProduct_matrix`, `worked_columnPop_profile`, `worked_peak_and_contractions`, `worked_preRed_sizes`, `worked_exact_factor_pair`, `worked_preprocessing_deductions`, `worked_cnf_and_ising_symm_143`, `worked_asymm_15`, `worked_sq_49` |

## Formalization Notes

1. **Upper summation index in Eq. (2) (`main.tex:145`, `arXiv:2604.09837`)**:
   In Section 2, Eq. (2) writes the binary expansion of the product $N = pq$ of an $n_p$-bit prime
   $p$ and an $n_q$-bit prime $q$ as $\sum_{k=0}^{n_p + n_q - 2} N_k 2^k$. Because the product of
   two numbers with $p < 2^{n_p}$ and $q < 2^{n_q}$ can satisfy $2^{n_p + n_q - 1} \le pq <
   2^{n_p + n_q}$, the $(n_p + n_q - 1)$-th bit $N_{n_p + n_q - 1}$ can be $1$. In particular, on
   the paper's own Appendix A example ($p = 11$, $q = 13$, $n_p = n_q = 4$, $N = 143$, where
   Appendix A Eq. (A1) uses $k = 0, \dots, 7$), the truncated sum up to $n_p + n_q - 2 = 6$ equals
   $15 \neq 143$. This is witnessed under standard Lean axioms by
   `Papers.arxiv_2604_09837.eq2_upper_bound_counterexample`, and the sharp upper limit
   $n_p + n_q - 1$ is proved in `Papers.arxiv_2604_09837.product_binary_expansion_repaired` (with
   all downstream circuit and pinning theorems using the full $n_p n_q$ active columns).

2. **Ground-state energy offset convention in Section 5.2 (`main.tex:722-726, 806-813`, `arXiv:2604.09837`)**:
   Equations (18) and (24) define the compiled Hamiltonian as the sum of non-negative AND and XOR
   gadgets, $H(\mathbf{s}) = E_0 + \sum_i h_i s_i + \sum_{i<j} J_{ij} s_i s_j = \sum_{\alpha}
   E_\wedge^{(\alpha)} + \sum_{\beta} E_\oplus^{(\beta)}$, with absorbed constant offset
   $E_0 = 3|\mathcal{A}| + 4|\mathcal{X}|$. Since every gadget evaluates to $0$ on a satisfying
   assignment, the total energy satisfies $H(\mathbf{s}^\star) = 0$ and the staircase bound
   $H(\mathbf{s}) \ge 4 v_\wedge + 2 v_\oplus \ge 2 v$ (equivalently, the spin-only part
   $H_{\mathrm{spin}}(\mathbf{s}) = H(\mathbf{s}) - E_0$ satisfies $H_{\mathrm{spin}}(\mathbf{s}^\star)
   = -E_0$ and $H_{\mathrm{spin}}(\mathbf{s}) \ge -E_0 + 2v$), rather than the prose statements
   $H(\mathbf{s}^\star) = E_0$ and $H(\mathbf{s}) \ge E_0 + 2v$ (and similarly in Appendix A.7,
   `main.tex:1138`). Under standard Lean axioms,
   `Papers.arxiv_2604_09837.ising_ground_energy_ne_offset_counterexample` witnesses both a single
   non-degenerate AND clause ($E_0 = 3$, $H(\mathbf{s}^\star) = 0 \neq E_0$, and a 1-violation
   state with $H = 4 < 5 = E_0 + 2$) and a single non-degenerate XOR clause ($E_0 = 4$,
   $H(\mathbf{s}^\star) = 0 \neq E_0$, and a 1-violation state with $H = 2 < 6 = E_0 + 2$). The
   sharp repaired identities and staircase bounds are proved for arbitrary constraint systems in
   `Papers.arxiv_2604_09837.eval_compileIsing_plantedSpin`,
   `Papers.arxiv_2604_09837.eval_compileIsing_ge_staircase`,
   `Papers.arxiv_2604_09837.eval_compileIsing_ge_two_mul_violated`, and
   `Papers.arxiv_2604_09837.spinEnergy_compileIsing_ge_staircase`.
