# Hardness Amplification for (Sparse) LPN

A Lean 4 formalization of *Hardness Amplification for (Sparse) LPN* by Divesh Aggarwal, Rishav Gupta, and Li Zeyong (`arXiv:2605.10056`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Source & Attribution

- **Title**: *Hardness Amplification for (Sparse) LPN*
- **Author(s)**: Divesh Aggarwal, Rishav Gupta, Li Zeyong
- **Copyright**: Copyright © 2026 Divesh Aggarwal, Rishav Gupta, Li Zeyong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.10056 (`arXiv:2605.10056`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Modules

All public declarations live in `namespace Papers.arxiv_2605_10056` and are re-exported by `Papers/arxiv_2605_10056.lean`.

| Module | Contents |
| :--- | :--- |
| `Prelims.lean` | $q$-ary entropy, Hamming-ball volume bounds, Chernoff bounds, binary and $\mathbb{F}_q$ Bernoulli noise convolutions ($\theta_k$, $\phi_k$), statistical distance and the data processing inequality, and Stirling–Robbins binomial bounds. |
| `DirectProduct.lean` | Distributional search direct-product hardness amplification with explicit `Cslib.OracleComp` query budgets (`one_run_amplification`, `direct_product_amplification`). |
| `LPNDefs.lean` | Search-LPN and exact/approximate Sparse Search-LPN over $\mathbb{F}_2$ and $\mathbb{F}_q$, Gilbert–Varshamov distance bound, error-weight concentration, and unique decodability of dense LPN. |
| `SparseDecode.lean` | Sparse inner-product parity laws over $\mathbb{F}_2$ and $\mathbb{F}_q$ (with counterexample `ber_inner_product_counterexample`) and unique decodability of approximately sparse LPN. |
| `GeneralLPN.lean` | Direct-product block-combining reduction (`gen_lpn_lemma`) and hardness self-amplification for dense Search-LPN over $\mathbb{F}_q$ (`main_gen_lpn`) and $\mathbb{F}_2$ (`main_lpn`). |
| `SparseLPN.lean` | Direct-product block-combining reduction (`sparse_lpn_lemma`) and hardness self-amplification for approximately sparse Search-LPN over $\mathbb{F}_q$ (`main_sparse_lpn_q`) and $\mathbb{F}_2$ (`main_sparse_lpn`). |
| `ApproxToExact.lean` | Sample-filtering reduction (`approxToExactProg`, `approxToExactSolver`) from approximately sparse to exact-weight sparse Search-LPN over $\mathbb{F}_q$ (`approx_exact_q`) and $\mathbb{F}_2$ (`approx_exact`). |
| `Finale.lean` | End-to-end amplification from approximately sparse Search-LPN to exact-weight sparse Search-LPN (`finale_sparse_lpn_field`, `finale_sparse_lpn_binary`), plus counterexamples `finale_small_M_filter_failure` and `finale_small_M_filter_failure_witness`. |
| `NonVacuity.lean` | Unconditional non-degenerate joint satisfiability witnesses for every headline amplification theorem on concrete parameters over `ZMod 2` and `ZMod 3`. |

## Statement Map

| Source item (`arXiv:2605.10056`) | Lean declaration (`Papers.arxiv_2605_10056.*`) |
| :--- | :--- |
| Def. 2.1 ($q$-ary entropy) | `qaryEntropy`, `qaryEntropy_eq_logb` |
| Lemma 2.2 (Entropy Bound) | `entropy_bound_upper`, `entropy_bound_lower`, `entropy_bound_lower_asymp` |
| Lemma 2.3 (Chernoff's Bounds) | `chernoff_lower`, `chernoff_upper` |
| Def. 2.4 ($\mathrm{Ber}(\eta)$) & Lemma 2.5 | `bernoulliZMod2`, `theta`, `sum_bernoulliZMod2_eq` |
| Def. 2.6 ($\mathrm{Ber}_q(\eta)$) & Lemma 2.7 | `bernoulliField`, `phi`, `sum_bernoulliField_eq` |
| Def. 2.8 (Statistical Distance) & Lemma 2.9 | `statDist`, `data_processing_inequality`, `data_processing_inequality_det` |
| Lemma 2.10 (Stirling–Robbins) & Corollary 2.11 | `stirling_robbins_bound`, `stirling_binom_bounds` |
| Section 2.3 (Six Search-LPN variants) | `lpnBinary`, `lpnField`, `lpnBinaryExactSparse`, `lpnBinaryApproxSparse`, `lpnFieldExactSparse`, `lpnFieldApproxSparse` |
| Lemma 2.18 (GV-Bound) | `gv_bound`, `gv_bound_injective` |
| Lemma 2.19 (Error weight bound) | `error_weight_bound_binary`, `error_weight_bound_field` |
| Corollary 2.20 (Dense LPN unique decoding) | `lpn_unique_decode_field`, `lpn_unique_decode_binary` |
| Lemma 2.21 (Binary sparse inner product) | `ber_inner_product_eq`, `ber_inner_product_ge`, `ber_inner_product_counterexample` |
| Lemma 2.22 ($q$-ary sparse inner product) | `general_support_eq`, `general_support_ge` |
| Lemma 2.23 (Binary sparse decoding) | `decode_sparse_binary` |
| Lemma 2.24 ($q$-ary sparse decoding) | `decode_sparse_field` |
| Lemma 3.1 & Claim (Direct-product single run) | `directProduct_hardSet_concentration`, `one_run_amplification` |
| Theorem 3.2 (Direct-product amplification) | `direct_product_amplification` |
| Lemma 4.2 (Dense LPN product reduction) | `lpn_product_reduction_of_iid`, `gen_lpn_lemma`, `gen_lpn_lemma_binary` |
| Theorem 4.1 (Dense $q$-ary LPN amplification) | `main_gen_lpn` |
| Corollary 4.3 (Dense binary LPN amplification) | `main_lpn` |
| Lemma 5.2 (Sparse LPN product reduction) | `sparse_lpn_lemma`, `sparse_lpn_lemma_binary` |
| Theorem 5.1 (Approx-sparse $q$-ary LPN amplification) | `main_sparse_lpn_q` |
| Corollary 5.3 (Approx-sparse binary LPN amplification) | `main_sparse_lpn` |
| Lemma 5.4 (Exact-weight sample count bound) | `bound_sparse_field`, `bound_sparse_binary`, `bound_sparse_field_strong`, `bound_sparse_binary_strong` |
| Theorem 5.5 (Approx-to-exact $q$-ary reduction) | `approx_exact_q`, `approx_exact_q_strong` |
| Corollary 5.6 (Approx-to-exact binary reduction) | `approx_exact`, `approx_exact_binary_strong` |
| Theorems 5.7 & 5.8 (Combined sparse LPN amplification) | `finale_sparse_lpn_binary`, `finale_sparse_lpn_field`, `finale_small_M_filter_failure`, `finale_small_M_filter_failure_witness` |
| Joint non-vacuity witnesses | `direct_product_amplification_nonvacuous`, `main_gen_lpn_nonvacuous`, `main_lpn_nonvacuous`, `main_sparse_lpn_q_nonvacuous`, `main_sparse_lpn_nonvacuous`, `finale_sparse_lpn_field_nonvacuous`, `finale_sparse_lpn_binary_nonvacuous` |

## Formalization Notes

During formalization of `arXiv:2605.10056`, three minor parameter side conditions were identified and resolved with exact proofs and compiling witnesses:

1. **Binary sparse inner-product regime (Lemma 2.21)**:
   The inequality $\Pr[\langle \mathbf{a}, \mathbf{u} \rangle = 1] \ge \frac{1}{2}(1 - (1 - 2\sigma/n)^{|\mathbf{u}|})$ requires $2\sigma \le n$ (so that $1 - 2\sigma/n \ge 0$ when $|\mathbf{u}|$ is even). Without this condition, the inequality can reverse: `Papers.arxiv_2605_10056.ber_inner_product_counterexample` proves that at $n = 3$, $\sigma = 2$, and $\mathbf{u} = (1, 1, 0) \in \mathbb{F}_2^3$, we have $\Pr[\langle \mathbf{a}, \mathbf{u} \rangle = 1] = 4/9 < 2/3$. The formalized lower bound `ber_inner_product_ge` (and downstream binary sparse results `decode_sparse_binary`, `main_sparse_lpn`, and `finale_sparse_lpn_binary`) explicitly includes `2 * σ ≤ n`, while the exact identity `ber_inner_product_eq` holds for all $\sigma \le n$. Analogously, for the $q$-ary approximate sparse distribution `approxSparseRowDistField`, the coordinate probability $\frac{q\sigma}{(q-1)n} \le 1$ is recorded as `Fintype.card F * σ ≤ (Fintype.card F - 1) * n`.

2. **Sample count in the combined approximate-to-exact sparse amplification theorems (Theorems 5.7 and 5.8)**:
   In Section 5.3, the amplification step produces an instance of approximately sparse Search-LPN with dimension $kn$ and sparsity $k\sigma$, to which the approximate-to-exact filtering reduction (Corollary 5.6 / Theorem 5.5) is then applied. At sparsity $k\sigma$, the probability that an approximately sparse row has exact Hamming weight $k\sigma$ scales as $\Theta(1/\sqrt{k\sigma})$, so collecting $m$ exact-weight rows requires $M = \lceil 3\sqrt{k\sigma}\, m \rceil$ input samples rather than $M = \lceil 3\sqrt{\sigma}\, m \rceil$ as stated in Theorems 5.7 and 5.8. Using $M = \lceil 3\sqrt{\sigma}\, m \rceil$ leaves fewer than $m$ exact-weight rows with high probability: `Papers.arxiv_2605_10056.finale_small_M_filter_failure` proves that for `550 ≤ k` ($k \ge 550$), the filtering map `filterExactWeightRows` fails (returns `none`) with probability at least $9/10$, and `Papers.arxiv_2605_10056.finale_small_M_filter_failure_witness` instantiates this at concrete parameters ($n = 10$, $\sigma = 1$, $m = 48000$, $k = 2000$, $\eta = 1/16$, $\varepsilon = \delta = 1/2$) satisfying every hypothesis of Theorem 5.7. Both `finale_sparse_lpn_binary` and `finale_sparse_lpn_field` are formalized with the repaired sample count $M = \lceil 3\sqrt{k\sigma}\, m \rceil$. Across the amplification and reduction theorems (Theorem 3.2, Theorem 4.1, Corollary 4.3, Theorem 5.1, Corollary 5.3, Theorem 5.5, Corollary 5.6, Theorem 5.7, and Theorem 5.8), polynomial-time reduction complexity is modeled via explicit `Cslib.OracleComp` query and sample budgets.

3. **Stirling binomial endpoint (Corollary 2.11)**:
   The Stirling bounds on $\binom{n}{s}$ include the factor $\frac{1}{\sqrt{s(1 - s/n)}}$, which is undefined at $s = n$. Our formalization `stirling_binom_bounds` states the bounds for $1 \le s < n$, matching every application in Section 5.2.
