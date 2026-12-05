# Formalization of `arXiv:2609.19083v2`

Lean 4 formalization of *A General Kernel Framework for Non-CND Distance Measures Using $|\mathcal{D}|$-Dimensional Sparse Landmark Embeddings* (`arXiv:2609.19083v2`, compiled LaTeX source `sle_paper_revised.tex`).

## Formalization Notes

All references below are to the compiled LaTeX source
`sle_paper_revised.tex` of `arXiv:2609.19083v2` (*A General Kernel
Framework for Non-CND Distance Measures Using $|\mathcal{D}|$-Dimensional Sparse Landmark
Embeddings*, Marcus M. Noack, Maher B. Alghalayini, Mark D. Risser).

### 1. Theorem 4 (Appendix A.5, `sle_paper_revised.tex:772–786`) — Unbounded / Singular Gram Matrix Under Assumption (A1)

#### Compiled Statement
Theorem 4 states that for any metric space $\mathcal{X}$, landmarks $L = \{x_1, \ldots, x_m\} \subset \mathcal{X}$, fixed support radius $r > 0$, bump function $b(d)$ nonzero iff $d < r$, dataset $\{z_1, \ldots, z_N\}$, and Assumption (A1) (expected active-support overlap bounded by $s \ll m$ independent of $m$), the unregularized Gram matrix $K_{ij} = \sigma^2 \exp(-\|\varphi(z_i) - \varphi(z_j)\|^2 / (2\ell^2))$ remains well-conditioned with $\kappa_2(K)$ bounded above by a constant depending on $s$ and $(\sigma^2, \ell)$ but independent of $m$.

#### Statement Discrepancies and Counterexamples
Two distinct obstructions prevent an unconditional $m$-independent bound on $\kappa_2(K)$ under Assumption (A1) alone:

1. **Points outside all landmark supports**: If two distinct dataset points $z_1 \ne z_2$ lie outside the support of every landmark ($d(z_1, x_i) \ge r$ and $d(z_2, x_i) \ge r$ for all $i$), then $\varphi(z_1) = \mathbf{0} = \varphi(z_2)$. Every pair has zero active-support overlap (so Assumption (A1) holds with $s = 0$), yet the first two rows and columns of $K$ coincide, so $\det K = 0$ and $K$ is singular.
   * **Formalized counterexample**: `Papers.arxiv_2609_19083.counterexample_thm_stability_singular_outside_support` (`Papers/arxiv_2609_19083/StabilityAndErrata.lean`), instantiated on $(\mathbb{R}, |\cdot - \cdot|)$ with $m = 1$, $x_1 = 0$, $r = 1$, $a = \beta = \sigma = \ell = 1$, and $Z = (2, 3)$.

2. **Support-boundary approach on pairwise disjoint supports**: Even when every dataset point lies strictly inside a distinct landmark ball ($d(z_i, x_i) < r$) with pairwise disjoint active supports (overlap $= 0$, so $K$ is strictly positive definite), if $d(z_i, x_i) \to r^-$ then $\|\varphi(z_i)\| = \delta \to 0^+$. On disjoint supports $K_{ij} = \sigma^2 \exp(-(\|\varphi(z_i)\|^2 + \|\varphi(z_j)\|^2)/(2\ell^2))$, so off-diagonal entries approach $\sigma^2$ rather than $0$, $K$ approaches the rank-$1$ matrix $\sigma^2 \mathbf{1}\mathbf{1}^\top$, and $\kappa_2(K) = (1 + e^{-\delta^2/\ell^2}) / (1 - e^{-\delta^2/\ell^2}) \to +\infty$.
   * **Formalized counterexample**: `Papers.arxiv_2609_19083.counterexample_thm_stability_unbounded_cond_disjoint_support` (`Papers/arxiv_2609_19083/StabilityAndErrata.lean`), constructing for every $B \in \mathbb{R}$ points $z_1 \ne z_2$ strictly inside disjoint unit balls around landmarks $0$ and $10$ with $K \succ 0$ and $\kappa_2(K) > B$.

#### Adjusted formulations
* **Nugget-regularized conditioning bound (matching Appendix G, `fig:cond1d` at lines 1347–1362)**: Adding a positive noise nugget $\sigma_n^2 I$ ($\sigma_n \ne 0$) yields an unconditional $m$-independent bound
  $$\kappa_2(K + \sigma_n^2 I) \le \frac{s_{\mathrm{ov}} \sigma^2 + C_{\mathrm{tail}} + \sigma_n^2}{\sigma_n^2}$$
  whenever each row has at most $s_{\mathrm{ov}}$ entries exceeding a tail threshold whose row sum is bounded by $C_{\mathrm{tail}}$ (`conditionNumber_sle_nugget_of_bounded_overlap_le`, `conditionNumber_sle_nugget_le`).
* **Unregularized clustered block-diagonal + Weyl perturbation bound**: When the dataset partitions into $k$ clusters of size $s$ supported on pairwise disjoint landmark subsets with $\|\varphi(z_p)\|^2 \ge \eta > 0$ and each diagonal cluster block $B_c$ satisfies $\lambda_{\min}(B_c) \ge \mu_{\min} > k s \sigma^2 e^{-\eta/\ell^2}$, Weyl perturbation yields
  $$\kappa_2(K) \le \frac{s \sigma^2 + k s \sigma^2 e^{-\eta/\ell^2}}{\mu_{\min} - k s \sigma^2 e^{-\eta/\ell^2}},$$
  independent of $m$ (`conditionNumber_sle_clustered_le_of_card`, `conditionNumber_perturbed_blockDiagonal_le`).

---

### 2. Proof of Theorem 4 (`sle_paper_revised.tex:793–794`) — Missing $\sigma^2$ Factor in Disjoint-Support Factorization

#### Compiled Statement
Line 793 writes for disjoint supports
$$k(z_i, z_j) = \sigma^2 \exp\!\left(-\frac{\|\varphi(z_i)\|^2 + \|\varphi(z_j)\|^2}{2\ell^2}\right) = k_0(z_i) k_0(z_j),$$
where line 794 defines $k_0(z) = \exp(-\|\varphi(z)\|^2 / (2\ell^2))$.

#### Discrepancy and Repair
The factor $\sigma^2$ is omitted on the right-hand side of line 793 (or equivalently in the definition of $k_0$). For $\sigma = 2, \ell = 1$ and disjoint unit-norm embeddings at $x = 0, x' = 10$, $k(0, 10) = 4 e^{-1}$ whereas $k_0(0) k_0(10) = e^{-1}$.
* **Formalized counterexample**: `Papers.arxiv_2609_19083.counterexample_thm_stability_proof_sigma_factor`.
* **Formalization**: `Papers.arxiv_2609_19083.sleRbfKernel_disjoint_support_factorization`, proving $k(x, x') = \sigma^2 k_0(x) k_0(x')$.

---

### 3. Theorem 7 (Appendix A.8, `sle_paper_revised.tex:892`) — Constant Limit as $r_i \to \infty$ with Fixed $\beta_i$

#### Compiled Statement
Line 892 assumes that for all $i$, $r_i \to \infty$ while $a_i, \beta_i$ are held fixed so that $b(\cdot)$ becomes a globally supported, smooth, strictly positive function of $d(x, x_i)$ encoding global distance structure.

#### Discrepancy and Repair
In Eq. (4) (`sle_paper_revised.tex:375–382`), for any fixed $a, \beta, d \in \mathbb{R}$,
$$\lim_{r \to \infty} b(d; a, r, \beta) = a \exp\!\left(-\frac{\beta}{1 - 0} + \beta\right) = a,$$
which is constant in $d$. Consequently, for fixed $(a_i, \beta_i)$ as $r_i \to \infty$, $\varphi(x) \to (a_1, \dots, a_m)^\top$ and $k(x, x') \to \sigma^2$ identically for all $x, x'$, losing all dependence on $d$.
* **Formalized counterexamples**: `Papers.arxiv_2609_19083.counterexample_thm_reduce_fixed_beta_limit`, `tendsto_sleBump_atTop_const`, and `tendsto_sleRbfKernel_atTop_const`.
* **Formalization**: Scaling $\beta(r) = r^2 / (2 s^2)$ with $s \ne 0$ cancels the additive shift and yields the non-trivial Gaussian limit $\lim_{r \to \infty} b(d; a, r, r^2/(2s^2)) = a \exp(-d^2 / (2 s^2))$ (`Papers.arxiv_2609_19083.tendsto_sleBump_quadratic_beta`).

---

### 4. Theorem 7(3) (Appendix A.8, `sle_paper_revised.tex:898, 908`) — Conditionally Negative Definite $d$ vs. $d^2$

#### Compiled Statement
Lines 898 and 908 state that if $d$ is a conditionally negative definite (CND) metric, then the stationary squared-distance RBF kernel $k_{\mathrm{RBF}}(x, x') = \exp(-d(x, x')^2 / (2\tilde{\ell}^2))$ is positive semi-definite and stationary on $(\mathcal{X}, d)$ (and recovered as $m \to \infty$).

#### Discrepancy and Repair
By Schoenberg's theorem, $\exp(-d(x, x')^2 / (2\tilde{\ell}^2))$ is positive semi-definite for all $\tilde{\ell} > 0$ if and only if **$d^2$** (rather than $d$ itself) is conditionally negative definite. When $d$ is CND, $\exp(-d(x, x') / (2\tilde{\ell}^2))$ is PSD, whereas $d^2$ need not be CND. Specifically, on $\mathbb{R}^2$ equipped with the $\ell_1$ metric $d_1(x, y) = |x_1 - y_1| + |x_2 - y_2|$:
1. $d_1$ is CND (`TauCeti.IsConditionallyNegDef d₁`),
2. $d_1^2$ is not CND (on $x_1 = (0,0), x_2 = (1,1), x_3 = (1,0), x_4 = (0,1)$ with weights $c = (1, 1, -1, -1)$ summing to $0$, $\sum_{i,j} c_i c_j d_1(x_i, x_j)^2 = 8 > 0$), and
3. $k(x, y) = \exp(-d_1(x, y)^2 / (2\tilde{\ell}^2))$ with $\tilde{\ell} = \sqrt{5/2}$ ($2\tilde{\ell}^2 = 5$) is not PSD, since $c^\top K c = 4 + 4 e^{-4/5} - 8 e^{-1/5} < 0$.
* **Formalized counterexample**: `Papers.arxiv_2609_19083.counterexample_thm_reduce_l1_cnd_vs_sq` (`Papers/arxiv_2609_19083/StabilityAndErrata.lean`).
* **Adjusted formulations**:
  1. When $d$ is CND, $\sigma^2 \exp(-d(x, x') / (2\ell^2))$ is PSD (`posSemidef_composedKernel_of_isConditionallyNegDef` in `KernelPSD.lean`).
  2. When $d^2$ is CND (which holds for all Euclidean and Hilbert-space metrics $d(x, y) = \|x - y\|$), $\exp(-d(x, x')^2 / (2\tilde{\ell}^2))$ is PSD (`posSemidef_rbf_of_sq_isConditionallyNegDef`, `posSemidef_stationary_rbf_of_cnd_sq`). For general spaces $\mathcal{X}$, convergence of composed RBF kernels to $\exp(-d(x, x')^2 / (2\tilde{\ell}^2))$ is formalized whenever the squared embedding distances converge to $(\ell^2 / \tilde{\ell}^2)\, d(x, x')^2$ (`tendsto_composed_rbfKernel_of_sq_dist_tendsto`), while the explicit constructive `sleRbfKernel` convergence sequence as $m \to \infty$ (`exists_sle_sequence_tendsto_stationary_rbf_real` in `ExpressivityAndConcentration.lean`) is formalized on $\mathcal{X} = \mathbb{R}$ with $d(u, v) = |u - v|$.

## Source & Attribution

- **Title**: *A General Kernel Framework for Non-CND Distance Measures Using $|\mathcal{D}|$-Dimensional Sparse Landmark Embeddings*
- **Author(s)**: Marcus M. Noack, Maher B. Alghalayini, Mark D. Risser
- **Copyright**: Copyright © 2026 Marcus M. Noack, Maher B. Alghalayini, Mark D. Risser (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.19083 (`arXiv:2609.19083v2`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2609_19083` and are exported via the umbrella module `Papers/arxiv_2609_19083.lean`:

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| `Papers/arxiv_2609_19083.lean` | Umbrella module importing all six submodules below. |
| `Papers/arxiv_2609_19083/Defs.lean` | Normalized bump function `sleBump` (Section 4.4 Eq. (4), Appendix I Eq. (9)), smooth `expNegInvGlue` realization, support & strict monotonicity properties, landmark embeddings (`bumpEmbedding`, `sleEmbedding`, `sleStationaryEmbedding`, `sleNsEmbedding`, Eq. (5) & Eq. (8)), SLE-RBF kernels (`rbfKernel`, `composedKernel`, `sleRbfKernel`, `sleStationaryRbfKernel`, `sleNsRbfKernel`, `sleNsVarRbfKernel`, Eq. (1), Eq. (6), Eq. (7)), and sparsity / matrix support definitions (`activeSupport`, `l0Norm`, `jointSupport`, `jointL0Norm`, `overlapSupport`, `overlapL0Norm`, `embeddingMatrix`, `avgSparsity`). |
| `Papers/arxiv_2609_19083/KernelPSD.lean` | Positive semi-definiteness of composed kernels, SLE-RBF kernels, Matérn-inner-kernel SLE variants, and non-stationary SLE kernels with spatially varying `(a(x), r(x), β(x), σ(x))` (Section 3, Section 4.1 Eq. (1)–(2), Remark 1 `rem:distreq`, Appendix A.1 Theorem 1 `thm:psd`, Appendix B Proposition 2 `prop:ns_psd`, Appendix B.1). |
| `Papers/arxiv_2609_19083/FidelityAndSmoothness.lean` | Local geometric fidelity equivalence and injectivity from local distance profiles (Section 4.3 Proposition 1 `prop:injective`, Appendix A.2 `app:geo_proof`), topological continuity, and global `C^∞` smoothness on real normed and inner-product spaces including Euclidean distances `‖x - x_i‖` (Appendix A.9 Theorem 8 `thm:smooth`). |
| `Papers/arxiv_2609_19083/SparsityAndScaling.lean` | Deterministic and `μ`-expected `ℓ₀` sparsity counts (Appendix A.3 Theorem 2 `thm:sparsity`, Appendix B.1 Remark 3), asymptotic sparsity proportion scaling `E[‖φ(x)‖₀ / m] → 0` (Appendix A.6 Theorem 5 `thm:sparsity_scaling`), and sparse support union/overlap squared-norm identities, embedding matrix nonzeros `N s̄`, matrix-vector and Gram evaluation operation bounds (Appendix A.10 Theorem 9 `thm:scaling`). |
| `Papers/arxiv_2609_19083/ExpressivityAndConcentration.lean` | Universal approximation in `C(X)` and pullback RKHS characterization for compact `X` and continuous injective `φ` (Appendix A.4 Theorem 3 `thm:express`), inner-product locality, disjoint-support orthogonality/Pythagorean norm, `μ ⊗ μ` overlap probability bound `≤ ∑_i p_i^2`, and local neighborhood discrimination (Appendix A.7 Theorem 6 `thm:concentration`), plus dense support, quadratic-`β` large-radius Gaussian limit, general squared-distance convergence, and constructive `m → ∞` convergence to stationary RBF kernels on `ℝ` (Appendix A.8 Theorem 7 `thm:reduce`). |
| `Papers/arxiv_2609_19083/StabilityAndErrata.lean` | Disjoint-support rank-1 factorization `σ^2 k_0(x) k_0(x')`, block-diagonal and Weyl-perturbed Gram matrix condition number bounds, and nugget-regularized conditioning bounds `κ_2(K + σ_n^2 I)` independent of `m` (Appendix A.5 Theorem 4 `thm:stability`, Remark 2, Appendix G `fig:cond1d`), compiling counterexamples for `## Formalization Notes`, and concrete non-vacuity witnesses. |

## Paper-to-Lean Result Index

| Compiled TeX Item (`sle_paper_revised.tex`) | Primary Lean 4 Declarations |
|:--- |:--- |
| Section 3 (`sec:background`, L211–230) | `posSemidef_rbf_of_sq_isConditionallyNegDef`, `posSemidef_composedKernel_of_isConditionallyNegDef` |
| Section 4.1, Eq. (1)–(2) & Remark 1 (`rem:distreq`, L251–272) | `composedKernel`, `posSemidef_composedKernel`, `quadraticForm_composedKernel_nonneg` |
| Section 4.3, Proposition 1 (`prop:injective`, L349–365) & Appendix A.2 (L686–711) | `bumpEmbedding_eq_iff_local_dist`, `sleEmbedding_eq_iff_local_dist`, `sleStationaryEmbedding_eq_iff_local_dist`, `sleNsEmbedding_eq_iff_local_dist`, `sleEmbedding_injective_of_local_dist_separates` |
| Section 4.4, Eq. (4)–(6) (`eq:bump`, `eq:embedding`, `eq:sle`, L375–406) & Appendix I, Eq. (9) (`eq:bump-app`, L1399–1450) | `sleBump`, `sleBump_eq_expNegInvGlue`, `sleBump_strictAntiOn`, `sleBump_strictAnti_shape`, `sleEmbedding`, `sleStationaryEmbedding`, `sleRbfKernel`, `sleStationaryRbfKernel` |
| Appendix A.1, Theorem 1 (`thm:psd`, L666–684) | `posSemidef_rbfKernel`, `posSemidef_rbfKernel_embedding`, `posSemidef_sleRbfKernel`, `quadraticForm_sleRbfKernel_nonneg`, `posSemidef_sleStationaryRbfKernel`, `posSemidef_sleMaternKernel` |
| Appendix A.3, Theorem 2 (`thm:sparsity`, L715–735) | `activeSupport_sleEmbedding_eq`, `l0Norm_sleEmbedding_eq`, `integral_l0Norm_sleEmbedding_eq`, `integral_l0Norm_sleEmbedding_const_radius` |
| Appendix A.4, Theorem 3 (`thm:express`, L739–768) | `isUniversalKernel_rbfKernel_of_isCompact`, `isUniversalKernel_composed_rbfKernel`, `exists_rkhs_ofKernel_uniform_approx`, `rkhs_composed_rbfKernel_equiv_pullbackSpace`, `exists_pullback_rkhs_uniform_approx`, `exists_sleRbfKernel_rkhs_uniform_approx` |
| Appendix A.5, Theorem 4 (`thm:stability`, L772–800) & Remark 2 (L802–810) | `sleRbfKernel_disjoint_support_factorization`, `conditionNumber_blockDiagonal_le`, `conditionNumber_perturbed_blockDiagonal_le`, `conditionNumber_sle_clustered_le_of_card`, `conditionNumber_sle_nugget_of_bounded_overlap_le` (plus counterexamples in `StabilityAndErrata.lean`) |
| Appendix A.6, Theorem 5 (`thm:sparsity_scaling`, L815–849) | `integral_l0Norm_div_eq`, `integral_l0Norm_div_le_of_prob_le`, `tendsto_integral_l0Norm_div_zero` |
| Appendix A.7, Theorem 6 (`thm:concentration`, L854–880) | `inner_sleEmbedding_ne_zero_iff`, `norm_sub_sq_eq_add_of_disjoint_support`, `sleRbfKernel_eq_of_disjoint_support`, `sleRbfKernel_le_of_disjoint_support_of_norm_sq_ge`, `prob_overlap_le_sum_sq`, `tendsto_prob_overlap_zero`, `sleRbfKernel_local_discrimination` |
| Appendix A.8, Theorem 7 (`thm:reduce`, L883–911) | `activeSupport_sleEmbedding_eq_univ_of_lt_radii`, `l0Norm_sleEmbedding_eq_of_lt_radii`, `sleRbfKernel_eq_distance_profile_of_lt_radii`, `tendsto_sleBump_quadratic_beta`, `posSemidef_stationary_rbf_of_cnd_sq`, `tendsto_composed_rbfKernel_of_sq_dist_tendsto`, `exists_sle_sequence_tendsto_stationary_rbf_real` |
| Appendix A.9, Theorem 8 (`thm:smooth`, L914–933) | `contDiff_sleBump`, `continuous_sleRbfKernel`, `contDiff_sleEmbedding`, `contDiff_sleRbfKernel`, `contDiff_sleRbfKernel_norm`, `contDiff_sleNsRbfKernel` |
| Appendix A.10, Theorem 9 (`thm:scaling`, L936–963) | `norm_sub_sq_eq_sum_jointSupport`, `jointL0Norm_le_add`, `norm_sub_sq_eq_sum_overlapSupport`, `nnz_embeddingMatrix_eq`, `mulVec_embeddingMatrix_eq_sum_activeSupport`, `sum_jointL0Norm_le_two_mul_sq_mul_avgSparsity` |
| Appendix B, Eq. (7)–(8) (`eq:sle_ns`, `eq:ns_embedding`), Proposition 2 (`prop:ns_psd`, L984–1016) & Appendix B.1 Remark 3 (L1052–1062) | `sleNsEmbedding`, `sleNsRbfKernel`, `sleNsVarRbfKernel`, `posSemidef_sleNsRbfKernel`, `posSemidef_sleNsVarRbfKernel`, `l0Norm_sleNsEmbedding_eq`, `integral_l0Norm_sleNsEmbedding_eq` |

## Scope

- **Statement clarifications & formalization notes**: Theorems 4 and 7 in `arXiv:2609.19083v2` omit hypotheses needed for their literal conclusions (e.g., non-degeneracy / nugget regularization in Theorem 4, quadratic $\beta(r)$ scaling and CND of $d^2$ rather than $d$ in Theorem 7). Both the sharpened theorems and compiling counterexamples to the literal statements are formalized in `Papers/arxiv_2609_19083/StabilityAndErrata.lean` and documented in `## Formalization Notes`.
- **Empirical sections**: Section 5 and Appendices C–J present numerical experiments, manifold/SAXS benchmarks, and empirical plots without formal theorem statements; those experimental evaluations are not part of the formal theorem scope.
