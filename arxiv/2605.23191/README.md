# Expand More, Shrink Less: Shaping Effective-Rank Dynamics (`arXiv:2605.23191v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, sound
theorems, local statement repairs, and formal refutations in *Expand More, Shrink Less: Shaping
Effective-Rank Dynamics for Dense Scaling in Recommendation* (`arXiv:2605.23191v1`), built on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers inside `namespace Papers.arxiv_2605_23191`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All valid theorems
(`Theorem 2.1`, `Theorem 2.2` Part 1 upper bounds, `Theorem 3.1`, `Theorem C.1` Parts (i)/(iii),
and parameter complexity bounds) and sharp local repairs (`Theorem C.1` Part (ii), `Theorem B.1`
equality) are proved, while two key probabilistic claims (`Theorem 2.2` Part 2 and `Theorem 3.2`)
are false as stated under their stated hypotheses and are formally refuted below.

## Refuted Key Results

- **`Theorem 2.2` Part 2 (`thm:ffn_failure`, `sections/preliminaries.tex:203-209`, `sections/appendix.tex:188-215,259-351`, `arXiv:2605.23191v1`)**: disproved by `Papers.arxiv_2605_23191.not_hasResponseGap_of_symmetric_isPosHomog`, `Papers.arxiv_2605_23191.not_hasResponseGap_of_neg_identDistrib_isPosHomog`, `Papers.arxiv_2605_23191.ffn_prob_contraction_counterexample_leakyRelu`, and `Papers.arxiv_2605_23191.ffn_prob_contraction_counterexample_relu`.
  - Downstream results not formalized (depend on refuted `Theorem 2.2` Part 2): None — all remaining theorems in `arXiv:2605.23191v1` are logically independent and formalized.
- **`Theorem 3.2` (`thm:geglu_recovery`, `sections/method.tex:76-98`, `sections/appendix.tex:416-580`, `arXiv:2605.23191v1`)**: disproved by `Papers.arxiv_2605_23191.geglu_repeated_rows_det_refutation`, `Papers.arxiv_2605_23191.geglu_repeated_rows_prob_refutation`, `Papers.arxiv_2605_23191.geglu_width_threshold_refutation`, and `Papers.arxiv_2605_23191.geglu_scale_invariance_refutation`.
  - Downstream results not formalized (depend on refuted `Theorem 3.2`): None — all remaining theorems in `arXiv:2605.23191v1` are logically independent and formalized.

## Formalization Notes

All references below cite the compiled LaTeX source of *Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in Recommendation* (`arXiv:2605.23191v1`, `main.tex` and included `sections/*.tex`). Each entry is accompanied by a compiling counterexample and, where applicable, a sharp amended theorem verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. `Theorem C.1` (`thm:expressivity`) Part (ii): Missing Proper-Block-Span Hypothesis (`sections/appendix.tex:390`)

- **Compiled statement**: Assumes only $X \neq 0$ and claims that for every $d^{\ast} > 1$, $\mathcal{R}_{d^{\ast}}(X) \subsetneq \mathcal{R}_1(X)$.
- **Note**: In the appendix proof (`sections/appendix.tex:403`), strict containment is established only under $V_{\mathrm{blocks}} = \operatorname{span}\{\mathbf{b}_1, \dots, \mathbf{b}_K\} \neq \mathbb{R}^{d^{\ast}}$ (which is forced automatically when $K < d^{\ast}$, since $\dim(V_{\mathrm{blocks}}) \le K$). When $K \ge d^{\ast}$, the $K$ contiguous blocks of $X$ can span all of $\mathbb{R}^{d^{\ast}}$, making every target matrix reachable at granularity $d^{\ast} > 1$.
- **Compiling counterexample (`Papers/arxiv_2605_23191/ParameterizedMixing.lean`)**:
  - `thm_expressivity_part_ii_counterexample` and `not_forall_reachableSet_ssubset_full`: for $T = 2, D = 2, K = 2, d^{\ast} = 2$ and $X = I_2 \neq 0$, the blocks $\mathbf{b}_0 = (1, 0)$ and $\mathbf{b}_1 = (0, 1)$ span $\mathbb{R}^2$, giving $\mathcal{R}_2(I_2) = \mathbb{R}^{2 \times 2} = \mathcal{R}_1(I_2)$.
- **Adjusted formulation (`Papers/arxiv_2605_23191/ParameterizedMixing.lean`)**:
  - `reachableSet_ssubset_full_of_blockSpan_ne_top`: proves $\mathcal{R}_{d^{\ast}}(X) \subsetneq \mathcal{R}_1(X)$ assuming $X \neq 0$ and `blockSpan hN X ≠ ⊤`.
  - `reachableSet_ssubset_full_of_lt`: recovers unconditional strict containment whenever $X \neq 0$ and $K < d^{\ast}$.

---

### 2. `Theorem 2.2` (`thm:ffn_failure`) Item 1 & `Theorem B.1` (`thm:homogeneity_signed_app`): Zero-Output Degeneracy at Uniform Sign (`sections/preliminaries.tex:202`, `sections/appendix.tex:228`)

- **Compiled statement**: For a rank-$1$ matrix $X = \mathbf{c}\mathbf{v}^\top$ and a positively homogeneous activation $\phi$, states $\operatorname{rank}(\mathcal{F}(X)) \le 2$ and $\operatorname{erank}(\mathcal{F}(X)) \le 2$, and asserts equality $\operatorname{rank}(\mathcal{F}(X)) = 1$ whenever all entries of $\mathbf{c}$ share the same sign (for arbitrary $A, B$).
- **Note**: Positive homogeneity yields $\mathcal{F}(X) = \mathbf{c}^+ w_+^\top + \mathbf{c}^- w_-^\top$, which collapses to a single outer product $\mathbf{c}^+ w_+^\top$ (or $\mathbf{c}^- w_-^\top$) under uniform row sign, proving $\operatorname{rank}(\mathcal{F}(X)) \le 1$. Exact equality $= 1$ requires $\mathcal{F}(X) \neq 0$ (e.g., for ReLU with negative pre-activation or when the activated vector lies in $\ker(B^\top)$, the output is $0$ of rank $0$).
- **Compiling counterexample (`Papers/arxiv_2605_23191/FfnHomogeneityAndRefutation.lean`)**:
  - `homogeneity_same_sign_zero_counterexample`: with $X = \begin{bsmallmatrix} 1 & 0 \\ 1 & 0 \end{bsmallmatrix} = (1, 1)^\top (1, 0)$ ($\operatorname{rank}(X) = 1$, positive row signs), $A = \begin{bsmallmatrix} -1 & -1 \\ 0 & 0 \end{bsmallmatrix} \neq 0$, $B = I_2 \neq 0$, and $\phi = \mathrm{ReLU}$, we have $\mathcal{F}(X) = 0$, $\operatorname{rank}(\mathcal{F}(X)) = 0$, and $\operatorname{erank}(\mathcal{F}(X)) = 0$.
- **Adjusted formulation (`Papers/arxiv_2605_23191/FfnHomogeneityAndRefutation.lean`)**:
  - `standardFFN_rank_le_one_of_same_sign` proves both $\operatorname{rank} \le 1$ and $\operatorname{erank} \le 1$ unconditionally under uniform row sign.
  - `standardFFN_rank_eq_one_of_same_sign_ne_zero` proves $\operatorname{rank} = 1$ and $\operatorname{erank} = 1$ under the additional non-vanishing hypothesis `standardFFN φ X A B ≠ 0`.

---

### 3. `Theorem 2.2` (`thm:ffn_failure`) Item 2 & `app:thm:ffn_failure`: Response-Gap Impossibility and Missing Hypotheses for Probabilistic Contraction (`sections/preliminaries.tex:203-209`, `sections/appendix.tex:188-215,259-351`)

- **Compiled statement**: Assumes $X \in \mathbb{R}^{T \times D}$ with $\operatorname{erank}(X) = k$ and $k / D \le \gamma \in (0, 1)$, i.i.d. sub-Gaussian matrices $A \in \mathbb{R}^{D \times m}, B \in \mathbb{R}^{m \times D}$ with variance $1/D$, positively homogeneous $\phi$, Spectral Concentration (`sections/appendix.tex:201-205`), and Response-Gap (`sections/appendix.tex:206-214`), and claims that $\operatorname{erank}(\mathcal{F}(X)) \le \alpha\,\operatorname{erank}(X)$ holds with probability at least $1 - \exp(-c k)$ for some $\alpha \in (0, 1)$ depending only on $\gamma$ and $\phi$.
- **Discrepancies**:
  1. *Symmetric pre-activations forbid Response-Gap*: By `isPosHomog_sq_add_neg_sq`, every degree-$1$ positively homogeneous $\phi$ obeys $\phi(z)^2 + \phi(-z)^2 = (\phi(1)^2 + \phi(-1)^2) z^2$. Consequently, whenever pre-activation projections $\langle u, h \rangle$ are symmetrically distributed (in particular for any symmetric entry law on $A$, such as centered Gaussian or Rademacher), `directionalResponseRatio` is constant across all unit directions with positive second moment (`directionalResponseRatio_eq_const_of_symmetric`), making `HasResponseGap` impossible (`not_hasResponseGap_of_symmetric_isPosHomog`, `not_hasResponseGap_of_neg_identDistrib_isPosHomog`).
  2. *Counterexamples satisfying all stated hypotheses jointly*: Any nonzero matrix satisfies $1 \le \operatorname{erank}(Y)$ (`Matrix.one_le_stableRank`), so contraction $\operatorname{erank}(\mathcal{F}(X)) \le \alpha\,\operatorname{erank}(X)$ with $\alpha \in (0, 1)$ fails whenever $\operatorname{erank}(X) = 1$ and $\mathcal{F}(X) \neq 0$. Moreover, `HasResponseGap` only requires existence of *some* disjoint unit sets $\mathcal{U}_{\mathrm{top}}, \mathcal{U}_{\mathrm{low}}$ without linking them to the principal vs. tail eigenbasis of $\Sigma_H$ or imposing $T \gg r^2 \log m$.
- **Compiling counterexamples (`Papers/arxiv_2605_23191/FfnHomogeneityAndRefutation.lean`)**:
  - `ffn_prob_contraction_counterexample_leakyRelu` ($\phi = \mathrm{LeakyReLU}_{1/2}$) and `ffn_prob_contraction_counterexample_relu` ($\phi = \mathrm{ReLU}$) construct an explicit product probability space (`Measure.pi`, $T = 2, D = 2, m = 1$, $X = \begin{bsmallmatrix} 1 & 0 \\ -1 & 0 \end{bsmallmatrix}$, $\operatorname{erank}(X) = 1$, $\gamma = 1/2$) with independent i.i.d. mean-zero variance-$1/2$ sub-Gaussian matrices $A$ (two-point asymmetric law achieving `HasResponseGap`) and $B$ (scaled Rademacher), satisfying `HasSpectralConcentration` ($r = 1, \eta = 1$) and `HasResponseGap` jointly, while $\mathcal{F}(X) \neq 0$ and $\operatorname{erank}(\mathcal{F}(X)) = 1$ everywhere. Thus the contraction event has probability $0 < 1 - \exp(-c\,\operatorname{erank}(X))$ for every $\alpha \in (0, 1)$ and $c > 0$.

---

### 4. `Theorem 3.2` (`thm:geglu_recovery`) & `app:thm:geglu_recovery`: Counterexamples to Unconditional Algebraic Lifting and Effective-Rank Increase (`sections/method.tex:76-98`, `sections/appendix.tex:416-580`)

- **Compiled statement**: Assumes $X \in \mathbb{R}^{T \times D}$ satisfies $\operatorname{erank}(X) = k$ and $k / D \le \gamma \in (0, 1)$, $A, C \in \mathbb{R}^{D \times m}, B \in \mathbb{R}^{m \times D}$ have i.i.d. sub-Gaussian entries with variance $1/D$, and $m \ge C k \log D$, and claims that with probability at least $1 - \exp(-c k)$: (1) $\operatorname{rank}(\phi(X A) \odot (X C)) \ge \min(D, k(k+1)/2)$ and (2) $\operatorname{erank}(\mathcal{G}(X)) \ge \operatorname{erank}(X) + \delta$ for some $\delta > 0$ depending only on $\gamma$ and initialization constants.
- **Discrepancies**: Three independent hypotheses are omitted from the stated theorem:
  1. *Repeated-rows / algebraic degeneracy of $X$*: $\operatorname{erank}(X) = k$ and $k / D \le \gamma$ do not rule out matrices formed by repeating $k$ rows $q$ times ($T = q k$), even though `sections/appendix.tex:545` notes algebraic degeneracy must be excluded. Any such $X$ limits the row space of both the Hadamard gate and $\mathcal{G}(X)$ to dimension $\le k$.
  2. *Quadratic vs. linear width threshold*: While `sections/appendix.tex:482` uses $m \ge C_0 \tfrac{k(k+1)}{2} \log D$ so the quadratic feature projection can have rank $k(k+1)/2$, the stated hypothesis is only $m \ge C k \log D$, which permits $m < \min(D, k(k+1)/2)$ for all sufficiently large $k$, making $\operatorname{rank}(\phi(XA) \odot (XC)) \le m < \min(D, k(k+1)/2)$ hold deterministically.
  3. *Scale-invariance vs. quadratic gate scaling*: For $\varepsilon > 0$, $\operatorname{erank}(\varepsilon X_0) = \operatorname{erank}(X_0)$ is scale-invariant, whereas for $\phi = \mathrm{GELU}$ and residual $W_r = I_D$ the multiplicative gate $(\phi((\varepsilon X_0) A) \odot ((\varepsilon X_0) C)) B$ scales as $O(\varepsilon^2)$ while $(\varepsilon X_0) W_r$ scales as $O(\varepsilon)$ (consistent with `sections/appendix.tex:575` where $\delta$ inversely tracks $\sigma_{\max}^2(X W_r)$ and is not scale-free).
- **Compiling counterexamples (`Papers/arxiv_2605_23191/GluRecoveryRefutation.lean`)**:
  - *Repeated rows*: `geglu_repeated_rows_det_refutation` and `geglu_repeated_rows_prob_refutation` (using `repeatedEyeMatrix q k D`, proved to have `effectiveRank = k` and arbitrarily small ratio `k / D ≤ γ` via `exists_repeatedEyeMatrix_le_gamma`) show that for every $q \ge 1, k \ge 2, k < D$, width $m$, activation $\phi$, and residual $W_r$, both Parts 1 and 2 fail deterministically for all realizations on a product Rademacher space (event probability $0 < 1 - \exp(-c k)$).
  - *Width threshold*: `geglu_width_threshold_refutation` shows that for every $C > 0$, choosing $t = \lceil 8 C \rceil + 4, k = t^2, D = k^2, m = \lceil C k \log D \rceil$ satisfies $m \ge C k \log D$ and $k / D \le 1/2$ while $m < \min(D, k(k+1)/2)$, bounding the gate rank by $m$ deterministically.
  - *Scale invariance*: `geglu_scale_invariance_refutation` takes full-rank $X_0 = \operatorname{diag}(4, 1, 1, 1)$ ($X_0.\mathrm{rank} = 4$, $\operatorname{erank}(X_0) = 19/16$, $\operatorname{erank}(X_0)/4 \le 1/2$) with $\phi = \mathrm{GELU}$ and $W_r = I_4$ and proves that for every $m$ and $\delta > 0$, sufficiently small $\varepsilon > 0$ forces $\operatorname{erank}(\mathcal{G}(\varepsilon X_0)) < \operatorname{erank}(\varepsilon X_0) + \delta$ everywhere on the joint product Rademacher space.

## Source & Attribution

- **Title**: *Expand More, Shrink Less: Shaping Effective-Rank Dynamics for Dense Scaling in Recommendation*
- **Author(s)**: Guoming Li, Shangyu Zhang, Junwei Pan, Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang
- **Copyright**: Copyright © 2026 Guoming Li, Shangyu Zhang, Junwei Pan, Wentao Ning, Jin Chen, Gengsheng Xue, Chao Zhou, Shudong Huang, Haijie Gu, Menglin Yang (`\copyrightyear{2026}` in `main.tex`)
- **Source**: https://arxiv.org/abs/2605.23191 (`arXiv:2605.23191v1`); DOI: https://doi.org/10.1145/3770855.3818049; arXiv cs.LG / ACM SIGKDD 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the compiled mathematical definitions (`Eq. (1)` / `eq:norm-erank`, `Eq. (2)` / `eq:rankmixer-mixing`, `Eq. (3)` / `eq:full-mixing`, `Eq. (4)` / `eq:geglu-ffn`, `sec:method:complexity`), theorems (`Theorem 2.1` / `thm:erank-bound-blocktranspose`, `Theorem 2.2` / `thm:ffn_failure`, `Theorem B.1` / `thm:homogeneity_signed_app`, `Theorem 3.1` / `thm:parameterized-block-mixing`, `Theorem C.1` / `thm:expressivity`, `Theorem 3.2` / `thm:geglu_recovery`), and appendix justifications (`app:thm:erank-bound-blocktranspose`, `app:thm:ffn_failure`, `app:thm:parameterized-block-mixing`, `app:thm:geglu_recovery`). Experimental tables and benchmark evaluations (`sec:exps`) are empirical measurements outside the formal theorem inventory.
- **Statement discrepancies & repairs**: Four compiled claims do not hold in full generality under their stated hypotheses: `Theorem C.1` (`thm:expressivity`) Part (ii) (repaired by `blockSpan hN X ≠ ⊤`, implied by `K < d*`), `Theorem 2.2` (`thm:ffn_failure`) Part 1 / `Theorem B.1` (`thm:homogeneity_signed_app`) single-sign equality `= 1` (repaired by `standardFFN φ X A B ≠ 0`), `Theorem 2.2` (`thm:ffn_failure`) Part 2 probabilistic contraction (refuted via symmetric-law Response-Gap impossibility and joint asymmetric finite-probability counterexamples for `Real.leakyRelu (1 / 2)` and `Real.relu`), and `Theorem 3.2` (`thm:geglu_recovery`) Parts 1 and 2 (refuted via repeated-rows, `C k log D` width-threshold, and `ε • X₀` scale-invariance counterexamples). See `## Refuted Key Results` and `## Formalization Notes` for full details and Lean theorem links.

## Module Map

| Module | Contents |
|:--- |:--- |
| `PaperLib.Analysis.Matrix.StableRank` | Paper-independent `Matrix.stableRank` API, singular-value/trace identities, rank and two-matrix sum bounds |
| [`Defs.lean`](Papers/arxiv_2605_23191/Defs.lean) | Effective rank (`Matrix.stableRank`), `blockTranspose`, Kronecker commutation identity, `rankMixerTokenMix`, `paramBlockMix`, row-major `rankElastorFullMix` (`Eq. (3)`) and permutation-conjugation equivalence `rankElastorFullMix_eq_layerNorm_paramBlockMix`, `reachableSet`, `blockSpan`, `standardFFN`, `gluFFN`, `HasResponseGap`, `HasSpectralConcentration`, parameter counts |
| [`BlockTranspose.lean`](Papers/arxiv_2605_23191/BlockTranspose.lean) | `Theorem 2.1` (`thm:erank-bound-blocktranspose`) rank and effective-rank bounds (exact, orthogonal, `(ε, δ)`-approximate), negative inner-product sharpness counterexample, non-vacuity witness |
| [`ParameterizedMixing.lean`](Papers/arxiv_2605_23191/ParameterizedMixing.lean) | `Theorem 3.1` (`thm:parameterized-block-mixing`), `Theorem C.1` (`thm:expressivity`) Parts (i) & (iii), `X = I₂` counterexample & `blockSpan hN X ≠ ⊤` repair for Part (ii), `sec:method:complexity` bounds, witnesses |
| [`FfnHomogeneityAndRefutation.lean`](Papers/arxiv_2605_23191/FfnHomogeneityAndRefutation.lean) | `Theorem 2.2` (`thm:ffn_failure`) Part 1 & `Theorem B.1` (`thm:homogeneity_signed_app`) bounds, `≠ 0` repair & zero-output counterexample; Part 2 `HasResponseGap` impossibility for symmetric laws and joint asymmetric counterexamples |
| [`GluRecoveryRefutation.lean`](Papers/arxiv_2605_23191/GluRecoveryRefutation.lean) | Deterministic `gluFFN` rank barriers, repeated-rows, width-threshold, and scale-invariance refutations of `Theorem 3.2` (`thm:geglu_recovery`), plus positive `gluFFN` rank-increase witness |

## Source-to-Lean Mapping

| Compiled TeX Item | Status | Principal Lean Declarations |
|:--- |:--- |:--- |
| `Eq. (1)` / `eq:norm-erank` (`preliminaries.tex:20-23`) | Formalized | `effectiveRank`, `effectiveRank_def`, `effectiveRank_eq_stableRank` (`Matrix.stableRank`) |
| `Eq. (2)` / `eq:rankmixer-mixing` (`method.tex:23-26`) | Formalized | `blockTranspose`, `commutationBlockMatrix`, `vec_transpose_blockTranspose`, `rankMixerTokenMix`, `rankMixerTokenMix_eq_commutation` |
| `Eq. (3)` / `eq:full-mixing` (`method.tex:33-37`) | Formalized | `rankElastorFullMix`, `vec_transpose_rankElastorFullMix_pre`, `rowColVecEquiv`, `rankElastorFullMix_eq_layerNorm_paramBlockMix`, `blockPackEquiv`, `blockMixOperator`, `paramBlockMix` |
| `Eq. (4)` / `eq:geglu-ffn` (`method.tex:65-69`) | Formalized | `gluFFN`, `gluFFN_def`, `gluFFN_apply` |
| `sec:method:complexity` (`method.tex:110-122`) | Formalized | `rankMixerTokenMixParams_lt_fullMixParams`, `rankMixerFfnParams_le_gluFfnParams`, `gluFfnParams_le_two_mul_rankMixerFfnParams` |
| `Theorem 2.1` / `thm:erank-bound-blocktranspose` (`preliminaries.tex:165-176`, `appendix.tex:5-178`) | Formalized | `rank_blockTranspose_vecMulVec_le`, `rank_blockTranspose_le_mul`, `effectiveRank_blockTranspose_le_rank`, `erank_add_blockTranspose_exact`, `erank_add_blockTranspose_orth_half`, `erank_add_blockTranspose_approx_le_two_mul` |
| `Theorem 3.1` / `thm:parameterized-block-mixing` (`method.tex:45-48`) | Formalized | `realizableLinearMaps_subset_full`, `realizableLinearMaps_full_eq_univ`, `realizableLinearMaps_ssubset_full` |
| `Theorem C.1` / `thm:expressivity` (`appendix.tex:379-406`) | Formalized (Parts (i), (iii)); Formalization note & Repair (Part (ii)) | `reachableSet_subset_full`, `reachableSet_full_eq_univ`, `vecBlock_sub_mem_blockSpan`, `mem_reachableSet_iff_forall_vecBlock_sub_mem`, `finrank_blockSpan_le`, `thm_expressivity_part_ii_counterexample`, `reachableSet_ssubset_full_of_blockSpan_ne_top`, `reachableSet_ssubset_full_of_lt` |
| `Theorem 2.2` Part 1 & `Theorem B.1` (`preliminaries.tex:194-202`, `appendix.tex:217-257`) | Formalized (`rank ≤ 2`, `erank ≤ 2`); Formalization note & Repair (`= 1`) | `standardFFN_vecMulVec_decomp`, `standardFFN_rank_le_two`, `standardFFN_erank_le_two`, `standardFFN_rank_le_one_of_same_sign`, `standardFFN_rank_eq_one_of_same_sign_ne_zero`, `homogeneity_same_sign_zero_counterexample` |
| `Theorem 2.2` Part 2 / `thm:ffn_failure` (`preliminaries.tex:203-209`, `appendix.tex:188-215,259-351`) | Refuted (with counterexamples) | `not_hasResponseGap_of_symmetric_isPosHomog`, `not_hasResponseGap_of_neg_identDistrib_isPosHomog`, `ffn_prob_contraction_counterexample_leakyRelu`, `ffn_prob_contraction_counterexample_relu` |
| `Theorem 3.2` / `thm:geglu_recovery` (`method.tex:76-98`, `appendix.tex:416-580`) | Refuted (with 3 counterexamples & positive witness) | `rank_distinct_rows_le`, `geglu_repeated_rows_det_refutation`, `geglu_repeated_rows_prob_refutation`, `geglu_width_threshold_refutation`, `geglu_scale_invariance_refutation`, `geglu_erank_increase_witness` |

## Verification

On a clean repository checkout with Lean `v4.36.0`:

```bash
lake build --no-ansi -q
lake exe runLinter --no-build Papers.arxiv_2605_23191.Defs Papers.arxiv_2605_23191.BlockTranspose Papers.arxiv_2605_23191.ParameterizedMixing Papers.arxiv_2605_23191.FfnHomogeneityAndRefutation Papers.arxiv_2605_23191.GluRecoveryRefutation
lake exe axioms --module Papers.arxiv_2605_23191.Defs --module Papers.arxiv_2605_23191.BlockTranspose --module Papers.arxiv_2605_23191.ParameterizedMixing --module Papers.arxiv_2605_23191.FfnHomogeneityAndRefutation --module Papers.arxiv_2605_23191.GluRecoveryRefutation
```
