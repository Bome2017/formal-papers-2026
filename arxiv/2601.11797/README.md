# The Noisy Quantitative Group Testing Problem (`arXiv:2601.11797v2`)

Lean 4 formalization of Tenghao Li, Neha Sangwan, Xiaxin Li, and Arya Mazumdar, *The Noisy
Quantitative Group Testing Problem* (`arXiv:2601.11797v2`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external megatheorems.

**Formalization scope**: All definitions, appendix combinatorial bounds, correlation-score
mean and variance derivations, least-squares estimator (LSE) achievability theorems (Theorem 2
item 1 and Theorem 3 item 1 under the `v2` §1.1 polynomial sparsity regime $k = n^\theta$,
more generally $1 \le k_n \le n^\theta$), information-theoretic converse bounds (Theorem 2
item 2 and Theorem 3 item 2, including the Bernoulli-design inverse-moment bound), and
matching order certificates are proved in full under standard Lean axioms, together with formal
counterexamples for the Gaussian discrete-sum/Table 1 constant discrepancies and for unrestricted
sublinear Z-channel LSE achievability outside $k_n \le n^\theta$. Conversely, the three
linear-estimator sample-complexity claims (Theorem 1, Theorem 2 item 3, and Theorem 3 item 3)
and their underlying $O(k)$ single-row variance-proxy claims in Section 4 do not hold and are
formally refuted under all standing hypotheses in
`Papers/arxiv_2601_11797/LinearEstimatorRefutation.lean` (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *The Noisy Quantitative Group Testing Problem*
- **Author(s)**: Tenghao Li, Neha Sangwan, Xiaxin Li, Arya Mazumdar
- **Copyright**: Copyright © 2026 Tenghao Li, Neha Sangwan, Xiaxin Li, Arya Mazumdar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.11797 (`arXiv:2601.11797v2`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Three key results in Section 3 (and their single-row subgaussian variance-proxy bounds in Section 4)
are refuted under standard Lean axioms because the $2k$ Bernoulli terms in the single-row score
difference share the query indicators $a_{t,i}$ and $a_{t,j}$ and are positively correlated,
producing true variance $\Theta(k^2)$ rather than $O(k)$ (joint non-vacuity of all standing
hypotheses across these refutations is witnessed at `(n = 2500, k = 50, m = 100, p = 1/2, σ = 1)`
by `Papers.arxiv_2601_11797.linearEstimator_refutation_standing_hypotheses_inhabited`):

- **Theorem 1** (`main.tex:347-354`, `arXiv:2601.11797v2`): Noiseless linear-estimator
  threshold $m \ge (\frac{16}{\ln 3} k + 8 - \frac{8}{\ln 3}) \log(k(n-k))$ and §4.1 variance-proxy
  bound (`main.tex:482`) — disproved under all standing hypotheses at $k(n) = \lfloor \sqrt{n}
  \rfloor$ ($\theta = 1/2 \in (0, 1)$) by
  `Papers.arxiv_2601_11797.refute_noiseless_linear_estimator_achievability` (with single-row
  variance-proxy refutations
  `Papers.arxiv_2601_11797.claimedNoiselessLinearVp_lt_variance_rowDiff` and
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_noiseless`). See [Formalization Notes](#formalization-notes).
- **Theorem 2, item 3** (`main.tex:372-377`, `arXiv:2601.11797v2`): Additive Gaussian
  linear-estimator threshold $m \ge (\frac{16}{\ln 3} k + 32\sigma^2 + 8 - \frac{8}{\ln 3})
  \log(k(n-k))$ and §4.2.3 variance-proxy bound (`main.tex:801`) — disproved under all standing
  hypotheses (including $k(n) = \lfloor n^{1/2} \rfloor$, $\theta = 1/2 \in (0,1)$) by
  `Papers.arxiv_2601_11797.refute_gaussian_linear_estimator_achievability` (with variance-proxy
  refutations `Papers.arxiv_2601_11797.claimedGaussianLinearVp_lt_variance_rowDiff` and
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_gaussian`). See [Formalization Notes](#formalization-notes).
- **Theorem 3, item 3** (`main.tex:401-409`, `arXiv:2601.11797v2`): Noisy Z-channel
  linear-estimator threshold and §4.3.3 variance-proxy bound (`main.tex:1033`) — disproved under all
  standing hypotheses at $k(n) = \lfloor \sqrt{n} \rfloor$ ($\theta = 1/2 \in (0, 1)$) by
  `Papers.arxiv_2601_11797.refute_zChannel_linear_estimator_achievability` (with variance-proxy
  refutations `Papers.arxiv_2601_11797.claimedZChannelLinearVp_lt_variance_rowDiff` and
  `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_zChannel`). See [Formalization Notes](#formalization-notes).

**Downstream results not formalized (depend on refuted Theorem 1, Theorem 2 item 3, and Theorem 3 item 3)**:
None — no further theorems in the paper depend on these three claims. The positive achievability
statements for the correlation-based linear estimator are omitted and replaced by the formal
refutations above, while all sound mean/variance lemmas, LSE achievability results, and
information-theoretic converses are formalized.

## Module Structure

- [Papers/arxiv_2601_11797.lean](Papers/arxiv_2601_11797/): umbrella module re-exporting all submodules.
- [Defs.lean](Papers/arxiv_2601_11797/Defs.lean): `k`-sparse defective supports (`sparseSubsets`, `supportVec`), binary
  matrices (`IsBinaryMatrix`), canonical Bernoulli/Gaussian/Z-channel product measures
  (`bernoulliMatrixMeasure`, `gaussianNoiseMeasure`, `zChannelNoiseMeasure`), observation models
  (`noiselessObs`, `gaussianObs`, `zChannelObs`), measurable decoders (`IsTopKSelector`,
  `Order.topKFinset` from `PaperLib.Order.Extension.TopK` verified by
  `isTopKSelector_topKFinset`, `lseMinimizer`, `IsLSEMinimizer`), continuous extension `zChannelCp`,
  and claimed thresholds.
- [Appendix.lean](Papers/arxiv_2601_11797/Appendix.lean): appendix estimates (`lemma_N_choose_M`, `lemma_2N_choose_N`,
  `lemma_exp`, `lemma_exp_int`), exact symmetric binomial-difference expectations
  (`integral_rowBernoulliMeasure_sub`), repaired discrete Gaussian sum bound
  (`sum_exp_neg_mul_sq_Icc_le`), and counterexamples to the omitted-$t=0$ sum and Z-channel
  single-row base factor (`refute_gaussian_discrete_sum_bound`,
  `refute_gaussian_discrete_sum_bound_four`, `refute_zchannel_single_row_factor`).
- [LinearEstimatorMoments.lean](Papers/arxiv_2601_11797/LinearEstimatorMoments.lean): sound Section 4 expectation gaps
  (`integral_linearScore_noiseless`, `integral_rowDiff_noiseless`, `integral_rowDiff_gaussian`,
  `integral_rowDiff_zChannel`) and exact single-row score-difference variances
  (`variance_rowDiff_noiseless`, `variance_rowDiff_gaussian`, `variance_rowDiff_zChannel`).
- [LinearEstimatorRefutation.lean](Papers/arxiv_2601_11797/LinearEstimatorRefutation.lean): variance-proxy refutations,
  $k(n) = \lfloor \sqrt{n} \rfloor$ achievability refutations across all three observation
  models (`refute_noiseless_linear_estimator_achievability`,
  `refute_gaussian_linear_estimator_achievability`,
  `refute_zChannel_linear_estimator_achievability`), and joint standing-hypothesis non-vacuity
  witness (`linearEstimator_refutation_standing_hypotheses_inhabited`).
- [LSEAchievability.lean](Papers/arxiv_2601_11797/LSEAchievability.lean): exact-recovery achievability bounds for the
  least-squares estimator under additive Gaussian noise (`gaussian_qgt_lse_achievability`,
  `gaussian_qgt_lse_achievability_lseMinimizer`) and Z-channel noise under polynomial sparsity
  $k_n \le n^\theta$ (`zchannel_qgt_lse_achievability`, `zchannel_qgt_lse_achievability_rpow`,
  `zchannel_qgt_lse_achievability_lseMinimizer`).
- [GaussianConverse.lean](Papers/arxiv_2601_11797/GaussianConverse.lean): non-asymptotic and asymptotic Fano–KL converse for
  additive Gaussian QGT (`gaussian_qgt_converse_nonasymp`, `gaussian_qgt_converse`), refutation of
  Table 1's `(1 + o(1))` threshold constant (`gaussian_qgt_table1_factor_two_discrepancy`,
  `gaussian_qgt_table1_one_plus_delta_impossible`), and Bernoulli-design inverse-moment bound
  (`bernoulli_design_inv_max_bound`, `bernoulliMatrixMeasure_joint_inv_max_bound`).
- [ZChannelConverse.lean](Papers/arxiv_2601_11797/ZChannelConverse.lean): Stirling–KL binomial Shannon entropy lower bound
  (`binomial_pmf_le_div_sqrt`, `toReal_shannonEntropy_binomial_ge`), Fano converse for noisy
  Z-channel QGT (`zchannel_qgt_converse_nonasymp`, `zchannel_qgt_converse`,
  `zchannel_qgt_converse_bernoulli`), and joint order-matching certificates
  (`gaussian_qgt_matching_lse_and_converse`, `zchannel_qgt_matching_lse_and_converse`).
- [ZChannelLSEMeasure.lean](Papers/arxiv_2601_11797/ZChannelLSEMeasure.lean): support-split product-measure decomposition
  (`combineMat`, `muEnv`, `muCol`, `muCols`) and good-environment concentration event (`goodEnv`,
  `prob_goodEnv_ge`).
- [ZChannelLSERefutation.lean](Papers/arxiv_2601_11797/ZChannelLSERefutation.lean): boundary counterexample
  (`refute_zchannel_lse_sublinear`, `refute_zchannel_lse_sublinear_witness`) proving that
  Z-channel LSE achievability at $m = \lceil C k \log(n / k) / \log(1 + 2 C_p) \rceil$ fails
  for every $C > 0$ across general sublinear sparsities $k(n) = \lfloor n / \log n \rfloor$
  outside $k \le n^\theta$.

## Verification

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system Papers.arxiv_2601_11797`

## Formalization Notes

This section records the mathematical discrepancies identified during the Lean 4 formalization of
Tenghao Li, Neha Sangwan, Xiaxin Li, and Arya Mazumdar, *The Noisy Quantitative Group Testing
Problem* (`arXiv:2601.11797v2`), together with the formal counterexamples,
refutations, and repaired proofs committed in `Papers/arxiv_2601_11797/`. All disproofs and repairs
are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Linear-Estimator Variance Proxies and Achievability Bounds (Theorem 1, Theorem 2 item 3, Theorem 3 item 3)

- **Source locations**: `main.tex:122, 154, 178-184`, `main.tex:347-354` (Theorem 1),
  `main.tex:372-377` (Theorem 2 item 3), `main.tex:401-409` (Theorem 3 item 3), and
  Section 4 proofs (`main.tex:458-518`, `785-833`, `1018-1068`), `arXiv:2601.11797v2`.
- **Discrepancy**: In the proof of the noiseless linear-estimator bound (`main.tex:465-486`), the
  single-row score difference $z_t = a_{t,i}^2 + \sum_{s \in D \setminus \{i\}} a_{t,i} a_{t,s} -
  \sum_{s \in D} a_{t,j} a_{t,s}$ is treated as a sum of independent centered Bernoulli terms to
  claim the variance-proxy bound $\|z_t - \mathbb{E}z_t\|_{\mathrm{vp}}^2 \le \frac{1}{4} +
  \frac{2k-1}{4\ln 3} = O(k)$. The exact same independence assumption is reused in the additive
  Gaussian proof (`main.tex:799-804`) and the noisy Z-channel proof (`main.tex:1031-1037`).
  However, the terms $a_{t,i} a_{t,s}$ ($s \in D \setminus \{i\}$) share $a_{t,i}$, and the terms
  $a_{t,j} a_{t,s}$ ($s \in D$) share $a_{t,j}$, making them positively correlated.
- **Exact true variances** (`Papers/arxiv_2601_11797/LinearEstimatorMoments.lean`):
  - Noiseless: $\mathrm{Var}(z_t) = \frac{k^2 + k}{8} - \frac{1}{16}$
    (`Papers.arxiv_2601_11797.variance_rowDiff_noiseless`).
  - Additive Gaussian: $\mathrm{Var}(z_t) = \frac{k^2 + k}{8} - \frac{1}{16} + \frac{\sigma^2}{2}$
    (`Papers.arxiv_2601_11797.variance_rowDiff_gaussian`).
  - Noisy Z-channel: $\mathrm{Var}(\delta_t) = \frac{k(1-p)}{4} + \frac{k(k-1)(1-p)^2}{8} -
    \frac{(1-p)^2}{16}$ (`Papers.arxiv_2601_11797.variance_rowDiff_zChannel`).
- **Formal variance-proxy refutations** (`Papers/arxiv_2601_11797/LinearEstimatorRefutation.lean`):
  Since $\mathrm{Var}(Z) \le \sigma_{\mathrm{vp}}^2$ for any subgaussian variance proxy, the claimed
  $O(k)$ variance proxies are strictly smaller than the true $\Theta(k^2)$ variances whenever
  $k \ge 4$ (noiseless), $k \ge 8\sigma^2 + 4$ (Gaussian), or $k \ge 9/(1-p)^2$ (Z-channel):
  - `Papers.arxiv_2601_11797.claimedNoiselessLinearVp_lt_variance_rowDiff`,
    `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_noiseless`.
  - `Papers.arxiv_2601_11797.claimedGaussianLinearVp_lt_variance_rowDiff`,
    `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_gaussian`.
  - `Papers.arxiv_2601_11797.claimedZChannelLinearVp_lt_variance_rowDiff`,
    `Papers.arxiv_2601_11797.not_hasSubgaussianMGF_rowDiff_zChannel`.
- **Formal sample-complexity refutations**: At $k(n) = \lfloor \sqrt{n} \rfloor$ ($\theta = 1/2 \in
  (0, 1)$, satisfying all §1–§3 standing hypotheses in `v2` including §1.1's $k = n^\theta$ at
  `main.tex:54`, $k \to \infty$, and $k = o(n)$) and at the claimed $O(k \log n)$ test counts, the
  standard deviation $\sqrt{\mathrm{Var}(S_i - S_j)} = \Theta(\sqrt{m}\,k)$ dominates the
  expectation gap $\mathbb{E}[S_i - S_j] = \Theta(m)$. By Paley–Zygmund concentration on fourth
  moments, every measurable $k$-top score selector (`IsTopKSelector`) incurs error probability bounded
  below by a positive absolute constant $C_0 > 0$:
  - `Papers.arxiv_2601_11797.refute_noiseless_linear_estimator_achievability`
  - `Papers.arxiv_2601_11797.refute_gaussian_linear_estimator_achievability`
  - `Papers.arxiv_2601_11797.refute_zChannel_linear_estimator_achievability`
  - Joint standing-hypothesis non-vacuity witness (`Papers/arxiv_2601_11797/LinearEstimatorRefutation.lean`):
    `Papers.arxiv_2601_11797.linearEstimator_refutation_standing_hypotheses_inhabited`.
- **Resolution**: Because the correlation-based linear estimator under i.i.d. $\mathrm{Ber}(1/2)$
  test matrices requires $\Omega(k^2 \log n)$ rather than $O(k \log n)$ tests in sublinear regimes
  such as $k = \lfloor \sqrt{n} \rfloor$, the positive achievability statements for the linear
  estimator are omitted and replaced by the formal refutations above, while the sound expectation
  and variance computations are retained in `Papers/arxiv_2601_11797/LinearEstimatorMoments.lean`.

### 2. Discrete Gaussian Sum Bound and Z-Channel Single-Row Decay Factor (`main.tex:589-594, 892-904`)

- **Source locations**: `main.tex:589-594` (Gaussian LSE proof), `main.tex:892-904` (Z-channel LSE
  proof), and `main.tex:174, 924-926` (Table 1 Row 10 / §4.3.1 Z-channel threshold constant),
  `arXiv:2601.11797v2`.
- **Discrepancy**: Both LSE proofs bound the discrete sum $\sum_{t=-l}^l e^{-\alpha t^2}$ by
  $2 \int_0^\infty e^{-\alpha t^2}\,dt = \frac{\sqrt{\pi}}{2\sqrt{\alpha}}$. This omits both the
  $t = 0$ summand ($1$) not bounded by $\int_0^\infty$ and a factor of $2$ in
  $2 \int_0^\infty e^{-\alpha t^2}\,dt = \sqrt{\pi / \alpha}$.
  - In the additive Gaussian proof (`main.tex:589-594`), $\alpha$ is bounded away from $0$, and
    restoring the correct bound $1 + \sqrt{\pi / \alpha}$ shifts only absolute constants, preserving
    Theorem 2 item 1 ($m = O(\cdot)$).
  - In the Z-channel proof (`main.tex:903`), omitting the $t=0$ term yields the single-row base
    factor $(e / \sqrt{\pi}) / \sqrt{2 C_p l / k + 1}$, which exceeds $1$ when $C_p$ is small (for
    example at $p = 1/2$, where $C_{1/2} = 1/2$, $e/\sqrt{\pi} \approx 1.53 > \sqrt{2} \approx 1.41$),
    so raising it to the $m$-th power diverges for all $1 \le l \le k$. Consequently, the literal
    unit-prefactor threshold $m = \frac{k \log(n/k)}{\log(1 + 2C_p)}$ written without $O(\cdot)$
    in Table 1 Row 10 (`main.tex:174`, updated from $\ge$ in `v1` to $=$ with rounding note in `v2`)
    and $m \ge \frac{k \log(n/k)}{\log(2C_p + 1)}$ in §4.3.1 (`main.tex:924-926`, which also drops
    a factor of $2$ from $\sqrt{\cdot}$) does not follow from `main.tex:903` and falls below the
    asymptotic Fano converse (at $p = 1/2$, $I(S_i; Y_i \mid A_i) \le \frac{1}{2}\log(3/2)$ gives
    $2/\ln(3/2) \approx 4.93 > 1/\ln 2 \approx 1.44$; `zchannel_qgt_converse_bernoulli` establishes
    the corresponding $\Omega(\cdot)$ lower bound in Lean).
- **Formal counterexamples and repair** (`Papers/arxiv_2601_11797/Appendix.lean`,
  `Papers/arxiv_2601_11797/LSEAchievability.lean`):
  - Counterexamples to the discrete sum bounds:
    `Papers.arxiv_2601_11797.refute_gaussian_discrete_sum_bound` (for all $l \in \mathbb{N}$ and
    $\alpha \ge 1$) and `Papers.arxiv_2601_11797.refute_gaussian_discrete_sum_bound_four` (even
    after restoring the factor of $2$, for all $l \in \mathbb{N}$ and $\alpha \ge 4$).
  - Counterexamples to the Z-channel single-row base factor:
    `Papers.arxiv_2601_11797.refute_zchannel_single_row_factor` and
    `Papers.arxiv_2601_11797.refute_zchannel_single_row_factor_witness`.
  - Repaired Gaussian discrete sum bound: `Papers.arxiv_2601_11797.sum_exp_neg_mul_sq_Icc_le`
    ($1 + \sqrt{\pi / \alpha}$), proving Theorem 2 item 1 (`gaussian_qgt_lse_achievability`).
  - Repaired Z-channel single-row decay bound: `zchannel_row_bound` via second/fourth moments and
    Paley–Zygmund (`paley_zygmund_ge`), proving Theorem 3 item 1 ($m = O(\cdot)$ under
    $k_n \le n^\theta$) in `Papers.arxiv_2601_11797.zchannel_qgt_lse_achievability`.

### 3. Factor-of-2 Discrepancy in Table 1 and §4.2.1 vs. §4.2.2 (`main.tex:150, 628-629, 639, 681` vs. `main.tex:749`)

- **Source locations**: Table 1 (`main.tex:150`), §4.2.1 (`main.tex:626-630, 639, 681`), and §4.2.2
  (`main.tex:749`), `arXiv:2601.11797v2`.
- **Discrepancy**: In `main.tex:626-630`, passing from $(c' / \sqrt{l/\sigma^2 + 1})^m$ to the
  test-count threshold drops the factor of $1/2$ from $\frac{1}{2} \log(1 + l/\sigma^2)$, leading
  Table 1 (`main.tex:150`, formatted as `m = (1+o(1))...` in `v2`) and §4.2.1 (`main.tex:639, 681`)
  to write $m = (1 + o(1)) \frac{k \log(n/k)}{\log(1 + k/\sigma^2)}$. However, the Fano converse in
  §4.2.2 (`main.tex:749`) yields $m \ge (2 - o(1)) \frac{k \log(n/k)}{\log(1 + k/(4\sigma^2))} =
  (2 - o(1)) \frac{k \log(n/k)}{\log(1 + k/\sigma^2)}$, so no $(1 + o(1))$ threshold is achievable
  by any decoder.
- **Formal refutations and repair** (`Papers/arxiv_2601_11797/GaussianConverse.lean`,
  `Papers/arxiv_2601_11797/LSEAchievability.lean`):
  - `Papers.arxiv_2601_11797.gaussian_qgt_table1_factor_two_discrepancy` and
    `Papers.arxiv_2601_11797.gaussian_qgt_table1_one_plus_delta_impossible` prove that for every
    $\delta < 1$, any binary matrix design and measurable decoder fails to achieve vanishing error at
    test count $m_n \le (1 + \delta) \frac{k_n \log(n/k_n)}{\log(1 + k_n / \sigma^2)}$.
  - Theorem 2 item 1 (`main.tex:368`, stated as $m = O(\cdot)$) remains valid and is proved
    with explicit universal prefactor $8$ in
    `Papers.arxiv_2601_11797.gaussian_qgt_lse_achievability`.

### 4. Removable Singularity of $C_p$ at $p = 1/2$ (`main.tex:174, 395, 911`)

- **Source locations**: Table 1 (`main.tex:174`), Theorem 3 item 1 (`main.tex:395`), and
  §4.3.1 (`main.tex:911`), `arXiv:2601.11797v2`.
- **Discrepancy**: $C_p = \frac{(1 - p)^2 \ln\frac{p}{1-p}}{2p - 1}$ evaluates to $0/0$ at $p = 1/2$.
- **Resolution** (`Papers/arxiv_2601_11797/Defs.lean`): `Papers.arxiv_2601_11797.zChannelCp`
  defines $C_p = (1 - p)^2 / (4\,\mathrm{kearnsSaulConst}(p))$, proved equal to the literal formula
  on $p \in (0, 1) \setminus \{1/2\}$ (`Papers.arxiv_2601_11797.zChannelCp_eq_of_ne`) and
  continuously taking the limit $C_{1/2} = 1/2$ (`Papers.arxiv_2601_11797.zChannelCp_half`).

### 5. Sublinear Sparsity Regime $k_n \le n^\theta$ for Z-Channel LSE Achievability (`main.tex:50, 54, 174, 383-395, 924-926`)

- **Source locations**: §1 (`main.tex:50`, general sublinear growth $k(n) \to \infty$, $k(n) = o(n)$),
  §1.1 (`main.tex:54`, added in `v2`: *"In the remainder of this paper, we focus on the sub-linear
  regime, where the number of defectives $k = n^\theta$ for some fixed $\theta \in (0, 1)$"*), Table 1
  Row 10 (`main.tex:174`), Theorem 3 item 1 (`main.tex:383-395`), and §4.3.1
  (`main.tex:924-926`), `arXiv:2601.11797v2`.
- **Revision & scope note**: In `v1`, `main.tex` did not contain `main.tex:54`'s global restriction to
  $k = n^\theta$ ($\theta \in (0, 1)$), leaving Theorem 3 item 1 (`main.tex:383-395`) open
  to arbitrary sublinear $k = o(n)$ (`main.tex:50`). In `v2`, §1.1 (`main.tex:54`) explicitly focuses
  the remainder of the paper on $k = n^\theta$ for fixed $\theta \in (0, 1)$, under which
  Theorem 3 item 1 ($m = O(\cdot)$) holds. Note that `main.tex:50` still speaks of general
  sublinear growth, Theorem 3 (`main.tex:384`) still does not repeat $k = n^\theta$ locally
  (unlike Theorem 2 at `main.tex:359`), and Table 1 Row 10 (`main.tex:174`) / §4.3.1
  (`main.tex:924-926`) still state the threshold without $O(\cdot)$. For the i.i.d. $\mathrm{Ber}(1/2)$
  design and LSE under Z-channel noise, each test row introduces conditional noise variance $\Theta(k)$,
  so the single-item swap event ($l = 1$) decays at rate $\exp(-\Theta(m / k))$ per test and requires
  $m = \Omega(k \log n)$ rather than $O(k \log(n / k))$. When $k(n)$ grows sublinearly faster than
  every polynomial $n^\theta$ ($\theta < 1$), such as $k(n) = \lfloor n / \log n \rfloor$,
  $\log(n / k(n)) = O(\log \log n) = o(\log n)$, so $m(n) = \lceil C k(n) \log(n / k(n)) /
  \log(1 + 2 C_p) \rceil$ tests cannot achieve vanishing LSE recovery error for any constant $C > 0$.
- **Formal achievability and boundary theorems** (`Papers/arxiv_2601_11797/LSEAchievability.lean`,
  `Papers/arxiv_2601_11797/ZChannelLSERefutation.lean`):
  - `Papers.arxiv_2601_11797.zchannel_qgt_lse_achievability` (together with
    `zchannel_qgt_lse_achievability_rpow` for $k_n = \lfloor n^\theta \rfloor$ and
    `zchannel_qgt_lse_achievability_lseMinimizer`) proves Theorem 3 item 1 under polynomial
    sparsity $1 \le k_n \le n^\theta$ ($\theta \in (0, 1)$) with an explicit constant $C(\theta, p) > 0$.
  - `Papers.arxiv_2601_11797.refute_zchannel_lse_sublinear` proves that at $p = 1/2$ and
    $k(n) = \lfloor n / \log n \rfloor$ (which satisfies $k(n) \to \infty$, $k(n)/n \to 0$, and
    $n^\theta < k(n)$ eventually for all $\theta \in (0, 1)$), for every $C > 0$ and
    $m(n) = \lceil C k(n) \log(n / k(n)) / \log(1 + 2 C_p) \rceil$, every measurable LSE decoder
    incurs recovery error probability at least $1/2$ eventually on every support $D \in
    \mathrm{sparseSubsets}(n, k(n))$.
  - `Papers.arxiv_2601_11797.refute_zchannel_lse_sublinear_witness` instantiates this boundary
    counterexample at Table 1 Row 10's unit prefactor $C = 1$ with the canonical measurable decoder
    `lseMinimizer`.
