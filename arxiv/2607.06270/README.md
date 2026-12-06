# Sample Complexity Bounds for the Jensen–Shannon Divergence (`arXiv:2607.06270v1`)

This directory contains a Lean 4 formalization (verified strictly under standard Lean axioms: `propext`, `Classical.choice`, `Quot.sound`) of the mathematical framework, Lemmas 1–3, Corollary 1, Theorem 1, Lin's single-sample bound, the i.i.d. Bernoulli proof-model majority-vote bound, fixed-source restricted majority-vote bounds, and a **formal refutation of the unconstrained fixed-source statement of Theorem 2 (eq. (25), `main.tex:244`)** from:

> Oren Richter, Adi Ben-Ari, Tom Talpir, and Elad Schneidman, *"Sample complexity bounds for the Jensen-Shannon divergence"*, `arXiv:2607.06270v1` (2026).

> **Key Outcome Note (Refuted Theorem 2):** Theorem 2 (eq. (25), `main.tex:244`) does not hold as stated in the fixed-source hypothesis testing setup (eqs. (3)–(5), `main.tex:59-77`) when the Bayes-optimal single-sample classifier has asymmetric conditional error rates $\alpha \ne \beta$. The formal refutation [`Papers.arxiv_2607_06270.not_sample_complexity_multi`](Papers/arxiv_2607_06270/MajorityVote.lean) and concrete $\mathrm{Fin}\,2$ counterexample [`Papers.arxiv_2607_06270.exists_counterexample_majorityVote_asymmetric`](Papers/arxiv_2607_06270/MajorityVote.lean) are verified in Lean under standard Lean axioms; see [`## Refuted Key Results`](#refuted-key-results) and `## Formalization Notes`.

## Formalization Notes

The notes below record mathematical discrepancies encountered while formalizing Oren Richter, Adi Ben-Ari, Tom Talpir, and Elad Schneidman, *"Sample complexity bounds for the Jensen-Shannon divergence"* (`arXiv:2607.06270v1`) in Lean 4.

---

### Theorem 1: Finite Alphabet and Distinctness Guard (`P ≠ Q`)

#### Location in Source Paper

- **Theorem 1** (`main.tex:87-94`, Eq. (7) at `main.tex:90-93`) and binary hypothesis testing setup (`main.tex:59-73`, Eqs. (3)–(5)).

#### Mathematical Details

- **Finite discrete alphabet (`[Fintype X]`)**: The formalization models the discrete alphabet $\mathcal{X}$ with `[Fintype X]`, matching the paper's finite sums in Eqs. (1), (4), (9), (11), and (13) (`main.tex:42`, `main.tex:65`, `main.tex:105`, `main.tex:117`, `main.tex:127`).
- **Distinctness guard (`P ≠ Q`)**: In `Papers.arxiv_2607_06270.bayesError_llrClassifier_le_of_sample_complexity`, Theorem 1 includes `P ≠ Q` (equivalently $d = D_{\mathrm{JS}}(P, Q) > 0$) to guard the denominator $d \log(2)$ in Eq. (7) (`main.tex:91`). When $P = Q$, $d = 0$ and the Bayes error of $\mathcal{C}_{\mathrm{LLR}}$ is $\frac{1}{2}$, whereas Lean's totalized division `/ 0 = 0` would otherwise allow `N = 1` for $\epsilon = \frac{1}{4}$. The same `P ≠ Q` guard appears in the positive Theorem 2 counterparts in `MajorityVote.lean`.

---

### Theorem 2: Conditional vs. Marginal Single-Sample Error Rates in Fixed-Source Majority-Vote Detection

#### Location in Source Paper

- **Theorem 2** (Eq. (25), `main.tex:244-251`).
- **Proof of Theorem 2**, equations (26)–(28) (`main.tex:253-268`).

#### Mathematical Issue

In the binary hypothesis testing formulation (`main.tex:59-73`, equations (3)–(5)), all $N$ observations $X_{1:N} = (x_1, \dots, x_N) \in X^N$ are drawn i.i.d. from a single true source distribution — either $P^{\otimes N}$ under $H_0$ or $Q^{\otimes N}$ under $H_1$. For a fixed single-sample classifier $\mathcal{C}_{\mathrm{single}} : X \to \{0, 1\}$, let

$$\alpha = \sum_{x : \mathcal{C}_{\mathrm{single}}(x) = 1} P(x), \qquad \beta = \sum_{x : \mathcal{C}_{\mathrm{single}}(x) = 0} Q(x), \qquad p_e = \frac{1}{2}\alpha + \frac{1}{2}\beta$$

denote its single-sample Type-I error rate, Type-II error rate, and uniform-prior Bayes error rate.

In the proof of Theorem 2 (`main.tex:254-268`), $E_i \in \{0, 1\}$ denotes the indicator that the $i$-th sample was misclassified by $\mathcal{C}_{\mathrm{single}}$, and lines 259–267 set $\mathbb{E}[E_i] = p_e$ and apply Hoeffding's binomial tail inequality (eq. (28)) directly with i.i.d. parameter $p_e$:

$$\Pr\left[\frac{1}{N}\sum_{i=1}^N E_i - \mathbb{E}[E_i] \ge \frac{1}{2} - p_e\right] \le \left(2\sqrt{p_e(1 - p_e)}\right)^N.$$

Under the fixed-source hypothesis testing model, however:
- Conditional on $H_0$ ($X_{1:N} \overset{\mathrm{i.i.d.}}{\sim} P$), the error indicators $E_1, \dots, E_N$ are i.i.d. $\mathrm{Bernoulli}(\alpha)$, so $\alpha(\mathcal{C}_{\mathrm{multi}}) = \Pr_{E_i \sim \mathrm{Bern}(\alpha)}\bigl[\sum_{i=1}^N E_i \ge N / 2\bigr]$.
- Conditional on $H_1$ ($X_{1:N} \overset{\mathrm{i.i.d.}}{\sim} Q$, with $N$ odd), the error indicators $E_1, \dots, E_N$ are i.i.d. $\mathrm{Bernoulli}(\beta)$, so $\beta(\mathcal{C}_{\mathrm{multi}}) = \Pr_{E_i \sim \mathrm{Bern}(\beta)}\bigl[\sum_{i=1}^N E_i \ge N / 2\bigr]$.

Averaging over a uniform prior on $\{H_0, H_1\}$ makes $(E_1, \dots, E_N)$ a two-component mixture $\frac{1}{2}\mathrm{Bernoulli}(\alpha)^{\otimes N} + \frac{1}{2}\mathrm{Bernoulli}(\beta)^{\otimes N}$ rather than an i.i.d. $\mathrm{Bernoulli}(p_e)^{\otimes N}$ product. Although Lin's bound (eq. (29)) ensures that the average $p_e = \frac{1}{2}(\alpha + \beta)$ satisfies $p_e \le \frac{1}{2}(1 - d) < \frac{1}{2}$ whenever $P \ne Q$, it does not prevent one of the conditional error rates $\alpha$ or $\beta$ of even a unique Bayes-optimal single-sample classifier from equaling or exceeding $\frac{1}{2}$ when $P$ and $Q$ are asymmetric.

#### Concrete Two-Point Counterexample and Formal Refutation

Consider $X = \mathrm{Fin}\,2$ with full-support probability distributions (formalized canonically via `ProbabilityTheory.IsProbDist.toPMF` and `ProbabilityTheory.binaryPrior`):

$$P = \left(\frac{1}{2},\, \frac{1}{2}\right), \qquad Q = \left(\frac{1}{4},\, \frac{3}{4}\right).$$

1. Both $P$ and $Q$ have full support on $\mathrm{Fin}\,2$, and $P \ne Q$ (so $d = D_{\mathrm{JS}}(P, Q) > 0$).
2. Since $Q(0) = \frac{1}{4} < \frac{1}{2} = P(0)$ and $Q(1) = \frac{3}{4} > \frac{1}{2} = P(1)$, the unique Bayes-optimal single-sample classifier is $\mathcal{C}_{\mathrm{single}}(0) = 0$, $\mathcal{C}_{\mathrm{single}}(1) = 1$.
3. Its conditional error rates are $\alpha = P(1) = \frac{1}{2}$ and $\beta = Q(0) = \frac{1}{4}$ (with $p_e = \frac{3}{8} \le \frac{1}{2}(1 - d)$).
4. Under $H_0 : P^{\otimes N}$, each single-sample decision $\mathcal{C}_{\mathrm{single}}(x_i)$ is an i.i.d. fair coin flip $\mathrm{Bernoulli}(\frac{1}{2})$. By bit-flip symmetry, for **every** odd $M \ge 1$,
   $$\alpha(\mathcal{C}_{\mathrm{multi}}) = \frac{1}{2}, \qquad p_e^{(M)}(\mathcal{C}_{\mathrm{multi}}) = \frac{1}{2}\alpha(\mathcal{C}_{\mathrm{multi}}) + \frac{1}{2}\beta(\mathcal{C}_{\mathrm{multi}}) \ge \frac{1}{4}.$$
   In particular, for $\epsilon = \frac{1}{8}$ (or any $\epsilon \in (0, \frac{1}{4})$) and odd $N \ge \frac{2\log(1/\epsilon)}{d^2}$, $p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) \ge \frac{1}{4} > \epsilon$.

This counterexample and the resulting formal refutation of the unconstrained fixed-source statement of Theorem 2 are verified strictly under standard Lean axioms in `Papers/arxiv_2607_06270/MajorityVote.lean`:
- `Papers.arxiv_2607_06270.exists_counterexample_majorityVote_asymmetric`
- `Papers.arxiv_2607_06270.not_sample_complexity_multi`
- `Papers.arxiv_2607_06270.exists_intended_domain_joint_witness_fin2` (standing-hypothesis non-vacuity witness with $P = (\frac{1}{3}, \frac{2}{3})$ and $Q = (\frac{2}{3}, \frac{1}{3})$)

#### Formalized Valid Formulations in `Papers/arxiv_2607_06270/MajorityVote.lean`

- **i.i.d. $\mathrm{Bernoulli}(p_e)$ majority-error bound** (`Papers.arxiv_2607_06270.iidBernoulliMajorityError_le_of_sample_complexity`):
  Formalizes the paper's proof calculation where $(E_1, \dots, E_N) \sim \mathrm{Bernoulli}(p_e)^{\otimes N}$ (`bernoulliBoolPMF` and `prodPMF`) with $p_e$ the single-sample Bayes error of any Bayes-optimal single-sample classifier; $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$ guarantees $\Pr\bigl[\sum_{i=1}^N E_i \ge N / 2\bigr] \le \epsilon$.
- **Fixed-source majority-vote bound under bounded conditional error rates** (`Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_sample_complexity`):
  When $\alpha(c), \beta(c) \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$ and $N$ is odd with $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$, the fixed-source Bayes error satisfies $p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) \le \epsilon$.
- **Symmetric single-sample error corollary** (`Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_symmetric_errors`):
  Whenever a Bayes-optimal single-sample classifier satisfies $\alpha(c) = \beta(c)$, Lin's bound yields $\alpha(c) = \beta(c) = p_e(c) \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$, so every odd $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$ guarantees $p_e^{(N)}(\mathcal{C}_{\mathrm{multi}}) \le \epsilon$.

#### Downstream Scope

Downstream results not formalized (depend on refuted Theorem 2): None (Theorem 2 is the final numbered theorem in `main.tex`).

## Source & Attribution

- **Title**: *Sample complexity bounds for the Jensen-Shannon divergence*
- **Author(s)**: Oren Richter, Adi Ben-Ari, Tom Talpir, and Elad Schneidman (Department of Brain Sciences, Weizmann Institute of Science)
- **Copyright**: Copyright © 2026 Oren Richter, Adi Ben-Ari, Tom Talpir, and Elad Schneidman (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2607.06270](https://arxiv.org/abs/2607.06270) (`arXiv:2607.06270v1`, submitted 2026-07-07, updated 2026-07-08; arXiv cs.IT)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of `CC BY 4.0`; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Divergences.lean`, `DivergenceInequalities.lean`, `HypothesisTesting.lean`, `MajorityVote.lean` under `Papers/arxiv_2607_06270/`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2607.06270v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2 (Eq. (25), `main.tex:244`, `arXiv:2607.06270v1`)**: refuted in the fixed-source binary hypothesis testing setup (Eqs. (3)–(5), `main.tex:59-77`) by the standard-Lean-axioms disproof theorem `Papers.arxiv_2607_06270.not_sample_complexity_multi` and the concrete counterexample theorem `Papers.arxiv_2607_06270.exists_counterexample_majorityVote_asymmetric` in [`MajorityVote.lean`](Papers/arxiv_2607_06270/MajorityVote.lean). Even on $\mathrm{Fin}\,2$ with full-support distinct distributions $P = (\frac{1}{2}, \frac{1}{2})$ and $Q = (\frac{1}{4}, \frac{3}{4})$ (built via `ProbabilityTheory.IsProbDist.toPMF` and `ProbabilityTheory.binaryPrior`), the single-sample LLR classifier $c$ is the *unique* Bayes-optimal single-sample classifier, $\alpha(c) = \frac{1}{2}$, and $p_e^{(M)}(\mathcal{C}_{\mathrm{multi}}) \ge \frac{1}{4}$ for every odd $M \in \mathbb{N}$ (violating $\epsilon = \frac{1}{8}$ for odd $N \ge \frac{2\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)^2}$).

All standing and local hypotheses of both Theorems 1 and 2 (including symmetric conditional error rates) are verified jointly realizable by `Papers.arxiv_2607_06270.exists_intended_domain_joint_witness_fin2` ($P = (\frac{1}{3}, \frac{2}{3})$, $Q = (\frac{2}{3}, \frac{1}{3})$ on $\mathrm{Fin}\,2$). As documented in `## Formalization Notes`, the paper's proof (`main.tex:254-268`) treats the per-sample error indicators $E_1, \dots, E_N$ as i.i.d. $\mathrm{Bernoulli}(p_e)$ rather than the mixture $\frac{1}{2}\mathrm{Bernoulli}(\alpha)^{\otimes N} + \frac{1}{2}\mathrm{Bernoulli}(\beta)^{\otimes N}$ induced by fixed-source sampling. Both the i.i.d. $\mathrm{Bernoulli}(p_e)$ calculation (`Papers.arxiv_2607_06270.iidBernoulliMajorityError_le_of_sample_complexity`) and the valid fixed-source restrictions (`Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_sample_complexity` under $\alpha, \beta \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$, and `Papers.arxiv_2607_06270.bayesError_majorityVoteClassifier_le_of_symmetric_errors` under $\alpha = \beta$) are formalized in `MajorityVote.lean`.

Downstream results not formalized (depend on refuted Theorem 2): None (Theorem 2 is the final numbered theorem in `main.tex`).

## Mathematical Overview

The paper studies binary hypothesis testing between two full-support probability distributions $P, Q : \mathrm{PMF}\,X$ on a finite alphabet $X$ from $N$ i.i.d. observations $X_{1:N} \in X^N$ under a uniform prior over $H_0 : P$ and $H_1 : Q$. Writing $d = D_{\mathrm{JS}}(P, Q)$ for the base-$2$ Jensen–Shannon divergence (in bits), the formalization covers:

1. **Base-$2$ Divergences and Comparison Hierarchy**:
   - Base-$2$ KL (`InformationTheory.pmfKLDivBase2`) and Jensen–Shannon divergence (`weightedJsDiv2`, `jsDiv2`), `[0, 1]` bounds, faithfulness, disjoint-support characterization, coarse-graining monotonicity (`jsDiv2_map_le`), and metric triangle inequality via `InformationTheory.WithJSDist` (`sqrt_jsDiv2_triangle`).
   - Comparison chain across Chernoff information $C(P, Q)$ (`chernoffInfo`), Bhattacharyya distance $B(P, Q)$ (`pmfSkewedBhattacharyyaDiv (1 / 2)`), squared Hellinger distance $H^2(P, Q)$ (`hellingerDistSq`), and $D_{\mathrm{JS}}(P, Q)$:
     $$C(P, Q) \ge B(P, Q) \ge H^2(P, Q) \ge \log(2) \cdot D_{\mathrm{JS}}(P, Q),$$
     together with Lin's total-variation bound $D_{\mathrm{JS}}(P, Q) \le \frac{1}{2}\,\mathrm{tvDistPMF}\,P\,Q$.
2. **Optimal Log-Likelihood-Ratio Detection ($O(1/d)$ sample complexity)**:
   - On the product measure `ProbabilityTheory.prodPMF (fun _ : Fin N ↦ P)`, the LLR classifier `llrClassifier P Q` bridges to `ProbabilityTheory.npTest` and `ProbabilityTheory.IsMostPowerfulTest`, minimizes the uniform-prior Bayes error $p_e^{(N)}$, satisfies the Chernoff bound $p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) \le e^{-N\,C(P, Q)}$, and meets $p_e^{(N)}(\mathcal{C}_{\mathrm{LLR}}) \le \epsilon$ whenever $N \ge \frac{\log(1/\epsilon)}{D_{\mathrm{JS}}(P, Q)\log 2}$ (Theorem 1).
3. **Single-Sample Lin Bound and Distributed Majority-Vote Detection ($O(1/d^2)$ regime)**:
   - Single-sample Bayes error satisfies Lin's bound $p_e(c) \le \frac{1}{2}(1 - D_{\mathrm{JS}}(P, Q))$ (`singleBayesError_le_half_one_sub_jsDiv2`).
   - Majority-vote aggregation `majorityVoteClassifier` reduces Type-I and Type-II errors (for odd $N$) to canonical `ProbabilityTheory.bernoulliMeasure.toPMF` product tails (`iidBernoulliMajorityError`). Hoeffding/Chernoff Theorem 1 for Bernoulli tails (`iidBernoulliMajorityError_le`) yields the $O(1/d^2)$ sample complexity bound in the i.i.d. $\mathrm{Bernoulli}(p_e)$ model and in the bounded/symmetric fixed-source settings, while failing in general asymmetric fixed-source settings (`not_sample_complexity_multi`).

## Module Structure and Source Correspondence

All declarations live strictly in `namespace Papers.arxiv_2607_06270`, built on canonical `Mathlib` and `PaperLib` carriers (`PMF`, `pmfKLDivBase2`, `jensenShannonDiv`, `pmfJensenShannonDist`, `WithJSDist`, `pmfSkewedBhattacharyyaCoeff`, `pmfSkewedBhattacharyyaDiv`, `hellingerAffinity`, `hellingerSq`, `bhattacharyyaDist`, `tvDistPMF`, `ProbabilityTheory.prodPMF`, `ProbabilityTheory.npTest`, `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.binaryPrior`), and verified under standard Lean axioms.

### 1. `Papers/arxiv_2607_06270/Divergences.lean`

| Paper Item | Lean 4 Declarations (`Papers.arxiv_2607_06270.*`) |
|:--- |:--- |
| Base-$2$ KL & weighted/midpoint JSD (eq. (1), eq. (2)) | `pmfKLDivBase2_eq_klDivBase`, `weightedJsDiv2`, `weightedJsDiv2_eq_sum_pmfKLDivBase2`, `jsDiv2`, `jsDiv2_eq_toReal_jensenShannonDiv`, `jsDiv2_eq_weightedJsDiv2_half`, `jsDiv2_eq_half_pmfKLDivBase2_add` |
| JSD bounds, coarse-graining, metric (`main.tex:50-51`) | `jsDiv2_comm`, `jsDiv2_self`, `jsDiv2_nonneg`, `jsDiv2_eq_zero_iff`, `jsDiv2_pos_iff`, `jsDiv2_le_one`, `jsDiv2_eq_one_iff_disjoint`, `jsDiv2_lt_one_of_not_disjoint`, `jsDiv2_lt_one_of_support_eq_univ`, `jsDiv2_map_le`, `sqrt_jsDiv2_triangle` |
| Bhattacharyya & Hellinger (eqs. (11)–(13)) | `pmfSkewedBhattacharyyaCoeff_half_eq_sum_sqrt`, `pmfSkewedBhattacharyyaCoeff_half_eq_hellingerAffinity`, `pmfSkewedBhattacharyyaDiv_half_eq_toReal_bhattacharyyaDist`, `hellingerDistSq`, `hellingerDistSq_eq_one_sub_bhattacharyyaCoeff`, `hellingerDistSq_eq_half_sum_sq_sub_sqrt`, `hellingerDistSq_lt_one_of_support_eq_univ` |
| Chernoff information (eq. (9)) | `chernoffInfo`, `continuousOn_pmfSkewedBhattacharyyaDiv`, `exists_isGreatest_pmfSkewedBhattacharyyaDiv`, `le_chernoffInfo_of_mem_Icc`, `chernoffInfo_comm`, `chernoffInfo_self`, `chernoffInfo_nonneg` |

### 2. `Papers/arxiv_2607_06270/DivergenceInequalities.lean`

| Paper Item | Lean 4 Declarations (`Papers.arxiv_2607_06270.*`) |
|:--- |:--- |
| Lemma 1 (eq. (14)) | `bhattacharyyaDist_le_chernoffInfo` |
| Lemma 2 (eq. (15)) | `hellingerDistSq_le_bhattacharyyaDist` |
| Lemma 3 (eqs. (16)–(20)) | `log_two_mul_jsDiv2_le_hellingerDistSq` |
| Corollary 1 comparison (eqs. (10), (21)) | `log_two_mul_jsDiv2_le_chernoffInfo`, `chernoffInfo_pos_of_ne` |
| Lin's $\ell_1$ bound (underlying eq. (29)) | `jsDiv2_le_half_tvDistPMF` |

### 3. `Papers/arxiv_2607_06270/HypothesisTesting.lean`

| Paper Item | Lean 4 Declarations (`Papers.arxiv_2607_06270.*`) |
|:--- |:--- |
| Binary hypothesis testing (eqs. (3)–(5), `main.tex:77`) | `rejectRegionQ`, `rejectRegionP`, `disjoint_rejectRegionQ_rejectRegionP`, `typeIError`, `typeIIError`, `bayesError`, `half_sum_min_le_bayesError`, `IsBayesOptimalClassifier` |
| Neyman–Pearson bridges & LLR (eq. (6), `main.tex:83`) | `typeIError_eq_testPower`, `typeIIError_eq_one_sub_testPower`, `llrSum`, `llrClassifier`, `llrSum_eq_log_div_prodPMF`, `npTest_one_zero_prodPMF_eq_llrClassifier`, `isMostPowerfulTest_llrClassifier`, `bayesError_llrClassifier_eq_half_sum_min`, `isBayesOptimalClassifier_llrClassifier`, `bayesError_llrClassifier_le_half` |
| Chernoff bound, Corollary 1 & Theorem 1 (eqs. (7)–(8), (22)–(23)) | `bayesError_llrClassifier_le_exp_neg_chernoffDiv`, `bayesError_llrClassifier_le_exp_neg_chernoffInfo`, `bayesError_llrClassifier_le_exp_neg_jsDiv2`, `exp_neg_mul_jsDiv2_le_iff`, `bayesError_llrClassifier_le_of_sample_complexity` |
| Single-sample Bayes error & Lin's bound (eq. (29)) | `singleLlrClassifier`, `singleTypeIError`, `singleTypeIIError`, `singleBayesError`, `IsBayesOptimalSingleClassifier`, `singleBayesError_singleLlrClassifier_eq_half_sum_min`, `isBayesOptimalSingleClassifier_singleLlrClassifier`, `singleBayesError_le_half_one_sub_jsDiv2`, `singleBayesError_le_half_of_isBayesOptimalSingleClassifier` |

### 4. `Papers/arxiv_2607_06270/MajorityVote.lean`

| Paper Item | Lean 4 Declarations (`Papers.arxiv_2607_06270.*`) |
|:--- |:--- |
| Majority-vote rule & Bernoulli tail (eqs. (24), (26)–(28)) | `majorityVoteCount`, `majorityVoteClassifier`, `bernoulliBoolPMF`, `iidBernoulliMajorityError`, `typeIError_majorityVoteClassifier_eq`, `typeIIError_majorityVoteClassifier_eq`, `iidBernoulliMajorityError_le`, `typeIError_majorityVoteClassifier_le`, `typeIIError_majorityVoteClassifier_le` |
| Variance, decay & logarithmic bounds (eqs. (30)–(35)) | `singleBayesError_mul_one_sub_le`, `iidBernoulliMajorityError_le_one_sub_sq_rpow`, `one_sub_sq_jsDiv2_rpow_half_le_iff`, `half_sq_jsDiv2_le_neg_log_sqrt`, `neg_log_sqrt_one_sub_sq_jsDiv2_bounds` |
| Restricted & proof-model Theorem 2 counterparts (Theorem 2, eq. (25)) | `iidBernoulliMajorityError_le_of_sample_complexity`, `bayesError_majorityVoteClassifier_le_of_sample_complexity`, `bayesError_majorityVoteClassifier_le_of_symmetric_errors` |
| Formal refutation & non-vacuity witness (Theorem 2, eq. (25)) | `exists_counterexample_majorityVote_asymmetric`, `not_sample_complexity_multi`, `exists_intended_domain_joint_witness_fin2` |
