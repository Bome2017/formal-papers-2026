# Asymptotic Minimax Estimation under Global--Local Priors

Formalization in Lean 4 of all definitions, lemmas, and asymptotic minimaxity and concentration theorems from Rhitankar Bandyopadhyay and Malay Ghosh, *"Asymptotic Minimax Estimation under Global--Local Priors"* (`arXiv:2607.29498v1`). All proofs are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2607.29498v1`, Rhitankar Bandyopadhyay and Malay Ghosh, *"Asymptotic Minimax Estimation under Global--Local Priors"*).

### 1. Omitted Conditional Variance Term in the Posterior Squared-Error Identity

- **Source location**: `main.tex` lines 455 and 722 (proofs of Theorem 2.2 and Theorem 3.2).
- **Note**: In both proofs, `main.tex` states
  $$\mathbb{E}[(\hat{\theta}_i - \theta_i)^2 \mid X_i] = \mathbb{E}[\sigma_i^2 (1 - \kappa_i) \mid X_i].$$
  Conditioning first on $(\lambda_i^2, \sigma_i^2)$ gives $\theta_i \mid \lambda_i^2, \sigma_i^2, X_i \sim N((1 - \kappa_i) X_i,\, \sigma_i^2 (1 - \kappa_i))$, while $\hat{\theta}_i = \mathbb{E}[1 - \kappa_i \mid X_i] X_i$. By the law of total variance across $(\lambda_i^2, \sigma_i^2)$, the exact posterior squared error contains an additional nonnegative variance term:
  $$\mathbb{E}[(\hat{\theta}_i - \theta_i)^2 \mid X_i] = \mathbb{E}[\sigma_i^2 (1 - \kappa_i) \mid X_i] + X_i^2 \,\mathrm{Var}(1 - \kappa_i \mid X_i).$$
- **Formal repair & counterexample**:
  - `Papers.arxiv_2607_29498.integral_sub_globalLocalBayesEstimator_sq` (`Papers/arxiv_2607_29498/Risk.lean`) proves the complete posterior second central moment identity including $X_i^2\,\mathrm{Var}(1 - \kappa_i \mid X_i)$.
  - `Papers.arxiv_2607_29498.erratum_omitted_posterior_variance_counterexample` (`Papers/arxiv_2607_29498/ErrataCounterexamples.lean`) exhibits a concrete instantiation under the horseshoe prior ($a = b = 1/2$, $K = \pi^{-1}$) and exponential error-variance prior $\mathrm{Exp}(1/2)$ at $\tau = 1$, $X = 1$ for which $\mathrm{Var}(1 - \kappa \mid X = 1) > 0$ and the exact posterior risk strictly exceeds $\mathbb{E}[\sigma^2 (1 - \kappa) \mid X = 1]$.
  - Note that the statements of Theorem 2.2 and Theorem 3.2 concerning frequentist tail probabilities $\sum_{i=1}^n \mathbb{P}_{0i}[(\hat{\theta}_i - \theta_{0i})^2 > M_n q_n \log(n/q_n)] \to 0$ hold unconditionally as stated via Markov's inequality applied to Theorems 2.1 and 3.1 (`thm_exp2`, `thm_ig2`).

### 2. Omitted Multiplicative Constant $C > 0$ in Lemma 5.1

- **Source location**: `main.tex` line 486 (Lemma 5.1).
- **Note**: The statement of Lemma 5.1 writes
  $$\mathbb{E}(1 - \kappa_i \mid X_i) \le \tau^{2\eta} \exp(\alpha X_i^2 / 2\beta)$$
  without a positive multiplicative constant $C > 0$, whereas line 517 in its proof carries the factor $N/D$ and Eq. (36) in the proof of Theorem 3.1 applies Lemma 5.1 with a positive constant $C > 0$ as $C \tau^{2\eta} \mathbb{E}_{0i}[X_i^2 \exp(\alpha X_i^2/(2\beta))]$.
- **Formal repair & counterexample**:
  - `Papers.arxiv_2607_29498.lem_ig1` (`Papers/arxiv_2607_29498/InverseGammaLemmas.lean`) states and proves the inequality with an explicit constant $C > 0$ depending only on $(a, K, M, L, \eta)$.
  - `Papers.arxiv_2607_29498.erratum_lem_ig1_omitted_constant_counterexample` (`Papers/arxiv_2607_29498/ErrataCounterexamples.lean`) exhibits a concrete three-parameter beta normal (TPBN) prior ($a = 1/2$, $b = 100000$) with inverse-gamma error variance $\mathrm{InvGamma}(2, 1)$ ($\eta = 1/4$) at $X = 0$ and $\tau = 3/4 \in (0, 1)$ for which $\mathbb{E}[1 - \kappa \mid X = 0] > \tau^{2\eta} \exp(0)$, showing that $C = 1$ does not hold in general.

### 3. Threshold Scaling, Reversed Power Inequality, Signal Amplitude Bound, and Moment Constant in Theorem 2.1

- **Source location**: `main.tex` lines 122–135 (Theorem 2.1, Eq. (4)), lines 373–378 (Eq. (17)), and lines 416–435.
- **Discrepancies**:
  1. **Reversed power inequality (`main.tex` lines 125 & 378)**: Setting $\tau_n = (q_n/n)^{1+\epsilon_n} \log(n/q_n)$ with $0 < \eta < \min(a, 1/2)$, line 378 uses $\tau_n^{2\eta} \le \tau_n$. Because $0 < 2\eta < 1$ and $\tau_n \in (0, 1)$, the strict inequality goes in the opposite direction: $\tau_n < \tau_n^{2\eta}$ (`erratum_thm_exp1_reversed_power_counterexample`). Scaling the exponent by $(2\eta)^{-1}$ as $\tau_n = (q_n/n)^{(1+\epsilon_n)/(2\eta)} \log(n/q_n)$ (matching `main.tex` line 178) restores $\tau_n^{2\eta} \le (q_n/n)\log(n/q_n)$ for all $a > 0$ and all sequences $\epsilon_n \ge 0$ with $\epsilon_n \to 0$.
  2. **Cutoff scaling and amplitude bound (`main.tex` lines 416–435)**: Line 416 sets $b_n = \frac{(1+\rho)4a}{u^{1/2}(1-\delta)^{1/2}} [\log(n/q_n)]^{1/2}$. Because Lemma 4.2 provides exponential decay $\exp(-s |X_i|)$ in $|X_i|$ (rather than Gaussian decay in $X_i^2$), the product $\tau_n^{-2a} b_n^2 \exp(-s b_n)$ requires $b_n \asymp \log(n/q_n)$ rather than $[\log(n/q_n)]^{1/2}$ when the signal amplitudes $|\theta_{0i}|$ are unrestricted, giving $b_n^2 \asymp [\log(n/q_n)]^2$. When the signal amplitudes are uniformly bounded ($\max_{1 \le i \le n} |\theta_{0i}| \le \theta_{\max}$, as assumed in Theorem 2.2 at line 146), the uniform risk bound $\mathbb{E}_i[(\hat{\theta}_i - \theta_{0i})^2] \le 4\sigma_{0i}^2 + 2\theta_{0i}^2 = O(1)$ directly yields the $O(q_n \log(n/q_n))$ minimax risk rate.
  3. **Intermediate moment identity in Eq. (17) (`main.tex` lines 373–376)**: For $X_i \sim N(0, \sigma_{0i}^2)$, symmetry gives $\mathbb{E}_{0i}[X_i^2 \exp(X_i)] = \mathbb{E}_{0i}[X_i^2 \exp(-X_i)] = (\sigma_{0i}^2 + \sigma_{0i}^4)\exp(\sigma_{0i}^2/2)$, so their sum equals $2(\sigma_{0i}^2 + \sigma_{0i}^4)\exp(\sigma_{0i}^2/2)$ rather than $(\sigma_{0i}^2 + \sigma_{0i}^4)[\exp(\sigma_{0i}^2/2) + \exp(-\sigma_{0i}^2/2)]$. This minor factor-of-2/sign slip does not affect the $O(1)$ bound under $\max_{1 \le i \le n} \sigma_{0i}^2 = O(1)$, and `Papers.arxiv_2607_29498.integral_sq_mul_exp_abs_gaussianReal_le` proves the exact upper bound $2(\sigma_{0i}^2 + \sigma_{0i}^4)\exp(\sigma_{0i}^2/2)$.
- **Formalization**:
  - `Papers.arxiv_2607_29498.thm_exp1` and `thm_exp1_sSup` (`Papers/arxiv_2607_29498/ExponentialTheorems.lean`) establish the $O(q_n (\log(n/q_n))^2)$ minimax risk rate over the full unrestricted nearly-black class $L_0(q_n)$.
  - `Papers.arxiv_2607_29498.thm_exp1_of_bounded` and `thm_exp1_of_bounded_sSup` (`Papers/arxiv_2607_29498/ExponentialTheorems.lean`) establish the exact $O(q_n \log(n/q_n))$ minimax risk rate (Eq. (4)) under bounded signal amplitudes $\max_{1 \le i \le n} |\theta_{0i}| \le \theta_{\max}$.
  - `Papers.arxiv_2607_29498.erratum_thm_exp1_reversed_power_counterexample` (`Papers/arxiv_2607_29498/ErrataCounterexamples.lean`) verifies $\tau < \tau^{2\eta}$ for all $\tau \in (0, 1)$ and $\eta \in (0, 1/2)$.

### 4. Tail Moment Decay under Unbounded Signal Amplitudes in Theorem 3.1

- **Source location**: `main.tex` line 708 (proof of Theorem 3.1, Eq. (45)).
- **Note**: In the proof of Theorem 3.1 under the inverse-gamma prior on $\sigma_i^2$, line 708 bounds the nonzero-coordinate tail expectation $\mathbb{E}_{\theta_{0i}, \sigma_{0i}^2}[|X_i|^{2a - 2\alpha + 2} \mathbf{1}_{\{|X_i| > b_n\}}]$ by $O(b_n^{2(a - \alpha + 1)} \exp(-b_n^2 / (2\sigma_{\max}^2)))$ uniformly over all $\theta_{0i} \neq 0$. When $|\theta_{0i}| \ge b_n$ (for example $\theta_{0i} = b_n$), the Gaussian distribution $N(b_n, 1)$ places constant mass $c_0 = \mathcal{N}(0, 1)((0, 1)) > 0$ on $(b_n, b_n + 1)$, so the tail expectation decays only algebraically as $\Theta(b_n^{2(a - \alpha + 1)})$ rather than exponentially. Under the bounded-amplitude hypothesis $\max_{1 \le i \le n} |\theta_{0i}| \le \theta_{\max}$ (matching Theorem 3.2 at line 200), eventually $b_n \ge 2\theta_{\max}$, so $|X_i - \theta_{0i}| \ge |X_i|/2 > b_n/2$ on $\{|X_i| > b_n\}$ and the sub-Gaussian tail decay holds uniformly.
- **Formalization & counterexample**:
  - `Papers.arxiv_2607_29498.thm_ig1` (`Papers/arxiv_2607_29498/InverseGammaTheorems.lean`) proves the exact $O(q_n \log(n/q_n))$ minimax risk rate under bounded signal amplitudes $\max_{1 \le i \le n} |\theta_{0i}| \le \Theta_{\max}$.
  - `Papers.arxiv_2607_29498.erratum_thm_ig1_tail_moment_counterexample` (`Papers/arxiv_2607_29498/ErrataCounterexamples.lean`) proves that at $a = 1/2$, $\alpha = 2$, $\theta_0 = b \ge 1$, and $\sigma_0^2 = 1$, $\int_{\{|x| > b\}} |x|^{2a - 2\alpha + 2}\, d\mathcal{N}(b, 1)(x) \ge (c_0/2) b^{-1}$ with $c_0 = \mathcal{N}(0, 1)((0, 1)) > 0$.

## Source & Attribution

- **Title**: *Asymptotic Minimax Estimation under Global--Local Priors*
- **Author(s)**: Rhitankar Bandyopadhyay, Malay Ghosh
- **Copyright**: Copyright © 2026 Rhitankar Bandyopadhyay, Malay Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.29498 (`arXiv:2607.29498v1`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Scope

The paper studies simultaneous estimation of normal means $\theta = (\theta_1, \dots, \theta_n)$ in the 3-stage hierarchical global--local shrinkage model with unknown coordinate-specific error variances $\sigma_i^2$:
1. $X_i \mid \theta_i, \sigma_i^2 \stackrel{\mathrm{ind}}{\sim} N(\theta_i, \sigma_i^2)$,
2. $\theta_i \mid \sigma_i^2, \lambda_i^2, \tau^2 \stackrel{\mathrm{ind}}{\sim} N(0, \sigma_i^2 \lambda_i^2 \tau^2)$,
3. $\lambda_i^2 \stackrel{\mathrm{iid}}{\sim} \Pi(\lambda_i^2) = K (\lambda_i^2)^{-a-1} L(\lambda_i^2)$ with $a > 0$ and $L$ slowly varying, nondecreasing, and bounded ($0 < L(u) \le M$),
4. $\sigma_i^2$ assigned either an exponential prior $\mathrm{Exp}(1/2)$ (Sections 2 and 4) or an inverse-gamma prior $\mathrm{InvGamma}(\alpha, \beta)$ with $a + 1 < \alpha < a + 2$ (Sections 3 and 5).

Under squared error loss, the Bayes estimator takes the shrinkage form $\hat{\theta}_i = \mathbb{E}[1 - \kappa_i \mid X_i] X_i$ where $\kappa_i = (1 + \lambda_i^2 \tau^2)^{-1}$. Over the nearly-black $\ell_0$ sparsity class $L_0(q_n) = \{\theta_0 \in \mathbb{R}^n : \sum_{i=1}^n \mathbf{1}_{\{\theta_{0i} \neq 0\}} \le q_n\}$ with $0 < q_n < n$ and $q_n = o(n)$:

- **Exponential error-variance prior (`expMeasure (1 / 2)`)**:
  - Marginalizes $\sigma_i^2$ in closed form via the inverse Gaussian density and proves posterior tail bounds on $1 - \kappa_i$ and $\kappa_i$ (`lem_exp1`, `lem_exp2`, `lem_exp3`).
  - Proves the asymptotic minimax squared-error risk bound $O(q_n \log(n/q_n))$ under bounded signal amplitudes $\max_{1 \le i \le n} |\theta_{0i}| \le \theta_{\max}$ (`thm_exp1_of_bounded`, `thm_exp1_of_bounded_sSup`), alongside the $O(q_n (\log(n/q_n))^2)$ rate for arbitrary unbounded signals in $L_0(q_n)$ (`thm_exp1`, `thm_exp1_sSup`), as well as frequentist tail-probability concentration at rate $M_n q_n \log(n/q_n)$ for $M_n \to \infty$ (`thm_exp2`).
- **Inverse-gamma error-variance prior (`inverseGammaMeasure α β`)**:
  - Marginalizes $\sigma_i^2$ in closed form and proves posterior tail bounds on $1 - \kappa_i$ and $\kappa_i$ (`lem_ig1`, `lem_ig2`, `lem_ig3`).
  - Proves the asymptotic minimax squared-error risk bound $O(q_n \log(n/q_n))$ when $a + 1 < \alpha < a + 2$ and $\max_{1 \le i \le n} \sigma_{0i}^2 \le \sigma_{\max}^2 < \beta/\alpha$ (`thm_ig1`), and frequentist tail-probability concentration at rate $M_n q_n \log(n/q_n)$ for $M_n \to \infty$ (`thm_ig2`).

Explicit regularity hypotheses required for convergence of improper integrals and asymptotic rates—such as $0 < q_n < n$, $\epsilon_n \ge 0$ with $\epsilon_n \to 0$ and $(2\eta)^{-1}$-scaled global shrinkage exponents, $\sigma_{0i}^2 \le \sigma_{\max}^2 < \beta / \alpha$ (stated in the proof of Theorem 3.1, `main.tex` line 639), bounded signal amplitudes $\max_{1 \le i \le n} |\theta_{0i}| \le \Theta_{\max}$, and the multiplicative constant $C > 0$ in Lemma 5.1 (`main.tex` line 517)—are made explicit in the formal theorem statements and documented in `## Formalization Notes`.

## Module Map

| Module | Source Reference (`main.tex`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2607_29498.Defs` | Sec. 2 (iii), Eq. (1)–(2), Sec. 4–5 | `localScalePDFReal`, `localScaleMeasure`, `IsGlobalLocalScalePrior`, `tpbnSlowlyVarying`, `horseshoeSlowlyVarying`, `shrinkageKappa`, `setIntegral_one_add_mul_sq_ge`, `setIntegral_mul_one_add_mul_sq_le` |
| `Papers.arxiv_2607_29498.Model` | Sec. 2 (i)–(ii), Eq. (2) | `thetaPriorKernel`, `globalLocalParamPrior`, `globalLocalObsKernel`, `globalLocalPartitionZ`, `globalLocalPosterior`, `globalLocalPosterior_ae_eq_posterior`, `globalLocalBayesEstimator`, `globalLocalBayesEstimator_eq_mul_shrinkage` |
| `Papers.arxiv_2607_29498.Risk` | Eq. (3), Sec. 4–5 risk bounds | `globalLocalBayesEstimator_sq_error_le`, `integral_sub_globalLocalBayesEstimator_sq`, `nearlyBlackSet`, `coordFrequentistRisk`, `totalFrequentistRisk`, `jointGaussianDataLaw`, `coordFrequentistRisk_le_sqrt_bound` |
| `Papers.arxiv_2607_29498.ExponentialLemmas` | Sec. 4, Lemmas 4.1–4.3 | `integral_expMeasure_gaussianPDFReal`, `integral_shrinkage_globalLocalPosterior_exp`, `lem_exp1`, `lem_exp2`, `lem_exp3` |
| `Papers.arxiv_2607_29498.ExponentialTheorems` | Sec. 2 & 4, Theorems 2.1–2.2 | `integral_sq_mul_exp_abs_gaussianReal_le`, `null_coordFrequentistRisk_exp_le`, `nonzero_coordFrequentistRisk_exp_le`, `thm_exp1`, `thm_exp1_of_bounded`, `thm_exp2`, `exponential_theorems_hypotheses_nonvacuous` |
| `Papers.arxiv_2607_29498.InverseGammaLemmas` | Sec. 5, Lemmas 5.1–5.3 | `integral_gaussianPDFReal_inverseGammaMeasure`, `integral_fst_globalLocalPosterior_inverseGamma`, `lem_ig1`, `lem_ig2`, `lem_ig3` |
| `Papers.arxiv_2607_29498.InverseGammaTheorems` | Sec. 3 & 5, Theorems 3.1–3.2 | `integral_sq_mul_exp_gaussianReal_le`, `setIntegral_abs_rpow_gaussianReal_le`, `thm_ig1`, `thm_ig2`, `inverse_gamma_theorems_hypotheses_nonvacuous` |
| `Papers.arxiv_2607_29498.ErrataCounterexamples` | Formalization notes & counterexamples | `erratum_omitted_posterior_variance_counterexample`, `erratum_lem_ig1_omitted_constant_counterexample`, `erratum_thm_exp1_reversed_power_counterexample`, `erratum_thm_ig1_tail_moment_counterexample` |
