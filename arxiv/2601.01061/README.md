# A UCB Bandit Algorithm for General ML-Based Estimators

Lean 4 formalization of the mathematical definitions, concentration inequalities, Fenchel–Legendre
duality identities, multi-armed bandit algorithms, and regret bounds from:

* **Authors**: Yajing Liu, Erkao Bao, and Linqi Song
* **Title**: *A UCB Bandit Algorithm for General ML-Based Estimators*
* **arXiv**: [`arXiv:2601.01061v1`](https://arxiv.org/abs/2601.01061)

---

## Scope & Verification Summary

Every mathematical definition, example, identity, concentration inequality, algorithm formulation,
and regret theorem in Sections 2–6 of the compiled LaTeX source
`ml_ucb.tex` (`arXiv:2601.01061v1`) is formalized in
`namespace Papers.arxiv_2601_01061` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

* **Sections 2–6 (Theoretical Framework and Regret Proofs)**: Formalized across four modules under
  `Papers/arxiv_2601_01061/` and exported by `Papers/arxiv_2601_01061.lean`.
* **Section 7 (Experiments)**: Section 7 of `ml_ucb.tex` reports empirical simulation plots using
  SGD on a simulated collaborative filtering dataset and contains no mathematical definitions,
  lemmas, propositions, or theorems.
* **Formalization notes**: Section 3, Equation (1) (`ml_ucb.tex`, lines 209–214) states the two-sided
  sub-Gaussian Hoeffding inequality without the union-bound factor of $2$; both the one-sided and
  repaired two-sided bounds are proved in `ConcentrationCalibration.lean`, together with a
  counterexample (`exists_subgaussian_two_sided_hoeffding_gt_without_two`) documented in
  `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section (`ml_ucb.tex`) | Mathematical Content | Lean 4 Module |
|:--- |:--- |:--- |
| Section 2 (Problem Formulation) & Section 3 (Classical UCB, Eqs. (2)–(4)) | Multi-armed bandit environment, pull counts $T_j(n)$, suboptimality gaps $\Delta_j = \mu_{j_0} - \mu_j$, trajectory and pseudo-regret $R_n$, regret decomposition $R_n = \sum_{\Delta_j > 0} \Delta_j \mathbb{E}[T_j(n)]$, classical UCB and standard-error UCB scores | `Papers/arxiv_2601_01061/BanditAlgorithm.lean` |
| Section 3 (Eq. (1)) | Sub-Gaussian Hoeffding inequality for the sample mean (one-sided, repaired two-sided with factor $2$, and Rademacher counterexample) | `Papers/arxiv_2601_01061/ConcentrationCalibration.lean` |
| Section 4 (Definition 4.1, Example 4.2, Fenchel–Legendre Duality) | Centered CGF $\psi_X(\lambda)$, CGF upper bound (Definition 4.1), Fenchel–Legendre conjugate $\psi^*(\epsilon)$, generalized inverse $(\psi^*)^{-1}$, regular rate functions, Gaussian CGF $\frac{\sigma^2 \lambda^2}{2}$ and dual $\frac{\epsilon^2}{2\sigma^2}$ (Example 4.2) | `Papers/arxiv_2601_01061/CGFDuality.lean` |
| Section 4 (Theorems 4.3 & 4.4, Eqs. (6)–(7)) | I.i.d. sample-mean CGF and Fenchel–Legendre scaling $\psi_{\hat{\mu}_u}^*(\epsilon) = u \psi_X^*(\epsilon)$ (Theorem 4.3), one-sided and two-sided Cramér–Chernoff concentration bounds (Theorem 4.4) | `Papers/arxiv_2601_01061/ConcentrationCalibration.lean` |
| Section 4 (Eq. (8)) & Section 5 (Algorithm 1 / ML-UCB Policy) | ML-UCB exploration buffer $\epsilon_{j, u, t} = (\psi_{j, u}^*)^{-1}(3 \log t)$, ML-UCB score, `IsMLUCBPolicy`, constructive tie-breaking `argmaxArm` and greedy recursion `greedyMLUCBPolicy`, measurability of selection events and pull counts | `Papers/arxiv_2601_01061/BanditAlgorithm.lean` |
| Section 5 (Calibrating Concentration for ML Estimators, unnumbered displays) | Power-law MSE scaling $\text{MSE}(n) = C n^{-s}$ and log-linear form, Chebyshev–Markov MSE concentration, generalized $\psi$-decay condition $\psi_{\hat{E}_{i, u}}^*(\epsilon) \ge u^s \psi_{\hat{E}_{i, 1}}^*(\epsilon)$, Gaussian power-law dual and ML-UCB scores | `Papers/arxiv_2601_01061/ConcentrationCalibration.lean` |
| Section 4 (Theorem 4.5) & Section 6 (Theorem 6.1 and Proof) | Three Conditions Lemma, $t^{-3}$ tail bounds for Conditions (1) and (2), threshold $m_j$ for Condition (3), expected pull-count bound $\mathbb{E}[T_j(n)]$, Theorem 6.1 (`mlUCB_pseudoRegret_le`), Theorem 4.5 (`psiUCB_pseudoRegret_le`), and concrete two-armed Gaussian bandit (`gaussianBandit_mlUCB_pseudoRegret_le`) | `Papers/arxiv_2601_01061/RegretAnalysis.lean` |

---

## Mathematical Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Section 2 & Section 3, unnumbered pseudo-regret definition (`ml_ucb.tex:230–231`) and Section 6 regret decomposition (`ml_ucb.tex:380–388`) | `Papers.arxiv_2601_01061.suboptimalityGap`, `Papers.arxiv_2601_01061.pullCount`, `Papers.arxiv_2601_01061.trajectoryRegret`, `Papers.arxiv_2601_01061.pseudoRegret`, `Papers.arxiv_2601_01061.trajectoryRegret_eq_sum_gap_mul_pullCount`, `Papers.arxiv_2601_01061.pseudoRegret_eq_sum_gap_mul_expected_pullCount` | Finite arm type `[Fintype A] [DecidableEq A]`, probability measure `[IsProbabilityMeasure P]`, optimal arm `hbest : ∀ i : A, μ i ≤ μ j₀`, and measurability of arm-selection events `hmeas`. | Exact equality $R_n = \sum_{j : \Delta_j > 0} \Delta_j \mathbb{E}[T_j(n)]$ matching the source identity. | Canonical `MeasureTheory.Measure`, Bochner integral `∫ ω, ... ∂P`, and finite sums over `Finset.Icc 1 n`. | Verified all binders on `#check @pseudoRegret_eq_sum_gap_mul_expected_pullCount`, zero domain narrowing beyond finite arms and measurable selection events, and non-vacuity via `gaussianBandit_mlUCB_pseudoRegret_le`. | `FAITHFUL` |
| Section 3, Equation (1) (`ml_ucb.tex:209–214`, sub-Gaussian Hoeffding inequality) | `Papers.arxiv_2601_01061.sampleMean`, `Papers.arxiv_2601_01061.hoeffding_sampleMean_ge_le`, `Papers.arxiv_2601_01061.hoeffding_sampleMean_abs_ge_le`, `Papers.arxiv_2601_01061.exists_subgaussian_two_sided_hoeffding_gt_without_two` | Nonempty finite index set `hs : s.Nonempty`, mutual independence `hindep : iIndepFun X μ`, centered sub-Gaussian MGF `hsubG : ∀ i ∈ s, HasSubgaussianMGF (fun ω ↦ X i ω - m) (σ ^ 2) μ`, and deviation `ht : 0 ≤ t`. | One-sided tail $\le \exp(-\lvert s\rvert t^2 / (2\sigma^2))$, repaired two-sided tail $\le 2\exp(-\lvert s\rvert t^2 / (2\sigma^2))$, plus explicit Rademacher counterexample to the un-doubled two-sided inequality. | Canonical `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasSubgaussianMGF`, and `MeasureTheory.Measure.real`. | Verified all binders on `#check @hoeffding_sampleMean_abs_ge_le`, guarded division when $\sigma = 0$, and proved the Rademacher counterexample on `Measure ℝ` in `ConcentrationCalibration.lean`. | `SOURCE_ERRATA_REPAIRED` (with counterexample in `## Formalization Notes`) |
| Section 3, Equations (2)–(4) (`ml_ucb.tex:221–239`, classical UCB and standard-error forms) | `Papers.arxiv_2601_01061.classicalUCBScore`, `Papers.arxiv_2601_01061.classicalUCBStdErrScore`, `Papers.arxiv_2601_01061.classicalUCBScore_eq_stdErrScore` | Empirical mean $\hat{\mu}$, empirical standard deviation $\hat{\sigma}$, pull count $u : \mathbb{N}$, and step $t : \mathbb{N}$ (no extra guard required). | Algebraic equivalence $\hat{\mu} + \sqrt{\frac{6\log t}{u}} \hat{\sigma} = \hat{\mu} + \sqrt{6\log t}\frac{\hat{\sigma}}{\sqrt{u}}$ matching Eqs. (2) and (4). | Canonical `Real.sqrt` and `Real.log`. | Verified exact formula correspondence using `Real.sqrt_div'` with `Nat.cast_nonneg pulls`, requiring no extra hypothesis on `6 * log (t : ℝ)`. | `FAITHFUL` |
| Section 4, Definition 4.1 (`ml_ucb.tex:249–256`, centered CGF and CGF upper bound) & Fenchel–Legendre transform (`ml_ucb.tex:258–263`) | `Papers.arxiv_2601_01061.centeredCGF`, `Papers.arxiv_2601_01061.HasCGFUpperBound`, `Papers.arxiv_2601_01061.fenchelLegendre`, `Papers.arxiv_2601_01061.rateInv`, `Papers.arxiv_2601_01061.IsRegularRateFunction` | Random variable $X : \Omega \to \mathbb{R}$, candidate bound $\psi : \mathbb{R} \to \mathbb{R}$, measure $\mu$, integrability of $\exp(t(X - \mathbb{E}[X]))$ for all $t \in \mathbb{R}$, and pointwise bound $\psi_{X - \mathbb{E}[X]}(t) \le \psi(t)$. | Defines $\psi_X(\lambda) = \log \mathbb{E}[e^{\lambda(X - \mathbb{E}[X])}]$, `HasCGFUpperBound`, conjugate $\psi^*(\epsilon) = \sup_{\lambda \in \mathbb{R}}(\lambda\epsilon - \psi(\lambda))$, and generalized inverse $(\psi^*)^{-1}(y) = \inf\{\epsilon \ge 0 \mid \psi^*(\epsilon) \ge y\}$. | Canonical `ProbabilityTheory.cgf`, `ProbabilityTheory.mgf`, `sSup`, and `sInf`. | Verified `BddAbove` and `BddBelow` guards for `sSup`/`sInf` in `sub_le_fenchelLegendre`, `rateInv_le`, and `IsRegularRateFunction.le_apply_rateInv`. | `FAITHFUL` |
| Section 4, Example 4.2 (`ml_ucb.tex:264–268`, Gaussian CGF and Fenchel–Legendre dual) | `Papers.arxiv_2601_01061.gaussianCGF`, `Papers.arxiv_2601_01061.gaussianDual`, `Papers.arxiv_2601_01061.centeredCGF_of_hasLaw_gaussianReal`, `Papers.arxiv_2601_01061.hasCGFUpperBound_of_hasLaw_gaussianReal`, `Papers.arxiv_2601_01061.fenchelLegendre_gaussianCGF`, `Papers.arxiv_2601_01061.isRegularRateFunction_gaussianDual`, `Papers.arxiv_2601_01061.rateInv_gaussianDual` | Gaussian law `hX : HasLaw X (gaussianReal m v) μ` for `centeredCGF_of_hasLaw_gaussianReal`, and positive scale `hσ : 0 < σ` for `fenchelLegendre_gaussianCGF` and `rateInv_gaussianDual`. | Centered CGF equals $\frac{v t^2}{2}$, Fenchel–Legendre conjugate equals $\frac{\epsilon^2}{2\sigma^2}$, and generalized inverse equals $\sigma\sqrt{2y}$ for $y \ge 0$. | Canonical `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.HasLaw`, and `ProbabilityTheory.cgf_gaussianReal`. | Verified all binders on `#check @fenchelLegendre_gaussianCGF`, `BddAbove` of the quadratic Legendre family, and non-vacuous instantiation on `gaussianReal 0 1`. | `FAITHFUL` |
| Section 4, Theorem 4.3 & Equation (6) (`ml_ucb.tex:270–279`, CGF and Fenchel–Legendre transform of the sample mean) | `Papers.arxiv_2601_01061.centeredCGF_sampleMean`, `Papers.arxiv_2601_01061.fenchelLegendre_sampleMean`, `Papers.arxiv_2601_01061.rateInv_fenchelLegendre_sampleMean` | Finite measure `[IsFiniteMeasure μ]`, nonempty sample set `hs : s.Nonempty`, mutual independence `hindep : iIndepFun X μ`, identical distribution `hident : ∀ i ∈ s, IdentDistrib (X i) (X i₀) μ μ`, and exponential integrability `hint`. | Proves $\psi_{\bar{X}_s}(t) = \lvert s\rvert \psi_{X_{i_0}}(t / \lvert s\rvert)$ and $\psi_{\bar{X}_s}^*(\epsilon) = \lvert s\rvert \psi_{X_{i_0}}^*(\epsilon)$, plus $(\psi_{\bar{X}_s}^*)^{-1}(y) = (\psi_{X_{i_0}}^*)^{-1}(y / \lvert s\rvert)$. | Canonical `ProbabilityTheory.iIndepFun.cgf_sum₀` and `ProbabilityTheory.IdentDistrib`. | Generalizes from $\{1, \dots, u\}$ to arbitrary nonempty `Finset ι`; verified `0 < s.card` division guards. | `GENERALIZES` |
| Section 4, Theorem 4.4 & Equation (7) (`ml_ucb.tex:281–287`, Cramér–Chernoff concentration via Fenchel–Legendre transform) | `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_sub_ge_le`, `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_sub_le_neg_le`, `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_ge_add_le`, `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_le_sub_le`, `Papers.arxiv_2601_01061.HasCGFUpperBound.measureReal_abs_sub_ge_le` | Finite measure `[IsFiniteMeasure μ]`, CGF upper bound `h : HasCGFUpperBound X ψ μ`, and threshold `ht : 0 ≤ t`. | One-sided tail bounds $\mathbb{P}(X - \mathbb{E}[X] \ge t) \le \exp(-\psi^*(t))$ and $\mathbb{P}(X - \mathbb{E}[X] \le -t) \le \exp(-\psi^*(t))$, and two-sided bound $\mathbb{P}(\lvert X - \mathbb{E}[X]\rvert \ge t) \le 2\exp(-\psi^*(t))$. | Canonical `ProbabilityTheory.measure_ge_le_exp_cgf` and `MeasureTheory.Measure.real`. | Verified optimization over all $\lambda \ge 0$ using `BddAbove` and monotonicity of `Real.exp`; zero callback assumptions. | `FAITHFUL` |
| Section 4, Equation (8) & Theorem 4.5 (`ml_ucb.tex:288–297`, $\psi$-UCB policy and regret bound) | `Papers.arxiv_2601_01061.mlUCBBuffer`, `Papers.arxiv_2601_01061.mlUCBScore`, `Papers.arxiv_2601_01061.IsMLUCBPolicy`, `Papers.arxiv_2601_01061.psiUCB_pseudoRegret_le`, `Papers.arxiv_2601_01061.psiUCB_pseudoRegret_le_add_five_mul` | Finite arm type `[Fintype A] [DecidableEq A]`, `[IsProbabilityMeasure P]`, horizon `hn : 1 ≤ n`, optimal arm `hbest`, $\psi$-UCB policy `hpol` with perspective-scaled CGF bounds $u \psi_1(\lambda/u)$, unbiased estimators `hmean`, CGF upper bounds `hcgf`, regular rate functions `hreg₀`, `hreg₁`, and positive dual at half-gaps `hψ₁`. | Proves $R_n \le \sum_{\Delta_j > 0} \frac{3\Delta_j \log n}{\psi_1^*(\Delta_j / 2)} + \sum_{\Delta_j > 0} \Delta_j (1 + 2\sum_{t=1}^n t^{-2}) \le \sum_{\Delta_j > 0} \frac{3\Delta_j \log n}{\psi_1^*(\Delta_j / 2)} + 5\sum_{\Delta_j > 0} \Delta_j$. | Deduced directly as the $s = 1$ specialization of Theorem 6.1 (`mlUCB_pseudoRegret_le`) via `fenchelLegendre_perspective`. | Verified all binders on `#check @psiUCB_pseudoRegret_le`, handling the initial $u = 0$ prior buffer explicitly via `ψ₀`. | `FAITHFUL` |
| Section 5, unnumbered displays (`ml_ucb.tex:300–363`, power-law MSE, Chebyshev–Markov bound, generalized $\psi$-decay, and Gaussian ML-UCB score) | `Papers.arxiv_2601_01061.powerLawMSE`, `Papers.arxiv_2601_01061.log_powerLawMSE`, `Papers.arxiv_2601_01061.measureReal_abs_sub_ge_le_of_mse_le`, `Papers.arxiv_2601_01061.HasGeneralizedPsiDecay`, `Papers.arxiv_2601_01061.hasGeneralizedPsiDecay_sampleMean`, `Papers.arxiv_2601_01061.fenchelLegendre_powerLawGaussianCGF`, `Papers.arxiv_2601_01061.hasGeneralizedPsiDecay_powerLawGaussianCGF`, `Papers.arxiv_2601_01061.mlUCBGaussianScore`, `Papers.arxiv_2601_01061.mlUCBPracticalBonus`, `Papers.arxiv_2601_01061.mlUCBPracticalBonus_strictAnti_in_rate` | Positive coefficient $C > 0$ and sample count $n > 0$ for power-law MSE and Gaussian power-law CGF; square-integrability `Integrable (fun ω ↦ (E ω - m) ^ 2) μ`, MSE bound `hmse`, and $\epsilon > 0$ for Markov's inequality; $u \ge 1$ and $\epsilon \ge 0$ for `HasGeneralizedPsiDecay`. | Proves $\log(C n^{-s}) = \log C - s\log n$, $\mathbb{P}(\lvert \hat{E}_n - m\rvert \ge \epsilon) \le C n^{-s} / \epsilon^2$, $\psi_{i, n}^*(\epsilon) = \frac{n^s \epsilon^2}{2 C}$, `HasGeneralizedPsiDecay` for sample means ($s = 1$) and power-law Gaussian estimators ($s > 0$), and strict monotonicity of the bonus in $s$. | Canonical `MeasureTheory.Integrable`, `MeasureTheory.mul_meas_ge_le_integral_of_nonneg`, and `Real.rpow`. | Verified all positivity and integrability guards and exact match with the Section 5 unnumbered displays. | `FAITHFUL` |
| Section 6, Theorem 6.1 and full proof (`ml_ucb.tex:365–438`) | `Papers.arxiv_2601_01061.ucb_lt_best_of_three_conditions`, `Papers.arxiv_2601_01061.not_selected_of_three_conditions`, `Papers.arxiv_2601_01061.condition_one_fail_prob_le_inv_cube`, `Papers.arxiv_2601_01061.condition_two_fail_prob_le_inv_cube`, `Papers.arxiv_2601_01061.mlUCBThreshold`, `Papers.arxiv_2601_01061.mlUCBBuffer_le_half_gap`, `Papers.arxiv_2601_01061.mlUCBBuffer_lt_half_gap`, `Papers.arxiv_2601_01061.expected_pullCount_le_mlUCBThreshold`, `Papers.arxiv_2601_01061.mlUCB_pseudoRegret_le`, `Papers.arxiv_2601_01061.mlUCB_pseudoRegret_le_add_five_mul`, `Papers.arxiv_2601_01061.gaussianBandit_mlUCB_pseudoRegret_le` | Finite arm type `[Fintype A] [DecidableEq A]`, `[IsProbabilityMeasure P]`, rate `hs : 0 < s`, horizon `hn : 1 ≤ n`, optimal arm `hbest`, ML-UCB policy `hpol`, measurable selection events `hmeas`, unbiased estimators `hmean`, CGF upper bounds `hcgf`, regular rate functions `hreg`, generalized $\psi$-decay `hdecay`, and positive dual at half-gaps `hψ`. | Proves every intermediate step of Section 6 and the headline regret bound $R_n \le \sum_{\Delta_j > 0} \Delta_j \left(\frac{3\log n}{\psi_{j, 1}^*(\Delta_j / 2)}\right)^{1/s} + \sum_{\Delta_j > 0} \Delta_j (1 + 2\sum_{t=1}^n t^{-2}) \le \sum_{\Delta_j > 0} \Delta_j \left(\frac{3\log n}{\psi_{j, 1}^*(\Delta_j / 2)}\right)^{1/s} + 5\sum_{\Delta_j > 0} \Delta_j$. | Canonical `MeasureTheory.Measure`, `ProbabilityTheory.gaussianReal`, `greedyMLUCBPolicy`, `HasCGFUpperBound`, and `HasGeneralizedPsiDecay`. | Verified all binders on `#check @mlUCB_pseudoRegret_le`, zero smuggled hypotheses, and complete joint satisfiability on a two-armed Gaussian bandit in `gaussianBandit_mlUCB_pseudoRegret_le`. | `FAITHFUL` |

---

## Formalization Notes

The notes below record a mathematical discrepancy identified in the compiled LaTeX source
`ml_ucb.tex` of Yajing Liu, Erkao Bao, and Linqi Song,
*"A UCB Bandit Algorithm for General ML-Based Estimators"* (`arXiv:2601.01061v1`), together with
its Lean 4 counterexample and amended statement.

---

### 1. Missing Factor of $2$ in the Two-Sided Sub-Gaussian Hoeffding Inequality (Section 3, Eq. (1))

#### Source Location

* **File**: `ml_ucb.tex`, Section 3 (*"Concentration Inequality and
  UCB"*), Equation (1), lines 209–214 (`arXiv:2601.01061v1`).
* **Source Statement**: For independent sub-Gaussian random variables $X_1, \dots, X_n$ with mean
  $\mu$ and parameter $\sigma^2$, Equation (1) writes:
  $$\mathbb{P}\left(\left|\frac{1}{n}\sum_{i=1}^n X_i - \mu\right| \ge t\right) \le
  \exp\left(-\frac{n t^2}{2 \sigma^2}\right).$$

#### Note

For independent random variables $X_1, \dots, X_n$ whose centered variables $X_i - \mu$ are
sub-Gaussian with parameter $\sigma^2$, each single-tail deviation satisfies
$$\mathbb{P}\left(\frac{1}{n}\sum_{i=1}^n X_i - \mu \ge t\right) \le
\exp\left(-\frac{n t^2}{2 \sigma^2}\right)
\quad\text{and}\quad
\mathbb{P}\left(\frac{1}{n}\sum_{i=1}^n X_i - \mu \le -t\right) \le
\exp\left(-\frac{n t^2}{2 \sigma^2}\right)$$
for all $t \ge 0$. By the union bound over the upper and lower tails (as stated later in Section 4,
Theorem 4.4, Equation (7), line 284), the two-sided deviation bound carries a leading factor of $2$:
$$\mathbb{P}\left(\left|\frac{1}{n}\sum_{i=1}^n X_i - \mu\right| \ge t\right) \le
2 \exp\left(-\frac{n t^2}{2 \sigma^2}\right).$$

Without the factor of $2$, the displayed two-sided inequality fails for a single ($n = 1$)
symmetric Rademacher random variable $X_1 \in \{-1, 1\}$ with $\mathbb{P}(X_1 = -1) =
\mathbb{P}(X_1 = 1) = 1/2$: here $\mu = \mathbb{E}[X_1] = 0$, $X_1 - \mu$ is sub-Gaussian with
parameter $\sigma^2 = 1$ by Hoeffding's lemma (`ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc`),
and at $t = 1$,
$$\mathbb{P}\left(|X_1 - \mu| \ge 1\right) = 1 > \exp\left(-\frac{1 \cdot 1^2}{2 \cdot 1^2}\right) =
\exp(-1/2).$$

Note that the paper's subsequent UCB calibration and the regret proofs in Section 4 (Theorem 4.5)
and Section 6 (Theorem 6.1) only use the **one-sided** tail bounds
$\mathbb{P}(\hat{E}_{j_0, u} \le \mu_{j_0} - \epsilon) \le \exp(-\psi_{j_0, u}^*(\epsilon))$ and
$\mathbb{P}(\hat{E}_{j, u} \ge \mu_j + \epsilon) \le \exp(-\psi_{j, u}^*(\epsilon))$ (combining the
two one-sided bounds explicitly in Section 6, lines 411–417, to obtain $2 / t^2$), so the omitted
factor of $2$ in the displayed Equation (1) does not affect any downstream theorem in the paper.

#### Formalized Counterexample and Amended Statements

* **Module**: `Papers/arxiv_2601_01061/ConcentrationCalibration.lean`
* **One-sided sub-Gaussian Hoeffding inequality**:
  `Papers.arxiv_2601_01061.hoeffding_sampleMean_ge_le` proves
  $$\mathbb{P}(\bar{X}_s - m \ge t) \le \exp\left(-\frac{|s| t^2}{2 \sigma^2}\right).$$
* **Amended two-sided sub-Gaussian Hoeffding inequality**:
  `Papers.arxiv_2601_01061.hoeffding_sampleMean_abs_ge_le` proves
  $$\mathbb{P}(|\bar{X}_s - m| \ge t) \le 2 \exp\left(-\frac{|s| t^2}{2 \sigma^2}\right).$$
* **Counterexample to the un-doubled two-sided bound**:
  `Papers.arxiv_2601_01061.exists_subgaussian_two_sided_hoeffding_gt_without_two` constructs the
  symmetric Rademacher probability measure $\nu = \frac{1}{2}\delta_{-1} + \frac{1}{2}\delta_1$ on
  $\mathbb{R}$ and proves that $X(x) = x$ satisfies `HasSubgaussianMGF (fun x ↦ x - ν[id]) 1 ν` while
  $$\exp\left(-\frac{1 \cdot 1^2}{2 \cdot 1^2}\right) < \nu.real \{x : \mathbb{R} \mid 1 \le |x - \nu[\mathrm{id}]|\}.$$

## Source & Attribution

* **Title**: *A UCB Bandit Algorithm for General ML-Based Estimators*
* **Authors / Creators**: Yajing Liu, Erkao Bao, and Linqi Song
* **Source**: [`https://arxiv.org/abs/2601.01061`](https://arxiv.org/abs/2601.01061) (`arXiv:2601.01061v1`)
* **Copyright Notice**: Copyright © 2026 Yajing Liu, Erkao Bao, and Linqi Song (retained under the
  source license).
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/)
  (full legal code: [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Disclaimer of Warranties**: Pursuant to Section 5 of the CC BY 4.0 legal code, the original work
  is provided "as-is" and "as-available", without representations or warranties of any kind.
* **Modification / Adaptation Notice**: The Lean 4 files in `Papers/arxiv_2601_01061/`,
  `Papers/arxiv_2601_01061.lean`, and the accompanying documentation `README.md` are
  an AI-generated formalization adapted from the arXiv preprint `arXiv:2601.01061v1` by translating
  its mathematical definitions, theorems, and proofs into Lean 4.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies permission to
  assert or imply that the original authors or attribution parties endorse this adaptation or its
  use.
