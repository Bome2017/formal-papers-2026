# Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis

Lean 4 formalization of Hassan Tavakoli, Thinh Nguyen, and Bella Bose, *"Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis"* (`arXiv:2608.17305v1`), in `Papers/arxiv_2608_17305/`.

## Source & Attribution

- **Title**: *Chi-Squared Geometry for Robust Finite-Blocklength Information and Dispersion Analysis*
- **Author(s)**: Hassan Tavakoli, Thinh Nguyen, Bella Bose
- **Copyright**: Copyright © 2026 Hassan Tavakoli, Thinh Nguyen, Bella Bose (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17305 (`arXiv:2608.17305v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- All definitions, propositions, lemmas, theorems, corollaries, remarks, examples, and numerical benchmarks from `CameraReadyJG.tex` (`arXiv:2608.17305v1`) are formalized in namespace `Papers.arxiv_2608_17305` and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- For Proposition 4, under a fixed full-support input distribution $\boldsymbol{\pi}$, sending $\min_i t_{ij} \to 0^+$ yields a limiting ratio strictly below $1$ even in the binary case (`binaryColTightnessLimit_lt_one`, equal to $\ln 2 \neq 1$ at uniform input $q = 1/2$ in `binaryColTightnessLimit_half_ne_one`). Taking the iterated binary limit ($t_1 \to 0^+$ followed by $q \to 0^+$, `tendsto_binaryColTightnessLimit_nhdsGT_zero`) yields $1$, and varying $(p, W)$ jointly establishes unconditional supremum tightness $\sup_{p, W} \mathrm{JG}_y / (V_y / s_y) = 1$ for all finite alphabets $|X| \ge 2$, $|Y| \ge 2$ (`exists_colJensenGap_div_chiSq_gt`).
- Statement discrepancies identified in Proposition 4 and Theorem 4 are repaired in the formalized theorems and accompanied by compiling counterexamples documented under `## Formalization Notes` below.

## Module Map

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_17305.Setup` | Sections II, II.A | Column statistics ($s_y, V_y$), centered deviations $\delta_{x,y}$ and moments $m_{k,y}$, concentration parameter $\eta$, information density, posterior PMF, column KL means $\mu_y$, conditional variances $\sigma_y^2$, dispersion $V(X; Y)$, Jensen gaps $\mathrm{JG}_y$, total variation $\mathrm{TV}_y$, $\chi^2(X; Y)$, Jensen-gap decomposition (Proposition 1), Pinsker lower bound (Proposition 2). |
| `Papers.arxiv_2608_17305.Curvature` | Section III.A | Curvature ratio $R(t, s)$ of $\varphi(t) = t \ln t$ (Lemma 1), $\chi^2$ upper bound $I(X; Y) \le \chi^2(X; Y)$ and equality characterization (Proposition 3), log-free sandwiching (Corollary 1), fixed-weight binary counterexample, iterated binary limit, and general-alphabet supremum tightness (Proposition 4). |
| `Papers.arxiv_2608_17305.RatioExpansion` | Section III.B | Aggregate skewness $A_3(W, p)$, third-order ratio expansion $I / \chi^2 = \frac{1}{2} - \frac{1}{6} A_3 + \varepsilon$ with explicit remainder bounds (Theorem 1), vanishing skewness on BSC (Remark 2), $\mathrm{BSC}(0.45)$ and Z-channel $Z(0.30)$ examples (Example 1). |
| `Papers.arxiv_2608_17305.Dispersion` | Sections III.C, IV.A | Law-of-total-variance decomposition $V(X; Y) = \sum_y s_y \sigma_y^2 + \sum_y s_y (\mu_y - I)^2$ (Theorem 3), derivative-bound variance comparison (Lemma 2), Popoviciu's inequality on finite PMFs, two-sided dispersion equivalence $c_-(\eta)\,\chi^2 \le V \le c_+(\eta)\,\chi^2 + \eta^4 / 4$ (Theorem 2). |
| `Papers.arxiv_2608_17305.BinaryChannels` | Section IV.B | Two-point binary-input formulas, within-column dispersion characterization of $\mathrm{BSC}(p)$ (Corollary 2), between-column dispersion characterization of $\mathrm{BEC}(\varepsilon)$ (Corollary 3), and BSC/BEC structural duality (Remark 3). |
| `Papers.arxiv_2608_17305.AsymmetricChannel` | Section IV.C | $\mathrm{BAC}(p, b)$ closed-form $s_0, s_1, I, \chi^2, \mu_0, \mu_1, \sigma_0^2, \sigma_1^2, W(p, b), B(p, b)$, phase boundary $\mathcal{C}$ (Theorem 4, Remark 4), and compiling discrepancy counterexamples. |
| `Papers.arxiv_2608_17305.RobustCoding` | Section V | Uncertainty class $\mathcal{T}(\eta)$, certified log-free intervals $[I_L, I_U]$ and $[V_L, V_U]$ (Proposition 5), certified design rate $R_{\mathrm{cert}}(n, \varepsilon)$ (Definition 8), finite-blocklength achievability (Corollary 4), certification-gap bounds (Proposition 6), and the Table I $4 \times 3$ benchmark channel. |

## Formalization Notes

All references below are to the compiled source `CameraReadyJG.tex` (`arXiv:2608.17305v1`).

### 1. Swapped Output Marginal Labels in Theorem 4 (`\label{thm:bac}`, `CameraReadyJG.tex:697-700`)

- **Source statement**: For the binary asymmetric channel $T = \begin{bmatrix} 1 - p & p \\ b & 1 - b \end{bmatrix}$ with uniform input $\boldsymbol{\pi} = (1/2, 1/2)$, Theorem 4 defines $\bar{p} = (1 - p + b)/2$ and $\bar{b} = (p + 1 - b)/2 = 1 - \bar{p}$, and then writes $s_0 = \bar{b}$, $s_1 = \bar{p}$.
- **Mathematical discrepancy**: Column $0$ ($y = 0$) has transition entries $t_{00} = 1 - p$ and $t_{10} = b$, so under uniform input its output marginal is $s_0 = \frac{1}{2}(1 - p) + \frac{1}{2}b = \frac{1 - p + b}{2}$ (which equals $\bar{p}$ in the paper's notation, not $\bar{b}$), while column $1$ ($y = 1$) has output marginal $s_1 = \frac{p + 1 - b}{2}$. Indeed, the proof of Theorem 4 (`CameraReadyJG.tex:767`) uses $2 s_0 = 1 - p + b$ when computing $\sigma_0^2$.
- **Compiling counterexample & repair**:
  - Counterexample: `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false_ne_swapped` (`Papers/arxiv_2608_17305/AsymmetricChannel.lean`) proves that at $(p, b) = (1/5, 2/5) \in (0, 1)^2$, the output marginal at $y = 0$ is $s_0 = 3/5 \neq (p + 1 - b)/2 = 2/5$.
  - Repair: Formalized with the exact output marginals $s_0 = (1 - p + b)/2$ and $s_1 = (p + 1 - b)/2$ in `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_false` and `Papers.arxiv_2608_17305.toReal_channelOutputPMF_uniformFintype_binaryAsymmetricChannel_true` (`Papers/arxiv_2608_17305/AsymmetricChannel.lean`).

### 2. Unnormalized Denominator in Column-Mean Formulas of Theorem 4 (`\label{thm:bac}`, `CameraReadyJG.tex:715-720`)

- **Source statement**: Theorem 4 displays the column conditional means $\mu_0$ and $\mu_1$ of $\mathrm{BAC}(p, b)$ under uniform input as
  $$\mu_0 = \frac{(1 - p)\ln\frac{1 - p}{\bar{b}} + b\ln\frac{b}{\bar{b}}}{1}, \qquad \mu_1 = \frac{p\ln\frac{p}{\bar{p}} + (1 - b)\ln\frac{1 - b}{\bar{p}}}{1}.$$
- **Mathematical discrepancy**: Under uniform input $\pi_0 = \pi_1 = 1/2$, the posterior weights for column $0$ are $r_{00} = \frac{1 - p}{2 s_0} = \frac{1 - p}{1 - p + b}$ and $r_{10} = \frac{b}{2 s_0} = \frac{b}{1 - p + b}$. Dividing by $1$ instead of $2 s_0 = 1 - p + b$ yields $2\,\mathrm{JG}_0 = 2 s_0 \mu_0$ rather than $\mu_0$ (and likewise $2\,\mathrm{JG}_1 = 2 s_1 \mu_1$ rather than $\mu_1$).
- **Compiling counterexample & repair**:
  - Counterexample: `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryAsymmetricChannel_ne_unnormalized` (`Papers/arxiv_2608_17305/AsymmetricChannel.lean`) proves that at $(p, b) = (1/5, 2/5) \in (0, 1)^2$ with $s_0 = (1 - p + b)/2 = 3/5$,
    $$\mu_0 \neq \frac{(1 - p)\ln((1 - p)/s_0) + b\ln(b/s_0)}{1}.$$
  - Repair: `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryAsymmetricChannel_false` and `Papers.arxiv_2608_17305.colMean_uniformFintype_binaryAsymmetricChannel_true` establish the normalized formulas with denominators $1 - p + b$ and $p + 1 - b$.

### 3. Identification of $(p, b) = (0, \varepsilon)$ with the BEC and $W \equiv 0$ in Theorem 4 (`\label{thm:bac}`, `CameraReadyJG.tex:748-749`)

- **Source statement**: The final sentence of Theorem 4 states: *"the BEC corresponds to $p = 0, b = \varepsilon$ (or $p = \varepsilon, b = 0$), where $W \equiv 0$."*
- **Mathematical discrepancy**: A binary asymmetric channel $\mathrm{BAC}(p, b)$ has a $2 \times 2$ transition matrix (two output symbols), whereas $\mathrm{BEC}(\varepsilon)$ has three output symbols $\{0, 1, e\}$ ($2 \times 3$ transition matrix). Setting $(p, b) = (0, \varepsilon)$ produces the $2 \times 2$ Z-channel $Z(\varepsilon) = \begin{bmatrix} 1 & 0 \\ \varepsilon & 1 - \varepsilon \end{bmatrix}$. Moreover, for $\varepsilon \in (0, 1)$, while column $1$ is noiseless ($\sigma_1^2 = 0$), column $0$ has transition entries $1$ and $\varepsilon$, giving $\sigma_0^2 = \frac{\varepsilon}{(1 + \varepsilon)^2}(\ln \varepsilon)^2 > 0$ and within-column dispersion
  $$W(0, \varepsilon) = \frac{\varepsilon}{2(1 + \varepsilon)}(\ln \varepsilon)^2 > 0.$$
- **Compiling counterexample & repair**:
  - Counterexample: `Papers.arxiv_2608_17305.bacWithinDispersion_zero_half_ne_zero` (`Papers/arxiv_2608_17305/AsymmetricChannel.lean`) proves $W(0, 1/2) \neq 0$ (and `Papers.arxiv_2608_17305.bacWithinDispersion_zero_left_pos` proves $0 < W(0, b)$ for all $b \in (0, 1)$).
  - Repair: `Papers.arxiv_2608_17305.binaryAsymmetricChannel_zero_left_eq_zChannel` identifies $\mathrm{BAC}(0, q)$ with `zChannel q`, and `Papers.arxiv_2608_17305.bacWithinDispersion_zero_left` / `Papers.arxiv_2608_17305.bacWithinDispersion_zero_right` give the exact axis formulas for $W(0, b)$ and $W(p, 0)$.

### 4. Fixed-Weight Limit in Proposition 4 (`\label{prop:ub_tight}`, `CameraReadyJG.tex:398-403`)

- **Source statement**: Proposition 4 states: *"For any column $j$ with $V_j > 0$, we conjecture $\mathrm{JG}_j / (V_j / s_j) \to 1$ as $\min_i t_{ij} \to 0$; this is open in general and verified only in the binary case."*
- **Mathematical discrepancy**: Under a fixed full-support input distribution $\boldsymbol{\pi}$, even for a binary column with weights $(q, 1 - q)$ ($q \in (0, 1)$) and transition probabilities $(t_1, t_2)$ ($t_2 > 0$), taking $t_1 \to 0^+$ yields $-\frac{1 - q}{q}\ln(1 - q) < 1$ (equal to $\ln 2 \approx 0.6931 \neq 1$ at uniform input $q = 1/2$). Convergence to $1$ requires additionally sending the input weight $q$ of the vanishing entry to $0^+$, under which tightness ($\sup_{p, W} \mathrm{JG}_y / (V_y / s_y) = 1$) holds unconditionally for all finite alphabets $|X| \ge 2$, $|Y| \ge 2$.
- **Compiling counterexample & repair**:
  - Counterexample: `Papers.arxiv_2608_17305.binaryColTightnessLimit_lt_one` and `Papers.arxiv_2608_17305.binaryColTightnessLimit_half_ne_one` (`Papers/arxiv_2608_17305/Curvature.lean`), together with `Papers.arxiv_2608_17305.tendsto_binaryColJensenGapRatio_nhds_zero`, `Papers.arxiv_2608_17305.binaryColTightnessLimit_half`, `Papers.arxiv_2608_17305.tendsto_colJensenGap_div_chiSq_fixed_bool`, and `Papers.arxiv_2608_17305.tendsto_colJensenGap_div_chiSq_uniformFintype_bool`.
  - Repair: `Papers.arxiv_2608_17305.tendsto_binaryColTightnessLimit_nhdsGT_zero` establishes the iterated binary limit ($t_1 \to 0^+$ followed by $q \to 0^+$), and `Papers.arxiv_2608_17305.exists_colJensenGap_div_chiSq_gt` proves unconditional supremum tightness for every finite alphabet pair $|X| \ge 2$, $|Y| \ge 2$.

### 5. Additional Precision & Boundary Notes

- **Boundary zero transitions in Proposition 3 (`\label{thm:ub}`, `CameraReadyJG.tex:377-379`)**: Lemma 1 establishes $R(t, s) < 1 / s$ for $t > 0, t \neq s$; at $t = 0$, $R(0, s) = 1 / s$ holds with equality. In Proposition 3 (`Papers.arxiv_2608_17305.natMutualInfo_eq_chiSqMutualInfo_iff`), when $T_j$ is not a.s. constant equal to $s_j > 0$, $\mathbb{E}_{\boldsymbol{\pi}}[T_j] = s_j$ guarantees at least one full-support input $x'$ with $W(y_j \mid x') > s_j > 0$, where strict inequality $R(W(y_j \mid x'), s_j) < 1 / s_j$ holds.
- **Numerical rounding in Example 1 (`\label{ex:ratios}`, `CameraReadyJG.tex:486`)**: For $\mathrm{BSC}(0.45)$ ($\eta = 0.10$), $\eta / 6 + \eta^2 / (12(1 - \eta)^3) = 779 / 43740 \approx 0.01781$ (truncated to three decimal places as $0.017$ in the text); `Papers.arxiv_2608_17305.ratioExpansionBound_binarySymmetricChannel_nine_twentieths_le` states the exact rational bound `779 / 43740`.
