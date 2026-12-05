# Formalization of *A new categorical correlation measure* (`arXiv:2610.34932v1`)

- **Title**: *A new categorical correlation measure*
- **Authors**: Saparya Suresh, Sudheesh K. Kattumannil, Sujit Ghosh
- **Source Version**: `arXiv:2610.34932v1` (`stat.ME`, `math.ST`, `stat.TH`, October 2026)
- **Original Language**: English
- **Axiom Footprint**: All formalized results and counterexamples are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This directory formalizes the mathematical definitions, population properties, $U$-statistic estimation theory, jackknife empirical likelihood (JEL) confidence interval asymptotics, and independence testing results from Sections 2–5 and the Appendix of Suresh, Kattumannil, and Ghosh (`arXiv:2610.34932v1`) inside `namespace Papers.arxiv_2610_34932`.

All valid definitions, upstream lemmas, propositions, theorems, and adjusted formulations are formalized and verified. Three literal claims in the source preprint are refuted under their stated hypotheses using explicit finite and atomless continuous (`NullSingletonClass`) counterexamples (see `## Refuted Key Results` below and `## Formalization Notes`), with strictly dependent literal claims omitted and their adjusted formulations proved in full. Additional algebraic and hypothesis formalization notes (`b = 0` in Proposition 1(2), the factor `9` vs. `4` in the proof of Lemma 3, the degree-$4$ variance kernel `h*` / $\widehat{D}$ / $\widehat{\mathrm{CMCor}}$, and the `b < \infty` hypothesis typo in Theorem 2) are documented with counterexamples and repairs in `## Formalization Notes`. Sections 6–8 (`main.tex:570–1106`) consist of Monte Carlo simulations in R, empirical analyses of the Iris and ADNI datasets, and concluding discussion without mathematical proofs, and are outside the formal proof scope (empirical Section 6 Type I error / power calibrations using the unshifted Theorem 3 critical values for the plug-in test statistic $n\widehat{\mathrm{CM}}$ rely on literal Corollary 1).

## Formalization Notes

### Formalization notes for `arXiv:2610.34932v1`

This note documents mathematical discrepancies identified during the Lean 4 formalization of:

> Saparya Suresh, Sudheesh K. Kattumannil, and Sujit Ghosh,
> *A new categorical correlation measure*, `arXiv:2610.34932v1`.

All counterexamples and amended theorems cited below are formalized in `namespace Papers.arxiv_2610_34932` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Multivariate `Lemma 2` & Section 2.2 Remark — Coordinate-wise vs. Joint Independence (`main.tex:175–180`, `main.tex:228–266`, `main.tex:301`)

- **Source claim (`arXiv:2610.34932v1`)**: `Lemma 2` (`main.tex:175–180`) asserts for a $p$-dimensional random vector $\mathbf{X} = (X_1, \dots, X_p)^\top$ and categorical variable $Y \in \{1, \dots, R\}$ with $p_k > 0$ that $\mathrm{CM}(\mathbf{X}, Y) = 0 \iff \mathbf{X} \perp Y$, and `main.tex:301` asserts the same equivalence for multivariate $\mathrm{CMCor}(\mathbf{X}, Y)$. In the proof (`main.tex:248–260`), $\mathrm{CM} = 0$ is translated into equality of expected pairwise $L_1$ distances $\mathbb{E}(\|\mathbf{X}_1 - \mathbf{X}_2\|_1 \mid Y_1 = Y_2 = k) = \mathbb{E}(\|\mathbf{X}_1 - \mathbf{X}_2\|_1)$ for all $k$, and attributed to an $L_1$-energy metric.
- **Note**: By additivity of the $\ell_1$ norm (`cmMultivariate_eq_sum_coord`), $\mathrm{CM}(\mathbf{X}, Y) = \sum_{j=1}^p \mathrm{CM}(X_j, Y)$ with each $\mathrm{CM}(X_j, Y) \ge 0$. Thus $\mathrm{CM}(\mathbf{X}, Y) = 0$ characterizes **coordinate-wise** independence ($\forall j,\, X_j \perp Y$), which is strictly weaker than joint independence $\mathbf{X} \perp Y$ whenever $p \ge 2$ (and similarly the expected-distance equality at `main.tex:250` lacks the cross-term $-\mathbb{E}\|\mathbf{X}_1 - \mathbf{X}_2'\|_1$ of the true energy distance).
- **Formalized disproofs**:
  - `Papers.arxiv_2610_34932.exists_cmMultivariate_eq_zero_and_not_indepFun`: discrete $6$-atom joint law on $\mathbb{R}^2 \times \mathrm{Fin}\,2$ with $p_0 = p_1 = 1/2 > 0$, integrable coordinates, $\mathrm{CM} = 0$, $X_1 \perp Y$, $X_2 \perp Y$, yet $(X_1, X_2) \not\perp Y$.
  - `Papers.arxiv_2610_34932.exists_nullSingleton_cmMultivariate_eq_zero_and_not_indepFun`: atomless continuous witness (`NullSingletonClass` on both the joint $X$-marginal and each coordinate marginal).
- **Repairs**: `Papers.arxiv_2610_34932.cmMultivariateRV_eq_zero_iff_forall_coord_indepFun` proves $\mathrm{CMCor}(\mathbf{X}, Y) = 0 \iff \forall j,\, X_j \perp Y$, and `Papers.arxiv_2610_34932.cmMultivariateRV_eq_zero_iff_indepFun_fin_one` establishes joint independence for $p = 1$.

---

### 2. Proposition 1(2) — Degenerate Scale $b = 0$ in Affine Invariance (`main.tex:290`)

- **Source claim (`arXiv:2610.34932v1`)**: Proposition 1(2) (`main.tex:290`) states $\mathrm{CMCor}(a + b X, Y) = \mathrm{CMCor}(X, Y)$ for scalar $a, b \in \mathbb{R}$, without excluding $b = 0$.
- **Note**: At $b = 0$, $a + 0 \cdot X$ is deterministically constant, so $\mathrm{Var}(|(a + 0\cdot X_1) - (a + 0\cdot X_2)|) = 0$ and $\mathrm{CMCor}(a, Y) = 0$, differing from $\mathrm{CMCor}(X, Y)$ whenever $X$ and $Y$ are dependent.
- **Formalized disproofs**:
  - `Papers.arxiv_2610_34932.exists_cmCorUnivariateRV_affine_invariant_false_at_zero` (univariate, atomless continuous $X$-marginal).
  - `Papers.arxiv_2610_34932.exists_cmCorMultivariateRV_affine_invariant_false_at_zero` (multivariate $p = 1$, atomless continuous $X$-marginal).
- **Repairs**: `Papers.arxiv_2610_34932.cmCorUnivariateRV_affine_invariant` and `Papers.arxiv_2610_34932.cmCorMultivariateRV_affine_invariant` prove exact invariance under $b \ne 0$.

---

### 3. Lemma 3 Proof — $U$-Statistic Hájek Variance Factor (`main.tex:348`, `main.tex:351`)

- **Source claim (`arXiv:2610.34932v1`)**: Inside the proof of Lemma 3 (`main.tex:348, 351`), the diagonal entries of $\Sigma$ are written with factor $9$: $\sigma_{11} = 9\,\mathrm{Var}(\mathbb{E}[h \mid X_1, Y_1])$ and $\sigma_{kk} = 9\,\mathrm{Var}(\mathbb{E}[h_k \mid X_1, Y_1])$.
- **Note**: The $U$-statistics $\widehat{U}$ and $\widehat{U}_k$ have kernel degree $r = 2$, so the Hájek projection factor is $r^2 = 4$, not $9$. Note that the Lemma 3 statement itself (`main.tex:337–342`) specifies $\Sigma = (\sigma_{ij})$ abstractly without the inaccurate factor $9$.
- **Formalization**: Formalized with the exact factor $4$ in `Papers.arxiv_2610_34932.uStatVecCovMatrix_def` and `Papers.arxiv_2610_34932.tendstoInDistribution_uStatVec`.

---

### 4. Theorem 1 — Plug-In Asymptotic Variance vs. Oracle Variance (`main.tex:374–386`)

- **Source claim (`arXiv:2610.34932v1`)**: Theorem 1 (`main.tex:375`) states that $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM}) \xrightarrow{d} \mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$ where $\mathbf{a} = (1, -p_1^{-1}, \dots, -p_R^{-1})^\top$, arguing via Slutsky's theorem (`main.tex:383`) that replacing $p_k$ by $\widehat{p}_k$ does not change the $\sqrt{n}$-scaled limiting variance.
- **Note**: Because $\sqrt{n}(\widehat{p}_k - p_k) = O_p(1)$ with $\widehat{U}_k \xrightarrow{p} U_k$, the plug-in difference expands at first order as
  $$\sqrt{n}(\widehat{\mathrm{CM}} - \widehat{\mathrm{CM}}^*) = \sum_{k=1}^R \frac{U_k}{p_k^2} \sqrt{n}(\widehat{p}_k - p_k) + o_p(1),$$
  which does not vanish unless $U_k / p_k^2$ is constant across all categories $k$. Applying the $(2R + 1)$-dimensional delta method to $(\widehat{U}, \widehat{U}_1, \dots, \widehat{U}_R, \widehat{p}_1, \dots, \widehat{p}_R)$ yields true asymptotic variance $\sigma_{\mathrm{plug}}^2 = \mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g}$ (`cmDeltaGrad`, `cmFullCovMatrix`), which generally differs from $\sigma_{\mathrm{orac}}^2 = \mathbf{a}^\top \Sigma \mathbf{a}$.
- **Formalized disproofs**:
  - `Papers.arxiv_2610_34932.not_tendstoInDistribution_cmHat_oracleVar_of_var_ne`: general proof that whenever $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} \ne \mathbf{a}^\top \Sigma \mathbf{a}$, $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM})$ cannot converge in distribution to $\mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$.
  - `Papers.arxiv_2610_34932.exists_cmDeltaGrad_variance_ne_oracle_variance` and `Papers.arxiv_2610_34932.exists_not_tendstoInDistribution_cmHat_oracleVar`: three-point witness with $p_0 = p_1 = 1/2$, $X \in L^2(\mu)$, where $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} = 0 \ne 1/4 = \mathbf{a}^\top \Sigma \mathbf{a}$ and $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM}) \not\xrightarrow{d} \mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$.
  - `Papers.arxiv_2610_34932.exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance` and `Papers.arxiv_2610_34932.exists_nullSingleton_not_tendstoInDistribution_cmHat_oracleVar`: atomless continuous uniform-mixture witness (`NullSingletonClass`, $Y \sim \mathrm{Bernoulli}(1/2)$, $X \mid (Y=0) \sim \mathrm{Uniform}(0,1)$, $X \mid (Y=1) \sim \mathrm{Uniform}(2,5)$) where $\mathbf{g}^\top \Sigma_{\mathrm{full}} \mathbf{g} = \mathbf{a}^\top \Sigma \mathbf{a} - 1/9 < \mathbf{a}^\top \Sigma \mathbf{a}$ and $\sqrt{n}(\widehat{\mathrm{CM}} - \mathrm{CM}) \not\xrightarrow{d} \mathcal{N}(0, \mathbf{a}^\top \Sigma \mathbf{a})$.
- **Repairs**:
  - General plug-in delta-method CLT: `Papers.arxiv_2610_34932.tendstoInDistribution_cmHat_deltaMethod`.
  - Exact oracle-variance agreement under constant within-category dispersion ($\exists c,\, \forall k,\, U_k = c p_k^2$) or independence ($X \perp Y$): `Papers.arxiv_2610_34932.tendstoInDistribution_cmHat_of_const_within_disp` and `Papers.arxiv_2610_34932.tendstoInDistribution_cmHat_of_indepFun`.
  - Oracle estimator $\widehat{\mathrm{CM}}^*$ CLT with variance $\mathbf{a}^\top \Sigma \mathbf{a}$: `Papers.arxiv_2610_34932.tendstoInDistribution_cmHatOracle`.

---

### 5. Section 3 — Degree-$4$ Variance Kernel `h*` and Estimators $\widehat{D}$, $\widehat{\mathrm{CMCor}}$ (`main.tex:389–406`)

- **Source claim (`arXiv:2610.34932v1`)**: `main.tex:395–396` defines the asymmetric degree-$4$ kernel
  $$h^*(X_1, X_2, X_3, X_4) = 8 \max(X_1, X_2) X_3 + (X_1 - X_2)^2 - 4 \max(X_1, X_2)\max(X_3, X_4) - 4 X_1 X_2 \mathbf{1}\{X_1 < X_2\}$$
  (rendered with typo `X_25` in the TeX source) to estimate $\mathrm{Var}(|X_1 - X_2|)$ via its symmetrized $U$-statistic $\widehat{D}$ (`main.tex:400`) and normalize $\widehat{\mathrm{CMCor}} = \widehat{\mathrm{CM}} / \sqrt{\widehat{D}(R - 1)}$ (`main.tex:405`).
- **Note**: Expanding $(\mathbb{E}|X_1 - X_2|)^2$ via $|x_1 - x_2| = 2\max(x_1, x_2) - x_1 - x_2$ gives a final term of $-4 X_3 X_4$ rather than $-4 X_1 X_2 \mathbf{1}\{X_1 < X_2\}$ (whose expectation is $-2\,\mathbb{E}[X_1 X_2] = -2(\mathbb{E}X)^2$ for continuous laws, omitting $-2(\mathbb{E}X)^2$ and depending on $X_1 < X_2$ ties for discrete laws). Thus literal $h^*$ (`varAbsDiffAsymKernel`), $\widehat{D}$ (`dHat`), and $\widehat{\mathrm{CMCor}}$ (`cmCorHat`) are biased and inconsistent.
- **Formalized disproofs**:
  - `Papers.arxiv_2610_34932.exists_nullSingleton_dHat_biased_and_inconsistent`: atomless $\mathrm{Uniform}(0, 1)$ witness where $\mathrm{Var}(|X_1 - X_2|) = 1/18$, yet $\mathbb{E}[\widehat{D}] = 5/9$ for all $n \ge 4$ and $\widehat{D}$ fails consistency.
  - `Papers.arxiv_2610_34932.exists_discrete_dHat_biased_and_inconsistent`: two-point witness $\frac{1}{2}(\delta_1 + \delta_2)$ where $\mathrm{Var}(|X_1 - X_2|) = 1/4$, yet $\mathbb{E}[\widehat{D}] = 29/4$ for all $n \ge 4$.
- **Repairs**: `varAbsDiffAsymKernelCorrected`, `varAbsDiffSymKernelCorrected`, `dHatCorrected`, and `cmCorHatCorrected` replace $-4 X_1 X_2 \mathbf{1}\{X_1 < X_2\}$ with $-4 X_3 X_4$, proving finite-sample unbiasedness (`integral_dHatCorrected_eq_variance` for $4 \le n$) and weak consistency (`tendsto_measureReal_abs_dHatCorrected_sub_ge`, `tendsto_measureReal_abs_cmCorHatCorrected_sub_ge`).

---

### 6. Section 4 (`Theorem 2`) — Fixed-$\widehat{p}$ Proof Step, Pseudo-Value Sum Identity, and `b < \infty` Typo (`main.tex:454–502`)

First, **Theorem 2 itself holds unconditionally** for the delete-one plug-in JEL Wilks statistic $-2 \log R(\mathrm{CM})$ (`jelWilksStat`) under $X \in L^2(\mu)$, $p_k > 0$, and $\sigma_{\mathrm{plug}}^2 > 0$: proved in `Papers.arxiv_2610_34932.tendstoInDistribution_jelWilksStat`. However, the source proof and statement contain three discrepancies:

1. **Plug-in pseudo-value sum identity (`main.tex:468–480`)**: When $\widehat{p}_k^{-i}$ is recomputed on each delete-one sample (`jelPseudoValue`), $\sum_{i=1}^n \widehat{V}_i(\theta) = n S_n(\theta)$ does not hold identically; instead, $\bar{V} - S_n = O_p(n^{-1})$ (`tendsto_measureReal_abs_sqrt_mul_empLikMean_jelPseudoValue_sub_jelEstEq_ge`).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2610_34932.exists_sum_jelPseudoValue_ne_mul_jelEstEq` exhibits an explicit sample of size $4$ where all full-sample and delete-one $\widehat{p}_k$ are positive yet $\sum_{i=1}^4 \widehat{V}_i(\theta) \ne 4 S_4(\theta)$ for all $\theta$.
2. **Fixed-$\widehat{p}$ JEL proof step (`main.tex:469`, `main.tex:481–501`)**: Holding $\widehat{p}_k$ fixed inside $S_{n-1}^i$ (`jelPseudoValueFixedProbs`, `jelWilksStatFixedProbs`) satisfies the exact linear sum identity (`sum_jelPseudoValueFixedProbs_eq_mul_jelEstEq`), but its quadratic denominator converges to $\sigma_{\mathrm{orac}}^2$ rather than $\sigma_{\mathrm{plug}}^2$, yielding the scaled limit
   $$-2 \log R^{\mathrm{fix}}(\mathrm{CM}) \xrightarrow{d} \frac{\sigma_{\mathrm{plug}}^2}{\sigma_{\mathrm{orac}}^2}\,\chi^2_1$$
   (`tendstoInDistribution_jelWilksStatFixedProbs_scaled`).
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_2610_34932.not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne`, `exists_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`, and `exists_nullSingleton_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`.
3. **Statement typo (`main.tex:456`)**: Theorem 2 literally writes $g(x, y) = b < \infty$ (reading $g(x, y)$ as a constant) instead of $\mathbb{E}[g(X_1, Y_1)^2] < \infty$ (implied by $X \in L^2(\mu)$ and $p_k > 0$).

---

### 7. Corollary 1 (Section 5) — Unshifted Centered Limit Claim for Plug-In $n\widehat{\mathrm{CM}}$ (`main.tex:558–562`)

- **Source claim (`arXiv:2610.34932v1`)**: Immediately after Theorem 3 establishes $n \widehat{\mathrm{CM}}^* \xrightarrow{d} \sum_{m=1}^\infty \sum_{k=1}^R \lambda_m \eta_k (Z_{mk}^2 - 1)$ (`tendstoInDistribution_cmTestStatOracle`), Corollary 1 (`main.tex:558–562`) applies Slutsky's theorem to $\widehat{p}_k \xrightarrow{p} p_k$ and claims that the plug-in test statistic $n \widehat{\mathrm{CM}}$ (`cmTestStat`) has the same mean-zero limiting distribution.
- **Note**: Because $n (\widehat{\mathrm{CM}} - \widehat{\mathrm{CM}}^*) = -\sum_{k=1}^R n \widehat{U}_k (\widehat{p}_k^{-1} - p_k^{-1})$ does not vanish, writing $|x_0 - x_1| = \tilde{h}(x_0, x_1) + \Delta(x_0) + \Delta(x_1) + U$ (with $g_X(x) = \mathbb{E}|x - X|$, $\Delta(x) = g_X(x) - U$, $U = \mathbb{E}|X_1 - X_2|$) yields the exact finite-sample identity (`cmTestStat_doublyCentered_eq`): whenever $n \ge 2$ and all $\widehat{p}_k > 0$,
  $$n \widehat{\mathrm{CM}} = n U_n(\tilde{h} \otimes D_p) + \sum_{k=1}^R (p_k^{-1} - \widehat{p}_k^{-1}) n U_n(\tilde{h} \otimes \mathbf{1}_k^{\otimes 2}) + \frac{2}{n - 1}\sum_{k=1}^R (\widehat{p}_k^{-1} - 1)\sum_{i=1}^n \Delta(X_i)\mathbf{1}\{Y_i = k\} + U \frac{n(R - 1)}{n - 1}.$$
  Under $H_0 : X \perp Y$, the remainder $U$-statistics and $\Delta$ terms converge to $0$ in probability, leaving a deterministic asymptotic shift $U(R - 1) > 0$ plus the doubly centered chi-square series (whose eigenvalues $\tilde{\lambda}_m$ are those of $\tilde{h}$, not $|x_0 - x_1|$).
- **Formalized disproofs**:
  - `Papers.arxiv_2610_34932.not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum`: for any $R \ge 2$, $X \perp Y$, $X \in L^2(\mu)$, $p_k > 0$, $U > 0$, and any $\ell^2$-summable weight family `w : ι → ℝ`, `cmTestStat` does not converge in distribution to `gaussianWeightedChiSqSum w`.
  - `Papers.arxiv_2610_34932.exists_rademacher_cmTestStat_disproof`: discrete Rademacher × $\mathrm{Uniform}(\mathrm{Fin}\,2)$ witness ($U = 1$, $\sum_m \tilde{\lambda}_m^2 = 1$, limit shifted by $+1$).
  - `Papers.arxiv_2610_34932.exists_nullSingleton_cmTestStat_disproof`: atomless continuous $\mathrm{Uniform}(0, 1) \times \mathrm{Uniform}(\mathrm{Fin}\,2)$ witness (`NullSingletonClass`, $U = 1/3$, $\sum_m \tilde{\lambda}_m^2 > 0$, limit shifted by $+1/3$).
- **Formalization**: `Papers.arxiv_2610_34932.tendstoInDistribution_cmTestStat_of_indepFun` establishes the exact repaired limit distribution $U(R - 1) + \sum_{m,k} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$ under $H_0 : X \perp Y$, $X \in L^2(\mu)$, and $p_k > 0$.

## Source & Attribution

- **Title**: *A new categorical correlation measure*
- **Author(s)**: Saparya Suresh, Sudheesh K. Kattumannil, Sujit Ghosh
- **Copyright**: Copyright © 2026 Saparya Suresh, Sudheesh K. Kattumannil, Sujit Ghosh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.34932 (`arXiv:2610.34932v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Multivariate `Lemma 2` joint-independence sufficiency for $p \ge 2$ (`Lemma 2`, `main.tex:175–180`, `main.tex:228–266`, and Section 2.2 remark `main.tex:301`, `arXiv:2610.34932v1`)**: Refuted under standard Lean axioms by `Papers.arxiv_2610_34932.exists_cmMultivariate_eq_zero_and_not_indepFun` (finite $6$-atom distribution on $\mathbb{R}^2 \times \mathrm{Fin}\,2$) and `Papers.arxiv_2610_34932.exists_nullSingleton_cmMultivariate_eq_zero_and_not_indepFun` (atomless continuous `NullSingletonClass` marginal); see `## Formalization Notes`. Downstream results not formalized (depend on refuted Lemma 2): literal joint-independence sufficiency $\mathrm{CM}(\mathbf{X}, Y) = 0 \implies \mathbf{X} \perp Y$ (`main.tex:179`) and the literal multivariate $\mathrm{CMCor}(\mathbf{X}, Y) = 0 \implies \mathbf{X} \perp Y$ remark (`main.tex:301`) for $p \ge 2$ (repaired via coordinate-wise equivalence `Papers.arxiv_2610_34932.cmMultivariateRV_eq_zero_iff_forall_coord_indepFun` and $p = 1$ equivalence `cmMultivariateRV_eq_zero_iff_indepFun_fin_one`).
- **Literal `Theorem 1` plug-in variance $\mathbf{a}^\top \Sigma \mathbf{a}$ and Section 4 fixed-$\widehat{p}$ JEL proof claim (`Theorem 1`, `main.tex:374–386`, and `Theorem 2` proof, `main.tex:468–502`, `arXiv:2610.34932v1`)**: Refuted under standard Lean axioms by `Papers.arxiv_2610_34932.exists_cmDeltaGrad_variance_ne_oracle_variance`, atomless `Papers.arxiv_2610_34932.exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance`, distributional non-convergence refutations `Papers.arxiv_2610_34932.not_tendstoInDistribution_cmHat_oracleVar_of_var_ne`, `Papers.arxiv_2610_34932.exists_not_tendstoInDistribution_cmHat_oracleVar`, and atomless `Papers.arxiv_2610_34932.exists_nullSingleton_not_tendstoInDistribution_cmHat_oracleVar`, together with `Papers.arxiv_2610_34932.exists_sum_jelPseudoValue_ne_mul_jelEstEq`, `Papers.arxiv_2610_34932.not_tendstoInDistribution_jelWilksStatFixedProbs_of_var_ne`, `Papers.arxiv_2610_34932.exists_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`, and `Papers.arxiv_2610_34932.exists_nullSingleton_not_tendstoInDistribution_jelWilksStatFixedProbs_chiSquared`; see `## Formalization Notes`. Downstream results not formalized (depend on refuted Theorem 1 oracle-variance equality and Section 4 fixed-$\widehat{p}$ proof): literal general equality $\sigma_{\mathrm{plug}}^2 = \mathbf{a}^\top \Sigma \mathbf{a}$ and oracle-variance CLT (`main.tex:375`), the delete-one plug-in pseudo-value linear sum identity (`main.tex:469–480`), and $\chi^2_1$ convergence of the fixed-$\widehat{p}$ JEL variant (`main.tex:469–502`) outside $\sigma_{\mathrm{plug}}^2 = \sigma_{\mathrm{orac}}^2$ (repaired via general delta-method CLT `tendstoInDistribution_cmHat_deltaMethod`, dispersion/independence CLTs `tendstoInDistribution_cmHat_of_const_within_disp` and `tendstoInDistribution_cmHat_of_indepFun`, and the full delete-one plug-in Theorem 2 `tendstoInDistribution_jelWilksStat`).
- **Literal `Corollary 1` unshifted centered weak limit of $n \widehat{\mathrm{CM}}$ (`Corollary 1`, `main.tex:558–562`, `arXiv:2610.34932v1`)**: Refuted under standard Lean axioms by `Papers.arxiv_2610_34932.not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum`, discrete Rademacher witness `Papers.arxiv_2610_34932.exists_rademacher_cmTestStat_disproof`, and atomless continuous `Uniform(0, 1)` witness `Papers.arxiv_2610_34932.exists_nullSingleton_cmTestStat_disproof`; see `## Formalization Notes`. Downstream results not formalized (depend on refuted Corollary 1): literal convergence of $n \widehat{\mathrm{CM}}$ to any mean-zero `gaussianWeightedChiSqSum w` (`main.tex:560–562`) and empirical Section 6 calibrations (`main.tex:585–871`) using unshifted Theorem 3 critical values for $n \widehat{\mathrm{CM}}$ (repaired in `Papers.arxiv_2610_34932.tendstoInDistribution_cmTestStat_of_indepFun`, establishing the shifted limit $U(R - 1) + \sum_{m=0}^\infty \sum_{k=0}^{R-1} \tilde{\lambda}_m \eta_k (Z_{mk}^2 - 1)$ with doubly centered kernel $\tilde{h}$).

## Additional Repairs

- **Proposition 1(2) at $b = 0$ (`main.tex:290`)**: Counterexamples `exists_cmCorUnivariateRV_affine_invariant_false_at_zero` and `exists_cmCorMultivariateRV_affine_invariant_false_at_zero`; repaired under $b \ne 0$ in `cmCorUnivariateRV_affine_invariant` and `cmCorMultivariateRV_affine_invariant`.
- **Lemma 3 proof factor (`main.tex:348, 351`)**: Corrected degree-$2$ Hájek variance factor from $9$ to $4$ in `uStatVecCovMatrix_def` and `tendstoInDistribution_uStatVec`.
- **Degree-$4$ variance kernel `h*` / $\widehat{D}$ / $\widehat{\mathrm{CMCor}}$ (`main.tex:389–406`)**: Counterexamples `exists_nullSingleton_dHat_biased_and_inconsistent` and `exists_discrete_dHat_biased_and_inconsistent`; repaired via `varAbsDiffAsymKernelCorrected`, `dHatCorrected`, and `cmCorHatCorrected` (`integral_dHatCorrected_eq_variance`, `tendsto_measureReal_abs_dHatCorrected_sub_ge`, `tendsto_measureReal_abs_cmCorHatCorrected_sub_ge`).
- **Theorem 2 statement typo (`main.tex:456`)**: `b < \infty` hypothesis corrected to square integrability $X \in L^2(\mu)$ and $p_k > 0$ in `tendstoInDistribution_jelWilksStat`.

## Module Map (`Papers/arxiv_2610_34932/`)

| Module | Contents & Paper Correspondence |
|:--- |:--- |
| `Defs.lean` | Core population measures (`cmUnivariate`, `cmMultivariate`, `cmCorUnivariate`, `cmCorMultivariate`), estimators (`uHat`, `uSubHat`, `pHat`, `cmHatOracle`, `cmHat`, `dHat`, `cmCorHat`), JEL functionals, and test statistics (Sections 2–5). |
| `PopulationProperties.lean` | Appendix Lemma (`integral_catWeight_eq_zero`, `variance_catWeight_eq_sub_one`) and Lemma 1 (`cmUnivariate_nonneg`, `cmUnivariate_eq_zero_iff_cond_eq`, `cmUnivariateRV_eq_zero_iff_indepFun`). |
| `MultivariateProperties.lean` | Lemma 2 coordinate decomposition (`cmMultivariate_eq_sum_coord`, `cmMultivariateRV_eq_zero_iff_forall_coord_indepFun`), $p = 1$ equivalence, and $p = 2$ discrete & `NullSingletonClass` counterexamples. |
| `CorrelationMeasure.lean` | Remark 1 Gini mean difference bridge (`giniMeanDiff_map_fst_eq`), Proposition 1 (`cmCorUnivariateRV_*`, `cmCorMultivariateRV_*`), and $b = 0$ counterexamples. |
| `Consistency.lean` | Kernel symmetry, $L^2$ regularity, expectations, and weak consistency of $\widehat{U}$, $\widehat{U}_k$, $\widehat{p}_k$, $\widehat{\mathrm{CM}}^*$, and $\widehat{\mathrm{CM}}$ (Section 3). |
| `AsymptoticNormality.lean` | Lemma 3 multivariate CLT (`tendstoInDistribution_uStatVec`), oracle CLT (`tendstoInDistribution_cmHatOracle`), dispersion/independence CLTs, and $(2R+1)$-D delta-method CLT (`tendstoInDistribution_cmHat_deltaMethod`). |
| `AsymptoticNormalityDiscrepancy.lean` | Three-point and atomless uniform-mixture variance discrepancy and distributional counterexamples to literal Theorem 1 (`exists_cmDeltaGrad_variance_ne_oracle_variance`, `exists_nullSingleton_cmDeltaGrad_variance_lt_oracle_variance`, `not_tendstoInDistribution_cmHat_oracleVar_of_var_ne`, `exists_*_not_tendstoInDistribution_cmHat_oracleVar`). |
| `CorrelationEstimation.lean` | Continuous and discrete counterexamples to literal `varAbsDiffAsymKernel` / `dHat`, plus repaired `dHatCorrected` / `cmCorHatCorrected`, unbiasedness, and weak consistency. |
| `JackknifeEL.lean` | Oracle and fixed-$\widehat{p}$ pseudo-value sum identities, sample-size-$4$ plug-in sum counterexample, influence-score variance identities, oracle Wilks theorem (`tendstoInDistribution_jelWilksStatOracle`), and EL remainder tools. |
| `JackknifeELPlugIn.lean` | Main Theorem 2: $\chi^2_1$ Wilks limit for the delete-one plug-in JEL statistic (`tendstoInDistribution_jelWilksStat`) via linearized pseudo-values and $O_p(n^{-1})$ mean control. |
| `JackknifeELFixedProbs.lean` | Scaled limit $(\sigma_{\mathrm{plug}}^2 / \sigma_{\mathrm{orac}}^2)\chi^2_1$ for fixed-$\widehat{p}$ JEL (`tendstoInDistribution_jelWilksStatFixedProbs_scaled`) and counterexamples to $\chi^2_1$ convergence. |
| `IndependenceTest.lean` | Product factorization (`cmKernelOracle_eq_mul`), order-1 degeneracy (`uStatProj1_cmKernelOracle_eq_zero_of_indepFun`), Helmert spectral decomposition (`catWeight_spectral_decomposition`), and plug-in discrepancy identity. |
| `IndependenceTestLimit.lean` | Theorem 3 (`tendstoInDistribution_cmTestStatOracle`), Section 5 multivariate test limit (`tendstoInDistribution_cmMultivariateTestStatOracle`), and atomless continuous witnesses. |
| `PlugInTestDecomposition.lean` | Doubly centered kernel `centeredAbsDiffKernel`, $L^2$ degeneracy of `centeredSubKernel`, and exact finite-sample algebraic identity `cmTestStat_doublyCentered_eq`. |
| `PlugInTestDiscrepancy.lean` | Amended Corollary 1 (`tendstoInDistribution_cmTestStat_of_indepFun`), general refutation (`not_tendstoInDistribution_cmTestStat_gaussianWeightedChiSqSum`), and discrete Rademacher / atomless `Uniform(0, 1)` witnesses. |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib/Probability/FunctionalLimit/L2Approx.lean`: Billingsley Theorem 3.2 truncation weak convergence and `ProbabilityTheory.gaussianWeightedChiSqSum`.
- `PaperLib/Statistics/Asymptotic/DegenerateUStatistic.lean`: Degenerate degree-$2$ $U$-statistic variance bound, separable-free Hilbert–Schmidt expansion, and weighted $\chi^2$ weak limit theorems.
