# Norm of the Generalized Hilbert Operator on Weighted Bergman Spaces

Lean 4 formalization of Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, and Mengmeng Zhou, *"Norm of the generalized Hilbert operator on weighted Bergman spaces"*, `arXiv:2609.04833v1` (staged `2026-09-04` source: `GeneralizedhilbertOperators+20260802.tex`).

## Source & Attribution

- **Title**: *Norm of the generalized Hilbert operator on weighted Bergman spaces*
- **Author(s)**: Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, Mengmeng Zhou
- **Copyright**: Copyright © 2026 Dongxing Li, Songxiao Li, Weiye Pan, Hasi Wulan, Mengmeng Zhou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.04833v1 (`arXiv:2609.04833v1`); arXiv math.CV (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers & library prerequisites**: The weighted Bergman spaces `Complex.DiskWeightedBergmanSpace p α`, measures (`weightedDiskAreaMeasure α`, `diskAreaMeasure`), backward shift (`backwardShift`), affine composition operator (`compOp`), Beta bounds, and Forelli–Rudin estimates are imported from `Mathlib`, `TauCeti`, and `PaperLib`:
  - `PaperLib.Analysis.Complex.DiskSpace.WeightedBergman`
  - `PaperLib.Analysis.Complex.DiskSpace.BergmanDensity`
  - `PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanShift` (Lemma 2.9)
  - `PaperLib.Analysis.Complex.DiskSpace.ForelliRudin` (Lemmas 2.3–2.4)
  - `PaperLib.Analysis.Complex.DiskSpace.AffineComposition` (Lemma 2.10)
  - `PaperLib.Analysis.SpecialFunctions.BetaBounds` (Lemmas 2.1–2.2)
- **Compiled numbering & statement discrepancies**: Each theorem environment (`theorem`, `proposition`, `corollary`, `lemma`, `remark`) in `GeneralizedhilbertOperators+20260802.tex` uses an independent `[section]` counter (yielding Lemmas 2.1–2.10, Proposition 2.1; Theorems 3.1–3.4, Corollaries 3.1–3.5, Propositions 3.1–3.2; Theorem 4.1, Corollary 4.1). Verified statement discrepancies in Lemma 2.8, Theorem 3.3(iii), Theorem 3.4, Proposition 3.1, and Proposition 3.2—together with compiling Lean counterexamples and repaired theorems—are documented in [Formalization Notes](#formalization-notes).

## Formalization Notes

- **Theorem 3.2 (proof line 1057)**: The proof takes $1 < \gamma < \min\{\alpha + 2, p\}$ before letting $\gamma \to \alpha + 2$, which is obstructed when $p \le \alpha + 2$. `LowerBound.lean` proves Theorem 3.2 in full stated generality ($-1 < \alpha$, $0 \le b$, $1 < p$, $\alpha + 2 < p(b + 1)$) via the exact involutive Möbius representation $\mathcal{H}_b((1 - z)^{-s}) = (1 - z)^{-s} \int_0^1 u^{b - s}(1 - u z)^{s - 1}\,\mathrm{d}u$ and uniform boundary limits as $s \to \frac{\alpha + 2}{p}^-$.
- **Theorem 4.1(iv) (lines 1539 vs. 1709)**: Line 1539 omits the factor $p$ inside $9[(\lceil b \rceil + 1) - 2\alpha - 2]$ whereas the proof at line 1709 yields $9[(\lceil b \rceil + 1)p - 2\alpha - 2]$. Since $p > 1$ makes the printed denominator smaller and the right-hand side larger, `NegativeWeight.lean` proves both the sharp bound from the proof (`norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp`) and the stated inequality (`norm_genHilbertCLM_le_neg_alpha_sum_add_rem`). (Line 1701 also writes "Lemma 4.1" when invoking Lemma 2.10.)
- **Proposition 3.1 (line 1433)**: When $b = 0$, the upper condition $p < \min\{\frac{3}{b}, \frac{1}{4}(11 + \sqrt{97})\}$ reduces in standard convention ($3/0 = +\infty$) to $p < \frac{1}{4}(11 + \sqrt{97})$; `norm_genHilbertCLM_alpha_one_eq_beta_of_refined` encodes the mathematically intended condition $b < 3 / p$ (which holds automatically for $b = 0$).

Source verified: `GeneralizedhilbertOperators+20260802.tex` (`arXiv:2609.04833v1`, staged `2026-09-04` source).

### 1. Lemma 2.8 (lines 657–666): Exponents in the $\alpha = 0$ Refined Kernel Gap

- **Source statement**: Sets
  $$f_{b,p}(s) = s^{2p - 11} \int_0^s \psi_{b,p,0}(t)\,\mathrm{d}t - s^{2p - 12}(1 - s) \int_0^s \frac{t\,\psi_{b,p,0}(t)}{1 - t}\,\mathrm{d}t - \int_0^1 \psi_{b,p,0}(t)\,\mathrm{d}t$$
  and claims (i) $f_{b,p}(s) \le 0$ on $(0, 1)$ for $p \ge 2 + \sqrt{3}, b \le 2/p$ and (ii) $f_{b,p}(s) \le 0$ on $(0, 1)$ for $p \ge 2 + \sqrt{3}, 2p - 8 \ge 0, b > 2/p$.
- **Discrepancy**: The exponents $2p - 11$ and $2p - 12$ are carried over from $\alpha = 1$ (Lemma 2.7), whereas $\alpha = 0$ corresponds to $2p - 3\alpha - 8 = 2p - 8$ and $2p - 3\alpha - 9 = 2p - 9$ (as reflected by the condition $2p - 8 \ge 0$ in part (ii)). With the printed exponents $2p - 11$ and $2p - 12$, both parts (i) and (ii) fail at $p = 4, s = 1/2$:
  - Case (i) at $b = 0, p = 4, s = 1/2$: $f_{0,4}(1/2) = 7\pi - 16 > 0$.
  - Case (ii) at $b = 1, p = 4, s = 1/2$: $f_{1,4}(1/2) = 8 - \pi/2 > 0$.
- **Formalized counterexamples and repair** ([`KernelLemmas.lean`](Papers/arxiv_2609_04833/KernelLemmas.lean)):
  - `kernelGapZeroRaw_counterexample_i` and `exists_kernelGapZeroRaw_pos_i`
  - `kernelGapZeroRaw_counterexample_ii` and `exists_kernelGapZeroRaw_pos_ii`
  - Repaired function `kernelGapZero` with exponents $2p - 8, 2p - 9$, proving all three parts in `kernelGapZero_nonpos_of_le`, `kernelGapZero_nonpos_of_gt`, and `kernelGapZero_crossing`.

### 2. Theorem 3.4 (lines 1382–1426): Small-Exponent Cutoff Dependence on $b > 0$

- **Source statement & proof**: Claims that for $\alpha \ge 0$ and $0 \le b < (\alpha + 2)/p$, there exists $\beta_\alpha$ depending only on $\alpha$ with $\alpha + 2 < \beta_\alpha \le \alpha + \frac{5}{2}$ such that $\|\mathcal{H}_b\|_{A_\alpha^p \to A_\alpha^p} = B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p})$ for all $\alpha + 2 < p \le \beta_\alpha$. The proof reduces to Eq. (3.38) (Corollary 3.5) and argues via Eq. (3.41) that the right-hand bound $\frac{p(b + 1) - \alpha - 2}{p - \alpha - 2} f_\alpha(p)$ vanishes at $p = \alpha + 2$ since $f_\alpha(\alpha + 2) = 0$.
- **Discrepancy**: Since $f_\alpha(p) = \frac{4}{\alpha + 2}(p - \alpha - 2) + O((p - \alpha - 2)^2)$ as $p \to (\alpha + 2)^+$, the factor $\frac{p(b + 1) - \alpha - 2}{p - \alpha - 2}$ cancels the zero of $f_\alpha(p)$ when $b > 0$, giving
  $$\lim_{p \to (\alpha + 2)^+} \frac{p(b + 1) - \alpha - 2}{p - \alpha - 2} f_\alpha(p) = 4b.$$
  Hence Eq. (3.38) cannot hold near $\alpha + 2$ whenever $4b \ge B(1 + \alpha, 2 + \alpha/2)$ (compatible with $b < (\alpha + 2)/p$ because $B(1 + \alpha, 2 + \alpha/2)/4 \le 1/8 < 1$), and even when $4b < B(1 + \alpha, 2 + \alpha/2)$, any cutoff obtained from Eq. (3.38) depends on both $\alpha$ and $b$. Specifically, for $\alpha = 1, b = 1/2$, and every $p \in (3, 7/2]$, the hypotheses $0 \le b < 3/p$ and $3 < p < p_1$ hold while the left-hand side of Eq. (3.38) exceeds $1 > \frac{4}{35} = B(2, \frac{5}{2})$.
- **Formalized counterexamples and repair** ([`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean)):
  - `eq3_12_counterexample` and `exists_eq3_12_counterexample`
  - Repaired general theorem under $4b < B(1 + \alpha, 2 + \alpha/2)$ with $\beta$ depending on $\alpha$ and $b$: `norm_genHilbertCLM_eq_beta_near_add_two_of_four_mul_lt`
  - Unconditional $b = 0$ theorem with $\beta_\alpha$ depending only on $\alpha$: `norm_genHilbertCLM_zero_eq_beta_near_add_two`

### 3. Theorem 3.3(iii) (lines 1129–1132, 1217–1225) and Proposition 3.1 (lines 1433–1442): Outer-Integral Divergence for $p \le \alpha + 2$ and $p \le (3 + \sqrt{3})/2$

- **Source statements & proof**:
  - **Theorem 3.3(iii)**: Assumes $\frac{\alpha + 2}{b + 1} < p < p_\alpha$, $b < \frac{\alpha + 2}{p}$, and Eq. (3.26); the proof (lines 1218–1224) splits $\int_0^1 h_{b,p,\alpha}(r)\,\mathrm{d}r$ via Fubini's theorem into the outer integral Eq. (3.26) minus $B(1 + \alpha, 2 + \alpha/2) B(\frac{\alpha + 2}{p}, b + 1 - \frac{\alpha + 2}{p})$. When $b > 0$ and $p \le \alpha + 2$ (e.g., $\alpha = 1, b = 1, p = 2$), the outer integrand behaves like $s^{(\alpha + 2)/p + 2p - 2\alpha - 5}$ near $s = 0$ (here $s^{-3/2}$) and fails to be integrable on $(0, 1)$, so $h_{b,p,\alpha}$ is non-integrable and the proof's Fubini subtraction step requires $p > \alpha + 2$ (i.e., `IntegrableOn` of the outer integral).
  - **Proposition 3.1**: Assumes $b \ge 0$ and $\frac{3}{b + 1} < p < \min\{\frac{3}{b}, \frac{1}{4}(11 + \sqrt{97})\}$ and takes the difference of two nonnegative outer integrals on $(0, 1)$:
    $$\int_0^1 \psi_{b,p,1}(s) \int_{s^2}^1 r^{p - 4}(1 - r)\,\mathrm{d}r\,\mathrm{d}s - \int_0^1 \frac{s\,\psi_{b,p,1}(s)}{1 - s} \int_{s^2}^1 r^{p - 9/2}(1 - r)(1 - r^{1/2})\,\mathrm{d}r\,\mathrm{d}s \le \frac{4}{35} B\Big(\frac{3}{p}, 1 + b - \frac{3}{p}\Big).$$
    When $b > 0$ and $\frac{3}{b + 1} < p \le \frac{3 + \sqrt{3}}{2}$ (e.g., $b = 1, p = 2$), **both** positive integrals diverge to $+\infty$ (behaving like $s^{-3/2}$ near $s = 0$), making the printed difference an undefined $+\infty - \infty$ expression.
- **Formalized witnesses and repairs** ([`ExactNorms.lean`](Papers/arxiv_2609_04833/ExactNorms.lean), [`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean), [`RefinedNorms.lean`](Papers/arxiv_2609_04833/RefinedNorms.lean)):
  - `thm_3_4_iii_divergent_witness` and `prop_3_10_divergent_witness` (divergence at $\alpha = 1, b = 1, p = 2$)
  - `integrableOn_prop_3_10_of_gt` (both outer integrals converge whenever $p > \frac{3 + \sqrt{3}}{2}$) and `one_lt_of_integrableOn_prop_3_10`
  - `norm_genHilbertCLM_eq_beta_of_threshold_cases` and `norm_genHilbertCLM_alpha_one_eq_beta_of_refined` include explicit `IntegrableOn` hypotheses on `(0, 1)`.

### 4. Proposition 3.2 (lines 1496–1505): Integrands and Inner Radius in the $\alpha = 0$ Refined Criterion

- **Source statement**: Assumes $1 < p < \infty$, $b \ge 0$, $\frac{2}{b + 1} < p < \min\{\frac{2}{b}, 2 + \sqrt{3}\}$, and states the sufficient condition
  $$\int_0^1 \psi_{b,p,0}(s)\left[\int_{s^2}^1 r^{p - 4}(1 - r)\,\mathrm{d}r\right]\mathrm{d}s - \int_0^1 \frac{s\,\psi_{b,p,0}(s)}{1 - s}\left[\int_{s^2}^1 r^{p - \frac{2}{p}}(1 - r)(1 - r^{1/2})\,\mathrm{d}r\right]\mathrm{d}s \le \frac{1}{2} B\Big(\frac{2}{p}, 1 + b - \frac{2}{p}\Big).$$
- **Discrepancy**: Both inner integrands erroneously retain the $\alpha = 1$ factor $(1 - r)$ (and first-term power $r^{p - 4}$ instead of $r^{p - 3}$ for $\alpha = 0$), and the second inner integrand carries the exponent $r^{p - 2/p}$. At $b = 1, p = 3/2$ (within the stated parameter range $\frac{2}{b + 1} = 1 < \frac{3}{2} < \min\{2, 2 + \sqrt{3}\}$), the first outer integrand behaves like $s^{-8/3}$ near $s = 0$ and diverges to $+\infty$, whereas the second outer integral converges to a strictly positive finite value—leaving the printed difference $+\infty - \text{finite}$ undefined. Moreover, even on genuine convergent pairs such as $b = 0, p = 3$ (tested on the normalized monomial $f(z) = z^6$), the printed slice bound fails for $s = 1/2$.
- **Formalized witnesses and horocycle-radius repair** ([`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean), [`RefinedNorms.lean`](Papers/arxiv_2609_04833/RefinedNorms.lean)):
  - `prop_3_11_divergent_first_integral` (divergence of the first integral and positive convergence of the second at $b = 1, p = 3/2$) and `prop_3_11_convergent_slice_counterexample` (failure of the printed slice bound at $b = 0, p = 3, s = 1/2$ on $z^6$)
  - Sharp $\alpha = 0$ horocycle-radius slice estimate (`weightedBergmanNorm_rpow_genHilbertSliceCLM_zero_le_radial_sharp`), horocycle radial gap `radSliceGap` and quadratic criterion `radSliceQuad`, repaired callback-free exact-norm theorems `norm_genHilbertCLM_alpha_zero_eq_beta_of_lt_two_add_sqrt_two` and `norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg`, and unconditional sub-threshold norm evaluation `norm_genHilbertCLM_zero_seven_halves_eq_beta` at $b = 0, p = 7/2 < 2 + \sqrt{3}$.

## Section-to-Module Mapping

| Source section / result | Source reference (lines) | Lean module & main declaration(s) |
| :--- | :--- | :--- |
| §2.1–2.3 Integral & Taylor series of $\mathcal{H}_b$ | `L261–366`, Eqs. (3.1), (3.4), (3.5) (`L781–810`) | [`Operator.lean`](Papers/arxiv_2609_04833/Operator.lean): `weightedBergmanNorm`, `opNorm_eq_sSup_weightedBergmanNorm`, `genHilbertCoeff`, `genHilbertIntegral`, `genHilbertSliceMap`, `genHilbertSliceWeight`, `genHilbertIntegral_eq_integral_genHilbertSliceOp` |
| §2.2 Lemmas 2.1–2.2 (Beta identities & bounds) | Lemmas 2.1–2.2 (`L295–321`) | `PaperLib.Analysis.SpecialFunctions.BetaBounds` (`beta_add_sub_eq_mul_div`, `beta_bounds_of_le_one`, `beta_bounds_of_one_lt`) |
| §2.2–2.3 Lemmas 2.3–2.4 (Forelli–Rudin & sup bound) | Lemmas 2.3–2.4 (`L324–376`) | `PaperLib.Analysis.Complex.DiskSpace.ForelliRudin` (`integral_weightedDiskAreaMeasure_norm_sub_conj_mul_rpow`, `exists_integral_circleSupNorm_rpow_mul_one_sub_rpow_le`) |
| §2.3 Proposition 2.1 (Boundedness iff $\alpha + 2 < p(b + 1)$) | Proposition 2.1 (`L381–425`) | [`Boundedness.lean`](Papers/arxiv_2609_04833/Boundedness.lean): `genHilbertCLM`, `prop_2_1`, `prop_2_1_iff_matrix` |
| §2.4 Lemma 2.5 (Crossing-integral criterion) | Lemma 2.5 (`L431–440`) | [`KernelLemmas.lean`](Papers/arxiv_2609_04833/KernelLemmas.lean): `integral_mul_nonpos_of_crossing`, `intervalIntegral_mul_nonpos_of_crossing`, `integral_mul_nonpos_of_crossing_of_contDiffOn` |
| §2.4 Lemma 2.6 & Remark 2.1 (Kernel gap $f$ for $\alpha \ge 0$) | Lemma 2.6, Remark 2.1 (`L458–561`) | [`KernelLemmas.lean`](Papers/arxiv_2609_04833/KernelLemmas.lean): `betaKernel`, `pThreshold`, `kernelGapFun_nonpos_of_le`, `kernelGapFun_crossing`, `kernelGapFun_nonpos_of_gt`, `kernelGapFun_nonneg_of_ge` |
| §2.4 Lemma 2.7 (Kernel gap $f_{b,p}$ for $\alpha = 1$) | Lemma 2.7 (`L566–575`) | [`KernelLemmas.lean`](Papers/arxiv_2609_04833/KernelLemmas.lean): `kernelGapOne_nonpos_of_le`, `kernelGapOne_nonpos_of_gt`, `kernelGapOne_crossing` |
| §2.4 Lemma 2.8 (Kernel gap for $\alpha = 0$; counterexamples & repair) | Lemma 2.8 (`L657–666`) | [`KernelLemmas.lean`](Papers/arxiv_2609_04833/KernelLemmas.lean): `kernelGapZeroRaw_counterexample_i`, `exists_kernelGapZeroRaw_pos_i`, `kernelGapZeroRaw_counterexample_ii`, `exists_kernelGapZeroRaw_pos_ii`, `kernelGapZero_nonpos_of_le`, `kernelGapZero_nonpos_of_gt`, `kernelGapZero_crossing` |
| §2.4 Lemma 2.9 (Derivative estimate on $A_\alpha^p$) | Lemma 2.9 (`L670–674`) | `PaperLib.Analysis.Complex.DiskSpace.WeightedBergmanShift` (`norm_iteratedDeriv_zero_rpow_le_normalized`) |
| §2.4 Lemma 2.10 (Affine composition norm for $0 < p$) | Lemma 2.10 (`L720–725`) | `PaperLib.Analysis.Complex.DiskSpace.AffineComposition` (`DiskWeightedBergmanSpace.sSup_comp_affine_rpow_root_eq`, `DiskWeightedBergmanSpace.norm_compOp_affine`) |
| §3 Slice operators $T_s$ & Minkowski inequality | Eq. (3.2) (`L781–796`) | [`Slice.lean`](Papers/arxiv_2609_04833/Slice.lean): `genHilbertSliceCLM`, `norm_genHilbertCLM_le_integral_of_bound`, `weightedBergmanNorm_genHilbertCLM_le_integral_of_bound` |
| §3 Slice disk geometry & Taylor remainder decomposition | Eqs. (3.3), (3.12), (3.13), (3.7), (3.8), (3.14) | [`SliceGeometry.lean`](Papers/arxiv_2609_04833/SliceGeometry.lean): `sliceImageCenter`, `sliceImageRadius`, `div_two_sub_lt_norm_of_mem_sliceImage`, `weightedBergmanNorm_rpow_genHilbertSliceCLM_eq_factored`, `weightedBergmanNorm_rpow_genHilbertSliceCLM_le_radial`, `mulMonomial`, `weightedBergmanNorm_sliceCLM_taylor_term_le` |
| §3 Theorem 3.1 & Remark 3.1 (Upper bounds for $\alpha \ge 0$, cases (i)–(v)) | Theorem 3.1 (`L750–1044`), Remark 3.1 (`L1046–1048`) | [`UpperBounds.lean`](Papers/arxiv_2609_04833/UpperBounds.lean): `norm_genHilbertCLM_le_of_two_mul_le`, `norm_genHilbertCLM_le_of_add_three_le`, `norm_genHilbertCLM_le_of_add_two_lt_add_three`, `norm_genHilbertCLM_le_of_max_lt_le`, `norm_genHilbertCLM_le_sum_add_backwardShift`, `remark_3_1` |
| §3 Theorem 3.2 (Lower bound for $\alpha > -1$) | Theorem 3.2 (`L1051–1103`) | [`LowerBound.lean`](Papers/arxiv_2609_04833/LowerBound.lean): `powerSubOne`, `beta_le_norm_genHilbertCLM` |
| §3 Corollary 3.1 (Exact norm for $p \ge 2(\alpha + 2)$) | Corollary 3.1 (`L1112–1117`) | [`ExactNorms.lean`](Papers/arxiv_2609_04833/ExactNorms.lean): `norm_genHilbertCLM_eq_beta_of_two_mul_le` |
| §3 Theorem 3.3 (Threshold exact-norm theorem, cases (i)–(iii)) | Theorem 3.3 (`L1125–1227`) | [`ExactNorms.lean`](Papers/arxiv_2609_04833/ExactNorms.lean): `norm_genHilbertCLM_eq_beta_of_threshold_cases`; [`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean): `thm_3_4_iii_divergent_witness` |
| §3 Corollaries 3.2–3.5 & Remark 3.3 (Beta-ratio criteria & $\alpha = 1, b = 0, p = 4$) | Eq. (3.36), Remark 3.3, Corollaries 3.2–3.5 (`L1236–1375`) | [`ExactNorms.lean`](Papers/arxiv_2609_04833/ExactNorms.lean): `norm_genHilbertCLM_alpha_one_eq_beta_of_refined_beta`, `remark_3_3_cor_3_2_fails`, `remark_3_3_thm_3_3_iii_fails`, `norm_genHilbertCLM_alpha_zero_eq_beta_of_refined_beta`, `norm_genHilbertCLM_eq_beta_of_beta_ratio_le`, `norm_genHilbertCLM_eq_beta_of_weak_beta_le` |
| §3 Theorem 3.4 (Small-exponent norm near $\alpha + 2$; counterexample & repair) | Theorem 3.4 (`L1382–1426`) | [`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean): `eq3_12_counterexample`, `exists_eq3_12_counterexample`, `norm_genHilbertCLM_eq_beta_near_add_two_of_four_mul_lt`, `norm_genHilbertCLM_zero_eq_beta_near_add_two` |
| §3 Proposition 3.1 (Refined $\alpha = 1$ norm criterion) | Proposition 3.1 (`L1433–1491`) | [`RefinedNorms.lean`](Papers/arxiv_2609_04833/RefinedNorms.lean): `norm_genHilbertCLM_alpha_one_eq_beta_of_refined`; [`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean): `integrableOn_prop_3_10_of_gt`, `one_lt_of_integrableOn_prop_3_10`, `prop_3_10_divergent_witness` |
| §3 Proposition 3.2 (Refined $\alpha = 0$ criterion; disproof & horocycle repair) | Proposition 3.2 (`L1496–1505`) | [`SmallExponentNorms.lean`](Papers/arxiv_2609_04833/SmallExponentNorms.lean): `prop_3_11_divergent_first_integral`, `prop_3_11_convergent_slice_counterexample`; [`RefinedNorms.lean`](Papers/arxiv_2609_04833/RefinedNorms.lean): `weightedBergmanNorm_rpow_genHilbertSliceCLM_zero_le_radial_sharp`, `radSliceGap`, `radSliceQuad`, `radSliceGap_crossing_of_lt_two_add_sqrt_two`, `radSliceGap_nonpos_of_quad_nonneg`, `norm_genHilbertCLM_alpha_zero_eq_beta_of_lt_two_add_sqrt_two`, `norm_genHilbertCLM_alpha_zero_eq_beta_of_quad_nonneg`, `radSliceGap_zero_seven_halves_nonpos`, `norm_genHilbertCLM_zero_seven_halves_eq_beta` |
| §4 Theorem 4.1 (Upper bounds for $-1 < \alpha < 0$, cases (i)–(iv)) | Theorem 4.1 (`L1518–1754`) | [`NegativeWeight.lean`](Papers/arxiv_2609_04833/NegativeWeight.lean): `norm_genHilbertCLM_le_of_neg_alpha_two_mul_le`, `norm_genHilbertCLM_le_of_neg_alpha_two_mul_add_three_le`, `norm_genHilbertCLM_le_of_neg_alpha_add_two_lt`, `norm_genHilbertCLM_le_neg_alpha_sum_add_rem_sharp`, `norm_genHilbertCLM_le_neg_alpha_sum_add_rem`, `norm_genHilbertCLM_le_neg_alpha_sum_add_backwardShift` |
| §4 Corollary 4.1 (Exact norm for $-1 < \alpha < 0$, $p \ge 2(\alpha + 2)$) | Corollary 4.1 (`L1758–1763`) | [`NegativeWeight.lean`](Papers/arxiv_2609_04833/NegativeWeight.lean): `norm_genHilbertCLM_eq_beta_of_neg_alpha_two_mul_le` |
