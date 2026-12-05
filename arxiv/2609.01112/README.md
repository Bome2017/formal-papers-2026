# Generalized Tan–Arlery–Rabaste–Lehmann–Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences With Mismatched Filters

Formalization in Lean 4 of Shibsankar Das, *"Generalized Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences With Mismatched Filters"* (`arXiv:2609.01112v1`).

## Formalization Notes

The notes below record factual statement discrepancies and scope clarifications observed when formalizing Shibsankar Das, *"Generalized Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences With Mismatched Filters"* (`arXiv:2609.01112v1`, compiled source `Bounds_AF_Mismatched_Filters_SPL_2026.tex`).

### 1. Sequence Amplitude Normalization (Section II-A, line 74)

- **Source statement**: Section II-A (`Bounds_AF_Mismatched_Filters_SPL_2026.tex`, line 74) specifies $|x_l^m| = \frac{1}{L}$ for $l = 0, \dots, L - 1$ and states immediately afterward that the energy of $\mathbf{x}^m$ is $\sum_{l=0}^{L-1} |x_l^m|^2 = 1$.
- **Note**: For $|x_l^m| = 1/L$, the energy is $\sum_{l=0}^{L-1} |x_l^m|^2 = L \cdot (1/L^2) = 1/L$, which differs from $1$ whenever $L \neq 1$. Unit energy $\sum_{l=0}^{L-1} |x_l^m|^2 = 1$ (consistent with the normalization $\phi^{m,m}(0,0) = 1$ in Section III-C, line 251) requires $|x_l^m| = 1/\sqrt{L}$.
- **Formalization resolution**: `IsUnimodularSeq` in `Papers/arxiv-2609.01112/Defs.lean` defines $\lVert x_l \rVert = 1/\sqrt{L}$, yielding `sequenceEnergy_eq_one_of_unimodular` ($\sum_{l} \lVert x_l \rVert^2 = 1$). The constant sequence $x_l = 1/2$ for $L = 2$ with energy $1/2 \neq 1$ is verified in `erratum_one_div_L_energy_ne_one` (`Papers/arxiv-2609.01112/Examples.lean`).

### 2. Aperiodic vs. Periodic Ambiguity Function Scope (Section III-B, eqs. (7), (9), (21), (23)–(24))

- **Source statement**: Section III-A (line 97) introduces eq. (4) for both periodic and aperiodic cross-ambiguity functions, and Section III-B states Lemma 2 (eq. (13)), Lemma 3 (eq. (15)), Theorem 1 (eq. (21)), Corollary 1 (eq. (23)), and eq. (24) without restricting to the aperiodic case.
- **Note**: In Section III-B (eq. (7), line 133), the Doppler-shifted sequences $\mathbf{x}^{m,u}$ of length $L_x + L_y - 1$ are padded with $L_y - 1$ zeros outside $[0, L_x)$. Consequently, the circulant matrix product $(\mathbf{circ}(\mathbf{x}^{m,u}))(\mathbf{circ}(\mathbf{y}^{n,v}))^H$ in eq. (9) (lines 142–146) computes the **aperiodic** cross-ambiguity function (`aperiodicMismatchedCAF`), and the resulting lower bounds fail for the periodic extension (`periodicMismatchedCAF`).
- **Formalization resolution**: Lemma 1 (`phase_shifting_aperiodic` and `phase_shifting_periodic`) is formalized for both extensions, while Section III-B and Section IV are stated on `aperiodicMismatchedCAF`. In `erratum_periodic_af_bound_counterexample` (`Papers/arxiv-2609.01112/Examples.lean`), the orthogonal unimodular pair $\mathbf{x}^0 = \frac{1}{\sqrt{2}}(1, 1)$, $\mathbf{x}^1 = \frac{1}{\sqrt{2}}(1, -1)$ with $M = 2, L_x = 2, L_s = 0, L_y = 2, Z_x = 2, Z_y = 1$ satisfies $\phi_{\mathrm{per}}^{m,m}(0,0) = 1$ and has zero periodic cross-ambiguity sidelobes (`maxCAFSq = 0` over `lazZone 2 1`), whereas its periodic auto-ambiguity sidelobe at $(\tau, \nu) = (1, 0)$ equals $1$, eq. (9) fails at $(\tau, \nu) = (1, 0)$ (where the circulant product entry has norm $1/2$ rather than $1$), and the normalized lower bound formula in eq. (24) evaluates to $1/9 > 0$.

### 3. Non-Degeneracy of the Denominator in Theorem 1 (Section III-B, eq. (21))

- **Source statement**: Theorem 1 (`Bounds_AF_Mismatched_Filters_SPL_2026.tex`, lines 229–240, eq. (21)) states the lower bound with denominator $l_{Z_x, Z_y}^{L_x, L_y}\bigl(M^2 - M \sum_{p=0}^{Z_x-1}\sum_{u=0}^{Z_y-1} \alpha_p^2 \beta_u^2\bigr)$ for any $1 \le Z_x \le L_x$ and $1 \le Z_y \le L_y$, without stating $M^2 - M \sum_{p,u} \alpha_p^2 \beta_u^2 > 0$ (or $M \ge 2$).
- **Note**: When $M = 1$ and $Z_x = Z_y = 1$ (so $\alpha_0 = \beta_0 = 1$ and the LAZ $\boldsymbol{\Pi} = \{(0,0)\}$ contains no sidelobe points), the denominator vanishes: $1^2 - 1 \cdot 1 = 0$.
- **Formalization resolution**: `generalized_mismatched_af_bound_mul` proves the un-divided product inequality unconditionally for all $M \ge 1$, while `generalized_mismatched_af_bound` explicitly includes `0 < (M : ℝ) ^ 2 - (M : ℝ) * ∑ p, ∑ u, α p ^ 2 * β u ^ 2` (which holds automatically for all $M \ge 2$ by `denom_pos_of_two_le_M`). The degenerate case $M = Z_x = Z_y = 1$ is verified in `erratum_trivial_laz_single_seq_denom_zero` (`Papers/arxiv-2609.01112/Examples.lean`).

### 4. Delay-Zone Hypothesis in the Welch Bound Specialization (Section IV-A, eq. (25))

- **Source statement**: Section IV-A (`Bounds_AF_Mismatched_Filters_SPL_2026.tex`, eq. (25)) specializes the uniform-weight bound (eq. (24)) at $L_s = 0$, $Z_x = 2L_x - 1$, $Z_y = 1$, whereas Theorem 1 (eq. (21)) and Corollary 1 (eq. (23)) assume $Z_x \le L_x$.
- **Note**: Whenever $L_x > 1$, $Z_x = 2L_x - 1 > L_x$ lies outside the $Z_x \le L_x$ hypothesis of Theorem 1 and Corollary 1. In the matched-length case $L_s = 0$ ($L_y = L_x$), however, every entry $(p, q)$ of the $(2L_x - 1) \times (2L_x - 1)$ circulant product still has modulus equal to $|\phi^{m,n}(\tau, u - v)|$ for a symmetric delay representative $\tau \in (-(2L_x - 1), 2L_x - 1)$ with $p = q \iff \tau = 0$.
- **Formalization resolution**: `norm_circulant_dopplerSeq_mul_conjTranspose_dopplerFilter_matched_full` (`Papers/arxiv-2609-01112/PhaseAndCirculant.lean`) proves this full-grid delay wrap-around identity, and `welch_bound_special_case` (`Papers/arxiv-2609-01112/MainBounds.lean`) proves eq. (25) directly from `frobenius_sq_weightedProd_ge` and `frobenius_sq_weightedProd_le` without requiring $Z_x \le L_x$.

## Source & Attribution

- **Title**: *Generalized Tan-Arlery-Rabaste-Lehmann-Ovarlez Lower Bound on Ambiguity Function of a Set of Sequences With Mismatched Filters*
- **Author(s)**: Shibsankar Das
- **Copyright**: Copyright © 2026 Shibsankar Das (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.01112 (`arXiv:2609.01112v1`); 2026, This Manuscript is Currently Under Peer-Review
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in `Papers.arxiv_2609_01112` are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Both periodic (`periodicCAF`, `periodicMismatchedCAF`) and aperiodic (`aperiodicCAF`, `aperiodicMismatchedCAF`) cross-ambiguity functions are defined, and Lemma 1 (`phase_shifting_aperiodic`, `phase_shifting_periodic`) is proved in both settings.
- In Section III-B, the circulant-block sequences $\mathbf{x}^{m,u}$ of length $L_x + L_y - 1$ are zero-padded outside $[0, L_x)$, so the circulant product identity (`circulant_dopplerSeq_mul_conjTranspose_dopplerFilter`), Lemma 2, Lemma 3, Theorem 1, Corollary 1, and the Section IV specializations hold specifically for the aperiodic ambiguity function (`aperiodicMismatchedCAF`); see `## Formalization Notes` for full details and counterexamples for the periodic extension.
- Theorem 1 (`generalized_mismatched_af_bound`) explicitly requires the non-degeneracy condition $M^2 - M \sum_{p,u} \alpha_p^2 \beta_u^2 > 0$ (which holds automatically whenever $M \ge 2$ via `denom_pos_of_two_le_M`, excluding only the degenerate singleton-LAZ case $M = Z_x = Z_y = 1$).

## Formalized Results

| Source Section / Label | Lean Declaration (`Papers.arxiv_2609_01112`) | Description |
|:--- |:--- |:--- |
| Section II-A, eq. (1) | `periodicCAF`, `aperiodicCAF`, `periodicAAF`, `aperiodicAAF`, `periodicCorr`, `aperiodicCorr` | Periodic and aperiodic cross-ambiguity, auto-ambiguity, and zero-Doppler correlation functions |
| Section II-B, eqs. (2)–(3) | `lazZone`, `maxAAFSq`, `maxCAFSq`, `maxAFSq` | Low-ambiguity zone $\boldsymbol{\Pi}$ and maximum squared AAF, CAF, and AF sidelobes |
| Section III-A, eq. (4) | `aperiodicMismatchedCAF`, `periodicMismatchedCAF`, `zeroDelayMaxAFSq`, `mismatchedMaxAFSq` | Mismatched-filter cross-ambiguity functions for $L_y = L_x + 2 L_s$ and LAZ maxima |
| Section III-A, Lemma 1 & Remark 1 | `phase_shifting_aperiodic`, `phase_shifting_periodic`, `norm_aperiodicMismatchedCAF_phase_shift`, `norm_periodicMismatchedCAF_phase_shift` | Zero-delay phase alignment $\phi_1^{m,m}(0,\nu) = \lvert\phi^{m,m}(0,\nu)\rvert$ and global sidelobe norm invariance under filter phase rotation |
| Section III-B, eqs. (7)–(12) | `dopplerSeqHat`, `dopplerSeq`, `dopplerFilter`, `IsWeightVector`, `weightedSeqMatrix`, `weightedFilterMatrix`, `circulant_dopplerSeq_mul_conjTranspose_dopplerFilter` | Doppler-shifted sequences/filters, weight vectors, weighted block matrices $\mathbf{X}, \mathbf{Y}$, and circulant product identity |
| Section III-B, Lemma 2 (`Lemma:Upper:Bound:XYH`, eq. (13)) | `frobenius_sq_weightedProd_le` | Upper bound on $\|\mathbf{X}\mathbf{Y}^H\|_F^2$ in terms of $\lvert\phi_{\max_0}^{m,m}\rvert^2$ and $\phi_{\max}^2$ |
| Section III-B, eq. (16) (`lower:bound:norm:XYH`) | `norm_trace_sq_le_rank_mul_frobenius_sq` | Trace–rank–Frobenius inequality $\lvert\operatorname{tr}(A)\rvert^2 \le \operatorname{rank}(A) \|A\|_F^2$ |
| Section III-B, Lemma 3 (`Lemma:Lower:Bound:XYH`, eq. (15)) | `rank_weightedProd_le`, `trace_weightedProd_eq`, `frobenius_sq_weightedProd_ge` | Rank bound $l_{Z_x, Z_y}^{L_x, L_y} = \min(M Z_x Z_y, L_x + L_y - 1)$, trace evaluation, and lower bound on $\|\mathbf{X}\mathbf{Y}^H\|_F^2$ |
| Section III-B, Theorem 1 (`Theorem:new:lower:bound`, eq. (21)) | `generalized_mismatched_af_bound_mul`, `generalized_mismatched_af_bound` | Generalized lower bound on $\phi_{\max}^2$ over the LAZ for arbitrary delay and Doppler weight vectors $\boldsymbol{\alpha}, \boldsymbol{\beta}$ |
| Section III-C, Corollary 1 (`lower:bound:with:optimal:weights`, eq. (23); `Optimal:weight:Lower:Bound`, eq. (24)) | `one_div_le_sum_sq_of_isWeightVector`, `sum_sq_eq_one_div_iff`, `optimal_weights_mismatched_af_bound`, `normalized_optimal_weights_mismatched_af_bound` | Cauchy–Schwarz optimality of uniform weights $\alpha_p = 1/Z_x, \beta_u = 1/Z_y$, Corollary 1, and normalized optimal lower bound |
| Section IV-A (`Welch:Lower:Bound:Special:Case`, eq. (25)) | `welch_bound_algebraic_specialization`, `welch_bound_special_case`, `welch_bound_matched_sequences` | Reduction to the Welch bound $\phi_{\max}^2 \ge (M - 1)/(M(2L_x - 1) - 1)$ at $L_s = 0, Z_x = 2L_x - 1, Z_y = 1$ |
| Section IV-B (`Tan-Arlery-Rabaste-Lehmann-Ovarlez:bound`, eq. (26)) | `tarlo_correlation_bound_special_case` | Reduction to the Tan–Arlery–Rabaste–Lehmann–Ovarlez correlation lower bound at $Z_x = L_x = K, Z_y = 1$ |
| Non-vacuity & Formalization notes | `sampleUnimodularSeqs`, `sampleMismatchedFilters`, `sample_normalized_bound_value`, `erratum_*` | Concrete $M = 2, L_x = 2, L_s = 1, L_y = 4$ witness and compiling counterexamples for `## Formalization Notes` |
