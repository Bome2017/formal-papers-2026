# Formalization: *The Uncertainty Principles of Random Signals Related to the Linear Canonical Transform*

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Jia-Yin Peng and Bing-Zhao Li, *The uncertainty principles of random signals related to the linear canonical transform* (`arXiv:2606.06549v1`, source file `elsarticle-template-num-names.tex`).

### 1. Omitted Concentration Sum Constraint $\varepsilon_{B_T \times T} + \varepsilon_{B_U \times U} \le 1$ in Theorem 2 and Corollaries 3–4

- **Compiled Source Location (`arXiv:2606.06549v1`)**:
  - Section 4, Theorem 2 (Eq. (60)) and its proof (Eqs. (61)–(65)).
  - Section 4, Corollary 3 (Eq. (66)).
  - Section 4, Corollary 4 (and Eq. (67)).
- **Note**:
  While Section 1 notes the standard constraint $\varepsilon_T + \varepsilon_W < 1$ when recalling the deterministic Donoho–Stark inequality (Eq. (2)), Theorem 2 and Corollaries 3–4 in Section 4 omit the assumption $\varepsilon_{B_T \times T} + \varepsilon_{B_U \times U} \le 1$. In the proof of Theorem 2 (Eqs. (63)–(64)), the lower bound
  $$\|\tau_{B_U \times U}\tau_{B_T \times T} f\|_\Omega \ge 1 - \varepsilon_{B_T \times T} - \varepsilon_{B_U \times U}$$
  is squared to conclude
  $$\|\tau_{B_U \times U}\tau_{B_T \times T}\|^2 \ge (1 - \varepsilon_{B_T \times T} - \varepsilon_{B_U \times U})^2,$$
  which is valid only when $1 - \varepsilon_{B_T \times T} - \varepsilon_{B_U \times U} \ge 0$. Without $\varepsilon_{B_T \times T} + \varepsilon_{B_U \times U} \le 1$, taking $\varepsilon_{B_T \times T} = \varepsilon_{B_U \times U} = 1$, $T = \emptyset$, and $U = \emptyset$, any unit-norm signal $f \in L^2(\mathbb{R} \times \Omega)$ is $1$-concentrated on $B_T \times \emptyset$ and $B_U \times \emptyset$ (witnessed by $f_1 = f_2 = 0$), yielding left-hand side $0 < 1 = (1 - 1 - 1)^2$.
- **Lean Counterexample & Amended Statements**:
  - Counterexample: `Papers.arxiv_2606_06549.lct_random_donoho_stark_counterexample_of_large_eps` in [Papers/arxiv_2606_06549/DonohoStark.lean](Papers/arxiv_2606_06549/DonohoStark.lean).
  - Amended theorems (adding `hε : ε_T + ε_U ≤ 1`): `Papers.arxiv_2606_06549.lct_random_donoho_stark`, `Papers.arxiv_2606_06549.frft_random_donoho_stark`, and `Papers.arxiv_2606_06549.fourier_random_donoho_stark` in [Papers/arxiv_2606_06549/DonohoStark.lean](Papers/arxiv_2606_06549/DonohoStark.lean).

### 2. Fiberwise Operator Norm vs. $P$-Expected Hilbert–Schmidt Norm When $0 < P(B_T \cap B_U) < 1$

- **Compiled Source Location (`arXiv:2606.06549v1`)**:
  - Section 4, Lemma 2 (Eq. (46)).
  - Section 4, Lemma 3 (Eq. (47)).
  - Section 4, Eq. (57).
  - Section 4, Theorem 2 (Eq. (60)).
  - Section 4, Corollary 3 (Eq. (66)).
  - Section 4, Corollary 4 (and Eq. (67)).
  - Section 4, Theorem 3.
  - Section 4, Theorem 4 (Eqs. (78)–(80)).
- **Note**:
  An integral operator $(Qf)(t, \eta) = \int_{\mathbb{R}} q(\eta, t, x) f(x, \eta)\,dx$ acts fiberwise in the sample variable $\eta \in \Omega$, so its squared operator norm on $L^2(\mathbb{R} \times \Omega)$ is controlled by the $P$-essential supremum of the fiber Hilbert–Schmidt norms $\operatorname{ess\,sup}_{\eta \sim P} \int_{\mathbb{R}} \int_{\mathbb{R}} |q(\eta, t, x)|^2\,dx\,dt$, rather than their $P$-expectation $\|Q\|_{\mathrm{HS}}^2 = \int_\Omega \int_{\mathbb{R}} \int_{\mathbb{R}} |q(\eta, t, x)|^2\,dx\,dt\,dP$. For $Q = \tau_{B_U \times U}\tau_{B_T \times T}$, Lemma 3 holds unconditionally:
  $$\|\tau_{B_U \times U}\tau_{B_T \times T}\|_{\mathrm{HS}}^2 = \frac{1}{2\pi |b|}|U||T|P(B_T \cap B_U),$$
  whereas the fiber Hilbert–Schmidt norm equals $\frac{1}{2\pi |b|}|U||T|\chi_{B_T \cap B_U}(\eta)$. When $0 < P(B_T \cap B_U) < 1$ (for instance on a two-point probability space $\Omega = \{\mathrm{true}, \mathrm{false}\}$ with $P(\{\mathrm{true}\}) = 1/1000$, $B_T = B_U = \{\mathrm{true}\}$, $T = U = (0, 1/2]$, and $A = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$), restricting to signals supported on $\{\mathrm{true}\}$ shows $\|\tau_{B_U \times U}\tau_{B_T \times T}\|^2 \ge \frac{1}{32\pi} > \frac{1}{8000\pi} = \frac{|U||T|P(B_T \cap B_U)}{2\pi |b|}$.
- **Lean Counterexample & Amended Statements**:
  - Counterexample: `Papers.arxiv_2606_06549.opNorm_lctFreqLimiting_comp_timeLimiting_counterexample_of_partial_prob` in [Papers/arxiv_2606_06549/Recovery.lean](Papers/arxiv_2606_06549/Recovery.lean).
  - Amended statements (adding `h_essSup` in Lemma 2 and `hB_ge : P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U)` in Eq. (57), Theorem 2, Corollaries 3–4, Theorem 3, and Theorem 4): `Papers.arxiv_2606_06549.opNorm_sq_le_hilbertSchmidtNormSq`, `Papers.arxiv_2606_06549.opNorm_sq_lctFreqLimiting_comp_timeLimiting`, `Papers.arxiv_2606_06549.lct_random_donoho_stark`, `Papers.arxiv_2606_06549.frft_random_donoho_stark`, and `Papers.arxiv_2606_06549.fourier_random_donoho_stark` in [Papers/arxiv_2606_06549/DonohoStark.lean](Papers/arxiv_2606_06549/DonohoStark.lean), and `Papers.arxiv_2606_06549.lct_random_recovery_unique`, `Papers.arxiv_2606_06549.lct_random_recovery_stable_operator`, `Papers.arxiv_2606_06549.lct_random_recovery_noiseless`, and `Papers.arxiv_2606_06549.lct_random_noisy_reconstruction_bound` in [Papers/arxiv_2606_06549/Recovery.lean](Papers/arxiv_2606_06549/Recovery.lean).

## Source & Attribution

- **Title**: *The uncertainty principles of random signals related to the linear canonical transform*
- **Author(s)**: Jia-Yin Peng, Bing-Zhao Li
- **Copyright**: Copyright © 2026 Jia-Yin Peng, Bing-Zhao Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.06549 (`arXiv:2606.06549v1`); arXiv math.GM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, lemmas, theorems, and corollaries in Sections 2–4 of Jia-Yin Peng and Bing-Zhao Li (`arXiv:2606.06549v1`), developed in Lean 4 inside `namespace Papers.arxiv_2606_06549` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Random signals $f(t, \eta)$ over a probability space $(\Omega, \mathcal{F}, P)$ are modeled on the canonical joint Hilbert space `Lp (α := ℝ × Ω) ℂ 2 (volume.prod P)`, with unimodular linear canonical transform (LCT) parameters $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in \mathrm{SL}(2, \mathbb{R})$ (`Matrix.SpecialLinearGroup (Fin 2) ℝ`) and unitary fiberwise transform `randomLCTLIE P A` built directly from `MeasureTheory.lct1DLIE`.

Two necessary mathematical conditions omitted in the source preprint's Section 4 statements are made explicit in the formalized theorems and accompanied by compiling counterexamples (see `## Formalization Notes`):
1. In Theorem 2 and Corollaries 3–4, the concentration parameters must satisfy $\varepsilon_{B_T \times T} + \varepsilon_{B_U \times U} \le 1$ so that $1 - \varepsilon_{B_T \times T} - \varepsilon_{B_U \times U} \ge 0$ prior to squaring.
2. In Lemma 2, Eq. (57), Theorem 2, Corollaries 3–4, Theorem 3, and Theorem 4, the operator norm of a fiberwise integral operator over $\Omega$ is bounded by the $P$-essential supremum of the fiber Hilbert–Schmidt norms rather than their $P$-expectation unless the fiber norm is $P$-a.e. bounded by its expectation (specifically `P.real (B_T ∩ B_U) = 0 ∨ 1 ≤ P.real (B_T ∩ B_U)`).

## Module Structure

| Paper Section | Source Reference | Lean Module | Key Declarations (`Papers.arxiv_2606_06549`) |
|:--- |:--- |:--- |:--- |
| Section 2 | Definitions 2–4 (Eqs. (13)–(16)) | [Papers/arxiv_2606_06549/Transforms.lean](Papers/arxiv_2606_06549/Transforms.lean) | `randomFourierTransform`, `randomFrFT`, `randomLCT`, `randomLCT_rotation_eq_randomFrFT`, `randomLCT_fourierMatrix_eq`, `norm_randomLCT_fourierMatrix`, `prodLp`, `randomLCTLIE` |
| Section 3 | Definition 5, Lemma 1, Corollary 1, Theorem 1, Corollary 2, Eq. (3) | [Papers/arxiv_2606_06549/Heisenberg.lean](Papers/arxiv_2606_06549/Heisenberg.lean) | `timeMean`, `lctFreqMean`, `timeDurationSq`, `lctFreqDurationSq`, `expectedTimeDurationSq`, `expectedLCTFreqDurationSq`, `lctFreqDurationSq_eq`, `frftFreqDurationSq_eq`, `lct_random_heisenberg_uncertainty`, `frft_random_heisenberg_uncertainty`, `fourier_random_heisenberg_uncertainty`, `exists_gaussian_random_signal_hup` |
| Section 4, Part 1 | Eqs. (41)–(57), Lemmas 2–3, Definition 6, Theorem 2, Corollary 3, Corollary 4 (and Eq. (67)) | [Papers/arxiv_2606_06549/DonohoStark.lean](Papers/arxiv_2606_06549/DonohoStark.lean) | `IsTimeLimited`, `IsLCTFreqLimited`, `timeLimitingOp`, `lctFreqLimitingOp`, `hilbertSchmidtNormSq`, `opNorm_sq_le_hilbertSchmidtNormSq`, `hilbertSchmidtNormSq_lctFreqLimiting_comp_timeLimiting`, `opNorm_sq_lctFreqLimiting_comp_timeLimiting`, `IsTimeConcentrated`, `IsLCTFreqConcentrated`, `lct_random_donoho_stark`, `frft_random_donoho_stark`, `fourier_random_donoho_stark`, `lct_random_donoho_stark_counterexample_of_large_eps` |
| Section 4, Part 2 | Definition 7 (Eq. (68)), Theorem 3, Theorem 4 (Eqs. (78)–(80)) | [Papers/arxiv_2606_06549/Recovery.lean](Papers/arxiv_2606_06549/Recovery.lean) | `compTimeLimitingOp`, `noisyObservedSignal`, `lctRecoveryOperator`, `lct_random_recovery_unique`, `lct_random_recovery_stable_operator`, `lct_random_recovery_noiseless`, `lct_random_noisy_reconstruction_bound`, `opNorm_lctFreqLimiting_comp_timeLimiting_counterexample_of_partial_prob` |
| Root Export | Sections 2–4 | [Papers/arxiv_2606_06549.lean](Papers/arxiv_2606_06549/) | Re-exports all four modules |
