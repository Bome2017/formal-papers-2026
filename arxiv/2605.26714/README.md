# Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and Multiuser Beamforming

Lean 4 formalization of *Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and Multiuser Beamforming* (`arXiv:2605.26714v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source of Askin Altinoklu and Leila Musavian, *Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and Multiuser Beamforming* (`arXiv:2605.26714v1`), together with their mathematical repairs and Lean 4 counterexamples.

---

### 1. Inactive-Antenna Phase Mismatch in Equation (12) (`main.tex:330–337`, label `eq:21`)

- **Statement in `arXiv:2605.26714v1`**: In Lemma 2 (`EPA-PASS`), Equation (12) defines the phase-mismatch vector by setting $\Delta\beta_n = 0$ for deactivated elements ($b_n = 0, n \notin \mathcal{M}$).
- **Note**: Earlier in Section II-A (`main.tex:232`), $\Delta\beta_n = 0$ is the phase-matched condition giving complete power transfer $\mathcal{T}(0) = 1$ (full radiation), whereas radiation suppression ($\mathcal{T}(\Delta\beta_n) = 0$) occurs at $\Delta\beta_n = \pi\sqrt{3}/L_0$. Setting $\Delta\beta_n = 0$ on deactivated elements causes them to radiate all incident power rather than suppressing radiation.
- **Formalization**: Assign $\Delta\beta_n = \pi\sqrt{3}/L_0$ for $b_n = 0, n \notin \mathcal{M}$ (`equalPowerPhaseMismatch` in `MultiAntennaModel.lean`).
- **Lean Counterexample**: `Papers.arxiv_2605_26714.erratum_inactive_zero_radiates_all` (`MultiAntennaModel.lean`) proves that for $L_0 > 0$, $\mathcal{T}(0) = 1 \ne 0$, whereas $\mathcal{T}(\pi\sqrt{3}/L_0) = 0$.

---

### 2. Attenuation Exponent and Inter-Element Loss After Equation (13) & in Appendix Equation (27) (`main.tex:357–361, 850–866`, label `eq_app:delta_transfer`)

- **Statement in `arXiv:2605.26714v1`**: In Lemma 2 (`main.tex:358`, immediately following Equation (13)), $\delta_m$ is written with $e^{-\alpha_g z_m}$ in the denominator; in Appendix A (`main.tex:854`, Equation (27)), this is updated to $e^{-2\alpha_g z_m}$, giving $\delta_m^2 = P^{\mathrm{equal}} / (e^{-2\alpha_g z_m} - (m-1)P^{\mathrm{equal}})$.
- **Note**: First, $e^{-\alpha_g z_m}$ in Lemma 2 (`main.tex:358`) is the field amplitude factor rather than the power attenuation factor $e^{-2\alpha_g z_m}$ used in $P_m = |a_m|^2 e^{-2\alpha_g z_m}$. Second, even with $e^{-2\alpha_g z_m}$, the equal-power condition $P_m = \delta_m^2 e^{-2\alpha_g z_m} \prod_{i=1}^{m-1} (1 - \delta_i^2) = P^{\mathrm{equal}}$ implies $\prod_{i=1}^{m-1}(1 - \delta_i^2) = 1 - P^{\mathrm{equal}} \sum_{i=1}^{m-1} e^{2\alpha_g z_i}$, so the denominator for $\alpha_g > 0$ is $e^{-2\alpha_g z_m} - P^{\mathrm{equal}} \sum_{i=1}^{m-1} e^{-2\alpha_g(z_m - z_i)}$ rather than $e^{-2\alpha_g z_m} - (m-1)P^{\mathrm{equal}}$. The two coincide only in the lossless regime $\alpha_g = 0$.
- **Formalization**: Use $\delta_m^2 = P^{\mathrm{equal}} / \bigl(e^{-2\alpha_g z_m} - P^{\mathrm{equal}} \sum_{i=1}^{m-1} e^{-2\alpha_g(z_m - z_i)}\bigr)$ whenever the denominator is strictly positive (`equalPowerPhaseMismatch` and `epaPass_lossy_equal_power` in `MultiAntennaModel.lean`).
- **Lean Counterexample**: `Papers.arxiv_2605_26714.erratum_lossy_paper_formula_unequal` (`MultiAntennaModel.lean`) proves that for $M = 2$ active elements with feasible target power $P^{\mathrm{equal}} = 1/3$ at positions $z_0 = 0 < z_1 = 1$ and attenuation $\alpha_g = \ln(2)/2 > 0$ (where $P^{\mathrm{equal}}(e^{2\alpha_g z_0} + e^{2\alpha_g z_1}) = 1$ and $e^{-2\alpha_g z_1} - P^{\mathrm{equal}} = 1/6 > 0$), substituting the paper's formula yields $\delta_1^2 = 1/3$, $\delta_{2,\mathrm{paper}}^2 = 2$, and $P_{2,\mathrm{paper}} = 2/3 > 1/3 = P_0$.

---

### 3. Missing Effective-Channel Factor in the SINR Interference Term of Equation (21) (`main.tex:458–484`, label `eq:Eq30`)

- **Statement in `arXiv:2605.26714v1`**: In the problem formulation (Equation (21)), the interference denominator of user $k$'s SINR is printed as $\sum_{i \ne k} |\mathbf{w}_i|^2 + \sigma_k^2$.
- **Note**: In the signal model immediately preceding it (Equations (20) and (25), `main.tex:430–438` and `603–629`), the interference power at user $k$ is $\sum_{i \ne k} |\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{A} \mathbf{w}_i|^2 + \sigma_k^2$. Omitting $\mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{A}$ makes the denominator independent of the channel and PASS configuration.
- **Formalization**: Use $\sum_{j \ne k} |\mathbf{c}_k \mathbf{w}_j|^2 + \sigma_k^2$ with $\mathbf{c}_k = \mathbf{h}_k^{\mathsf{H}} \mathbf{G} \mathbf{A}$, matching Equations (20) and (25) (`userSINR` in `BeamformingOptimization.lean`).
- **Lean Counterexample**: `Papers.arxiv_2605_26714.erratum_sinr_missing_channel_factor` (`BeamformingOptimization.lean`) proves that for $K = 2, N_w = 1$ with $c_0 = (2)$, $w_0 = (1)$, $w_1 = (2)$, and $\sigma_0^2 = 1$, the true SINR is $4/17$, whereas the channel-omitted denominator yields $4/5 \ne 4/17$.

---

### 4. Missing Complex Conjugation on the MMSE Receiver Update in Equation (24a) (`main.tex:528–535`, label `eq:Eq33`)

- **Statement in `arXiv:2605.26714v1`**: Equation (24a) writes the scalar MMSE receiver update as $u_k^{(t)} = \mathbf{c}_k \mathbf{w}_k^{(t-1)} / (\sum_{j=1}^K |\mathbf{c}_k \mathbf{w}_j^{(t-1)}|^2 + \sigma^2)$.
- **Note**: In Equation (23) (`main.tex:519–524`), the user MSE is $e_k(u_k, \mathbf{w}) = |1 - u_k \mathbf{c}_k \mathbf{w}_k|^2 + \sum_{j \ne k} |u_k \mathbf{c}_k \mathbf{w}_j|^2 + \sigma_k^2 |u_k|^2$. Expanding $|1 - u_k \mathbf{c}_k \mathbf{w}_k|^2 = 1 - 2\operatorname{Re}(u_k \mathbf{c}_k \mathbf{w}_k) + |u_k|^2 |\mathbf{c}_k \mathbf{w}_k|^2$ shows that the unique minimizer over $u_k \in \mathbb{C}$ requires complex conjugation of the numerator: $u_k^{(t)} = (\mathbf{c}_k \mathbf{w}_k^{(t-1)})^* / (\sum_{j=1}^K |\mathbf{c}_k \mathbf{w}_j^{(t-1)}|^2 + \sigma_k^2)$ (and per-user noise power $\sigma_k^2$). Without conjugation, when $\mathbf{c}_k \mathbf{w}_k^{(t-1)}$ has nonzero imaginary part, $u_k^{(t)} \mathbf{c}_k \mathbf{w}_k^{(t-1)}$ is not positive real and fails to minimize $e_k$.
- **Formalization**: Include complex conjugation $(\mathbf{c}_k \mathbf{w}_k)^*$ in the numerator (`mmseReceiverUpdate` and `userMSE_mmseReceiverUpdate_min` in `BeamformingOptimization.lean`).
- **Lean Counterexample**: `Papers.arxiv_2605_26714.erratum_mmse_receiver_unconjugated` (`BeamformingOptimization.lean`) proves that for $K = 1, N_w = 1$ with $c_0 = (i)$, $w_0 = (1)$, and $\sigma_0^2 = 1$, the unconjugated formula $u_{\text{paper}} = i/2$ yields MSE $5/2$, strictly worse than $u^\star = -i/2$ which achieves MSE $1/2$.

---

### 5. Base-2 vs. Natural Logarithm Constant in the WMMSE Weight Update of Equations (22) & (24b) (`main.tex:505–514, 536–538`, labels `eq:Eq31`, `eq:Eq33`)

- **Statement in `arXiv:2605.26714v1`**: Equation (22) states the WMMSE objective with base-2 logarithm $\sum_{k=1}^K (\log_2(v_k) - v_k e_k(u_k, \mathbf{w}_k))$, while Equation (24b) updates the weight as $v_k^{(t)} = (e_k(u_k^{(t)}, \mathbf{w}_k^{(t-1)}))^{-1}$.
- **Note**: Differentiating $\log_2(v_k) - v_k e_k = \frac{\ln v_k}{\ln 2} - v_k e_k$ with respect to $v_k > 0$ yields $\frac{1}{v_k \ln 2} - e_k = 0$, so the exact maximizer for the base-2 objective in Equation (22) is $v_k^{(t)} = (e_k \ln 2)^{-1}$ (whereas $v_k^{(t)} = e_k^{-1}$ maximizes the natural-logarithm objective $\ln(v_k) - v_k e_k$).
- **Formalization**: Use $v_k^{(t)} = (e_k \ln 2)^{-1}$ for the base-2 objective (`logb_sub_mul_le_max` and `wmmseObjective_eq_achievableSumRate_at_opt` in `BeamformingOptimization.lean`).
- **Lean Counterexample**: `Papers.arxiv_2605_26714.erratum_wmmse_weight_missing_log2` (`BeamformingOptimization.lean`) proves that for $e = 1$, the paper's weight $v_{\text{paper}} = e^{-1} = 1$ gives $\log_2(1) - 1 = -1$, strictly less than the value achieved at $v^\star = (\ln 2)^{-1}$.

## Source & Attribution

- **Title**: *Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and Multiuser Beamforming*
- **Author(s)**: Askin Altinoklu, Leila Musavian
- **Copyright**: Copyright © 2026 Askin Altinoklu, Leila Musavian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.26714 (`arXiv:2605.26714v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the analytical coupled-mode physics, multi-antenna signal model, equal-power specialization, and multiuser hybrid beamforming optimization framework of `arXiv:2605.26714v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized**:
  - Normalized $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$ convention, continuity, positivity on $(0, 1)$, and strict antitonicity on $[0, 1]$ (Section I-A).
  - Exact analytical solution of the directional-coupler coupled-mode differential equations with initial conditions $A_1(0) = 1$, $A_2(0) = 0$, symmetric guided power conservation $|A_1(z)|^2 + |A_2(z)|^2 = 1$, two-port transmission parameters $T_{11}, T_{21}$ at transfer length $L_0 = \pi/(2\kappa)$, and bijectivity of $\mathcal{T}(\Delta\beta)$ from $[0, \pi\sqrt{3}/L_0]$ onto $[0, 1]$ (Section II-A, Equations (1)–(6)).
  - Multi-element waveguide propagation and cascaded transmission model, passive power conservation $\sum_{n=1}^{N_a} |a_n|^2 \le 1$, Lemma 1 (`AT-PASS` complex radiation amplitude and phase characterization), and Lemma 2 / Appendix A (`EPA-PASS` equal-power radiation via phase-mismatch control, including both the lossless closed form and the exact lossy recursion) (Section II-B, Equations (7)–(13), Appendix A, Equations (26)–(28)).
  - Multi-waveguide block-diagonal radiation matrix $\mathbf{A}$, diagonal waveguide response $\mathbf{G}$, free-space near-field LoS channels $\mathbf{h}_k$, downlink MISO SINR and achievable sum-rate maximization problem, architectural embeddings of `DAC-PASS` and `MOV-PASS` into `AT-PASS`, WMMSE block coordinate descent optimality and monotonicity, elitist GA and alternating optimization outer-loop monotonicity, and an explicit $K = 2, N_w = 2, N_a = 2$ non-vacuity witness (Sections III–IV, Equations (14)–(25), Algorithm 1).
- **Out of Scope**:
  - Section V (`Numerical Results`, Figures 4–10 and Tables I–II) reports Monte Carlo simulation experiments rather than mathematical theorems and is not formalized.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_26714` and are re-exported by [`Papers/arxiv_2605_26714.lean`](Papers/arxiv_2605_26714/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`CoupledMode.lean`](Papers/arxiv_2605_26714/CoupledMode.lean) | Sec. I-A, Sec. II-A (Eqs. (1)–(6)) | `normSinc`, `strictAntiOn_normSinc`, `coupledModeSol₁`, `coupledModeSol₂`, `hasDerivAt_coupledModeSol₁`, `hasDerivAt_coupledModeSol₂`, `guidedPower₁_add_guidedPower₂`, `transmissionCoeff₁₁`, `transmissionCoeff₂₁`, `powerTransfer`, `normSq_transmissionCoeff₁₁_add_normSq_transmissionCoeff₂₁`, `bijOn_powerTransfer` |
| [`MultiAntennaModel.lean`](Papers/arxiv_2605_26714/MultiAntennaModel.lean) | Sec. II-B (Eqs. (7)–(13)), Lemma 1, Lemma 2, Appendix A | `waveguideProp`, `cascadedCoeff`, `radiatedPower_eq`, `sum_normSq_cascadedCoeff_le_one`, `atPass_norm_transmissionCoeff₂₁`, `atPass_arg_transmissionCoeff₂₁`, `atPass_multiAntenna_controllability`, `equalPowerPhaseMismatch`, `epaPass_lossless_equal_power`, `epaPass_lossy_equal_power`, `erratum_inactive_zero_radiates_all`, `erratum_lossy_paper_formula_unequal` |
| [`BeamformingOptimization.lean`](Papers/arxiv_2605_26714/BeamformingOptimization.lean) | Sec. III–IV (Eqs. (14)–(25)), Alg. 1 | `waveguideMatrix`, `radiationMatrix`, `conjTranspose_radiationMatrix_mul_radiationMatrix`, `radiationMatrix_col_normSq_le_one`, `losChannelVec`, `effectiveChannel_eq`, `userSINR`, `achievableSumRate`, `dacPass_embeds_in_atPass`, `movPass_adjacent_spacing_ge`, `userMSE_mmseReceiverUpdate_min`, `wmmseObjective_le_achievableSumRate`, `wmmseObjective_eq_achievableSumRate_at_opt`, `wmmsePrecoderMatrix_posDef`, `wmmsePrecoderUpdate_lagrangian_le`, `wmmse_bcd_step_monotone`, `elitist_ga_monotone`, `ao_outer_monotone`, `joint_system_nonvacuity_witness` |
