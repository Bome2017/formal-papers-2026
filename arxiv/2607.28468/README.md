# Formalization of `arXiv:2607.28468v1`

This directory contains a complete Lean 4 formalization, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), of the mathematical statements in Mauricio Herrera-Marín, *"Memory compression and physical state augmentation favor different AMOC prediction tasks"* (`arXiv:2607.28468v1`, `manuscript_AMOC_MZ_npjCAS.tex`).

## Scope & Formalized Results

All declarations live inside `namespace Papers.arxiv_2607_28468` and are exported by `Papers/arxiv_2607_28468.lean`:

1. **Block State-Space Reduction & Resolvent Operators (`Papers/arxiv_2607_28468/Defs.lean`)**:
   - `blockJacobian` and `IsCoupledDiscreteTrajectory`: coupled resolved--hidden linear state-space map $q_{n+1} = A q_n + B z_n$, $z_{n+1} = C q_n + D z_n$ (`Eq. (2)`).
   - `lagKernel`: discrete matrix lag kernel $K_k = B D^{k-1} C$.
   - `schurResolvent`: Schur--resolvent matrix $\Phi(\zeta) = \zeta I_d - A - B(\zeta I_m - D)^{-1}C$ (`Eq. (3)`).
   - `resolventMoment`: discrete resolvent moments $\mathcal{N}_j = B(I_m - D)^{-(j+1)}C$.
   - `slowModeResolventOperator`, `slowModeComplementProj`, `slowModeGamma`: first-order resolvent slope $H = I_d + \mathcal{N}_1$, oblique projection $Q = I_d - r\ell^\top$, and slow-mode normalization factor $\gamma = \ell^\top H r$.
   - `continuousIntegratedFeedback`: continuous-time static memory feedback $\mathcal{X}_0 = -B_c D_c^{-1} C_c$.

2. **Schur--Resolvent Criterion & Slow-Mode Perturbation (`Papers/arxiv_2607_28468/SchurResolvent.lean`)**:
   - `hiddenState_explicit` and `resolvedState_volterra_elimination`: discrete Mori--Zwanzig elimination of the hidden coordinate $z_n$.
   - `sum_lagKernel_range` and `tendsto_sum_lagKernel_eq_resolventMoment_zero`: geometric series convergence $\sum_{k=1}^N K_k \to \mathcal{N}_0$ as $N \to \infty$ when $D$ is Schur stable.
   - `schurResolvent_det_factorization`, `schurResolvent_det_factorization_of_not_mem_spectrum`, and `schurResolvent_det_factorization_real_complex`: **Theorem 1** characteristic determinant factorization $\det(\zeta I_{d+m} - J) = \det(\zeta I_m - D)\det \Phi(\zeta)$ (`Eq. (4)`).
   - `stationary_unit_multiplier_iff`, `stationary_unit_multiplier_complex_iff_of_isSchurStable`, and `stationary_unit_multiplier_iff_of_isSchurStable`: **Theorem 1** stationary unit-multiplier criterion $1 \in \operatorname{spec}(J) \iff \det(I_d - A - \mathcal{N}_0) = 0$ (`Eq. (5)`).
   - `schurResolvent_one_add_exact` and `slowModeMultiplier_asymptotic_expansion`: exact resolvent expansion around $\zeta = 1$ and second-order slow-mode multiplier reconstruction $\rho_{\mathrm{slow}} = 1 + \delta/\gamma + \frac{\ell^\top(\mathcal{N}_2 + HGQH)r}{\gamma^3}\delta^2 + O(\delta^3)$ (`Eq. (6)`).
   - `amocBenchmarkA`, `amocBenchmarkB`, `amocBenchmarkC`, `amocBenchmarkD`, `amocBenchmarkD_isSchurStable`, and `one_mem_spectrum_amocBenchmarkJacobian`: concrete $2 + 1$ mode realization demonstrating a Schur-stable hidden memory block $D_0$ coupled to a full block Jacobian $J$ with unit multiplier $1 \in \operatorname{spec}_{\mathbb{R}}(J)$.

3. **Continuous-Time Hidden-Variable Elimination (`Papers/arxiv_2607_28468/ContinuousElimination.lean`)**:
   - `IsCoupledContinuousTrajectory` and `isCoupledContinuousTrajectory_iff_blockJacobian`: coupled continuous-time linear ODE system (`Eq. (7)`).
   - `continuousMemoryKernel`, `hiddenState_variationOfConstants`, and `continuous_volterra_elimination`: variation-of-constants elimination of $s(t)$ yielding the exact Volterra equation $\dot{q}(t) = A_c q(t) + \int_0^t B_c e^{D_c(t-\tau)} C_c q(\tau)\,d\tau + B_c e^{D_c t} s(0)$ (`Eq. (8)`).
   - `isUnit_of_isHurwitzStable`, `integral_continuousMemoryKernel_eq`, and `tendsto_integral_continuousMemoryKernel`: convergence of $\int_0^T B_c e^{u D_c} C_c\,du$ to $\mathcal{X}_0 = -B_c D_c^{-1} C_c$ as $T \to +\infty$ for Hurwitz-stable $D_c$.

## Formalization Notes

All formalizable mathematical statements in the compiled manuscript `manuscript_AMOC_MZ_npjCAS.tex` (`arXiv:2607.28468v1`) hold as stated and are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with the following formalization conventions:

- In **Theorem 1** (`schurResolvent_det_factorization_of_not_mem_spectrum` and `stationary_unit_multiplier_iff`), the hypothesis $\zeta \notin \operatorname{spec}(D)$ (and $1 \notin \operatorname{spec}(D)$) is stated directly over any field $\mathbb{K}$, and specialized to real state-space matrices $(A, B, C, D)$ with Schur-stable hidden block $D$ (`D.IsSchurStable`, i.e. spectral radius $\operatorname{rad}(D) < 1$ over $\mathbb{C}$) in `stationary_unit_multiplier_complex_iff_of_isSchurStable` and `stationary_unit_multiplier_iff_of_isSchurStable`.
- In the slow-mode perturbation expansion (`slowModeMultiplier_asymptotic_expansion`, `Eq. (6)`), the asymptotic smoothness of the simple slow-mode branch $\rho(\delta) = 1 + \rho_1 \delta + \rho_2 \delta^2 + O(\delta^3)$ and $v(\delta) = r + \delta v_1 + O(\delta^2)$, together with the alignment conditions $\ell^\top E r = 1$, $Q E r = 0$, and $\ell^\top E Q = 0$ satisfied by isotropic ($E = I_d$, `slowModePerturbation_of_one`) and slow-aligned rank-one ($E = r \ell^\top$, `slowModePerturbation_of_vecMulVec`) drift perturbations, are stated explicitly so the coefficients $\rho_1 = 1/\gamma$ and $\rho_2 = \ell^\top(\mathcal{N}_2 + H G Q H)r / \gamma^3$ are uniquely determined.

## Source & Attribution

- **Title**: *Memory compression and physical state augmentation favor different AMOC prediction tasks*
- **Author(s)**: Mauricio Herrera-Marín
- **Copyright**: Copyright © 2026 Mauricio Herrera-Marín (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.28468 (`arXiv:2607.28468v1`); arXiv physics.ao-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
