# Formalization of *Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection*

This directory contains a complete Lean 4 formalization of the mathematical definitions, distributed primal-dual algorithms, Chebyshev communication-acceleration scheme, repaired convergence rate and communication-complexity theorems, and source-statement counterexamples from `arXiv:2602.22670v1`, placed strictly inside `namespace Papers.arxiv_2602_22670` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical statement discrepancies and downstream hypotheses identified while formalizing Zichong Ou and Jie Lu, *"Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection"*, `arXiv:2602.22670v1` (`root.tex`). Every refuted source claim is accompanied by a compiling counterexample on genuine multi-agent Euclidean carriers and graph Laplacians under the paper's standing assumptions, together with an amended theorem proved under standard Lean axioms.

### 1. Subspace Invariance in the Primal–Dual Variable Transformation

- **Source location**: Section 3.1, equations (10)–(15) (`root.tex`, lines 257–272).
- **Note**: The paper introduces $\mathbf{d}^k = \frac{1}{\rho}(\mathbf{L}^{1/2})^\dagger \mathbf{v}^k$ and $\hat{\mathbf{d}}^k = \frac{1}{\rho}(\mathbf{L}^{1/2})^\dagger \hat{\mathbf{v}}^k$ and states that $\mathbf{d}^k, \hat{\mathbf{d}}^k \in \mathcal{S}^\perp$ for all $k \ge 0$ is guaranteed by initializing $\mathbf{d}^0, \hat{\mathbf{d}}^0 \in \mathcal{S}^\perp$. Because $\hat{\mathbf{d}}^{k+1} = \hat{\mathbf{d}}^k + \mathbf{x}^{k+1}$ and $\mathbf{x}^{k+1}$ need not have zero agent sum, $\hat{\mathbf{d}}^k$ and $\mathbf{d}^k$ leave $\mathcal{S}^\perp$ for $k \ge 1$ whenever the iterates have nonzero consensus mean.
- **Counterexample**: `erratum_variableChange_leaves_consensusOrth` (`Errata.lean`) constructs a two-agent consensus instance with $\mathbf{d}^0 = \hat{\mathbf{d}}^0 = 0 \in \mathcal{S}^\perp$ where $\hat{\mathbf{d}}^1 \notin \mathcal{S}^\perp$ ($\sum_i \hat{d}_i^1 \neq 0$).
- **Formalization**: The identities $\mathbf{L}^{1/2}\mathbf{d}^k = \rho^{-1}\mathbf{v}^k$ and $\mathbf{L}^{1/2}\hat{\mathbf{d}}^k = \rho^{-1}\hat{\mathbf{v}}^k$ hold for all $k \ge 0$, and (10) holds modulo $\mathcal{S}$ (`PrimalDualIter.of_unperturbed_rpp`, `unperturbed_rpp_of_primalDualIter`, and `dhat_eq_pinv_add_consensus` in `Algorithm.lean`).

### 2. Lemma 1: Dual-Difference Identity and Initial Step (`k = 0`)

- **Source location**: Section 4, Lemma 1, equation (29) (`root.tex`, lines 384–391), and Appendix A (`root.tex`, lines 551–575).
- **Note**:
  1. Lemma 1 asserts $\rho\|\mathbf{x}^{k+1}\|_{\mathbf{L}}^2 = \rho\|\mathbf{d}^{k+1} - \mathbf{d}^k\|_{\mathbf{L}}^2$ for all $k \ge 0$. Because $\mathbf{d}^{k+1} - \mathbf{d}^k = (1 + \eta)\mathbf{x}^{k+1} - \eta \mathbf{x}^k$, this equality fails whenever $\eta \neq 0$ and $\mathbf{x}^{k+1} - \mathbf{x}^k \notin \mathcal{S}$.
  2. The Appendix proof subtracts the first-order optimality condition at step $k - 1$ from step $k$ and applies Assumption 4 ($\|\mathbf{e}^k - \mathbf{e}^{k-1}\|^2 \le \sigma_e^2\|\mathbf{x}^k - \mathbf{x}^{k-1}\|^2$), which only holds for $k \ge 1$. At $k = 0$, $\mathbf{x}^{-1}$ is uncoupled from the primal update (22), so the inequality fails even when $\eta = 0$, $\mathbf{G} \succ 0$, and $\mathbf{B} \succ 0$.
- **Counterexamples**: `erratum_lemma1_dual_diff_ne` (showing $\rho\|\mathbf{x}^{k+1}\|_{\mathbf{L}}^2 \neq \rho\|\mathbf{d}^{k+1}-\mathbf{d}^k\|_{\mathbf{L}}^2$ at $k = 0, 1$ for $\eta = 1/4$) and `erratum_lemma1_k_zero` (showing the inequality fails at $k = 0$ for $\eta = 0$) in `Errata.lean`.
- **Formalization**: `repaired_lemma1` (`ConvergenceLemmas.lean`) proves the bound for all $k \ge 1$ under the initialization alignment $\mathbf{L}\mathbf{d}^0 = \mathbf{L}(\hat{\mathbf{d}}^0 + \eta \mathbf{x}^0)$.

### 3. Lemma 2: Privacy-Noise Norm Mismatch and Initial Step (`k = 0`)

- **Source location**: Section 4, Lemma 2, equation (31) (`root.tex`, lines 403–410), and Appendix B (`root.tex`, lines 577–596).
- **Note**:
  1. Like Lemma 1, the bound invokes Lemma 1 and Assumption 4 at step $k$, so it applies for $k \ge 1$ rather than $k = 0$.
  2. In Appendix B (`root.tex`, lines 587–588), Young's inequality is applied to $-\langle \rho\mathbf{L}\mathbf{e}^k, \mathbf{x}^{k+1} - \mathbf{x}^k\rangle$ to produce $\frac{\sigma_e}{2}\|\mathbf{x}^{k+1} - \mathbf{x}^k\|_{\rho\mathbf{L}}^2 + \frac{1}{2}\|\mathbf{x}^k - \mathbf{x}^{k-1}\|_{\sigma_e \rho \mathbf{L}}^2$, implicitly bounding $\|\mathbf{e}^k\|_{\mathbf{L}}^2$ by $\sigma_e^2\|\mathbf{x}^k - \mathbf{x}^{k-1}\|_{\mathbf{L}}^2$ instead of $\sigma_e^2\|\mathbf{x}^k - \mathbf{x}^{k-1}\|^2$. Since $\lambda_1^{\mathbf{L}} \le 1$ only gives $\|\mathbf{e}^k\|_{\mathbf{L}}^2 \le \sigma_e^2\|\mathbf{x}^k - \mathbf{x}^{k-1}\|^2$, the $\mathbf{L}$-weighted previous-step penalty is too small.
- **Counterexamples**: `erratum_lemma2_k_zero` and `erratum_lemma2_k_one_RppAlg1` (`Errata.lean`).
- **Formalization**: `repaired_lemma2` (`ConvergenceLemmas.lean`) introduces the coercivity margin $q(\eta) = \frac{1}{2} - |\eta|$ and noise multiplier $\mu_e = \sigma_e^2 / q(\eta)$ (`coeffQ`, `coeffMuE`), replacing the $\mathbf{L}$-weighted noise term by $\mu_e \rho \|\mathbf{x}^k - \mathbf{x}^{k-1}\|^2$.

### 4. Lemma 3: Potential Function Sign, Initial Step (`k = 0`), and Matrix LMI

- **Source location**: Section 4, equations (32)–(36) and Lemma 3 (`root.tex`, lines 416–435), and Appendix C (`root.tex`, lines 610–683).
- **Note**:
  1. In (32), the potential $P^{k+1}$ uses the coefficient $\frac{5}{2}(2 + \eta)d_1\kappa$ on $\|\mathbf{x}^{k+1} - \mathbf{x}^k\|_{\mathbf{B}^{-1}}^2$ and $-\frac{\eta\rho}{2}\|\mathbf{x}^{k+1}\|_{\mathbf{L}}^2$. When $\eta < 0$, $2 + \eta < 2 + [\eta]_+$, which leaves an uncompensated positive remainder in Appendix C (lines 674–678), while the $-\frac{\eta\rho}{2}$ term cancels $(1 + \frac{\eta}{2})\rho\|\mathbf{x}^{k+1}\|_{\mathbf{L}}^2$ down to $\rho\|\mathbf{x}^{k+1}\|_{\mathbf{L}}^2$ rather than adding to it.
  2. Because Lemma 3 depends on Lemmas 1 and 2, $P^{k+1} \le P^k$ holds for $k \ge 1$ rather than $k = 0$.
  3. Carrying the repaired $\mu_e \rho \|\mathbf{x}^k - \mathbf{x}^{k-1}\|^2$ term from Lemma 2 adds $2\mu_e\rho$ to the scalar identity coefficient in the matrix LMI (35). Without $2\mu_e\rho$, $P^2 > P^1$ can occur even when (33)–(35) hold.
- **Counterexamples**: `erratum_lemma3_k_zero_RppAlg1` and `erratum_lemma3_k_one` (`Errata.lean`).
- **Formalization**: `potentialSeq` and `repaired_lemma3` (`ConvergenceLemmas.lean`) use $2 + \max(\eta, 0)$ in the $\mathbf{B}^{-1}$ potential weight and include $2\mu_e\rho$ in the matrix LMI, proving monotone descent for all $k \ge 1$.

### 5. Lemma 4: Lower Boundedness of Non-Consensus Objectives

- **Source location**: Section 4, Lemma 4, equation (37) (`root.tex`, lines 442–448), and Appendix D (`root.tex`, lines 685–725).
- **Note**: Appendix D (`root.tex`, line 694) asserts $\hat{f}(\mathbf{x}) := \tilde{f}(\mathbf{x}) - f^* \ge 0$ for arbitrary $\mathbf{x} \in \mathbb{R}^{Nd}$. Assumption 2 only bounds $f(x) = \sum_i f_i(x)$ on consensus vectors; for non-consensus $\mathbf{x}$, $\tilde{f}(\mathbf{x}) = \sum_i f_i(x_i)$ can be strictly less than $f^*$ (for instance, $f_1(x) = x$, $f_2(x) = -x$ has $f^* = 0$ while $\tilde{f}(x_1, x_2) = x_1 - x_2$ is unbounded below).
- **Formalization**: `repaired_lemma4_ge_optVal` (`ConvergenceLemmas.lean`) avoids assuming $\tilde{f}(\mathbf{x}) \ge f^*$ pointwise by comparing $\tilde{f}(\mathbf{x}^{m+1})$ to $f(\bar{x}^{m+1}) \ge f^*$ via $\bar{M}$-smoothness and using the first-order optimality relation $\mathbf{J}\nabla\tilde{f}(\mathbf{x}^{m+1}) + \mathbf{J}\mathbf{B}(\mathbf{x}^{m+2} - \mathbf{x}^{m+1}) + \mathbf{J}\mathbf{r}^{m+1} = 0$ to absorb the linear cross-term into the potential telescoping sum.

### 6. Theorem 1: Parameter Feasibility Rules and Rate Constants

- **Source location**: Section 4, equations (38)–(42) and Theorem 1 (`root.tex`, lines 454–474), and Appendix E (`root.tex`, lines 727–773).
- **Note**:
  1. In Appendix E (`root.tex`, line 732), the paper claims $\lambda_N^{\mathbf{B}} = \frac{1}{\alpha}$ and $\lambda_1^{\mathbf{B}} = \frac{2}{\alpha} - \rho$ from $\lambda_i^{\mathbf{B}} = \frac{1}{\alpha - \beta \lambda_i^{\mathbf{L}}} - \rho\lambda_i^{\mathbf{L}}$ with $\beta = \alpha / 2$. Since $\lambda \mapsto (\alpha - \frac{\alpha}{2}\lambda)^{-1} - \rho\lambda$ is convex on $[0, 1]$, its minimum on $[0, 1]$ is $\frac{1}{\alpha}$ only when $\rho \le \frac{1}{2\alpha}$, which is not enforced by (38)–(41).
  2. Equation (40) defines $d_3 = \frac{(d_2 c + 1)^2}{\Delta^2} - \frac{20c}{3}$ without guaranteeing $d_3 > 0$ (which requires $c > \frac{20\Delta^2}{3 d_2^2}$), and (38)–(41) omit the spectral threshold on $\sigma_e^2$ needed to keep the LMI margin positive when $\sigma_e > 0$.
  3. In Appendix E (`root.tex`, lines 747–750), multiplying the first-order optimality condition (43) by $\mathbf{J}$ omits $\mathbf{J}\mathbf{r}^k$, dropping the gradient-noise term $2\|\mathbf{r}^k\|^2$ (which contributes $\frac{1}{\alpha}$ to the $\frac{8}{\alpha}$ coefficient for $k \ge 2$ and $2\sigma_r^2\alpha\|\mathbf{x}^1\|^2$ at $k = 1$), and line 764 writes $2 + [\eta]_+$ in place of $(2 + [\eta]_+)c$.
- **Counterexample**: `erratum_theorem1_params_and_rate` (`Errata.lean`) exhibits parameters satisfying every inequality in (38)–(41) with $\mathbf{G} \succ 0$ where $\mathbf{B}$ is indefinite and the stated bound (42) fails at $T = 3$.
- **Formalization**: `exists_repaired_params`, `repairedC1`, `repairedC2`, and `repaired_theorem1` (`ConvergenceRate.lean`) enforce $\rho \le (2\alpha)^{-1}$, the spectral threshold on $\sigma_e^2$, and the amended constants $C_1, C_2$.

### 7. Oracle A and Lemma 5: Boundary `κ_P = 1` and Spectrum Normalization

- **Source location**: Section 3.3 (`root.tex`, lines 348–375), Section 4, Lemma 5 (`root.tex`, lines 481–486), and Appendix F (`root.tex`, lines 775–802).
- **Note**:
  1. For graphs whose consensus matrix has a single distinct nonzero eigenvalue ($\kappa_{\mathbf{P}} = 1$, such as the complete graph $K_3$), $c = \frac{\kappa_{\mathbf{P}} + 1}{\kappa_{\mathbf{P}} - 1}$ divides by zero and $\tau = \lceil\sqrt{\kappa_{\mathbf{P}}}\rceil = 1 < 2$. Thus $1 < \kappa_{\mathbf{P}}$ is required.
  2. Section 3.3 (`root.tex`, line 352) normalizes by the largest eigenvalue ($\lambda_1^{\mathbf{H}} = 1$), whereas Appendix F (`root.tex`, line 776) assumes the nonzero spectrum of $\mathbf{H}$ lies in $[1 - c_1^{-1}, 1 + c_1^{-1}]$ (corresponding to $\lambda_1^{\mathbf{H}} + \lambda_{N-1}^{\mathbf{H}} = 2$). On $\frac{1}{2}\mathbf{L}(C_4)$ (eigenvalues $\{2, 1, 1, 0\}$, $\kappa_{\mathbf{P}} = 2$, $c = 3$, $\tau = 2$), $P_2(\mathbf{H})$ annihilates the $\lambda = 2$ eigenspace and becomes singular on $\mathcal{S}^\perp$, while on unnormalized $\mathbf{L}(C_4)$ (eigenvalues $\{4, 2, 2, 0\}$, $\kappa_{\mathbf{P}} = 2$), $P_2(\mathbf{H})$ maps $\lambda = 4$ to $-144/17 < 0$ and fails positive semidefiniteness.
  3. Appendix F (`root.tex`, line 784) also writes $c_0^\tau = \left(\frac{\kappa_{\mathbf{P}}-1}{\kappa_{\mathbf{P}}+1}\right)^\tau \le e^{-1}$ in place of $c_0^\tau = \left(\frac{\sqrt{\kappa_{\mathbf{P}}}-1}{\sqrt{\kappa_{\mathbf{P}}}+1}\right)^\tau \le e^{-2}$, though the final constant $\left(\frac{e^{1/2}+e^{-1/2}}{e^{1/2}-e^{-1/2}}\right)^2$ still holds because $\frac{2c_0^\tau}{1+c_0^{2\tau}} \le \frac{2}{e^2 + e^{-2}} < \frac{2}{e + e^{-1}}$.
- **Counterexamples**: `erratum_oracleA_completeGraph_three`, `erratum_lemma5_cycleFour_norm`, and `erratum_lemma5_cycleFour_unnorm` (`ErrataChebyshev.lean`).
- **Formalization**: `repaired_lemma5_sum_norm` and `repaired_lemma5_max_norm` (`Chebyshev.lean`) prove $\kappa_{\mathbf{L}} \le \left(\frac{e^{1/2}+e^{-1/2}}{e^{1/2}-e^{-1/2}}\right)^2$ under $1 < \kappa_{\mathbf{P}}$ for both the symmetric-interval normalization ($\lambda_1^{\mathbf{P}} + \lambda_{N-1}^{\mathbf{P}} = 2$) and the maximum-eigenvalue normalization ($\lambda_1^{\mathbf{P}} = 1$).

### 8. Proposition 1: Downstream Communication Complexity Conditions

- **Source location**: Section 4, Proposition 1 (`root.tex`, lines 494–500).
- **Note**: Because Proposition 1 combines Theorem 1 and Lemma 5 for RPP-CA, the formalized communication complexity bound inherits the amended hypotheses from both results: $1 < \kappa_{\mathbf{P}}$ and spectrum normalization $\lambda_1^{\mathbf{P}} = 1$ (from Oracle A / Lemma 5), together with $|\eta| < \frac{1}{2}$ and the spectral upper bound on $\sigma_e^2$ (from Theorem 1). Deriving the explicit $\mathcal{O}(\bar{M}\sqrt{\kappa_{\mathbf{P}}}/\epsilon)$ scaling with respect to $\bar{M}$ and $\epsilon$ additionally assumes bounded gradient-noise scaling ($\sigma_r \le R \bar{M}$) together with $1 \le \bar{M}$ and $\epsilon \le \bar{M}$.
- **Formalization**: `repaired_proposition1` (`CommunicationComplexity.lean`) establishes the $\mathcal{O}(\sqrt{\kappa_{\mathbf{P}}}/\epsilon)$ communication complexity bound for `RppCaAlg1` under these conditions, `repaired_proposition1_bounded_noise` derives the explicit $\mathcal{O}(\bar{M}\sqrt{\kappa_{\mathbf{P}}}/\epsilon)$ bound under $\sigma_r \le R\bar{M}$, $1 \le \bar{M}$, and $\epsilon \le \bar{M}$, and `proposition1_intended_domain_witness` constructs an explicit nonconvex multi-agent witness on the path graph $P_3$.

## Source & Attribution

- **Title**: *Robust Distributed Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection*
- **Author(s)**: Zichong Ou, Jie Lu
- **Copyright**: Copyright © 2026 Zichong Ou, Jie Lu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.22670 (`arXiv:2602.22670v1`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

- **Axiom footprint**: Every theorem and counterexample in `Papers/arxiv_2602_22670/` is proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Mathematical coverage**:
  - **Section 2 (Problem Formulation)**: Multi-agent Euclidean carrier `AgentVec N d`, local smoothness (`IsLocalSmooth`), lower boundedness (`IsLowerBoundedObj`), consensus matrices (`IsConsensusMatrix`), neighbor sparsity (`IsNeighborSparse`), equivalence between consensus optimization and the Laplacian-constrained reformulation (`IsConsensusMatrix.sInf_stackedObj_eq_optVal`, `IsConsensusMatrix.isMinOn_stackedObj_iff`), and Kronecker Rayleigh inequalities (`Basic.lean`).
  - **Section 3 (Algorithm Development)**: Augmented Lagrangian (`augLag`), linearized proximal primal-dual updates (`PrimalDualIter`), Moore–Penrose pseudoinverse variable change (`PrimalDualIter.of_unperturbed_rpp`, `unperturbed_rpp_of_primalDualIter`, `dhat_eq_pinv_add_consensus`), perturbed RPP (`RppIter`, `RppAlg1`, `PrivacyNoiseCond`), neighbor-sparse distributed realization (`rppPrimalStep_iff_distributed`), and Chebyshev acceleration (`caccBSeq`, `caccSSeq`, `caccOutput`, `rppCaStep_iff_rppStep`) (`Algorithm.lean`, `Chebyshev.lean`).
  - **Section 4 (Convergence Analysis)**: Repaired Lyapunov potential (`potentialSeq`), amended Lemmas 1–4 (`repaired_lemma1`, `repaired_lemma2`, `repaired_lemma3`, `repaired_lemma4`), repaired Chebyshev eigengap bound (`repaired_lemma5_sum_norm`, `repaired_lemma5_max_norm`), repaired parameter feasibility (`exists_repaired_params`), repaired `O(1 / T)` sublinear convergence rate (`repaired_theorem1`), repaired `O(M̄ √κ_P / ε)` communication complexity (`repaired_proposition1`, `repaired_proposition1_bounded_noise`), and intended-domain nonconvex multi-agent witnesses (`theorem1_intended_domain_witness`, `proposition1_intended_domain_witness`) (`ConvergenceLemmas.lean`, `ConvergenceRate.lean`, `CommunicationComplexity.lean`).
  - **Section 5 (Numerical Experiment)**: Empirical simulation figures (`simulation/iter.eps` and `simulation/comm.eps`, omitted from the arXiv source archive) are outside the formal theorem scope; non-vacuity of the main theorems on genuine smooth nonconvex multi-agent objectives is established via `theorem1_intended_domain_witness` and `proposition1_intended_domain_witness`.
  - **Formalization notes & Counterexamples**: Compiling counterexamples on genuine multi-agent Euclidean carriers and graph Laplacians for every statement discrepancy in `arXiv:2602.22670v1` are documented in `## Formalization Notes` and proved in `ErrataHelpers.lean`, `Errata.lean`, and `ErrataChebyshev.lean`.

## Module Map

- [`Papers/arxiv_2602_22670.lean`](Papers/arxiv_2602_22670/): Umbrella module re-exporting all formalization submodules.
- [`Basic.lean`](Papers/arxiv_2602_22670/Basic.lean): Multi-agent spaces, consensus subspaces, local smoothness, consensus matrix characterization, problem equivalence, neighbor sparsity, and Kronecker weighted-norm Rayleigh bounds.
- [`Algorithm.lean`](Papers/arxiv_2602_22670/Algorithm.lean): Preconditioning and proximal operators (`matG`, `matB`, `matJ`), spectral bounds, pseudoinverse identities, augmented Lagrangian, primal-dual equivalence, privacy noise conditions (`PrivacyNoiseCond`), `RppAlg1`, and distributed updates.
- [`Chebyshev.lean`](Papers/arxiv_2602_22670/Chebyshev.lean): Distributed Chebyshev acceleration (`CACC`), filter polynomials, RPP-CA step equivalence, scalar Chebyshev/exponential estimates, and amended Lemma 5 eigengap bounds.
- [`ConvergenceLemmas.lean`](Papers/arxiv_2602_22670/ConvergenceLemmas.lean): Step-difference sequence `wSeq`, repaired coefficients (`coeffD1`, `coeffQ`, `coeffMuE`, `coeffD2`), Lyapunov potential `potentialSeq`, and amended Lemmas 1–4.
- [`ConvergenceRate.lean`](Papers/arxiv_2602_22670/ConvergenceRate.lean): Repaired parameter selections (`repairedTheta`, `repairedMargin`, `repairedRhoMin`, `exists_repaired_params`), LMI and condition-number feasibility, and amended Theorem 1 (`repaired_theorem1`).
- [`CommunicationComplexity.lean`](Papers/arxiv_2602_22670/CommunicationComplexity.lean): `RppCaIter`, `RppCaAlg1`, equivalence with `RppAlg1`, amended Proposition 1 (`repaired_proposition1`, `repaired_proposition1_bounded_noise`), and nonconvex multi-agent non-vacuity witnesses (`theorem1_intended_domain_witness`, `proposition1_intended_domain_witness`).
- [`ErrataHelpers.lean`](Papers/arxiv_2602_22670/ErrataHelpers.lean): Two-agent symmetric Laplacian algebra (`twoAgentLap`, `twoAgentMat`), trajectory constructors, and the paper's literal potential (`paperPotential`).
- [`Errata.lean`](Papers/arxiv_2602_22670/Errata.lean): Counterexamples for the variable transformation (`d̂^k ∈ S^⊥`), Lemmas 1–3 (`k = 0` and `k = 1`), and Theorem 1 parameter rules and sublinear bound.
- [`ErrataChebyshev.lean`](Papers/arxiv_2602_22670/ErrataChebyshev.lean): Counterexamples for Oracle A (`κ_P = 1` on `K_3`) and Lemma 5 (missing spectrum normalization on normalized and unnormalized `C_4` Laplacians).
