# Equilibrium Stability for a Continuous Time Scale with Discrete Uniform Gaps

Formalization in Lean 4 of Douglas R. Anderson, *"Equilibrium stability for a continuous time scale with discrete uniform gaps"* (`arXiv:2606.02635`).

## Formalization Notes

The following minor mathematical slips in `Equilibrium-DashGap.tex` (`arXiv:2606.02635`) were identified and resolved during formalization:

1. **Section 3, Figure 1 caption (line 372)**:
   - *Source text*: States $\rho = \frac{-1}{e^2}$ at the bifurcation point $\alpha = \beta = 1$, $\phi = \pi$, $\lambda = -2$.
   - *Correction*: In Eq. (3.1), $\rho > 0$ denotes the modulus of $(1 + \beta\lambda)e^{\alpha\lambda} = \rho e^{i\phi}$. At $\alpha = \beta = 1$ and $\lambda = -2$, $(1 + (-2))e^{-2} = -e^{-2} = e^{-2} e^{i\pi}$, so $\rho = e^{-2} > 0$ and $\phi = \pi$. Formalized in `Papers.arxiv_2606_02635.deltaLambertParam_bifurcation_witness` (`Papers/arxiv_2606_02635/ComplexEquilibrium.lean`).

2. **Section 4, Theorem 4.3(3) statement and proof (lines 476–480 and 548–556)**:
   - *Source text*: Theorem 4.3(3) lists only $\operatorname{Re}(\lambda) < 0$ and $\operatorname{Re}(\lambda) > 0$ when $0 < \rho < 1$, omitting the boundary case $\operatorname{Re}(\lambda) = 0$ (whereas Theorem 4.3(2) explicitly includes $K = \frac{\rho(\beta+\alpha)}{\rho - 1}$ for $\operatorname{Re}(\lambda) = 0$ when $\rho > 1$). In addition, the proof of Theorem 4.3(3) writes $\operatorname{Re}(\lambda) < 0$ globally—which fails on the real subinterval $\lambda \in (\widehat{\lambda}_0, \widehat{\lambda}_{-1}) \subset (1/\beta, \infty)$ where $\operatorname{Re}(\lambda) > 0$ as well as when $\operatorname{Re}(\lambda) = 0$—and drops a negative term in the reversed direction when bounding $|x(0) - \phi(0)|$.
   - *Correction*: For $0 < \rho < 1$, the sharp Hyers–Ulam constant is
     $$K = \begin{cases} \dfrac{\rho^2 \beta + \alpha - \rho(\alpha + \beta)}{|\operatorname{Re}(\lambda)|(1 - \rho)}, & \operatorname{Re}(\lambda) \neq 0, \\[6pt] \dfrac{\alpha + \rho\beta}{1 - \rho}, & \operatorname{Re}(\lambda) = 0, \end{cases}$$
     and the proof splits by the sign of $\operatorname{Re}(\lambda)$, choosing $x(0) = \phi(0)$ when $\operatorname{Re}(\lambda) < 0$ (where $|\widehat{e}_{\lambda}(t,0)| \to 0$) and $x(0) = \phi(0) - \varepsilon C_0$ when $\operatorname{Re}(\lambda) \ge 0$ (where $|\widehat{e}_{\lambda}(t,0)|$ is bounded below by $1$ or $e^{-\alpha\operatorname{Re}(\lambda)}$). Formalized in `Papers.arxiv_2606_02635.theorem_4_3_lt_one` (`Papers/arxiv_2606_02635/ComplexHyersUlam.lean`).

3. **Section 4, Theorem 4.4 proof (line 579)**:
   - *Source text*: In the case $1 - \beta\lambda < 0$, the proof writes $\rho = (1 - \beta\lambda)^{-1} e^{-\alpha\lambda}$ instead of $\rho = (\beta\lambda - 1)^{-1} e^{\alpha\lambda}$ (note that $(1 - \beta\lambda)^{-1} e^{-\alpha\lambda} < 0$ when $1 - \beta\lambda < 0$, whereas $\rho = |(1 - \beta\lambda)^{-1} e^{\alpha\lambda}| = (\beta\lambda - 1)^{-1} e^{\alpha\lambda} > 0$).
   - *Correction*: Using $\rho = (\beta\lambda - 1)^{-1} e^{\alpha\lambda} > 0$, the algebraic substitution into Theorem 4.3 yields the stated constant $\widehat{K}_{\mathbb{R}}$ in Theorem 4.4 verbatim. Formalized in `Papers.arxiv_2606_02635.theorem_4_4_neg_one_sub` (`Papers/arxiv_2606_02635/RealHyersUlam.lean`).

## Source & Attribution

- **Title**: *Equilibrium stability for a continuous time scale with discrete uniform gaps*
- **Author(s)**: Douglas R. Anderson
- **Copyright**: Copyright © 2026 Douglas R. Anderson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.02635 (`arXiv:2606.02635`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, examples, remarks, and theorems in Sections 1–4 of `Equilibrium-DashGap.tex` are formalized in Lean 4.

## Module Map

- `Papers/arxiv_2606_02635.lean`: Public root module re-exporting all formalization modules for `arXiv:2606.02635`.
- `Papers/arxiv_2606_02635/TimeScale.lean`: Periodic dash-gap time scale $\mathbb{P}_{\alpha,\beta} = \bigcup_{k \in \mathbb{N}} [k(\alpha+\beta), k(\alpha+\beta)+\alpha]$ ($\alpha, \beta > 0$), topological properties, step index and offset coordinates, and Hilger forward ($\sigma$) and backward ($\rho$) jump operators.
- `Papers/arxiv_2606_02635/DeltaCalculus.lean`: Hilger delta derivative $x^{\Delta}$, delta exponential $e_{\lambda}(\cdot, 0)$, step-base multiplier $(1+\beta\lambda)e^{\alpha\lambda}$, and uniqueness of solutions to $x^{\Delta}(t) = \lambda x(t)$.
- `Papers/arxiv_2606_02635/NablaCalculus.lean`: Hilger nabla derivative $x^{\nabla}$ on $\mathbb{P}_{\alpha,\beta}$ (left-hand derivative on $(\tau_k, \tau_k+\alpha]$ and backward difference $(x(\tau_k)-x(\tau_{k-1}+\alpha))/\beta$ at left dash endpoints $\tau_k$ for $k \ge 1$).
- `Papers/arxiv_2606_02635/NablaExp.lean`: Hilger nabla exponential $\widehat{e}_{\lambda}(\cdot, 0)$ for $\lambda \neq 1/\beta$, nabla step-base multiplier $(1-\beta\lambda)^{-1}e^{\alpha\lambda}$, quotient rule, and uniqueness of solutions to $x^{\nabla}(t) = \lambda x(t)$.
- `Papers/arxiv_2606_02635/Defs.lean`: Lyapunov equilibrium stability, asymptotic stability, and instability definitions for both delta and nabla dynamic equations, step-base modulus characterizations, and nabla Hyers–Ulam stability (`HasNablaHUSConstant`, `IsNablaHyersUlamStable`, `IsBestNablaHUSConstant`).
- `Papers/arxiv_2606_02635/RealEquilibrium.lean`: Section 2 real eigenvalue stability classifications for delta (Theorem 2.1) and nabla (Theorem 2.5) equations across small-gap ($\beta < \alpha / W_0(e^{-1})$), critical-gap ($\beta = \alpha / W_0(e^{-1})$), and large-gap ($\beta > \alpha / W_0(e^{-1})$) regimes, Example 2.2, and small-dash ($\alpha \to 0^+$, $\alpha = 0$) limit behavior (Remarks 2.3 and 2.6).
- `Papers/arxiv_2606_02635/ComplexEquilibrium.lean`: Section 3 branch-indexed complex Lambert $W_z$ ($z \in \mathbb{Z}$) parameterizations of $\mathbb{C} \setminus \{-1/\beta\}$ and $\mathbb{C} \setminus \{1/\beta\}$ and complex equilibrium stability classifications for delta (Theorem 3.1) and nabla (Theorem 3.3) equations, plus the $\alpha = \beta = 1$, $\lambda = -2$ bifurcation witness from Figure 1.
- `Papers/arxiv_2606_02635/NablaIntegral.lean`: Hilger nabla integral $\int_0^t g(s)\,\nabla s$ on $\mathbb{P}_{\alpha,\beta}$, fundamental theorem of nabla calculus, and variation-of-parameters representation for $x^{\nabla}(t) - \lambda x(t)$.
- `Papers/arxiv_2606_02635/ComplexHyersUlam.lean`: Section 4 closed-form majorant integrals and complex nabla Hyers–Ulam stability across $\rho = 1$, $\rho > 1$, and $0 < \rho < 1$ (Theorem 4.3).
- `Papers/arxiv_2606_02635/RealHyersUlam.lean`: Section 4 real specialization of the complex Hyers–Ulam constants (Theorem 4.4) and sharp real nabla Hyers–Ulam stability across all three gap-size regimes (Theorem 4.2).
- `PaperLib/Analysis/SpecialFunctions/ComplexLambertW.lean`: Reusable, paper-independent multi-branch complex Lambert $W$ function $W_z(w)$ ($z \in \mathbb{Z}$) and its functional equation $W_z(w) e^{W_z(w)} = w$.
