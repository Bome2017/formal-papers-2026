# Energy-Rate Equidistribution for Adaptive SSAV–BDF2 Integration of Gradient Flows

Lean 4 formalization (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of the
analytical theory, adaptive step-size controller, energy-stability bounds, and variable-step
convergence results of `arXiv:2610.30454v1`.

## Formalization Notes

Two statement discrepancies noted while formalizing Suki Shergill and JF Williams,
*"Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows"*
(`arXiv:2610.30454v1`):

### 1. Leading Step-Ratio Factor in the Discrete Energy-Rate Estimator (§3.2.1)

In Section 3.2.1 (following equation `(eq:rate-estimator)`), the preprint remarks:

> *"Note that $D_n = |\dot{E}(t_n)| + \mathcal{O}(h)$ by Proposition 1. Hence all the same bounds
> follow with only modified constants."*

Across two consecutive unequal steps $\Delta t_{n-2} > 0$ and
$\Delta t_{n-1} = \rho_{n-1}\Delta t_{n-2} > 0$, Proposition 1 gives
$$E_{\mathrm{sym}}^n = E(u(t_n)) + \tfrac{1}{2}\Delta t_{n-1}\dot{E}(t_n) + \mathcal{O}(\Delta t_{n-1}^2), \qquad
E_{\mathrm{sym}}^{n-1} = E(u(t_{n-1})) + \tfrac{1}{2}\Delta t_{n-2}\dot{E}(t_{n-1}) + \mathcal{O}(\Delta t_{n-2}^2).$$
Subtracting and dividing by $\Delta t_{n-1}$ yields
$$\frac{E_{\mathrm{sym}}^n - E_{\mathrm{sym}}^{n-1}}{\Delta t_{n-1}}
  = \left(\frac{3}{2} - \frac{1}{2 \rho_{n-1}}\right)\dot{E}(t_n) + \mathcal{O}(\Delta t_{n-1}).$$

- **Formalized general expansion**: `Papers.arxiv_2610_30454.abs_discreteSymEnergyRate_expansion_le` and
  `Papers.arxiv_2610_30454.abs_discreteSymEnergyRate_trajectory_expansion_le` in
  `Papers/arxiv_2610_30454/EnergyEquidistribution.lean`.
- **Affine witness**: `Papers.arxiv_2610_30454.discreteSymEnergyRate_affine_eq` shows that for $E(x) = -x$ on
  $u^{n-2} = 0, u^{n-1} = h, u^n = (1 + \rho) h$ ($h, \rho > 0$), the discrete estimator equals
  $\left|\frac{3}{2} - \frac{1}{2\rho}\right|$ identically for all $h > 0$ (for example, $\frac{5}{4}$
  when $\rho = 2$, whereas $|\dot{E}| = 1$).
- **Formalized statement**: Under quasi-uniform step ratios $|\rho_{n-1} - 1| \le C_\rho \Delta t_{n-1}$,
  the prefactor $\left|\frac{3}{2} - \frac{1}{2\rho_{n-1}}\right|$ equals $1 + \mathcal{O}(\Delta t_{n-1})$,
  recovering $D_n = |\dot{E}(t_n)| + \mathcal{O}(\Delta t_{n-1})$ literally (`abs_discreteSymEnergyRate_trajectory_expansion_le`).
  For general bounded ratios $\rho_{n-1} \ge \rho_{\min} > \frac{1}{3}$, the prefactor stays positive
  and bounded in $[\frac{3}{2} - \frac{1}{2\rho_{\min}}, \frac{3}{2})$, so all monitor bounds remain
  valid with modified constants as noted in the second sentence.

### 2. Mesh-Map Regularity for the $\mathcal{O}(N^{-2})$ Remainder in Asymptotic Minimax Equidistribution (§3.2)

In Section 3.2 (`\label{prop:equidist-optimal}`, `main.tex` lines
572–607), Proposition 2 assumes that the strictly increasing mesh map $t : [0, 1] \to [0, T]$ with
$t(0) = 0$ and $t(1) = T$ is $C^1([0, 1])$, and asserts the discrete asymptotic expansion
$$\max_n |E_{\mathrm{sym}}^n - E(u(t_n))|
  = \frac{1}{2N}\|g(t(\xi)) t'(\xi)\|_{L^\infty(0,1)} + \mathcal{O}(N^{-2})$$
from the preceding Taylor step expansion $\Delta t_n = \frac{1}{N} t'(\xi_n) + \mathcal{O}(N^{-2})$.

When $t$ is only $C^1([0, 1])$ (so $t'$ has a modulus of continuity slower than Lipschitz, such as
$t'(\xi) = \frac{3}{2} - \frac{3}{4}\sqrt{\xi}$), the difference quotient remainder
$t(\xi_n) - t(\xi_{n-1}) - \frac{1}{N}t'(\xi_n)$ decays as $o(N^{-1})$ rather than $\mathcal{O}(N^{-2})$,
and the discrete maximum discrepancy converges at leading order as $N \max_n |E_{\mathrm{sym}}^n - E(u(t_n))| \to \frac{1}{2}\|g(t(\xi))t'(\xi)\|_{L^\infty(0,1)}$ without necessarily admitting an $\mathcal{O}(N^{-2})$ remainder bound.

- **Hilbert-space counterexample**: `Papers.arxiv_2610_30454.not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness`
  in `Papers/arxiv_2610_30454/DiscreteEquidistribution.lean` constructs, on any nontrivial real
  inner product space $H$, a smooth gradient flow $u'(s) = -\nabla E(u(s))$ on $[0, 1]$ with
  $|\dot{E}(s)| = 1 > 0$ and a $C^1$ strictly increasing map $t(\xi) = \frac{3}{2}\xi - \frac{1}{2}\xi^{3/2}$
  ($t(0) = 0$, $t(1) = 1$) for which the discrepancy gap is bounded below by a positive multiple of
  $N^{-3/2}$ along square step counts $N = m^2$, disproving any $\mathcal{O}(N^{-2})$ bound.
- **Amended statements**:
  - Under $C^1$ strictly increasing mesh maps $t$, the sharp leading-order asymptotic limit
    $N \max_{1 \le n \le N} |E_{\mathrm{sym}}^n - E(u(t_n))| \to \frac{1}{2}\|g(t)t'\|_{L^\infty(0,1)}$
    holds unconditionally (`Papers.arxiv_2610_30454.tendsto_mul_maxSymEnergyDiscrepancy`).
  - Under $C^2$ mesh maps $t$, the full $\mathcal{O}(N^{-2})$ remainder estimate holds both for
    general $C^2$ meshes (`Papers.arxiv_2610_30454.exists_maxSymEnergyDiscrepancy_sub_le_inv_sq`) and for the
    optimal equidistributing mesh map `equidistMeshMap`, which automatically inherits $C^2$
    regularity when $E \circ u \in C^2([0, T])$ and $\dot{E} < 0$, achieving
    $\frac{E(u(0)) - E(u(T))}{2N} + \mathcal{O}(N^{-2})$
    (`Papers.arxiv_2610_30454.exists_maxSymEnergyDiscrepancy_equidistMeshMap_sub_le`).

## Source & Attribution

- **Title**: *Energy-rate equidistribution for adaptive SSAV--BDF2 integration of gradient flows*
- **Authors**: Suki Shergill and JF Williams (Department of Mathematics, Simon Fraser University)
- **Copyright**: Copyright © 2026 Suki Shergill and JF Williams, retained under Creative Commons
  Attribution 4.0 International (CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2610.30454> (`arXiv:2610.30454v1`, submitted 21 October 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`,
  <https://creativecommons.org/licenses/by/4.0/>; full legal code at
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided without warranties of any kind per Section 5 of CC BY 4.0
  (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2610_30454/`, the
  umbrella module `Papers/arxiv_2610_30454.lean`, and the companion documentation `README.md` and
  `## Formalization Notes` are an AI-generated formalization adapted from `arXiv:2610.30454v1`, translating and
  verifying the mathematical definitions, propositions, corollaries, and proofs in Lean 4. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all analytical definitions, propositions, corollaries, algorithmic
properties, and convergence theorems in Sections 1–4 of `arXiv:2610.30454v1`, as well as the
1D periodic free-energy functionals, Gateaux variational derivatives, smooth mass-preserving PDE
dissipation laws, and benchmark initial profiles for the four phase-field models in Section 5,
built over reusable variable-step two-step backward differentiation formula ($\mathrm{vBDF}2$)
infrastructure in `PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Basic` and
`PaperLib.NumericalAnalysis.TimeIntegration.VariableStepBDF.Convergence` under standard Lean
axioms:

1. **Reusable Variable-Step $\mathrm{BDF}2$ Theory
   (`PaperLib/NumericalAnalysis/TimeIntegration/VariableStepBDF/{Basic,Convergence}.lean`)**:
   variable-step $\mathrm{BDF}2$ weights $\alpha_0(\rho), \alpha_1(\rho), \alpha_2(\rho)$, linear
   extrapolation $\bar{u}^n = (1 + \rho) u^n - \rho u^{n-1}$, second-order exactness on quadratic
   polynomials, Fréchet $O(\Delta t^3)$ local truncation error on arbitrary normed spaces,
   exact zero-stability root bound $\vartheta(\rho) = \frac{\rho^2}{1 + 2\rho} < 1 \iff
   \rho < 1 + \sqrt{2}$ with divergent counterexample at $\rho = 1 + \sqrt{2}$, discrete Lyapunov
   energy propagation, and variable-step implicit Lipschitz error propagation.
2. **Continuous Gradient Flows, SAV Reformulation, and SSAV–$\mathrm{vBDF}2$ Solvability
   (`Papers/arxiv_2610_30454/SAVGradientFlow.lean`, `SAVDefectBounds.lean`)**:
   abstract real Hilbert-space gradient flows $u_t = \mathcal{M}\mu(u)$ with $\mu(u) =
   \mathcal{L} u + G(u)$, exact free-energy dissipation $\frac{\mathrm{d}}{\mathrm{d}t} E(u(t)) =
   \langle \mu(t), \mathcal{M}\mu(t)\rangle \le 0$, linear mass conservation, exact SAV
   equivalence and unconditional SAV energy dissipation, Sherman–Morrison rank-one scalar
   elimination for the coupled SSAV–$\mathrm{vBDF}2$ step, unique solvability in small-step
   Neumann, arbitrary-step dissipative, and commuting-operator regimes, coupled $(u, w)$ defect
   estimates, $\mathrm{BDF}1$ starter $O(\Delta t_0^2)$ accuracy, and a concrete non-stationary
   realization on $\ell^2(\mathbb{N}, \mathbb{R})$.
3. **Symmetric Energy, Equidistribution, and Adaptive Monitors
   (`Papers/arxiv_2610_30454/EnergyEquidistribution.lean`, `Equidistribution.lean`,
   `DiscreteEquidistribution.lean`)**:
   practical symmetric energy $E_{\mathrm{sym}}(u^n, u^{n-1}) = \frac{1}{2}(E(u^n) +
   E(2 u^n - u^{n-1}))$, Fréchet $C^2$ and $C^3$ Taylor expansion, energy–dissipation linkage along
   $C^2$ trajectories, continuous De Boor equidistribution and minimax optimality on $[0, 1] \to [0, T]$
   bridged to `NumericalAnalysis.equidistPhysMap` with benchmark exponential and hyperbolic-tangent
   histories, discrete $O(N^{-2})$ minimax expansion under $C^2$ meshes and $o(N^{-1})$ limit under
   $C^1$ meshes alongside a Hilbert-space $C^1$-mesh counterexample, crossover and uniform local
   discrepancy bounds for the combined $|\dot{E}|$ and $\sqrt{|\dot{E}|}$ monitor, equivalence
   with the regularized arclength step rule, and the two-step asymptotic expansion of the discrete
   rate estimator $D_n$.
4. **Adaptive Controller, Energy Stability, and Global $O(\Delta t_{\max}^2)$ Convergence
   (`Papers/arxiv_2610_30454/AdaptiveController.lean`, `L2Convergence.lean`)**:
   box-and-ratio step clamping, rejection floor $\max(\Delta t_{\min}, \rho_{\min}\Delta t_{n-1})$,
   Archimedean finite termination of step halving, practical symmetric-energy monotonicity,
   non-accumulating uniform physical energy bound, per-step physical quasi-monotonicity with
   quadratic sharpness witness, global $O(\Delta t_{\max}^2)$ convergence on variable meshes with
   $\rho_n \in [\rho_{\min}, \rho_{\max}] \subset (0, 1 + \sqrt{2})$, and both quadratic and
   globally Lipschitz logarithmic non-uniform geometric-mesh realizations ($\rho = 3/2$) in
   $\ell^2(\mathbb{N}, \mathbb{R})$, culminating in the unconditional joint inhabitation witness
   `l2_log_nonuniform_ssavvBDF2_inhabited`.
5. **Phase-Field Gradient-Flow Models (`Papers/arxiv_2610_30454/PhaseFieldModels.lean`)**:
   periodic 1D free-energy functionals, Gateaux variational derivatives, smooth mass-preserving PDE
   energy dissipation laws, non-constant cosine chemical-potential witnesses, and benchmark 2D
   initial conditions for the Cahn–Hilliard, Ohta–Kawasaki, Phase–Field Crystal, and Functionalized
   Cahn–Hilliard models.

Sections 4.4 and 5 also report empirical 2D/3D pseudo-spectral FFT simulation benchmarks and
numerical plots rather than formal mathematical theorems.

## Module Overview & Source Correspondence

| Source section / label (`arXiv:2610.30454v1`) | Mathematical content | Lean module & main declarations |
| --- | --- | --- |
| §1 (`eq:gradient_flow`), §2.1 | Hilbert-space gradient flow, energy dissipation, mass conservation | `SAVGradientFlow`: `linearEnergy`, `totalEnergy`, `chemPotential`, `IsGradientFlowTrajectory`, `hasDerivAt_totalEnergy_along_flow`, `antitoneOn_totalEnergy_along_flow`, `mass_eq_along_flow` |
| §2.2 (`eq:sav_r`) | SAV auxiliary variable, modified energy, chain rule, SAV dissipation | `SAVGradientFlow`: `savAuxVar`, `savChemPotential`, `savEnergy`, `IsSAVTrajectory`, `hasDerivAt_savEnergy_along_sav`, `isSAVTrajectory_of_isGradientFlowTrajectory` |
| §2.3 (`eq:vBDF2`, `eq:BDF-coeffs`, `eq:scheme-u`, `eq:scheme-w`) | Variable-step $\mathrm{BDF}2$ weights, SSAV–$\mathrm{vBDF}2$ & $\mathrm{BDF}1$ steps, Sherman–Morrison solvability, discrete mass conservation | `VariableStepBDF.Basic`, `VariableStepBDF.Convergence`; `SAVGradientFlow`: `IsSSAVvBDF2Step`, `IsSSAVBDF1Step`, `ssavShermanMorrisonSolve`, `existsUnique_isSSAVvBDF2Step_of_small_dt`, `existsUnique_isSSAVvBDF2Step_of_commuting`, `ssavvBDF2_mass_conservation` |
| §3.1 (`eq:practical-sym-energy`, `eq:Esym-defect-general`, `prop:Esym-linkage`) | Practical symmetric energy, $C^2$/$C^3$ Fréchet defect, Proposition 1 (energy–dissipation linkage) | `EnergyEquidistribution`: `symEnergy`, `abs_symEnergy_sub_half_fderiv_le`, `abs_symEnergy_linkage_le`, `abs_abs_symEnergy_sub_energy_le`; `Equidistribution`: `abs_symEnergy_sub_half_fderiv_le_of_contDiffOn`, `abs_symEnergy_sub_taylor2_le`, `exists_symEnergy_dissipation_linkage` |
| §3.2 (`fig:Monitors`, `eq:continuous-equidist`, `prop:equidist-optimal`, `eq:minimax-value`) | Continuous equidistribution, regularity & uniqueness, benchmark histories, Proposition 2 (asymptotic minimax optimality, $C^2$ $O(N^{-2})$ expansion, $C^1$ limit, $C^1$ counterexample) | `EnergyEquidistribution`: `IsEquidistributingMeshMap`, `minimax_equidistribution_optimal`; `Equidistribution`: `equidistMeshMap`, `expEnergyHistory`, `tanhEnergyHistory`; `DiscreteEquidistribution`: `meshFluxSup_equidistMeshMap`, `exists_maxSymEnergyDiscrepancy_sub_le_inv_sq`, `exists_maxSymEnergyDiscrepancy_equidistMeshMap_sub_le`, `tendsto_mul_maxSymEnergyDiscrepancy`, `not_bigO_inv_sq_maxSymEnergyDiscrepancy_c1_witness` |
| §3.2–3.2.1 (`prop:monitors`, `cor:uniform-local`, `prop:arclength`, `eq:rate-estimator`) | Proposition 3 (monitor regimes), Corollary 1 (uniform local bound), Proposition 4 (arclength rule), discrete rate estimator $D_n$ | `EnergyEquidistribution`: `combinedRateStep_eq_inv_combinedMonitor`, `combinedRateStep_regime_split`, `combinedRateStep_mul_rate_le`, `regRateStep_bounds_and_rate_le`, `arclengthStep_eq_regularized`, `abs_discreteSymEnergyRate_expansion_le`, `abs_discreteSymEnergyRate_trajectory_expansion_le`, `discreteSymEnergyRate_affine_eq` |
| §4.1 (`alg:defect-controller`) | Algorithm 1: clamping, floor, finite-termination halving loop, step invariants | `AdaptiveController`: `adaptiveClampStep`, `adaptiveFloor`, `halveToFloor`, `exists_halveToFloor_eq_floor`, `adaptiveRejectLoop`, `adaptiveSSAVStep`, `adaptiveSSAVStep_properties` |
| §4.2 (`prop:practical-mono`, `prop:uniform-physical`, `prop:physical-quasi-mono`) | Proposition 5 (practical monotonicity), Proposition 6 (uniform physical energy bound), Proposition 7 (per-step quasi-monotonicity) | `AdaptiveController`: `adaptiveSSAVStep_accept_dichotomy`, `symEnergy_antitone_along_accepted_steps`, `physicalEnergy_uniform_le_of_accepted_chain`, `physicalEnergy_per_step_quasi_monotone`, `physicalEnergy_jump_at_fixed_ratio_gt_one` |
| §4.3 (`prop:global-accuracy`) | Coupled three-level defect, starter error, Proposition 8 (global $O(\Delta t_{\max}^2)$ accuracy), $\ell^2(\mathbb{N}, \mathbb{R})$ realizations & unconditional witness | `SAVDefectBounds`: `norm_ssavvBDF2_defect_le`, `norm_ssavBDF1_error_le`, `l2ExactSol_gradientFlow`; `AdaptiveController`: `norm_ssavvBDF2_global_error_le`, `norm_ssavvBDF2_global_error_with_starter_le`, `exists_l2_nonuniform_ssavvBDF2_convergence`; `L2Convergence`: `exists_l2_log_nonuniform_ssavvBDF2_convergence`, `l2_log_nonuniform_ssavvBDF2_inhabited` |
| §5.3–5.6 (`sec:CH`, `eq:CH-IC`, `sec:PFC`) | 1D periodic free energies, Gateaux variational derivatives, PDE energy dissipation, mass conservation, 2D initial conditions | `PhaseFieldModels`: `cahnHilliardEnergy`, `hasDerivAt_cahnHilliardEnergy_along_pde`, `cahnHilliardSpotCollapseIC_mem_Ioo`, `ohtaKawasakiEnergy`, `hasDerivAt_ohtaKawasakiEnergy_along_pde`, `pfcEnergy`, `hasDerivAt_pfcEnergy_along_pde`, `fchEnergy`, `hasDerivAt_fchEnergy_along_pde`, `fchMeanderingIC` |

See `## Formalization Notes` for formalization notes on two minor statement details in Sections
3.2 and 3.2.1.
