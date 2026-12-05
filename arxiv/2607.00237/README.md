# Tropical Geometry as a Restricted Architecture for Physics-Informed Neural Networks

Lean 4 formalization of **Tropical Geometry as a Restricted Architecture for Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure Examples** (`arXiv:2607.00237v1`).

## Formalization Notes

### 1. Normalization Mismatch in the Blasius `t^5` Coefficient (`Section 5.3` vs. `Section 4.2`)

- **Source location (`arXiv:2607.00237v1`)**: `elsarticle-template-harv.tex`, Section 5.3 ("Coefficient Validation", line 345), compared with Equation `\label{eq:Falkner-Skan}` at $\beta = 0$ (Section 4.2, line 278) and Section 4.2 (line 297).
- **Note**:
  Equation `\label{eq:Falkner-Skan}` defines the Falkner–Skan equation as
  $$y''' + y y'' + \beta \bigl(1 - (y')^2\bigr) = 0,$$
  which at $\beta = 0$ reduces to the normalized Blasius equation $y''' + y y'' = 0$ (Section 4.2.1, line 307) with wall boundary conditions $y(0) = y'(0) = 0$ and $y''(0) = \alpha$ (line 303). Substituting the sparse tropical ansatz $y(\eta) = \frac{\alpha}{2}\eta^2 + w_5 \eta^5 + O(\eta^8)$ into $y''' + y y''$ yields
  $$y'''(\eta) + y(\eta) y''(\eta) = \Bigl(60 w_5 + \frac{\alpha^2}{2}\Bigr) \eta^2 + O(\eta^5),$$
  so vanishing of the $\eta^2$ residual requires $w_5 = -\alpha^2 / 120$, matching Section 4.2 (line 297). However, Section 5.3 (line 345) reports the theoretical Blasius $t^5$ coefficient as $w_5 = -\alpha^2 / 240$ (and its numerical value $\approx -0.000459$ for $\alpha = 0.33206$), which instead solves Schlichting's alternative similarity normalization $y''' + \frac{1}{2} y y'' = 0$.
- **Formalized counterexamples and reconciled statements (`Papers/arxiv_2607_00237/TropicalPINN.lean`)**:
  - `Papers.arxiv_2607_00237.blasius_half_convection_mismatch_on_normalized` and `Papers.arxiv_2607_00237.blasius_loss_pos_of_half_convection_coeff`: prove that for every wall shear $\alpha \neq 0$, domain length $\eta_{\max} > 0$, and sparse Blasius support $5 \in S_{\mathrm{trop}} \subseteq \{5, 6, \dots\}$, setting $w_5 = -\alpha^2 / 240$ leaves a nonzero second-order wall residual $\alpha^2 / 2 \neq 0$ and strictly positive $L^2([0, \eta_{\max}])$ physics loss under $y''' + y y'' = 0$.
  - `Papers.arxiv_2607_00237.blasius_normalized_coeff_iff`: proves that under the paper's stated equation $y''' + y y'' = 0$, the $\eta^2$-order wall residual vanishes if and only if $w_5 = -\alpha^2 / 120$.
  - `Papers.arxiv_2607_00237.classicalBlasius_coeff_iff`: proves that under Schlichting's half-convection Blasius equation $y''' + \frac{1}{2} y y'' = 0$, the $\eta^2$-order wall residual vanishes if and only if $w_5 = -\alpha^2 / 240$.

## Source & Attribution

- **Title**: *Tropical Geometry as a Restricted Architecture for Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure Examples*
- **Authors**: Carla Valencia-Negrete, Cristhian Garay-Lopez, Marco Favela-Rodriguez, and Alonso Andapia-Viveros
- **Copyright**: Copyright © 2026 the author(s), retained under CC BY 4.0.
- **Source**: <https://arxiv.org/abs/2607.00237> (`arXiv:2607.00237v1`, posted 2026-06-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work is provided without warranties of any kind (see Section 5 of CC BY 4.0, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2607_00237.lean` and `Papers/arxiv_2607_00237/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, theorems, and analytical fluid–structure derivations into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formal mathematical definitions, propositions, theorems, and analytical derivations proved in Sections 2–5 of `arXiv:2607.00237v1` (Theorem 1 `\label{thm:valuation_support}`, Section 3 network architectures and tropical support subspaces, Section 4 Van der Pol, Viscous Burgers, Blasius, and Falkner–Skan analyses, and Section 5 Tropical-PINN ansatz, `L²` physics loss, and analytical coefficient recovery). In Section 2, the forward tropicalization inclusions over differential ideals and recursive finite-order jet ideals `J_k(F)` are formalized (`complex_diffIdeal_suppSet_subset`, `complex_jetSpan_suppSet_subset`), while the converse existential lifting direction of the Aroca–Garay-López–Toghani Fundamental Theorem (*Pacific J. Math.* 283(2), 2016, 257–270, Theorem 6.2)—cited as external background motivation and not invoked in the proofs of Theorem 1 or Sections 3–5—and empirical L-BFGS training trajectories and convergence plots are outside the scope of this formalization.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module & Section Map

| Paper section / result (`arXiv:2607.00237v1`) | Lean module | Key declarations (`Papers.arxiv_2607_00237.*`) |
|:--- |:--- |:--- |
| Section 2: differential polynomials, Boolean tropicalization, forward tropicalization over differential and recursive jet ideals | `Papers/arxiv_2607_00237/ValuationSupport.lean` (building on `PaperLib.RingTheory.Derivation.{Tropical,TropicalSolution}`) | `complex_diffIdeal_suppSet_subset`, `complex_jetSpan_suppSet_subset` |
| Section 2.1, Theorem 1: Valuation–Support Equivalence (dominant balance & piecewise resonance shift) | `Papers/arxiv_2607_00237/ValuationSupport.lean` | `classicalAnsatzExponent`, `order_diffEval_monomial_ansatz`, `isClassicalDominantBalance_iff_isTropDiffSol_singleton`, `valuationSupport_unique_dominant_notMem_tropDiffSolSet`, `valuationSupport_piecewise_shift_pair`, `valuationSupport_resonance_balance` |
| Section 3: parameterized architectures, feedforward networks, and tropical support subspaces | `Papers/arxiv_2607_00237/TropicalPINN.lean` | `NetworkArchitecture`, `FeedforwardNet`, `affineParamsEquiv`, `tropicalSupportArch`, `supportSpanSubmodule`, `finrank_supportSpanSubmodule` |
| Section 4.1 (Van der Pol oscillator, homogeneous vs. forced) | `Papers/arxiv_2607_00237/FluidStructureExamples.lean` | `vdpDiffPoly`, `forcedVdpDiffPoly`, `not_isTropDiffSol_vdp_of_ge_two`, `forcedVdp_singleton_two_mem_tropDiffSolSet` |
| Section 4.1.1 (Viscous Burgers' traveling-wave ODE & simple-pole index balance) | `Papers/arxiv_2607_00237/FluidStructureExamples.lean` | `burgersDiffPoly`, `tropPoly_burgersDiffPoly`, `burgers_indicial_pole_iff`, `not_isTropDiffSol_burgers_of_ge_two` |
| Section 4.2: Blasius (`β = 0`) vs. Falkner–Skan (`β ≠ 0`) resonance gaps and infinite supports | `Papers/arxiv_2607_00237/FluidStructureExamples.lean` & `TropicalPINN.lean` | `falknerSkanDiffPoly`, `blasius_resonance_exponent_iff`, `blasius_pair_two_five_mem_tropDiffSolSet`, `blasius_infinite_support_mem_tropDiffSolSet`, `falknerSkan_resonance_exponent_iff`, `falknerSkan_pair_two_three_mem_tropDiffSolSet`, `falknerSkan_infinite_support_mem_tropDiffSolSet`, `blasius_hypothesisSpace_ssubset_falknerSkan` |
| Section 5.1–5.3: Tropical-PINN ansatz, `L²` physics loss, and analytical coefficient recovery (`w_3 = -β / 6`, `w_5 = -α^2 / 120`) | `Papers/arxiv_2607_00237/TropicalPINN.lean` | `tropPINNAnsatz`, `tropPINNArch`, `falknerSkanResidual`, `falknerSkanLoss`, `falknerSkanLoss_eq_zero_iff`, `hiemenz_stagnation_coeff_iff`, `blasius_normalized_coeff_iff`, `classicalBlasius_coeff_iff` |
