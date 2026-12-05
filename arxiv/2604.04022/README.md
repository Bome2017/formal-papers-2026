# A Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator (`arXiv:2604.04022v3`)

`sorry`-free Lean 4 (`v4.36.0`) formalization proved strictly under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ashkan Javaherian,
*A Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator* (`arXiv:2604.04022v3`,
arXiv `math.NA`, 2026).

## Formalization Notes

1. **Omitted Time Integral in the Statement of Lemma 1 (`main.tex`, `arXiv:2604.04022v3`, Section 3.3, Lemma 1; Eqs. (14)–(16))**
   - **Note**: In the proof of Lemma 1 (Eq. (16)), integration by parts in time yields the integral expression
     $$\int_{\Omega} d\bx \int_{\mathbb{R}} dt \left[-\frac{1}{c(\bx)^2}\,\delta_q(t)\,\frac{\partial f^{s_{\mathcal{Q}}}}{\partial t}(\bx, t)\right] f_0(\bx),$$
     which identifies the exact $L^2(\Omega)$ adjoint as
     $$\mathcal{Q}^*[f^{s_{\mathcal{Q}}}](\bx) = -\frac{1}{c(\bx)^2}\int_{\mathbb{R}} \delta_q(t)\,\frac{\partial f^{s_{\mathcal{Q}}}}{\partial t}(\bx, t)\,dt.$$
     In Eq. (14) (the stated formula of Lemma 1), the time integral $\int_{\mathbb{R}} dt$ is omitted and replaced by pointwise evaluation at $t = 0$,
     $$\mathcal{Q}_{\mathrm{pt}}^*[f^{s_{\mathcal{Q}}}](\bx) = -\frac{1}{c(\bx)^2}\,\delta_q(0)\,\frac{\partial f^{s_{\mathcal{Q}}}}{\partial t}(\bx, 0),$$
     while Eq. (15) retains an outer $\int_{\mathbb{R}} dt$ on the right-hand side despite $\mathcal{Q}^*[f^{s_{\mathcal{Q}}}] \in C_0^\infty(\Omega)$ being independent of $t$. Note that for the boxcar pulse $\delta_q(t) = (2q)^{-1}\mathbf{1}_{[-q,q]}(t)$, the discrete readout in Section 3.5.2 (Eq. (28)) uses the two-step difference $\frac{1}{2\bar{c}(\bX)^2}\,\frac{\bar{p}(\bX, N_t) - \bar{p}(\bX, N_t - 2)}{(\Delta t)^2}$, which corresponds to the integral form $-\frac{1}{2q c(\bx)^2}(f(\bx, q) - f(\bx, -q))$ rather than pointwise evaluation at $t = 0$.
   - **Lean Counterexample**: `Papers.arxiv_2604_04022.patSourceAdjointPointwise_not_adjoint` in [`SourceAdjoint.lean`](Papers/arxiv_2604_04022/SourceAdjoint.lean) exhibits an explicit 1D counterexample on $\Omega = (-1, 1)$ with $c \equiv 1$, $q = 1$, $p_0(x) = \max(0, 1 - x^2)^2$ (which is $C^\infty$ on $(-1, 1)$ and $C^1$ on $\mathbb{R}$ with compact support $[-1, 1]$, rather than $C_0^\infty((-1, 1))$), and $f(x, t) = p_0(x)\,t^3$: here $\partial_t f(x, 0) = 0$ so `patSourceAdjointPointwise` vanishes identically (giving $L^2$ pairing $0$), whereas the true $L^2$ adjoint `patSourceAdjoint` evaluates to $-p_0(x)$ and gives a strictly negative pairing $-\int_{-1}^1 p_0(x)^2\,dx < 0$. The same argument extends directly to any nonzero $C_0^\infty((-1, 1))$ bump function paired with a smooth compactly supported temporal cutoff multiplying $t^3$.
   - **Formalized statement**: `Papers.arxiv_2604_04022.patSourceAdjointSmooth_inner_eq` and `Papers.arxiv_2604_04022.patSourceAdjoint_inner_eq_distPair` in [`SourceAdjoint.lean`](Papers/arxiv_2604_04022/SourceAdjoint.lean) prove exact $L^2$ adjointness using the integral formula from Eq. (16).

## Source & Attribution

- **Title**: *A Reciprocity-Law-Compliant Photoacoustic Forward-Adjoint Operator*
- **Author(s)**: Ashkan Javaherian
- **Copyright**: Copyright © 2026 Ashkan Javaherian (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2604.04022> (`arXiv:2604.04022v3`); arXiv `math.NA` (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (<https://creativecommons.org/licenses/by/4.0/>, legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope and Module Structure

- Umbrella module: [`Papers/arxiv_2604_04022.lean`](Papers/arxiv_2604_04022/)
  (`Papers.arxiv_2604_04022`, all declarations isolated inside
  `namespace Papers.arxiv_2604_04022`).
- **Scope**: Every formalizable definition, operator formula, lemma, PDE system equivalence,
  projected gradient descent theorem, and discrete staggered space-time PML duality identity in
  `main.tex` (`arXiv:2604.04022v3`) is formalized under standard
  Lean axioms. In [`WaveSystem.lean`](Papers/arxiv_2604_04022/WaveSystem.lean), the continuous acoustic reciprocity of
  the boundary reception/emission pair cited from `[Javaherian2022]` is stated as an explicit
  hypothesis in `compositePAT_inner_product_identity`, while the photoacoustic source adjoint
  (Lemma 1), the elimination of $(\bu, \rho)$ from the three-coupled first-order wave system,
  the projected gradient descent monotone descent and optimality theorems, and the exact
  discrete energy-weighted duality identities for Algorithm 1 are proved unconditionally.
  Numerical simulation plots (Section 4) are outside the scope of symbolic theorem proving,
  while the exact discretization dimensions and receiver configurations of Sections 4.1–4.2 and
  non-degenerate 2D grid/receiver instances are instantiated and verified in
  [`DiscretePML.lean`](Papers/arxiv_2604_04022/DiscretePML.lean) and [`DiscreteReciprocity.lean`](Papers/arxiv_2604_04022/DiscreteReciprocity.lean).

| Module | Source section (`main.tex`) | Key Lean declarations |
|:--- |:--- |:--- |
| [`RegularizedDirac.lean`](Papers/arxiv_2604_04022/RegularizedDirac.lean) | Section 3 (Eq. (2), Eq. (9), and Section 3.5.1–3.5.2 thresholded spatial Dirac) | `regDiracSpace`, `regDiracSpace_symm`, `regDiracSpace_self`, `regDiracSpace_pos`, `abs_regDiracSpace_le`, `regDiracSpace_eq_zero_of_coord_mul`, `threshRegDiracSpace`, `threshRegDiracSpace_symm`, `regDiracTime`, `integral_regDiracTime`, `integral_regDiracTime_mul_deriv` |
| [`SourceAdjoint.lean`](Papers/arxiv_2604_04022/SourceAdjoint.lean) | Section 3.1 & Section 3.3, Lemma 1 (Eqs. (7)–(8), Eqs. (14)–(16), Eq. (19)) | `patSourceSmooth`, `patSourceDistPair`, `patSourceAdjoint`, `patSourceAdjointSmooth`, `patSourceAdjoint_eq_sub_div`, `patSourceAdjoint_inner_eq_distPair`, `patSourceAdjointSmooth_inner_eq`, `patSourceAdjoint_timeReversed_sign`, `patSourceAdjointPointwise_not_adjoint` |
| [`WaveSystem.lean`](Papers/arxiv_2604_04022/WaveSystem.lean) | Section 3, Section 3.3 & Section 3.4 (Eq. (1), Eq. (6), Eq. (20), Eqs. (21)–(22)) | `dirichletBoundaryData`, `receptionOperator`, `receptionOperatorScaled`, `receptionOperatorScaled_eq_div`, `FirstOrderWaveSystem`, `firstOrderWaveSystem_travelingWave`, `firstOrderWaveSystem_secondOrderWave`, `firstOrderWaveSystem_forward_pat`, `firstOrderWaveSystem_forward_initial_dt`, `firstOrderWaveSystem_adjoint_pat`, `compositePAT_inner_product_identity` |
| [`ProjectedGradient.lean`](Papers/arxiv_2604_04022/ProjectedGradient.lean) | Section 3.2 & Section 4 (Eqs. (10)–(12), Eq. (29), Eq. (30)) | `patObjective`, `patGradDirection`, `hasFDerivAt_patObjective`, `patObjective_sub_eq`, `posPartProj`, `posPartProj_variational`, `pgdStep`, `patObjective_pgdStep_le`, `pgdStep_fixedPoint_iff`, `relativeDiscrepancyPercent`, `relativeErrorPercent` |
| [`DiscretePML.lean`](Papers/arxiv_2604_04022/DiscretePML.lean) | Section 3.5 (Eq. (24) and Algorithm 1) | `pmlFactor`, `DiscretePATGrid`, `unitDiscretePATGrid2D`, `sampleDiscretePATGrid2D`, `sampleDiscretePATGrid2D_D_ne_zero`, `StaggeredState`, `alg1Step`, `runAlg1`, `energyInner`, `energyInner_halfStepA`, `energyInner_halfStepB`, `energyInner_alg1Step`, `alg1AdjHomStep`, `runAlg1AdjHom`, `energyInner_runAlg1` |
| [`DiscreteReciprocity.lean`](Papers/arxiv_2604_04022/DiscreteReciprocity.lean) | Section 3.5.1, Section 3.5.2 & Section 4 (Eqs. (25)–(28), Sections 4.1–4.2) | `DiscreteReceiverArray`, `sampleLineReceiverArray2D`, `forwardMassSource`, `discreteReception`, `adjointEmissionForce`, `discretePATAdjointOutput`, `discrete_source_adjoint_pairing`, `discrete_reception_emission_pairing`, `runAlg1_forward_pat_terminal_pairing`, `discrete_emission_reception_trajectory_pairing`, `discretePATAdjointOutput_eq_smoothed_sum`, `onGridBenchmarkSetup`, `offGridBenchmarkSetup`, `reconSimBenchmarkSetup`, `reconInvBenchmarkSetup` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2604_04022
lake exe axioms --module Papers.arxiv_2604_04022
```
