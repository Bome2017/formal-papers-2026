# Formalization of `arXiv:2605.28326v1`

Formalization in Lean 4 of Satoshi Kanno, Rei Nishimura, Hiroshi Yamauchi, and Yoshi-aki Shimada,
*Gauge Geometry of Hodge Zero-Mode Transport in Parameter-Dependent Topological Data Analysis*
(`arXiv:2605.28326v1`).

## Scope & Verification

All theoretical definitions, propositions, lemmas, and theorems in Sections 3.1–3.5 and
Appendices A–B of `main.tex` are formalized in
`namespace Papers.arxiv_2605_28326` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`). Sections 4–6 and Appendix C are interpretive discussion and
numerical experiments/algorithms without additional mathematical theorem statements.

One local regularity hypothesis omission in Section 3.2 Proposition 2 (`main.tex:968-1031`,
where $\sqrt{w_\sigma^\varepsilon}$ can lose differentiability when a general $C^r$ cutoff weight
$w_\sigma^\varepsilon \in [0, 1]$ vanishes) is documented in [Formalization Notes](#formalization-notes) together
with a concrete face-monotone counterexample (`smoothHodgeOp_not_differentiable_counterexample`)
and sharp repairs (`contDiffOn_smoothHodgeOp`, `contDiffOn_smoothHodgeOp_of_pos`, and
`contDiffOn_smoothHodgeOp_sigmoid` covering the paper's sigmoid activation model).

## Module Map

- [`Papers/arxiv_2605_28326.lean`](Papers/arxiv_2605_28326/): Top-level umbrella importing all
  modules below.
- [`HodgeZeroModes.lean`](Papers/arxiv_2605_28326/HodgeZeroModes.lean): Ambient chain space on the maximal simplicial
  complex, natural and extended combinatorial Hodge Laplacians, zero-mode space isomorphism with
  simplicial homology (Proposition 1), smooth activation weights, weighted boundary and smooth
  Hodge-type operator (Proposition 2, repaired), the face-monotone vanishing-weight counterexample,
  and the real-to-complex Hilbert-space complexification bridge (`complexAmbientChainSpace`,
  `complexifyAmbientOp`).
- [`RieszProjection.lean`](Papers/arxiv_2605_28326/RieszProjection.lean): Spectral gap condition, singular set and regular
  part, regular regions, resolvent norm bound and resolvent identity (Appendix B Lemmas 1–2),
  Riesz contour integral formula, `C^r` regularity and Fréchet derivative of the zero-mode
  projection (Proposition 3), and the intrinsic projection curvature `P₀ [dP₀, dP₀] P₀`.
- [`ZeroModeBundle.lean`](Papers/arxiv_2605_28326/ZeroModeBundle.lean): `C^r` zero-mode vector bundle over regular regions
  (Proposition 4), constancy of rank on connected regular regions, natural projected connection
  `∇s = P₀(ds)` (both ambient and as a `CovariantDerivative` on the subbundle, Proposition 5),
  local `C^r` orthonormal frames via Gram–Schmidt, complex `u(m)`/`U(m)` and real `o(m)`/`O(m)`
  Berry connections `A = Ψ* dΨ` with skew-adjointness `A* = -A`, and unitary, orthogonal, and
  general `GL(m, ℂ)` gauge transformation laws `A' = g⁻¹ A g + g⁻¹ dg`.
- [`Curvature.lean`](Papers/arxiv_2605_28326/Curvature.lean): Complex and real Berry curvature `F = dA + A ∧ A`, 2D
  local-coordinate and matrix-component formulas, projection curvature identity
  `F = P₀ [dP₀, dP₀] P₀` (Proposition 6), intrinsic connection curvature `F_∇ = ∇²`, unitary
  `U(m)`, orthogonal `O(m)`, and general `GL(m, ℂ)` gauge covariance `F' = g⁻¹ F g`, and gauge
  invariance of trace, determinant, and spectrum.
- [`Holonomy.lean`](Papers/arxiv_2605_28326/Holonomy.lean): Intrinsic Kato parallel transport along `C¹` and piecewise `C¹`
  curves, uniqueness of parallel sections, fiber parallel transport `Π_γ` and holonomy `U_γ`,
  frame path-ordered exponential `U_γ = P exp(-∫_γ A)` via Dyson series, frame–intrinsic
  equivalence, unitarity, gauge conjugation `U'_γ = g(γ(0))⁻¹ U_γ g(γ(0))`, and gauge invariance of
  trace, determinant, and spectrum.
- [`Stability.lean`](Papers/arxiv_2605_28326/Stability.lean): Uniform `C⁰`/`C¹`/`C²` norms, quantitative Lipschitz
  stability of `P₀`, `dP₀`, and `F` on regular regions (Appendix B Propositions 7–9, Main Theorem 1
  and Appendix B Theorem 2), and an explicit non-flat Bloch-sphere joint non-vacuity witness
  (`exists_nonflat_regular_region_stability_witness`).

## Paper-to-Lean Result Index

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2605_28326.*`) |
|---|---|
| §3.1 Ambient chain space, Hodge Laplacians, Zero-mode space (`L415-501`) | `ambientChainSpace`, `naturalHodgeLaplacian`, `extendedHodgeLaplacian`, `zeroModeSpace` |
| §3.1 Prop. 1: $E_0(d,\lambda) \cong H_q(K(d,\lambda))$, $\dim E_0 = \beta_q$ (`L506-556`) | `zeroModeSpaceEquivHomology`, `finrank_zeroModeSpace`, `ParameterDependentFiltration.zeroModeSpaceEquivHomology`, `ParameterDependentFiltration.finrank_zeroModeSpace` |
| §3.2 Activation weights, $W_q^\varepsilon$, $\partial_q^\varepsilon$, $\Delta_q^\varepsilon$ (`L830-942`) | `sigmoidActivation`, `smoothActivationWeight`, `weightOperator`, `weightedBoundaryOp`, `smoothHodgeOp` |
| §3.2 Prop. 2: Self-adjoint, positive semidefinite, $C^r$ regularity (`L968-1031`) | `isSelfAdjoint_smoothHodgeOp`, `isPositive_smoothHodgeOp`, `contDiffOn_smoothHodgeOp`, `contDiffOn_smoothHodgeOp_of_pos`, `contDiffOn_smoothHodgeOp_sigmoid`, `smoothHodgeOp_not_differentiable_counterexample` |
| §3.1–3.2 Real-to-complex Hilbert-space complexification bridge | `complexAmbientChainSpace`, `complexifyAmbientOp`, `isSelfAdjoint_complexifyAmbientOp`, `isPositive_complexifyAmbientOp`, `finrank_ker_complexifyAmbientOp`, `finrank_ker_complexify_extendedHodgeLaplacian`, `contDiffOn_complexifyAmbientOp`, `isSelfAdjoint_complexify_smoothHodgeOp`, `isPositive_complexify_smoothHodgeOp`, `contDiffOn_complexify_smoothHodgeOp_sigmoid` |
| §3.2 Regular region, Singular set & regular part (`L1051-1081`, `L1227-1242`) | `HasSpectralGap`, `IsRegularRegion`, `singularSet`, `regularPart`, `isRegularRegion_subset_regularPart` |
| §3.2 Prop. 3: Riesz projection, $C^r$ regularity, $dP_0$ formula (`L1106-1164`) | `rieszZeroProjection`, `rieszZeroProjection_eq_starProjection`, `hasFDerivAt_rieszZeroProjection`, `fderiv_rieszZeroProjection_apply`, `contDiffOn_rieszZeroProjection`, `contDiffOn_starProjection_ker` |
| §3.2 Prop. 4 & Def.: Hodge zero-mode vector bundle (`L1166-1225`) | `zeroModeFiber`, `finrank_zeroModeFiber_const_of_isPreconnected`, `zeroModeBundle_vectorBundle`, `zeroModeBundle_contMDiffVectorBundle` |
| §3.3 Def. & Prop. 5: Natural connection $\nabla s = P_0(ds)$ (`L1286-1317`) | `naturalConnection`, `naturalConnection_leibniz`, `zeroModeCovariantDeriv`, `isCovariantDerivativeOn_zeroModeCovariantDeriv`, `zeroModeCovariantDerivative` |
| §3.3 & App. A Berry connection $A = \Psi^\ast d\Psi$ (complex $\mathfrak{u}(m)$/$U(m)$, real $\mathfrak{o}(m)$/$O(m)$, and $GL(m,\mathbb{C})$ gauge law) (`L1319-1377`, `L2237-2252`) | `LocalOrthonormalFrame`, `LocalOrthonormalFrame.exists_smooth_frame`, `berryConnection`, `naturalConnection_frame_apply`, `berryConnection_adjoint_eq_neg`, `berryConnection_gaugeTransform`, `RealLocalOrthonormalFrame`, `realNaturalConnection`, `realBerryConnection`, `realNaturalConnection_frame_apply`, `realBerryConnection_adjoint_eq_neg`, `realBerryConnection_gaugeTransform`, `glGaugeTransformConnection`, `berryConnection_gl_gaugeTransform` |
| §3.4 & App. A Berry curvature $F = dA + A \wedge A$, 2D & components (`L1383-1403`, `L2194-2209`) | `berryCurvature`, `berryCurvature_antisymm`, `berryCurvature_coord_2d`, `berryCurvature_entry`, `berryCurvature_adjoint_eq_neg`, `realBerryCurvature`, `realBerryCurvature_antisymm`, `realBerryCurvature_adjoint_eq_neg` |
| §3.4 Prop. 6 & App. A: $F = P_0[dP_0, dP_0]P_0$, $F_\nabla = \nabla^2$, $U(m)$/$O(m)$/$GL(m,\mathbb{C})$ gauge covariance (`L1407-1422`, `L2197`, `L2253-2258`) | `projectionCurvature`, `berryCurvature_eq_frame_projectionCurvature`, `frame_berryCurvature_frameAdjoint_eq_projectionCurvature`, `naturalConnection_curvature_eq_projectionCurvature`, `berryCurvature_gaugeTransform`, `trace_berryCurvature_gaugeTransform`, `det_berryCurvature_gaugeTransform`, `spectrum_berryCurvature_gaugeTransform`, `realProjectionCurvature`, `realBerryCurvature_eq_frame_projectionCurvature`, `realBerryCurvature_gaugeTransform`, `connectionCurvature`, `glCurvature_gaugeTransform` |
| §3.4 & App. A Parallel transport $\Pi_\gamma$, holonomy $U_\gamma = \mathcal{P}\exp(-\int_\gamma A)$, gauge invariants (`L1424-1467`, `L2180-2258`) | `katoTransport`, `katoTransport_unitary`, `katoTransport_intertwine`, `katoTransport_isParallel`, `eq_katoTransport_of_isParallel`, `parallelTransport`, `holonomy`, `frameTransport`, `frameHolonomy`, `frameTransport_parallel_eq`, `katoTransport_comp_frame`, `PiecewiseC1Curve`, `piecewiseKatoTransport`, `piecewiseFrameTransport`, `frameHolonomy_gaugeTransform`, `trace_frameHolonomy_gaugeTransform`, `det_frameHolonomy_gaugeTransform`, `spectrum_frameHolonomy_gaugeTransform` |
| App. B Lemmas 1–2: Resolvent bound and resolvent identity (`L2393-2426`) | `norm_opResolvent_le`, `opResolvent_sub_opResolvent` |
| App. B Props. 7–9: Stability of $P_0$, $dP_0$, and $F$ (`L2430-2646`) | `c0Norm_zeroModeProjection_sub_le`, `c0Norm_fderiv_zeroModeProjection_sub_le`, `c0Norm_projectionCurvature_sub_le_c1Norm`, `c0Norm_projectionCurvature_sub_le` |
| §3.5 Thm. 1 & App. B Thm. 2: Quantitative stability on regular regions (`L1494-1541`, `L2652-2679`) | `quantitative_stability_on_regular_region`, `exists_nonflat_regular_region_stability_witness` |

## Source & Attribution

- **Title**: *Gauge Geometry of Hodge Zero-Mode Transport in Parameter-Dependent Topological Data Analysis*
- **Author(s)**: Satoshi Kanno, Rei Nishimura, Hiroshi Yamauchi, Yoshi-aki Shimada
- **Copyright**: Copyright © 2026 Satoshi Kanno, Rei Nishimura, Hiroshi Yamauchi, Yoshi-aki Shimada (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.28326 (`arXiv:2605.28326v1`); arXiv math.AT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

### 1. Regularity of the smooth Hodge-type operator at vanishing weights (Proposition 2, `main.tex:968-1031`)

**Location**: Section 3.2, Proposition "Basic properties of the smooth Hodge-type operator",
`main.tex:968-1031` (`arXiv:2605.28326v1`).

**Compiled claim**:
Proposition 2 states that if each activation weight $w_\sigma^\varepsilon(d, \lambda) \in [0, 1]$
is of class $C^r$ in $(d, \lambda)$, then the smooth Hodge-type operator
$$\Delta_q^\varepsilon(d, \lambda) = (\partial_q^\varepsilon)^\ast \partial_q^\varepsilon + \partial_{q+1}^\varepsilon (\partial_{q+1}^\varepsilon)^\ast + \mu(I - W_q^\varepsilon(d, \lambda))$$
with $\partial_q^\varepsilon = (W_{q-1}^\varepsilon)^{1/2} \partial_q (W_q^\varepsilon)^{1/2}$ is
of class $C^r$ in $(d, \lambda)$. The proof (`main.tex:1020-1023`) asserts that because
$W_q^\varepsilon$ is diagonal with nonnegative entries, its square root $(W_q^\varepsilon)^{1/2}$
also depends $C^r$-smoothly on $(d, \lambda)$. Notice that Remark (`main.tex:880-890`) explicitly
permits smooth cutoff functions that vanish identically on $(-\infty, 0]$ and equal $1$ on
$[1, \infty)$.

**Discrepancy**:
When an activation weight $w_\sigma^\varepsilon$ vanishes at a point with nonvanishing second
derivative (for instance, the standard $C^1$ monotone cutoff $\rho(s) = 3s^2 - 2s^3$ on $[0, 1]$,
extended by $0$ for $s \le 0$ and $1$ for $s \ge 1$), the square root $\sqrt{w_\sigma^\varepsilon}$
is not differentiable at the transition point: $\sqrt{\rho(t)} = t\sqrt{3 - 2t}$ for
$t \in [0, 1]$ has left derivative $0$ and right derivative $\sqrt{3}$ at $t = 0$. Consequently,
with face-monotone simplex thresholds ($r_\tau \le r_\sigma$ whenever $\tau \subseteq \sigma$) on
the maximal simplicial complex on $3$ vertices, the off-diagonal matrix entry
$\langle \Delta_1^\varepsilon(d) b_{01}, b_{02} \rangle = \sqrt{\rho(d)}$ fails to be
differentiable at $d = 0$, even though every weight $d \mapsto \rho(d - r_\sigma)$ is $C^1$.

**Formal counterexample (standard Lean axioms)**:
- `Papers.arxiv_2605_28326.smoothHodgeOp_not_differentiable_counterexample`
  in `Papers/arxiv_2605_28326/HodgeZeroModes.lean`.

**Repair**:
Regularity of $(d, \lambda) \mapsto \Delta_q^\varepsilon(d, \lambda)$ holds verbatim under either
of the following sharp sufficient hypotheses, both formalized in
`Papers/arxiv_2605_28326/HodgeZeroModes.lean`:
1. The square-root weights $(d, \lambda) \mapsto \sqrt{w_\sigma^\varepsilon(d, \lambda)}$ are of
   class $C^r$ on $U$: `Papers.arxiv_2605_28326.contDiffOn_smoothHodgeOp`.
2. Each weight is strictly positive ($w_\sigma^\varepsilon(d, \lambda) > 0$) and of class $C^r$ on
   $U$: `Papers.arxiv_2605_28326.contDiffOn_smoothHodgeOp_of_pos`.
3. In particular, for the paper's sigmoid activation model
   $\rho_\varepsilon(s) = (1 + e^{-s/\varepsilon})^{-1}$ (which is strictly positive and $C^\infty$),
   $C^r$ filtration thresholds automatically yield a $C^r$ operator family without additional
   hypotheses: `Papers.arxiv_2605_28326.contDiffOn_smoothHodgeOp_sigmoid`.
