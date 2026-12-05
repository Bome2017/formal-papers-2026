# Formalization of `arXiv:2608.22640v1`

Lean 4 formalization of *Kinetics of an Expanding Bacterial Colony: Continuum Modeling and Analysis*
by Bo Li and Mykhailo Potomkin (`arXiv:2608.22640v1`).

## Source & Attribution

- **Title**: *Kinetics of an Expanding Bacterial Colony: Continuum Modeling and Analysis*
- **Author(s)**: Bo Li, Mykhailo Potomkin
- **Copyright**: Copyright © 2026 Bo Li, Mykhailo Potomkin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.22640 (`arXiv:2608.22640v1`); arXiv math.AP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source
  preprint. No endorsement by or affiliation with the original authors or copyright holders is
  implied.

## Scope

All analytical definitions, lemmas, propositions, theorems, corollaries, and rigorous asymptotic
statements in the compiled source (`li2026bacterial.tex`,
`arXiv:2608.22640v1`) are formalized in `namespace Papers.arxiv_2608_22640` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). In Section 4.2, the boundary-layer BVP for
$\bar{\bar{c}}$ and the rigorous asymptotic convergence $c_R'(R) \to -\bar{\bar{c}}'(0)$ are
formalized in full (`RadialFluxBounds.lean`, `RadialDynamics.lean`), complementing the paper's
Sections 3.2 and 4.2 heuristic perturbation-ansatz exposition, numerical plots, and microscopy
figures.

Five mathematical discrepancies and two statement/notation typos in `arXiv:2608.22640v1` were
identified and resolved with compiling counterexample/refutation theorems and sharp repaired
statements under standard Lean axioms (see `## Formalization Notes`). All downstream
results—including Sections 2, 3, and 4 well-posedness and asymptotic dynamics—hold and are proved
in full.

## Module Map

| Module | Paper Section(s) | Main Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2608_22640.MonodKinetics` | §§2.1–2.2, 3.3, 4.3 | Monod rate `λ(u) = u/(1+u)`, convex potential `Λ(u) = u - log(1+u)`, clamped extensions, polynomial/Lipschitz bounds, modified Bessel ratio `I₁/I₀`, and radial Bessel comparison solution |
| `Papers.arxiv_2608_22640.SteadyState3D` | §§2.1–2.2 (Theorem 2.1) | Characteristic scales, nondimensionalization, Hilbert-Sobolev (`W1p volume Ω 2`) energy minimization, and weak solution equivalence `(i) ⇔ (ii)` |
| `Papers.arxiv_2608_22640.SteadyState3DInterface` | §2.2 (Theorem 2.1) | Normal diffusive flux jump, classical elliptic interface predicate, and Gauss–Green implications `(iii) ⇒ (ii) ⇒ (i)` |
| `Papers.arxiv_2608_22640.SteadyState3DRegularity` | §2.2 (Theorem 2.1) | Interior `C^∞` and `H²_loc` regularity, pointwise elliptic PDEs, strict positivity, 2D split-disk witnesses, and `W^{2,2}(Ω_-)` boundary counterexample (`exists_steadyMinimizer_not_h2_agar`) |
| `Papers.arxiv_2608_22640.SteadyState3DConverse` | §§2.2, 3.3 (Theorem 2.1, Proposition 3.4) | Converse elliptic interface equivalence `(ii) ⇒ (iii)` and `(i) ⇔ (ii) ⇔ (iii)`, classical uniqueness, verbatim lower flux bound `\|q\| - √ξ(q) ≤ z_*`, and refutation/sharp ordering for Proposition 3.4 (`not_verticalFluxZero_lt_flux0`, `exists_verticalFluxZero_gt_flux0`) |
| `Papers.arxiv_2608_22640.SteadyState3DWitness` | §2.2 (Theorem 2.1) | Explicit strictly positive 2D concentric-disk classical elliptic interface witness (`exists_pos_isClassicalInterfaceSolution`) |
| `Papers.arxiv_2608_22640.SteadyState3DRectWitness` | §2.2 (Theorem 2.1) | Non-vacuous mixed Dirichlet–Neumann 2D rectangle classical elliptic interface witness (`exists_pos_isClassicalInterfaceSolution_with_neumann`, `0 < ΓD`, `0 < ΓN`, `d₀ = 1 / 2 ≠ 1`, separated boundary closures, continuous interface flux jump, and `isClassicalInterfaceSolution_iff_of_contDiff`) |
| `Papers.arxiv_2608_22640.VerticalProfile` | §§3.1, 3.3 (Propositions 3.1, 3.2) | 1D vertical steady-state BVP, pressure elimination, existence, uniqueness, `C^∞` colony regularity, first-integral identity, and strict monotonicity in agar thickness `a` and colony height `h` |
| `Papers.arxiv_2608_22640.VerticalAsymptotics` | §§3.2–3.3 (Proposition 3.3) | Thick- and thin-agar limits, limiting interface concentration `μ(a, c₀)` (`verticalLimZero_eq_one_iff`, `exists_verticalLimZero_ne_one_of_sq_eq`), infinite-height profile `c_{a,∞}`, and uniform convergence `c_{a,h} → c_{a,∞}` |
| `Papers.arxiv_2608_22640.VerticalDepletion` | §3.3 (Propositions 3.4, 3.5) | Quadratic-to-exponential nutrient depletion regimes, sharp hyperbolic-cosine and infinite-height exponential bounds, exact quadrature and flux bounds for `z_*`, exponential decay of `c_{a,∞}`, uniform exponential convergence `c_{a,h} → c_{a,∞}`, level-set convergence `z_*^h → z_*^∞`, and Section 3.3 counterexamples |
| `Papers.arxiv_2608_22640.VerticalDynamics` | §§3.1, 3.4 (Theorems 3.6, 3.7) | Global `C²` well-posedness and equivalence of pressure-coupled/expanded/compact vertical moving-boundary systems, strict acceleration, asymptotic interface and speed limits, exponential convergence of the moving Monod height `z_*(t)`, and `c₀ < 1` remark |
| `Papers.arxiv_2608_22640.RadialProfile` | §§4.1, 4.3 (Theorem 4.1) | 2D disk radial steady-state BVP, pressure elimination, existence, uniqueness, `C^∞` regularity, strict radial monotonicity, and endpoint bounds |
| `Papers.arxiv_2608_22640.RadialFluxBounds` | §§4.2–4.3 (Proposition 4.2, Theorem 4.3, Corollary 4.4) | Monotonicity in colony radius `R`, large-radius interior depletion, radial energy functional, modified-Bessel flux bounds `C₁ ≤ c_R'(R) ≤ C₂`, `O(1)` peripheral active-growth ring width bounds, Section 4.2 boundary-layer BVP (`IsRadialBoundaryLayerSol`, `radialBoundaryLayerSol`, `existsUnique_isRadialBoundaryLayerSol`, `neg_derivWithin_radialBoundaryLayerSol_zero`), and rigorous large-radius flux convergence (`derivWithin_radialSteadySol_at_radius_lt_sqrt`, `tendsto_derivWithin_radialSteadySol_at_radius_atTop`, `tendsto_derivWithin_radialSteadySol_at_radius_boundaryLayer`) |
| `Papers.arxiv_2608_22640.RadialLinearBVP` | §4.4 (Lemma 4.6) | Existence, uniqueness, and uniform `C¹([0, 1])` stability estimate for the singular linear radial BVP `(r u')' = r(a u + F)`, and `C¹((0, ∞))` radius sensitivity of `R ↦ ĉ_R'(1)` |
| `Papers.arxiv_2608_22640.RadialDynamics` | §§4.1–4.2, 4.4 (Theorems 4.5, 4.7) | Global `C²` well-posedness and pressure-coupled equivalence of the radial free-boundary problem, uniform speed bounds, linear radius growth `R(t) = O(t)`, strictly increasing `O(t)` disk-area growth rate, and exact asymptotic speed convergence `R'(t) → -c̄̄'(0)` (`radialSpeed_lt_sqrt`, `tendsto_radialSpeed_atTop`, `tendsto_deriv_of_isRadialMovingSol_atTop`, `tendsto_deriv_radialMovingRadius_atTop`, and `*_boundaryLayer`) |
| `Papers.arxiv_2608_22640` | All | Umbrella module re-exporting all submodules |

## Formalization Notes

Each note below documents a minor discrepancy or interface formulation detail in
`li2026bacterial.tex` (`arXiv:2608.22640v1`) together with our
compiling counterexample/refutation theorems and sharp repairs under standard Lean axioms:

1. **Global $H^2(\Omega_\pm)$ regularity in Theorem 2.1 (`li2026bacterial.tex:1012, 1152–1154`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: Theorem 2.1 item `(iii)`
     (`li2026bacterial.tex:1012`) and Step 2 of its proof (`li2026bacterial.tex:1152–1154`) invoke
     interior elliptic regularity to conclude global membership
     $c|_{\Omega_\pm} \in H^2(\Omega_\pm) \cap C^\infty(\Omega_\pm)$ for arbitrary admissible boundary
     data $c_0 \in H^1(\Omega)$ with $c_0 \ge 0$ on a bounded Lipschitz domain $\Omega$ in $\mathbb{R}^2$
     or $\mathbb{R}^3$.
   - **Analysis**: For a general boundary datum $c_0 \in H^1(\Omega)$ on a 2D or 3D Lipschitz domain,
     global membership $c|_{\Omega_-} \in H^2(\Omega_-)$ can fail at $\Gamma_D \subset \partial\Omega_-$.
     By the Morrey–Sobolev embedding $H^2(\Omega_-) \hookrightarrow C^0(\overline{\Omega_-})$ in
     dimensions $d \in \{2, 3\}$, any $H^2(\Omega_-)$ representative is essentially bounded near
     $\Gamma_D$, whereas $H^1(\Omega)$ contains nonnegative functions whose trace on $\Gamma_D$ has an
     unbounded $\log\log$ singularity.
   - **Counterexample (`Papers.arxiv_2608_22640.exists_steadyMinimizer_not_h2_agar`)**: On the 2D
     split unit disk (`splitUnitDisk`), with diffusivity ratio $d_0 = 1/2$ and a boundary datum
     $c_0 \in W^{1,2}(\Omega)$ satisfying $c_0 \ge 1$ a.e. and having a $\log\log$ singularity at
     $(0, -1) \in \Gamma_D$, every hypothesis of Theorem 2.1 holds, yet the unique
     minimizer $\hat{c}$ admits no global $W^{2,2}(\Omega_-)$ representative.
   - **Classical extension scoping (`Papers.arxiv_2608_22640.IsClassicalInterfaceSolution`)**:
     In `SteadyState3DInterface.lean`, the classical elliptic interface predicate
     `IsClassicalInterfaceSolution` and the forward Gauss–Green implications `(iii) ⇒ (ii) ⇒ (i)`
     (`Papers.arxiv_2608_22640.isSteadyWeakSolution_of_isClassicalInterfaceSolution`,
     `Papers.arxiv_2608_22640.isSteadyMinimizer_of_isClassicalInterfaceSolution`) are formulated for
     smooth `ContDiff ℝ 2` subdomain representatives `gPlus` and `gMinus` agreeing with `(c, ∇c)`
     a.e. on $\Omega_\pm$, rather than general $W^{2,2}(\Omega_\pm)$ normal-trace spaces.
   - **Sharp repair**: Interior regularity $c|_{\Omega_\pm} \in H^2_{\mathrm{loc}}(\Omega_\pm) \cap
     C^\infty(\Omega_\pm)$, the pointwise PDEs in $\Omega_\pm$, the equivalence `(i) ⇔ (ii)`, the
     implications `(iii) ⇒ (ii) ⇒ (i)`, the converse `(ii) ⇒ (iii)` for smooth subdomain
     representatives, and strict pointwise positivity in $\Omega_\pm$ all hold unconditionally
     (`Papers.arxiv_2608_22640.exists_agar_colony_h2_loc`,
     `Papers.arxiv_2608_22640.exists_smooth_agar_rep`,
     `Papers.arxiv_2608_22640.exists_smooth_colony_rep`,
     `Papers.arxiv_2608_22640.steadyState3D_minimizer_and_positivity`,
     `Papers.arxiv_2608_22640.isClassicalInterfaceSolution_iff_of_contDiff`).

2. **Missing $c_0 > 1$ condition for $\mu = 1$ in Proposition 3.3 (ii) (`li2026bacterial.tex:2005`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: Proposition 3.3 (ii)
     (`li2026bacterial.tex:2005`) states that the limiting interface concentration
     $\mu = \mu(a, c_0) \in (0, c_0)$ satisfies "$\mu = 1$ when $\kappa^2 (c_0 - 1)^2 = 2 \ln(e/2)$"
     (where $\kappa = d_0 / a$), without specifying $c_0 > 1$.
   - **Analysis**: Since $\mu(a, c_0) \in (0, c_0)$ always holds, $\mu = 1$ is impossible whenever
     $c_0 \le 1$, whereas $\kappa^2 (c_0 - 1)^2 = 2 \ln(e/2)$ also admits solutions with $0 < c_0 < 1$.
   - **Counterexample (`Papers.arxiv_2608_22640.exists_verticalLimZero_ne_one_of_sq_eq`)**: Taking
     $d_0 = 1$, $c_0 = 1/2$, and $a = 1 / (2\sqrt{2\ln(e/2)}) > 0$ gives
     $(d_0 / a)^2 (c_0 - 1)^2 = 2\ln(e/2)$ while $\mu(a, c_0) < 1/2 < 1$.
   - **Sharp repair (`Papers.arxiv_2608_22640.verticalLimZero_eq_one_iff`)**: For all $a, d_0, c_0 > 0$,
     $\mu(a, c_0) = 1 \iff c_0 > 1 \land (d_0 / a)^2 (c_0 - 1)^2 = 2\ln(e/2)$.

3. **Finite-height exponential upper bound in Proposition 3.4 (`li2026bacterial.tex:2439–2440`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: For a finite-height solution $c$ on $[-a, h]$ with
     $c(h) \le 1 \le c(0)$ and Monod threshold $c(z_*) = 1$, Proposition 3.4
     (`li2026bacterial.tex:2439–2440`) states
     $e^{-(z - z_*)} \le c(z) \le e^{-(z - z_*)/\sqrt{3}}$ for all $z_* < z \le h$.
   - **Analysis**: The first integral $[c'(z)]^2 = 2(\Lambda(c(z)) - \Lambda(c(h)))$ has
     $\Lambda(c(h)) > 0$ for finite $h$, and because $c'(h) = 0$, the finite-height profile flattens
     near $z = h$ and exceeds $e^{-(z - z_*)/\sqrt{3}}$ when $c(h)$ is close to $1$.
   - **Counterexample (`Papers.arxiv_2608_22640.exists_verticalSteadySol_gt_exp_div_sqrt_three`)**:
     At $a = 1$, $d_0 = 10$, $c_0 = 5/4$, $h = 11/10$, all hypotheses $c(h) \le 1 \le c(0)$ hold, yet
     $c(h) > e^{-(h - z_*)/\sqrt{3}}$.
   - **Sharp repair**:
     - The lower bound $e^{-(z - z_*)} \le c(z)$ holds unconditionally on $[z_*, h]$
       (`Papers.arxiv_2608_22640.verticalSteadySol_ge_exp_of_monodHeight_le`).
     - For finite $h$, the sharp two-sided hyperbolic-cosine bounds
       $\cosh(h - z) / \cosh(h - z_*) \le c(z) \le \cosh((h - z)/\sqrt{2}) / \cosh((h - z_*)/\sqrt{2})$
       and explicit upper bound $c(z) \le 2 e^{-(z - z_*)/\sqrt{2}}$ hold on $[z_*, h]$
       (`Papers.arxiv_2608_22640.verticalSteadySol_cosh_bounds_of_monodHeight_le`,
       `Papers.arxiv_2608_22640.verticalSteadySol_exp_upper_of_monodHeight_le`).
     - For the infinite-height profile $c_\infty$, the exact two-sided exponential bounds
       $e^{-(z - z_*)} \le c_\infty(z) \le e^{-(z - z_*)/\sqrt{3}}$ hold for all $z \ge z_*$
       (`Papers.arxiv_2608_22640.verticalInfSol_exp_bounds_of_monodHeight_le`).

4. **Closed-form formula for $z_*(q)$ in Proposition 3.4 (`li2026bacterial.tex:2448–2450`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: The displayed formula for $z_*(q)$ in
     Proposition 3.4 (`li2026bacterial.tex:2448–2450`) states
     $z_*(q) = 2(\sqrt{\xi(q_0)} - \sqrt{\xi(q)}) = -2(q_0 + \sqrt{\xi(q)})$ for $q = c'(0^+)$,
     $q_0 = \kappa(1 - c_0)$, and $\xi(q) = [c'(z_*)]^2$.
   - **Analysis**: On $[0, z_*]$ where $c(z) \ge 1$, $c'' = c / (1 + c) \in [1/2, 1)$ with strict
     inequality $c'' > 1/2$ wherever $c > 1$, giving $z_* < 2(|q| - \sqrt{\xi(q)}) < -2(q_0 + \sqrt{\xi(q)})$
     whenever $c(0) > 1$.
   - **Counterexamples (`Papers.arxiv_2608_22640.verticalMonodHeight_lt_paper_rhs`, `Papers.arxiv_2608_22640.exists_verticalMonodHeight_ne_paper_rhs`)**:
     For every parameter tuple with $c(h) \le 1 < c(0)$—instantiated explicitly at $a = 1$, $d_0 = 2$,
     $c_0 = 2$ and sufficiently large $h$—the true Monod threshold height satisfies
     $z_* < -2(q_0 + \sqrt{\xi(q)})$.
   - **Sharp repair**:
     - Exact quadrature identity
       $z_* = \int_1^{c_0 + q / \kappa} [\xi(q) + 2(\Lambda(u) - \Lambda(1))]^{-1/2}\,du$
       (`Papers.arxiv_2608_22640.verticalMonodHeight_eq_integral`).
     - Sharp two-sided flux bounds
       $|q| - \sqrt{\xi(q)} \le (-q - \sqrt{\xi(q)}) / \lambda(c(0)) \le z_* \le 2(|q| - \sqrt{\xi(q)})$
       (`Papers.arxiv_2608_22640.verticalMonodHeight_ge_abs_flux_sub_sqrt`,
       `Papers.arxiv_2608_22640.verticalMonodHeight_flux_bounds`).

5. **Unguarded level-set constant $C_2 = C_1 / |c'_\infty(h_\nu)|$ in Proposition 3.5 (iii) (`li2026bacterial.tex:2696–2699`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: For any $\nu \in (0, c_0)$ and $h > h_\nu$,
     Proposition 3.5 (iii) (`li2026bacterial.tex:2696–2699`) bounds the level-set
     error by $|z_*^h - z_*^\infty| \le C_2 e^{-\gamma h / 2}$ with $C_2 := C_1 / |c'_\infty(h_\nu)|$,
     applying the colony slope lower bound $|c'_\infty(z)| \ge |c'_\infty(h_\nu)|$ on $[z_*^\infty, z_*^h]$.
   - **Analysis**: When $\nu > c_\infty(0)$ so $z_*^\infty, z_*^h \in (-a, 0)$ lie in the agar layer,
     the agar slope is $-(c_0 - c_\infty(0))/a$, which can be strictly smaller than $|c'_\infty(h_\nu)|$
     when $d_0$ and $a$ scale proportionally at fixed $\kappa = d_0 / a$.
   - **Counterexample (`Papers.arxiv_2608_22640.exists_verticalSteadyLevel_sub_gt_paper_bound`)**:
     With $c_0 = 3/2$, $\nu = 1$, fixed $\kappa = d_0 / a = 1/2$, and sufficiently large $a$ and $h > h_\nu$,
     $|z_*^h - z_*^\infty| > (C_1 / |c'_\infty(h_\nu)|) e^{-\gamma h / 2}$.
   - **Sharp repair (`Papers.arxiv_2608_22640.verticalLevelSlopeRepaired`, `Papers.arxiv_2608_22640.abs_verticalSteadyLevel_sub_verticalInfLevel_le_repaired`)**:
     Replacing $|c'_\infty(h_\nu)|$ by the global slope lower bound on $[-a, h_\nu]$,
     $m_{\mathrm{rep}} := \min\!\bigl((c_0 - c_\infty(0))/a,\, |c'_\infty(h_\nu)|\bigr) > 0$, yields
     $|z_*^h - z_*^\infty| \le (C_1 / m_{\mathrm{rep}}) e^{-\gamma h / 2}$ for all $\nu \in (0, c_0)$
     and all $h > h_\nu$ (and directly implies the downstream exponential level-set convergence in
     Theorem 3.7, formalized in `Papers.arxiv_2608_22640.abs_verticalMovingMonodLevel_sub_le_repaired`
     and `Papers.arxiv_2608_22640.exists_verticalMovingMonodLevel_exp_bound`).

6. **Reversed flux inequality in Proposition 3.4 (`li2026bacterial.tex:2465`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: The statement of Proposition 3.4
     (`li2026bacterial.tex:2465`) writes "$q_0 = \kappa(1 - c_0)$ and $\xi(q_h) = 0$, respectively,
     and $-\kappa c_0 \le q_h < q_0 < 0$" (while writing $q \in [q_0, q_h]$ in the formulas for
     $z_*(q)$ and $\xi(q)$ at lines 2450 and 2456).
   - **Analysis**: In the paper's own proof (`li2026bacterial.tex:2586–2591`), $\xi$ is strictly
     decreasing on $(-\kappa c_0, 0)$ with $\xi(q_0) = q_0^2 > 0$ and $\xi(0^-) < 0$, so its unique
     zero $q_h = \mathrm{verticalFluxZero}\ a\ d_0\ c_0$ satisfies $q_h \in (q_0, 0) \subset (-\kappa c_0, 0)$,
     where $\kappa = d_0 / a$ and $q_0 = -\kappa(c_0 - 1) = (d_0 / a)(1 - c_0)$; this also matches
     the nonemptiness of $[q_0, q_h]$ in the formulas for $z_*(q)$ and $\xi(q)$.
   - **Refutation & witness (`Papers.arxiv_2608_22640.not_verticalFluxZero_lt_flux0`, `Papers.arxiv_2608_22640.exists_verticalFluxZero_gt_flux0`)**:
     Under all standing hypotheses $0 < a, d_0, c_0, h$ and $c(h) \le 1 \le c(0)$,
     `not_verticalFluxZero_lt_flux0` refutes $q_h < q_0$, and `exists_verticalFluxZero_gt_flux0`
     exhibits an explicit positive parameter witness satisfying $c(h) \le 1 \le c(0)$ with
     $\neg(q_h < q_0)$ and $q_0 < q_h$.
   - **Sharp repair (`Papers.arxiv_2608_22640.verticalFlux_bounds`, `Papers.arxiv_2608_22640.not_verticalFluxZero_lt_flux0`)**:
     The sharp threshold ordering is $-\kappa c_0 < q_0 < q_h < 0$, with interface flux
     $c'(0^+) \in [q_0, q_h]$.

7. **Interface normal-derivative notation in Theorem 2.1 (Eq. (2.19c), `li2026bacterial.tex:1021–1022`)**:
   - **Source statement (`arXiv:2608.22640v1`)**: Equation (2.19c) in Theorem 2.1 (iii) writes
     $\partial_z c|_{\Omega_+} = d_0 \partial_z c|_{\Omega_-}$ on a general Lipschitz interface
     $\Gamma$ in $\mathbb{R}^2$ or $\mathbb{R}^3$.
   - **Analysis**: Step 2 of the source proof (`li2026bacterial.tex:1168, 1182`) integrates by parts
     against the normal derivative $\partial_n c|_{\Omega_+} = d_0 \partial_n c|_{\Omega_-}$ along
     the interface normal $\boldsymbol{n}$ from $\Omega_-$ to $\Omega_+$ (whereas $\partial_z$ is the
     vertical coordinate derivative from the 1D/quasi-3D model). For curved or vertical
     interfaces (such as the concentric disk in `SteadyState3DWitness.lean` and the vertical
     interface `{x 0 = 0}` in `SteadyState3DRectWitness.lean`), the vertical derivative $\partial_z$
     differs from the interface normal derivative $\partial_n$.
   - **Formalization**: `Papers.arxiv_2608_22640.IsClassicalInterfaceSolution` and
     `Papers.arxiv_2608_22640.interfaceFluxJump` formalize the true normal diffusive flux jump
     $\langle \nabla g_+, \nu \rangle - d_0 \langle \nabla g_-, \nu \rangle = 0$ along
     `TauCeti.reducedBoundary volume Ω ΩPlus`, matching both the weak variational formulation
     `Papers.arxiv_2608_22640.IsSteadyWeakSolution` and the paper's proof (`(i) ⇔ (ii) ⇔ (iii)` in
     `Papers.arxiv_2608_22640.isClassicalInterfaceSolution_iff_of_contDiff`, as well as the explicit
     2D disk and rectangle witnesses `Papers.arxiv_2608_22640.exists_pos_isClassicalInterfaceSolution`
     and `Papers.arxiv_2608_22640.exists_pos_isClassicalInterfaceSolution_with_neumann`).
