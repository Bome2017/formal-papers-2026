# Physical properties of elementary particles: Inertia and Interaction

## Formalization Notes

### Section 3 (`inertia2.tex:271`): Curl-orthogonality of $\mathbf{A}(\mathbf{u}) = \mathbf{g}(t, \mathbf{r}) \times \mathbf{u}$

- **Location**: `inertia2.tex`, line 271 (Section 3, "The interaction Lagrangian"), referring to the curl-orthogonality equation on line 268.
- **Statement in source**: The text states that both linear velocity-dependent vector potentials $\mathbf{A} = f(t, \mathbf{r})\mathbf{u}$ and $\mathbf{A} = \mathbf{g}(t, \mathbf{r}) \times \mathbf{u}$ satisfy the curl-orthogonality relation
  $$\sum_{k=1}^3 \left(\frac{\partial A_j}{\partial u_k} - \frac{\partial A_k}{\partial u_j}\right) u_k = 0, \qquad j = 1, 2, 3.$$
- **Mathematical analysis**:
  - For $\mathbf{A}(\mathbf{u}) = f\mathbf{u}$, the Jacobian $\partial A_j / \partial u_k = f \delta_{jk}$ is symmetric, so the curl-orthogonality relation holds identically (`Papers.arxiv_2603_08456.radialVectorPotential_curlOrthogonality`).
  - For $\mathbf{A}(\mathbf{u}) = \mathbf{g} \times \mathbf{u}$, the Jacobian $\partial A_j / \partial u_k = -\varepsilon_{jkl} g_l$ is skew-symmetric, so $\partial A_j / \partial u_k - \partial A_k / \partial u_j = -2\varepsilon_{jkl} g_l$ and the left-hand side of the curl-orthogonality equation evaluates to
    $$\sum_{k=1}^3 \left(\frac{\partial A_j}{\partial u_k} - \frac{\partial A_k}{\partial u_j}\right) u_k = 2 (\mathbf{g} \times \mathbf{u})_j$$
    (`Papers.arxiv_2603_08456.crossVectorPotential_curlOrthogonality_eq`). Thus the curl-orthogonality relation holds if and only if $\mathbf{g} \times \mathbf{u} = \mathbf{0}$.
  - The subsequent remark at `inertia2.tex:271`—that $\mathbf{u} \cdot (\mathbf{g} \times \mathbf{u}) = 0$, so $L_I = A_0 + \mathbf{u} \cdot \mathbf{A}$ reduces to a velocity-independent scalar potential—remains valid (`Papers.arxiv_2603_08456.crossVectorPotential_dot_self_eq_zero`).
- **Counterexample**: Taking $\mathbf{g} = (1, 0, 0)$ and $\mathbf{u} = (0, c, 0)$ with $c > 0$ (which satisfies the standing constant-speed condition $\mathbf{u} \cdot \mathbf{u} = c^2$) yields a third component equal to $2c \neq 0$ (`Papers.arxiv_2603_08456.crossVectorPotential_curlOrthogonality_counterexample`).

## Source & Attribution

- **Title**: *Physical properties of elementary particles: Inertia and Interaction*
- **Author(s)**: Martín Rivas
- **Copyright**: Copyright © 2026 Martin Rivas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.08456 (`arXiv:2603.08456v1`); arXiv physics.class-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, algebraic and differential identities, conservation laws, dynamical equations, energy-momentum balance relations, and spin bounds in Sections 1–5 of `arXiv:2603.08456v1` (`inertia2.tex`), proved in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Heuristic quantization remarks and physical conjectures regarding the emergence of photons, gluons, and weak intermediate bosons are prose discussions outside the formal mathematical statements.

One statement discrepancy in Section 3 (`inertia2.tex:271`) concerning the curl-orthogonality condition for $\mathbf{A}(\mathbf{u}) = \mathbf{g} \times \mathbf{u}$ is documented with a machine-checked counterexample in `## Formalization Notes`.

## Module Map

- `Papers/arxiv_2603_08456.lean` — Root module importing all components below.
- `Papers/arxiv_2603_08456/Kinematics.lean` — Relativistic Lorentz factor, Poincaré two-point non-transitivity, canonical linear momentum, free Hamiltonian, total angular momentum, center-of-charge spin, kinematical momentum, and free conservation laws (`inertia2.tex:54-117`).
- `Papers/arxiv_2603_08456/CenterOfMass.lean` — Center-of-mass position $\mathbf{q}$, relativistic dispersion relations $\mathbf{p} = \gamma(v)m\mathbf{v}$ and $H = \gamma(v)mc^2$, center-of-charge and center-of-mass spin evolution, center-of-mass frame circular motion, acceleration form of $\mathbf{q} - \mathbf{r}$, Poincaré Casimir invariants $p^\mu p_\mu$ and $w^\mu w_\mu$, and the classical Dirac Hamiltonian (`inertia2.tex:118-203`).
- `Papers/arxiv_2603_08456/InteractionLagrangian.lean` — Reparametrization-invariant interaction Lagrangian $\widetilde{L}_I$, Euler four-potential decomposition $L_I = A_0 + \mathbf{u} \cdot \mathbf{A}$, velocity-gradient identities, curl-orthogonality condition, radial and cross-product vector-potential analyses (including the counterexample for $\mathbf{A} = \mathbf{g} \times \mathbf{u}$), and zero-degree velocity homogeneity (`inertia2.tex:205-274`).
- `Papers/arxiv_2603_08456/DynamicsAndRadiation.lean` — Coupled first-order center-of-mass and center-of-charge dynamical equations, constant-speed invariance, radiation-reaction momentum rate, energy-radiation power balance, and the superluminal center-of-charge spin bound (`inertia2.tex:276-309`).
- `## Formalization Notes` — Formalization notes documenting the statement discrepancy in `inertia2.tex:271`.
