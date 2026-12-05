# Quantized Thermal Current Vortices (`arXiv:2605.24158v1`)

Lean 4 formalization of the mathematical derivations in Ferenc Márkus and Katalin Gambár,
*Quantized thermal current vortices* (`arXiv:2605.24158v1`).

## Formalization Notes

1. **Temperature factor in quantized entropy circulation (Section 4, Eq. (19), `Quantized_thermal_current_vortices_3.tex`, line 210)**
   - **Printed statement**: Equation (19) prints
     $$\oint \mathbf{J}'_{s\perp}\,{\mathrm{d}}s = -\eta T \frac{h}{e} n = -\eta T \Phi_0 n,$$
     placing the temperature $T$ in the numerator.
   - **Note**: Equation (14) (`Quantized_thermal_current_vortices_3.tex`, line 174) defines the transverse entropy current by $\mathbf{J}'_{s\perp} = \mathbf{J}'_\perp / T$, and Section 3 (line 177) assumes a locally homogeneous temperature $T = T_0 \ne 0$ along the vortex region. Combining $\mathbf{J}'_{s\perp} = T_0^{-1}\mathbf{J}'_\perp$ with Equation (18) ($\oint \mathbf{J}'_\perp\,{\mathrm{d}}s = -\eta \frac{h}{e} n = -\eta \Phi_0 n$) yields $T_0$ in the denominator:
     $$\oint \mathbf{J}'_{s\perp}\,{\mathrm{d}}s = -\frac{\eta}{T_0}\frac{h}{e} n = -\frac{\eta}{T_0}\Phi_0 n.$$
   - **Lean 4 verification**:
     - Counterexample: `Papers.arxiv_2605_24158.errata_eq19_entropyCirculation_discrepancy` in [`FluxQuantization.lean`](Papers/arxiv_2605_24158/FluxQuantization.lean) proves that for every $T_0 \notin \{0, 1, -1\}$, $\eta \ne 0$, $h \ne 0$, $e \ne 0$, and $n \in \mathbb{Z} \setminus \{0\}$, the exact circulation $-\frac{\eta}{T_0}\Phi_0 n$ is unequal to the printed $-\eta T_0 \Phi_0 n$.
     - Corrected statement: `Papers.arxiv_2605_24158.quantizedEntropyCirculation_corrected` in [`FluxQuantization.lean`](Papers/arxiv_2605_24158/FluxQuantization.lean).

## Source & Attribution

- **Title**: *Quantized thermal current vortices*
- **Author(s)**: Ferenc Márkus, Katalin Gambár
- **Copyright**: Copyright © 2026 Ferenc Márkus, Katalin Gambár (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.24158 (`arXiv:2605.24158v1`); arXiv cond-mat.mes-hall (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, identities, vector-calculus solenoidality results, Larmor precession
equations, circular contour integrals, Sommerfeld flux quantization derivations, and Bohr–Landau
orbit radius formulas in Sections 1–4 of `arXiv:2605.24158v1` are formalized and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Experimental measurements cited in Section 1 and qualitative physical discussions regarding
  skyrmion thermal stability in nanotubes and MXene scrolls (Sections 5–6) are phenomenological
  context rather than formal mathematical theorems.
- A typographical temperature-factor discrepancy in Eq. (19) is documented with a formal
  counterexample and corrected statement in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2605_24158.lean`](Papers/arxiv_2605_24158/): Root umbrella importing both
  formalization modules.
- [`Papers/arxiv_2605_24158/ClassicalHall.lean`](Papers/arxiv_2605_24158/ClassicalHall.lean): Lorentz-like thermal Hall
  action $\mathbf{E} = \mathbf{B} \times \mathbf{J}_q$ and deflection rate
  $\Delta \mathbf{J}_\perp / \Delta t = \varepsilon (\mathbf{B} \times \mathbf{J}_q)$ (Eqs. (1)–(3),
  Figs. 1–2), axis-aligned evaluation $(0, \varepsilon B_0 J_0, 0)$ (Eqs. (5)–(7)), divergence-free
  deflected thermal and entropy currents $\nabla \cdot \mathbf{J}_\perp = 0$ and
  $\nabla \cdot \mathbf{J}'_{s\perp} = 0$ under Fourier heat conduction $\mathbf{J}_q = \kappa \nabla T$
  in a homogeneous magnetic field (Eqs. (4), (8), (14)–(15)), and Larmor-like precession of the
  self-deflecting current and convective velocity along closed circular orbits (Eqs. (9)–(13), Fig. 3).
- [`Papers/arxiv_2605_24158/FluxQuantization.lean`](Papers/arxiv_2605_24158/FluxQuantization.lean): Thermal Hall angle
  $\theta_H = \kappa_{xy}/\kappa_{xx}$ and macroscopic curvature radius $R = l/\theta_H$ (Sec. 1),
  symmetric-gauge vector potential $\mathbf{A}(x) = \frac{1}{2}\mathbf{B}_0 \times x$ with
  $\nabla \times \mathbf{A} = \mathbf{B}_0$ and $\oint_{C_r} \mathbf{A} \cdot d\mathbf{s} = \pi r^2 B_0$
  (Eq. (16)), quantized thermal and entropy vortex circulations from Sommerfeld flux quantization
  (Eqs. (17)–(19)), quantized current–radius product $(J'_\perp r)_n = -(\eta \hbar / e) n =
  -(\eta \Phi_0 / (2\pi)) n$ (Eq. (20)), Bohr–Landau cyclotron radii
  $r_n = \sqrt{\hbar / (e B)} \sqrt{n}$ (Eqs. (21)–(23)), quantized thermion current densities
  $J'_{\perp n}$ (Eqs. (24)–(28), Fig. 4), the Eq. (19) discrepancy counterexample, and a joint
  physical-realization theorem.
- `## Formalization Notes`: Formal note and counterexample for Eq. (19).
