# Solving the Sylvester Equation in Banach Modules (`arXiv:2605.13419v1`)

Lean 4 formalization of Bogdan D. Djordjević, *Solving the Sylvester equation in Banach modules* (`arXiv:2605.13419v1`).

## Formalization Notes

1. **Missing coupling condition $u + v = a^{-1} c b^{-1}$ in `Lemma \label{uvsyl}` (`Sylvester_equation_in_Banach_bimodules.tex:631-644` in `arXiv:2605.13419v1`)**
   - **Note**: In `arXiv:2605.13419v1`, `Lemma \label{uvsyl}` states that for arbitrary $u, v \in M$, the following are equivalent: (a) the ordered pair $(u, v)$ satisfies any two conditions in eq. `(28)` (hence all four relations `(24)`–`(27)`), (b) $au - ub = a\bar{c}b^{-1}$, and (c) $av - vb = -a^{-1}\bar{c}b$. While `(a)` implies both `(b)` and `(c)`, condition `(b)` constrains only $u$ and condition `(c)` constrains only $v$; without coupling $(u, v)$ via $u + v = a^{-1} c b^{-1}$, neither `(b)` nor `(c)` implies `(a)`.
   - **Lean counterexample**: `Papers.arxiv_2605_13419.not_uvsyl_literal_counterexample` in [`ParameterSystem.lean`](Papers/arxiv_2605_13419/ParameterSystem.lean) instantiates the complex Banach bimodule $(A_1, A_2, M) = (\mathbb{C}, \mathbb{C}, \mathbb{C})$ with $a = b = 1$, $c = 0$, $u = 0$, and $v = 1$, where both $au - ub = a\bar{c}b^{-1}$ ($0 = 0$) and $av - vb = -a^{-1}\bar{c}b$ ($0 = 0$) hold while $u + v = 1 \neq 0 = a^{-1} c b^{-1}$ and $av + ub = 1 \neq 0 = \bar{c}$.
   - **Formalization**: `Papers.arxiv_2605_13419.uvsyl_repaired_tfae`, `Papers.arxiv_2605_13419.exists_v_uvsyl_iff`, and `Papers.arxiv_2605_13419.exists_u_uvsyl_iff` in [`ParameterSystem.lean`](Papers/arxiv_2605_13419/ParameterSystem.lean) prove the exact equivalences obtained when $u + v = a^{-1} c b^{-1}$ is included (or when the companion variable is existentially quantified).

## Source & Attribution

- **Title**: *Solving the Sylvester equation in Banach modules*
- **Author(s)**: Bogdan D. Djordjević
- **Copyright**: Copyright © 2026 Bogdan D. Djordjević (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.13419 (`arXiv:2605.13419v1`); arXiv math.FA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, and corollaries in Sections 1.2, 2, 3, and 4 of `arXiv:2605.13419v1` are formalized in Lean 4 on canonical Mathlib Banach algebra, Banach bimodule, Bochner integral, spectrum, exponential, and $L^2(\mathbb{R})$ Fourier transform carriers under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `Lemma \label{uvsyl}` (`Sylvester_equation_in_Banach_bimodules.tex:631-644`), equivalence between the four-equation system for $(u, v)$ and either uncoupled equation $au - ub = a\bar{c}b^{-1}$ or $av - vb = -a^{-1}\bar{c}b$ requires coupling $(u, v)$ via $u + v = a^{-1} c b^{-1}$; see `## Formalization Notes` for a compiling counterexample to the literal uncoupled statement and the sharp repaired equivalences.

## Module Overview

| Module | Source Section | Main Formalized Results |
|:--- |:--- |:--- |
| [`Papers.arxiv_2605_13419`](Papers/arxiv_2605_13419/) | Barrel | Re-exports all modules of the formalization |
| [`RegularSylvester`](Papers/arxiv_2605_13419/RegularSylvester.lean) | Sections 1.2 & 2.1 | Open right half-plane $\mathbb{H}_r$, sectors $\Lambda_\theta$, exponential decay bounds (`Lemma \label{expa}`), Bochner integral solution to $a\bar{c} + \bar{c}b = c$ (`Lemmas \label{regeq,sylreg,sylsolm+}`), and quadratic Sylvester equations on $\Lambda_{\pi/3}$ and $\Lambda_{\pi/4}$ |
| [`Intertwining`](Papers/arxiv_2605_13419/Intertwining.lean) | Section 2.2 | Singular Sylvester equation $ax - xb = c$, uniqueness criterion (`Example 2.1`), intertwining decomposition $c = c_1 - c_2$ (`Lemma \label{C1C2Y,solparinv}`), and intertwining sets $\Omega, \Omega_0, \Omega_c$ (`Corollary 2.1`) |
| [`MatrixAlgebra`](Papers/arxiv_2605_13419/MatrixAlgebra.lean) | Section 3 (3.1–3.3) | $2 \times 2$ bimodule matrix ring $\mathcal{M}$, diagonal elements $N_0^\pm, N_0^2$, primary vs. nonprimary square roots in $(\sqrt{N_0^2})^\sim_-$ (`Lemma \label{homsylsqrtM}`, `Theorem \label{0,0}`), and upper-triangular commutant subalgebra $\mathcal{M}_0$ (`Lemma \label{n0+}`, `Theorem \label{main1}`) |
| [`FourierExample`](Papers/arxiv_2605_13419/FourierExample.lean) | Section 3.3 (`Example 3.1`) | Concrete infinite-dimensional realization on $\mathcal{B}(L^2(\mathbb{R}))$ via the Plancherel Fourier transform $\mathcal{F}$ and parity involution |
| [`InhomogeneousMatrix`](Papers/arxiv_2605_13419/InhomogeneousMatrix.lean) | Section 3.4 | Unit group $\mathcal{M}_0^{-1}$ (`Proposition 3.1`), factorization correspondence (`Lemma \label{MN1N2C}`), matrix solvability and particular solutions $x_u, x_v$ (`Theorem \label{part}`), impossibility of $ax - xa = 1_A$ (`Corollary \label{axxa1}`), and reduction to the $(u, v)$ system (`Corollary \label{gensystemsol}`) |
| [`ParameterSystem`](Papers/arxiv_2605_13419/ParameterSystem.lean) | Section 4 & 4.1 | Equivalence of any two of the four parameter equations (`Lemma \label{2of4}`), counterexample and repaired equivalences for `Lemma \label{uvsyl}`, sector $\Lambda_{\pi/3}$ equivalence (`Theorem \label{4of2}`), quadratic matrix equation $Y N_1 Y = N_2$, and $(u, v)$ / $v - u$ solvability (`Theorem \label{upmv}`) |
