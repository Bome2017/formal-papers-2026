# Strong-Disorder Expansion of the Root-Averaged Density of States for the Anderson Model on the Bethe Lattice (`arXiv:2605.00478v1`)

Lean 4 formalization of Masahiro Kaminaga, *Strong-disorder expansion of the root-averaged density of states for the Anderson model on the Bethe lattice* (`arXiv:2605.00478v1`, 2026), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

No mathematical discrepancies were found in the compiled source `BetheLatticeDSarXiv.tex` (`arXiv:2605.00478v1`).

### Formalization Conventions & Generalizations

1. **Branching parameter $q$ (`Section 2`, line 228)**: The source paper assumes $q \ge 2$ throughout Section 2 so that the Bethe lattice $\mathbb{T}_q$ is a nonamenable tree with boundary-to-volume ratio $(q - 1)/q > 0$ (Remark 2.3). In the formalization, the combinatorial walk expansion, single-site analytic continuation, and main resolvent and density-of-states theorems (`exists_holomorphic_continuation_avgDiagResolvent`, `exists_strongDisorder_dos_expansion`) are proved for arbitrary $q : \mathbb{N}$ (covering $(q + 1)$-regular trees for all $q \ge 0$), while the sphere-to-ball volume limit `tendsto_card_betheSphere_div_betheBall` explicitly retains the hypothesis `2 ≤ q`.
2. **Uniform boundedness of random potential configurations (`Section 2`, lines 244–246)**: Because the source assumes the common single-site law $\mu$ of the i.i.d. random variables $\{\omega_x\}_{x \in \mathbb{T}_q}$ has compact support, `IsBetheIIDPotential` explicitly records both `IsCompact μ.support` and a uniform pointwise bound `∃ B : ℝ, ∀ x ω₀, |ω x ω₀| ≤ B` so that the multiplication operator $V_\omega$ is everywhere bounded on $\ell^2(\mathbb{T}_q)$ for every sample point $\omega_0 \in \Omega$.
3. **Stieltjes transform sign convention (`Section 2`, eq. `(eq:single-site-transform)`; `Section 5`, eq. `(eq:dos-stieltjes)`)**: The paper defines $s_1(\zeta) = \int_{\mathbb{R}} (t - \zeta)^{-1}\,d\mu(t)$ and $m_\lambda(z) = \int_{\mathbb{R}} (E - z)^{-1}\,dN_\lambda(E)$ for $\mathrm{Im}\,z > 0$, matching `MeasureTheory.resolventTransform` directly (`singleSiteTransform_one_eq_resolventTransform`, `resolventTransform_dosMeasure_eq`).

## Source & Attribution

- **Title**: *Strong-disorder expansion of the root-averaged density of states for the Anderson model on the Bethe lattice*
- **Author(s)**: Masahiro Kaminaga
- **Copyright**: Copyright © 2026 Masahiro Kaminaga (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.00478 (`arXiv:2605.00478v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2605.00478v1` (compiled source `BetheLatticeDSarXiv.tex`, lines 1–1453).
- **Scope**: Formalizes all definitions, intermediate lemmas (`lem:odd-vanish`, `lem:low-coefficients`, `lem:coefficient-structure`, `lem:single-site-continuation`, `lem:Mn-bound`), both main theorems (`thm:main-resolvent` in both scaled and unscaled variables, and `thm:main-dos` together with the even-truncation remark), the boundary-to-volume growth calculation on $\mathbb{T}_q$, and the complete explicit two-term expansion and endpoint singularity analysis for the uniform single-site distribution on $[-a, a]$.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2605_00478` and are re-exported by [`Papers/arxiv_2605_00478.lean`](Papers/arxiv_2605_00478/):

- [`BetheWalks.lean`](Papers/arxiv_2605_00478/BetheWalks.lean): Models the $(q + 1)$-regular Bethe lattice $\mathbb{T}_q$ via `SimpleGraph.regularTreeGraph (q + 1)`, defines rooted closed walks $\Gamma_n(0, 0)$, vertex occupation numbers $\nu_\gamma(x)$, and multiplicity profiles $m_k(\gamma)$, proves $|\Gamma_n(0, 0)| \le (q + 1)^n$, odd-length vanishing (`lem:odd-vanish`), exact walk classifications for $n \in \{0, 2, 4\}$ (`lem:low-coefficients`), and the sphere-to-ball volume limit $(q - 1)/q$ for $q \ge 2$.
- [`SingleSiteContinuation.lean`](Papers/arxiv_2605_00478/SingleSiteContinuation.lean): Defines the single-site Stieltjes transforms $s_k(\zeta) = \int_{\mathbb{R}} (t - \zeta)^{-k}\,d\mu(t)$, the complex $\delta$-neighborhood $\Omega_\delta(I)$, and the local analyticity predicate `HasLocalAnalyticDensity`; proves Cauchy contour deformation onto the lower boundary arc $\eta$ of $\Omega_{\delta_0}(I)$ and establishes holomorphic continuation and the uniform bound $|s_k(\zeta)| \le C_\delta (\delta_0 - \delta)^{-k}$ on $\Omega_\delta(I)$ (`lem:single-site-continuation`).
- [`Model.lean`](Papers/arxiv_2605_00478/Model.lean): Constructs the Hilbert space $\ell^2(\mathbb{T}_q)$ (`lp (fun _ : BetheVertex q => ℂ) 2`), canonical orthonormal vertex basis $\{\delta_x\}$, self-adjoint adjacency operator $A$ with $\|A\| \le q + 1$, random potential $V_\omega$, Anderson Hamiltonian $H_{\lambda,\omega} = A + \lambda V_\omega$, diagonal resolvent $D_{\lambda,\omega}(z)^{-1}$, full resolvent $(H_{\lambda,\omega} - z)^{-1}$, diagonal Green function $G_{\lambda,\omega}(0, 0; z)$, averaged diagonal resolvent $m_\lambda(z)$, and the i.i.d. compactly supported potential predicate `IsBetheIIDPotential`.
- [`RandomWalkExpansion.lean`](Papers/arxiv_2605_00478/RandomWalkExpansion.lean): Proves norm convergence of the Neumann series for $(H_{\lambda,\omega} - z)^{-1}$ when $\mathrm{Im}\,z > q + 1$, derives the closed-walk expansion of $G_{\lambda,\omega}(0, 0; z)$ and the scaled expansion $m_\lambda(\lambda\zeta) = \sum_{n=0}^\infty \lambda^{-n-1} M_n(\zeta)$, proves odd coefficient vanishing (`lem:odd-vanish`), computes $M_0, M_2, M_4$ explicitly (`lem:low-coefficients`), and establishes the occupation-profile monomial representation of $M_n$ for even $n$ (`lem:coefficient-structure`).
- [`DensityOfStatesMeasure.lean`](Papers/arxiv_2605_00478/DensityOfStatesMeasure.lean): Proves holomorphicity of $m_\lambda(z)$ on $\mathbb{C}_+$, defines the single-configuration root spectral measure $\langle \delta_0, E_{H_{\lambda,\omega}}(\cdot)\delta_0 \rangle$ and the root-averaged density of states measure $N_\lambda(B) = \mathbb{E}[\langle \delta_0, E_{H_{\lambda,\omega}}(B)\delta_0 \rangle]$, and proves the Stieltjes transform relation $m_\lambda(z) = \int_{\mathbb{R}} (E - z)^{-1}\,dN_\lambda(E)$.
- [`MainTheorems.lean`](Papers/arxiv_2605_00478/MainTheorems.lean): Proves the coefficient growth bound $|M_n(\zeta)| \le (q + 1)^n K_\delta^{n+1}$ (`lem:Mn-bound`), uniform convergence and holomorphic continuation of $\zeta \mapsto m_\lambda(\lambda\zeta)$ to $\Omega_\delta(I)$ (`exists_holomorphic_continuation_avgDiagResolvent` and `exists_holomorphic_continuation_avgDiagResolvent_unscaled`, corresponding to `thm:main-resolvent`), and Stieltjes inversion yielding absolute continuity, real-analyticity, and the strong-disorder expansion of the root-averaged density of states on $\lambda I$ (`exists_strongDisorder_dos_expansion` and `exists_strongDisorder_dos_expansion_even`, corresponding to `thm:main-dos`).
- [`UniformStieltjes.lean`](Papers/arxiv_2605_00478/UniformStieltjes.lean): Instantiates the model and local analyticity assumption on the i.i.d. uniform distribution $d\mu(t) = (2a)^{-1}\chi_{[-a,a]}(t)\,dt$ ($a > 0$) on $\mathbb{T}_q$, and computes $s_1(\zeta)$, $s_k(\zeta)$ ($k \ge 2$), $s_2(\zeta)$, and the real-axis boundary value $s_1(\xi + i0)$.
- [`UniformExpansion.lean`](Papers/arxiv_2605_00478/UniformExpansion.lean): Proves the explicit formulas $M_2(\zeta) = -(q + 1)(a^2 - \zeta^2)^{-1} s_1(\zeta)$ and $a_2(\xi) = -(q + 1)/(2a(a^2 - \xi^2))$, instantiates `exists_strongDisorder_dos_expansion` to obtain the two-term expansion $n_\lambda(\lambda\xi) = (2a)^{-1}\lambda^{-1} - \frac{q+1}{2a(a^2 - \xi^2)}\lambda^{-3} + r_{3,\lambda}(\xi)$ with $|r_{3,\lambda}(\xi)| \le \pi^{-1} C_{3,\delta} \lambda^{-5}$, and proves $|a_2(\xi)| \to \infty$ as $\xi \to a^-$ and $\xi \to (-a)^+$.

## Key Theorems

| Source Item (`arXiv:2605.00478v1`) | Lean Declaration (`Papers.arxiv_2605_00478`) |
|:--- |:--- |
| Theorem 2.1 | `exists_holomorphic_continuation_avgDiagResolvent`, `exists_holomorphic_continuation_avgDiagResolvent_unscaled` |
| Theorem 2.2 | `exists_strongDisorder_dos_expansion` |
| Remark 2.4 (even-order truncation) | `exists_strongDisorder_dos_expansion_even` |
| Lemma 3.1 | `isEmpty_closedWalk_of_odd`, `walkCoeff_of_odd` |
| Lemma 3.2 | `walkCoeff_zero`, `walkCoeff_two`, `walkCoeff_four` |
| Lemma 3.3 | `walkCoeff_monomial_expansion` |
| Lemma 4.1 | `continuedSingleSiteTransform_eq_of_im_pos`, `differentiableOn_continuedSingleSiteTransform`, `exists_bound_continuedSingleSiteTransform` |
| Lemma 5.1 | `norm_continuedWalkCoeff_le` |
| Section 7 (uniform two-term expansion & divergence) | `uniform_dosCoeff_two`, `uniform_strongDisorder_dos_twoTerm_expansion`, `tendsto_abs_uniform_dosCoeff_two_atTop_right`, `tendsto_abs_uniform_dosCoeff_two_atTop_left` |
