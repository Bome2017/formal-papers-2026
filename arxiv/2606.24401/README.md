# Morse Momentum Wavefunctions and Rational Functions

Formalization in Lean 4 (`v4.36.0`, module system) of `arXiv:2606.24401v1` (*"Morse momentum wavefunctions and rational functions"*; compiled TeX title: *"The Morse potential as a physical realization of finite biorthogonal rational functions"*, `Morse_F.tex`), by Luc Vinet and Alexei Zhedanov (`math-ph`).

## Formalization Notes

The notes below record discrepancies verified in the compiled source `Morse_F.tex` (`arXiv:2606.24401v1`, Luc Vinet and Alexei Zhedanov, *"Morse momentum wavefunctions and rational functions"* / *"The Morse potential as a physical realization of finite biorthogonal rational functions"*), together with formal counterexamples and adjusted formulations proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `Papers/arxiv-2606.24401/`.

### 1. GEVP Boundary Denominators and Naive Upper Truncation (Section 5, `Morse_F.tex:430-470`)

In Section 5, Eq. (5.2) (`Morse_F.tex:431-436`) poses a matrix pencil $J_1 R(p) = \mathrm{i} p\, J_2 R(p)$ for the finite vector $R(p) = (R_0(p), \dots, R_N(p))^T$ ($N = \lfloor g - 1/2 \rfloor$), using the component recurrence (5.4) (`Morse_F.tex:440-446`) with coefficients (5.5)–(5.6) (`Morse_F.tex:450-468`), and states at `Morse_F.tex:470`: *"Boundary terms are obtained by truncating the finite system at $n=0$ and $n=N$."*

Three issues arise in this construction:

1. **Denominator vanishing at $n = 0$ and at $n = N$ when $g = N + 1 \in \mathbb{Z}_{>0}$ (`Morse_F.tex:450-469`)**:
   Every formula in (5.5)–(5.6) (other than $\eta_{2,n}$ and $\xi_{2,n}$) divides by $n(g - n - 1)$. This denominator vanishes identically at $n = 0$ for every $g$ (`Papers.arxiv_2606_24401.erratum_gevp_denominator_vanishes_zero`), and vanishes at $n = N = \lfloor g - 1/2 \rfloor$ whenever $g = N + 1$ (`Papers.arxiv_2606_24401.erratum_gevp_denominator_vanishes_int`).

2. **Failure of naive truncation at $n = N$ (`Morse_F.tex:470`)**:
   At $n = 0$, clearing $n(g - n - 1)$ eliminates the $R_{-1}$ coefficient and leaves a closed two-term boundary equation (`Papers.arxiv_2606_24401.gevp_boundary_zero`). At $n = N$, however, dropping the $R_{N+1}(p)$ terms from (5.4) produces a false identity even when $g > 0$ and all denominators are nonzero: for $g = 11/3$ ($N = 3$) and $p = 1$, the truncated equation fails under both the $-\mathrm{i}p$ sign of (5.4) and the $+\mathrm{i}p$ sign of (5.2) (`Papers.arxiv_2606_24401.erratum_gevp_truncation_false`). More generally, for $g = 5/2$ ($N = 2$), no $3 \times 3$ tridiagonal linear pencil $(J_1 + \mathrm{i} p\, J_2) R(p) = 0$ with a nonzero row at index $N$ can annihilate $(R_0(p), R_1(p), R_2(p))^T$ for all $p \in \mathbb{R} \setminus \{0\}$ (`Papers.arxiv_2606_24401.erratum_no_square_tridiagonal_pencil_of_ne_zero`, `Papers.arxiv_2606_24401.erratum_no_square_tridiagonal_pencil`, `Papers.arxiv_2606_24401.erratum_no_square_tridiagonal_pencil_matrix`).

3. **Sign convention between (5.2) and (5.4) (`Morse_F.tex:431,443`)**:
   Equation (5.2) writes $J_1 R(p) = +\mathrm{i} p\, J_2 R(p)$, whereas the component equation (5.4) has $-\mathrm{i} p$ on the right-hand side.

#### Adjusted formulation (proved in `GeneralizedEigenvalue.lean`)

- Clearing $n(g - n - 1)$ yields the unconditional component relation `Papers.arxiv_2606_24401.gevpTilde_component` for all $n \ge 0$ and $g \in \mathbb{C}$ (recovering `gevp_component` whenever $n \ge 1$ and $g - n - 1 \ne 0$, and reducing after dividing by $g(2g-1)$ at $n = 0$ to `gevp_boundary_zero`: $(g - 3/2) R_1(p) + \tfrac{1}{2} R_0(p) = -\mathrm{i} p\,(R_1(p) - R_0(p))$).
- Closing the finite matrix system requires either the exact $N \times (N+1)$ rectangular tridiagonal pencil (`Papers.arxiv_2606_24401.gevp_rect_pencil`, `gevp_rect_pencil_boundState`) satisfying $J_1^{\mathrm{rect}} R(p) = -\mathrm{i} p\, J_2^{\mathrm{rect}} R(p)$ on rows $0 \le n < N$, or a boundary-augmented $(N+1) \times (N+1)$ pencil (`Papers.arxiv_2606_24401.gevp_boundary_augmented_square_pencil`) that retains the nonvanishing source term $-(\tilde{\eta}_{1,N} + \mathrm{i}p\,\tilde{\xi}_{1,N}) R_{N+1}(p)$ in row $N$.

### 2. Zero-Energy Threshold State in $L^2$ Orthogonality (Sections 2 & 4, `Morse_F.tex:155,392`)

Equation (2.5) (`Morse_F.tex:153-158`) defines $N = \lfloor g - 1/2 \rfloor$ and indexes bound states $n = 0, 1, \dots, N$, and Section 4 (`Morse_F.tex:387-395`) writes the $L^2(\mathbb{R})$ orthogonality relation $\int_{\mathbb{R}} w(p) R_n(p) \overline{R_m(p)}\,\mathrm{d}p = h_n \delta_{mn}$. When $g - 1/2 \in \mathbb{N}$ (for instance $g = 3/2$, where $N = 1$), the top index $n = N = g - 1/2$ corresponds to zero energy $E_N = 0$; at $n = N$, the factor $\Psi_N(p)$ has a pole at $p = 0$ and $w(p) R_N(p) \overline{R_0(p)}$ fails to be Lebesgue integrable on $\mathbb{R}$ (`Papers.arxiv_2606_24401.not_integrable_morseRationalR_threshold`). Orthogonality and orthonormality (`Papers.arxiv_2606_24401.morseRationalR_orthogonal`, `morseMomPsi_orthonormal`, witnessed by `morseMomPsi_canonical_orthonormal`) hold sharply on the strict bound-state range $n < g - 1/2$, while the polynomial zero localization (`Papers.arxiv_2606_24401.morsePolyV_morseZero`, `morseMomPsi_eq_zero_iff` on $\operatorname{Im} p < g - n - 1/2$) still holds for all $n \le \lfloor g - 1/2 \rfloor$.

## Source & Attribution

- **Title**: *Morse momentum wavefunctions and rational functions*
- **Author(s)**: Luc Vinet, Alexei Zhedanov
- **Copyright**: Copyright © 2026 Luc Vinet, Alexei Zhedanov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.24401 (`arXiv:2606.24401v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All modules in `Papers/arxiv-2606.24401/` and the supporting `PaperLib/` leaves compile with zero `sorry`s and depend strictly on **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or megatheorems. Every mathematical equation, proposition, theorem, and remark in the compiled source (`Morse_F.tex`, Sections 2–6; Sections 1 and 7 are non-theorem narrative) is formalized, including adjusted formulations and counterexamples for the boundary-division and square-truncation issues logged in `## Formalization Notes`.

## Module Map

### Paper Modules (`Papers.arxiv_2606_24401`)

- [Papers/arxiv-2606.24401.lean](Papers/arxiv_2606_24401/): root umbrella module exporting the six paper submodules.
- [Defs.lean](Papers/arxiv_2606_24401/Defs.lean): Morse potential `morsePotential`, bound-state cutoff `morseBoundCount`, energies `morseEnergy`, coordinate wavefunctions `morseCoordPsi`, shift and difference operators `shiftOp`, `morseMomHam`, `morseWOp`, rational basis `chiBasis`, rational eigenfunctions `morseRationalR`, Koepf--Masjed-Jamei family `kmjRational`, orthogonality weight `morseWeight`, GEVP coefficients (and cleared-denominator variants), and polynomial factor `morsePolyV` / `morsePolyVPoly`.
- [CoordinateMomentum.lean](Papers/arxiv_2606_24401/CoordinateMomentum.lean) *(Section 2)*: potential asymptotics and unique global minimum, terminating ${}_1\mathrm{F}_1(-n; b; y)$, twice differentiability and coordinate Schrödinger ODE `morseCoordPsi_schrodinger_boundState`, Fourier transform `morseFourier`, integration-by-parts derivative identity, imaginary-shift intertwining, exact transform `morseFourier_morseCoordPsi` to Sun--Dong form `morseMomPsiSD`, and the momentum difference equation.
- [BidiagonalEigen.lean](Papers/arxiv_2606_24401/BidiagonalEigen.lean) *(Section 3)*: ground-state eigenvalue and intertwining `morseMomHam_morseGroundMomPsi_mul`, rational subspace `morseRationalSpace` and its polynomial-quotient equivalence (`morseRationalSpace_eq_poly_div`, `poly_div_mem_on_locus`), bidiagonal action of $W$ on $\chi_k$ (`morseWOp_chiBasis`, Proposition 3.1), coefficient recurrence `morseCoeffA_recurrence`, and bound-state momentum eigenfunction theorem `morseMomHam_morseMomPsi_boundState`.
- [BiorthogonalKMJ.lean](Papers/arxiv_2606_24401/BiorthogonalKMJ.lean) *(Section 4)*: symmetric Koepf--Masjed-Jamei identification `morseRationalR_eq_kmjRational` (Theorem 4.1), finite KMJ biorthogonality `kmjRational_biorthogonal` and squared norms `kmjRational_normSq` for $n < \operatorname{Re}(a)$, $m < \operatorname{Re}(b)$, conjugation symmetry `conj_morseRationalR_real`, physical $L^2(\mathbb{R})$ orthogonality `morseRationalR_orthogonal` and orthonormality `morseMomPsi_orthonormal` for $n < g - 1/2$, and sharpness witnesses at $a = 1/4, b = 10$ and $g = 3/2$.
- [GeneralizedEigenvalue.lean](Papers/arxiv_2606_24401/GeneralizedEigenvalue.lean) *(Section 5)*: cleared-denominator GEVP `gevpTilde_component`, interior division GEVP `gevp_component`, sharp $n = 0$ boundary equation `gevp_boundary_zero`, rectangular $N \times (N+1)$ pencil `gevp_rect_pencil`, boundary-augmented $(N+1) \times (N+1)$ pencil `gevp_boundary_augmented_square_pencil`, and Section 5 formalization notes counterexamples (`erratum_gevp_denominator_vanishes_zero`, `erratum_gevp_denominator_vanishes_int`, `erratum_gevp_truncation_false`, `erratum_no_square_tridiagonal_pencil`).
- [MeixnerPollaczekZeros.lean](Papers/arxiv_2606_24401/MeixnerPollaczekZeros.lean) *(Section 6)*: ${}_2\mathrm{F}_1$ inversion `ordinaryHypergeometric_neg_natCast_inv`, factorization `morseRationalR_eq_factor_mul_morsePolyV`, Sun--Dong agreement `morseMomPsi_eq_morseMomPsiSD`, Meixner--Pollaczek identification `morsePolyV_eq_eval_meixnerPollaczek`, location and simplicity of the $n$ zeros `morseZero` on $\operatorname{Im} p = -1/2$ (`morseMomPsi_eq_zero_iff`, `im_eq_neg_half_of_morseMomPsi_eq_zero`, `morseMomPsi_ne_zero_real`, `deriv_morseMomPsi_morseZero_ne_zero`, Theorem 6.1), and fixed-parameter recurrence obstruction witnesses (Remark 6.2).

### Companion Shared Library Modules (`PaperLib/`)

- `PaperLib.Analysis.OrthogonalPolynomials.FavardZeros` (`PaperLib/Analysis/OrthogonalPolynomials/FavardZeros.lean`): real simple roots, complete splitting, complex zero exclusion, ordered zero enumeration `Polynomial.favardZero`, and scalar-multiple transfer for Favard orthogonal polynomials.
- `PaperLib.Analysis.OrthogonalPolynomials.MeixnerPollaczekZeros` (`PaperLib/Analysis/OrthogonalPolynomials/MeixnerPollaczekZeros.lean`): real Meixner--Pollaczek polynomials `Polynomial.meixnerPollaczekReal`, monic three-term recurrence positivity for $\lambda > 0$, $\sin\phi \ne 0$, real simple zeros `Polynomial.meixnerPollaczekZero`, and complex zero reality/simplicity.
- `PaperLib.Analysis.SpecialFunctions.VerticalGammaProduct` (`PaperLib/Analysis/SpecialFunctions/VerticalGammaProduct.lean`): Lebesgue integrability and exact evaluations of vertical Gamma products $\int_{\mathbb{R}} \Gamma(a + \mathrm{i}x)\Gamma(b - \mathrm{i}x)\,\mathrm{d}x$, real modulus-squared integrals, and Pochhammer-shifted Gamma-product integrals.

## Notes on Standing Domains

- **KMJ biorthogonality indices** (`Morse_F.tex:355`, Eq. (4.2)): the paper states orthogonality for *"the admissible finite range of indices"*; the exact admissibility domain for Lebesgue integrability and biorthogonality of $\Gamma(a+\mathrm{i}x)\Gamma(b-\mathrm{i}x) B_n(\mathrm{i}x; a, b) B_m(-\mathrm{i}x; b, a)$ is $n < \operatorname{Re}(a)$ and $m < \operatorname{Re}(b)$, as proved in `kmjRational_biorthogonal` and shown sharp by `kmjRational_biorthogonal_sharpness_quarter_ten`.
- **Zero-energy threshold**: when $g - 1/2 \in \mathbb{N}$ ($n = N = g - 1/2$, energy $E_N = 0$), the polynomial factor $V_N(p)$ still has $N$ simple zeros on $\operatorname{Im} p = -1/2$, while $\Gamma(g - N - 1/2 + \mathrm{i}p)$ has a pole at $p = 0$ and $L^2(\mathbb{R})$ orthogonality holds strictly for $n < g - 1/2$ (see `## Formalization Notes`).
