# Formalization of `arXiv:2606.23149`

Lean 4 formalization of:
> Ram Massas and Michael Margaliot, *"On the gain of entrainment in stable linear control systems with a nonlinear output"*, `arXiv:2606.23149` (math.OC, 2026).

All declarations live in `namespace Papers.arxiv_2606_23149`, compile with zero `sorry`, and depend solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers every compiled mathematical definition, lemma, proposition, corollary, example, remark, and analytical application in `main.tex` (excluding commented-out drafts and simulation scripts):

- **Core definitions, controllable-subspace invariance, and Lemma 1** (`Papers.arxiv_2606_23149.Defs`): time averages (Eq. (2)), general and Wiener-system gain of entrainment $\mathrm{GOE}(v)$, entrained $T$-periodic orbits (`IsPeriodicOrbit`) with uniqueness and existence for Hurwitz $A$ via `PaperLib.Analysis.ODE.HyperbolicLinear`, controllable-subspace invariance $e^{\bar v}, \gamma^v(t) \in \mathcal C$ (Eq. (4)) via `PaperLib.Optimization.Control.Controllability.Basic`, and **Lemma 1** (Eqs. (5)–(7), `lemma_1_timeAverage_periodicOrbit_eq_avgEquilibrium`).
- **Second-order perturbation, convexity, and Bregman divergence** (`Papers.arxiv_2606_23149.PerturbationAndConvexity`): **Proposition 2** (Eqs. (8)–(11), integral and trace forms of the $O(\varepsilon^2)$ expansion using `PaperLib.Analysis.Convex.HessianTaylor`), **Proposition 3** (Eq. (12), convex, concave, strictly convex, strictly concave, and linear/affine outputs on $\mathcal C$), **Example 4**, **Proposition 6** (Eqs. (13)–(14), average Bregman divergence), and **Remark 7** (average KL divergence for negative entropy on the open probability simplex, with non-vacuity witness `exists_nonconst_periodicOrbit_openSimplex`).
- **Quadratic outputs and finite multi-harmonic frequency-domain analysis** (`Papers.arxiv_2606_23149.QuadraticAndFrequency`): **Corollary 8** (Eqs. (15)–(17), weighted variance and $\mathrm{tr}(Q \Sigma^v)$), **Proposition 9** (Eqs. (18)–(20), frequency-domain spectral decomposition for finite multi-harmonic controls Eq. (19)), **Example 10** (indefinite $Q = \mathrm{diag}(1, -1)$ on controllable $\mathbb R^2$ with strictly positive GOE), **Proposition 11** (synchronized-phase finite multi-harmonic characterization), **Remark 12** ($Q = M^\top M$ and $M G(\mathrm{i}s) = 0$), and **Proposition 13** (finite-sum energy-constrained maximization via `PaperLib.Analysis.Matrix.Interlacing`).
- **Fourier/Parseval spectral identity, infinite-series controls, and general periodic Example 10** (`Papers.arxiv_2606_23149.FourierParseval`): complex Hermitian frequency gain matrix `hermFreqGainMatrix` and its SISO coincidence with `freqGainMatrix` (`posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one`); master Parseval spectral identity `hasSum_gainOfEntrainment_quadOutput_fourier` for arbitrary $T$-periodic orbits with `IntervalIntegrable v volume 0 T`; **Proposition 9** and **Proposition 13** extended to infinite harmonic series Eq. (19) (`infHarmonicControl`) with absolutely summable amplitudes $\sum_{k=1}^{\infty} \|c^k\| < \infty$; and **Example 10** / **Remark 5** extended to arbitrary $T$-periodic controls (`example_10_general_periodic_gainOfEntrainment_nonneg` and `example_10_general_periodic_gainOfEntrainment_pos`).
- **Proposition 11 MISO counterexample, sharp Hermitian repairs, and combined Proposition 13** (`Papers.arxiv_2606_23149.FrequencyErrata`): concrete 4-state, 2-input Hurwitz controllable counterexample (`prop_11_general_counterexample`, `not_prop_11_general_periodic`) showing that for general phase-asynchronous MISO periodic controls ($m \ge 2$), positive definiteness of $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ does not guarantee $\mathrm{GOE}(v) \ge 0$; sharp Hermitian repairs characterizing $\mathrm{GOE}(v) \ge 0$ by Hermitian positive semidefiniteness of $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ both for arbitrary finite phase-asynchronous multi-harmonic controls (`gainOfEntrainment_generalHarmonicControl`, `prop_11_repaired_general_iff_posSemidef_hermFreqGainMatrix`) and for all continuous $T$-periodic controls (`prop_11_repaired_general_periodic_iff_posSemidef_hermFreqGainMatrix`); and the combined eigenvalue-maximizer form of **Proposition 13** (`prop_13_optimal_of_isMaxOn_eigenvalues`).
- **Applications** (`Papers.arxiv_2606_23149.Applications`): Section III-A (series RLC circuit Eqs. (21)–(24), Hurwitz stability, strict convexity of stored energy, transfer function $G(s)$, frequency gain $H(\omega)$, explicit sinusoidal GOE Eq. (24) wired through Proposition 9, high-frequency decay, sub-resonant optimal frequency $\omega^* < \omega_0$ with existence for $C R^2 < 3 L$, and the $R=1, C=2, L=3$ numerical example) and Section III-B ($(n+1)$-compartment pharmacodynamic transit compartmental model Eqs. (25)–(26), Metzler/triangular structure, Hurwitz stability, nonnegative-orthant invariance of periodic orbits, concavity of the $\mathrm{E}_{\max}$ output, $\mathrm{GOE}(u) \le 0$ and strict negativity for nonconstant last-compartment trajectories, and the 3-compartment numerical example).

**Regularity & plot notes**:
- `IsPeriodicOrbit` formalizes classical everywhere-differentiable (`HasDerivAt`) $T$-periodic trajectories (covering all continuous $T$-periodic controls via `existsUnique_isPeriodicOrbit_of_isHurwitzStable`, as well as arbitrary `IntervalIntegrable` controls admitting a classical periodic orbit) rather than a.e. Carathéodory solutions for discontinuous $L^\infty$ controls.
- Multi-harmonic controls Eq. (19) are formalized both for arbitrary finite harmonic index sets (`K : Finset ℕ` in `QuadraticAndFrequency.lean`) and for infinite harmonic series with absolutely summable amplitudes $\sum_{k=1}^{\infty} \|c^k\| < \infty$ (`infHarmonicControl` in `FourierParseval.lean`).
- Figures 3–5 in Section III (`circuit.eps`, `qtit_figure.eps`, `pharma.eps`) are numerical ODE/quadrature illustrations of the proven analytical formulas and equilibrium values; all underlying analytical claims and exact equilibrium values are proved in `Applications.lean`.

## Formalization Notes

### Proposition 11 (`main.tex:1224-1234`, `arXiv:2606.23149`)

- **Compiled statement**: For the MISO system (3) ($x \in \mathbb R^n$, $u \in \mathbb R^m$, $A$ Hurwitz) with symmetric quadratic output $h(z) = z^\top Q z$ (Eq. (15)), Proposition 11 states the equivalence of:
  1. $\mathrm{GOE}(v) \ge 0$ for any periodic control $v$;
  2. $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ is nonnegative-definite for all $s > 0$.
- **Observation**: The proof (`main.tex:1236-1237`) appeals to the spectral formula (20) of Proposition 9, which holds for synchronized-phase multi-harmonic controls of the form (19), $v(t) = \bar v + \sum_{k \in \mathbb K} c^k \sin(k\omega t + \eta_k)$, where all $m$ input channels share a single scalar phase $\eta_k$ at each harmonic $k$. For SISO systems ($m = 1$), every periodic harmonic has this form and $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ is real. For MISO systems with $m \ge 2$, general $T$-periodic controls allow different phases across input channels, e.g., $v(t) = a \cos(\omega t) + b \sin(\omega t)$ with independent $a, b \in \mathbb R^m$; the skew-symmetric imaginary part $\mathrm{Im}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ then contributes to $\mathrm{GOE}(v)$, so condition (2) alone does not imply condition (1).
- **Formalized counterexample**: Under standard Lean axioms (`Papers/arxiv_2606_23149/FrequencyErrata.lean`), `Papers.arxiv_2606_23149.prop_11_general_counterexample` and `Papers.arxiv_2606_23149.not_prop_11_general_periodic` construct the 4-state, 2-input Hurwitz controllable system
  $$A = \begin{bmatrix} -1 & 0 & 0 & 0 \\ -1 & -1 & 0 & 0 \\ 0 & 0 & -1 & 0 \\ 0 & 0 & 1 & -1 \end{bmatrix}, \quad B = \begin{bmatrix} 1 & 0 \\ 1 & 0 \\ 0 & 1 \\ 0 & 0 \end{bmatrix}, \quad Q = \begin{bmatrix} 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 2 \\ 0 & 0 & 0 & 0 \\ 0 & 2 & 0 & 1 \end{bmatrix}.$$
  For every $s \in \mathbb R$, $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s)) = \mathrm{diag}\!\bigl(\frac{1}{1+s^2}, \frac{1}{(1+s^2)^2}\bigr) \succ 0$ is strictly positive definite, yet the smooth, nonconstant, $2\pi$-periodic control $v(t) = [\cos t, \sin t]^\top$ attains $\mathrm{GOE}(v) = -1/8 < 0$.
- **Sharp repairs formalized**:
  1. **Synchronized-phase controls (19)**: Restricting condition (1) to synchronized-phase multi-harmonic controls of the form (19) (`harmonicControl`) makes the stated equivalence with $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s)) \succeq 0$ exact (`Papers.arxiv_2606_23149.prop_11_gainOfEntrainment_nonneg_iff_posSemidef_freqGainMatrix`).
  2. **General phase-asynchronous MISO controls (finite multi-harmonic and general continuous periodic)**: Replacing $\mathrm{Re}(G^*(\mathrm{i}s) Q G(\mathrm{i}s))$ in condition (2) with the full complex Hermitian matrix $G^*(\mathrm{i}s) Q G(\mathrm{i}s)$ yields an exact equivalence both for arbitrary finite phase-asynchronous multi-harmonic controls (`Papers.arxiv_2606_23149.prop_11_repaired_general_iff_posSemidef_hermFreqGainMatrix`) and for all continuous $T$-periodic controls (`Papers.arxiv_2606_23149.prop_11_repaired_general_periodic_iff_posSemidef_hermFreqGainMatrix`, via `hasSum_gainOfEntrainment_quadOutput_fourier`). When $m = 1$ (SISO), the two conditions coincide (`Papers.arxiv_2606_23149.posSemidef_hermFreqGainMatrix_iff_freqGainMatrix_fin_one`).
- **Downstream impact**: None. Remark 12 explicitly restricts to single-phase sinusoids, Proposition 13 explicitly restricts to controls of the form (19), and both Section III applications are SISO ($m = 1$). All downstream results are proved in full.

## Module Map

| File | Contents |
| :--- | :--- |
| `Papers/arxiv_2606_23149.lean` | Umbrella module re-exporting all submodules |
| `Papers/arxiv_2606_23149/Defs.lean` | Core definitions, Eq. (4), orbit existence/uniqueness, Lemma 1 |
| `Papers/arxiv_2606_23149/PerturbationAndConvexity.lean` | Proposition 2, Proposition 3, Example 4, Proposition 6, Remark 7 |
| `Papers/arxiv_2606_23149/QuadraticAndFrequency.lean` | Corollary 8, Proposition 9 (finite $K$), Example 10 (finite $K$), Proposition 11 (synchronized-phase Eq. (19)), Remark 12, Proposition 13 (finite $K$) |
| `Papers/arxiv_2606_23149/FourierParseval.lean` | `hermFreqGainMatrix`, SISO coincidence, master Parseval identity, infinite-series Proposition 9 & Proposition 13, general-periodic Example 10 & Remark 5 |
| `Papers/arxiv_2606_23149/FrequencyErrata.lean` | Proposition 11 MISO counterexample, multi-harmonic & general-periodic Hermitian repairs, combined Proposition 13 |
| `Papers/arxiv_2606_23149/Applications.lean` | Section III-A (RLC circuit) and Section III-B (Pharmacodynamics TCM) |

## Source & Attribution

- **Title**: *On the gain of entrainment in stable linear control systems with a nonlinear output*
- **Author(s)**: Ram Massas, Michael Margaliot
- **Copyright**: Copyright © 2026 Ram Massas, Michael Margaliot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.23149 (`arXiv:2606.23149`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
