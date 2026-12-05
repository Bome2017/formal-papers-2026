# From Complex-Step Differentiation to a General Reconstruction Framework (`arXiv:2608.17924`)

Lean 4 formalization of the preprint *From complex-step differentiation to a general reconstruction
framework* by Rafael Abreu and Chahana Nagesh (`arXiv:2608.17924`,
`CS_Stieltjes_V0.tex`).

## Formalization Notes

The notes below record two analytical regularity conditions omitted in Section 4.3 of Rafael Abreu and
Chahana Nagesh, *From complex-step differentiation to a general reconstruction framework*
(`arXiv:2608.17924`, `CS_Stieltjes_V0.tex`), together with the
repaired Lean 4 theorems and machine-checked counterexamples in
`Papers/arxiv-2608.17924/StripReconstruction.lean` (verified under standard Lean axioms).

---

### 1. Strip Boundedness in Theorems 4.1 and 4.2 (`CS_Stieltjes_V0.tex:594-656`, `742-867`)

#### Source statement

In Theorem 4.1 (Section 4.3, `CS_Stieltjes_V0.tex:594-656`, defining the upper-boundary trace
$g_h(x) = V(x, h)$, the strip Poisson convolution $V(x, y) = (P_h(\cdot, y) * g_h)(x)$, the strip
Poisson kernel $P_h(x, y)$, and the shrinking-strip limit
$\partial_x F(x) = \lim_{h \to 0^+} g_h(x) / h$) and Theorem 4.2 (Section 4.3,
`CS_Stieltjes_V0.tex:742-800`, proof lines `802-867`), $F(z) = U(x, y) + i V(x, y)$ is assumed
holomorphic in an open neighborhood of the closed horizontal strip $0 \le y \le h$ ($h > 0$) with
$V(x, 0) = 0$ on the real axis and upper-boundary trace $g_h(x) = V(x, h)$. Both statements assert
the strip Poisson convolution identity

$$
V(x, y) = \bigl(P_h(\cdot, y) * g_h\bigr)(x), \qquad 0 < y < h,
$$

citing D. V. Widder, *Functions Harmonic in a Strip*, Proceedings of the American Mathematical
Society 12 (1961), 67–72, without imposing a growth or boundedness condition on $F$ (or $V$) as
$|x| \to \infty$ in the strip.

#### Discrepancy and classical hypothesis

In Widder (1961), uniqueness of harmonic functions in the strip $0 < y < h$ with vanishing boundary
values fails at exponential growth rate $\exp(\pi |x| / h)$: the non-trivial harmonic function
$\exp(\pi x / h) \sin(\pi y / h)$ vanishes identically on both boundaries $y = 0$ and $y = h$. Note
that the final shrinking-strip derivative limit $\partial_x F(x) = \lim_{h \to 0^+} g_h(x) / h$ in
Theorem 4.1 holds locally without any global growth assumption on the strip (proved unconditionally
in `complexStep_eq_of_cauchyRiemann`), whereas the intermediate strip Poisson representation
$V(x, y) = (P_h(\cdot, y) * g_h)(x)$ requires sub-critical growth or boundedness on the closed
strip.

#### Formalized counterexample and amended statements

- **Counterexample (`counterexample_stripPoisson_unbounded`)**: For every $h > 0$,
  $F(z) = \exp((\pi / h) z)$ is entire on $\mathbb{C}$ (hence holomorphic on an open neighborhood
  of $0 \le y \le h$), real-valued on $\mathbb{R}$ ($V(t, 0) = 0$), and satisfies
  $g_h(t) = V(t, h) = \exp(\pi t / h) \sin(\pi) = 0$ for all $t \in \mathbb{R}$, so
  $(P_h(\cdot, h/2) * g_h)(0) = 0$, while $V(0, h/2) = \sin(\pi / 2) = 1 \ne 0$.
- **Amended theorems (`strip_poisson_imagPart_eq`, `complexStep_from_strip`,
  `strip_realPart_reconstruction`)**: Include boundedness of $F$ on the closed strip
  `Bornology.IsBounded (F '' horizontalClosedStrip 0 h)`.

---

### 2. Upper-Boundary Integrability in Theorem 4.2 (`CS_Stieltjes_V0.tex:742-867`)

#### Source statement

Theorem 4.2 (`CS_Stieltjes_V0.tex:742-800`) states that for $F = U + i V$ holomorphic in an open
neighborhood of $0 \le y \le h$ with $V(x, 0) = 0$ and $V(x, h) = g_h(x)$, the real part is
reconstructed up to an additive constant $C$ by the conjugate strip Poisson convolution

$$
U(x, y) = \bigl(Q_h(\cdot, y) * g_h\bigr)(x) + C \quad (0 < y < h), \qquad
U(x, 0) = \left[\frac{1}{2h} \tanh\!\left(\frac{\pi\,\cdot}{2h}\right) * g_h\right](x) + C,
$$

without assuming decay or Lebesgue integrability of the upper-boundary data $g_h$ on $\mathbb{R}$.

#### Note

Unlike the strip Poisson kernel $P_h(u, y)$, which decays exponentially as $|u| \to \infty$ and
belongs to $L^1(\mathbb{R})$, the conjugate strip Poisson kernel

$$
Q_h(u, y) = \frac{1}{2h} \frac{\sinh(\pi u / h)}{\cosh(\pi u / h) + \cos(\pi y / h)}
$$

tends to $\pm \frac{1}{2h} \ne 0$ as $u \to \pm \infty$ (and at $y = 0$ equals
$\frac{1}{2h} \tanh(\frac{\pi u}{2h})$). Even when $F$ is uniformly bounded on the closed strip
$0 \le y \le h$, bounded oscillatory boundary data $g_h$ need not make $t \mapsto Q_h(x - t, y) g_h(t)$
Lebesgue integrable or even convergent in the symmetric principal-value sense at infinity.

#### Formalized counterexample and amended statement

- **Counterexample (`counterexample_conjStripPoisson_not_integrable`)**: For every $h > 0$,
  $F(z) = \cos z$ is entire on $\mathbb{C}$, real-valued on $\mathbb{R}$, and uniformly bounded on
  `horizontalClosedStrip 0 h` (by $\cosh h + \sinh h$), with upper-boundary trace
  $g_h(t) = -\sin t \sinh h$. At $x = 0$ and $y = 0$, the integrand
  $t \mapsto Q_h(-t, 0) g_h(t) = \frac{\sinh h}{2h} \tanh(\frac{\pi t}{2h}) \sin t$ is neither
  Lebesgue integrable on $\mathbb{R}$ nor convergent as a symmetric improper integral
  $\lim_{R \to \infty} \int_{-R}^R Q_h(-t, 0) g_h(t)\,dt$.
- **Amended theorem (`strip_realPart_reconstruction`)**: Adds the Lebesgue integrability
  hypothesis `Integrable (fun t : ℝ ↦ imagPart F t h) volume` alongside strip boundedness, under
  which the holomorphic reconstruction `stripHolomorphicReconstruction h g_h` is analytic on
  $|y| < h$ and recovers both $V(x, y)$ and $U(x, y)$ (for $0 < y < h$ and at $y = 0$) up to a
  single real constant $C \in \mathbb{R}$.

## Source & Attribution

- **Title**: *From complex-step differentiation to a general reconstruction framework*
- **Author(s)**: Rafael Abreu, Chahana Nagesh
- **Copyright**: Copyright © 2026 Rafael Abreu, Chahana Nagesh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.17924 (`arXiv:2608.17924`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2608_17924` and are verified solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms,
megatheorems, or open-conjecture hypotheses. Every section of `CS_Stieltjes_V0.tex` (Sections 2–5,
including all four numbered theorems, both numbered definitions, the shrinking-strip remark, the
semiclassical Schrödinger operator realization, and the unifying summary in Table 1) is formalized
on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Two omitted analytical regularity hypotheses in Section 4.3 (strip boundedness in Theorems 4.1 and
4.2, and upper-boundary `L¹(ℝ)` integrability in Theorem 4.2) are documented with machine-checked
counterexamples in `## Formalization Notes`.

## Module Structure

| Paper section | Module | Main formalized content |
|:--- |:--- |:--- |
| Sections 2, 3, 4.4 (`CS_Stieltjes_V0.tex:232-353`, `890-979`) | `Papers/arxiv-2608.17924/ComplexStepCauchy.lean` | Forward `O(\|h\|)` and centered `O(h²)` finite-difference bounds (`forwardDiff_sub_deriv_le`, `centeredDiff_sub_deriv_le`), complex-step power series (`complexStep_taylor_hasSum`, `complexStep_taylor_tsum`), quadratic `O(h²)` complex-step error bounds (`complexStep_sub_deriv_le`, `exists_complexStep_sub_deriv_le`), Cauchy–Riemann identities (`cauchyRiemann_x_y`), complex-step differentiation (`complexStep_eq_of_eventually_real`, `complexStep_eq_of_cauchyRiemann`), and harmonic Cauchy boundary-value reconstruction and uniqueness (`complexStep_cauchy_reconstruction`, `eq_add_const_of_cauchy_data`). |
| Sections 4.1, 4.2 (`CS_Stieltjes_V0.tex:384-574`) | `Papers/arxiv-2608.17924/UpperHalfPlanePoisson.lean` | Upper half-plane Poisson and conjugate Poisson kernels (`uhpPoissonKernel`, `conjPoissonKernel`), Cauchy–Hilbert–Poisson kernel decomposition (`uhpPoissonKernel_add_I_mul_conjPoissonKernel`), harmonicity (`harmonicOnNhd_uhpPoissonKernel`, `harmonicOnNhd_conjPoissonKernel`), Cauchy–Riemann equations and conjugate uniqueness (`cauchyRiemann_uhpPoissonKernel`, `eq_conjPoissonKernel_add_const`), Dirac approximate-identity limit (`tendsto_uhpPoissonIntegral_nhdsGT_zero`), holomorphic reconstruction from `L¹(ℝ)` boundary data (`uhpHolomorphicReconstruction_eq_integral`, `analyticOnNhd_uhpHolomorphicReconstruction`), and principal-value Hilbert-transform boundary limits (`uhpConjPoissonIntegral_eq_folded_integral`, `tendsto_uhpConjPoissonIntegral_hilbertTransformPV`). |
| Section 4.3 (`CS_Stieltjes_V0.tex:575-888`) | `Papers/arxiv-2608.17924/StripReconstruction.lean` | Open and closed horizontal strips (`horizontalStrip`, `horizontalClosedStrip`), strip Poisson, conjugate Poisson, and holomorphic `tanh` kernels (`stripPoissonKernel`, `conjStripPoissonKernel`, `stripHolomorphicKernel`), Cauchy–Riemann and harmonicity properties (`cauchyRiemann_stripKernels`, `harmonicOnNhd_stripPoissonKernel`, `harmonicOnNhd_conjStripPoissonKernel`), imaginary-part strip Poisson representation and shrinking-strip complex-step limit (`strip_poisson_imagPart_eq`, `complexStep_from_strip`), holomorphic and real-part strip reconstruction (`stripHolomorphicReconstruction`, `strip_realPart_reconstruction`), and counterexamples (`counterexample_stripPoisson_unbounded`, `counterexample_conjStripPoisson_not_integrable`). |
| Section 5.1 (`CS_Stieltjes_V0.tex:985-1028`) | `Papers/arxiv-2608.17924/StieltjesInversion.lean` | Stieltjes transform `S_μ(z) = ∫ (t - z)⁻¹ dμ(t)` (`stieltjesTransform`, `stieltjesTransform_eq_integral`), holomorphicity off `ℝ` (`analyticOnNhd_stieltjesTransform`), Schwarz reflection (`stieltjesTransform_conj`), Herglotz positivity (`im_stieltjesTransform_pos`), consistency with `L¹` boundary data (`stieltjesTransform_withDensity_eq_uhpHolomorphicReconstruction`), Poisson-regularized density and measure (`measurePoissonDensity`, `poissonRegularizedMeasure`, `toReal_rnDeriv_poissonRegularizedMeasure`), general and atom-free Stieltjes inversion (`tendsto_stieltjesInversion_general`, `tendsto_stieltjesInversion_of_no_atoms`, `tendsto_stieltjesInversion_jump_of_no_atoms`), and measure uniqueness (`ext_of_stieltjesTransform`). |
| Sections 5.2, 5.3, 5.4 (`CS_Stieltjes_V0.tex:1029-1298`) | `Papers/arxiv-2608.17924/SpectralResolvent.lean` | Eigenvalue-in-spectrum lemmas, operator resolvent `R(z) = (P - z)⁻¹` (`operatorResolvent`), spectral integral representation (`operatorResolvent_eq_spectral_integral`), scalar spectral measure `μ_u` and Stieltjes/Poisson resolvent identities (`scalarSpectralMeasure`, `inner_operatorResolvent_eq_stieltjesTransform`, `inv_pi_mul_im_inner_operatorResolvent`, `tendsto_integral_im_inner_operatorResolvent_mul`, `tendsto_im_inner_operatorResolvent_of_no_atoms`), Friedrichs realization of `P_ħ = -ħ² Δ + V(x)` for bounded real potentials (`semiclassicalSchrodingerForm`, `semiclassicalSchrodingerOp`, `isSelfAdjoint_semiclassicalSchrodingerOp`, `exists_semiclassicalResolvent_plane_witness`), and Table 1 unification theorems (`unifying_cauchy_and_strip_complexStep`, `unifying_boundary_and_stieltjes_reconstruction`, `unifying_stieltjes_and_spectral_reconstruction`). |
