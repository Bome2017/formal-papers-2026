# Formalization of `arXiv:2609.26104`

Lean 4 (`v4.36.0`, `module` system) formalization of Mian Xie, Pedro Navas, and Susana
López-Querol, *An implicit locking-free B-spline Material Point Method for large strain geotechnical
modelling* (`NAG-BSMPM.tex`, *Int. J. Numer. Anal. Methods Geomech.*,
DOI `10.1002/nag.3599`).

## Formalization Notes

Formalization notes in `NAG-BSMPM.tex` (*An implicit locking-free
B-spline Material Point Method for large strain geotechnical modelling*, M. Xie, P. Navas, and
S. López-Querol), each accompanied by a compiling Lean 4 counterexample satisfying all remaining
hypotheses of the source claim and a sharp amended theorem.

---

### Note 1: Interior-Knot Support Drop in `find(N ≠ 0)` vs. Patch-by-Patch and `[A, B, C]` Connectivity

1. **Source location**: `NAG-BSMPM.tex`, Section 2.1 (line 149) and Appendix A
   (Algorithms 1–3, lines 634–716).
2. **Mathematical counterexample**: The paper claims unconditionally that finding the nonzero
   entries $p2N = \mathrm{find}(N_{Ip} \neq 0)$ yields the exact same $(q+1)^2$-node connectivity
   matrix as conventional patch-by-patch construction, and that for $q = 2$ (respectively $q = 3$)
   the linearized index list $[A, B, C]$ (respectively $[A, B, C, D]$) starting from
   $A = (\mathrm{id}_x[1] - 1) n_y + \mathrm{id}_y$ matches $\mathrm{find}(N_{Ip} \neq 0)$.
   However, for any simple open B-spline knot vector of degree $q \ge 1$, the leftmost active basis
   function $N_{s-q, q}$ of span $[x_s, x_{s+1})$ vanishes at the interior simple knot $x = x_s$
   (since $x_s$ lies at the right endpoint of its $(q-1)$-degree support). Concretely, on the
   paper's own Fig. 1 quadratic open knot vector $\Xi_x = \{0, 0, 0, 1, 2, 3, 4, 4, 4\}$ ($q = 2$,
   $n_x = 6$) at the interior knot $x = 1$, $N_{0,2}(1) = 0$ and $N_{3,2}(1) = 0$, leaving only two
   nonzero 1-D basis functions $\mathrm{id}_x = \{1, 2\}$ instead of $q + 1 = 3$. Consequently, at
   the 2-D point $(1, 3/2)$ on the Fig. 1 grid, $\mathrm{find}(N_{Ip} \neq 0)$ has cardinality
   $2 \times 3 = 6 \neq 9$, whereas the `[A, B, C]` block constructed from $\mathrm{id}_x[1]$ has
   cardinality $9$ and includes three nodes where $N_{Ip} = 0$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2609_26104.exists_interior_knot_card_activeIdx1D_lt`
     (`Papers/arxiv_2609_26104/BSplineConnectivity.lean`): proves that for `fig1KnotX` at `x = 1`,
     `(activeIdx1D fig1KnotX 2 6 1).card = 2 < 3`.
   - `Papers.arxiv_2609_26104.exists_interior_knot_p2NGlobal_ne_p2NLinearizedQuad`
     (`Papers/arxiv_2609_26104/BSplineConnectivity.lean`): proves that at `(1, 3/2)` on
     `fig1KnotX × fig1KnotY`, the 1-based image of `p2NGlobal` (cardinality 6) does not equal
     `p2NLinearizedQuad` (cardinality 9).
4. **Sharp amended theorem**: Restricting the material point to the open patch interior
   $(k_x(s_x), k_x(s_x + 1)) \times (k_y(s_y), k_y(s_y + 1))$ restores exact equality of all three
   connectivity constructions with exact cardinality $(q + 1)^2$:
   - `Papers.arxiv_2609_26104.activeIdx1D_eq_patchWindow1D_of_mem_Ioo`
   - `Papers.arxiv_2609_26104.p2NGlobal_eq_p2NPatch_of_mem_openPatch`
   - `Papers.arxiv_2609_26104.p2NGlobal_image_eq_p2NLinearizedQuad`
   - `Papers.arxiv_2609_26104.p2NGlobal_image_eq_p2NLinearizedCubic`
   (while the unconditional equality `Papers.arxiv_2609_26104.p2NGlobal_eq_p2NEfficient` shows that
   global-find and chopped 1-D Cartesian product `id_x ×ˢ id_y` agree everywhere, including on knot
   lines).

---

### Note 2: Nonzero Clamped-Boundary Derivative Dropped When Truncating by `find(N ≠ 0)`

1. **Source location**: `NAG-BSMPM.tex`, Appendix A
   (Algorithm 1 step (4), line 640; Algorithms 2–3 step (4), lines 671–676 and 708–712).
2. **Mathematical counterexample**: Appendix A truncates both the shape functions $N_{Ip}$ and
   their derivatives $\nabla N_{Ip}$ to the index set $p2N = \mathrm{find}(N_{Ip} \neq 0)$ (or
   $\mathrm{id}_x = \mathrm{find}(N_{i,q}(x) \neq 0)$). At the clamped left boundary $x = 0$ of the
   paper's Fig. 1 quadratic knot vector $\Xi_x = \{0, 0, 0, 1, 2, 3, 4, 4, 4\}$, the Kronecker-delta
   property of open B-splines gives $N_{0,2}(0) = 1$ and $N_{1,2}(0) = 0$, so index $1$ is excluded
   from $\mathrm{find}(N_{i,2}(0) \neq 0) = \{0\}$. Yet its right derivative is
   $N'_{1,2}(0) = 2 / (1 - 0) \cdot N_{1,1}(0) = 2 \neq 0$ (balancing $N'_{0,2}(0) = -2$ in
   $\sum_i N'_{i,2}(0) = 0$). Truncating $\nabla N_{Ip}$ by $\mathrm{find}(N_{Ip} \neq 0)$ at
   $x = 0$ therefore drops the nonzero derivative term and breaks the gradient partition of unity
   $\sum_I \nabla N_{Ip} = 0$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2609_26104.exists_boundary_knot_deriv_dropped_by_activeIdx1D`
     (`Papers/arxiv_2609_26104/BSplineConnectivity.lean`): proves that for `fig1KnotX` at `x = 0`,
     `BSpline.basis fig1KnotX 2 1 0 = 0`, `⟨1, _⟩ ∉ activeIdx1D fig1KnotX 2 6 0`, and
     `basisDeriv fig1KnotX 2 1 0 = 2 ≠ 0`.
4. **Sharp amended theorem**: Truncating gradients to the patch window `p2NPatch` is exact on the
   entire half-open patch $[k_x(s_x), k_x(s_x + 1)) \times [k_y(s_y), k_y(s_y + 1))$
   (`Papers.arxiv_2609_26104.sum_p2NPatch_shapeGrad2D_eq_sum`), and truncating to `p2NEfficient`
   (equivalently `p2NGlobal`) is exact on every open patch interior
   (`Papers.arxiv_2609_26104.sum_p2NEfficient_shapeGrad2D_eq_sum_of_mem_openPatch`).

---

### Note 3: Base Stiffness Matrix Index Typo in Step (6) Broyden Quasi-Newton Update

1. **Source location**: `NAG-BSMPM.tex`, Section 2.4 (Step (6), $k > 0$, line 345).
2. **Mathematical counterexample**: Line 345 prints the Broyden quasi-Newton stiffness update for
   iteration $k > 0$ at time $t + \mathrm{d}t$ as
   $$\mathbf{K}_I^k(t+\mathrm{d}t) = \mathbf{K}_I^k(t) - \frac{\mathbf{Foob}_I^{k+1}(t+\mathrm{d}t)\,(\delta \mathbf{u}_I^k)^{\mathsf{T}}}{(\delta \mathbf{u}_I^k)^{\mathsf{T}} \delta \mathbf{u}_I^k},$$
   writing $\mathbf{K}_I^k(t)$ (from the previous time step $t$) instead of
   $\mathbf{K}_I^{k-1}(t+\mathrm{d}t)$ (the previous quasi-Newton iterate within the current time
   step $t + \mathrm{d}t$, which satisfies Step (7)'s linear solve
   $\mathbf{K}_I^{k-1}(t+\mathrm{d}t)\,\delta \mathbf{u}_I^k = \mathbf{Foob}_I^k(t+\mathrm{d}t)$).
   The residual-only simplified rank-1 update $\mathbf{K}^+ = \mathbf{K} - (\mathbf{Foob}^{k+1}
   (\delta\mathbf{u}^k)^{\mathsf{T}}) / ((\delta\mathbf{u}^k)^{\mathsf{T}}\delta\mathbf{u}^k)$
   agrees with Broyden's secant update for the residual $\mathbf{R} = -\mathbf{Foob}$ **if and
   only if** the base matrix $\mathbf{K}$ satisfies $\mathbf{K}\,\delta\mathbf{u}^k =
   \mathbf{Foob}^k$; substituting a stale matrix $\mathbf{K}$ from time $t$ with
   $\mathbf{K}\,\delta\mathbf{u}^k \neq \mathbf{Foob}^k$ violates the secant equation
   $\mathbf{K}^+\,\delta\mathbf{u}^k = \mathbf{Foob}^k - \mathbf{Foob}^{k+1}$.
3. **Lean 4 counterexample and formalization**:
   - `Papers.arxiv_2609_26104.exists_paperBroydenUpdate_not_secant_of_inexact`
     (`Papers/arxiv_2609_26104/ImplicitAlgorithm.lean`): exhibits a concrete invertible `2 × 2`
     matrix `K` and nonzero step `du` with `K *ᵥ du ≠ foobPrev` for which
     `paperBroydenUpdate K du foobNext *ᵥ du ≠ foobPrev - foobNext`.
4. **Sharp amended theorem**: Using the previous quasi-Newton iterate $K = \mathbf{K}^{k-1}(t+\mathrm{d}t)$
   satisfying Step (7)'s exact solve $K\,\delta\mathbf{u}^k = \mathbf{Foob}^k$:
   - `Papers.arxiv_2609_26104.paperBroydenUpdate_eq_broydenUpdate`: proves exact equality
     `paperBroydenUpdate K du foobNext = broydenUpdate K du (foobPrev - foobNext)`.
   - `Papers.arxiv_2609_26104.paperBroydenUpdate_mulVec_self_eq_iff`: characterizes exact
     satisfaction of the secant equation `paperBroydenUpdate K du foobNext *ᵥ du = foobPrev - foobNext`
     as being equivalent to `K *ᵥ du = foobPrev` (for `du ≠ 0`).
   - `Papers.arxiv_2609_26104.frobenius_norm_sq_broydenUpdate_le`: proves that this repaired update
     uniquely minimizes the Frobenius-norm perturbation $\|B - K\|_F^2$ over all matrices satisfying
     the secant equation.

## Source & Attribution

- **Title**: *An implicit locking-free B-spline Material Point Method for large strain geotechnical modelling*
- **Author(s)**: Mian Xie, Pedro Navas, Susana López-Querol
- **Copyright**: Copyright © 2023 Mian Xie, Pedro Navas, Susana López-Querol (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.26104v1 (`arXiv:2609.26104v1`); DOI: https://doi.org/10.1002/nag.3599
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Shared Foundations

Builds directly on `Mathlib` (`EuclideanSpace`, `Matrix.PosDef`, `Matrix.orthogonalGroup`,
continuous functional calculus `cfc Real.log`/`cfc Real.exp`, Fréchet calculus), `TauCeti`
(`TauCeti.Analysis.Matrix.Frobenius`, `TauCeti.LinearAlgebra.Matrix.SchurComplement`), and
`PaperLib` (`PaperLib.NumericalAnalysis.Approximation.{BSpline, BSplineCalculus,
BSplineRefinement.Basic}`, `PaperLib.Analysis.Matrix.ContinuumStrain`,
`PaperLib.Analysis.Elasticity.{BiotPoroelasticity, IncompressibleKinematics, Orthotropic,
Poromechanics}`, and `PaperLib.Analysis.Numerical.{GeneralizedAlpha, Newmark}`).

## Module Structure (`namespace Papers.arxiv_2609_26104`)

Umbrella module: [`Papers/arxiv-2609.26104.lean`](Papers/arxiv_2609_26104/).

| Module | Source sections | Key formalized results |
|:--- |:--- |:--- |
| `BSplineConnectivity.lean` | Section 2.1 (Eqs. (1)–(6), Fig. 1), Appendix A | Guarded B-spline derivative recursion `basisDeriv`, analytic derivatives (`hasDerivAt_basis_of_mem_Ioo`, `hasFDerivAt_shapeFun2D`), 2-D partition of unity & zero-sum gradients, P2G mass conservation & G2P constant reproduction, unconditional global-vs-chopped connectivity equivalence (`p2NGlobal_eq_p2NEfficient`), open-patch equivalence with patch-by-patch & `[A,B,C]`/`[A,B,C,D]` formulas, exact Fig. 1 patch sets `{7,8,9,12,13,14,17,18,19}` and `{18,19,20,23,24,25,28,29,30}`, and Formalization notes 1–2 disproofs. |
| `LargeStrainConstitutive.lean` | Section 2.2 (Eqs. (7)–(10)), Section 3 Table 1 yield criteria | Left elastic Cauchy–Green update `cauchyGreenUpdate` (SPD preservation, cocycle law, orthogonal objectivity), Hencky logarithmic strain `henckyStrain` via `cfc Real.log` (symmetry, volumetric scaling split, `trace = (1/2) log det`, objectivity, exponential inverse), isotropic Kirchhoff stress & SPD 3D/2D Voigt tangents, $\nu \to (1/2)^-$ locking divergence, Cauchy stress recovery `cauchyStress`, Mohr–Coulomb to Tresca specialization at $\phi = 0$, and 2D/3D KKT constitutive witnesses. |
| `ModifiedFBar.lean` | Section 2.3 (Eqs. (12)–(20)) | Isochoric–volumetric split (`devDeformationGrad`, `volDeformationGrad`), F-bar and incremental F-bar modification `fBarGrad` (exact `det = ΔJ̄`, deviatoric preservation, objectivity), mass-weighted P2G–G2P operator `massRemap` (Markov kernel, constant reproduction, strict positivity, discrete min/max principle, global mass-weighted integral conservation, self-adjointness, `ℓ²` energy contraction, and SPD preservation for $\bar{\mathbf{b}}^e$), modified F-bar Cauchy–Green update, and a 2-particle 2-node oscillation-damping witness. |
| `ImplicitAlgorithm.lean` | Section 2.4 (Steps (1)–(11)), Section 3 (Table 1, §§3.1–3.3) | Constant-average-acceleration Newmark updates (`newmarkAccelUpdate`, `newmarkVelUpdate`) bridged to `averageAccelerationScheme` & discrete energy conservation, quasi-static `M = 0` reduction, spatial gradient `spatialGrad`, SPD initial global stiffness `initialGlobalStiffness`, Broyden minimal Frobenius-norm rank-1 update, exact equivalence of Step (6)'s residual-only update under an exact Step (7) solve, Sherman–Morrison invertibility/inverse, Note 3 counterexample, Table 1 parameters & counts, shear strength reduction monotonicity, and Prandtl–Meyerhof bearing capacity bounds. |
| `CoupledStep.lean` | Section 2.4 (Steps (1)–(11) coupled) | End-to-end composition of a full implicit BSMPM step: P2G momentum & force conservation, rigid-translation invariance of `incDeformationGrad` and `elasticPredictorCauchyStress`, additive Hencky trace splitting under modified F-bar, uniform-field consistency between particle Step (11d) and nodal Step (10b), and the joint intended-domain Fig. 1 2-D quadratic BSMPM coupled-step witness `fig1_coupled_step_witness`. |
