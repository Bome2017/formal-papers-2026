# Scalable Parallel 3-D TEM Inversion via Rational Approximation of the Matrix Exponential

Lean 4 formalization of:

- **Authors**: Ralph-Uwe Börner, Stefan Güttel, and Thomas Günther
- **Title**: *Scalable Parallel 3-D TEM Inversion via Rational Approximation of the Matrix Exponential*
- **Source**: `arXiv:2605.19951v1` (submitted 2026-05-19, `main.tex`)

## Formalization Notes

Factual formalization notes on three typographical and arithmetic discrepancies in compiled source
`main.tex` of Ralph-Uwe Börner, Stefan Güttel, and Thomas Günther,
*Scalable Parallel 3-D TEM Inversion via Rational Approximation of the Matrix Exponential*
(`arXiv:2605.19951v1`, submitted 2026-05-19; staged source corresponds to `v1`).

---

### 1. Repeated `J_1` Row in Stacked Jacobian Displays (Section 3.1, lines 317 and 334)

1. **Source location**: `main.tex` (`arXiv:2605.19951v1`),
   Section 3.1 (*Jacobian computation*), unnumbered displayed equations at lines 314–326 and
   lines 331–343.
2. **Note**: On the left-hand sides of both stacked displays, the vertical block column
   prints `(J_1; J_1; …; J_K)` (line 317) and `(J_1 v; J_1 v; …; J_K v)` (line 334), repeating the
   first time-channel block `J_1` in the second block row instead of `J_2` and `J_2 v`. By contrast,
   the Kronecker-product right-hand sides on lines 321–325 and 338–342 place `α_i^{[2]}` in the
   second block row, which evaluates to `J_2` and `J_2 v`. Whenever `K ≥ 2` and `J_2 ≠ J_1`, the
   printed left-hand block vector disagrees with both the Kronecker right-hand side and the Fréchet
   derivative of `m ↦ d(m)`.
3. **Compiling Lean counterexample**: `TEMInversion.erratum1_verbatimStackedJacobian_ne` in
   `Papers/arxiv_2605_19951/JacobianAndAdjoint.lean` instantiates the two-tetrahedron Nédélec
   assembly `twoTetAssembly` (`P = 2`, `N = 9`, `K_t = 2`, `M = 1`, `m = 1`, `ξ_0 = -1 + I`,
   `α = ![1, 2]`, `f = e_3`) and proves that `verbatimStackedJacobian` disagrees in channel `1` with
   `stackedJacobian` and with `fderiv ℝ` of `rbaData`.
4. **Formalized statement**: `TEMInversion.stackedJacobian` (`stackedJacobian_apply`,
   `hasFDerivAt_rbaData`, and `stackedJacobian_mulVec_eq_kronecker` in
   `Papers/arxiv_2605_19951/JacobianAndAdjoint.lean`) places `J_j` in row `j` for every
   `j : Fin K_t`, matching the Kronecker expression and the exact Fréchet derivative of `rbaData`.

---

### 2. Full Residue Row Vector in Channel Adjoint Formula `J_jᵀ` (Section 3.1, lines 355–360)

1. **Source location**: `main.tex` (`arXiv:2605.19951v1`),
   Section 3.1 (*Jacobian computation*), unnumbered displayed equation at lines 354–360.
2. **Note**: Line 356 defines the adjoint Jacobian `J_jᵀ` for time channel `j` as
   `2 Re (∑_{i=1}^m (α_i^{[1]} α_i^{[2]} … α_i^{[K]}) ⊗ ξ_i [∂_m M(m) g_i]ᵀ A_i⁻¹ Qᵀ)` and states
   on line 360 that this matrix has dimension `P × M` (with a stray closing parenthesis in `K])`).
   Because the second Kronecker factor already has dimension `P × M`, tensoring on the left with the
   `1 × K` row vector `(α_i^{[1]}, …, α_i^{[K]})` produces a `P × (K M)` matrix independent of `j`
   (namely the full stacked transpose `Jᵀ` with horizontally concatenated channel blocks) rather
   than the `P × M` channel adjoint `J_jᵀ` needed in `Jᵀ w = ∑_{j=1}^K J_jᵀ w̄_j` on line 372.
3. **Compiling Lean counterexample**:
   `TEMInversion.erratum2_verbatimChannelAdjoint_dim_and_adjoint` in
   `Papers/arxiv_2605_19951/JacobianAndAdjoint.lean` proves on the same `twoTetAssembly` setting
   (`K_t = 2`, `M = 1`, `P = 2`, `ξ_0 = -1 + I`, `α = ![1, 2]`) that `Fintype.card (Fin 2 × Fin 1)
   ≠ Fintype.card (Fin 1)` and that summing either `verbatimChannelAdjoint` or its `P × M` block sum
   `verbatimChannelAdjointBlockSum` over `j` violates the Euclidean adjoint identity
   `⟨J δm, δd⟩ = ⟨δm, Jᵀ δd⟩`.
4. **Formalized statement**: `TEMInversion.channelAdjointJacobian` in
   `Papers/arxiv_2605_19951/JacobianAndAdjoint.lean` multiplies by the scalar channel residue
   `α_i^{[j]}`, has exact dimension `P × M`, satisfies `channelAdjointJacobian_eq_transpose`
   (`J_jᵀ = (J_j)ᵀ`), and yields `stackedAdjointJacobian_mulVec_eq_sum` and
   `adjoint_consistency_inner`.

---

### 3. Receiver Grid Spacing Versus Horizontal Span (Section 4.2, line 629)

1. **Source location**: `main.tex` (`arXiv:2605.19951v1`),
   Section 4.2 (*Synthetic model description*), line 629.
2. **Note**: Line 629 states that the `49` surface receivers are arranged in a regular
   `7 × 7` grid with a spacing of `15 m`, covering an area from `-60 m` to `60 m` in both horizontal
   directions. Because `7` equispaced stations determine `7 - 1 = 6` intervals, a `15 m` spacing
   spans `6 × 15 m = 90 m` (from `-45 m` to `45 m` when centered at the origin), whereas covering
   `[-60 m, 60 m]` (`120 m` total width) with `7` equispaced stations requires `20 m` spacing
   (or `9 × 9 = 81` stations at `15 m` spacing).
3. **Compiling Lean counterexample**: `TEMInversion.not_exists_seven_grid_15_spanning_60` in
   `Papers/arxiv_2605_19951/SyntheticTEMAndScaling.lean` proves that no `7`-point line `x_0 + i · s`
   (`i : Fin 7`) with `|s| = 15` can attain both `-60` and `60`.
4. **Formalized statement**: `TEMInversion.receiverGridPos` in
   `Papers/arxiv_2605_19951/SyntheticTEMAndScaling.lean` parameterizes the centered `7 × 7` surface
   grid for arbitrary `spacing`, with `receiverGridPos_card` proving cardinality `49` for every
   `spacing ≠ 0`, `receiverGridPos_span_15` proving the `[-45, 45]` span at `15 m` spacing, and
   `receiverGridPos_span_20` proving the `[-60, 60]` span at `20 m` spacing.

## Source & Attribution

- **Title**: *Scalable parallel 3-D TEM inversion via rational approximation of the matrix exponential*
- **Author(s)**: Ralph-Uwe Börner, Stefan Güttel, Thomas Günther
- **Copyright**: Copyright © 2026 Ralph-Uwe Börner, Stefan Güttel, Thomas Günther (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.19951 (`arXiv:2605.19951v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical equations, operators, sensitivity derivations, finite-element regularization
structures, optimization algorithms, and parallel complexity models in Sections 2–5 of
`arXiv:2605.19951v1` are formalized in **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`). No external megatheorems or open-conjecture hypotheses are assumed.

Empirical hardware benchmarks, NUMA memory-bandwidth observations, and 685,350-DOF numerical plots
reported in Section 4 are formalized through their exact mathematical counterparts: the 3-D
synthetic four-block conductivity field, the `7 × 7` surface survey and `31` logarithmic time
channels, the vertical-curl `∂_t B_z` observation operator, the affine Gauss–Newton iteration
runtime model, the parallel MPI critical-path vs. sequential implicit Euler inequalities, and a
complete non-degenerate 2-tetrahedron 3-D finite-element TEM inversion theorem connecting the
nonlinear RBA forward operator, exact Fréchet Jacobian, $RT_0$ Cholesky regularization, LSQR
subproblem, and Armijo backtracking line search.

Three minor typographical and arithmetic discrepancies in `arXiv:2605.19951v1` are documented with
compiling Lean counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2605.19951v1`) | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section 2.1 (*Governing equations*, `eq:pde`, `eq:ivp`–`eq:source`) | [`MaxwellPDE.lean`](Papers/arxiv_2605_19951/MaxwellPDE.lean) | 3-D `grad3D`, `div3D`, `curl3D`, `curl ∘ grad = 0`, `div ∘ curl = 0`, `div(u × v)`, step-off current `j^e(r,t) = q(r) H(-t)` weak jump `φ(0) • q(r)`, `HasZeroTangentialTrace`, `IsQuasiStaticMaxwellIVP`, local Poynting dissipation, analytic Maxwell solution |
| Section 2.2 (*Spatial discretization*, `eq:ode`, `eq:expm`) & Section 3 (`m = log σ`) | [`NedelecDiscretization.lean`](Papers/arxiv_2605_19951/NedelecDiscretization.lean) | `NedelecTetrahedron`, barycentric coordinates/gradients, analytic `curl3D` and edge-circulation duality of Whitney 1-forms, 4-point symmetric Gauss quadrature, `NedelecMeshAssembly` (`K.PosSemidef`, `M(m).PosDef`), `semiDiscreteSol`, ODE existence/uniqueness, `M`-energy decay, 2-tetrahedron assembly |
| Section 2.3 (*Rational approximation using RKFIT*, Algorithm 1 `alg:parallel-mumps`) & Section 4.4 | [`RationalExponential.lean`](Papers/arxiv_2605_19951/RationalExponential.lean) | Spectral normalization `S = M^{-1/2} K M^{-1/2}`, unconditional invertibility of `K - ξ_i M` off `[0, ∞)`, `rbaFieldApprox`, conjugate-pair reduction (`2m → m` and `42 → 21` poles), uniform-in-time `M`-energy exponential error bound, Algorithm 1 rank-distribution invariance and channel-count independence |
| Section 3 & Section 3.1 (*Jacobian computation*, `eq:e0`, `eq:e1`, adjoint test) | [`JacobianAndAdjoint.lean`](Papers/arxiv_2605_19951/JacobianAndAdjoint.lean) | Global `ContDiff ℝ ⊤` of `rbaShiftedSol` and `rbaData`, 3rd-order `massDerivTensor` & mode-2 `massDerivContract`, `hasFDerivAt_shiftedInv`, `channelJacobian` & Kronecker `stackedJacobian` proved equal to `fderiv ℝ`, `channelAdjointJacobian`, Euclidean adjoint consistency & zero mismatch, `O(h)` and `O(h²)` Taylor remainders, Formalization notes 1–2 counterexamples |
| Section 3.2 (*Regularization*) & Section 3.3 (Cholesky `L = Rᵀ R`) | [`RaviartThomasRegularization.lean`](Papers/arxiv_2605_19951/RaviartThomasRegularization.lean) | `Tetrahedron3D`, `rt0FacePoly ∈ localRTSpace 3 0` with geometry-independent element flux, `rt0RegMatrix` (`D M_div⁻¹ Dᵀ`), `smoothnessReg`, mixed-FEM energy identity, `PosDef ↔ Injective Dᵀ.mulVec`, `lumpedMassMatrix`, Hilbert-space gradient & Hessian, upper-triangular Cholesky factorization, 2-tetrahedron boundary vs. interior witness |
| Section 3 & Section 3.3 (*Optimization*, `eq:lsqr`, `eq:cgls`, line search, cooling) | [`GaussNewtonLSQR.lean`](Papers/arxiv_2605_19951/GaussNewtonLSQR.lean) | `invObjective` & `hasGradientAt_invObjective`, `dataWeightMatrix`, `chiSqMisfit`, `coolingRegParam`, augmented least-squares vs. normal-equations equivalence (both `L^{1/2}` and Cholesky `R`), `κ₂(Aᵀ A) = κ₂(A)²`, Golub–Kahan upper bidiagonalization & LSQR Krylov equivalence, matrix-free operators, Armijo halving, inexact-LSQR loss-of-descent witness, `quadModelStep` |
| Section 4 (*Synthetic examples*) & Section 5 (*Conclusion*) | [`SyntheticTEMAndScaling.lean`](Papers/arxiv_2605_19951/SyntheticTEMAndScaling.lean) | Four-block 3-D `synthConductivity` (`[0.01, 1]` S/m), `receiverGridPos` (`49` stations, Note 3), `logTimeChannel` (`31` channels in `[10⁻⁶, 10⁻³]` s), `curlVertObsMatrix` (`∂_t B_z`), `gnLinearRuntime`, `parallelCriticalPath` (`16`-pole scaling & `21`-pole advantage over `31`-gate implicit Euler), `twoTet_rba_rt0_gn_integration_witness` |
| Umbrella export | [`../arxiv-2605.19951.lean`](Papers/arxiv_2605_19951/) | Public re-export of all seven paper modules |
