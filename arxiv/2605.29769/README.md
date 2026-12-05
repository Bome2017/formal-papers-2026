# Surrogate Modeling for Convection-Dominated Parametric Problems Based on Error Learning

Lean 4 formalization of Lihong Feng, Ali Hassan, and Shuwen Sun,
*Surrogate modeling for convection-dominated parametric problems based on error learning*
(`arXiv:2605.29769v2`, `2026-08-21`).

## Formalization Notes

Formalization notes and statement discrepancies identified in
Lihong Feng, Ali Hassan, and Shuwen Sun,
*Surrogate modeling for convection-dominated parametric problems based on error learning*
(`arXiv:2605.29769v2`, `2026-08-21`, `hybrid-nonintrusive-ROMs.tex`).

### 1. Inline Residual Formula in Section 2.1 (line 151)

- **Source statement**: Line 151 defines the continuous-time residual inline as
  `r(t, μ) := E(μ) dũ(t, μ)/dt - ũ(t, μ) - A(μ) ũ(t, μ) - f(ũ(t, μ)) - B(t, μ)`,
  whereas Eq. (1) (line 111) and Eq. (4) (line 186) define the
  residual without the extra `- ũ(t, μ)` term.
- **Discrepancy and counterexample**: Along any exact continuous solution of the full-order model
  (`ParametricOde.IsContinuousSolution`), the literal inline formula evaluates to `-u(t)` rather
  than `0` (`Papers.arxiv_2605_29769.ParametricOde.sec21LiteralResidual_of_isContinuousSolution`).
  On the exact constant equilibrium solution `u ≡ 1` of the 1D periodic Burgers' discretization
  `burgersPeriodicOde 4 2` at `μ = 1.0`, the true residual estimator vanishes while the literal
  inline residual yields estimator `2 ≠ 0`
  (`Papers.arxiv_2605_29769.sec21LiteralResidual_burgers_witness`).
- **Formalization**: `ParametricOde.residual` omits the extraneous `- ũ(t, μ)` term, matching
  Eq. (1) and Eq. (4) (`ParametricOde.residual_eq_zero_of_isContinuousSolution`).

### 2. Termination Guard in Algorithm 1 (line 129)

- **Source statement**: Line 129 states the POD-greedy `while` guard as
  `while the error η(μ⋆) > tol_RB or r̃ ≤ r_max`.
- **Discrepancy and counterexample**: Joining the two conditions with logical disjunction (`∨`)
  causes the loop to continue whenever `r̃ ≤ r_max` even after the error tolerance `η(μ⋆) ≤ tol_RB`
  has been met. At `η = 0`, `tol_RB = 0.05`, `r̃ = 1`, and `r_max = 44`,
  `Papers.arxiv_2605_29769.podGreedyLiteralCond_continues_witness` proves that
  `podGreedyLiteralCond` holds while `podGreedyRepairedCond` is false.
- **Formalization**: `podGreedyRepairedCond` joins `η > tol_RB` and `r̃ ≤ r_max` with logical conjunction
  (`∧`), guaranteeing termination within `r_max + 1` steps whenever each iteration increases `r̃` by
  at least `1` (`Papers.arxiv_2605_29769.podGreedyRepairedCond_terminates`).

### 3. Nonlinear LSPG Minimization vs. Stationarity Equivalence (Eq. (6), lines 204–211)

- **Source statement**: Line 204 writes `z(t_i, μ) = min_{z̃ ∈ ℝ^{r̃}} ‖r^i(Ṽ z̃(t_i, μ))‖₂`
  (writing `\min` for `\arg\min`), and lines 207–211 state that solving this minimization problem
  is equivalent to solving the first-order stationarity equation `W(z(t_i, μ))^T r^i(Ṽ z(t_i, μ)) = 0`
  (Eq. (6)).
- **Discrepancy and counterexample**: Every Fréchet-differentiable local or global minimizer of
  `z ↦ ‖r^i(Ṽ z)‖₂` satisfies `W(z)^T r^i(Ṽ z) = 0`
  (`Papers.arxiv_2605_29769.lspgStationaryCond_eq_zero_of_isMinOn`), and exact equivalence holds
  when the residual is affine in `u` (`Papers.arxiv_2605_29769.isMinOn_l2GridNorm_affine_iff_lspgStationaryCond`),
  such as linear time-dependent FOMs (`isMinOn_l2GridNorm_lspgResidual_linear_iff`). For general
  nonlinear FOMs, however, stationarity is only necessary and not sufficient:
  `Papers.arxiv_2605_29769.lspg_nonlinear_stationary_not_min_witness` constructs a concrete
  2D nonlinear `ParametricOde` (`E = I`, `A = I`, `f(u) = [u₀², 0]`, `B = [-2, 0]`) with
  orthonormal basis column `Ṽ = [1, 0]ᵀ` where `z = 0` satisfies `J(0) = 0` and
  `W(0)^T r(0) = 0` with residual norm `2`, whereas `z = ![1]` achieves strictly smaller residual
  norm `1 < 2`.

### 4. Notation Standardization Notes

- Section 3.1 (line 276) and Section 5.1 (line 405) write `"Con1d"`, `"Con2d"`, and
  `"ConTranspose2d"` for `Conv1d`, `Conv2d`, and `ConvTranspose2d`, and line 405 omits a closing
  parenthesis in the inline `ResiBlock` and `ProjResiBlock` formulas; `Conv1dSpec`, `Conv2dSpec`,
  `ConvTranspose2dSpec`, `ResiBlock1d`, and `ProjResiBlock1d` formalize the standard balanced
  compositions.
- Section 5.2 (line 551) writes `V_0 ∈ ℝ^{n × r_e}, r_0 = 1024`, mixing `r_e` with `r_0` from
  Eq. (8) (line 284); `PodCnnResi2d` standardizes on `r₀`.

## Source & Attribution

- **Title**: *Surrogate modeling for convection-dominated parametric problems based on error learning*
- **Author(s)**: Lihong Feng, Ali Hassan, Shuwen Sun
- **Copyright**: Copyright © 2026 Lihong Feng, Ali Hassan, Shuwen Sun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.29769 (`arXiv:2605.29769v2`); arXiv math.DS (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

All definitions, mathematical identities, structural error bounds, neural-network decoder
architectures, and discretized benchmark models in this formalization are proved in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside the namespace
`Papers.arxiv_2605_29769`.

Specifically, the formalization covers:

1. **Parametric Full-Order Model (FOM), Residual Estimator, and POD-Greedy Basis Construction**
   (Section 2.1, Eq. (1), Algorithm 1): continuous and backward-Euler
   time-discretized FOM residuals, uniqueness of time derivatives along continuous solutions, the
   Euclidean residual estimator $\eta(\mu) = \|r(T, \mu)\|_2$, POD-greedy orthogonal deflation,
   unconditional existence of compact ordered real SVDs, tail-ratio truncation criteria, and
   orthogonality of enriched POD-greedy bases.
2. **Galerkin-ROM, EIM Hyper-Reduction, LSPG-ROM, and Nonlinear Manifold Barrier**
   (Sections 2.2–2.4, Eqs. (2)–(3), Eq. (6)): Galerkin residual orthogonality, EIM/DEIM coefficient recovery and
   a priori residual discrepancy bounds, Fréchet differentiability of the LSPG squared residual,
   first-order stationarity vs. minimization equivalence (exact for affine FOMs, with a nonlinear
   counterexample), Gauss–Newton normal equations, EIM-compressed LSPG assembly, and the
   linear-subspace accuracy barrier for nonlinear-manifold-augmented ROMs.
3. **Convolutional Residual Error Decoders**
   (Section 3.1 and Appendix A, Eq. (8), Figures A.1–A.7):
   multi-channel padded 1D and 2D convolutions, exact adjointness between 2D transposed convolution
   and strided 2D convolution, continuity and parameter counts of `1dCNNResi`, `2dCNNResi`, and
   `POD-2dCNNResi`, and concrete non-degenerate instantiations.
4. **Proposed Hybrid ROM, Non-Intrusive `POD-FFNN-e-decoder`, and Inviscid Burgers' Benchmarks**
   (Sections 3–5, Eq. (7), Eqs. (9)–(10), and Remark 4.1): exact model-error decomposition and proof
   that the hybrid ROM breaks the linear-subspace accuracy barrier, Pythagorean error decomposition
   for `POD-2dCNNResi`, orthogonality and coupled error bounds for the non-intrusive
   `POD-FFNN-e-decoder` (Eqs. (9)–(10)), orthogonal invariance of reduced MSE loss, identification of quadratic
   tensor-correction ROMs as instances of the hybrid ROM (Remark 4.1), trajectory relative $\ell^2$ error
   metrics $\epsilon(\mu)$ and $\epsilon_{\max}$, and the 1D and 2D backward finite-difference
   inviscid Burgers' discretizations.

Empirical GPU/CPU wall-clock timings, epoch counts, and numerical error table entries from
Section 5 are experimental measurements rather than mathematical claims and are outside the formal
scope.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2605.29769.lean` | Root module importing and re-exporting all four formalization modules. |
| `Papers/arxiv-2605.29769/FomAndPodGreedy.lean` | Parametric FOM, backward-Euler residual, residual error estimator, POD-greedy deflation, compact SVD, tail-ratio truncation, and Algorithm 1 discrepancies. |
| `Papers/arxiv-2605.29769/GalerkinAndLspgRom.lean` | Galerkin-ROM, EIM/DEIM hyper-reduction bounds, LSPG-ROM Fréchet optimality, Gauss–Newton step, EIM-LSPG compression, nonlinear LSPG counterexample, and nonlinear-manifold barrier. |
| `Papers/arxiv-2605.29769/NnDecoder.lean` | Multi-channel 1D/2D convolutions, transposed-convolution adjointness, `1dCNNResi`, `2dCNNResi`, `POD-2dCNNResi`, and non-degenerate decoder witnesses. |
| `Papers/arxiv-2605.29769/HybridAndNonIntrusiveRom.lean` | Hybrid ROM reconstruction and barrier breaking, `POD-FFNN-e-decoder` orthogonality and joint MSE loss, trajectory error metrics, and 1D/2D inviscid Burgers' discretizations. |
| `## Formalization Notes` | Statement discrepancies identified in `arXiv:2605.29769v2` with verified counterexamples and repairs. |
