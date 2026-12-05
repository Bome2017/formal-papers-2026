# Formalization of `arxiv-2610.17261`

**Title:** *Failure Modes of Interior-Point SDP Solvers on Moment--SOS Hierarchies*
**Authors:** Michal Kočvara
**Source:** `coap.tex`
**Umbrella:** `Papers.arxiv_2610_17261` (`Papers/arxiv_2610_17261.lean`)
**Axioms:** standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); `0` `sorry`, `0` custom axioms.

## Formalization Notes

None (`## Formalization Notes`).

## Source & Attribution

- **Title**: *Failure Modes of Interior-Point SDP Solvers on Moment--SOS Hierarchies*
- **Author(s)**: Michal Kočvara
- **Copyright**: Copyright © 2026 Michal Kočvara (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2610.17261](https://arxiv.org/abs/2610.17261) (`arXiv:2610.17261`; arXiv math.OC, 2026-10-12)
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2610_17261.lean` and `Papers/arxiv_2610_17261/**/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Structure

All mathematical definitions, algebraic and spectral identities, duality and convergence theorems, constraint-qualification analyses, conditioning and objective-amplification diagnostics, Nesterov--Todd scaling and Schur-complement sensitivity bounds, and Higham floating-point Cholesky backward-error bounds in `coap.tex` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The open closed-form relaxation formulas conjectured by Baldi and Kočvara for Problems 2 and 3 ( and ) are defined explicitly as named `Prop` predicates (`Problem2BaldiKocvaraConjecture` and `Problem3BaldiKocvaraConjecture`) rather than assumed unconditionally, while their strict negativity and asymptotic decay rates $O(\omega^{-4})$ and $O(\omega^{-2})$ are proved unconditionally. Empirical solver runs in double and extended precision (`Loraine 64x4`, CSDP, MOSEK, Clarabel, Hypatia, SCS, COSMO, DSDP) and numerical tables/plots (Sections 2.2, 3.2, 3.4–3.6, and Appendices A–B) report floating-point solver experiments outside theorem scope.

### Reusable `PaperLib` Foundations

| Module | LOC | Scope |
|:--- | ---: |:--- |
| `PaperLib.Optimization.InteriorPoint.SemidefiniteNT` | 1,448 | Computational Cholesky--SVD Nesterov--Todd scaling (`ntSvdFactor`, `ntSvdScaling`, `W * S * W = X`, identification with `Matrix.sdpNtMatrixW`, and existence for positive definite `X, S`), symmetric Schur complement matrices (`sdpSchurMatrix`, symmetry, positive semidefiniteness/definiteness, and `Matrix.svec` / symmetric Kronecker bridge), and the primal-max / dual-min SDP pair with Mittelmann's DIMACS error measures (`sdp_gap_eq`, `sdp_weak_duality`, `abs_dimacsErr5_sub_dimacsErr6_le`, `dimacsTol_eq_zero_iff`) |
| `PaperLib.Optimization.SumOfSquares.BaldiKocvaraConjecture` | 210 | Order-`ω` truncated moment relaxation infimum `momentRelaxationValue` and the open Baldi--Kočvara closed-form relaxation conjectures (`BaldiKocvaraBoxMomentConjecture`, `BaldiKocvaraCuspMomentConjecture`) with `@[simp]` `_iff` equivalences and strict negativity lemmas |

### Paper Modules (`Papers/arxiv_2610_17261/`)

| Source section & labels | Module | LOC | Formalized results |
|:--- |:--- | ---: |:--- |
| §2.1 (`sec:observations`, `eq:sdp-pair`) | `MomentSosHierarchy.lean` | 1,199 | Multivariate polynomial optimization problems (`PopProblem`), Lasserre order-`ω` SOS and moment relaxations (`IsSosBound`, `sosOptValue`, `IsMomentFeasible`, `momentOptValue`), Gram-matrix and quadratic-module characterizations, Riesz-functional duality identity, weak duality (`sosOptValue ≤ momentOptValue ≤ optValue`), hierarchy monotonicity, block-diagonal SDP formulation bridging directly to `SemidefiniteNT`, Putinar asymptotic convergence under Archimedean quadratic modules, and non-attainment when `f₀ - f*` lies outside the quadratic module |
| §§2.3–2.5 (`sec:ex2a`, `eq:p1`, `eq:didi`, `sec:ex3`, `eq:p3`, `eq:p3formula`, `sec:ex5a`, `eq:p2`, `eq:p2formula`) | `BenchmarkProblems.lean` | 750 | Stengle's Problem 1 (`f* = 0`, Archimedean certificate, LICQ failure at `x = ±1`, Henrion's closed-form formula, explicit order-`3` and order-`4` SOS certificates, exact order-`3` tightness via a 3-atom moment functional, and `O(ω⁻²)` decay), Problem 2 on `[-1, 1]^2` (`f* = 0`, Archimedean property, LICQ and vanishing KKT multipliers / strict complementarity failure at all four corners, Baldi--Kočvara conjectured formula `Problem2BaldiKocvaraConjecture`, strict negativity, and `O(ω⁻⁴)` decay), and cuspidal Problem 3 (`f* = 0`, Archimedean property, unique minimizer `(0, 0)`, LICQ failure at `(0, 0)`, Baldi--Kočvara conjectured formula `Problem3BaldiKocvaraConjecture`, strict negativity, and `O(ω⁻²)` decay) |
| §§3.1–3.2 (`sec:positive-parts`, `eq:cutoff`, `eq:positive-part`, `sec:tolerance`, `eq:numerical-sc`) | `SpectralDiagnostics.lean` | 1,021 | Relative spectral cutoff `τ(M) = 10⁻¹² λ_max(M)`, positive spectral part restriction `M_+ = Q_+ᵀ M Q_+`, numerical rank `posNumRank`, positive-part condition number `κ(M_+)`, contrast with PSD-cone projection on indefinite and near-singular matrices, Golub--Van Loan / Davis--Kahan invariant-subspace perturbation stability under spectral gaps, exact PSD complementary rank theorem `rank(X) + rank(S) = m ↔ (X + S).PosDef`, numerical strict complementarity `IsNumStrictComp`, and tolerance-sensitivity witness |
| §3.3 (`sec:nt`) | `NumericalSensitivity.lean` | 580 | Equivalence between `W S W = X` and `W = X^{1/2}(X^{1/2} S X^{1/2})^{-1/2} X^{1/2}`, Cholesky--SVD scaling bridge and positive-definite Schur matrix existence, inverse-square-root singular-value amplification bounds, singular-value perturbation bound for `G`, condition-number bounds on `G` and `W`, Stage-1 Schur matrix perturbation bounds, two-stage Schur/Newton step error decomposition (`r = 0` Stage-2 non-recoverability), Weyl positive-definiteness preservation thresholds, and a `Fin 2` zero-residual Stage-1 perturbation witness |
| §§3.4–3.6 (`sec:keff`, `eq:keff`, `sec:objective`, `eq:C`, `sec:imbalance`, `eq:ratio`) | `ConditioningDiagnostics.lean` | 332 | Effective condition number `κ_eff = κ(X_+) κ(S_+)`, rank-one reduction and lower bounds, heuristic decimal precision budget `d_heur = p - log₁₀ κ(X_+) - log₁₀ κ(S_+) = p - log₁₀ κ_eff`, normalized objective error `η_obj`, objective amplification factor `C`, exact relative-error factorization `|f_comp - f_ref| / |f_ref| = η_obj · C`, spectral imbalance ratio `r = κ(S_+) / κ(X_+)`, identity `κ_eff = κ(X_+)² r`, and `Fin 2` / `Fin 3` diagnostic separation witnesses |
| §§3.7–3.8 (`sec:rho`, `eq:rho`, `sec:practical`) | `CholeskyResiduum.lean` | 997 | Cholesky inverse residuum `ρ = ‖S S_comp⁻¹ - I‖`, invertibility and inverse-error certificates when `ρ < 1`, Higham backward-error growth factor `γ(m, u) = m u / (1 - m u)`, floating-point forward and backward triangular substitution (`flForwardTriSolve`, `flBackwardTriSolve`) and column-wise Cholesky inversion (`flCholeskyInv`) with Higham backward-error bounds, conditioning-amplified residuum bounds, and `Fin 2` diagnostic limitation witnesses for `ρ` and the primal-dual gap |
