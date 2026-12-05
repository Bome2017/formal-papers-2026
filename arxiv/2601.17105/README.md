# A Lorentzian SU(3)-Covariant Noncommutative KP Hierarchy and Hypercomplex Gauge Fields

Lean 4 formalization (`sorry`-free, under standard Lean axioms) of Jean-Pierre Magnot, *"A Lorentzian SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"* (`arXiv:2601.17105v1`, `main_1_.tex`). Every Lean declaration is isolated inside `namespace Papers.arxiv_2601_17105`.

## Scope and Formalization Summary

All formalizable algebraic, differential-algebraic, and Lie-theoretic constructions and theorems from Sections 1–7 of `arXiv:2601.17105v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), stated directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`QuaternionAlgebra`, `TauCeti.DivisionOctonionReal`, `Matrix.specialUnitaryGroup`, `TauCeti.derivationLieAlgebra`, `FreeAlgebra`, `RingQuot`, `unitary`, `StarAlgHom`). Four source statements whose unguarded formulations fail as written are accompanied by compiling counterexamples on genuine carriers and sharp amended theorems in `Papers/arxiv_2601_17105/ErrataCounterexamples.lean` and `## Formalization Notes`.

## Module Map

| Module | Paper Section(s) | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2601_17105/Hypercomplex.lean` | Section 2 (2.1–2.4), Defs. 2.1–2.2 | Minkowski-twisted quaternion multiplication `T(q) = a I₄ - M L(v)` (`det T(q) = (a² - ‖v‖²)(a² + ‖v‖²)`, nonassociativity), `unitary ℍ[ℝ] ≃* SU(2)`, `ℍ[ℂ] ≃ₐ[ℂ] M₂(ℂ)`, real octonions `𝕆` with `ℂ ⊕ ℂ³` splitting and stabilizer `H ≅ SU(3)`, spinorial-color tensor `*`-algebra `A_spin ⊗[ℂ] A_col`, Dirac-type and `σ`-twisted derivations. |
| `Papers/arxiv_2601_17105/PseudoDiffOp.lean` | Sections 1, 3.2 | `RingDerivation A`, formal pseudodifferential operators `Ψ(A, D)` (`PseudoDiffOp D`), generalized binomial Leibniz product, differential/negative/strictly-positive/constant projections, and commutation identities. |
| `Papers/arxiv_2601_17105/PseudoDiffAdjoint.lean` | Sections 3.2, 6.1 | Coefficientwise derivation lifting `PseudoDiffOp.liftDeriv` and formal involution `StarRing (PseudoDiffOp D)` (`(D^k)† = (-1)^k D^k`, `(P₊)† = (P†)₊`). |
| `Papers/arxiv_2601_17105/QuaternionicTime.lean` | Sections 3.1, 4.1.2 | Quaternionic time algebra `QuatTimeAlg = ℍ[ℂ]⟨t₁, t₂, …⟩` via `RingQuot` of `FreeAlgebra`, universal property, pairwise commuting time derivations `∂_{t_n}`, involutive `*`-structure, and full coefficient algebra `A_spin ⊗[ℂ] A_col ⊗[ℂ] QuatTimeAlg`. |
| `Papers/arxiv_2601_17105/QuaternionicTimeSymmetry.lean` | Sections 3.3.1, 4.2–4.3 | Left, right, and adjoint `S³`-actions on `QuatTimeAlg`, combined symmetry group `G = U(A_spin) × U(A_col) × S³`, action on twisted derivations, and the intertwined symmetry subgroup `G_D`. |
| `Papers/arxiv_2601_17105/QuaternionicTimeReduction.lean` | Sections 3.3.2–3.3.3 | Complex-line and real-time reductions from `QuatTimeAlg` to `ℂ` and `ℝ`, intertwining `∂_{t_n}` with scalar time derivatives. |
| `Papers/arxiv_2601_17105/KPHierarchy.lean` | Sections 1, 3.2, 6.2–6.3, Props. 6.1, 6.3 | Noncommutative KP Lax equations `∂_{t_n} L = [B_n, L]`, Zakharov–Shabat zero-curvature theorem `[∂_{t_n} - B_n, ∂_{t_m} - B_m] = 0`, automorphism covariance, C-type (`L† = -L`) and B-type (`L† = -D L D⁻¹`) odd-flow preservation. |
| `Papers/arxiv_2601_17105/LowOrderFlows.lean` | Section 3.4 | Explicit `B₂` and `B₃` expansions, noncommutative KdV equation `∂_{t₃} U = D³(U) + 3(U D(U) + D(U) U)`, noncommutative KP-II compatibility and classical reduction, and noncommutative Boussinesq 3-reduction. |
| `Papers/arxiv_2601_17105/ComponentSystems.lean` | Sections 5, 7.1 | `SU(3)`-covariance of the noncommutative KdV flow, `𝔰𝔲(3)` behavior under anticommutators vs commutators, quaternionic-to-complex-pair (`ℍ[ℝ] ≃ ℂ × ℂ`) and real-quadruple (`ℍ[R] ≃ R⁴`) KdV systems. |
| `Papers/arxiv_2601_17105/ErrataCounterexamples.lean` | Sections 3.3.1, 6.2, 6.3, 7.1 | Compiling Lean counterexamples on genuine carriers and sharp amended theorems for the four items in `## Formalization Notes`. |
| `Papers/arxiv_2601_17105.lean` | Sections 1–7 | Root entry module re-exporting all formalization modules. |

## Formalization Notes

All references below are to the compiled LaTeX source `main_1_.tex` of Jean-Pierre Magnot, *"A Lorentzian SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields"*, `arXiv:2601.17105v1`. Compiling counterexamples on genuine carriers and sharp amended theorems are formalized in `Papers/arxiv_2601_17105/ErrataCounterexamples.lean`.

### 1. Left and Right Quaternionic Time Actions vs Time Derivations (`Section 3.3.1`, lines 443–460)

- **Source statement**: Section 3.3.1 lists three actions of unit quaternions `q ∈ S³` on the quaternionic time algebra `A_time = ℍ[ℂ]⟨t₁, t₂, …⟩`—left multiplication `t_n ↦ q t_n`, right multiplication `t_n ↦ t_n q`, and adjoint action `t_n ↦ q t_n q⁻¹`—and states that each leaves the time derivations `∂_{t_n}` invariant (`[∂_{t_n}, ρ_q] = 0`).
- **Note**: Because `∂_{t_n}` is a `ℂ`-derivation satisfying `∂_{t_n}(q) = 0` for `q ∈ ℍ[ℂ]` and `∂_{t_n}(t_n) = 1`, the Leibniz rule gives
  $$\partial_{t_n}(q t_n) = q \partial_{t_n}(t_n) = q \neq 1 = \rho^{\mathrm{L}}_q(\partial_{t_n}(t_n))$$
  and similarly `\partial_{t_n}(t_n q) = q \neq 1 = \rho^{\mathrm{R}}_q(\partial_{t_n}(t_n))` whenever `q ≠ 1`. Thus left and right multiplication scale `\partial_{t_n}` by `q` rather than commuting with it, whereas the adjoint action `t_n ↦ q t_n q⁻¹` satisfies `\partial_{t_n}(q t_n q⁻¹) = q \cdot 1 \cdot q⁻¹ = 1` and commutes with `\partial_{t_n}` on all of `A_time`.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_17105.erratum1_left_right_action_not_comm_timeDeriv` (taking `q = i ∈ unitary ℍ[ℝ]`).
  - Amended theorem: `Papers.arxiv_2601_17105.erratum1_repaired_adjoint_comm_timeDeriv` (and scaling laws `timeDeriv_quatTimeLeftAction_timeGen`, `timeDeriv_quatTimeRightAction_timeGen` in `QuaternionicTimeSymmetry.lean`).

### 2. B-Type Skew-Adjointness Constraint Preservation (`Section 6.2`, Proposition 6.1, lines 940–954)

- **Source statement**: Proposition 6.1 states that if a KP Lax operator `L` satisfies the B-type skew-adjointness condition `L† = -D L D⁻¹`, then this condition is preserved by the KP flows `\partial_{t_n} L = [B_n, L]` with `B_n = (L^n)_+`.
- **Note**: Two restrictions are needed for preservation:
  1. **Parity of `n`**: `(L^n)† = (-1)^n D L^n D⁻¹` holds with a minus sign only when `n = 2m + 1` is odd; for even `n = 2m`, `(L^{2m})† = +D L^{2m} D⁻¹`.
  2. **Constant term of `(L^{2m+1})_+`**: Taking the non-negative part `(·)_+ = (·)_{≥1} + (·)_0` does not commute with conjugation by `D` unless the zero-order term `(L^{2m+1})_0` is omitted (defining the BKP generator `B_{2m+1} = (L^{2m+1})_{≥1}`) or satisfies `D((L^{2m+1})_0) = 0`.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_17105.erratum2_and_3_even_flow_counterexample` exhibits `L = D + U₁ D⁻¹ + U₂ D⁻²` over `M₂(ℂ)` with `U₁ = diag(1, -1)` and `U₂ = [[0, 1], [-1, 0]]`, which satisfies `IsKPLaxOperator L`, `IsBTypeLax L`, and `IsCTypeLax L`, while the `n = 2` flow commutator `[B₂, L]` fails both `([B₂, L])† = -D [B₂, L] D⁻¹` and `([B₂, L])† = -[B₂, L]`.
  - Amended theorems: `Papers.arxiv_2601_17105.erratum2_repaired_bType_odd_strictPos` (for `B_{2m+1} = (L^{2m+1})_{≥1}`) and `bType_preserved_of_odd_flow_of_constTerm` in `KPHierarchy.lean`.

### 3. C-Type Skew-Adjointness Constraint Preservation (`Section 6.3`, Proposition 6.3, lines 972–986)

- **Source statement**: Proposition 6.3 states that if `L` satisfies the C-type skew-adjointness condition `L† = -L`, then this condition is preserved by the KP flows `\partial_{t_n} L = [B_n, L]` with `B_n = (L^n)_+`.
- **Note**: `(L^n)† = (-1)^n L^n` equals `-L^n` only when `n = 2m + 1` is odd; for even `n = 2m`, `(L^{2m})† = +L^{2m}`, so `[B_{2m}, L]` fails to be skew-adjoint in general.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_17105.erratum2_and_3_even_flow_counterexample` shows that for the same C-type KP Lax operator `L = D + U₁ D⁻¹ + U₂ D⁻²` over `M₂(ℂ)`, the `n = 2` flow `[B₂, L]` does not satisfy `([B₂, L])† = -[B₂, L]`.
  - Amended theorem: `Papers.arxiv_2601_17105.erratum3_repaired_cType_odd_flow` proves preservation for all odd flows `n = 2m + 1`.

### 4. `𝔰𝔲(3)` Lie Algebra Invariance Under Symmetrized Matrix KdV (`Section 7.1`, eq. (7.1), lines 1045–1063)

- **Source statement**: Section 7.1 considers the noncommutative KdV flow `\partial_\tau U = \partial_x^3 U + 3(U \partial_x U + (\partial_x U) U)` for a field `U` taking values in `𝔰𝔲(3)` (`U† = -U`, `\operatorname{tr}(U) = 0`), stating that the flow preserves tracelessness and anti-Hermiticity.
- **Note**: For two skew-Hermitian traceless matrices `U, \partial_x U \in 𝔰𝔲(3)`, their anticommutator `U \partial_x U + \partial_x U\, U` is **Hermitian** (`(U \partial_x U + \partial_x U\, U)† = +(U \partial_x U + \partial_x U\, U)`) rather than skew-Hermitian, and need not be traceless (`\operatorname{tr}(U \partial_x U) \neq 0` in general). Thus `\partial_\tau U` leaves `𝔰𝔲(3)` unless the anticommutator nonlinearity is replaced by a Lie-bracket (commutator) nonlinearity (or real/complex coefficients are adjusted accordingly).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2601_17105.erratum4_su3_kdv_not_antiHermitian_nor_traceless` takes `U = diag(i, -i, 0) ∈ 𝔰𝔲(3)` and `\partial_x U = diag(i, 0, -i) ∈ 𝔰𝔲(3)`, for which `3(U \partial_x U + \partial_x U\, U) = diag(-6, 0, 0)` is neither anti-Hermitian nor traceless.
  - Amended theorem: `Papers.arxiv_2601_17105.erratum4_repaired_su3_commutator_flow` proves that commutator flows `d U = D³(U) + α [U, D²(U)]` (with `α ∈ ℝ`) preserve `IsSu3LieAlg` (`𝔰𝔲(3)`).

### 5. Involution on the Quaternionic Time Algebra (`Section 4.1.2`)

- **Source statement**: Section 4.1.2 endows `ℍ[ℂ]` with quaternionic conjugation extended `ℂ`-linearly and extends it to `A_time = ℍ[ℂ]⟨t₁, t₂, …⟩` by `(q w(t₁, t₂, …))† := q̄ w(t₁, t₂, …)†` before forming the tensor-product `*`-algebra `A = A_spin ⊗[ℂ] A_col ⊗[ℂ] A_time` with `A_col = M₃(ℂ)`.
- **Note**: Because the Hermitian adjoint `c ↦ c*` on `A_col = M₃(ℂ)` is `ℂ`-antilinear, a well-defined `ℂ`-tensor-product `*`-involution requires `ℂ`-antilinearity (`StarModule ℂ`) on every tensor factor as well as anti-multiplicative order `(q w)† = w† q†` on `A_time`.
- **Formalization**: `QuaternionicTime.lean` equips `ℍ[ℂ]` with the `ℂ`-antilinear Hermitian conjugation `biquatHermConj` and extends it anti-multiplicatively to `QuatTimeAlg`, giving a canonical `StarModule ℂ` structure compatible with `A_spin ⊗[ℂ] M₃(ℂ)`.

### 6. Real vs. Complexified Quaternions in Component Decompositions (`Sections 5.2–5.3`)

- **Source statement**: Sections 5.2–5.3 decompose quaternionic-valued fields into complex pairs `(U₀, U₁)` and real quadruples `(A₀, B₀, A₁, B₁)`, writing `ℍ^ℂ ≃ ℂ² ≃ ℝ⁴`.
- **Note**: As a real vector space, the complexified quaternion algebra has `dim_ℝ ℍ[ℂ] = 8` (`ℍ[ℂ] ≃ ℂ⁴ ≃ ℝ⁸`), whereas the real quaternion algebra satisfies `ℍ[ℝ] ≃ ℂ × ℂ ≃ ℝ⁴`.
- **Formalization**: `ComponentSystems.lean` formalizes the complex-pair KdV decomposition on real quaternions `ℍ[ℝ]` (`quatToComplexPair`, `ncKdVFlow_complexPair_iff`) and the four-component KdV decomposition on `ℍ[R]` over any commutative differential ring `R` (`ncKdVFlow_realQuad_iff`, specializing to `ℍ[ℝ] ≃ ℝ⁴`).

## Source & Attribution

- **Title**: *A Lorentzian SU(3)-covariant noncommutative KP hierarchy and hypercomplex gauge fields*
- **Author**: Jean-Pierre Magnot
- **Identifier**: [`arXiv:2601.17105v1`](https://arxiv.org/abs/2601.17105) (`arXiv:2601.17105`, version `v1`, submitted 2026-01-23, updated 2026-01-27)
- **Original Copyright**: Copyright (c) 2026 Jean-Pierre Magnot
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Warranty & Adaptation Notice**: Provided without warranties of any kind (see the CC BY 4.0 legal code). This Lean 4 formalization is an AI-generated adaptation translating the mathematical definitions, statements, and proofs of `arXiv:2601.17105v1` into Lean 4; no endorsement by the original author is implied.
