# Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem

Formalization in Lean 4 of Naomichi Hatano and Gonzalo Ordonez, *Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem* (`arXiv:2602.14105v1`).

## Source & Attribution

- **Title**: *Non-Hermitian Quantum Mechanics of Open Quantum Systems: Revisiting The One-Body Problem*
- **Author(s)**: Naomichi Hatano, Gonzalo Ordonez
- **Copyright**: Copyright © 2026 Naomichi Hatano, Gonzalo Ordonez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.14105 (`arXiv:2602.14105v1`); arXiv quant-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and accompanying [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Completeness

All analytical definitions, identities, eigenvalue/resonance classifications, biorthogonal completeness expansions, contour integral representations, discretized continuum limits, and short- and long-time asymptotic results compiled in `RMP-Hatano-Ordonez.tex` (`arXiv:2602.14105v1`) are formalized with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Numerical figures**: Illustrative numerical plots (`Fig. 3`–`Fig. 6`, `Fig. 9`, `Fig. 11`, `Fig. 16`, `Fig. 19`–`Fig. 20`, `Fig. B1`–`Fig. B2`) display numerical evaluations of the exact formulas formalized here (including the Table 1 benchmark parameters `W = 1, W₁ = 1/2, V₀ = 0, a = 1` and `θ = 3/4`).
- **Source discrepancies**: Minor typographical, sign, factor, and index slips in `RMP-Hatano-Ordonez.tex` (`arXiv:2602.14105v1`) are documented in [Formalization Notes](#formalization-notes) alongside concrete counterexample/disproof theorems and sharp repaired theorems verified in Lean 4.

## Module Structure

- **`Papers.arxiv_2602_14105`** (`Papers/arxiv_2602_14105.lean`): Root umbrella module re-exporting all 15 paper modules.
- **`Papers.arxiv_2602_14105.Defs`** (`Papers/arxiv_2602_14105/Defs.lean`): Core parameter structures (`TripleDeltaPotential`, `TightBindingImpurity`), canonical Hilbert spaces (`LeadSeq`, `SystemVec`, `EnvSpace`, `SplitHilbert`, `TotalLattice`), block operators (`semiInfLeadOp`, `tbPHP`, `tbPHQ`, `tbQHP`, `tbQHQ`, `tbBlockOp`, `tbHamiltonian`), and `QuadraticPencil`.
- **`Papers.arxiv_2602_14105.ProbabilityAndTimeReversal`** (`Papers/arxiv_2602_14105/ProbabilityAndTimeReversal.lean`): Sec. 2.3 — Hermiticity boundary flux term, finite-box Schrödinger continuity equation (`L619` erratum and repair), expanding-box probability conservation for resonant states, reality of `ℓ²`-eigenvalues of self-adjoint `tbHamiltonian` (`tbHamiltonian_eigenvalue_im_eq_zero`), and anti-linear time-reversal pairing of non-normalizable resonant and anti-resonant eigenstates of `tbDiffOp` on `ℤ → ℂ` (`tbDiffOp_timeReversal_complex_eigenvalue`, with unconditional Table 1 non-vacuity witness).
- **`Papers.arxiv_2602_14105.TightBindingBasics`** (`Papers/arxiv_2602_14105/TightBindingBasics.lean`): Sec. 2.4 & App. C — One-dimensional tight-binding lattice Hamiltonian, cosine dispersion band, Brillouin-zone periodicity, sublattice symmetry, finite-difference continuum limit, and scattering transfer matrix (`L889`/`L894`/`L935` erratum and repair).
- **`Papers.arxiv_2602_14105.TightBindingScattering`** (`Papers/arxiv_2602_14105/TightBindingScattering.lean`): Sec. 2.4 & Sec. 2.6 — Siegert outgoing boundary condition, effective non-Hermitian Hamiltonian `H_eff(λ)`, even/odd parity decoupling, complex-conjugate resonance poles, two-sheet Riemann classification, Table 1 benchmark verification, and `eq600`/`L1019`/`L1056`/`L1073` errata repairs.
- **`Papers.arxiv_2602_14105.ContinuumScattering`** (`Papers/arxiv_2602_14105/ContinuumScattering.lean`): Sec. 2.1 & App. A.1 — Piecewise continuum scattering and Siegert wavefunctions for the triple-delta potential, matching equations, `2 × 2` transfer matrix, and transmission amplitude `t_amp = 1 / T₁₁`.
- **`Papers.arxiv_2602_14105.ContinuumSiegert`** (`Papers/arxiv_2602_14105/ContinuumSiegert.lean`): Sec. 2.2 & App. B — Continuum Siegert quantization (`L315` erratum and repair), dimensionless double-barrier equations, perfect transmission, even/odd decoupling for `V₀ ≠ 0`, exceptional-point double roots, `K = 0` crossing at `α₀ = 2 α₁ / (2 α₁ + 1)`, large-`α₀` odd-parity limit, and two-sheet Riemann energy surface.
- **`Papers.arxiv_2602_14105.FeshbachGreenFunction`** (`Papers/arxiv_2602_14105/FeshbachGreenFunction.lean`): Sec. 3.1, App. D & App. E.1 — Feshbach projection operators `P, Q`, Schur-complement eigenvalue reduction, finite tridiagonal cofactor recurrence, infinite-dimensional Wiener–Hopf lead Green's operator on `ℓ²(ℕ, ℂ)`, and Dyson-series resolvent identity `eq1120`.
- **`Papers.arxiv_2602_14105.QuadraticCompleteness`** (`Papers/arxiv_2602_14105/QuadraticCompleteness.lean`): Sec. 3.2, Sec. 3.3 & App. E.2 — Quadratic eigenvalue pencil linearization, Kronecker-delta biorthogonality, finite-dimensional completeness (`L1308` and `L1555` errata and repairs), Table 1 completeness instantiation, `SplitHilbert` completeness (`eq1070`), and resonant-state resolvent expansion (`eq1160`).
- **`Papers.arxiv_2602_14105.ContourDynamicsAndBessel`** (`Papers/arxiv_2602_14105/ContourDynamicsAndBessel.lean`): Sec. 3.3 — Dunford–Taylor contour integral propagator `exp(-i H t / ℏ)`, Feshbach projected evolution (`eq1115`), Joukowsky contour transformation and orientation-reversal sign verification (`L1678`, `Fig. 15(b)`), assembled operator-level resonant-state expansions (`eq1180` and bound-state-free `eq1190`), semicircle vanishing estimates, survival probability time-reversal symmetry `P_s(t) = P_s(-t)`, and Table 1 survival amplitude expansion `c₁(t) + c₂(t)` (`L1741`, `eq1230`).
- **`Papers.arxiv_2602_14105.ContourDeformation`** (`Papers/arxiv_2602_14105/ContourDeformation.lean`): Sec. 3.3 — `λ`-plane Cauchy residue contour deformation (`Fig. 17(a)`–`(b)`, `L1800`–`L1834`, `eqG10`) separating resonant poles (`Im λ_n > 0` for `t > 0`) and anti-resonant poles (`Im λ_n < 0` for `t < 0`) from the truncated real-axis principal-value background integral at finite `(ε, R)` and in the `(ε → 0⁺, R → ∞)` operator-norm limit, plus the unconditional Table 1 instantiation (`tableOne_contour_deform_pos_neg`).
- **`Papers.arxiv_2602_14105.ContourBoundAndPV`** (`Papers/arxiv_2602_14105/ContourBoundAndPV.lean`): Sec. 3.3 — Bound-state-inclusive shifted `C₃` contour expansion (`Fig. 15(c)`, `eq1190`, `feshbachP_timeEvol_eq_eq1190_general`), general `Fig. 17(a)`–`(b)` Cauchy principal-value contour deformation including real-axis bound and anti-bound half-residues (`L1819`–`L1835`, `eqG10`, `feshbachP_timeEvol_contour_deform_pos_general`, `feshbachP_timeEvol_contour_deform_neg_general`), and the unconditional 4-regime non-vacuity witness (`boundAndResonant_eq1190_and_deform_pos_neg`) combining bound, anti-bound, resonant, and anti-resonant states.
- **`Papers.arxiv_2602_14105.BesselRepresentation`** (`Papers/arxiv_2602_14105/BesselRepresentation.lean`): Sec. 4.2 & App. E.3 — Smooth kernel `J₁(x)/x`, Fubini/Laplace reduction of `χₙ(t)`, half-line Bessel Laplace identity, repaired `eq1200` resonant-mode Bessel representation, and App. E.3 / `eq1200` errata repairs (`L3180`, `L3195`, `L3219`, `L3237`, `L3243`, `L3249`, `eq1200`).
- **`Papers.arxiv_2602_14105.ContinuumBlochLimit`** (`Papers/arxiv_2602_14105/ContinuumBlochLimit.lean`): Sec. 3.4 — Continuum Bloch operator and Hermitization (`eqG1330`–`eqG100`), discretized Feshbach decomposition and self-energy, `a → 0` continuum limits, and Sec. 3.4 errata repairs (`L1920`, `L2043`–`L2046`, `L2108`, `L2121`, `L2135`).
- **`Papers.arxiv_2602_14105.NonMarkovianAsymptotics`** (`Papers/arxiv_2602_14105/NonMarkovianAsymptotics.lean`): Sec. 4.1, Sec. 4.2 & App. F — Duhamel Feshbach integro-differential equation (`L2314` `2π` erratum and repair), short-time quantum Zeno quadratic decay `1 - (W₁ / ℏ)² t²` (`L2347` erratum and repair), Zeno limit `(1 - γ T / N)^N → exp(-γ T)`, and `L2383` subscript erratum.
- **`Papers.arxiv_2602_14105.LongTimeAsymptotics`** (`Papers/arxiv_2602_14105/LongTimeAsymptotics.lean`): Sec. 4.2 & App. G — Steepest-descent saddle-point analysis around `λ = ±1`, exact `t⁻³` power-law tail decay (`eq1425`), and App. G / `eq1420` errata repairs (`eq1420`, `eqG10`, `L3341`, `L3343`).

## Formalization Notes

The following minor typographical, sign, factor, and index slips were identified in `RMP-Hatano-Ordonez.tex` (`arXiv:2602.14105v1`). In each case, the formalization proves a concrete counterexample/disproof theorem for the literal expression alongside the sharp repaired mathematical identity under standard Lean axioms.

### Section 2: Resonant States in Continuum and Tight-Binding Models

1. **`RMP-Hatano-Ordonez.tex:315` (`arXiv:2602.14105v1`) — Missing `v₁²` prefactor in double-barrier `T₁₁`**:
   - **Issue**: For `V₀ = 0` (`v₀ = 0`), the literal expression `(1 / k²)[-(1 - i k / v₁)² + exp(4 i k ℓ)]` omits the factor `v₁²` (or equivalently divides `-(1 - i k / v₁)² + exp(4 i k ℓ)` by `k²` instead of `(k / v₁)²`).
   - **Disproof**: `Papers.arxiv_2602_14105.erratum_L315_counterexample` (`ContinuumSiegert.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.transferEntry11_doubleBarrier_repair` establishes `T₁₁ = (v₁² / k²)[-(1 - i k / v₁)² + exp(4 i k ℓ)]`.

2. **`RMP-Hatano-Ordonez.tex:619` (`arXiv:2602.14105v1`) — Extra `ℏ` factor in finite-box continuity equation**:
   - **Issue**: Differentiating `∫_{-L}^L |Ψ(x, t)|² dx` via `i ℏ ∂_t Ψ = -(ℏ² / (2m)) ∂_x² Ψ + V Ψ` cancels one factor of `ℏ`, leaving `-(1 / m) Re[Ψ* p̂ Ψ]_{-L}^{+L}` rather than `-(ℏ / m) Re[Ψ* p̂ Ψ]_{-L}^{+L}` (since `p̂ = (ℏ / i) ∂_x` already contains `ℏ`).
   - **Disproof**: `Papers.arxiv_2602_14105.erratumL619_counterexample` (`ProbabilityAndTimeReversal.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.tdse_continuity_equation` and `Papers.arxiv_2602_14105.momentumFluxTerm_eq_im`.

3. **`RMP-Hatano-Ordonez.tex:889`, `894`, `935` (`arXiv:2602.14105v1`) — Sign and `λ` factor in tight-binding transfer matrix**:
   - **Issue**: In the discrete matching elimination `eq490`, the literal transfer matrix entry `T₁₁` has an inverted sign and missing `λ` factor relative to `![A, B] = T *ᵥ ![C λ, 0]`, giving `T₁₁ = -1` instead of `1/2` on a uniform chain (`W = W₁ = 1, V₀ = 0`) at `λ = 2`.
   - **Disproof**: `Papers.arxiv_2602_14105.erratum_L894_disproof` (`TightBindingBasics.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.eq480_imp_eq490` and `Papers.arxiv_2602_14105.transferMatrix_apply`.

4. **`RMP-Hatano-Ordonez.tex:1012` (`eq600`, `arXiv:2602.14105v1`) — `λ²` vs. `λ⁻²` in `det(H_eff(λ) - E(λ) I)`**:
   - **Issue**: The characteristic determinant `det(H_eff(λ) - E(λ) I)` equals `W² λ⁻² P(λ)` (which has a double pole as `λ → 0`, `λ ≠ 0`), whereas the printed `λ² P(λ)` vanishes at `λ = 0` and differs by `λ⁴` away from `|λ| = 1`.
   - **Disproofs**: `Papers.arxiv_2602_14105.erratum_eq600_det_disproof`, `erratum_eq600_det_tableOneBenchmark`, `erratum_eq600_pole_at_zero`, and `erratum_eq600_pole_at_zero_tableOneConfig` (`TightBindingScattering.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.effectiveMatrix_sub_energy_det`.

5. **`RMP-Hatano-Ordonez.tex:1019` (`arXiv:2602.14105v1`) — Even-parity lead amplitude relation `B = C λ` vs. `B = C`**:
   - **Issue**: Under bond-midpoint reflection `n ↦ 1 - n` (`ψ₀ = ψ₁`), the matching equations `-W B = -W₁ ψ₀` and `-W C λ = -W₁ ψ₁` imply `B = C λ` (`B = C` holds only when `λ = 1` or `ψ₀ = 0`).
   - **Disproof & Repair**: `Papers.arxiv_2602_14105.erratum_L1019_even_amplitude_relation` (`TightBindingScattering.lean`).

6. **`RMP-Hatano-Ordonez.tex:1056`, `1073` (`arXiv:2602.14105v1`) — Sign of `Im λ_n` and branch of `Re K_n` in complex-conjugate regime**:
   - **Issue**: At `L1056`, the resonant-pole formula omits the `±` sign on the imaginary part (both `λ₁` and `λ₃` have `Im λ_n > 0` in the Table 1 resonant regime). At `L1073`, `Re K_n` uses a hardcoded `v₀ - w₁` denominator and principal `arctan` range `(-π/2, π/2)`, failing for the odd branch `n = 3` where `Re K₃ = π - arctan √11 ∈ (π/2, π)`.
   - **Disproofs**: `Papers.arxiv_2602_14105.erratum_L1056_disproof`, `erratum_L1073_disproof`, and `erratum_L1073_tableOneBenchmark_re` (`TightBindingScattering.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.resonanceRoot_re`, `resonanceRoot_im`, and `re_waveNumberOfLambda_resonanceRoot`.

### Section 3: Feshbach Formalism, Biorthogonal Completeness & Continuum Limit

7. **`RMP-Hatano-Ordonez.tex:1308` (`eq860`, `arXiv:2602.14105v1`) — Missing square in `Θ = I_N - P H Q H P / W²`**:
   - **Issue**: Dimensionless scaling of the quadratic pencil requires dividing `P H Q H P` by `W²`, not `W`.
   - **Disproof**: `Papers.arxiv_2602_14105.eq860_literal_refutation` (`QuadraticCompleteness.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.QuadraticPencil.ofFeshbach_thetaMat` and `QuadraticPencil.eval_eq_eq865`.

8. **`RMP-Hatano-Ordonez.tex:1555` (`arXiv:2602.14105v1`) — Rectangular matrix products `B C` and `Cᵀ B`**:
   - **Issue**: Since `B` is `(2N) × (2N)` and `C` is `(2N) × N`, `B C = C` (`(2N) × N`) and `Cᵀ B = Cᵀ` (`N × (2N)`), while `Cᵀ B C = I_N`.
   - **Disproof & Repair**: `Papers.arxiv_2602_14105.eqL1555_literal_refutation` (`QuadraticCompleteness.lean`).

9. **`RMP-Hatano-Ordonez.tex:1920` (`arXiv:2602.14105v1`) — Missing `ℏ² / (2m)` prefactor in continuum Bloch quadratic form**:
   - **Issue**: Integration by parts of `-(ℏ² / (2m)) ψ'' + V ψ` yields `(ℏ² / (2m)) |ψ'|² + V |ψ|²`, whereas `L1920` omits the kinetic prefactor `ℏ² / (2m)` and writes `|ψ'|² + V |ψ|²`.
   - **Disproof**: `Papers.arxiv_2602_14105.erratum_L1920_hbar_mass_disproof` (`ContinuumBlochLimit.lean`).
   - **Repair**: `Papers.arxiv_2602_14105.hermitizedForm_diag_eq`.

10. **`RMP-Hatano-Ordonez.tex:2043`–`2046`, `2108`, `2121`, `2135` (`arXiv:2602.14105v1`) — Left-boundary indices, Bloch sign, Riemann step `a`, and evaluation point in Sec. 3.4**:
    - **Issue**: `L2043`–`2046` omit the left boundary bond `(-n_ℓ - 1, -n_ℓ)` in `H_PP`, `H_QHP`, and `H_PHQ` (while leaking `-n_ℓ` into `H_QQ`); `L2108` writes `H_H = H_ℓ - L` instead of `H_H = H_ℓ + L`; `L2121` omits/misplaces the Riemann step factor `a` in the discrete-to-continuum inner product; `L2135` evaluates the forward difference at `-x` instead of `x` (`-ℓ`).
    - **Disproofs**: `erratum_L2043_L2044_left_boundary_disproof`, `erratum_L2045_L2046_left_boundary_disproof`, `erratum_L2108_bloch_sign_disproof`, `erratum_L2121_riemann_factor_disproof`, and `erratum_L2135_eval_point_disproof` (`ContinuumBlochLimit.lean`).
    - **Repairs**: `discPHP_eq_sum_discSiteOp`, `discQHP_eq_boundary`, `discPHQ_eq_boundary`, `hermitizedForm_eq_symmetric`, `discBoundaryBloch_tendsto`, `riemannSum_lattice_tendsto`, `riemannSum_discHam_tendsto`, and `fdForwardDiff_tendsto`.

11. **`RMP-Hatano-Ordonez.tex:2361` (`eq1200`) & `3180`, `3195`, `3219`, `3237`, `3243`, `3249` (`arXiv:2602.14105v1`) — Bessel representation & App. E.3 derivation slips**:
    - **Issue**: In App. E.3, `L3180` and `L3219` write Brillouin-zone limits `[-π, π]` instead of `[-π/a, π/a]`; `L3195` writes `-W(λ_n - λ_n⁻¹)` instead of `-W(λ_n + λ_n⁻¹)`; `L3243`–`3249` keep `+i E_n u / ℏ` instead of `-i E_n u / ℏ` under `t' = -u`. In `eq1200` (`L2361`), the resonant projector is biorthogonal `|ψ_n⟩⟨ψ̃_n|` rather than Hermitian `|ψ_n⟩⟨ψ_n|`, and the scalar mode amplitude `χ_n(t)` has no stray `a / (π i)` outside `χ_n(t)`.
    - **Disproofs**: `erratum_L3180_interval_disproof`, `erratum_L3195_energy_sign_disproof`, `erratum_L3219_bessel_limits_disproof`, `erratum_L3243_sign_disproof`, `erratum_eq1200_projector_disproof`, and `erratum_eq1200_prefactor_disproof` (`BesselRepresentation.lean`).
    - **Repairs**: `chiMode_eq_bessel_split`, `bessel_laplace_halfline`, and `chiMode_eq_bessel`.

### Section 4: Non-Markovian Dynamics, Quantum Zeno Effect & Long-Time `t⁻³` Tail

12. **`RMP-Hatano-Ordonez.tex:2314` (`arXiv:2602.14105v1`) — Factor of `2π` in massless Dirac memory kernel**:
    - **Issue**: Integrating `exp(-i c k (t - τ) / ℏ)` over `k ∈ (-∞, ∞)` yields `(2π ℏ / c) δ(t - τ)` rather than `(ℏ / c) δ(t - τ)`.
    - **Disproof**: `Papers.arxiv_2602_14105.erratum_L2314_two_pi_disproof` (`NonMarkovianAsymptotics.lean`).
    - **Repair**: `Papers.arxiv_2602_14105.tendsto_diracCutoffKernel_integral`.

13. **`RMP-Hatano-Ordonez.tex:2347` (`arXiv:2602.14105v1`) — Dimensionless `w₁²` vs. `(W₁ / ℏ)²` in short-time Zeno decay**:
    - **Issue**: For the initial two-site state `(|0⟩ + |1⟩)/√2`, `P_s(t) = 1 - (W₁ / ℏ)² t² + O(t⁴)`, whereas `w₁ = W₁ / W` is dimensionless and differs when `W ≠ ℏ`.
    - **Disproof**: `Papers.arxiv_2602_14105.erratum_L2347_dimensionless_disproof` (`NonMarkovianAsymptotics.lean`).
    - **Repair**: `Papers.arxiv_2602_14105.survivalProb_even_shortTime_bound`.

14. **`RMP-Hatano-Ordonez.tex:2383` (`arXiv:2602.14105v1`) — Subscript typo `E_n` for `E₁` in crossover-time ratio**:
    - **Issue**: Evaluating the crossing time `t₀` of mode `n = 1` gives `t₀ = -(2 K₁ a - π) ℏ / E₁`, so the ratio contains `E₁` rather than `E_n` (which would leave `1 - E₁ / E_n ≠ 0`).
    - **Disproof**: `Papers.arxiv_2602_14105.erratum_L2383_subscript_disproof` (`NonMarkovianAsymptotics.lean`).
    - **Repair**: `Papers.arxiv_2602_14105.zenoTimeZeroCrossing_iff` and `Papers.arxiv_2602_14105.zenoNegTime_solves_zeroCrossing`.

15. **`RMP-Hatano-Ordonez.tex:2405` (`eq1420`) & `3299`, `3329`, `3341`, `3343` (`arXiv:2602.14105v1`) — Tail integral divergence and App. G saddle-point prefactors**:
    - **Issue**: In `eq1420`, rewriting `∫_0^t` as `∫_0^∞ - ∫_t^∞` diverges for resonant modes with `Im E_n < 0` because `exp(i E_n t' / ℏ)` grows exponentially as `t' → +∞` (and omits `(1 - λ_n²)⁻¹` at `t = 0`). In App. G, `eqG10` (`L3299`, `L3329`) omits `t` in the exponent `i W t (λ + λ⁻¹) / ℏ`; `L3341` has the opposite overall sign; and `L3343` omits `W` in the numerator `W / (E_n + 2 σ W)`.
    - **Disproofs**: `erratum_eq1420_tail_disproof`, `erratum_eqG10_missing_t_disproof`, `erratum_L3341_sign_disproof`, and `erratum_L3343_missing_W_disproof` (`LongTimeAsymptotics.lean`).
    - **Repair**: `Papers.arxiv_2602_14105.appG_saddle_point_exact`.
