module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Hyperbolic,
   Trigonometric and Periodic Solutions of Local and Nonlocal Fokas-Lennels Equations",
   arXiv:2609.29019 (v1), https://arxiv.org/abs/2609.29019. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29019.Defs
public import Papers.arxiv_2609_29019.LocalFLE

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nonlocal FLE and One-Parameter Generalized FLE Solutions (`arXiv:2609.29019v1`)

Formalizes Section 4 (even-amplitude and odd-amplitude traveling-wave reductions of the integrable
nonlocal Fokas–Lennels equation, odd-amplitude exact Solutions I–V, and non-definite parity
exclusion for Solutions XXV, XXVI, XXIX, and XXX) and Section 5 (traveling-wave reduction of the
one-parameter generalized Fokas–Lennels equation `u_{xt} = u - i σ |u|^{2n} u_x` and exact `A = 0`
Solutions I–IV) of:

* Avinash Khare and Avadh Saxena, *"Hyperbolic, Trigonometric and Periodic Solutions of Local and
  Nonlocal Fokas-Lennels Equations"*, `arXiv:2609.29019v1` (2026).

## Main declarations

* `Papers.arxiv_2609_29019.isNonlocalFLESolution_of_even_odd_phase`,
  `Papers.arxiv_2609_29019.isNonlocalFLESolution_of_odd_odd_phase`: parity bridges between
  nonlocal and local FLE traveling-wave solutions.
* `Papers.arxiv_2609_29019.nonlocalFLE_even_lift`: lifts even-amplitude `ϕ^6` solutions to
  solutions of the nonlocal FLE.
* `Papers.arxiv_2609_29019.nonlocalFLE_odd_reduction`: lifts odd-amplitude `A = 0` quintic
  solutions with sign-reversed `d₂` to solutions of the nonlocal FLE.
* `Papers.arxiv_2609_29019.nonlocalFLE_odd_sol1`, `nonlocalFLE_odd_sol2`,
  `nonlocalFLE_odd_sol3_cubic`, `nonlocalFLE_odd_sol3_not_phi6ZeroA`,
  `nonlocalFLE_odd_sol4`, `nonlocalFLE_odd_sol5`: odd-amplitude Solutions I–V of Section 4.2
  and their nonlocal FLE lifts.
* `Papers.arxiv_2609_29019.sol25_not_even_or_odd`, `sol26_not_even_or_odd`,
  `sol29_not_even_or_odd`, `sol30_not_even_or_odd`: proof that Solutions XXV, XXVI, XXIX, and XXX
  lack definite parity and therefore do not lift via the parity ansatz.
* `Papers.arxiv_2609_29019.genFLE_travelingWave_reduction`: traveling-wave reduction of the
  one-parameter generalized FLE to `IsGenPhiODESolution`.
* `Papers.arxiv_2609_29019.genFLE_zeroA_sol1` .. `genFLE_zeroA_sol4`,
  `Papers.arxiv_2609_29019.isGenFLESolution_zeroA_sol1` .. `isGenFLESolution_zeroA_sol4`:
  exact `A = 0` Solutions I–IV of Section 5.1 and their generalized FLE lifts.

## Source correspondence

* `esfle2.tex`:
  - Eqs. (`\ref{1a}`), (`\ref{5.1}`)–(`\ref{5.6}`): `isNonlocalFLESolution_of_even_odd_phase`,
    `nonlocalFLE_even_lift`.
  - Eqs. (`\ref{5.7}`)–(`\ref{5.11}`): `isNonlocalFLESolution_of_odd_odd_phase`,
    `nonlocalFLE_odd_reduction`.
  - Eqs. (`\ref{5.12}`)–(`\ref{5.21}`): `nonlocalFLE_odd_sol1`, `nonlocalFLE_odd_sol2`,
    `nonlocalFLE_odd_sol3_cubic`, `nonlocalFLE_odd_sol4`, `nonlocalFLE_odd_sol5`.
  - Lines 1042–1045: `sol25_not_even_or_odd`, `sol26_not_even_or_odd`,
    `sol29_not_even_or_odd`, `sol30_not_even_or_odd`.
  - Eqs. (`\ref{1b}`), (`\ref{6.2}`)–(`\ref{6.7}`): `genFLE_travelingWave_reduction`.
  - Eqs. (`\ref{6.10}`)–(`\ref{6.17}`): `genFLE_zeroA_sol1` .. `genFLE_zeroA_sol4`,
    `genFLE_zeroA_sol2_zero_eq_sol1`.

## Formalization Notes

* In Eq. (`\ref{5.13}`), `esfle2.tex` omits a factor of `2` in `(1-|B|) d_2 A^2 = 2(2|B|+1)\beta^2`;
  `nonlocalFLE_odd_sol1` uses the exact coefficient `2 * (2 * |B| + 1) * β ^ 2`.
* In Eq. (`\ref{5.16}`)–(`\ref{5.17}`), `esfle2.tex` lists `\phi(y) = A y / (B + y^2)` as a
  solution of the quintic ODE (`\ref{5.10}`); `nonlocalFLE_odd_sol3_cubic` records its exact
  second derivative `\phi''(y) = 2 A y (y^2 - 3 B) / (B + y^2)^3`, and
  `nonlocalFLE_odd_sol3_not_phi6ZeroA` proves it solves neither `IsPhi6ZeroAODESolution` nor
  `IsCubicPhiODESolution` for any nonzero amplitude `A ≠ 0` and `B > 0`.
* In Eq. (`\ref{5.19}`), `esfle2.tex` prints `(B+1) c_1 A^4 = -3 B (B-1)\beta^2` instead of
  `-3 B^2 \beta^2`; `nonlocalFLE_odd_sol4` uses `-(3 * B ^ 2 * β ^ 2)`.
* In Eq. (`\ref{5.21}`), `esfle2.tex` omits `(B+1)` on the left and prints `1` for `m` on the
  right of `(B+1) c_1 A^4 = -3 B [(1-m)B - m]\beta^2`; `nonlocalFLE_odd_sol5` uses the exact
  relation.
* In Eq. (`\ref{6.4}`), `esfle2.tex` prints `\phi(y)` for `\phi'(y)` on the final term, and in
  Eq. (`\ref{6.5}`) prints `4 v` instead of `2(n+1) v` in the denominator of `\sigma \phi^{2n}`;
  `genFLE_travelingWave_reduction` uses the consistent integrating factor `2 * (n + 1) * v`.
* In Eq. (`\ref{6.17}`), `esfle2.tex` prints `-(B n + n + 1)/n^2` instead of `-(2n + 1) B / n^2`
  for `c_1 A^{4n}`; `genFLE_zeroA_sol4` uses `-((2 * n + 1) * B / n ^ 2)`.
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Section 4: Parity Reductions of the Integrable Nonlocal FLE -/

private theorem integral_zero_odd_of_even {f : ℝ → ℝ} (hf : ∀ y : ℝ, f (-y) = f y) (y : ℝ) :
    (∫ s in (0 : ℝ)..(-y), f s) = -(∫ s in (0 : ℝ)..y, f s) := by
  have hcomp := intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := y)
  simp only [hf, neg_zero] at hcomp
  rw [intervalIntegral.integral_symm 0 (-y)] at hcomp
  have h1 : (∫ s in (0 : ℝ)..(-y), f s) = (∫ x in (0 : ℝ)..(-y), f x) := rfl
  have h2 : (∫ s in (0 : ℝ)..y, f s) = (∫ x in (0 : ℝ)..y, f x) := rfl
  linarith

private theorem travelingWaveAnsatz_mirror_mul_even {k ω v : ℝ} {ϕ θ : ℝ → ℝ}
    (hϕ : ∀ y : ℝ, ϕ (-y) = ϕ y) (hθ : ∀ y : ℝ, θ (-y) = -θ y) (x t : ℝ) :
    travelingWaveAnsatz k ω v ϕ θ (-x) (-t) * travelingWaveAnsatz k ω v ϕ θ x t =
      ((Complex.normSq (travelingWaveAnsatz k ω v ϕ θ x t) : ℝ) : ℂ) := by
  rw [normSq_travelingWaveAnsatz, travelingWaveAnsatz_apply, travelingWaveAnsatz_apply]
  have hy : -x - v * -t = -(x - v * t) := by ring
  have hψ : k * -x - ω * -t + θ (-(x - v * t)) = -(k * x - ω * t + θ (x - v * t)) := by
    rw [hθ]
    ring
  rw [hy, hϕ, hψ]
  have hexp :
      Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ) +
          Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  calc
    (ϕ (x - v * t) : ℂ) *
        Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
        ((ϕ (x - v * t) : ℂ) *
          Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))) =
      ((ϕ (x - v * t) : ℂ) * (ϕ (x - v * t) : ℂ)) *
        (Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))) := by ring
    _ = ((ϕ (x - v * t) ^ 2 : ℝ) : ℂ) * 1 := by
      rw [hexp]
      push_cast
      ring
    _ = ((ϕ (x - v * t) ^ 2 : ℝ) : ℂ) := mul_one _

private theorem travelingWaveAnsatz_mirror_mul_odd {k ω v : ℝ} {ϕ θ : ℝ → ℝ}
    (hϕ : ∀ y : ℝ, ϕ (-y) = -ϕ y) (hθ : ∀ y : ℝ, θ (-y) = -θ y) (x t : ℝ) :
    travelingWaveAnsatz k ω v ϕ θ (-x) (-t) * travelingWaveAnsatz k ω v ϕ θ x t =
      -((Complex.normSq (travelingWaveAnsatz k ω v ϕ θ x t) : ℝ) : ℂ) := by
  rw [normSq_travelingWaveAnsatz, travelingWaveAnsatz_apply, travelingWaveAnsatz_apply]
  have hy : -x - v * -t = -(x - v * t) := by ring
  have hψ : k * -x - ω * -t + θ (-(x - v * t)) = -(k * x - ω * t + θ (x - v * t)) := by
    rw [hθ]
    ring
  rw [hy, hϕ, hψ]
  have hexp :
      Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero :
        Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ) +
          Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ) = 0 := by
      push_cast
      ring
    rw [hzero, Complex.exp_zero]
  calc
    ((-ϕ (x - v * t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
        ((ϕ (x - v * t) : ℂ) *
          Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))) =
      (((-ϕ (x - v * t) : ℝ) : ℂ) * (ϕ (x - v * t) : ℂ)) *
        (Complex.exp (Complex.I * ((-(k * x - ω * t + θ (x - v * t)) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((k * x - ω * t + θ (x - v * t) : ℝ) : ℂ))) := by ring
    _ = -((ϕ (x - v * t) ^ 2 : ℝ) : ℂ) * 1 := by
      rw [hexp]
      push_cast
      ring
    _ = -((ϕ (x - v * t) ^ 2 : ℝ) : ℂ) := mul_one _

/-- When `ϕ` is even and `θ` is odd, `u(-x, -t) u(x, t) = |u(x, t)|^2`, so `travelingWaveAnsatz`
solves the nonlocal FLE if and only if it solves the local FLE. -/
theorem isNonlocalFLESolution_of_even_odd_phase {σ k ω v : ℝ} {ϕ θ : ℝ → ℝ}
    (hϕ : ∀ y : ℝ, ϕ (-y) = ϕ y) (hθ : ∀ y : ℝ, θ (-y) = -θ y) :
    IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) ↔
      IsLocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
  rw [isNonlocalFLESolution_def, isLocalFLESolution_def]
  refine exists₂_congr fun ux uxt ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x t ↦ ?_
  rw [show Complex.I * (σ : ℂ) * travelingWaveAnsatz k ω v ϕ θ (-x) (-t) *
      travelingWaveAnsatz k ω v ϕ θ x t * ux x t =
    Complex.I * (σ : ℂ) * (travelingWaveAnsatz k ω v ϕ θ (-x) (-t) *
      travelingWaveAnsatz k ω v ϕ θ x t) * ux x t by ring]
  rw [travelingWaveAnsatz_mirror_mul_even hϕ hθ x t]

/-- When `ϕ` is odd and `θ` is odd, `u(-x, -t) u(x, t) = -|u(x, t)|^2`, so `travelingWaveAnsatz`
solves the nonlocal FLE with parameter `σ` if and only if it solves the local FLE with `-σ`. -/
theorem isNonlocalFLESolution_of_odd_odd_phase {σ k ω v : ℝ} {ϕ θ : ℝ → ℝ}
    (hϕ : ∀ y : ℝ, ϕ (-y) = -ϕ y) (hθ : ∀ y : ℝ, θ (-y) = -θ y) :
    IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) ↔
      IsLocalFLESolution (-σ) (travelingWaveAnsatz k ω v ϕ θ) := by
  rw [isNonlocalFLESolution_def, isLocalFLESolution_def]
  refine exists₂_congr fun ux uxt ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun x t ↦ ?_
  rw [show Complex.I * (σ : ℂ) * travelingWaveAnsatz k ω v ϕ θ (-x) (-t) *
      travelingWaveAnsatz k ω v ϕ θ x t * ux x t =
    Complex.I * (σ : ℂ) * (travelingWaveAnsatz k ω v ϕ θ (-x) (-t) *
      travelingWaveAnsatz k ω v ϕ θ x t) * ux x t by ring]
  rw [travelingWaveAnsatz_mirror_mul_odd hϕ hθ x t]
  push_cast
  ring_nf

/-- **Possibility I** (`\ref{5.4}`–`\ref{5.6}`): any nowhere-vanishing even solution `ϕ` of the
`ϕ^6`-type amplitude ODE with coefficients `fleCoeff₁`–`fleCoeff₄` lifts to a classical
solution of the integrable nonlocal FLE with an odd phase `θ`. -/
theorem nonlocalFLE_even_lift {σ k ω v A : ℝ} (hσ : σ ^ 2 = 1) (hv : v ≠ 0)
    {ϕ : ℝ → ℝ} (hϕ0 : ∀ y : ℝ, ϕ y ≠ 0) (hϕ_even : ∀ y : ℝ, ϕ (-y) = ϕ y)
    (hODE : IsPhi6ODESolution (fleCoeff₁ v) (fleCoeff₂ σ k ω v)
      (fleCoeff₃ σ k ω v A) (fleCoeff₄ v A) ϕ) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
  rcases (isPhi6ODESolution_def _ _ _ _ _).mp hODE with ⟨ϕ', ϕ'', hϕ', hϕ'', heq⟩
  let θ' : ℝ → ℝ := fun y ↦
    σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕ y ^ 2)
  let θ'' : ℝ → ℝ := fun y ↦
    σ * ϕ y * ϕ' y / (2 * v) - 2 * A * ϕ' y / (v * ϕ y ^ 3)
  have ⟨hθ'', hImag⟩ := localFLE_phase_integrating_factor (σ := σ) (k := k) (ω := ω)
    (A := A) hv hϕ0 hϕ'
  have hϕ_cont : Continuous ϕ := continuous_iff_continuousAt.mpr fun y ↦ (hϕ' y).continuousAt
  have hθ'_cont : Continuous θ' := by
    dsimp [θ']
    fun_prop (disch := intro y; exact mul_ne_zero hv (pow_ne_zero 2 (hϕ0 y)))
  let θ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, θ' s
  have hθ' : ∀ y : ℝ, HasDerivAt θ (θ' y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hθ'_cont.intervalIntegrable 0 y)
      (hθ'_cont.stronglyMeasurableAtFilter _ _) hθ'_cont.continuousAt
  have hθ'_even : ∀ y : ℝ, θ' (-y) = θ' y := by
    intro y
    dsimp [θ']
    rw [hϕ_even y]
  have hθ_odd : ∀ y : ℝ, θ (-y) = -θ y := fun y ↦ integral_zero_odd_of_even hθ'_even y
  refine ⟨θ, (isNonlocalFLESolution_of_even_odd_phase hϕ_even hθ_odd).mpr ?_⟩
  refine isLocalFLESolution_of_ode hϕ' hϕ'' hθ' hθ'' ?_ hImag
  intro y
  exact (localFLE_reduced_ode hσ hv (hϕ0 y) rfl).mpr (heq y)

/-- **Possibility II** (`\ref{5.7}`–`\ref{5.11}`): any odd solution `ϕ` of the `A = 0` quintic
amplitude ODE with modified cubic coefficient `nonlocalCoeff₂ σ k ω v` lifts to a classical
solution of the integrable nonlocal FLE without requiring `ϕ(y) ≠ 0`. -/
theorem nonlocalFLE_odd_reduction {σ k ω v : ℝ} (hσ : σ ^ 2 = 1) (hv : v ≠ 0)
    {ϕ : ℝ → ℝ} (hϕ_odd : ∀ y : ℝ, ϕ (-y) = -ϕ y)
    (hODE : IsPhi6ZeroAODESolution (fleCoeff₁ v) (nonlocalCoeff₂ σ k ω v)
      (fleCoeff₃ σ k ω v 0) ϕ) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
  rcases (isPhi6ZeroAODESolution_def _ _ _ _).mp hODE with ⟨ϕ', ϕ'', hϕ', hϕ'', heq⟩
  let θ' : ℝ → ℝ := fun y ↦ -σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v)
  let θ'' : ℝ → ℝ := fun y ↦ -σ * ϕ y * ϕ' y / (2 * v)
  have hθ'' : ∀ y : ℝ, HasDerivAt θ' (θ'' y) y := by
    intro y
    have hsq : HasDerivAt (fun t ↦ ϕ t ^ 2) (2 * ϕ y ^ 1 * ϕ' y) y := (hϕ' y).pow 2
    have h1 := ((hsq.const_mul (-σ)).div_const (4 * v)).sub_const ((ω + k * v) / (2 * v))
    refine h1.congr_deriv ?_
    dsimp [θ'']
    field_simp [hv]
    ring
  have hImag : ∀ y : ℝ,
      (-σ) * ϕ y ^ 2 * ϕ' y = v * ϕ y * θ'' y + (ω + k * v + 2 * v * θ' y) * ϕ' y := by
    intro y
    dsimp [θ', θ'']
    field_simp [hv]
    ring
  have hReal : ∀ y : ℝ,
      v * ϕ'' y = -(-σ) * (k + θ' y) * ϕ y ^ 3 + (k * ω - 1) * ϕ y +
        v * θ' y ^ 2 * ϕ y + (ω + v * k) * θ' y * ϕ y := by
    intro y
    have hy := heq y
    rw [fleCoeff₁_def, nonlocalCoeff₂_def, fleCoeff₃_def] at hy
    dsimp [θ']
    have hmul :
        (v * ϕ'' y - (-(-σ) * (k + (-σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v))) * ϕ y ^ 3 +
          (k * ω - 1) * ϕ y + v * (-σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v)) ^ 2 * ϕ y +
          (ω + v * k) * (-σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v)) * ϕ y)) *
          (16 * v ^ 2) = 0 := by
      rw [hy]
      field_simp [hv]
      ring_nf
      rw [hσ]
      ring
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
      (mul_ne_zero (by norm_num : (16 : ℝ) ≠ 0) (pow_ne_zero 2 hv)))
  have hϕ_cont : Continuous ϕ := continuous_iff_continuousAt.mpr fun y ↦ (hϕ' y).continuousAt
  have hθ'_cont : Continuous θ' := by
    dsimp [θ']
    fun_prop
  let θ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, θ' s
  have hθ' : ∀ y : ℝ, HasDerivAt θ (θ' y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hθ'_cont.intervalIntegrable 0 y)
      (hθ'_cont.stronglyMeasurableAtFilter _ _) hθ'_cont.continuousAt
  have hθ'_even : ∀ y : ℝ, θ' (-y) = θ' y := by
    intro y
    dsimp [θ']
    rw [hϕ_odd y]
    ring
  have hθ_odd : ∀ y : ℝ, θ (-y) = -θ y := fun y ↦ integral_zero_odd_of_even hθ'_even y
  refine ⟨θ, (isNonlocalFLESolution_of_odd_odd_phase hϕ_odd hθ_odd).mpr ?_⟩
  exact isLocalFLESolution_of_ode hϕ' hϕ'' hθ' hθ'' hReal hImag

/-! ### Section 4.2: Odd-Amplitude Exact Solutions I–V -/

/-- **Nonlocal Odd Solution I** (`\ref{5.12}`–`\ref{5.13}`): hyperbolic kink solution
`ϕ(y) = A sinh(β y) / √(B + cosh^2(β y))` (`-1 < B < 0`) of the `A = 0` quintic ODE. -/
theorem nonlocalFLE_odd_sol1 {A β B c₁ d₂ c₃ : ℝ}
    (hB0 : -1 < B) (hB1 : B < 0)
    (h3 : (1 - |B|) * c₃ = -((|B| + 2) * β ^ 2))
    (h2 : (1 - |B|) * d₂ * A ^ 2 = 2 * (2 * |B| + 1) * β ^ 2)
    (h1 : (1 - |B|) * c₁ * A ^ 4 = -(3 * |B| * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ d₂ c₃
      (fun y ↦ A * Real.sinh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2)) := by
  have habs : |B| = -B := abs_of_neg hB1
  have h1B : 1 - |B| ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cosh (β * y) ^ 2 := by
    intro y
    have hch : 1 ≤ Real.cosh (β * y) := Real.one_le_cosh (β * y)
    nlinarith
  let N : ℝ → ℝ := fun y ↦ Real.sinh (β * y)
  let N' : ℝ → ℝ := fun y ↦ β * Real.cosh (β * y)
  let N'' : ℝ → ℝ := fun y ↦ β ^ 2 * Real.sinh (β * y)
  let Q : ℝ → ℝ := fun y ↦ B + Real.cosh (β * y) ^ 2
  let Q' : ℝ → ℝ := fun y ↦ 2 * β * Real.sinh (β * y) * Real.cosh (β * y)
  let Q'' : ℝ → ℝ := fun y ↦ 2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2)
  have hN' : ∀ y : ℝ, HasDerivAt N (N' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine ((Real.hasDerivAt_sinh (β * y)).comp y hlin).congr_deriv ?_
    dsimp [N']
    ring
  have hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine (((Real.hasDerivAt_cosh (β * y)).comp y hlin).const_mul β).congr_deriv ?_
    dsimp [N'']
    ring
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hch := (Real.hasDerivAt_cosh (β * y)).comp y hlin
    refine ((hch.pow 2).const_add B).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsh := (Real.hasDerivAt_sinh (β * y)).comp y hlin
    have hch := (Real.hasDerivAt_cosh (β * y)).comp y hlin
    have hmul := (hsh.mul hch).const_mul (2 * β)
    have hfn : Q' = fun t ↦ 2 * β * (Real.sinh (β * t) * Real.cosh (β * t)) := by
      ext t
      dsimp [Q']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [Q'']
    ring
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos hN' hN'' hQ' hQ'' ?_
  intro y
  have hS2 : Real.sinh (β * y) ^ 2 = Real.cosh (β * y) ^ 2 - 1 := by
    linear_combination -Real.cosh_sq_sub_sinh_sq (β * y)
  dsimp [N, N', N'', Q, Q', Q'']
  have hmul :
      (4 * (β ^ 2 * Real.sinh (β * y)) * (B + Real.cosh (β * y) ^ 2) ^ 2 -
        4 * (β * Real.cosh (β * y)) * (2 * β * Real.sinh (β * y) * Real.cosh (β * y)) *
          (B + Real.cosh (β * y) ^ 2) -
        2 * Real.sinh (β * y) *
          (2 * β ^ 2 * (Real.cosh (β * y) ^ 2 + Real.sinh (β * y) ^ 2)) *
          (B + Real.cosh (β * y) ^ 2) +
        3 * Real.sinh (β * y) * (2 * β * Real.sinh (β * y) * Real.cosh (β * y)) ^ 2) *
        (1 - |B|) =
      (4 * Real.sinh (β * y) * (c₁ * A ^ 4 * Real.sinh (β * y) ^ 4 +
        d₂ * A ^ 2 * Real.sinh (β * y) ^ 2 * (B + Real.cosh (β * y) ^ 2) +
        c₃ * (B + Real.cosh (β * y) ^ 2) ^ 2)) * (1 - |B|) := by
    have hrhs :
        (4 * Real.sinh (β * y) * (c₁ * A ^ 4 * Real.sinh (β * y) ^ 4 +
          d₂ * A ^ 2 * Real.sinh (β * y) ^ 2 * (B + Real.cosh (β * y) ^ 2) +
          c₃ * (B + Real.cosh (β * y) ^ 2) ^ 2)) * (1 - |B|) =
        4 * Real.sinh (β * y) * (((1 - |B|) * c₁ * A ^ 4) * Real.sinh (β * y) ^ 4 +
          ((1 - |B|) * d₂ * A ^ 2) * Real.sinh (β * y) ^ 2 * (B + Real.cosh (β * y) ^ 2) +
          ((1 - |B|) * c₃) * (B + Real.cosh (β * y) ^ 2) ^ 2) := by ring
    rw [hrhs, h1, h2, h3, habs]
    have hpow : (2 * β * Real.sinh (β * y) * Real.cosh (β * y)) ^ 2 =
        4 * β ^ 2 * Real.sinh (β * y) ^ 2 * Real.cosh (β * y) ^ 2 := by ring
    have hsinh4 : Real.sinh (β * y) ^ 4 = (Real.cosh (β * y) ^ 2 - 1) ^ 2 := by
      rw [show Real.sinh (β * y) ^ 4 = (Real.sinh (β * y) ^ 2) ^ 2 by ring, hS2]
    rw [hpow, hsinh4, hS2]
    ring
  exact mul_right_cancel₀ h1B hmul

/-- **Nonlocal Odd Solution II** (`\ref{5.14}`–`\ref{5.15}`): algebraic kink solution
`ϕ(y) = A y / √(B + y^2)` (`B > 0`) of the `A = 0` quintic ODE. -/
theorem nonlocalFLE_odd_sol2 {A B c₁ d₂ c₃ : ℝ}
    (hB : 0 < B)
    (h3 : B * c₃ = -3)
    (h2 : B * d₂ * A ^ 2 = 6)
    (h1 : B * c₁ * A ^ 4 = -3) :
    IsPhi6ZeroAODESolution c₁ d₂ c₃ (fun y ↦ A * y / Real.sqrt (B + y ^ 2)) := by
  have hQ_pos : ∀ y : ℝ, 0 < B + y ^ 2 := fun y ↦ add_pos_of_pos_of_nonneg hB (sq_nonneg y)
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div (N := fun y ↦ y) (N' := fun _ ↦ 1)
    (N'' := fun _ ↦ 0) (Q := fun y ↦ B + y ^ 2) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2)
    hQ_pos (fun y ↦ hasDerivAt_id y) (fun _ ↦ hasDerivAt_const _ (1 : ℝ))
    (fun y ↦ (((hasDerivAt_id y).pow 2).const_add B).congr_deriv (by simp))
    (fun y ↦ ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring)) ?_
  intro y
  have hmul :
      (4 * 0 * (B + y ^ 2) ^ 2 - 4 * 1 * (2 * y) * (B + y ^ 2) -
        2 * y * 2 * (B + y ^ 2) + 3 * y * (2 * y) ^ 2) * B =
      (4 * y * (c₁ * A ^ 4 * y ^ 4 + d₂ * A ^ 2 * y ^ 2 * (B + y ^ 2) +
        c₃ * (B + y ^ 2) ^ 2)) * B := by
    have hrhs :
        (4 * y * (c₁ * A ^ 4 * y ^ 4 + d₂ * A ^ 2 * y ^ 2 * (B + y ^ 2) +
          c₃ * (B + y ^ 2) ^ 2)) * B =
        4 * y * ((B * c₁ * A ^ 4) * y ^ 4 + (B * d₂ * A ^ 2) * y ^ 2 * (B + y ^ 2) +
          (B * c₃) * (B + y ^ 2) ^ 2) := by ring
    rw [hrhs, h1, h2, h3]
    ring
  exact mul_right_cancel₀ hB.ne' hmul

/-- **Nonlocal Odd Solution III** (`\ref{5.16}`): rational pulse profile `ϕ(y) = A y / (B + y^2)`
(`B > 0`) is twice differentiable everywhere with second derivative
`ϕ''(y) = 2 A y (y^2 - 3 B) / (B + y^2)^3`. -/
theorem nonlocalFLE_odd_sol3_cubic {A B : ℝ} (hB : 0 < B) :
    ∃ ϕ' ϕ'' : ℝ → ℝ,
      (∀ y : ℝ, HasDerivAt (fun t ↦ A * t / (B + t ^ 2)) (ϕ' y) y) ∧
      (∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y) ∧
      (∀ y : ℝ, ϕ'' y = 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3) := by
  have hQ_ne : ∀ y : ℝ, B + y ^ 2 ≠ 0 := fun y ↦
    (add_pos_of_pos_of_nonneg hB (sq_nonneg y)).ne'
  let ϕ' : ℝ → ℝ := fun y ↦ A * (B - y ^ 2) / (B + y ^ 2) ^ 2
  let ϕ'' : ℝ → ℝ := fun y ↦ 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3
  refine ⟨ϕ', ϕ'', ?_, ?_, fun _ ↦ rfl⟩
  · intro y
    have hnum : HasDerivAt (fun t ↦ A * t) (A * 1) y := (hasDerivAt_id y).const_mul A
    have hden : HasDerivAt (fun t ↦ B + t ^ 2) (2 * y) y :=
      (((hasDerivAt_id y).pow 2).const_add B).congr_deriv (by simp)
    refine (hnum.div hden (hQ_ne y)).congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ']
    field_simp [hQ0]
    ring
  · intro y
    have hnum : HasDerivAt (fun t ↦ A * (B - t ^ 2)) (A * -(2 * y)) y :=
      ((((hasDerivAt_id y).pow 2).const_sub B).const_mul A).congr_deriv (by simp)
    have hden1 : HasDerivAt (fun t ↦ B + t ^ 2) (2 * y) y :=
      (((hasDerivAt_id y).pow 2).const_add B).congr_deriv (by simp)
    have hden : HasDerivAt (fun t ↦ (B + t ^ 2) ^ 2) (2 * (B + y ^ 2) * (2 * y)) y :=
      (hden1.pow 2).congr_deriv (by ring)
    refine (hnum.div hden (pow_ne_zero 2 (hQ_ne y))).congr_deriv ?_
    have hQ0 := hQ_ne y
    dsimp [ϕ'']
    field_simp [hQ0]
    ring

/-- **Source Erratum Verification for Odd Solution III** (`\ref{5.16}`–`\ref{5.17}`): for any
`A ≠ 0` and `B > 0`, `ϕ(y) = A y / (B + y^2)` is neither a solution of `IsPhi6ZeroAODESolution`
nor a solution of `IsCubicPhiODESolution` for any constant coefficients. -/
theorem nonlocalFLE_odd_sol3_not_phi6ZeroA {A B : ℝ} (hA : A ≠ 0) (hB : 0 < B) :
    (∀ c₁ d₂ c₃ : ℝ, ¬IsPhi6ZeroAODESolution c₁ d₂ c₃ (fun y ↦ A * y / (B + y ^ 2))) ∧
    (∀ c₁ c₂ c₃ : ℝ, ¬IsCubicPhiODESolution c₁ c₂ c₃ (fun y ↦ A * y / (B + y ^ 2))) := by
  obtain ⟨ϕ', ϕ'', hϕ', hϕ'', hϕ''_eq⟩ := nonlocalFLE_odd_sol3_cubic (A := A) hB
  have hB_ne : B ≠ 0 := hB.ne'
  have hs_pos : 0 < Real.sqrt B := Real.sqrt_pos.mpr hB
  have hs_ne : Real.sqrt B ≠ 0 := hs_pos.ne'
  have hs_sq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB.le
  refine ⟨?_, ?_⟩
  · intro c₁ d₂ c₃ hODE
    rcases (isPhi6ZeroAODESolution_def _ _ _ _).mp hODE with ⟨ψ', ψ'', hψ', hψ'', heq⟩
    have hval : ∀ y : ℝ, 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3 =
        c₁ * (A * y / (B + y ^ 2)) ^ 5 + d₂ * (A * y / (B + y ^ 2)) ^ 3 +
          c₃ * (A * y / (B + y ^ 2)) := by
      intro y
      have h1 : ψ' = ϕ' := funext fun t ↦ (hψ' t).unique (hϕ' t)
      have h2 : ψ'' y = ϕ'' y := (hψ'' y).unique (h1 ▸ hϕ'' y)
      rw [← hϕ''_eq y, ← h2, heq y]
    have hk : ∀ k : ℝ, k ≠ 0 →
        2 * k * (k ^ 2 - 3) / ((k ^ 2 + 1) ^ 3 * B ^ 2) =
          c₁ * A ^ 4 * k ^ 5 / ((k ^ 2 + 1) ^ 5 * B ^ 3) +
          d₂ * A ^ 2 * k ^ 3 / ((k ^ 2 + 1) ^ 3 * B ^ 2) +
          c₃ * k / ((k ^ 2 + 1) * B) := by
      intro k _
      have hy := hval (k * Real.sqrt B)
      have hden : B + (k * Real.sqrt B) ^ 2 = (k ^ 2 + 1) * B := by
        calc
          B + (k * Real.sqrt B) ^ 2 = B + k ^ 2 * Real.sqrt B ^ 2 := by ring
          _ = (k ^ 2 + 1) * B := by rw [hs_sq]; ring
      have hnum : (k * Real.sqrt B) ^ 2 - 3 * B = (k ^ 2 - 3) * B := by
        calc
          (k * Real.sqrt B) ^ 2 - 3 * B = k ^ 2 * Real.sqrt B ^ 2 - 3 * B := by ring
          _ = (k ^ 2 - 3) * B := by rw [hs_sq]; ring
      rw [hden, hnum] at hy
      have hk1 : k ^ 2 + 1 ≠ 0 := by nlinarith
      have hmul :
          (2 * A * (k * Real.sqrt B) * ((k ^ 2 - 3) * B) / ((k ^ 2 + 1) * B) ^ 3) *
            ((k ^ 2 + 1) ^ 5 * B ^ 3) =
          (c₁ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 5 +
            d₂ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 3 +
            c₃ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B))) *
            ((k ^ 2 + 1) ^ 5 * B ^ 3) := by rw [hy]
      have h1' :
          (2 * A * (k * Real.sqrt B) * ((k ^ 2 - 3) * B) / ((k ^ 2 + 1) * B) ^ 3) *
            ((k ^ 2 + 1) ^ 5 * B ^ 3) =
          A * Real.sqrt B * (2 * k * (k ^ 2 - 3) * (k ^ 2 + 1) ^ 2 * B) := by
        field_simp [hk1, hB_ne]
      have h2' :
          (c₁ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 5 +
            d₂ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 3 +
            c₃ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B))) *
            ((k ^ 2 + 1) ^ 5 * B ^ 3) =
          A * Real.sqrt B * (c₁ * A ^ 4 * k ^ 5 * (Real.sqrt B ^ 2) ^ 2 / B ^ 2 +
            d₂ * A ^ 2 * k ^ 3 * (k ^ 2 + 1) ^ 2 * (Real.sqrt B ^ 2) +
            c₃ * k * (k ^ 2 + 1) ^ 4 * B ^ 2) := by
        field_simp [hk1, hB_ne]
      rw [h1', h2', hs_sq] at hmul
      have hcancel := mul_left_cancel₀ (mul_ne_zero hA hs_ne) hmul
      field_simp [hk1, hB_ne] at hcancel ⊢
      linarith
    have e1 := hk 1 one_ne_zero
    have e2 := hk 2 two_ne_zero
    have e3 := hk 3 (by norm_num)
    have e4 := hk 4 (by norm_num)
    ring_nf at e1 e2 e3 e4
    have hBinv2 : 0 < B⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hB)
    linarith
  · intro c₁ c₂ c₃ hODE
    rcases (isCubicPhiODESolution_def _ _ _ _).mp hODE with ⟨ψ', ψ'', hψ', hψ'', heq⟩
    have hval : ∀ y : ℝ, 2 * A * y * (y ^ 2 - 3 * B) / (B + y ^ 2) ^ 3 =
        c₁ * (A * y / (B + y ^ 2)) ^ 3 + c₂ * (A * y / (B + y ^ 2)) ^ 2 +
          c₃ * (A * y / (B + y ^ 2)) := by
      intro y
      have h1 : ψ' = ϕ' := funext fun t ↦ (hψ' t).unique (hϕ' t)
      have h2 : ψ'' y = ϕ'' y := (hψ'' y).unique (h1 ▸ hϕ'' y)
      rw [← hϕ''_eq y, ← h2, heq y]
    have hc₂ : c₂ = 0 := by
      have hp := hval (Real.sqrt B)
      have hn := hval (-Real.sqrt B)
      have hden : B + Real.sqrt B ^ 2 = 2 * B := by rw [hs_sq]; ring
      have hden' : B + (-Real.sqrt B) ^ 2 = 2 * B := by rw [neg_sq, hs_sq]; ring
      rw [hden] at hp
      rw [hden'] at hn
      have hsum : 2 * c₂ * (A * Real.sqrt B / (2 * B)) ^ 2 = 0 := by
        have hsum' :
            (c₁ * (A * Real.sqrt B / (2 * B)) ^ 3 + c₂ * (A * Real.sqrt B / (2 * B)) ^ 2 +
              c₃ * (A * Real.sqrt B / (2 * B))) +
            (c₁ * (A * -Real.sqrt B / (2 * B)) ^ 3 + c₂ * (A * -Real.sqrt B / (2 * B)) ^ 2 +
              c₃ * (A * -Real.sqrt B / (2 * B))) =
            2 * A * Real.sqrt B * (Real.sqrt B ^ 2 - 3 * B) / (2 * B) ^ 3 +
            2 * A * -Real.sqrt B * ((-Real.sqrt B) ^ 2 - 3 * B) / (2 * B) ^ 3 := by
          rw [← hp, ← hn]
        linear_combination hsum'
      have hne : (A * Real.sqrt B / (2 * B)) ^ 2 ≠ 0 :=
        pow_ne_zero 2 (div_ne_zero (mul_ne_zero hA hs_ne) (mul_ne_zero two_ne_zero hB_ne))
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hsum).resolve_right hne)).resolve_left two_ne_zero
    have hk : ∀ k : ℝ,
        2 * k * (k ^ 2 - 3) / ((k ^ 2 + 1) ^ 3 * B ^ 2) =
          c₁ * A ^ 2 * k ^ 3 / ((k ^ 2 + 1) ^ 3 * B ^ 2) +
          c₃ * k / ((k ^ 2 + 1) * B) := by
      intro k
      have hy := hval (k * Real.sqrt B)
      rw [hc₂, zero_mul, add_zero] at hy
      have hden : B + (k * Real.sqrt B) ^ 2 = (k ^ 2 + 1) * B := by
        calc
          B + (k * Real.sqrt B) ^ 2 = B + k ^ 2 * Real.sqrt B ^ 2 := by ring
          _ = (k ^ 2 + 1) * B := by rw [hs_sq]; ring
      have hnum : (k * Real.sqrt B) ^ 2 - 3 * B = (k ^ 2 - 3) * B := by
        calc
          (k * Real.sqrt B) ^ 2 - 3 * B = k ^ 2 * Real.sqrt B ^ 2 - 3 * B := by ring
          _ = (k ^ 2 - 3) * B := by rw [hs_sq]; ring
      rw [hden, hnum] at hy
      have hk1 : k ^ 2 + 1 ≠ 0 := by nlinarith
      have hmul :
          (2 * A * (k * Real.sqrt B) * ((k ^ 2 - 3) * B) / ((k ^ 2 + 1) * B) ^ 3) *
            ((k ^ 2 + 1) ^ 3 * B ^ 2) =
          (c₁ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 3 +
            c₃ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B))) *
            ((k ^ 2 + 1) ^ 3 * B ^ 2) := by rw [hy]
      have h1' :
          (2 * A * (k * Real.sqrt B) * ((k ^ 2 - 3) * B) / ((k ^ 2 + 1) * B) ^ 3) *
            ((k ^ 2 + 1) ^ 3 * B ^ 2) =
          A * Real.sqrt B * (2 * k * (k ^ 2 - 3)) := by
        field_simp [hk1, hB_ne]
      have h2' :
          (c₁ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B)) ^ 3 +
            c₃ * (A * (k * Real.sqrt B) / ((k ^ 2 + 1) * B))) *
            ((k ^ 2 + 1) ^ 3 * B ^ 2) =
          A * Real.sqrt B * (c₁ * A ^ 2 * k ^ 3 * (Real.sqrt B ^ 2) / B +
            c₃ * k * (k ^ 2 + 1) ^ 2 * B) := by
        field_simp [hk1, hB_ne]
      rw [h1', h2', hs_sq] at hmul
      have hcancel := mul_left_cancel₀ (mul_ne_zero hA hs_ne) hmul
      field_simp [hk1, hB_ne] at hcancel ⊢
      linarith
    have e1 := hk 1
    have e2 := hk 2
    have e3 := hk 3
    ring_nf at e1 e2 e3
    have hBinv2 : 0 < B⁻¹ ^ 2 := sq_pos_of_pos (inv_pos.mpr hB)
    linarith

/-- **Nonlocal Odd Solution IV** (`\ref{5.18}`–`\ref{5.19}`): trigonometric kink solution
`ϕ(y) = A sin(β y) / √(1 + B cos^2(β y))` (`B > 1`) of the `A = 0` quintic ODE. -/
theorem nonlocalFLE_odd_sol4 {A β B c₁ d₂ c₃ : ℝ}
    (hB : 1 < B)
    (h3 : (B + 1) * c₃ = (2 * B - 1) * β ^ 2)
    (h2 : (B + 1) * d₂ * A ^ 2 = -(2 * B * (2 - B) * β ^ 2))
    (h1 : (B + 1) * c₁ * A ^ 4 = -(3 * B ^ 2 * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ d₂ c₃
      (fun y ↦ A * Real.sin (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2)) := by
  have hB1 : B + 1 ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * Real.cos (β * y) ^ 2 := fun y ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) (sq_nonneg _))
  let N : ℝ → ℝ := fun y ↦ Real.sin (β * y)
  let N' : ℝ → ℝ := fun y ↦ β * Real.cos (β * y)
  let N'' : ℝ → ℝ := fun y ↦ -β ^ 2 * Real.sin (β * y)
  let Q : ℝ → ℝ := fun y ↦ 1 + B * Real.cos (β * y) ^ 2
  let Q' : ℝ → ℝ := fun y ↦ -2 * B * β * Real.sin (β * y) * Real.cos (β * y)
  let Q'' : ℝ → ℝ := fun y ↦ -2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2)
  have hN' : ∀ y : ℝ, HasDerivAt N (N' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine ((Real.hasDerivAt_sin (β * y)).comp y hlin).congr_deriv ?_
    dsimp [N']
    ring
  have hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine (((Real.hasDerivAt_cos (β * y)).comp y hlin).const_mul β).congr_deriv ?_
    dsimp [N'']
    ring
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcs := (Real.hasDerivAt_cos (β * y)).comp y hlin
    refine (((hcs.pow 2).const_mul B).const_add 1).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (Real.hasDerivAt_sin (β * y)).comp y hlin
    have hcs := (Real.hasDerivAt_cos (β * y)).comp y hlin
    have hmul := (hsn.mul hcs).const_mul (-2 * B * β)
    have hfn : Q' = fun t ↦ -2 * B * β * (Real.sin (β * t) * Real.cos (β * t)) := by
      ext t
      dsimp [Q']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [Q'']
    ring
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos hN' hN'' hQ' hQ'' ?_
  intro y
  have hS2 : Real.sin (β * y) ^ 2 = 1 - Real.cos (β * y) ^ 2 := by
    linear_combination Real.sin_sq_add_cos_sq (β * y)
  dsimp [N, N', N'', Q, Q', Q'']
  have hmul :
      (4 * (-β ^ 2 * Real.sin (β * y)) * (1 + B * Real.cos (β * y) ^ 2) ^ 2 -
        4 * (β * Real.cos (β * y)) * (-2 * B * β * Real.sin (β * y) * Real.cos (β * y)) *
          (1 + B * Real.cos (β * y) ^ 2) -
        2 * Real.sin (β * y) *
          (-2 * B * β ^ 2 * (Real.cos (β * y) ^ 2 - Real.sin (β * y) ^ 2)) *
          (1 + B * Real.cos (β * y) ^ 2) +
        3 * Real.sin (β * y) * (-2 * B * β * Real.sin (β * y) * Real.cos (β * y)) ^ 2) *
        (B + 1) =
      (4 * Real.sin (β * y) * (c₁ * A ^ 4 * Real.sin (β * y) ^ 4 +
        d₂ * A ^ 2 * Real.sin (β * y) ^ 2 * (1 + B * Real.cos (β * y) ^ 2) +
        c₃ * (1 + B * Real.cos (β * y) ^ 2) ^ 2)) * (B + 1) := by
    have hrhs :
        (4 * Real.sin (β * y) * (c₁ * A ^ 4 * Real.sin (β * y) ^ 4 +
          d₂ * A ^ 2 * Real.sin (β * y) ^ 2 * (1 + B * Real.cos (β * y) ^ 2) +
          c₃ * (1 + B * Real.cos (β * y) ^ 2) ^ 2)) * (B + 1) =
        4 * Real.sin (β * y) * (((B + 1) * c₁ * A ^ 4) * Real.sin (β * y) ^ 4 +
          ((B + 1) * d₂ * A ^ 2) * Real.sin (β * y) ^ 2 * (1 + B * Real.cos (β * y) ^ 2) +
          ((B + 1) * c₃) * (1 + B * Real.cos (β * y) ^ 2) ^ 2) := by ring
    rw [hrhs, h1, h2, h3]
    have hpow : (-2 * B * β * Real.sin (β * y) * Real.cos (β * y)) ^ 2 =
        4 * B ^ 2 * β ^ 2 * Real.sin (β * y) ^ 2 * Real.cos (β * y) ^ 2 := by ring
    have hsin4 : Real.sin (β * y) ^ 4 = (1 - Real.cos (β * y) ^ 2) ^ 2 := by
      rw [show Real.sin (β * y) ^ 4 = (Real.sin (β * y) ^ 2) ^ 2 by ring, hS2]
    rw [hpow, hsin4, hS2]
    ring
  exact mul_right_cancel₀ hB1 hmul

/-- **Nonlocal Odd Solution V** (`\ref{5.20}`–`\ref{5.21}`): periodic Jacobi elliptic kink
solution `ϕ(y) = A sn(β y, m) / √(1 + B cn^2(β y, m))` (`0 ≤ m < 1`, `B > 1 / (1 - m)`)
of the `A = 0` quintic ODE. -/
theorem nonlocalFLE_odd_sol5 {A m β B c₁ d₂ c₃ : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : 1 / (1 - m) < B)
    (h3 : (B + 1) * c₃ = ((2 - m) * B - (1 + m)) * β ^ 2)
    (h2 : (B + 1) * d₂ * A ^ 2 = -(2 * ((2 * B - m) - (1 - m) * B ^ 2) * β ^ 2))
    (h1 : (B + 1) * c₁ * A ^ 4 = -(3 * B * ((1 - m) * B - m) * β ^ 2)) :
    IsPhi6ZeroAODESolution c₁ d₂ c₃
      (fun y ↦ A * jSn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) := by
  have hm_pos : 0 < 1 - m := sub_pos.mpr hm1
  have hB_gt1 : 1 < B := by
    have h1le : 1 ≤ 1 / (1 - m) := (one_le_div hm_pos).mpr (by linarith)
    linarith
  have hB1 : B + 1 ≠ 0 := by linarith
  have hQ_pos : ∀ y : ℝ, 0 < 1 + B * jCn m (β * y) ^ 2 := fun y ↦
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (by linarith) (sq_nonneg _))
  let N : ℝ → ℝ := fun y ↦ jSn m (β * y)
  let N' : ℝ → ℝ := fun y ↦ β * jCn m (β * y) * jDn m (β * y)
  let N'' : ℝ → ℝ := fun y ↦
    -β ^ 2 * jSn m (β * y) * (jDn m (β * y) ^ 2 + m * jCn m (β * y) ^ 2)
  let Q : ℝ → ℝ := fun y ↦ 1 + B * jCn m (β * y) ^ 2
  let Q' : ℝ → ℝ := fun y ↦ -2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)
  let Q'' : ℝ → ℝ := fun y ↦
    -2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
      jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2)
  have hN' : ∀ y : ℝ, HasDerivAt N (N' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    refine ((hasDerivAt_jSn m (β * y)).comp y hlin).congr_deriv ?_
    dsimp [N']
    ring
  have hN'' : ∀ y : ℝ, HasDerivAt N' (N'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    have hmul := (hcn.mul hdn).const_mul β
    have hfn : N' = fun t ↦ β * (jCn m (β * t) * jDn m (β * t)) := by
      ext t
      dsimp [N']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [N'']
    ring
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    refine (((hcn.pow 2).const_mul B).const_add 1).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (hasDerivAt_jSn m (β * y)).comp y hlin
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    have hmul := ((hsn.mul hcn).mul hdn).const_mul (-2 * B * β)
    have hfn : Q' = fun t ↦ -2 * B * β * ((jSn m (β * t) * jCn m (β * t)) * jDn m (β * t)) := by
      ext t
      dsimp [Q']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [Q'']
    ring
  refine isPhi6ZeroAODESolution_of_mul_sqrt_div hQ_pos hN' hN'' hQ' hQ'' ?_
  intro y
  have hS2 : jSn m (β * y) ^ 2 = 1 - jCn m (β * y) ^ 2 := by
    linear_combination jSn_sq_add_jCn_sq m (β * y)
  have hD2 : jDn m (β * y) ^ 2 = 1 - m * (1 - jCn m (β * y) ^ 2) := by
    linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y) - m * hS2
  dsimp [N, N', N'', Q, Q', Q'']
  have hmul :
      (4 * (-β ^ 2 * jSn m (β * y) * (jDn m (β * y) ^ 2 + m * jCn m (β * y) ^ 2)) *
          (1 + B * jCn m (β * y) ^ 2) ^ 2 -
        4 * (β * jCn m (β * y) * jDn m (β * y)) *
          (-2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)) *
          (1 + B * jCn m (β * y) ^ 2) -
        2 * jSn m (β * y) *
          (-2 * B * β ^ 2 * (jCn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
            jSn m (β * y) ^ 2 * jDn m (β * y) ^ 2 -
            m * jSn m (β * y) ^ 2 * jCn m (β * y) ^ 2)) *
          (1 + B * jCn m (β * y) ^ 2) +
        3 * jSn m (β * y) *
          (-2 * B * β * jSn m (β * y) * jCn m (β * y) * jDn m (β * y)) ^ 2) * (B + 1) =
      (4 * jSn m (β * y) * (c₁ * A ^ 4 * jSn m (β * y) ^ 4 +
        d₂ * A ^ 2 * jSn m (β * y) ^ 2 * (1 + B * jCn m (β * y) ^ 2) +
        c₃ * (1 + B * jCn m (β * y) ^ 2) ^ 2)) * (B + 1) := by
    have hrhs :
        (4 * jSn m (β * y) * (c₁ * A ^ 4 * jSn m (β * y) ^ 4 +
          d₂ * A ^ 2 * jSn m (β * y) ^ 2 * (1 + B * jCn m (β * y) ^ 2) +
          c₃ * (1 + B * jCn m (β * y) ^ 2) ^ 2)) * (B + 1) =
        4 * jSn m (β * y) * (((B + 1) * c₁ * A ^ 4) * jSn m (β * y) ^ 4 +
          ((B + 1) * d₂ * A ^ 2) * jSn m (β * y) ^ 2 * (1 + B * jCn m (β * y) ^ 2) +
          ((B + 1) * c₃) * (1 + B * jCn m (β * y) ^ 2) ^ 2) := by ring
    rw [hrhs, h1, h2, h3]
    have hsn4 : jSn m (β * y) ^ 4 = (1 - jCn m (β * y) ^ 2) ^ 2 := by
      rw [show jSn m (β * y) ^ 4 = (jSn m (β * y) ^ 2) ^ 2 by ring, hS2]
    rw [hsn4]
    simp only [mul_pow, hS2]
    linear_combination (4 * β ^ 2 * jSn m (β * y) * (B + 1) ^ 2 *
      (2 * B * jCn m (β * y) ^ 2 - 1)) * hD2
  exact mul_right_cancel₀ hB1 hmul

/-- Nonlocal FLE classical solution lift of Odd Solution I (`\ref{5.12}`–`\ref{5.13}`). -/
theorem isNonlocalFLESolution_odd_sol1 {σ k ω v A β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB0 : -1 < B) (hB1 : B < 0)
    (h3 : (1 - |B|) * fleCoeff₃ σ k ω v 0 = -((|B| + 2) * β ^ 2))
    (h2 : (1 - |B|) * nonlocalCoeff₂ σ k ω v * A ^ 2 = 2 * (2 * |B| + 1) * β ^ 2)
    (h1 : (1 - |B|) * fleCoeff₁ v * A ^ 4 = -(3 * |B| * β ^ 2)) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v
      (fun y ↦ A * Real.sinh (β * y) / Real.sqrt (B + Real.cosh (β * y) ^ 2)) θ) := by
  refine nonlocalFLE_odd_reduction hσ hv (fun y ↦ ?_) (nonlocalFLE_odd_sol1 hB0 hB1 h3 h2 h1)
  simp [Real.sinh_neg, Real.cosh_neg, neg_div]

/-- Nonlocal FLE classical solution lift of Odd Solution II (`\ref{5.14}`–`\ref{5.15}`). -/
theorem isNonlocalFLESolution_odd_sol2 {σ k ω v A B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB : 0 < B)
    (h3 : B * fleCoeff₃ σ k ω v 0 = -3)
    (h2 : B * nonlocalCoeff₂ σ k ω v * A ^ 2 = 6)
    (h1 : B * fleCoeff₁ v * A ^ 4 = -3) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v
      (fun y ↦ A * y / Real.sqrt (B + y ^ 2)) θ) := by
  refine nonlocalFLE_odd_reduction hσ hv (fun y ↦ ?_) (nonlocalFLE_odd_sol2 hB h3 h2 h1)
  simp [neg_div]

/-- Nonlocal FLE classical solution lift of Odd Solution IV (`\ref{5.18}`–`\ref{5.19}`). -/
theorem isNonlocalFLESolution_odd_sol4 {σ k ω v A β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB : 1 < B)
    (h3 : (B + 1) * fleCoeff₃ σ k ω v 0 = (2 * B - 1) * β ^ 2)
    (h2 : (B + 1) * nonlocalCoeff₂ σ k ω v * A ^ 2 = -(2 * B * (2 - B) * β ^ 2))
    (h1 : (B + 1) * fleCoeff₁ v * A ^ 4 = -(3 * B ^ 2 * β ^ 2)) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v
      (fun y ↦ A * Real.sin (β * y) / Real.sqrt (1 + B * Real.cos (β * y) ^ 2)) θ) := by
  refine nonlocalFLE_odd_reduction hσ hv (fun y ↦ ?_) (nonlocalFLE_odd_sol4 hB h3 h2 h1)
  simp [Real.sin_neg, Real.cos_neg, neg_div]

/-- Nonlocal FLE classical solution lift of Odd Solution V (`\ref{5.20}`–`\ref{5.21}`). -/
theorem isNonlocalFLESolution_odd_sol5 {σ k ω v A m β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hm0 : 0 ≤ m) (hm1 : m < 1) (hB : 1 / (1 - m) < B)
    (h3 : (B + 1) * fleCoeff₃ σ k ω v 0 = ((2 - m) * B - (1 + m)) * β ^ 2)
    (h2 : (B + 1) * nonlocalCoeff₂ σ k ω v * A ^ 2 =
      -(2 * ((2 * B - m) - (1 - m) * B ^ 2) * β ^ 2))
    (h1 : (B + 1) * fleCoeff₁ v * A ^ 4 = -(3 * B * ((1 - m) * B - m) * β ^ 2)) :
    ∃ θ : ℝ → ℝ, IsNonlocalFLESolution σ (travelingWaveAnsatz k ω v
      (fun y ↦ A * jSn m (β * y) / Real.sqrt (1 + B * jCn m (β * y) ^ 2)) θ) := by
  refine nonlocalFLE_odd_reduction hσ hv (fun y ↦ ?_)
    (nonlocalFLE_odd_sol5 hm0 hm1 hB h3 h2 h1)
  simp [jSn_neg, jCn_neg, neg_div]

/-! ### Non-Definite Parity of Solutions XXV, XXVI, XXIX, and XXX (`esfle2.tex:1042-1045`) -/

private theorem jSn_not_const_zero {m β : ℝ} (hβ : β ≠ 0) : ∃ y : ℝ, jSn m (β * y) ≠ 0 := by
  by_contra h
  push Not at h
  have hd : HasDerivAt (fun t ↦ jSn m (β * t)) (jCn m (β * 0) * jDn m (β * 0) * (β * 1)) 0 :=
    (hasDerivAt_jSn m (β * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul β)
  have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
  have heq_fn : (fun t ↦ jSn m (β * t)) = (fun _ : ℝ ↦ (0 : ℝ)) := funext h
  rw [heq_fn] at hd
  have h0 : jCn m (β * 0) * jDn m (β * 0) * (β * 1) = 0 := hd.unique hd0
  simp only [mul_zero, jCn_zero, jDn_zero, mul_one, one_mul] at h0
  exact hβ h0

private theorem linear_frac_sqrt_not_even_or_odd {A α m β B : ℝ}
    (hA : A ≠ 0) (hβ : β ≠ 0) (hB : 1 < B) (hα : |α| ≤ 1) (hαB : α * B ≠ 1) :
    ¬((∀ y : ℝ, A * Real.sqrt ((1 + α * jSn m (β * (-y))) / (B + jSn m (β * (-y)))) =
        A * Real.sqrt ((1 + α * jSn m (β * y)) / (B + jSn m (β * y)))) ∨
      (∀ y : ℝ, A * Real.sqrt ((1 + α * jSn m (β * (-y))) / (B + jSn m (β * (-y)))) =
        -(A * Real.sqrt ((1 + α * jSn m (β * y)) / (B + jSn m (β * y)))))) := by
  rintro (heven | hodd)
  · obtain ⟨y₀, hy₀⟩ := jSn_not_const_zero (m := m) hβ
    have h0 := heven y₀
    have hcancel := mul_left_cancel₀ hA h0
    have hsq := congrArg (fun r : ℝ ↦ r ^ 2) hcancel
    have hs_le : |jSn m (β * y₀)| ≤ 1 := abs_jSn_le_one m (β * y₀)
    have hs1 : -1 ≤ jSn m (β * y₀) := (abs_le.mp hs_le).1
    have hs2 : jSn m (β * y₀) ≤ 1 := (abs_le.mp hs_le).2
    have hα1 : -1 ≤ α := (abs_le.mp hα).1
    have hα2 : α ≤ 1 := (abs_le.mp hα).2
    have hnum_pos : 0 ≤ 1 + α * jSn m (β * y₀) := by nlinarith
    have hnum_neg : 0 ≤ 1 + α * jSn m (β * (-y₀)) := by
      rw [mul_neg, jSn_neg]
      nlinarith
    have hden_pos : 0 < B + jSn m (β * y₀) := by linarith
    have hden_neg : 0 < B + jSn m (β * (-y₀)) := by
      rw [mul_neg, jSn_neg]
      linarith
    rw [Real.sq_sqrt (div_nonneg hnum_neg hden_neg.le),
      Real.sq_sqrt (div_nonneg hnum_pos hden_pos.le)] at hsq
    rw [mul_neg, jSn_neg] at hsq
    rw [div_eq_div_iff (by linarith) (by linarith)] at hsq
    have hprod : 2 * (1 - α * B) * jSn m (β * y₀) = 0 := by linear_combination hsq
    have h1αB : 1 - α * B = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hy₀)).resolve_left two_ne_zero
    exact hαB (sub_eq_zero.mp h1αB).symm
  · have h0 := hodd 0
    simp only [neg_zero, mul_zero, jSn_zero, add_zero] at h0
    have hpos : 0 < Real.sqrt (1 / B) := Real.sqrt_pos.mpr (div_pos zero_lt_one (by linarith))
    have hzero : A * Real.sqrt (1 / B) = 0 := by linarith
    exact mul_ne_zero hA hpos.ne' hzero

/-- **Solution XXV** (`\ref{4.17}`) is neither even nor odd for `A ≠ 0`, `β ≠ 0`, and
`1 < B` (in particular for `0 < m < 1` and `1 < B < 1 / √m`), so it does not lift to the
nonlocal FLE via definite parity. -/
theorem sol25_not_even_or_odd {A m β B : ℝ}
    (hA : A ≠ 0) (hβ : β ≠ 0) (hB1 : 1 < B) :
    let ϕ : ℝ → ℝ := fun y ↦ A * Real.sqrt ((1 + jSn m (β * y)) / (B + jSn m (β * y)))
    ¬((∀ y : ℝ, ϕ (-y) = ϕ y) ∨ (∀ y : ℝ, ϕ (-y) = -ϕ y)) := by
  simpa [one_mul] using linear_frac_sqrt_not_even_or_odd (α := 1) (m := m)
    hA hβ hB1 (by norm_num) (by linarith)

/-- **Solution XXVI** (`\ref{4.19}`) is neither even nor odd for `A ≠ 0`, `β ≠ 0`, and
`1 < B` (in particular for `0 < m < 1` and `1 < B < 1 / √m`). -/
theorem sol26_not_even_or_odd {A m β B : ℝ}
    (hA : A ≠ 0) (hβ : β ≠ 0) (hB1 : 1 < B) :
    let ϕ : ℝ → ℝ := fun y ↦ A * Real.sqrt ((1 - jSn m (β * y)) / (B + jSn m (β * y)))
    ¬((∀ y : ℝ, ϕ (-y) = ϕ y) ∨ (∀ y : ℝ, ϕ (-y) = -ϕ y)) := by
  simpa [sub_eq_add_neg, neg_one_mul] using linear_frac_sqrt_not_even_or_odd (α := -1) (m := m)
    hA hβ hB1 (by norm_num) (by linarith)

/-- **Solution XXIX** (`\ref{4.25}`) is neither even nor odd for `A ≠ 0`, `β ≠ 0`, `0 < m < 1`,
and `1 < B < 1 / √m`. -/
theorem sol29_not_even_or_odd {A m β B : ℝ}
    (hA : A ≠ 0) (hβ : β ≠ 0) (hm0 : 0 < m) (hm1 : m < 1)
    (hB1 : 1 < B) (hB2 : B < 1 / Real.sqrt m) :
    let ϕ : ℝ → ℝ := fun y ↦
      A * Real.sqrt ((1 + Real.sqrt m * jSn m (β * y)) / (B + jSn m (β * y)))
    ¬((∀ y : ℝ, ϕ (-y) = ϕ y) ∨ (∀ y : ℝ, ϕ (-y) = -ϕ y)) := by
  have hs_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm0
  have hs_le : Real.sqrt m ≤ 1 := Real.sqrt_le_one.mpr hm1.le
  have hαB : Real.sqrt m * B ≠ 1 := ((lt_div_iff₀' hs_pos).mp hB2).ne
  exact linear_frac_sqrt_not_even_or_odd (α := Real.sqrt m) (m := m)
    hA hβ hB1 (by rw [abs_of_pos hs_pos]; exact hs_le) hαB

/-- **Solution XXX** (`\ref{4.27}`) is neither even nor odd for `A ≠ 0`, `β ≠ 0`, `m ≤ 1`,
and `1 < B` (in particular for `0 < m < 1` and `1 < B < 1 / √m`). -/
theorem sol30_not_even_or_odd {A m β B : ℝ}
    (hA : A ≠ 0) (hβ : β ≠ 0) (hm1 : m ≤ 1) (hB1 : 1 < B) :
    let ϕ : ℝ → ℝ := fun y ↦
      A * Real.sqrt ((1 - Real.sqrt m * jSn m (β * y)) / (B + jSn m (β * y)))
    ¬((∀ y : ℝ, ϕ (-y) = ϕ y) ∨ (∀ y : ℝ, ϕ (-y) = -ϕ y)) := by
  have hs_nonneg : 0 ≤ Real.sqrt m := Real.sqrt_nonneg m
  have hs_le : Real.sqrt m ≤ 1 := Real.sqrt_le_one.mpr hm1
  have hαB : (-Real.sqrt m) * B ≠ 1 := by nlinarith
  simpa [sub_eq_add_neg, neg_mul] using linear_frac_sqrt_not_even_or_odd (α := -Real.sqrt m)
    (m := m) hA hβ hB1 (by rw [abs_neg, abs_of_nonneg hs_nonneg]; exact hs_le) hαB

/-! ### Section 5: Traveling-Wave Reduction of the One-Parameter Generalized FLE -/

/-- **Generalized FLE Traveling-Wave Reduction** (`\ref{6.2}`–`\ref{6.7}`): for `n > 0`,
`σ^2 = 1`, and `v ≠ 0`, any strictly positive solution `ϕ` of `IsGenPhiODESolution` with
coefficients `genFleCoeff₁`–`genFleCoeff₅` lifts to a classical solution of the one-parameter
generalized FLE `u_{xt} = u - i σ |u|^{2n} u_x` via the phase integrating factor
`θ'(y) = σ ϕ(y)^{2n} / (2(n+1) v) - (ω + kv) / (2v) + A / (v ϕ(y)^2)`. -/
theorem genFLE_travelingWave_reduction {n σ k ω v A : ℝ}
    (hn : 0 < n) (hσ : σ ^ 2 = 1) (hv : v ≠ 0)
    {ϕ : ℝ → ℝ} (hϕ_pos : ∀ y : ℝ, 0 < ϕ y)
    (hODE : IsGenPhiODESolution n (genFleCoeff₁ n v) (genFleCoeff₂ σ k ω v)
      (genFleCoeff₃ k ω v) (genFleCoeff₄ v A) (genFleCoeff₅ n σ v A) ϕ) :
    ∃ θ : ℝ → ℝ, IsGenFLESolution n σ (travelingWaveAnsatz k ω v ϕ θ) := by
  rcases (isGenPhiODESolution_def _ _ _ _ _ _ _).mp hODE with ⟨ϕ', ϕ'', hϕ', hϕ'', heq⟩
  have hn1 : n + 1 ≠ 0 := by linarith
  let θ' : ℝ → ℝ := fun y ↦
    σ * ϕ y ^ (2 * n) / (2 * (n + 1) * v) - (ω + k * v) / (2 * v) + A / (v * ϕ y ^ 2)
  let θ'' : ℝ → ℝ := fun y ↦
    n * σ * ϕ y ^ (2 * n - 1) * ϕ' y / ((n + 1) * v) - 2 * A * ϕ' y / (v * ϕ y ^ 3)
  have hθ'' : ∀ y : ℝ, HasDerivAt θ' (θ'' y) y := by
    intro y
    have hϕy : ϕ y ≠ 0 := (hϕ_pos y).ne'
    have hrpow : HasDerivAt (fun t ↦ ϕ t ^ (2 * n)) ((2 * n) * ϕ y ^ (2 * n - 1) * ϕ' y) y :=
      ((hϕ' y).rpow_const (p := 2 * n) (Or.inl hϕy)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun t ↦ σ * ϕ t ^ (2 * n) / (2 * (n + 1) * v))
        (σ * ((2 * n) * ϕ y ^ (2 * n - 1) * ϕ' y) / (2 * (n + 1) * v)) y :=
      (hrpow.const_mul σ).div_const (2 * (n + 1) * v)
    have hsq : HasDerivAt (fun t ↦ ϕ t ^ 2) (2 * ϕ y ^ 1 * ϕ' y) y := (hϕ' y).pow 2
    have hden : HasDerivAt (fun t ↦ v * ϕ t ^ 2) (v * (2 * ϕ y ^ 1 * ϕ' y)) y :=
      hsq.const_mul v
    have h2 : HasDerivAt (fun t ↦ A / (v * ϕ t ^ 2))
        (A * (-(v * (2 * ϕ y ^ 1 * ϕ' y)) / (v * ϕ y ^ 2) ^ 2)) y := by
      simpa [div_eq_mul_inv] using
        (hden.inv (mul_ne_zero hv (pow_ne_zero 2 hϕy))).const_mul A
    refine ((h1.sub_const ((ω + k * v) / (2 * v))).add h2).congr_deriv ?_
    dsimp [θ'']
    field_simp [hv, hn1, hϕy]
    ring
  have hϕ_cont : Continuous ϕ := continuous_iff_continuousAt.mpr fun y ↦ (hϕ' y).continuousAt
  have hθ'_cont : Continuous θ' := by
    dsimp [θ']
    have hpow_cont : Continuous (fun y ↦ ϕ y ^ (2 * n)) :=
      hϕ_cont.rpow_const fun y ↦ Or.inl (hϕ_pos y).ne'
    fun_prop (disch := intro y; exact mul_ne_zero hv (pow_ne_zero 2 (hϕ_pos y).ne'))
  let θ : ℝ → ℝ := fun y ↦ ∫ s in (0 : ℝ)..y, θ' s
  have hθ' : ∀ y : ℝ, HasDerivAt θ (θ' y) y := fun y ↦
    intervalIntegral.integral_hasDerivAt_right (hθ'_cont.intervalIntegrable 0 y)
      (hθ'_cont.stronglyMeasurableAtFilter _ _) hθ'_cont.continuousAt
  simp only [isGenFLESolution_def]
  let y : ℝ → ℝ → ℝ := fun x t ↦ x - v * t
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ k * x - ω * t + θ (y x t)
  let E : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * ((ψ x t : ℝ) : ℂ))
  let ux : ℝ → ℝ → ℂ := fun x t ↦
    ((ϕ' (y x t) : ℂ) + Complex.I * ((k + θ' (y x t) : ℝ) : ℂ) * (ϕ (y x t) : ℂ)) * E x t
  let uxt : ℝ → ℝ → ℂ := fun x t ↦
    (((-v * ϕ'' (y x t) + (ω + v * θ' (y x t)) * (k + θ' (y x t)) * ϕ (y x t) : ℝ) : ℂ) +
      Complex.I * ((-v * θ'' (y x t) * ϕ (y x t) -
        (ω + k * v + 2 * v * θ' (y x t)) * ϕ' (y x t) : ℝ) : ℂ)) * E x t
  refine ⟨θ, ux, uxt, ?_, ?_, ?_⟩
  · intro x t
    have hyx : HasDerivAt (fun x' ↦ x' - v * t) 1 x := (hasDerivAt_id x).sub_const (v * t)
    have hϕx : HasDerivAt (fun x' ↦ ((ϕ (x' - v * t) : ℝ) : ℂ)) ((ϕ' (y x t) : ℝ) : ℂ) x := by
      simpa [y] using ((hϕ' (y x t)).comp x hyx).ofReal_comp
    have hψx : HasDerivAt (fun x' ↦ k * x' - ω * t + θ (x' - v * t)) (k + θ' (y x t)) x := by
      have h1 : HasDerivAt (fun x' ↦ k * x' - ω * t) (k * 1) x :=
        ((hasDerivAt_id x).const_mul k).sub_const (ω * t)
      have h2 := (hθ' (y x t)).comp x hyx
      refine (h1.add h2).congr_deriv ?_
      simp [y]
    have hEx : HasDerivAt (fun x' ↦ E x' t)
        (Complex.I * ((k + θ' (y x t) : ℝ) : ℂ) * E x t) x := by
      have h3 := (hψx.ofReal_comp.const_mul Complex.I).cexp
      refine h3.congr_deriv ?_
      dsimp [E, ψ, y]
      ring
    have hmul := hϕx.mul hEx
    have hfn : (fun x' ↦ travelingWaveAnsatz k ω v ϕ θ x' t) =
        (fun x' ↦ ((ϕ (x' - v * t) : ℝ) : ℂ) * E x' t) := by
      ext x'
      simp [travelingWaveAnsatz_apply, E, ψ, y]
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [ux]
    ring
  · intro x t
    have hyt : HasDerivAt (fun t' ↦ x - v * t') (-v) t := by
      have h1 : HasDerivAt (fun t' ↦ x - v * t') (-(v * 1)) t :=
        ((hasDerivAt_id t).const_mul v).const_sub x
      exact h1.congr_deriv (by ring)
    have hϕt : HasDerivAt (fun t' ↦ ((ϕ (x - v * t') : ℝ) : ℂ))
        (((-v * ϕ' (y x t) : ℝ) : ℂ)) t := by
      have h1 := ((hϕ' (y x t)).comp t hyt).ofReal_comp
      refine h1.congr_deriv ?_
      push_cast [y]
      ring
    have hϕ't : HasDerivAt (fun t' ↦ ((ϕ' (x - v * t') : ℝ) : ℂ))
        (((-v * ϕ'' (y x t) : ℝ) : ℂ)) t := by
      have h1 := ((hϕ'' (y x t)).comp t hyt).ofReal_comp
      refine h1.congr_deriv ?_
      push_cast [y]
      ring
    have hθ't : HasDerivAt (fun t' ↦ ((k + θ' (x - v * t') : ℝ) : ℂ))
        (((-v * θ'' (y x t) : ℝ) : ℂ)) t := by
      have h1 := (((hθ'' (y x t)).comp t hyt).const_add k).ofReal_comp
      refine h1.congr_deriv ?_
      push_cast [y]
      ring
    have hψt : HasDerivAt (fun t' ↦ k * x - ω * t' + θ (x - v * t'))
        (-(ω + v * θ' (y x t))) t := by
      have h1 : HasDerivAt (fun t' ↦ k * x - ω * t') (-(ω * 1)) t :=
        ((hasDerivAt_id t).const_mul ω).const_sub (k * x)
      have h2 := (hθ' (y x t)).comp t hyt
      refine (h1.add h2).congr_deriv ?_
      dsimp [y]
      ring
    have hEt : HasDerivAt (fun t' ↦ E x t')
        (-Complex.I * ((ω + v * θ' (y x t) : ℝ) : ℂ) * E x t) t := by
      have h3 := (hψt.ofReal_comp.const_mul Complex.I).cexp
      refine h3.congr_deriv ?_
      push_cast [E, ψ, y]
      ring
    have hpre := hϕ't.add ((hθ't.const_mul Complex.I).mul hϕt)
    have hmul := hpre.mul hEt
    refine hmul.congr_deriv ?_
    simp only [Pi.add_apply, Pi.mul_apply]
    dsimp [uxt, y]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      -((ω + v * θ' (x - v * t)) * (k + θ' (x - v * t)) * ϕ (x - v * t) : ℂ) * E x t * hI2
  · intro x t
    rw [normSq_travelingWaveAnsatz, travelingWaveAnsatz_apply]
    set z := y x t
    have hϕz_pos : 0 < ϕ z := hϕ_pos z
    have hϕz_ne : ϕ z ≠ 0 := hϕz_pos.ne'
    have hnorm_rpow : (ϕ z ^ 2) ^ n = ϕ z ^ (2 * n) := by
      rw [← Real.rpow_natCast (ϕ z) 2, ← Real.rpow_mul hϕz_pos.le]
      norm_num
    rw [hnorm_rpow]
    have hImag_z :
        σ * ϕ z ^ (2 * n) * ϕ' z = v * ϕ z * θ'' z + (ω + k * v + 2 * v * θ' z) * ϕ' z := by
      have h2n : ϕ z * ϕ z ^ (2 * n - 1) = ϕ z ^ (2 * n) := by
        calc
          ϕ z * ϕ z ^ (2 * n - 1) = ϕ z ^ (1 : ℝ) * ϕ z ^ (2 * n - 1) := by rw [Real.rpow_one]
          _ = ϕ z ^ (1 + (2 * n - 1)) := by rw [← Real.rpow_add hϕz_pos]
          _ = ϕ z ^ (2 * n) := by ring_nf
      dsimp [θ', θ'']
      have hmul :
          (σ * ϕ z ^ (2 * n) * ϕ' z -
            (v * ϕ z * (n * σ * ϕ z ^ (2 * n - 1) * ϕ' z / ((n + 1) * v) -
              2 * A * ϕ' z / (v * ϕ z ^ 3)) +
              (ω + k * v + 2 * v * (σ * ϕ z ^ (2 * n) / (2 * (n + 1) * v) -
                (ω + k * v) / (2 * v) + A / (v * ϕ z ^ 2))) * ϕ' z)) *
            ((n + 1) * v * ϕ z ^ 3) = 0 := by
        field_simp [hv, hn1, hϕz_ne]
        linear_combination -v * n * σ * ϕ z ^ 3 * ϕ' z * h2n
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
        (mul_ne_zero (mul_ne_zero hn1 hv) (pow_ne_zero 3 hϕz_ne)))
    have hReal_z :
        v * ϕ'' z = -σ * (k + θ' z) * ϕ z ^ (2 * n) * ϕ z + (k * ω - 1) * ϕ z +
          v * θ' z ^ 2 * ϕ z + (ω + v * k) * θ' z * ϕ z := by
      have hy := heq z
      rw [genFleCoeff₁_def, genFleCoeff₂_def, genFleCoeff₃_def, genFleCoeff₄_def,
        genFleCoeff₅_def] at hy
      have h4n1 : ϕ z ^ (4 * n + 1) = ϕ z ^ (2 * n) * ϕ z ^ (2 * n) * ϕ z := by
        rw [show 4 * n + 1 = 2 * n + 2 * n + 1 by ring, Real.rpow_add hϕz_pos,
          Real.rpow_add hϕz_pos, Real.rpow_one]
      have h2n1 : ϕ z ^ (2 * n + 1) = ϕ z ^ (2 * n) * ϕ z := by
        rw [Real.rpow_add hϕz_pos, Real.rpow_one]
      have h2nm1 : ϕ z ^ (2 * n - 1) = ϕ z ^ (2 * n) * (ϕ z)⁻¹ := by
        rw [sub_eq_add_neg, Real.rpow_add hϕz_pos, Real.rpow_neg_one]
      rw [h4n1, h2n1, h2nm1] at hy
      dsimp [θ']
      have hmul :
          (v * ϕ'' z - (-σ * (k + (σ * ϕ z ^ (2 * n) / (2 * (n + 1) * v) -
              (ω + k * v) / (2 * v) + A / (v * ϕ z ^ 2))) * ϕ z ^ (2 * n) * ϕ z +
            (k * ω - 1) * ϕ z +
            v * (σ * ϕ z ^ (2 * n) / (2 * (n + 1) * v) -
              (ω + k * v) / (2 * v) + A / (v * ϕ z ^ 2)) ^ 2 * ϕ z +
            (ω + v * k) * (σ * ϕ z ^ (2 * n) / (2 * (n + 1) * v) -
              (ω + k * v) / (2 * v) + A / (v * ϕ z ^ 2)) * ϕ z)) *
            (4 * (n + 1) ^ 2 * v ^ 2 * ϕ z ^ 3) = 0 := by
        rw [hy]
        field_simp [hv, hn1, hϕz_ne]
        ring_nf
        rw [hσ]
        ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) (pow_ne_zero 2 hn1))
          (pow_ne_zero 2 hv)) (pow_ne_zero 3 hϕz_ne)))
    have hr : ((v * ϕ'' z : ℝ) : ℂ) =
        ((-σ * (k + θ' z) * ϕ z ^ (2 * n : ℝ) * ϕ z + (k * ω - 1) * ϕ z +
          v * θ' z ^ 2 * ϕ z + (ω + v * k) * θ' z * ϕ z : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hReal_z
    have hi : ((σ * ϕ z ^ (2 * n : ℝ) * ϕ' z : ℝ) : ℂ) =
        ((v * ϕ z * θ'' z + (ω + k * v + 2 * v * θ' z) * ϕ' z : ℝ) : ℂ) :=
      congrArg (fun r : ℝ ↦ (r : ℂ)) hImag_z
    dsimp [uxt, ux, E, ψ]
    change (((-v * ϕ'' z + (ω + v * θ' z) * (k + θ' z) * ϕ z : ℝ) : ℂ) +
        Complex.I * ((-v * θ'' z * ϕ z - (ω + k * v + 2 * v * θ' z) * ϕ' z : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((k * x - ω * t + θ z : ℝ) : ℂ)) =
      (ϕ z : ℂ) * Complex.exp (Complex.I * ((k * x - ω * t + θ z : ℝ) : ℂ)) -
        Complex.I * (σ : ℂ) * ((ϕ z ^ (2 * n : ℝ) : ℝ) : ℂ) *
          (((ϕ' z : ℂ) + Complex.I * ((k + θ' z : ℝ) : ℂ) * (ϕ z : ℂ)) *
            Complex.exp (Complex.I * ((k * x - ω * t + θ z : ℝ) : ℂ)))
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast at hr hi ⊢
    linear_combination
      (-hr) * Complex.exp (Complex.I * ((k : ℂ) * x - (ω : ℂ) * t + θ z)) +
      hi * Complex.I * Complex.exp (Complex.I * ((k : ℂ) * x - (ω : ℂ) * t + θ z)) +
      ((σ : ℂ) * ((k : ℂ) + θ' z) * ((ϕ z ^ (2 * n : ℝ) : ℝ) : ℂ) * ϕ z) *
        Complex.exp (Complex.I * ((k : ℂ) * x - (ω : ℂ) * t + θ z)) * hI2

/-! ### Section 5.1: Exact Solutions of the Generalized FLE in Case `A = 0` -/

private theorem isGenPhiZeroAODESolution_of_rpow
    {n A c₁ c₂ c₃ : ℝ} (hn : 0 < n) (hA : 0 < A) {Q Q' Q'' : ℝ → ℝ}
    (hQ_pos : ∀ y : ℝ, 0 < Q y)
    (hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y)
    (hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y)
    (hAlg : ∀ y : ℝ,
      (2 * n + 1) * Q' y ^ 2 - 2 * n * Q y * Q'' y =
      4 * n ^ 2 * (c₁ * A ^ (4 * n) + c₂ * A ^ (2 * n) * Q y + c₃ * Q y ^ 2)) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃ (fun y ↦ A * Q y ^ (-(1 / (2 * n)))) := by
  let α : ℝ := -(1 / (2 * n))
  let ϕ' : ℝ → ℝ := fun y ↦ A * α * Q y ^ (α - 1) * Q' y
  let ϕ'' : ℝ → ℝ := fun y ↦
    A * Q y ^ (α - 2) * (α * (α - 1) * Q' y ^ 2 + α * Q y * Q'' y)
  rw [isGenPhiZeroAODESolution_def]
  refine ⟨ϕ', ϕ'', ?_, ?_, ?_⟩
  · intro y
    have hQne := (hQ_pos y).ne'
    refine (((hQ' y).rpow_const (Or.inl hQne)).const_mul A).congr_deriv ?_
    dsimp [ϕ', α]
    ring
  · intro y
    have hQpos := hQ_pos y
    have hQne := hQpos.ne'
    have hr1 : HasDerivAt (fun t ↦ Q t ^ (α - 1)) ((α - 1) * Q y ^ (α - 2) * Q' y) y :=
      ((hQ' y).rpow_const (p := α - 1) (Or.inl hQne)).congr_deriv (by norm_num [sub_sub]; ring)
    have hmul := ((hr1.const_mul (A * α)).mul (hQ'' y))
    have hfn : ϕ' = fun t ↦ (A * α * Q t ^ (α - 1)) * Q' t := by
      ext t
      dsimp [ϕ']
    rw [hfn]
    refine hmul.congr_deriv ?_
    have hsplit : Q y ^ (α - 1) = Q y ^ (α - 2) * Q y := by
      rw [show α - 1 = (α - 2) + 1 by ring, Real.rpow_add hQpos, Real.rpow_one]
    dsimp [ϕ'']
    rw [hsplit]
    ring
  · intro y
    have hQpos := hQ_pos y
    have hQnneg := hQpos.le
    have hQne := hQpos.ne'
    have hQa_pos : 0 < Q y ^ α := Real.rpow_pos_of_pos hQpos α
    have hQa_nneg := hQa_pos.le
    have hα2n : α * (2 * n) = -1 := by
      dsimp [α]
      field_simp [hn.ne']
    have hα4n : α * (4 * n) = -2 := by
      dsimp [α]
      field_simp [hn.ne']
      norm_num
    have hpow2n : (Q y ^ α) ^ (2 * n) = (Q y)⁻¹ := by
      rw [← Real.rpow_mul hQnneg, hα2n, Real.rpow_neg_one]
    have hpow4n : (Q y ^ α) ^ (4 * n) = (Q y ^ 2)⁻¹ := by
      rw [← Real.rpow_mul hQnneg, hα4n, Real.rpow_neg hQnneg, Real.rpow_two]
    have h4n1 : (A * Q y ^ α) ^ (4 * n + 1) =
        A ^ (4 * n) * (Q y ^ 2)⁻¹ * (A * Q y ^ α) := by
      rw [Real.mul_rpow hA.le hQa_nneg, Real.rpow_add hA, Real.rpow_add hQa_pos,
        Real.rpow_one, Real.rpow_one, hpow4n]
      ring
    have h2n1 : (A * Q y ^ α) ^ (2 * n + 1) =
        A ^ (2 * n) * (Q y)⁻¹ * (A * Q y ^ α) := by
      rw [Real.mul_rpow hA.le hQa_nneg, Real.rpow_add hA, Real.rpow_add hQa_pos,
        Real.rpow_one, Real.rpow_one, hpow2n]
      ring
    have hsplit2 : Q y ^ α = Q y ^ (α - 2) * Q y ^ 2 := by
      calc
        Q y ^ α = Q y ^ ((α - 2) + 2) := by ring_nf
        _ = Q y ^ (α - 2) * Q y ^ 2 := by rw [Real.rpow_add hQpos, Real.rpow_two]
    have hα_id :
        α * (α - 1) * Q' y ^ 2 + α * Q y * Q'' y =
        ((2 * n + 1) * Q' y ^ 2 - 2 * n * Q y * Q'' y) / (4 * n ^ 2) := by
      dsimp [α]
      field_simp [hn.ne']
      ring
    dsimp [ϕ'']
    change A * Q y ^ (α - 2) * (α * (α - 1) * Q' y ^ 2 + α * Q y * Q'' y) =
      c₁ * (A * Q y ^ α) ^ (4 * n + 1) + c₂ * (A * Q y ^ α) ^ (2 * n + 1) + c₃ * (A * Q y ^ α)
    rw [h4n1, h2n1, hα_id, hAlg y, hsplit2]
    field_simp [hn.ne', hQne]

/-- **Generalized FLE `A = 0` Solution II** (`\ref{6.12}`–`\ref{6.13}`): hyperbolic pulse solution
`ϕ(y) = A / (B + cosh(β y))^{1/(2n)}` (`0 ≤ B`, e.g. `0 ≤ B < 1`) of
`IsGenPhiZeroAODESolution`. -/
theorem genFLE_zeroA_sol2 {n A β B c₁ c₂ c₃ : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hB0 : 0 ≤ B)
    (h3 : c₃ = β ^ 2 / (4 * n ^ 2))
    (h2 : c₂ * A ^ (2 * n) = -((n + 1) * B * β ^ 2 / (2 * n ^ 2)))
    (h1 : c₁ * A ^ (4 * n) = -((1 - B ^ 2) * (2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃
      (fun y ↦ A / (B + Real.cosh (β * y)) ^ (1 / (2 * n))) := by
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cosh (β * y) := fun y ↦
    add_pos_of_nonneg_of_pos hB0 (Real.cosh_pos (β * y))
  have hbridge := isGenPhiZeroAODESolution_of_rpow (n := n) (A := A) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) (Q' := fun y ↦ β * Real.sinh (β * y)) (Q'' := fun y ↦ β ^ 2 * Real.cosh (β * y))
    hn hA hQ_pos
    (fun y ↦ (((Real.hasDerivAt_cosh (β * y)).comp y
      ((hasDerivAt_id y).const_mul β)).const_add B).congr_deriv (by ring))
    (fun y ↦ (((Real.hasDerivAt_sinh (β * y)).comp y
      ((hasDerivAt_id y).const_mul β)).const_mul β).congr_deriv (by ring)) ?_
  · have hfn : (fun y ↦ A * (B + Real.cosh (β * y)) ^ (-(1 / (2 * n)))) =
        (fun y ↦ A / (B + Real.cosh (β * y)) ^ (1 / (2 * n))) := by
      ext y
      simp only [Real.rpow_neg (hQ_pos y).le, div_eq_mul_inv]
    rwa [hfn] at hbridge
  · intro y
    have hS2 : Real.sinh (β * y) ^ 2 = Real.cosh (β * y) ^ 2 - 1 := by
      linear_combination -Real.cosh_sq_sub_sinh_sq (β * y)
    have h1' : 4 * n ^ 2 * (c₁ * A ^ (4 * n)) = -((1 - B ^ 2) * (2 * n + 1) * β ^ 2) := by
      rw [h1]
      field_simp [hn.ne']
    have h2' : 4 * n ^ 2 * (c₂ * A ^ (2 * n)) = -(2 * (n + 1) * B * β ^ 2) := by
      rw [h2]
      field_simp [hn.ne']
      ring
    have h3' : 4 * n ^ 2 * c₃ = β ^ 2 := by
      rw [h3]
      field_simp [hn.ne']
    have hrhs :
        4 * n ^ 2 * (c₁ * A ^ (4 * n) + c₂ * A ^ (2 * n) * (B + Real.cosh (β * y)) +
          c₃ * (B + Real.cosh (β * y)) ^ 2) =
        (4 * n ^ 2 * (c₁ * A ^ (4 * n))) +
          (4 * n ^ 2 * (c₂ * A ^ (2 * n))) * (B + Real.cosh (β * y)) +
          (4 * n ^ 2 * c₃) * (B + Real.cosh (β * y)) ^ 2 := by ring
    rw [hrhs, h1', h2', h3']
    have hpow : (β * Real.sinh (β * y)) ^ 2 = β ^ 2 * Real.sinh (β * y) ^ 2 := by ring
    rw [hpow, hS2]
    ring

private theorem sech_eq_inv_cosh (u : ℝ) : sech u = (Real.cosh u)⁻¹ := rfl

/-- **Generalized FLE `A = 0` Solution I** (`\ref{6.10}`–`\ref{6.11}`): solitary pulse solution
`ϕ(y) = A sech(β y)^{1/(2n)}` of `IsGenPhiZeroAODESolution` (`B = 0` limit of Solution II). -/
theorem genFLE_zeroA_sol1 {n A β c₁ c₂ c₃ : ℝ}
    (hn : 0 < n) (hA : 0 < A)
    (h2 : c₂ = 0)
    (h3 : c₃ = β ^ 2 / (4 * n ^ 2))
    (h1 : c₁ * A ^ (4 * n) = -((2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃ (fun y ↦ A * sech (β * y) ^ (1 / (2 * n))) := by
  have hsol := genFLE_zeroA_sol2 (n := n) (A := A) (β := β) (B := 0) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) hn hA le_rfl h3 (by simp [h2]) (by simpa using h1)
  have hfn : (fun y ↦ A / (0 + Real.cosh (β * y)) ^ (1 / (2 * n))) =
      (fun y ↦ A * sech (β * y) ^ (1 / (2 * n))) := by
    ext y
    simp only [zero_add, sech_eq_inv_cosh, Real.inv_rpow (Real.cosh_pos (β * y)).le, div_eq_mul_inv]
  rwa [hfn] at hsol

/-- Specialization identity (`esfle2.tex:1158-1160`): setting `B = 0` in Solution II recovers
Solution I (`A / (0 + cosh(β y))^{1/(2n)} = A sech(β y)^{1/(2n)}`). -/
theorem genFLE_zeroA_sol2_zero_eq_sol1 (n A β y : ℝ) :
    A / (0 + Real.cosh (β * y)) ^ (1 / (2 * n)) = A * sech (β * y) ^ (1 / (2 * n)) := by
  simp only [zero_add, sech_eq_inv_cosh, Real.inv_rpow (Real.cosh_pos (β * y)).le, div_eq_mul_inv]

/-- **Generalized FLE `A = 0` Solution III** (`\ref{6.14}`–`\ref{6.15}`): periodic trigonometric
solution `ϕ(y) = A / (B + cos(β y))^{1/(2n)}` (`B > 1`) of `IsGenPhiZeroAODESolution`. -/
theorem genFLE_zeroA_sol3 {n A β B c₁ c₂ c₃ : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hB : 1 < B)
    (h3 : c₃ = -(β ^ 2 / (4 * n ^ 2)))
    (h2 : c₂ * A ^ (2 * n) = (n + 1) * B * β ^ 2 / (2 * n ^ 2))
    (h1 : c₁ * A ^ (4 * n) = -((B ^ 2 - 1) * (2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃
      (fun y ↦ A / (B + Real.cos (β * y)) ^ (1 / (2 * n))) := by
  have hQ_pos : ∀ y : ℝ, 0 < B + Real.cos (β * y) := fun y ↦ by
    have hcs : -1 ≤ Real.cos (β * y) := Real.neg_one_le_cos (β * y)
    linarith
  have hbridge := isGenPhiZeroAODESolution_of_rpow (n := n) (A := A) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) (Q' := fun y ↦ -β * Real.sin (β * y)) (Q'' := fun y ↦ -β ^ 2 * Real.cos (β * y))
    hn hA hQ_pos
    (fun y ↦ (((Real.hasDerivAt_cos (β * y)).comp y
      ((hasDerivAt_id y).const_mul β)).const_add B).congr_deriv (by ring))
    (fun y ↦ (((Real.hasDerivAt_sin (β * y)).comp y
      ((hasDerivAt_id y).const_mul β)).const_mul (-β)).congr_deriv (by ring)) ?_
  · have hfn : (fun y ↦ A * (B + Real.cos (β * y)) ^ (-(1 / (2 * n)))) =
        (fun y ↦ A / (B + Real.cos (β * y)) ^ (1 / (2 * n))) := by
      ext y
      simp only [Real.rpow_neg (hQ_pos y).le, div_eq_mul_inv]
    rwa [hfn] at hbridge
  · intro y
    have hS2 : Real.sin (β * y) ^ 2 = 1 - Real.cos (β * y) ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq (β * y)
    have h1' : 4 * n ^ 2 * (c₁ * A ^ (4 * n)) = -((B ^ 2 - 1) * (2 * n + 1) * β ^ 2) := by
      rw [h1]
      field_simp [hn.ne']
    have h2' : 4 * n ^ 2 * (c₂ * A ^ (2 * n)) = 2 * (n + 1) * B * β ^ 2 := by
      rw [h2]
      field_simp [hn.ne']
      ring
    have h3' : 4 * n ^ 2 * c₃ = -(β ^ 2) := by
      rw [h3]
      field_simp [hn.ne']
    have hrhs :
        4 * n ^ 2 * (c₁ * A ^ (4 * n) + c₂ * A ^ (2 * n) * (B + Real.cos (β * y)) +
          c₃ * (B + Real.cos (β * y)) ^ 2) =
        (4 * n ^ 2 * (c₁ * A ^ (4 * n))) +
          (4 * n ^ 2 * (c₂ * A ^ (2 * n))) * (B + Real.cos (β * y)) +
          (4 * n ^ 2 * c₃) * (B + Real.cos (β * y)) ^ 2 := by ring
    rw [hrhs, h1', h2', h3']
    have hpow : (-β * Real.sin (β * y)) ^ 2 = β ^ 2 * Real.sin (β * y) ^ 2 := by ring
    rw [hpow, hS2]
    ring

/-- **Generalized FLE `A = 0` Solution IV** (`\ref{6.16}`–`\ref{6.17}`): algebraic pulse solution
`ϕ(y) = A / (B + y^2)^{1/(2n)}` (`B > 0`) of `IsGenPhiZeroAODESolution`. -/
theorem genFLE_zeroA_sol4 {n A B c₁ c₂ c₃ : ℝ}
    (hn : 0 < n) (hA : 0 < A) (hB : 0 < B)
    (h3 : c₃ = 0)
    (h2 : c₂ * A ^ (2 * n) = (n + 1) / n ^ 2)
    (h1 : c₁ * A ^ (4 * n) = -((2 * n + 1) * B / n ^ 2)) :
    IsGenPhiZeroAODESolution n c₁ c₂ c₃ (fun y ↦ A / (B + y ^ 2) ^ (1 / (2 * n))) := by
  have hQ_pos : ∀ y : ℝ, 0 < B + y ^ 2 := fun y ↦ add_pos_of_pos_of_nonneg hB (sq_nonneg y)
  have hbridge := isGenPhiZeroAODESolution_of_rpow (n := n) (A := A) (c₁ := c₁) (c₂ := c₂)
    (c₃ := c₃) (Q' := fun y ↦ 2 * y) (Q'' := fun _ ↦ 2) hn hA hQ_pos
    (fun y ↦ (((hasDerivAt_id y).pow 2).const_add B).congr_deriv (by simp))
    (fun y ↦ ((hasDerivAt_id y).const_mul (2 : ℝ)).congr_deriv (by ring)) ?_
  · have hfn : (fun y ↦ A * (B + y ^ 2) ^ (-(1 / (2 * n)))) =
        (fun y ↦ A / (B + y ^ 2) ^ (1 / (2 * n))) := by
      ext y
      simp only [Real.rpow_neg (hQ_pos y).le, div_eq_mul_inv]
    rwa [hfn] at hbridge
  · intro y
    have h1' : 4 * n ^ 2 * (c₁ * A ^ (4 * n)) = -(4 * (2 * n + 1) * B) := by
      rw [h1]
      field_simp [hn.ne']
    have h2' : 4 * n ^ 2 * (c₂ * A ^ (2 * n)) = 4 * (n + 1) := by
      rw [h2]
      field_simp [hn.ne']
    have h3' : 4 * n ^ 2 * c₃ = 0 := by rw [h3, mul_zero]
    have hrhs :
        4 * n ^ 2 * (c₁ * A ^ (4 * n) + c₂ * A ^ (2 * n) * (B + y ^ 2) +
          c₃ * (B + y ^ 2) ^ 2) =
        (4 * n ^ 2 * (c₁ * A ^ (4 * n))) +
          (4 * n ^ 2 * (c₂ * A ^ (2 * n))) * (B + y ^ 2) +
          (4 * n ^ 2 * c₃) * (B + y ^ 2) ^ 2 := by ring
    rw [hrhs, h1', h2', h3']
    ring

/-! ### Generalized FLE Classical Solution Lifts for Solutions I–IV -/

private theorem isGenPhiODESolution_of_zeroA {n c₁ c₂ c₃ : ℝ} {ϕ : ℝ → ℝ}
    (h : IsGenPhiZeroAODESolution n c₁ c₂ c₃ ϕ) :
    IsGenPhiODESolution n c₁ c₂ c₃ 0 0 ϕ := by
  rcases (isGenPhiZeroAODESolution_def _ _ _ _ _).mp h with ⟨ϕ', ϕ'', hϕ', hϕ'', heq⟩
  rw [isGenPhiODESolution_def]
  refine ⟨ϕ', ϕ'', hϕ', hϕ'', fun y ↦ ?_⟩
  rw [heq y]
  ring

/-- Classical generalized FLE solution lift of `A = 0` Solution I (`\ref{6.10}`–`\ref{6.11}`). -/
theorem isGenFLESolution_zeroA_sol1 {n σ k ω v A β : ℝ}
    (hn : 0 < n) (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hA : 0 < A)
    (h2 : genFleCoeff₂ σ k ω v = 0)
    (h3 : genFleCoeff₃ k ω v = β ^ 2 / (4 * n ^ 2))
    (h1 : genFleCoeff₁ n v * A ^ (4 * n) = -((2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    ∃ θ : ℝ → ℝ, IsGenFLESolution n σ
      (travelingWaveAnsatz k ω v (fun y ↦ A * sech (β * y) ^ (1 / (2 * n))) θ) := by
  have hode := isGenPhiODESolution_of_zeroA (genFLE_zeroA_sol1 hn hA h2 h3 h1)
  have h4 : genFleCoeff₄ v 0 = 0 := by simp [genFleCoeff₄_def]
  have h5 : genFleCoeff₅ n σ v 0 = 0 := by simp [genFleCoeff₅_def]
  refine genFLE_travelingWave_reduction (A := 0) hn hσ hv ?_ (by rwa [h4, h5])
  intro y
  exact mul_pos hA (Real.rpow_pos_of_pos (sech_pos (β * y)) _)

/-- Classical generalized FLE solution lift of `A = 0` Solution II (`\ref{6.12}`–`\ref{6.13}`). -/
theorem isGenFLESolution_zeroA_sol2 {n σ k ω v A β B : ℝ}
    (hn : 0 < n) (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hA : 0 < A) (hB0 : 0 ≤ B)
    (h3 : genFleCoeff₃ k ω v = β ^ 2 / (4 * n ^ 2))
    (h2 : genFleCoeff₂ σ k ω v * A ^ (2 * n) = -((n + 1) * B * β ^ 2 / (2 * n ^ 2)))
    (h1 : genFleCoeff₁ n v * A ^ (4 * n) = -((1 - B ^ 2) * (2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    ∃ θ : ℝ → ℝ, IsGenFLESolution n σ
      (travelingWaveAnsatz k ω v (fun y ↦ A / (B + Real.cosh (β * y)) ^ (1 / (2 * n))) θ) := by
  have hode := isGenPhiODESolution_of_zeroA (genFLE_zeroA_sol2 hn hA hB0 h3 h2 h1)
  have h4 : genFleCoeff₄ v 0 = 0 := by simp [genFleCoeff₄_def]
  have h5 : genFleCoeff₅ n σ v 0 = 0 := by simp [genFleCoeff₅_def]
  refine genFLE_travelingWave_reduction (A := 0) hn hσ hv ?_ (by rwa [h4, h5])
  intro y
  exact div_pos hA (Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos hB0 (Real.cosh_pos _)) _)

/-- Classical generalized FLE solution lift of `A = 0` Solution III (`\ref{6.14}`–`\ref{6.15}`). -/
theorem isGenFLESolution_zeroA_sol3 {n σ k ω v A β B : ℝ}
    (hn : 0 < n) (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hA : 0 < A) (hB : 1 < B)
    (h3 : genFleCoeff₃ k ω v = -(β ^ 2 / (4 * n ^ 2)))
    (h2 : genFleCoeff₂ σ k ω v * A ^ (2 * n) = (n + 1) * B * β ^ 2 / (2 * n ^ 2))
    (h1 : genFleCoeff₁ n v * A ^ (4 * n) = -((B ^ 2 - 1) * (2 * n + 1) * β ^ 2 / (4 * n ^ 2))) :
    ∃ θ : ℝ → ℝ, IsGenFLESolution n σ
      (travelingWaveAnsatz k ω v (fun y ↦ A / (B + Real.cos (β * y)) ^ (1 / (2 * n))) θ) := by
  have hode := isGenPhiODESolution_of_zeroA (genFLE_zeroA_sol3 hn hA hB h3 h2 h1)
  have h4 : genFleCoeff₄ v 0 = 0 := by simp [genFleCoeff₄_def]
  have h5 : genFleCoeff₅ n σ v 0 = 0 := by simp [genFleCoeff₅_def]
  refine genFLE_travelingWave_reduction (A := 0) hn hσ hv ?_ (by rwa [h4, h5])
  intro y
  have hcs : -1 ≤ Real.cos (β * y) := Real.neg_one_le_cos (β * y)
  exact div_pos hA (Real.rpow_pos_of_pos (by linarith) _)

/-- Classical generalized FLE solution lift of `A = 0` Solution IV (`\ref{6.16}`–`\ref{6.17}`). -/
theorem isGenFLESolution_zeroA_sol4 {n σ k ω v A B : ℝ}
    (hn : 0 < n) (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hA : 0 < A) (hB : 0 < B)
    (h3 : genFleCoeff₃ k ω v = 0)
    (h2 : genFleCoeff₂ σ k ω v * A ^ (2 * n) = (n + 1) / n ^ 2)
    (h1 : genFleCoeff₁ n v * A ^ (4 * n) = -((2 * n + 1) * B / n ^ 2)) :
    ∃ θ : ℝ → ℝ, IsGenFLESolution n σ
      (travelingWaveAnsatz k ω v (fun y ↦ A / (B + y ^ 2) ^ (1 / (2 * n))) θ) := by
  have hode := isGenPhiODESolution_of_zeroA (genFLE_zeroA_sol4 hn hA hB h3 h2 h1)
  have h4 : genFleCoeff₄ v 0 = 0 := by simp [genFleCoeff₄_def]
  have h5 : genFleCoeff₅ n σ v 0 = 0 := by simp [genFleCoeff₅_def]
  refine genFLE_travelingWave_reduction (A := 0) hn hσ hv ?_ (by rwa [h4, h5])
  intro y
  exact div_pos hA (Real.rpow_pos_of_pos (add_pos_of_pos_of_nonneg hB (sq_nonneg y)) _)

end Papers.arxiv_2609_29019
