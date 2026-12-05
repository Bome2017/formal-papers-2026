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

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Local Fokas–Lennels ODE Reduction and Nonzero-`A` Solutions (`arXiv:2609.29019v1`)

Formalizes Section 2 (traveling-wave reduction of the local Fokas–Lennels equation to the coupled
amplitude-phase ODEs and the `ϕ^6`-type amplitude equation) and Section 2.1 (exact periodic,
hyperbolic, and algebraic solutions I–VII when the integration constant `A ≠ 0`) of:

* Avinash Khare and Avadh Saxena, *"Hyperbolic, Trigonometric and Periodic Solutions of Local and
  Nonlocal Fokas-Lennels Equations"*, `arXiv:2609.29019v1` (2026).

## Main declarations

* `Papers.arxiv_2609_29019.isLocalFLESolution_of_ode`: traveling-wave ansatz solves the local FLE
  when `(ϕ, θ)` satisfies the coupled real and imaginary ODEs.
* `Papers.arxiv_2609_29019.localFLE_phase_integrating_factor`: phase derivative formula
  `θ'(y) = σ ϕ(y)^2 / (4 v) - (ω + k v) / (2 v) + A / (v ϕ(y)^2)` solves the imaginary-part ODE.
* `Papers.arxiv_2609_29019.localFLE_reduced_ode`: equivalence of the real-part ODE and the
  `ϕ^6`-type amplitude ODE under the phase integrating factor.
* `Papers.arxiv_2609_29019.isLocalFLESolution_of_phi6ODE`: lifts any nowhere-vanishing solution
  of the `ϕ^6`-type ODE to a classical solution of the local FLE via `θ(y) = ∫_0^y θ'(s) ds`.
* `Papers.arxiv_2609_29019.localFLE_nonzeroA_sol1` .. `localFLE_nonzeroA_sol7`,
  `Papers.arxiv_2609_29019.localFLE_nonzeroA_sol3_pos_bound`,
  `Papers.arxiv_2609_29019.isLocalFLESolution_nonzeroA_sol1` ..
  `isLocalFLESolution_nonzeroA_sol7`: exact `A ≠ 0` Solutions I–VII and their PDE lifts.

## Source correspondence

* `esfle2.tex`:
  - Eqs. (`\ref{3}`), (`\ref{4}`), (`\ref{5}`): `isLocalFLESolution_of_ode`.
  - Eq. (`\ref{6}`): `localFLE_phase_integrating_factor`.
  - Eqs. (`\ref{7}`), (`\ref{8}`): `localFLE_reduced_ode`, `isLocalFLESolution_of_phi6ODE`.
  - Eqs. (`\ref{1.3}`), (`\ref{1.4}`): `localFLE_nonzeroA_sol1`,
    `isLocalFLESolution_nonzeroA_sol1`.
  - Eqs. (`\ref{1.5}`), (`\ref{1.6}`): `localFLE_nonzeroA_sol2`,
    `isLocalFLESolution_nonzeroA_sol2`.
  - Eqs. (`\ref{1.7}`), (`\ref{1.8}`), (`\ref{1.9}`): `localFLE_nonzeroA_sol3`,
    `localFLE_nonzeroA_sol3_pos_bound`, `isLocalFLESolution_nonzeroA_sol3`.
  - Eqs. (`\ref{1.10}`), (`\ref{1.11}`): `localFLE_nonzeroA_sol4`,
    `isLocalFLESolution_nonzeroA_sol4`.
  - Eqs. (`\ref{1.12}`), (`\ref{1.13}`): `localFLE_nonzeroA_sol5`,
    `isLocalFLESolution_nonzeroA_sol5`.
  - Eqs. (`\ref{1.14}`), (`\ref{1.15}`): `localFLE_nonzeroA_sol6`,
    `isLocalFLESolution_nonzeroA_sol6`.
  - Eqs. (`\ref{1.16}`), (`\ref{1.17}`): `localFLE_nonzeroA_sol7`,
    `isLocalFLESolution_nonzeroA_sol7`.

## Formalization Notes

* In Eq. (`\ref{5}`), `esfle2.tex` prints `[\Omega + kv + 2v\theta'(y)]\phi(y)` instead of
  `[\Omega + kv + 2v\theta'(y)]\phi'(y)` on the final term; `isLocalFLESolution_of_ode` and
  `localFLE_phase_integrating_factor` use the exact derivative `\phi'(y)`.
* In Eq. (`\ref{1.8}`), `esfle2.tex` prints `b^2` for `c_2^2` in the expression for `c_4`;
  `localFLE_nonzeroA_sol3` and `localFLE_nonzeroA_sol3_pos_bound` use `c_2^2`.
* In Eq. (`\ref{1.11}`), `esfle2.tex` prints `c_3 = [(2m-1) - 6 B^2]\beta^2 / 4` omitting the
  factor `m` in `6 m B^2`; `localFLE_nonzeroA_sol4` uses
  `((2 * m - 1) - 6 * m * B ^ 2) * β ^ 2 / 4`.
-/

public section

namespace Papers.arxiv_2609_29019

/-! ### Section 2: Traveling-Wave Reduction of the Local FLE -/

/-- If `ϕ, θ : ℝ → ℝ` are twice differentiable and satisfy the coupled real-part and
imaginary-part traveling-wave ODEs, then `travelingWaveAnsatz k ω v ϕ θ` is a classical
solution of the local Fokas–Lennels equation. -/
theorem isLocalFLESolution_of_ode {σ k ω v : ℝ} {ϕ ϕ' ϕ'' θ θ' θ'' : ℝ → ℝ}
    (hϕ' : ∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y)
    (hϕ'' : ∀ y : ℝ, HasDerivAt ϕ' (ϕ'' y) y)
    (hθ' : ∀ y : ℝ, HasDerivAt θ (θ' y) y)
    (hθ'' : ∀ y : ℝ, HasDerivAt θ' (θ'' y) y)
    (hReal : ∀ y : ℝ,
      v * ϕ'' y = -σ * (k + θ' y) * ϕ y ^ 3 + (k * ω - 1) * ϕ y +
        v * θ' y ^ 2 * ϕ y + (ω + v * k) * θ' y * ϕ y)
    (hImag : ∀ y : ℝ,
      σ * ϕ y ^ 2 * ϕ' y = v * ϕ y * θ'' y + (ω + k * v + 2 * v * θ' y) * ϕ' y) :
    IsLocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
  let y : ℝ → ℝ → ℝ := fun x t ↦ x - v * t
  let ψ : ℝ → ℝ → ℝ := fun x t ↦ k * x - ω * t + θ (y x t)
  let E : ℝ → ℝ → ℂ := fun x t ↦ Complex.exp (Complex.I * ((ψ x t : ℝ) : ℂ))
  let ux : ℝ → ℝ → ℂ := fun x t ↦
    ((ϕ' (y x t) : ℂ) + Complex.I * ((k + θ' (y x t) : ℝ) : ℂ) * (ϕ (y x t) : ℂ)) * E x t
  let uxt : ℝ → ℝ → ℂ := fun x t ↦
    (((-v * ϕ'' (y x t) + (ω + v * θ' (y x t)) * (k + θ' (y x t)) * ϕ (y x t) : ℝ) : ℂ) +
      Complex.I * ((-v * θ'' (y x t) * ϕ (y x t) -
        (ω + k * v + 2 * v * θ' (y x t)) * ϕ' (y x t) : ℝ) : ℂ)) * E x t
  rw [isLocalFLESolution_def]
  refine ⟨ux, uxt, ?_, ?_, ?_⟩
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
    have hr := congrArg (fun r : ℝ ↦ (r : ℂ)) (hReal (y x t))
    have hi := congrArg (fun r : ℝ ↦ (r : ℂ)) (hImag (y x t))
    push_cast at hr hi
    dsimp [uxt, ux, E, ψ, y] at hr hi ⊢
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      (-hr) * Complex.exp (Complex.I * (k * x - ω * t + θ (x - v * t))) +
      hi * Complex.I * Complex.exp (Complex.I * (k * x - ω * t + θ (x - v * t))) +
      ((σ * (k + θ' (x - v * t)) * ϕ (x - v * t) ^ 3) : ℂ) *
        Complex.exp (Complex.I * (k * x - ω * t + θ (x - v * t))) * hI2

/-- The phase derivative formula `θ'(y) = σ ϕ(y)^2 / (4v) - (ω + kv) / (2v) + A / (v ϕ(y)^2)`
is twice differentiable wherever `ϕ` is differentiable and nonzero, and solves the imaginary-part
traveling-wave ODE. -/
theorem localFLE_phase_integrating_factor {σ k ω v A : ℝ} (hv : v ≠ 0) {ϕ ϕ' : ℝ → ℝ}
    (hϕ0 : ∀ y : ℝ, ϕ y ≠ 0) (hϕ' : ∀ y : ℝ, HasDerivAt ϕ (ϕ' y) y) :
    let θ' : ℝ → ℝ := fun y ↦
      σ * ϕ y ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕ y ^ 2)
    let θ'' : ℝ → ℝ := fun y ↦
      σ * ϕ y * ϕ' y / (2 * v) - 2 * A * ϕ' y / (v * ϕ y ^ 3)
    (∀ y : ℝ, HasDerivAt θ' (θ'' y) y) ∧
    (∀ y : ℝ, σ * ϕ y ^ 2 * ϕ' y = v * ϕ y * θ'' y + (ω + k * v + 2 * v * θ' y) * ϕ' y) := by
  intro θ' θ''
  refine ⟨?_, ?_⟩
  · intro y
    have hϕy : ϕ y ≠ 0 := hϕ0 y
    have hsq : HasDerivAt (fun t ↦ ϕ t ^ 2) (2 * ϕ y ^ 1 * ϕ' y) y := (hϕ' y).pow 2
    have h1 : HasDerivAt (fun t ↦ σ * ϕ t ^ 2 / (4 * v))
        (σ * (2 * ϕ y ^ 1 * ϕ' y) / (4 * v)) y :=
      (hsq.const_mul σ).div_const (4 * v)
    have hden : HasDerivAt (fun t ↦ v * ϕ t ^ 2) (v * (2 * ϕ y ^ 1 * ϕ' y)) y :=
      hsq.const_mul v
    have h2 : HasDerivAt (fun t ↦ A / (v * ϕ t ^ 2))
        (A * (-(v * (2 * ϕ y ^ 1 * ϕ' y)) / (v * ϕ y ^ 2) ^ 2)) y := by
      simpa [div_eq_mul_inv] using
        (hden.inv (mul_ne_zero hv (pow_ne_zero 2 hϕy))).const_mul A
    have hsum := (h1.sub_const ((ω + k * v) / (2 * v))).add h2
    refine hsum.congr_deriv ?_
    dsimp [θ'']
    field_simp [hv, hϕy]
    ring
  · intro y
    have hϕy : ϕ y ≠ 0 := hϕ0 y
    dsimp [θ', θ'']
    field_simp [hv, hϕy]
    ring

/-- Under `σ^2 = 1`, `v ≠ 0`, `ϕy ≠ 0`, and the phase derivative formula, the real-part
traveling-wave ODE is equivalent to the `ϕ^6`-type amplitude ODE with coefficients
`fleCoeff₁`–`fleCoeff₄`. -/
theorem localFLE_reduced_ode {σ k ω v A : ℝ} (hσ : σ ^ 2 = 1) (hv : v ≠ 0)
    {ϕy ϕ''y θ'y : ℝ} (hϕ0 : ϕy ≠ 0)
    (hθ' : θ'y = σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) :
    v * ϕ''y = -σ * (k + θ'y) * ϕy ^ 3 + (k * ω - 1) * ϕy +
      v * θ'y ^ 2 * ϕy + (ω + v * k) * θ'y * ϕy ↔
    ϕ''y = fleCoeff₁ v * ϕy ^ 5 + fleCoeff₂ σ k ω v * ϕy ^ 3 +
      fleCoeff₃ σ k ω v A * ϕy + fleCoeff₄ v A * (ϕy ^ 3)⁻¹ := by
  rw [hθ', fleCoeff₁_def, fleCoeff₂_def, fleCoeff₃_def, fleCoeff₄_def]
  have hdiff :
      v * ϕ''y - (-σ * (k + (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2))) *
          ϕy ^ 3 + (k * ω - 1) * ϕy +
        v * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) ^ 2 * ϕy +
        (ω + v * k) * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) * ϕy) =
      v * (ϕ''y - (-(3 / (16 * v ^ 2)) * ϕy ^ 5 + σ * (ω - v * k) / (2 * v ^ 2) * ϕy ^ 3 +
        -(((v * k - ω) ^ 2 + 2 * A * σ + 4 * v) / (4 * v ^ 2)) * ϕy +
        A ^ 2 / v ^ 2 * (ϕy ^ 3)⁻¹)) := by
    have hmul :
        (v * ϕ''y - (-σ * (k + (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) +
            A / (v * ϕy ^ 2))) * ϕy ^ 3 + (k * ω - 1) * ϕy +
          v * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) ^ 2 * ϕy +
          (ω + v * k) * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) *
            ϕy)) * (16 * v ^ 2 * ϕy ^ 3) =
        (v * (ϕ''y - (-(3 / (16 * v ^ 2)) * ϕy ^ 5 + σ * (ω - v * k) / (2 * v ^ 2) * ϕy ^ 3 +
          -(((v * k - ω) ^ 2 + 2 * A * σ + 4 * v) / (4 * v ^ 2)) * ϕy +
          A ^ 2 / v ^ 2 * (ϕy ^ 3)⁻¹))) * (16 * v ^ 2 * ϕy ^ 3) := by
      field_simp [hv, hϕ0]
      linear_combination 192 * ϕy ^ 8 * hσ
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hv)) (pow_ne_zero 3 hϕ0)) hmul
  constructor
  · intro h
    have h0 : v * (ϕ''y - (-(3 / (16 * v ^ 2)) * ϕy ^ 5 +
        σ * (ω - v * k) / (2 * v ^ 2) * ϕy ^ 3 +
        -(((v * k - ω) ^ 2 + 2 * A * σ + 4 * v) / (4 * v ^ 2)) * ϕy +
        A ^ 2 / v ^ 2 * (ϕy ^ 3)⁻¹)) = 0 := by
      linear_combination -hdiff + h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hv)
  · intro h
    have h0 : v * ϕ''y - (-σ * (k + (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) +
        A / (v * ϕy ^ 2))) * ϕy ^ 3 + (k * ω - 1) * ϕy +
      v * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) ^ 2 * ϕy +
      (ω + v * k) * (σ * ϕy ^ 2 / (4 * v) - (ω + k * v) / (2 * v) + A / (v * ϕy ^ 2)) *
        ϕy) = 0 := by
      rw [hdiff, h, sub_self, mul_zero]
    exact sub_eq_zero.mp h0

/-- Any nowhere-vanishing solution `ϕ` of the `ϕ^6`-type amplitude ODE with coefficients
`fleCoeff₁`–`fleCoeff₄` lifts to a classical traveling-wave solution of the local FLE. -/
theorem isLocalFLESolution_of_phi6ODE {σ k ω v A : ℝ} (hσ : σ ^ 2 = 1) (hv : v ≠ 0)
    {ϕ : ℝ → ℝ} (hϕ0 : ∀ y : ℝ, ϕ y ≠ 0)
    (hODE : IsPhi6ODESolution (fleCoeff₁ v) (fleCoeff₂ σ k ω v)
      (fleCoeff₃ σ k ω v A) (fleCoeff₄ v A) ϕ) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ (travelingWaveAnsatz k ω v ϕ θ) := by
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
  refine ⟨θ, isLocalFLESolution_of_ode hϕ' hϕ'' hθ' hθ'' ?_ hImag⟩
  intro y
  exact (localFLE_reduced_ode hσ hv (hϕ0 y) rfl).mpr (heq y)

/-! ### Section 2.1: Exact Solutions when `A ≠ 0` (Solutions I–VII) -/

/-- **Solution I** (`\ref{1.3}`–`\ref{1.4}`): periodic Jacobi elliptic pulse solution
`ϕ(y) = √(D cn(β y, m) + B)` of the `ϕ^6`-type amplitude ODE for `A ≠ 0` (`0 ≤ m`, e.g.
`0 ≤ m ≤ 1`). -/
theorem localFLE_nonzeroA_sol1 {m β B D c₁ c₂ c₃ c₄ : ℝ}
    (hm0 : 0 ≤ m) (hD : 0 < D) (hDB : D < B) (hc₁ : c₁ < 0)
    (h1 : c₁ * D ^ 2 = -(3 * m * β ^ 2 / 4))
    (h2 : c₂ * D ^ 2 = 2 * m * B * β ^ 2)
    (h3 : c₃ = (2 * m - 1) * β ^ 2 / 4 - 9 * c₂ ^ 2 / (32 * |c₁|))
    (h4 : c₄ = 27 * c₂ ^ 4 / (4096 * |c₁| ^ 3) -
      9 * (2 * m - 1) * c₂ ^ 2 * β ^ 2 / (256 * |c₁| ^ 2) -
      3 * m * (1 - m) * β ^ 4 / (16 * |c₁|)) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ Real.sqrt (D * jCn m (β * y) + B)) := by
  have habs : |c₁| = -c₁ := abs_of_neg hc₁
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne
  have hD_ne : D ≠ 0 := hD.ne'
  have hm_ne : m ≠ 0 := by
    intro hm
    rw [hm] at h1
    have : c₁ * D ^ 2 = 0 := by linarith
    exact mul_ne_zero hc₁_ne (pow_ne_zero 2 hD_ne) this
  have hβ_ne : β ≠ 0 := by
    intro hβ
    rw [hβ] at h1
    have : c₁ * D ^ 2 = 0 := by linarith
    exact mul_ne_zero hc₁_ne (pow_ne_zero 2 hD_ne) this
  have hP_pos : ∀ y : ℝ, 0 < D * jCn m (β * y) + B := by
    intro y
    have hcn : -1 ≤ jCn m (β * y) := (abs_le.mp (abs_jCn_le_one m (β * y))).1
    nlinarith
  let P : ℝ → ℝ := fun y ↦ D * jCn m (β * y) + B
  let P' : ℝ → ℝ := fun y ↦ -D * β * jSn m (β * y) * jDn m (β * y)
  let P'' : ℝ → ℝ := fun y ↦
    -D * β ^ 2 * jCn m (β * y) * (jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2)
  have hP' : ∀ y : ℝ, HasDerivAt P (P' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    refine ((hcn.const_mul D).add_const B).congr_deriv ?_
    dsimp [P']
    ring
  have hP'' : ∀ y : ℝ, HasDerivAt P' (P'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (hasDerivAt_jSn m (β * y)).comp y hlin
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    have hmul := (hsn.mul hdn).const_mul (-D * β)
    have hfn : P' = fun t ↦ (-D * β) * (jSn m (β * t) * jDn m (β * t)) := by
      ext t
      dsimp [P']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [P'']
    ring
  have hbridge := isPhi6ODESolution_of_sqrt_div (A := 1) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (c₄ := c₄) one_ne_zero hP_pos (fun _ ↦ zero_lt_one) hP' hP''
    (fun _ ↦ hasDerivAt_const _ (1 : ℝ)) (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) ?_
  · have hfn : (fun y ↦ (1 : ℝ) * Real.sqrt ((D * jCn m (β * y) + B) / 1)) =
        (fun y ↦ Real.sqrt (D * jCn m (β * y) + B)) := by
      ext y
      simp
    rwa [hfn] at hbridge
  · intro y
    have hc₁_val : c₁ = -(3 * m * β ^ 2 / (4 * D ^ 2)) := by
      have hmul : c₁ * (4 * D ^ 2) = -(3 * m * β ^ 2) := by linear_combination 4 * h1
      field_simp [hD_ne]
      linarith
    have hc₂_val : c₂ = 2 * m * B * β ^ 2 / D ^ 2 := by
      field_simp [hD_ne]
      linarith
    have hS2 : jSn m (β * y) ^ 2 = 1 - jCn m (β * y) ^ 2 := by
      linear_combination jSn_sq_add_jCn_sq m (β * y)
    have hD2 : jDn m (β * y) ^ 2 = 1 - m * jSn m (β * y) ^ 2 := by
      linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
    dsimp [P, P', P'']
    rw [h3, h4, habs, hc₁_val, hc₂_val]
    field_simp [hD_ne, hm_ne, hβ_ne]
    ring_nf
    rw [hD2, hS2]
    ring

/-- **Solution II** (`\ref{1.5}`–`\ref{1.6}`): periodic Jacobi elliptic pulse solution
`ϕ(y) = √(D dn(β y, m) + B)` of the `ϕ^6`-type amplitude ODE for `A ≠ 0`. -/
theorem localFLE_nonzeroA_sol2 {m β B D c₁ c₂ c₃ c₄ : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hB : 0 < B) (hD : 0 < D) (hc₁ : c₁ < 0)
    (h1 : c₁ * D ^ 2 = -(3 * β ^ 2 / 4))
    (h2 : c₂ * D ^ 2 = 2 * B * β ^ 2)
    (h3 : c₃ = (2 - m) * β ^ 2 / 4 - 9 * c₂ ^ 2 / (32 * |c₁|))
    (h4 : c₄ = 27 * c₂ ^ 4 / (4096 * |c₁| ^ 3) -
      9 * (2 - m) * c₂ ^ 2 * β ^ 2 / (256 * |c₁| ^ 2) +
      3 * (1 - m) * β ^ 4 / (16 * |c₁|)) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ Real.sqrt (D * jDn m (β * y) + B)) := by
  have habs : |c₁| = -c₁ := abs_of_neg hc₁
  have hc₁_ne : c₁ ≠ 0 := hc₁.ne
  have hD_ne : D ≠ 0 := hD.ne'
  have hβ_ne : β ≠ 0 := by
    intro hβ
    rw [hβ] at h1
    have : c₁ * D ^ 2 = 0 := by linarith
    exact mul_ne_zero hc₁_ne (pow_ne_zero 2 hD_ne) this
  have hP_pos : ∀ y : ℝ, 0 < D * jDn m (β * y) + B := fun y ↦
    add_pos (mul_pos hD (jDn_pos_of_mem_Icc hm0 hm1 (β * y))) hB
  let P : ℝ → ℝ := fun y ↦ D * jDn m (β * y) + B
  let P' : ℝ → ℝ := fun y ↦ -m * D * β * jSn m (β * y) * jCn m (β * y)
  let P'' : ℝ → ℝ := fun y ↦
    -m * D * β ^ 2 * jDn m (β * y) * (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2)
  have hP' : ∀ y : ℝ, HasDerivAt P (P' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    refine ((hdn.const_mul D).add_const B).congr_deriv ?_
    dsimp [P']
    ring
  have hP'' : ∀ y : ℝ, HasDerivAt P' (P'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (hasDerivAt_jSn m (β * y)).comp y hlin
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    have hmul := (hsn.mul hcn).const_mul (-m * D * β)
    have hfn : P' = fun t ↦ (-m * D * β) * (jSn m (β * t) * jCn m (β * t)) := by
      ext t
      dsimp [P']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [P'']
    ring
  have hbridge := isPhi6ODESolution_of_sqrt_div (A := 1) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (c₄ := c₄) one_ne_zero hP_pos (fun _ ↦ zero_lt_one) hP' hP''
    (fun _ ↦ hasDerivAt_const _ (1 : ℝ)) (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) ?_
  · have hfn : (fun y ↦ (1 : ℝ) * Real.sqrt ((D * jDn m (β * y) + B) / 1)) =
        (fun y ↦ Real.sqrt (D * jDn m (β * y) + B)) := by
      ext y
      simp
    rwa [hfn] at hbridge
  · intro y
    have hc₁_val : c₁ = -(3 * β ^ 2 / (4 * D ^ 2)) := by
      have hmul : c₁ * (4 * D ^ 2) = -(3 * β ^ 2) := by linear_combination 4 * h1
      field_simp [hD_ne]
      linarith
    have hc₂_val : c₂ = 2 * B * β ^ 2 / D ^ 2 := by
      field_simp [hD_ne]
      linarith
    have hmS2 : m * jSn m (β * y) ^ 2 = 1 - jDn m (β * y) ^ 2 := by
      linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
    have hmC2 : m * jCn m (β * y) ^ 2 = jDn m (β * y) ^ 2 - (1 - m) := by
      linear_combination m * jSn_sq_add_jCn_sq m (β * y) - hmS2
    dsimp [P, P', P'']
    rw [h3, h4, habs, hc₁_val, hc₂_val]
    have hlhs :
        1 ^ 4 * (2 * (D * jDn m (β * y) + B) *
            ((-m * D * β ^ 2 * jDn m (β * y) *
                (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2) * 1 -
              (D * jDn m (β * y) + B) * 0) * 1 -
              2 * 0 * (-m * D * β * jSn m (β * y) * jCn m (β * y) * 1 -
                (D * jDn m (β * y) + B) * 0)) -
          (-m * D * β * jSn m (β * y) * jCn m (β * y) * 1 -
            (D * jDn m (β * y) + B) * 0) ^ 2) =
        2 * (D * jDn m (β * y) + B) * (-D * β ^ 2 * jDn m (β * y) *
          ((jDn m (β * y) ^ 2 - (1 - m)) - (1 - jDn m (β * y) ^ 2))) -
        D ^ 2 * β ^ 2 * ((1 - jDn m (β * y) ^ 2) * (jDn m (β * y) ^ 2 - (1 - m))) := by
      linear_combination
        (-2 * (D * jDn m (β * y) + B) * D * β ^ 2 * jDn m (β * y)) * (hmC2 - hmS2) -
        D ^ 2 * β ^ 2 * (m * jSn m (β * y) ^ 2) * hmC2 -
        D ^ 2 * β ^ 2 * (jDn m (β * y) ^ 2 - (1 - m)) * hmS2
    rw [hlhs]
    field_simp [hD_ne, hβ_ne]
    ring

/-- **Solution III** (`\ref{1.7}`–`\ref{1.8}`): hyperbolic pulse solution
`ϕ(y) = √(D sech(β y) + B)` of the `ϕ^6`-type amplitude ODE for `A ≠ 0` (`m = 1` limit). -/
theorem localFLE_nonzeroA_sol3 {β B D c₁ c₂ c₃ c₄ : ℝ}
    (hB : 0 < B) (hD : 0 < D) (hc₁ : c₁ < 0)
    (h1 : c₁ * D ^ 2 = -(3 * β ^ 2 / 4))
    (h2 : c₂ * D ^ 2 = 2 * B * β ^ 2)
    (h3 : c₃ = β ^ 2 / 4 - 9 * c₂ ^ 2 / (32 * |c₁|))
    (h4 : c₄ = 27 * c₂ ^ 4 / (4096 * |c₁| ^ 3) -
      9 * c₂ ^ 2 * β ^ 2 / (256 * |c₁| ^ 2)) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ Real.sqrt (D * sech (β * y) + B)) := by
  have hsol := localFLE_nonzeroA_sol2 (m := 1) zero_le_one le_rfl hB hD hc₁ h1 h2
    (by convert h3 using 1; ring) (by convert h4 using 1; ring)
  simpa [jDn_one_param] using hsol

/-- Parameter bound (`\ref{1.9}`) ensuring `c₄ > 0` in Solution III:
`0 < c₄ ↔ β^2 < 3 c₂^2 / (16 |c₁|)`. -/
theorem localFLE_nonzeroA_sol3_pos_bound {β c₁ c₂ c₄ : ℝ}
    (hc₁ : c₁ < 0) (hc₂ : c₂ ≠ 0)
    (h4 : c₄ = 27 * c₂ ^ 4 / (4096 * |c₁| ^ 3) -
      9 * c₂ ^ 2 * β ^ 2 / (256 * |c₁| ^ 2)) :
    0 < c₄ ↔ β ^ 2 < 3 * c₂ ^ 2 / (16 * |c₁|) := by
  have habs_pos : 0 < |c₁| := abs_pos.mpr hc₁.ne
  have habs_ne : |c₁| ≠ 0 := habs_pos.ne'
  have hc₂_pos : 0 < c₂ ^ 2 := sq_pos_of_ne_zero hc₂
  have hfac : c₄ = 9 * c₂ ^ 2 / (256 * |c₁| ^ 2) * (3 * c₂ ^ 2 / (16 * |c₁|) - β ^ 2) := by
    rw [h4]
    field_simp [habs_ne]
    ring
  have hpref_pos : 0 < 9 * c₂ ^ 2 / (256 * |c₁| ^ 2) :=
    div_pos (mul_pos (by norm_num) hc₂_pos) (mul_pos (by norm_num) (sq_pos_of_ne_zero habs_ne))
  rw [hfac, mul_pos_iff_of_pos_left hpref_pos, sub_pos]

/-- **Solution IV** (`\ref{1.10}`–`\ref{1.11}`): reciprocal Jacobi `cn` periodic pulse solution
`ϕ(y) = (√(cn(β y, m) + B))⁻¹` of the `ϕ^6`-type amplitude ODE for `A ≠ 0` (`0 ≤ m`, e.g.
`0 ≤ m ≤ 1`). -/
theorem localFLE_nonzeroA_sol4 {m β B c₁ c₂ c₃ c₄ : ℝ}
    (hm0 : 0 ≤ m) (hB : 1 < B)
    (h4 : c₄ = m * β ^ 2 / 4)
    (h2 : c₂ = (2 * m * B ^ 2 - (2 * m - 1)) * B * β ^ 2)
    (h3 : c₃ = ((2 * m - 1) - 6 * m * B ^ 2) * β ^ 2 / 4)
    (h1 : c₁ = -((m * B ^ 4 - (2 * m - 1) * B ^ 2 - (1 - m)) * (3 * β ^ 2 / 4))) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ (Real.sqrt (jCn m (β * y) + B))⁻¹) := by
  have hQ_pos : ∀ y : ℝ, 0 < jCn m (β * y) + B := by
    intro y
    have hcn : -1 ≤ jCn m (β * y) := (abs_le.mp (abs_jCn_le_one m (β * y))).1
    linarith
  let Q : ℝ → ℝ := fun y ↦ jCn m (β * y) + B
  let Q' : ℝ → ℝ := fun y ↦ -β * jSn m (β * y) * jDn m (β * y)
  let Q'' : ℝ → ℝ := fun y ↦
    -β ^ 2 * jCn m (β * y) * (jDn m (β * y) ^ 2 - m * jSn m (β * y) ^ 2)
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    refine (hcn.add_const B).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (hasDerivAt_jSn m (β * y)).comp y hlin
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    have hmul := (hsn.mul hdn).const_mul (-β)
    have hfn : Q' = fun t ↦ (-β) * (jSn m (β * t) * jDn m (β * t)) := by
      ext t
      dsimp [Q']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [Q'']
    ring
  have hbridge := isPhi6ODESolution_of_sqrt_div (A := 1) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (c₄ := c₄) one_ne_zero (fun _ ↦ zero_lt_one) hQ_pos
    (fun _ ↦ hasDerivAt_const _ (1 : ℝ)) (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) hQ' hQ'' ?_
  · have hfn : (fun y ↦ (1 : ℝ) * Real.sqrt (1 / (jCn m (β * y) + B))) =
        (fun y ↦ (Real.sqrt (jCn m (β * y) + B))⁻¹) := by
      ext y
      simp [Real.sqrt_inv]
    rwa [hfn] at hbridge
  · intro y
    have hS2 : jSn m (β * y) ^ 2 = 1 - jCn m (β * y) ^ 2 := by
      linear_combination jSn_sq_add_jCn_sq m (β * y)
    have hD2 : jDn m (β * y) ^ 2 = 1 - m * jSn m (β * y) ^ 2 := by
      linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
    dsimp [Q, Q', Q'']
    rw [h1, h2, h3, h4]
    ring_nf
    rw [hD2, hS2]
    ring

/-- **Solution V** (`\ref{1.12}`–`\ref{1.13}`): reciprocal Jacobi `dn` periodic pulse solution
`ϕ(y) = (√(dn(β y, m) + B))⁻¹` of the `ϕ^6`-type amplitude ODE for `A ≠ 0`. -/
theorem localFLE_nonzeroA_sol5 {m β B c₁ c₂ c₃ c₄ : ℝ}
    (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hB : 0 < B)
    (h4 : c₄ = β ^ 2 / 4)
    (h2 : c₂ = (2 * B ^ 2 - (2 - m)) * B * β ^ 2)
    (h3 : c₃ = ((2 - m) - 6 * B ^ 2) * β ^ 2 / 4)
    (h1 : c₁ = -((B ^ 4 - (2 - m) * B ^ 2 + (1 - m)) * (3 * β ^ 2 / 4))) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ (Real.sqrt (jDn m (β * y) + B))⁻¹) := by
  have hQ_pos : ∀ y : ℝ, 0 < jDn m (β * y) + B := fun y ↦
    add_pos (jDn_pos_of_mem_Icc hm0 hm1 (β * y)) hB
  let Q : ℝ → ℝ := fun y ↦ jDn m (β * y) + B
  let Q' : ℝ → ℝ := fun y ↦ -m * β * jSn m (β * y) * jCn m (β * y)
  let Q'' : ℝ → ℝ := fun y ↦
    -m * β ^ 2 * jDn m (β * y) * (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2)
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hdn := (hasDerivAt_jDn hm0 (β * y)).comp y hlin
    refine (hdn.add_const B).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    have hlin : HasDerivAt (fun t ↦ β * t) (β * 1) y := (hasDerivAt_id y).const_mul β
    have hsn := (hasDerivAt_jSn m (β * y)).comp y hlin
    have hcn := (hasDerivAt_jCn m (β * y)).comp y hlin
    have hmul := (hsn.mul hcn).const_mul (-m * β)
    have hfn : Q' = fun t ↦ (-m * β) * (jSn m (β * t) * jCn m (β * t)) := by
      ext t
      dsimp [Q']
      ring
    rw [hfn]
    refine hmul.congr_deriv ?_
    dsimp [Q'']
    ring
  have hbridge := isPhi6ODESolution_of_sqrt_div (A := 1) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (c₄ := c₄) one_ne_zero (fun _ ↦ zero_lt_one) hQ_pos
    (fun _ ↦ hasDerivAt_const _ (1 : ℝ)) (fun _ ↦ hasDerivAt_const _ (0 : ℝ)) hQ' hQ'' ?_
  · have hfn : (fun y ↦ (1 : ℝ) * Real.sqrt (1 / (jDn m (β * y) + B))) =
        (fun y ↦ (Real.sqrt (jDn m (β * y) + B))⁻¹) := by
      ext y
      simp [Real.sqrt_inv]
    rwa [hfn] at hbridge
  · intro y
    have hmS2 : m * jSn m (β * y) ^ 2 = 1 - jDn m (β * y) ^ 2 := by
      linear_combination jDn_sq_add_mul_jSn_sq hm0 (β * y)
    have hmC2 : m * jCn m (β * y) ^ 2 = jDn m (β * y) ^ 2 - (1 - m) := by
      linear_combination m * jSn_sq_add_jCn_sq m (β * y) - hmS2
    dsimp [Q, Q', Q'']
    rw [h1, h2, h3, h4]
    have hreduce :
        1 ^ 4 * (2 * 1 * ((0 * (jDn m (β * y) + B) - 1 * (-m * β ^ 2 * jDn m (β * y) *
          (jCn m (β * y) ^ 2 - jSn m (β * y) ^ 2))) * (jDn m (β * y) + B) -
          2 * (-m * β * jSn m (β * y) * jCn m (β * y)) *
          (0 * (jDn m (β * y) + B) - 1 * (-m * β * jSn m (β * y) * jCn m (β * y)))) -
          (0 * (jDn m (β * y) + B) - 1 * (-m * β * jSn m (β * y) * jCn m (β * y))) ^ 2) =
        2 * β ^ 2 * jDn m (β * y) * ((jDn m (β * y) ^ 2 - (1 - m)) -
          (1 - jDn m (β * y) ^ 2)) * (jDn m (β * y) + B) +
        3 * β ^ 2 * ((1 - jDn m (β * y) ^ 2) * (jDn m (β * y) ^ 2 - (1 - m))) := by
      linear_combination
        (2 * β ^ 2 * jDn m (β * y) * (jDn m (β * y) + B)) * (hmC2 - hmS2) +
        3 * β ^ 2 * (m * jSn m (β * y) ^ 2) * hmC2 +
        3 * β ^ 2 * (jDn m (β * y) ^ 2 - (1 - m)) * hmS2
    rw [hreduce]
    ring

/-- **Solution VI** (`\ref{1.14}`–`\ref{1.15}`): reciprocal hyperbolic secant pulse solution
`ϕ(y) = (√(sech(β y) + B))⁻¹` of the `ϕ^6`-type amplitude ODE for `A ≠ 0` (`m = 1` limit). -/
theorem localFLE_nonzeroA_sol6 {β B c₁ c₂ c₃ c₄ : ℝ}
    (hB : 0 < B)
    (h4 : c₄ = β ^ 2 / 4)
    (h2 : c₂ = (2 * B ^ 2 - 1) * B * β ^ 2)
    (h3 : c₃ = (1 - 6 * B ^ 2) * β ^ 2 / 4)
    (h1 : c₁ = -(B ^ 2 * (B ^ 2 - 1) * (3 * β ^ 2 / 4))) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄ (fun y ↦ (Real.sqrt (sech (β * y) + B))⁻¹) := by
  have hsol := localFLE_nonzeroA_sol5 (m := 1) zero_le_one le_rfl hB h4
    (by convert h2 using 1; ring) (by convert h3 using 1; ring)
    (by convert h1 using 1; ring)
  simpa [jDn_one_param] using hsol

/-- **Solution VII** (`\ref{1.16}`–`\ref{1.17}`): rational algebraic pulse solution
`ϕ(y) = √((E^2 y^2 + B^2) / (D^2 + y^2))` of the `ϕ^6`-type amplitude ODE for `A ≠ 0`. -/
theorem localFLE_nonzeroA_sol7 {B D E c₁ c₂ c₃ c₄ : ℝ}
    (hB : B ≠ 0) (hD : D ≠ 0) (hBDE : B ^ 2 ≠ E ^ 2 * D ^ 2)
    (h4 : c₄ = E ^ 6 * B ^ 2 / (B ^ 2 - D ^ 2 * E ^ 2) ^ 2)
    (h2 : c₂ = 2 * (B ^ 2 + 3 * E ^ 2 * D ^ 2) / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2)
    (h1 : c₁ = -(3 * D ^ 2 / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2))
    (h3 : c₃ = -(3 * E ^ 2 * (B ^ 2 + E ^ 2 * D ^ 2) / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2)) :
    IsPhi6ODESolution c₁ c₂ c₃ c₄
      (fun y ↦ Real.sqrt ((E ^ 2 * y ^ 2 + B ^ 2) / (D ^ 2 + y ^ 2))) := by
  have hP_pos : ∀ y : ℝ, 0 < E ^ 2 * y ^ 2 + B ^ 2 := fun y ↦
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg E) (sq_nonneg y)) (sq_pos_of_ne_zero hB)
  have hQ_pos : ∀ y : ℝ, 0 < D ^ 2 + y ^ 2 := fun y ↦
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hD) (sq_nonneg y)
  have hden_ne : B ^ 2 - E ^ 2 * D ^ 2 ≠ 0 := sub_ne_zero.mpr hBDE
  let P : ℝ → ℝ := fun y ↦ E ^ 2 * y ^ 2 + B ^ 2
  let P' : ℝ → ℝ := fun y ↦ 2 * E ^ 2 * y
  let P'' : ℝ → ℝ := fun _ ↦ 2 * E ^ 2
  let Q : ℝ → ℝ := fun y ↦ D ^ 2 + y ^ 2
  let Q' : ℝ → ℝ := fun y ↦ 2 * y
  let Q'' : ℝ → ℝ := fun _ ↦ 2
  have hP' : ∀ y : ℝ, HasDerivAt P (P' y) y := by
    intro y
    refine ((((hasDerivAt_id y).pow 2).const_mul (E ^ 2)).add_const (B ^ 2)).congr_deriv ?_
    dsimp [P']
    ring
  have hP'' : ∀ y : ℝ, HasDerivAt P' (P'' y) y := by
    intro y
    refine ((hasDerivAt_id y).const_mul (2 * E ^ 2)).congr_deriv ?_
    dsimp [P'']
    ring
  have hQ' : ∀ y : ℝ, HasDerivAt Q (Q' y) y := by
    intro y
    refine (((hasDerivAt_id y).pow 2).const_add (D ^ 2)).congr_deriv ?_
    dsimp [Q']
    ring
  have hQ'' : ∀ y : ℝ, HasDerivAt Q' (Q'' y) y := by
    intro y
    refine ((hasDerivAt_id y).const_mul 2).congr_deriv ?_
    dsimp [Q'']
    ring
  have hbridge := isPhi6ODESolution_of_sqrt_div (A := 1) (c₁ := c₁) (c₂ := c₂) (c₃ := c₃)
    (c₄ := c₄) one_ne_zero hP_pos hQ_pos hP' hP'' hQ' hQ'' ?_
  · have hfn : (fun y ↦ (1 : ℝ) * Real.sqrt ((E ^ 2 * y ^ 2 + B ^ 2) / (D ^ 2 + y ^ 2))) =
        (fun y ↦ Real.sqrt ((E ^ 2 * y ^ 2 + B ^ 2) / (D ^ 2 + y ^ 2))) := by
      ext y
      simp
    rwa [hfn] at hbridge
  · intro y
    dsimp [P, P', P'', Q, Q', Q'']
    rw [h1, h2, h3, h4, show B ^ 2 - D ^ 2 * E ^ 2 = B ^ 2 - E ^ 2 * D ^ 2 by ring]
    field_simp [hden_ne]
    ring

/-! ### Local FLE Classical Solution Lifts for Solutions I–VII -/

private theorem fleCoeff₁_neg {v : ℝ} (hv : v ≠ 0) : fleCoeff₁ v < 0 := by
  rw [fleCoeff₁_def]
  linarith [div_pos (by norm_num : (0 : ℝ) < 3)
    (mul_pos (by norm_num : (0 : ℝ) < 16) (sq_pos_of_ne_zero hv))]

/-- Classical local FLE solution lift of Solution I (`\ref{1.3}`–`\ref{1.4}`). -/
theorem isLocalFLESolution_nonzeroA_sol1 {σ k ω v A m β B D : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hm0 : 0 ≤ m) (hD : 0 < D) (hDB : D < B)
    (h1 : fleCoeff₁ v * D ^ 2 = -(3 * m * β ^ 2 / 4))
    (h2 : fleCoeff₂ σ k ω v * D ^ 2 = 2 * m * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A =
      (2 * m - 1) * β ^ 2 / 4 - 9 * fleCoeff₂ σ k ω v ^ 2 / (32 * |fleCoeff₁ v|))
    (h4 : fleCoeff₄ v A = 27 * fleCoeff₂ σ k ω v ^ 4 / (4096 * |fleCoeff₁ v| ^ 3) -
      9 * (2 * m - 1) * fleCoeff₂ σ k ω v ^ 2 * β ^ 2 / (256 * |fleCoeff₁ v| ^ 2) -
      3 * m * (1 - m) * β ^ 4 / (16 * |fleCoeff₁ v|)) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ Real.sqrt (D * jCn m (β * y) + B)) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol1 hm0 hD hDB (fleCoeff₁_neg hv) h1 h2 h3 h4)
  intro y
  have hcn : -1 ≤ jCn m (β * y) := (abs_le.mp (abs_jCn_le_one m (β * y))).1
  have hpos : 0 < D * jCn m (β * y) + B := by nlinarith
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution II (`\ref{1.5}`–`\ref{1.6}`). -/
theorem isLocalFLESolution_nonzeroA_sol2 {σ k ω v A m β B D : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hB : 0 < B) (hD : 0 < D)
    (h1 : fleCoeff₁ v * D ^ 2 = -(3 * β ^ 2 / 4))
    (h2 : fleCoeff₂ σ k ω v * D ^ 2 = 2 * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A =
      (2 - m) * β ^ 2 / 4 - 9 * fleCoeff₂ σ k ω v ^ 2 / (32 * |fleCoeff₁ v|))
    (h4 : fleCoeff₄ v A = 27 * fleCoeff₂ σ k ω v ^ 4 / (4096 * |fleCoeff₁ v| ^ 3) -
      9 * (2 - m) * fleCoeff₂ σ k ω v ^ 2 * β ^ 2 / (256 * |fleCoeff₁ v| ^ 2) +
      3 * (1 - m) * β ^ 4 / (16 * |fleCoeff₁ v|)) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ Real.sqrt (D * jDn m (β * y) + B)) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol2 hm0 hm1 hB hD (fleCoeff₁_neg hv) h1 h2 h3 h4)
  intro y
  have hpos : 0 < D * jDn m (β * y) + B :=
    add_pos (mul_pos hD (jDn_pos_of_mem_Icc hm0 hm1 (β * y))) hB
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution III (`\ref{1.7}`–`\ref{1.8}`). -/
theorem isLocalFLESolution_nonzeroA_sol3 {σ k ω v A β B D : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB : 0 < B) (hD : 0 < D)
    (h1 : fleCoeff₁ v * D ^ 2 = -(3 * β ^ 2 / 4))
    (h2 : fleCoeff₂ σ k ω v * D ^ 2 = 2 * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A =
      β ^ 2 / 4 - 9 * fleCoeff₂ σ k ω v ^ 2 / (32 * |fleCoeff₁ v|))
    (h4 : fleCoeff₄ v A = 27 * fleCoeff₂ σ k ω v ^ 4 / (4096 * |fleCoeff₁ v| ^ 3) -
      9 * fleCoeff₂ σ k ω v ^ 2 * β ^ 2 / (256 * |fleCoeff₁ v| ^ 2)) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ Real.sqrt (D * sech (β * y) + B)) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol3 hB hD (fleCoeff₁_neg hv) h1 h2 h3 h4)
  intro y
  have hpos : 0 < D * sech (β * y) + B := add_pos (mul_pos hD (sech_pos (β * y))) hB
  exact (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution IV (`\ref{1.10}`–`\ref{1.11}`). -/
theorem isLocalFLESolution_nonzeroA_sol4 {σ k ω v A m β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hm0 : 0 ≤ m) (hB : 1 < B)
    (h4 : fleCoeff₄ v A = m * β ^ 2 / 4)
    (h2 : fleCoeff₂ σ k ω v = (2 * m * B ^ 2 - (2 * m - 1)) * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A = ((2 * m - 1) - 6 * m * B ^ 2) * β ^ 2 / 4)
    (h1 : fleCoeff₁ v = -((m * B ^ 4 - (2 * m - 1) * B ^ 2 - (1 - m)) * (3 * β ^ 2 / 4))) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ (Real.sqrt (jCn m (β * y) + B))⁻¹) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol4 hm0 hB h4 h2 h3 h1)
  intro y
  have hcn : -1 ≤ jCn m (β * y) := (abs_le.mp (abs_jCn_le_one m (β * y))).1
  have hpos : 0 < jCn m (β * y) + B := by linarith
  exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution V (`\ref{1.12}`–`\ref{1.13}`). -/
theorem isLocalFLESolution_nonzeroA_sol5 {σ k ω v A m β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hB : 0 < B)
    (h4 : fleCoeff₄ v A = β ^ 2 / 4)
    (h2 : fleCoeff₂ σ k ω v = (2 * B ^ 2 - (2 - m)) * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A = ((2 - m) - 6 * B ^ 2) * β ^ 2 / 4)
    (h1 : fleCoeff₁ v = -((B ^ 4 - (2 - m) * B ^ 2 + (1 - m)) * (3 * β ^ 2 / 4))) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ (Real.sqrt (jDn m (β * y) + B))⁻¹) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol5 hm0 hm1 hB h4 h2 h3 h1)
  intro y
  have hpos : 0 < jDn m (β * y) + B := add_pos (jDn_pos_of_mem_Icc hm0 hm1 (β * y)) hB
  exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution VI (`\ref{1.14}`–`\ref{1.15}`). -/
theorem isLocalFLESolution_nonzeroA_sol6 {σ k ω v A β B : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB : 0 < B)
    (h4 : fleCoeff₄ v A = β ^ 2 / 4)
    (h2 : fleCoeff₂ σ k ω v = (2 * B ^ 2 - 1) * B * β ^ 2)
    (h3 : fleCoeff₃ σ k ω v A = (1 - 6 * B ^ 2) * β ^ 2 / 4)
    (h1 : fleCoeff₁ v = -(B ^ 2 * (B ^ 2 - 1) * (3 * β ^ 2 / 4))) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ
      (travelingWaveAnsatz k ω v (fun y ↦ (Real.sqrt (sech (β * y) + B))⁻¹) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol6 hB h4 h2 h3 h1)
  intro y
  have hpos : 0 < sech (β * y) + B := add_pos (sech_pos (β * y)) hB
  exact inv_ne_zero (Real.sqrt_pos.mpr hpos).ne'

/-- Classical local FLE solution lift of Solution VII (`\ref{1.16}`–`\ref{1.17}`). -/
theorem isLocalFLESolution_nonzeroA_sol7 {σ k ω v A B D E : ℝ}
    (hσ : σ ^ 2 = 1) (hv : v ≠ 0) (hB : B ≠ 0) (hD : D ≠ 0) (hBDE : B ^ 2 ≠ E ^ 2 * D ^ 2)
    (h4 : fleCoeff₄ v A = E ^ 6 * B ^ 2 / (B ^ 2 - D ^ 2 * E ^ 2) ^ 2)
    (h2 : fleCoeff₂ σ k ω v = 2 * (B ^ 2 + 3 * E ^ 2 * D ^ 2) / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2)
    (h1 : fleCoeff₁ v = -(3 * D ^ 2 / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2))
    (h3 : fleCoeff₃ σ k ω v A =
      -(3 * E ^ 2 * (B ^ 2 + E ^ 2 * D ^ 2) / (B ^ 2 - E ^ 2 * D ^ 2) ^ 2)) :
    ∃ θ : ℝ → ℝ, IsLocalFLESolution σ (travelingWaveAnsatz k ω v
      (fun y ↦ Real.sqrt ((E ^ 2 * y ^ 2 + B ^ 2) / (D ^ 2 + y ^ 2))) θ) := by
  refine isLocalFLESolution_of_phi6ODE hσ hv ?_
    (localFLE_nonzeroA_sol7 hB hD hBDE h4 h2 h1 h3)
  intro y
  have hnum : 0 < E ^ 2 * y ^ 2 + B ^ 2 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg E) (sq_nonneg y)) (sq_pos_of_ne_zero hB)
  have hden : 0 < D ^ 2 + y ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hD) (sq_nonneg y)
  exact (Real.sqrt_pos.mpr (div_pos hnum hden)).ne'

end Papers.arxiv_2609_29019
