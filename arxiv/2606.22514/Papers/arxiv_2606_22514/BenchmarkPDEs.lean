module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jizu Huang, Yue Qian, and Tao Zhou,
"PI-DOSnet: A Physics-Informed Deep Operator-Splitting Network for Evolution Partial Differential
Equations", arXiv:2606.22514 (arXiv:2606.22514v1), https://arxiv.org/abs/2606.22514.
Original paper copyright (c) 2026 Jizu Huang, Yue Qian, and Tao Zhou, retained under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Analytical Benchmark PDE Properties in PI-DOSnet

This module formalizes the exact analytical PDE identities associated with the benchmark equations
in Section 4 of Jizu Huang, Yue Qian, and Tao Zhou, *"PI-DOSnet: A Physics-Informed Deep
Operator-Splitting Network for Evolution Partial Differential Equations"* (`arXiv:2606.22514v1`):

- **Section 4.1**: Exact traveling-wave shift solution
  `u(t, x) = u₀(x - β t)` of the 1D periodic convection equation `∂_t u + β ∂_x u = 0` on
  `(-π, π)`.
- **Section 4.3**: Ginzburg–Landau / Allen–Cahn free energy functional
  `E(u) = (0.0004 / 2) ∫_{-1}^1 (u_x)^2 dx + ∫_{-1}^1 ((u^2 - 1)^2 / 4) dx`, nonnegativity,
  zero-energy equilibria `u ≡ ±1`, and exact energy dissipation law
  `dE/dt = - ∫_{-1}^1 (u_t)^2 dx ≤ 0` under periodic boundary conditions.
- **Section 4.4**: Gross–Pitaevskii dimensionless wavefunction scaling and
  solitary-wave fidelity `F = (1 / N^2) |∫ ψ*(T_end, x) ψ(0, x) dx|^2`, including global
  `U(1)` phase invariance `F = 1` for stationary/solitary states `ψ(T_end, x) = e^{i θ} ψ(0, x)`.

## Main declarations

- **Convection equation (Section 4.1)**:
  `convectionShiftSol`, `hasDerivAt_convectionShiftSol_time`,
  `hasDerivAt_convectionShiftSol_space`, `convectionShiftSol_satisfies_pde`,
  `convectionShiftSol_periodic`.
- **Allen–Cahn energy and dissipation (Section 4.3)**:
  `allenCahnEnergy1D`, `allenCahnEnergy1D_nonneg`,
  `allenCahnEnergy1D_eq_zero_of_const_one`, `allenCahnEnergy1D_eq_zero_of_const_neg_one`,
  `allenCahnEnergy1D_deriv_eq_neg_integral_sq`,
  `allenCahnEnergy1D_deriv_nonpos`.
- **Gross–Pitaevskii scaling and solitary-wave fidelity (Section 4.4)**:
  `gpeDimensionlessWavefunction`, `gpeSolitaryFidelity`,
  `gpeSolitaryFidelity_nonneg`, `gpeSolitaryFidelity_phase_invariant`.

## Source correspondence

- `pidosnet.tex`, Section 4.1 (`\label{eq: convection}`,
  lines 502–513), Section 4.3 (`\label{eq: ac}`, Eq. (44), lines 623–646), and Section 4.4
  (`eq: GP`, Eqs. (45)–(50), lines 771–809).
-/

@[expose] public section

namespace Papers.arxiv_2606_22514

/-! ### 1. One-Dimensional Periodic Convection Equation (Section 4.1) -/

section ConvectionEquation

/-- Exact traveling-wave shift solution `u(t, x) = u₀(x - β * t)` of the 1D linear convection
equation `∂_t u + β ∂_x u = 0`. -/
def convectionShiftSol (u₀ : ℝ → ℝ) (β t x : ℝ) : ℝ :=
  u₀ (x - β * t)

lemma convectionShiftSol_def (u₀ : ℝ → ℝ) (β t x : ℝ) :
    convectionShiftSol u₀ β t x = u₀ (x - β * t) := rfl

@[simp, grind =]
lemma convectionShiftSol_zero (u₀ : ℝ → ℝ) (β x : ℝ) :
    convectionShiftSol u₀ β 0 x = u₀ x := by
  simp [convectionShiftSol_def]

/-- Exact partial time derivative `∂_t (u₀(x - β t)) = -β * u₀'(x - β t)`. -/
theorem hasDerivAt_convectionShiftSol_time {u₀ : ℝ → ℝ} {u₀' β t x : ℝ}
    (hu₀ : HasDerivAt u₀ u₀' (x - β * t)) :
    HasDerivAt (fun s ↦ convectionShiftSol u₀ β s x) (-β * u₀') t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x - β * s) (0 - β * 1) t :=
    (hasDerivAt_const t x).fun_sub ((hasDerivAt_id t).const_mul β)
  have hcomp : HasDerivAt (fun s : ℝ ↦ u₀ (x - β * s)) (u₀' * (0 - β * 1)) t :=
    hu₀.comp t hlin
  convert hcomp using 1 <;> [rfl; ring]

/-- Exact partial spatial derivative `∂_x (u₀(x - β t)) = u₀'(x - β t)`. -/
theorem hasDerivAt_convectionShiftSol_space {u₀ : ℝ → ℝ} {u₀' β t x : ℝ}
    (hu₀ : HasDerivAt u₀ u₀' (x - β * t)) :
    HasDerivAt (fun y ↦ convectionShiftSol u₀ β t y) u₀' x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y - β * t) (1 - 0) x :=
    (hasDerivAt_id x).fun_sub (hasDerivAt_const x (β * t))
  have hcomp : HasDerivAt (fun y : ℝ ↦ u₀ (y - β * t)) (u₀' * (1 - 0)) x :=
    hu₀.comp x hlin
  convert hcomp using 1 <;> [rfl; ring]

/-- Exact satisfaction of the 1D convection PDE `∂_t u + β ∂_x u = 0` by `convectionShiftSol`. -/
theorem convectionShiftSol_satisfies_pde {u₀ : ℝ → ℝ} {u₀' β t x : ℝ}
    (hu₀ : HasDerivAt u₀ u₀' (x - β * t)) :
    deriv (fun s ↦ convectionShiftSol u₀ β s x) t +
      β * deriv (fun y ↦ convectionShiftSol u₀ β t y) x = 0 := by
  rw [(hasDerivAt_convectionShiftSol_time hu₀).deriv,
    (hasDerivAt_convectionShiftSol_space hu₀).deriv]
  ring

/-- Periodic boundary condition `u(t, -π) = u(t, π)` for `convectionShiftSol` whenever the initial
profile `u₀` is `2π`-periodic. -/
theorem convectionShiftSol_periodic {u₀ : ℝ → ℝ} (hper : Function.Periodic u₀ (2 * Real.pi))
    (β t : ℝ) :
    convectionShiftSol u₀ β t (-Real.pi) = convectionShiftSol u₀ β t Real.pi := by
  simp only [convectionShiftSol_def]
  have hshift : Real.pi - β * t = (-Real.pi - β * t) + 2 * Real.pi := by ring
  rw [hshift, hper]

end ConvectionEquation

/-! ### 2. One-Dimensional Allen–Cahn Free Energy and Dissipation Law (Section 4.3) -/

section AllenCahnEnergy

/-- Ginzburg–Landau / Allen–Cahn free energy functional
`E(u) = (0.0004 / 2) * ∫_{-1}^1 (u_x)^2 dx + ∫_{-1}^1 ((u^2 - 1)^2 / 4) dx` on `[-1, 1]`. -/
noncomputable def allenCahnEnergy1D (u : ℝ → ℝ) : ℝ :=
  (0.0004 / 2) * (∫ x in (-1 : ℝ)..1, (deriv u x) ^ 2) +
    ∫ x in (-1 : ℝ)..1, (u x ^ 2 - 1) ^ 2 / 4

lemma allenCahnEnergy1D_def (u : ℝ → ℝ) :
    allenCahnEnergy1D u =
      (0.0004 / 2) * (∫ x in (-1 : ℝ)..1, (deriv u x) ^ 2) +
        ∫ x in (-1 : ℝ)..1, (u x ^ 2 - 1) ^ 2 / 4 := rfl

/-- The 1D Allen–Cahn free energy is always nonnegative. -/
theorem allenCahnEnergy1D_nonneg (u : ℝ → ℝ) : 0 ≤ allenCahnEnergy1D u := by
  rw [allenCahnEnergy1D_def]
  have h1 : 0 ≤ ∫ x in (-1 : ℝ)..1, (deriv u x) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x in (-1 : ℝ)..1, (u x ^ 2 - 1) ^ 2 / 4 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ by positivity
  linarith

/-- The homogeneous equilibrium `u ≡ 1` has zero Allen–Cahn energy. -/
theorem allenCahnEnergy1D_eq_zero_of_const_one :
    allenCahnEnergy1D (fun _ ↦ 1) = 0 := by
  simp [allenCahnEnergy1D_def]

/-- The homogeneous equilibrium `u ≡ -1` has zero Allen–Cahn energy. -/
theorem allenCahnEnergy1D_eq_zero_of_const_neg_one :
    allenCahnEnergy1D (fun _ ↦ -1) = 0 := by
  simp [allenCahnEnergy1D_def]

/-- Exact Allen–Cahn energy dissipation identity: for a smooth periodic solution `u` of
`u_t - 0.0004 u_{xx} + (u^3 - u) = 0` on `[-1, 1]`, the time derivative of `allenCahnEnergy1D (u t)`
equals `- ∫_{-1}^1 (u_t(t, x))^2 dx`. -/
theorem allenCahnEnergy1D_deriv_eq_neg_integral_sq {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hpde : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      deriv (fun s ↦ u s x) t - 0.0004 * deriv (deriv (u t)) x + (u t x ^ 3 - u t x) = 0)
    (hbc : deriv (u t) 1 * deriv (fun s ↦ u s 1) t =
      deriv (u t) (-1) * deriv (fun s ↦ u s (-1)) t)
    (hdE : HasDerivAt (fun s ↦ allenCahnEnergy1D (u s))
      (0.0004 * (∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun s ↦ deriv (u s) x) t) +
        ∫ x in (-1 : ℝ)..1, (u t x ^ 3 - u t x) * deriv (fun s ↦ u s x) t) t)
    (hswap : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      deriv (fun s ↦ deriv (u s) x) t = deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)
    (hint_ibp : IntervalIntegrable
      (fun x ↦ deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t +
        deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)
      MeasureTheory.volume (-1) 1)
    (hint_uxx_ut : IntervalIntegrable
      (fun x ↦ deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t)
      MeasureTheory.volume (-1) 1)
    (hint_ux_utx : IntervalIntegrable
      (fun x ↦ deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x)
      MeasureTheory.volume (-1) 1)
    (hint_pot : IntervalIntegrable
      (fun x ↦ (u t x ^ 3 - u t x) * deriv (fun s ↦ u s x) t)
      MeasureTheory.volume (-1) 1)
    (hdiff_ux : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (deriv (u t)) (deriv (deriv (u t)) x) x)
    (hdiff_ut : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun y ↦ deriv (fun s ↦ u s y) t)
        (deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) x) :
    HasDerivAt (fun s ↦ allenCahnEnergy1D (u s))
      (- ∫ x in (-1 : ℝ)..1, (deriv (fun s ↦ u s x) t) ^ 2) t := by
  have hibp_zero :
      ∫ x in (-1 : ℝ)..1,
        (deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t +
          deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) = 0 := by
    have hprod : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt (fun y ↦ deriv (u t) y * deriv (fun s ↦ u s y) t)
          (deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t +
            deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) x := fun x hx ↦
      (hdiff_ux x hx).mul (hdiff_ut x hx)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprod hint_ibp, hbc, sub_self]
  have hibp_split :
      (∫ x in (-1 : ℝ)..1, deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t) +
        (∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x) = 0 := by
    rw [← intervalIntegral.integral_add hint_uxx_ut hint_ux_utx]
    exact hibp_zero
  have hibp_eq :
      ∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x =
        - ∫ x in (-1 : ℝ)..1, deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t := by
    linarith
  have hcongr_swap :
      ∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun s ↦ deriv (u s) x) t =
        ∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun y ↦ deriv (fun s ↦ u s y) t) x := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    rw [hswap x hx]
  have hpde_int :
      ∫ x in (-1 : ℝ)..1,
        (-0.0004 * (deriv (deriv (u t)) x * deriv (fun s ↦ u s x) t) +
          (u t x ^ 3 - u t x) * deriv (fun s ↦ u s x) t) =
        - ∫ x in (-1 : ℝ)..1, (deriv (fun s ↦ u s x) t) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have heq := hpde x hx
    have hmul := congrArg (· * deriv (fun s ↦ u s x) t) heq
    simp only [zero_mul] at hmul
    linarith [show (deriv (fun s ↦ u s x) t) ^ 2 =
      deriv (fun s ↦ u s x) t * deriv (fun s ↦ u s x) t by ring]
  have hlin :
      0.0004 * (∫ x in (-1 : ℝ)..1, deriv (u t) x * deriv (fun s ↦ deriv (u s) x) t) +
        (∫ x in (-1 : ℝ)..1, (u t x ^ 3 - u t x) * deriv (fun s ↦ u s x) t) =
        - ∫ x in (-1 : ℝ)..1, (deriv (fun s ↦ u s x) t) ^ 2 := by
    rw [hcongr_swap, hibp_eq, ← hpde_int,
      intervalIntegral.integral_add (hint_uxx_ut.const_mul (-0.0004)) hint_pot,
      intervalIntegral.integral_const_mul]
    ring
  rwa [hlin] at hdE

/-- Nonpositivity of the time derivative of the 1D Allen–Cahn free energy under the energy
dissipation law. -/
theorem allenCahnEnergy1D_deriv_nonpos {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hderiv : HasDerivAt (fun s ↦ allenCahnEnergy1D (u s))
      (-∫ x in (-1 : ℝ)..1, (deriv (fun s ↦ u s x) t) ^ 2) t) :
    deriv (fun s ↦ allenCahnEnergy1D (u s)) t ≤ 0 := by
  rw [hderiv.deriv]
  have hnonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, (deriv (fun s ↦ u s x) t) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  linarith

end AllenCahnEnergy

/-! ### 3. Gross–Pitaevskii Dimensionless Rescaling and Solitary-Wave Fidelity (Section 4.4) -/

section GrossPitaevskii

/-- Dimensionless rescaled wavefunction
`\tilde{ψ}(\tilde{t}, \tilde{x}) = ψ(\tilde{t} / ω, l \tilde{x}) / √(N / l)` of the 1D harmonic
Gross–Pitaevskii equation. -/
noncomputable def gpeDimensionlessWavefunction (N l ω : ℝ) (ψ : ℝ → ℝ → ℂ)
    (ttilde xtilde : ℝ) : ℂ :=
  ψ (ttilde / ω) (l * xtilde) / ((Real.sqrt (N / l) : ℝ) : ℂ)

lemma gpeDimensionlessWavefunction_def (N l ω : ℝ) (ψ : ℝ → ℝ → ℂ) (ttilde xtilde : ℝ) :
    gpeDimensionlessWavefunction N l ω ψ ttilde xtilde =
      ψ (ttilde / ω) (l * xtilde) / ((Real.sqrt (N / l) : ℝ) : ℂ) := rfl

/-- Solitary-wave fidelity `F = (1 / N^2) * |∫ ψ*(T_end, x) ψ(0, x) dx|^2` measuring overlap
between the initial wavefunction `ψ₀` and terminal wavefunction `ψT`. -/
noncomputable def gpeSolitaryFidelity (ψ₀ ψT : ℝ → ℂ) (N : ℝ) : ℝ :=
  (1 / N ^ 2) * ‖∫ x : ℝ, star (ψT x) * ψ₀ x‖ ^ 2

lemma gpeSolitaryFidelity_def (ψ₀ ψT : ℝ → ℂ) (N : ℝ) :
    gpeSolitaryFidelity ψ₀ ψT N = (1 / N ^ 2) * ‖∫ x : ℝ, star (ψT x) * ψ₀ x‖ ^ 2 := rfl

/-- Solitary-wave fidelity is always nonnegative. -/
theorem gpeSolitaryFidelity_nonneg (ψ₀ ψT : ℝ → ℂ) (N : ℝ) :
    0 ≤ gpeSolitaryFidelity ψ₀ ψT N := by
  rw [gpeSolitaryFidelity_def]
  positivity

/-- Global `U(1)` phase invariance of solitary-wave fidelity: if `ψT x = exp(I * θ) * ψ₀ x` for
a real phase `θ` and `∫ ‖ψ₀ x‖^2 dx = N > 0`, then `gpeSolitaryFidelity ψ₀ ψT N = 1`. -/
theorem gpeSolitaryFidelity_phase_invariant {ψ₀ ψT : ℝ → ℂ} {N : ℝ} (hN : 0 < N)
    (hnorm : ∫ x : ℝ, ‖ψ₀ x‖ ^ 2 = N) (θ : ℝ)
    (hphase : ∀ x : ℝ, ψT x = Complex.exp (Complex.I * θ) * ψ₀ x) :
    gpeSolitaryFidelity ψ₀ ψT N = 1 := by
  rw [gpeSolitaryFidelity_def]
  have hint_eq :
      (∫ x : ℝ, star (ψT x) * ψ₀ x) =
        star (Complex.exp (Complex.I * θ)) * ((∫ x : ℝ, ‖ψ₀ x‖ ^ 2 : ℝ) : ℂ) := by
    have hpt : ∀ x : ℝ,
        star (ψT x) * ψ₀ x = star (Complex.exp (Complex.I * θ)) * ((‖ψ₀ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [hphase x, star_mul, Complex.star_def, mul_right_comm, Complex.conj_mul',
        Complex.ofReal_pow, mul_comm]
    simp_rw [hpt, MeasureTheory.integral_const_mul, integral_complex_ofReal]
  rw [hint_eq, hnorm, norm_mul, norm_star, mul_comm Complex.I (θ : ℂ),
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hN]
  field_simp [hN.ne']

end GrossPitaevskii

end Papers.arxiv_2606_22514
end
