module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25887.Defs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Kinetic Fluctuation Decomposition and Crank-Nicolson Relaxation-Projection Step

This module formalizes the continuous well-balanced fluctuation equations and the discrete
relaxation-projection-source step (`R_2(Δt)`) from Sections 2.1 and 3 of Ávila León, Castro Díaz,
Gallardo, and Michel-Dansac (`arXiv:2605.25887v2`).

## Main declarations

- `Papers.«arxiv-2605.25887».kineticFluctuation_decomp`,
  `Papers.«arxiv-2605.25887».kineticFluctuation_pde_rhs`,
  `Papers.«arxiv-2605.25887».macroSource_fluctuation_sum`,
  `Papers.«arxiv-2605.25887».hasDerivAt_kineticEq_stationary_sum`: continuous fluctuation
  decomposition `f_± = f_±^e + (f_± - f_±^e)`, stationary transport balance, and recovery of
  `∂_t u = S(u, x) - S(u^e, x)`.
- `Papers.«arxiv-2605.25887».relaxationOmega`,
  `Papers.«arxiv-2605.25887».relaxationOmega_tendsto_two`,
  `Papers.«arxiv-2605.25887».two_sub_relaxationOmega_le`: Crank-Nicolson relaxation parameter `ω`,
  stiff scaling `2 - ω = O(Δt)` when `τ = O(Δt^2)`, and over-relaxation limit `ω → 2`.
- `Papers.«arxiv-2605.25887».crankNicolsonKineticPos`,
  `Papers.«arxiv-2605.25887».crankNicolsonKineticNeg`,
  `Papers.«arxiv-2605.25887».crankNicolsonKinetic_sum_eq`: unreduced Crank-Nicolson kinetic update
  and exact macroscopic conservation.
- `Papers.«arxiv-2605.25887».kineticProjectionPos`,
  `Papers.«arxiv-2605.25887».kineticProjectionNeg`: second-order over-relaxation kinetic
  projection update.
- `Papers.«arxiv-2605.25887».crankNicolsonSourceMap`,
  `Papers.«arxiv-2605.25887».IsCrankNicolsonSourceSol`,
  `Papers.«arxiv-2605.25887».crankNicolsonSourceStep`,
  `Papers.«arxiv-2605.25887».relaxationSourceStep`,
  `Papers.«arxiv-2605.25887».relaxationSourceStep_equilibrium_of_lipschitzOn`: Crank-Nicolson
  macroscopic source step, Lipschitz local uniqueness, and combined grid relaxation-projection
  operator `R_2(Δt)`.

## Source correspondence

- `arXiv:2605.25887v2`, Section 2.1, eqs. (2.8)–(2.10): `relaxationOmega`,
  `two_sub_relaxationOmega_le`, `relaxationOmega_tendsto_two`, `crankNicolsonKineticPos`,
  `crankNicolsonKineticNeg`, `crankNicolsonKinetic_sum_eq`, `kineticProjectionPos`,
  `kineticProjectionNeg`.
- Section 3, eqs. (3.1)–(3.3): `kineticFluctuation_decomp`, `kineticFluctuation_pde_rhs`,
  `kineticFluctuation_pde_rhs_neg`, `macroSource_fluctuation_sum`,
  `hasDerivAt_kineticEq_stationary_sum`.
- Section 3.1.1, eqs. (3.6)–(3.7): `crankNicolsonSourceMap`, `IsCrankNicolsonSourceSol`,
  `crankNicolsonSourceStep`, `relaxationSourceStep`, `relaxationSourceStep_equilibrium`,
  `relaxationSourceStep_equilibrium_of_lipschitzOn`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2605_25887

/-! ### Continuous Well-Balanced Fluctuation Decomposition -/

/-- Decomposition `f = f^e + (f - f^e)` into stationary projection `f^e = m_±(u^e)` and kinetic
fluctuation `f - f^e`. -/
theorem kineticFluctuation_decomp {E : Type*} [AddCommGroup E] (f fEq : E) :
    fEq + (f - fEq) = f :=
  add_sub_cancel fEq f

section ContinuousFluctuations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Subtracting the stationary kinetic right-hand side `g_+^e + τ⁻¹(m_+(u^e) - f_+^e)` from the
transient right-hand side `g_+ + τ⁻¹(m_+(u) - f_+)` under `f_+^e = m_+(u^e)` yields the exact
fluctuation source `g_+ - g_+^e + τ⁻¹(m_+(u) - f_+)`. -/
theorem kineticFluctuation_pde_rhs (flux : E → E) (lam tau : ℝ) (g gEq u uEq f : E) :
    (g + tau⁻¹ • (kineticEqPos flux lam u - f)) -
        (gEq + tau⁻¹ • (kineticEqPos flux lam uEq - kineticEqPos flux lam uEq)) =
      (g - gEq) + tau⁻¹ • (kineticEqPos flux lam u - f) := by
  rw [sub_self, smul_zero, add_zero]
  abel

/-- Negative-velocity counterpart of `kineticFluctuation_pde_rhs` for `m_-`. -/
theorem kineticFluctuation_pde_rhs_neg (flux : E → E) (lam tau : ℝ) (g gEq u uEq f : E) :
    (g + tau⁻¹ • (kineticEqNeg flux lam u - f)) -
        (gEq + tau⁻¹ • (kineticEqNeg flux lam uEq - kineticEqNeg flux lam uEq)) =
      (g - gEq) + tau⁻¹ • (kineticEqNeg flux lam u - f) := by
  rw [sub_self, smul_zero, add_zero]
  abel

/-- Summing the positive and negative fluctuation relaxation-source right-hand sides under
`f_+ + f_- = u` recovers the modified macroscopic source evolution `S(u, x) - S(u^e, x)`. -/
theorem macroSource_fluctuation_sum {flux : E → E} (source : E → ℝ → E) (lam tau : ℝ)
    {u uEq fPos fNeg : E} (hcons : fPos + fNeg = u)
    (hdiff : DifferentiableAt ℝ flux u) (hdiffEq : DifferentiableAt ℝ flux uEq) (x : ℝ) :
    ((kineticSourcePos flux source lam u x - kineticSourcePos flux source lam uEq x) +
        tau⁻¹ • (kineticEqPos flux lam u - fPos)) +
      ((kineticSourceNeg flux source lam u x - kineticSourceNeg flux source lam uEq x) +
        tau⁻¹ • (kineticEqNeg flux lam u - fNeg)) =
      source u x - source uEq x := by
  have hrel : (kineticEqPos flux lam u - fPos) + (kineticEqNeg flux lam u - fNeg) = 0 := by
    calc
      (kineticEqPos flux lam u - fPos) + (kineticEqNeg flux lam u - fNeg)
          = (kineticEqPos flux lam u + kineticEqNeg flux lam u) - (fPos + fNeg) := by abel
      _ = u - u := by rw [kineticEqPos_add_kineticEqNeg, hcons]
      _ = 0 := sub_self u
  calc
    ((kineticSourcePos flux source lam u x - kineticSourcePos flux source lam uEq x) +
        tau⁻¹ • (kineticEqPos flux lam u - fPos)) +
      ((kineticSourceNeg flux source lam u x - kineticSourceNeg flux source lam uEq x) +
        tau⁻¹ • (kineticEqNeg flux lam u - fNeg))
        = (kineticSourcePos flux source lam u x + kineticSourceNeg flux source lam u x) -
            (kineticSourcePos flux source lam uEq x + kineticSourceNeg flux source lam uEq x) +
            tau⁻¹ • ((kineticEqPos flux lam u - fPos) + (kineticEqNeg flux lam u - fNeg)) := by
          rw [smul_add]
          abel
    _ = source u x - source uEq x := by
          rw [hrel, smul_zero, add_zero,
            kineticSourcePos_add_kineticSourceNeg source lam hdiff x,
            kineticSourcePos_add_kineticSourceNeg source lam hdiffEq x]

end ContinuousFluctuations

/-- For any smooth stationary solution `uEq` of `B : BalanceLaw m` and `f_±^e(x) = m_±(uEq(x))`,
the stationary transport terms `+λ ∂_x f_+^e` and `-λ ∂_x f_-^e` are well-defined and sum
identically to `S(uEq(x), x)` via `∂_x F(uEq(x)) = S(uEq(x), x)`. -/
theorem hasDerivAt_kineticEq_stationary_sum {m : ℕ} (B : BalanceLaw m)
    {uEq : ℝ → EuclideanSpace ℝ (Fin m)} (hstat : B.IsStationarySolution uEq) (lam : ℝ) (x : ℝ) :
    ∃ gEqPos gEqNeg : EuclideanSpace ℝ (Fin m),
      HasDerivAt (fun y ↦ lam • kineticEqPos B.flux lam (uEq y)) gEqPos x ∧
      HasDerivAt (fun y ↦ -(lam • kineticEqNeg B.flux lam (uEq y))) gEqNeg x ∧
      (lam ≠ 0 → gEqPos + gEqNeg = B.source (uEq x) x) := by
  have hu : HasDerivAt uEq (deriv uEq x) x := (hstat.differentiable x).hasDerivAt
  have hf : HasDerivAt (fun y ↦ B.flux (uEq y)) (B.source (uEq x) x) x := hstat.hasDerivAt_flux x
  have hmP : HasDerivAt (fun y ↦ kineticEqPos B.flux lam (uEq y))
      ((2⁻¹ : ℝ) • deriv uEq x + (2 * lam)⁻¹ • B.source (uEq x) x) x := by
    simp only [kineticEqPos_apply]
    exact (hu.const_smul (2⁻¹ : ℝ)).add (hf.const_smul (2 * lam)⁻¹)
  have hmN : HasDerivAt (fun y ↦ kineticEqNeg B.flux lam (uEq y))
      ((2⁻¹ : ℝ) • deriv uEq x - (2 * lam)⁻¹ • B.source (uEq x) x) x := by
    simp only [kineticEqNeg_apply]
    exact (hu.const_smul (2⁻¹ : ℝ)).sub (hf.const_smul (2 * lam)⁻¹)
  refine ⟨lam • ((2⁻¹ : ℝ) • deriv uEq x + (2 * lam)⁻¹ • B.source (uEq x) x),
    -(lam • ((2⁻¹ : ℝ) • deriv uEq x - (2 * lam)⁻¹ • B.source (uEq x) x)),
    hmP.const_smul lam, (hmN.const_smul lam).neg, fun hlam ↦ ?_⟩
  have h2 : lam * (2 * lam)⁻¹ = (2⁻¹ : ℝ) := by field_simp [hlam]
  rw [smul_add, smul_sub, smul_smul, smul_smul, h2]
  module

/-! ### Crank-Nicolson Relaxation Parameter -/

/-- Crank-Nicolson relaxation parameter `ω = (Δt / τ) / (1 + Δt / (2 τ))`. -/
noncomputable def relaxationOmega (dt tau : ℝ) : ℝ :=
  (dt / tau) / (1 + dt / (2 * tau))

lemma relaxationOmega_def (dt tau : ℝ) :
    relaxationOmega dt tau = (dt / tau) / (1 + dt / (2 * tau)) := by rfl

lemma relaxationOmega_apply (dt tau : ℝ) :
    relaxationOmega dt tau = (dt / tau) / (1 + dt / (2 * tau)) := by rfl

@[simp]
lemma relaxationOmega_zero_dt (tau : ℝ) : relaxationOmega 0 tau = 0 := by
  rw [relaxationOmega_apply, zero_div, zero_div]

/-- Rational simplification `ω(Δt, τ) = 2 Δt / (2 τ + Δt)` for `τ ≠ 0`. -/
theorem relaxationOmega_eq_two_mul_div {dt tau : ℝ} (htau : tau ≠ 0) :
    relaxationOmega dt tau = 2 * dt / (2 * tau + dt) := by
  rw [relaxationOmega_apply]
  have h2tau : 2 * tau ≠ 0 := mul_ne_zero two_ne_zero htau
  field_simp

/-- For `τ > 0` and `Δt ≥ 0`, `0 ≤ ω(Δt, τ)`. -/
theorem relaxationOmega_nonneg {dt tau : ℝ} (hdt : 0 ≤ dt) (htau : 0 < tau) :
    0 ≤ relaxationOmega dt tau := by
  rw [relaxationOmega_eq_two_mul_div htau.ne']
  positivity

/-- For `τ > 0` and `Δt ≥ 0`, `ω(Δt, τ) < 2`. -/
theorem relaxationOmega_lt_two {dt tau : ℝ} (hdt : 0 ≤ dt) (htau : 0 < tau) :
    relaxationOmega dt tau < 2 := by
  rw [relaxationOmega_eq_two_mul_div htau.ne', div_lt_iff₀ (by positivity)]
  linarith

/-- Deviation from the over-relaxation limit `2`: `2 - ω(Δt, τ) = 4 τ / (2 τ + Δt)` when
`τ ≠ 0` and `2 τ + Δt ≠ 0`. -/
theorem two_sub_relaxationOmega {dt tau : ℝ} (htau : tau ≠ 0) (hden : 2 * tau + dt ≠ 0) :
    2 - relaxationOmega dt tau = 4 * tau / (2 * tau + dt) := by
  rw [relaxationOmega_eq_two_mul_div htau]
  field_simp
  ring

/-- In the stiff regime `0 < τ ≤ C Δt^2` with `Δt > 0`, `2 - ω(Δt, τ) ≤ 4 C Δt`, establishing
`ω = 2 - O(Δt)`. -/
theorem two_sub_relaxationOmega_le {dt tau C : ℝ} (hdt : 0 < dt) (htau : 0 < tau)
    (hscale : tau ≤ C * dt ^ 2) :
    2 - relaxationOmega dt tau ≤ 4 * C * dt := by
  have hC : 0 ≤ C := by nlinarith [sq_pos_of_pos hdt]
  rw [two_sub_relaxationOmega htau.ne' (by positivity), div_le_iff₀ (by positivity)]
  nlinarith

/-- Over-relaxation limit `lim_{τ → 0⁺} ω(Δt, τ) = 2` for fixed `Δt > 0`. -/
theorem relaxationOmega_tendsto_two {dt : ℝ} (hdt : 0 < dt) :
    Filter.Tendsto (relaxationOmega dt) (𝓝[>] 0) (𝓝 2) := by
  have hcont : ContinuousAt (fun tau : ℝ ↦ 2 * dt / (2 * tau + dt)) 0 := by
    refine ContinuousAt.div continuousAt_const ?_ (by linarith)
    exact (continuousAt_const.mul continuousAt_id).add continuousAt_const
  have hlim : Filter.Tendsto (fun tau : ℝ ↦ 2 * dt / (2 * tau + dt)) (𝓝[>] 0) (𝓝 2) := by
    simpa [mul_div_cancel_right₀ (2 : ℝ) hdt.ne'] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with tau htau
  exact (relaxationOmega_eq_two_mul_div (Set.mem_Ioi.mp htau).ne').symm

/-! ### Crank-Nicolson Kinetic Relaxation and Projection Operators -/

section DiscreteRelaxation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Full Crank-Nicolson kinetic relaxation update retaining the `ω τ` kinetic source average
`(g_+(u^{n,*}, x) + g_+(u^{n+1,*}, x)) / 2`. -/
noncomputable def crankNicolsonKineticPos (flux : E → E) (source : E → ℝ → E)
    (lam dt tau x : ℝ) (fPosStar uStar uNextStar : E) : E :=
  let omega := relaxationOmega dt tau
  (1 - omega) • fPosStar +
    (omega * tau / 2) •
      (kineticSourcePos flux source lam uStar x + kineticSourcePos flux source lam uNextStar x) +
    (omega / 2) • (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar)

/-- Negative-velocity counterpart of `crankNicolsonKineticPos`. -/
noncomputable def crankNicolsonKineticNeg (flux : E → E) (source : E → ℝ → E)
    (lam dt tau x : ℝ) (fNegStar uStar uNextStar : E) : E :=
  let omega := relaxationOmega dt tau
  (1 - omega) • fNegStar +
    (omega * tau / 2) •
      (kineticSourceNeg flux source lam uStar x + kineticSourceNeg flux source lam uNextStar x) +
    (omega / 2) • (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar)

lemma crankNicolsonKineticPos_def (flux : E → E) (source : E → ℝ → E)
    (lam dt tau x : ℝ) (fPosStar uStar uNextStar : E) :
    crankNicolsonKineticPos flux source lam dt tau x fPosStar uStar uNextStar =
      (1 - relaxationOmega dt tau) • fPosStar +
        (relaxationOmega dt tau * tau / 2) •
          (kineticSourcePos flux source lam uStar x +
            kineticSourcePos flux source lam uNextStar x) +
        (relaxationOmega dt tau / 2) •
          (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar) := by rfl

lemma crankNicolsonKineticNeg_def (flux : E → E) (source : E → ℝ → E)
    (lam dt tau x : ℝ) (fNegStar uStar uNextStar : E) :
    crankNicolsonKineticNeg flux source lam dt tau x fNegStar uStar uNextStar =
      (1 - relaxationOmega dt tau) • fNegStar +
        (relaxationOmega dt tau * tau / 2) •
          (kineticSourceNeg flux source lam uStar x +
            kineticSourceNeg flux source lam uNextStar x) +
        (relaxationOmega dt tau / 2) •
          (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar) := by rfl

/-- Exact macroscopic conservation `f_+^{n+1} + f_-^{n+1} = u^{n+1,*}` of the unreduced
Crank-Nicolson kinetic update when `u^{n+1,*}` solves the Crank-Nicolson ODE step
`u^{n+1,*} = u^{n,*} + (Δt / 2)(S(u^{n,*}, x) + S(u^{n+1,*}, x))`. -/
theorem crankNicolsonKinetic_sum_eq {flux : E → E} (source : E → ℝ → E)
    {lam dt tau x : ℝ} (hdt : 0 < dt) (htau : 0 < tau)
    {fPosStar fNegStar uStar uNextStar : E}
    (hf : fPosStar + fNegStar = uStar)
    (hd1 : DifferentiableAt ℝ flux uStar) (hd2 : DifferentiableAt ℝ flux uNextStar)
    (hcn : uNextStar = uStar + (dt / 2) • (source uStar x + source uNextStar x)) :
    crankNicolsonKineticPos flux source lam dt tau x fPosStar uStar uNextStar +
      crankNicolsonKineticNeg flux source lam dt tau x fNegStar uStar uNextStar = uNextStar := by
  rw [crankNicolsonKineticPos_def, crankNicolsonKineticNeg_def]
  have hS : (dt / 2) • (source uStar x + source uNextStar x) = uNextStar - uStar :=
    eq_sub_of_add_eq' hcn.symm
  have hcoef : relaxationOmega dt tau / 2 + relaxationOmega dt tau * tau / dt = 1 := by
    rw [relaxationOmega_eq_two_mul_div htau.ne']
    have hden : 2 * tau + dt ≠ 0 := by positivity
    have hdt0 : dt ≠ 0 := hdt.ne'
    field_simp
    ring
  have htauTerm :
      (relaxationOmega dt tau * tau / 2) • (source uStar x + source uNextStar x) =
        (relaxationOmega dt tau * tau / dt) • (uNextStar - uStar) := by
    calc
      (relaxationOmega dt tau * tau / 2) • (source uStar x + source uNextStar x)
          = (relaxationOmega dt tau * tau / dt) •
              ((dt / 2) • (source uStar x + source uNextStar x)) := by
            rw [smul_smul]
            congr 1
            have hdt0 : dt ≠ 0 := hdt.ne'
            field_simp
      _ = (relaxationOmega dt tau * tau / dt) • (uNextStar - uStar) := by rw [hS]
  calc
    ((1 - relaxationOmega dt tau) • fPosStar +
        (relaxationOmega dt tau * tau / 2) •
          (kineticSourcePos flux source lam uStar x +
            kineticSourcePos flux source lam uNextStar x) +
        (relaxationOmega dt tau / 2) •
          (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar)) +
      ((1 - relaxationOmega dt tau) • fNegStar +
        (relaxationOmega dt tau * tau / 2) •
          (kineticSourceNeg flux source lam uStar x +
            kineticSourceNeg flux source lam uNextStar x) +
        (relaxationOmega dt tau / 2) •
          (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar))
        = (1 - relaxationOmega dt tau) • (fPosStar + fNegStar) +
            (relaxationOmega dt tau * tau / 2) •
              ((kineticSourcePos flux source lam uStar x +
                  kineticSourceNeg flux source lam uStar x) +
                (kineticSourcePos flux source lam uNextStar x +
                  kineticSourceNeg flux source lam uNextStar x)) +
            (relaxationOmega dt tau / 2) •
              ((kineticEqPos flux lam uStar + kineticEqNeg flux lam uStar) +
                (kineticEqPos flux lam uNextStar + kineticEqNeg flux lam uNextStar)) := by
          module
    _ = (1 - relaxationOmega dt tau) • uStar +
          (relaxationOmega dt tau * tau / 2) • (source uStar x + source uNextStar x) +
          (relaxationOmega dt tau / 2) • (uStar + uNextStar) := by
          rw [hf, kineticSourcePos_add_kineticSourceNeg source lam hd1 x,
            kineticSourcePos_add_kineticSourceNeg source lam hd2 x,
            kineticEqPos_add_kineticEqNeg, kineticEqPos_add_kineticEqNeg]
    _ = (1 - (relaxationOmega dt tau / 2 + relaxationOmega dt tau * tau / dt)) • uStar +
          (relaxationOmega dt tau / 2 + relaxationOmega dt tau * tau / dt) • uNextStar := by
          rw [htauTerm]
          module
    _ = uNextStar := by
          rw [hcoef, sub_self, zero_smul, zero_add, one_smul]

/-- Second-order over-relaxation kinetic projection update for `f_+`:
`f_+^{n+1} = (1 - ω) f_+^{n,*} + (ω / 2)(m_+(u^{n,*}) + m_+(u^{n+1,*}))`. -/
noncomputable def kineticProjectionPos (flux : E → E) (lam omega : ℝ)
    (fPosStar uStar uNextStar : E) : E :=
  (1 - omega) • fPosStar +
    (omega / 2) • (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar)

/-- Second-order over-relaxation kinetic projection update for `f_-`:
`f_-^{n+1} = (1 - ω) f_-^{n,*} + (ω / 2)(m_-(u^{n,*}) + m_-(u^{n+1,*}))`. -/
noncomputable def kineticProjectionNeg (flux : E → E) (lam omega : ℝ)
    (fNegStar uStar uNextStar : E) : E :=
  (1 - omega) • fNegStar +
    (omega / 2) • (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar)

lemma kineticProjectionPos_def (flux : E → E) (lam omega : ℝ)
    (fPosStar uStar uNextStar : E) :
    kineticProjectionPos flux lam omega fPosStar uStar uNextStar =
      (1 - omega) • fPosStar +
        (omega / 2) • (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar) := by rfl

lemma kineticProjectionNeg_def (flux : E → E) (lam omega : ℝ)
    (fNegStar uStar uNextStar : E) :
    kineticProjectionNeg flux lam omega fNegStar uStar uNextStar =
      (1 - omega) • fNegStar +
        (omega / 2) • (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar) := by rfl

lemma kineticProjectionPos_apply (flux : E → E) (lam omega : ℝ)
    (fPosStar uStar uNextStar : E) :
    kineticProjectionPos flux lam omega fPosStar uStar uNextStar =
      (1 - omega) • fPosStar +
        (omega / 2) • (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar) := by rfl

lemma kineticProjectionNeg_apply (flux : E → E) (lam omega : ℝ)
    (fNegStar uStar uNextStar : E) :
    kineticProjectionNeg flux lam omega fNegStar uStar uNextStar =
      (1 - omega) • fNegStar +
        (omega / 2) • (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar) := by rfl

/-- Summing `f_-^{n+1} + f_+^{n+1}` in the over-relaxation projection update yields
`(1 - ω / 2) u^{n,*} + (ω / 2) u^{n+1,*}` whenever `f_-^{n,*} + f_+^{n,*} = u^{n,*}`. -/
theorem kineticProjectionNeg_add_kineticProjectionPos (flux : E → E) (lam omega : ℝ)
    {fNegStar fPosStar uStar : E} (hsum : fNegStar + fPosStar = uStar) (uNextStar : E) :
    kineticProjectionNeg flux lam omega fNegStar uStar uNextStar +
      kineticProjectionPos flux lam omega fPosStar uStar uNextStar =
      (1 - omega / 2) • uStar + (omega / 2) • uNextStar := by
  rw [kineticProjectionNeg_apply, kineticProjectionPos_apply]
  calc
    ((1 - omega) • fNegStar +
        (omega / 2) • (kineticEqNeg flux lam uStar + kineticEqNeg flux lam uNextStar)) +
      ((1 - omega) • fPosStar +
        (omega / 2) • (kineticEqPos flux lam uStar + kineticEqPos flux lam uNextStar))
        = (1 - omega) • (fNegStar + fPosStar) +
            (omega / 2) • ((kineticEqNeg flux lam uStar + kineticEqPos flux lam uStar) +
              (kineticEqNeg flux lam uNextStar + kineticEqPos flux lam uNextStar)) := by
          module
    _ = (1 - omega) • uStar + (omega / 2) • (uStar + uNextStar) := by
          rw [hsum, kineticEqNeg_add_kineticEqPos, kineticEqNeg_add_kineticEqPos]
    _ = (1 - omega / 2) • uStar + (omega / 2) • uNextStar := by module

/-- Exact invariance of `m_+(u^e)` under the kinetic projection update for any relaxation weight
`ω`. -/
@[simp]
theorem kineticProjectionPos_equilibrium (flux : E → E) (lam omega : ℝ) (uEq : E) :
    kineticProjectionPos flux lam omega (kineticEqPos flux lam uEq) uEq uEq =
      kineticEqPos flux lam uEq := by
  rw [kineticProjectionPos_apply]
  module

/-- Exact invariance of `m_-(u^e)` under the kinetic projection update for any relaxation weight
`ω`. -/
@[simp]
theorem kineticProjectionNeg_equilibrium (flux : E → E) (lam omega : ℝ) (uEq : E) :
    kineticProjectionNeg flux lam omega (kineticEqNeg flux lam uEq) uEq uEq =
      kineticEqNeg flux lam uEq := by
  rw [kineticProjectionNeg_apply]
  module

/-- Macroscopic equilibrium invariance `f_-^{n+1} + f_+^{n+1} = u^e` under kinetic projection
whenever `f_-^{n,*} + f_+^{n,*} = u^e` and `u^{n,*} = u^{n+1,*} = u^e`. -/
theorem kineticProjection_sum_equilibrium (flux : E → E) (lam omega : ℝ)
    {fNegStar fPosStar uEq : E} (hsum : fNegStar + fPosStar = uEq) :
    kineticProjectionNeg flux lam omega fNegStar uEq uEq +
      kineticProjectionPos flux lam omega fPosStar uEq uEq = uEq := by
  rw [kineticProjectionNeg_add_kineticProjectionPos flux lam omega hsum uEq]
  module

/-! ### Crank-Nicolson Macroscopic Source Step and Grid Operator `R_2(Δt)` -/

/-- Fixed-point operator for the Crank-Nicolson macroscopic source step:
`v ↦ u^* + (Δt / 2)(S(u^*, x) + S(v, x) - 2 S(u^e, x))`. -/
noncomputable def crankNicolsonSourceMap (source : E → ℝ → E) (dt x : ℝ)
    (uStar uEqCell v : E) : E :=
  uStar + (dt / 2) • (source uStar x + source v x - (2 : ℝ) • source uEqCell x)

lemma crankNicolsonSourceMap_def (source : E → ℝ → E) (dt x : ℝ) (uStar uEqCell v : E) :
    crankNicolsonSourceMap source dt x uStar uEqCell v =
      uStar + (dt / 2) • (source uStar x + source v x - (2 : ℝ) • source uEqCell x) := by rfl

lemma crankNicolsonSourceMap_apply (source : E → ℝ → E) (dt x : ℝ) (uStar uEqCell v : E) :
    crankNicolsonSourceMap source dt x uStar uEqCell v =
      uStar + (dt / 2) • (source uStar x + source v x - (2 : ℝ) • source uEqCell x) := by rfl

/-- Implicit solution predicate for the Crank-Nicolson macroscopic source update. -/
def IsCrankNicolsonSourceSol (source : E → ℝ → E) (dt x : ℝ)
    (uStar uEqCell uNextStar : E) : Prop :=
  uNextStar = crankNicolsonSourceMap source dt x uStar uEqCell uNextStar

lemma isCrankNicolsonSourceSol_def (source : E → ℝ → E) (dt x : ℝ)
    (uStar uEqCell uNextStar : E) :
    IsCrankNicolsonSourceSol source dt x uStar uEqCell uNextStar =
      (uNextStar = crankNicolsonSourceMap source dt x uStar uEqCell uNextStar) := by rfl

@[simp]
lemma isCrankNicolsonSourceSol_iff {source : E → ℝ → E} {dt x : ℝ}
    {uStar uEqCell uNextStar : E} :
    IsCrankNicolsonSourceSol source dt x uStar uEqCell uNextStar ↔
      uNextStar = crankNicolsonSourceMap source dt x uStar uEqCell uNextStar := by rfl

/-- At `u^* = u^e`, `u^{n+1,*} = u^e` unconditionally fixes `crankNicolsonSourceMap`. -/
@[simp]
theorem crankNicolsonSourceMap_equilibrium (source : E → ℝ → E) (dt x : ℝ) (uEqCell : E) :
    crankNicolsonSourceMap source dt x uEqCell uEqCell uEqCell = uEqCell := by
  rw [crankNicolsonSourceMap_apply]
  have hzero : source uEqCell x + source uEqCell x - (2 : ℝ) • source uEqCell x = 0 := by
    module
  rw [hzero, smul_zero, add_zero]

/-- `u^e` is always a solution of `IsCrankNicolsonSourceSol` when starting from `u^* = u^e`. -/
theorem isCrankNicolsonSourceSol_equilibrium (source : E → ℝ → E) (dt x : ℝ) (uEqCell : E) :
    IsCrankNicolsonSourceSol source dt x uEqCell uEqCell uEqCell := by
  rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_equilibrium]

/-- At `Δt = 0`, `u^*` is the unique solution of `IsCrankNicolsonSourceSol`. -/
theorem isCrankNicolsonSourceSol_zero_dt_iff (source : E → ℝ → E) (x : ℝ)
    (uStar uEqCell v : E) :
    IsCrankNicolsonSourceSol source 0 x uStar uEqCell v ↔ v = uStar := by
  rw [isCrankNicolsonSourceSol_iff, crankNicolsonSourceMap_apply]
  simp

/-- Local uniqueness of the Crank-Nicolson source step on a set `D ⊆ E` under the Lipschitz step
bound `|Δt| * L < 2`. -/
theorem eq_of_isCrankNicolsonSourceSol_on {source : E → ℝ → E} {D : Set E} {dt x L : ℝ}
    {uStar uEqCell v w : E} (hv : v ∈ D) (hw : w ∈ D)
    (hlip : ∀ a ∈ D, ∀ b ∈ D, ‖source a x - source b x‖ ≤ L * ‖a - b‖)
    (hstep : |dt| * L < 2)
    (hsolv : IsCrankNicolsonSourceSol source dt x uStar uEqCell v)
    (hsolw : IsCrankNicolsonSourceSol source dt x uStar uEqCell w) :
    v = w := by
  by_contra hne
  have hpos : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hdiff : v - w = (dt / 2) • (source v x - source w x) := by
    rw [isCrankNicolsonSourceSol_iff] at hsolv hsolw
    calc
      v - w = crankNicolsonSourceMap source dt x uStar uEqCell v -
          crankNicolsonSourceMap source dt x uStar uEqCell w := by rw [← hsolv, ← hsolw]
      _ = (dt / 2) • (source v x - source w x) := by
          rw [crankNicolsonSourceMap_apply, crankNicolsonSourceMap_apply]
          module
  have hnorm : ‖v - w‖ ≤ (|dt| / 2) * (L * ‖v - w‖) := by
    calc
      ‖v - w‖ = ‖(dt / 2) • (source v x - source w x)‖ := by rw [hdiff]
      _ = |dt / 2| * ‖source v x - source w x‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = (|dt| / 2) * ‖source v x - source w x‖ := by
        rw [abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
      _ ≤ (|dt| / 2) * (L * ‖v - w‖) :=
        mul_le_mul_of_nonneg_left (hlip v hv w hw) (by positivity)
  nlinarith

/-- Single-valued Crank-Nicolson source update on localization set `D ⊆ E`: returns the unique
solution `v ∈ D` of the Crank-Nicolson fixed-point equation whenever one exists uniquely in `D`,
and `uStar` otherwise. -/
noncomputable def crankNicolsonSourceStep (source : E → ℝ → E) (D : Set E) (dt x : ℝ)
    (uStar uEqCell : E) : E := by
  classical
  exact if h : ∃ v : E, v ∈ D ∧ IsCrankNicolsonSourceSol source dt x uStar uEqCell v ∧
      ∀ w ∈ D, IsCrankNicolsonSourceSol source dt x uStar uEqCell w → w = v
    then h.choose else uStar

/-- If `v ∈ D` is the unique solution in `D` of `IsCrankNicolsonSourceSol`, then
`crankNicolsonSourceStep` evaluates to `v`. -/
theorem crankNicolsonSourceStep_eq_of_unique {source : E → ℝ → E} {D : Set E} {dt x : ℝ}
    {uStar uEqCell v : E} (hvD : v ∈ D)
    (hsol : IsCrankNicolsonSourceSol source dt x uStar uEqCell v)
    (huniq : ∀ w ∈ D, IsCrankNicolsonSourceSol source dt x uStar uEqCell w → w = v) :
    crankNicolsonSourceStep source D dt x uStar uEqCell = v := by
  unfold crankNicolsonSourceStep
  split
  · next h => exact huniq _ h.choose_spec.1 h.choose_spec.2.1
  · next h => exact False.elim (h ⟨v, hvD, hsol, huniq⟩)

/-- Equilibrium invariance of `crankNicolsonSourceStep`: `crankNicolsonSourceStep` fixes
`uEqCell` whenever `uEqCell` is the unique Crank-Nicolson solution in `D` starting from
`uEqCell`. -/
theorem crankNicolsonSourceStep_equilibrium (source : E → ℝ → E) (D : Set E) (dt x : ℝ)
    (uEqCell : E)
    (huniq : ∀ w ∈ D, IsCrankNicolsonSourceSol source dt x uEqCell uEqCell w → w = uEqCell) :
    crankNicolsonSourceStep source D dt x uEqCell uEqCell = uEqCell := by
  unfold crankNicolsonSourceStep
  split
  · next h => exact huniq _ h.choose_spec.1 h.choose_spec.2.1
  · rfl

/-- Lipschitz criterion discharging the uniqueness hypothesis of
`crankNicolsonSourceStep_equilibrium`. -/
theorem crankNicolsonSourceStep_equilibrium_of_lipschitzOn {source : E → ℝ → E} {D : Set E}
    {dt x L : ℝ} {uEqCell : E} (huEq : uEqCell ∈ D)
    (hlip : ∀ a ∈ D, ∀ b ∈ D, ‖source a x - source b x‖ ≤ L * ‖a - b‖)
    (hstep : |dt| * L < 2) :
    crankNicolsonSourceStep source D dt x uEqCell uEqCell = uEqCell := by
  refine crankNicolsonSourceStep_equilibrium source D dt x uEqCell fun w hw hsolw ↦ ?_
  exact eq_of_isCrankNicolsonSourceSol_on hw huEq hlip hstep hsolw
    (isCrankNicolsonSourceSol_equilibrium source dt x uEqCell)

/-- Combined grid relaxation-projection-source step `R_2(Δt)` mapping a transported kinetic state
`(f_-, f_+)` on index type `ι` to `(f_-^{n+1}, f_+^{n+1})` via the Crank-Nicolson source update and
over-relaxation kinetic projection. -/
noncomputable def relaxationSourceStep {ι : Type*} (flux : E → E) (source : E → ℝ → E)
    (D : ι → Set E) (xGrid : ι → ℝ) (uEqAvg : ι → E) (lam omega dt : ℝ)
    (fStar : (ι → E) × (ι → E)) : (ι → E) × (ι → E) :=
  let uStar : ι → E := fun i ↦ fStar.1 i + fStar.2 i
  let uNextStar : ι → E := fun i ↦
    crankNicolsonSourceStep source (D i) dt (xGrid i) (uStar i) (uEqAvg i)
  (fun i ↦ kineticProjectionNeg flux lam omega (fStar.1 i) (uStar i) (uNextStar i),
   fun i ↦ kineticProjectionPos flux lam omega (fStar.2 i) (uStar i) (uNextStar i))

lemma relaxationSourceStep_def {ι : Type*} (flux : E → E) (source : E → ℝ → E)
    (D : ι → Set E) (xGrid : ι → ℝ) (uEqAvg : ι → E) (lam omega dt : ℝ)
    (fStar : (ι → E) × (ι → E)) :
    relaxationSourceStep flux source D xGrid uEqAvg lam omega dt fStar =
      (fun i ↦ kineticProjectionNeg flux lam omega (fStar.1 i) (fStar.1 i + fStar.2 i)
          (crankNicolsonSourceStep source (D i) dt (xGrid i) (fStar.1 i + fStar.2 i) (uEqAvg i)),
       fun i ↦ kineticProjectionPos flux lam omega (fStar.2 i) (fStar.1 i + fStar.2 i)
          (crankNicolsonSourceStep source (D i) dt (xGrid i) (fStar.1 i + fStar.2 i)
            (uEqAvg i))) := by rfl

/-- Exact equilibrium preservation of the grid operator `R_2(Δt)` at `(m_-(u_i^e), m_+(u_i^e))`. -/
theorem relaxationSourceStep_equilibrium {ι : Type*} (flux : E → E) (source : E → ℝ → E)
    (D : ι → Set E) (xGrid : ι → ℝ) (uEqAvg : ι → E) (lam omega dt : ℝ)
    (huniq : ∀ i : ι, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol source dt (xGrid i) (uEqAvg i) (uEqAvg i) w → w = uEqAvg i) :
    relaxationSourceStep flux source D xGrid uEqAvg lam omega dt
      (fun i ↦ kineticEqNeg flux lam (uEqAvg i), fun i ↦ kineticEqPos flux lam (uEqAvg i)) =
      (fun i ↦ kineticEqNeg flux lam (uEqAvg i), fun i ↦ kineticEqPos flux lam (uEqAvg i)) := by
  rw [relaxationSourceStep_def]
  ext i <;>
    simp [kineticEqNeg_add_kineticEqPos, crankNicolsonSourceStep_equilibrium _ _ _ _ _ (huniq i)]

/-- Cellwise Lipschitz criterion for exact equilibrium preservation of `relaxationSourceStep`. -/
theorem relaxationSourceStep_equilibrium_of_lipschitzOn {ι : Type*} (flux : E → E)
    {source : E → ℝ → E} {D : ι → Set E} {xGrid : ι → ℝ} {uEqAvg : ι → E}
    (lam omega dt : ℝ) {L : ι → ℝ} (huEq : ∀ i : ι, uEqAvg i ∈ D i)
    (hlip : ∀ i : ι, ∀ a ∈ D i, ∀ b ∈ D i,
      ‖source a (xGrid i) - source b (xGrid i)‖ ≤ L i * ‖a - b‖)
    (hstep : ∀ i : ι, |dt| * L i < 2) :
    relaxationSourceStep flux source D xGrid uEqAvg lam omega dt
      (fun i ↦ kineticEqNeg flux lam (uEqAvg i), fun i ↦ kineticEqPos flux lam (uEqAvg i)) =
      (fun i ↦ kineticEqNeg flux lam (uEqAvg i), fun i ↦ kineticEqPos flux lam (uEqAvg i)) :=
  relaxationSourceStep_equilibrium flux source D xGrid uEqAvg lam omega dt fun i _ hw hsol ↦
    eq_of_isCrankNicolsonSourceSol_on hw (huEq i) (hlip i) (hstep i) hsol
      (isCrankNicolsonSourceSol_equilibrium source dt (xGrid i) (uEqAvg i))

end DiscreteRelaxation

end Papers.arxiv_2605_25887
