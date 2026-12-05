module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: India J. Allan, Dmitriy Y. Anistratov,
   "Second-Moment Method for Transport Problems with Anisotropic Scattering", arXiv:2607.03967,
   https://arxiv.org/abs/2607.03967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03967.SphericalScattering
public import Papers.arxiv_2607_03967.ContinuousNSM
public import Papers.arxiv_2607_03967.LLDDiscretization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Formalization Notes and Counterexamples for `arXiv:2607.03967v2`

Formalizes compiling counterexamples on genuine mathematical carriers satisfying all standing
and local assumptions of `arXiv:2607.03967v2` (*"Second-Moment Method for Transport Problems
with Anisotropic Scattering"* by India J. Allan and Dmitriy Y. Anistratov) for four verified
mathematical discrepancies in the preprint:

1. **Factor-of-$2\pi$ mismatch in continuous and discrete scattering operators**:
   `paperUnadjustedContinuousBTE`, `paperUnadjustedProlongedRHS`, and
   `erratum_continuous_two_pi_discrepancy`.
2. **Extraneous $\Delta x_i$ factor in the discrete LLD streaming operator**:
   `uniformTwoCellMesh`, `paperUnadjustedDiscreteLLD`, and
   `erratum_lld_streaming_dx_discrepancy`.
3. **Missing $2\pi$ factor in the initial inflow scalar flux $\phi_{in}^{\pm}$**:
   `paperUnadjustedInflowFluxPos`, `paperUnadjustedInitB0`, and
   `erratum_inflow_flux_two_pi_discrepancy`.
4. **Angular quadrature exactness requirement for discrete residual factor $F_{s,m,i,\alpha}^*$**:
   `erratum_quadrature_residual_discrepancy`.

## Main declarations

- `Papers.arxiv_2607_03967.paperUnadjustedContinuousBTE`,
  `Papers.arxiv_2607_03967.paperUnadjustedProlongedRHS`,
  `Papers.arxiv_2607_03967.erratum_continuous_two_pi_discrepancy`.
- `Papers.arxiv_2607_03967.uniformTwoCellMesh`,
  `Papers.arxiv_2607_03967.paperUnadjustedDiscreteLLD`,
  `Papers.arxiv_2607_03967.erratum_lld_streaming_dx_discrepancy`.
- `Papers.arxiv_2607_03967.paperUnadjustedInflowFluxPos`,
  `Papers.arxiv_2607_03967.paperUnadjustedInitB0`,
  `Papers.arxiv_2607_03967.erratum_inflow_flux_two_pi_discrepancy`.
- `Papers.arxiv_2607_03967.erratum_quadrature_residual_discrepancy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix Real

namespace Papers.arxiv_2607_03967

section IntegrationHelpers

private theorem ii_cont {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

private theorem integral_const_Icc (a b c : ℝ) :
    ∫ _ in a..b, c = (b - a) * c := by
  rw [intervalIntegral.integral_const, smul_eq_mul]

private theorem integral_pow_Icc (n : ℕ) :
    ∫ μ in (-1 : ℝ)..1, μ ^ n = (1 ^ (n + 1) - (-1 : ℝ) ^ (n + 1)) / (n + 1) := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ (n + 1) / (n + 1)) (x ^ n) x := by
    intro x
    have hp := (hasDerivAt_pow (n + 1) x).div_const ((n : ℝ) + 1)
    refine hp.congr_deriv ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [Nat.add_sub_cancel]
    push_cast
    field_simp [hn]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (-1 : ℝ)) (b := 1)
    (fun x _hx ↦ hderiv x) (ii_cont (continuous_pow n))]
  ring

private theorem integral_id_Icc : ∫ μ in (-1 : ℝ)..1, μ = 0 := by
  simpa using integral_pow_Icc 1

private theorem integral_sq_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 2 = 2 / 3 := by
  rw [integral_pow_Icc 2]; norm_num

private theorem integral_pow_four_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 4 = 2 / 5 := by
  rw [integral_pow_Icc 4]; norm_num

private theorem integral_pow_five_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 5 = 0 := by
  rw [integral_pow_Icc 5]; norm_num

private theorem integral_pow_six_Icc : ∫ μ in (-1 : ℝ)..1, μ ^ 6 = 2 / 7 := by
  rw [integral_pow_Icc 6]; norm_num

private theorem integral_cos_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _hθ ↦ Real.hasDerivAt_sin θ) (ii_cont Real.continuous_cos)
  simp only [Real.sin_two_pi, Real.sin_zero, sub_self] at h
  exact h

private theorem integral_cos_sq_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ 2 = π := by
  let F : ℝ → ℝ := fun θ ↦ θ / 2 + Real.sin (2 * θ) / 4
  have hF : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 2) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      refine (hs.div_const 4).congr_deriv ?_
      simp only [mul_one]
      ring
    refine (h1.add h2).congr_deriv ?_
    rw [Real.cos_two_mul]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _hθ ↦ hF θ) (ii_cont (Real.continuous_cos.pow 2))
  rw [h]
  simp only [F, zero_div, mul_zero, Real.sin_zero, add_zero, sub_zero]
  rw [show 2 * (2 * π) = (4 : ℕ) * π by ring, Real.sin_nat_mul_pi]
  ring

private theorem integral_cos_cube_two_pi : ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ 3 = 0 := by
  let F : ℝ → ℝ := fun θ ↦ Real.sin θ - Real.sin θ ^ 3 / 3
  have hF : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 3) θ := by
    intro θ
    have h1 := Real.hasDerivAt_sin θ
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 3 / 3)
        (Real.sin θ ^ 2 * Real.cos θ) θ := by
      have hp := (hasDerivAt_pow 3 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)
      refine (hp.div_const 3).congr_deriv ?_
      ring
    refine (h1.sub h2).congr_deriv ?_
    have hsc := Real.sin_sq_add_cos_sq θ
    linear_combination -Real.cos θ * hsc
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _hθ ↦ hF θ) (ii_cont (Real.continuous_cos.pow 3))
  rw [h]
  simp [F]

private theorem integral_cos_pow_four_two_pi :
    ∫ θ in (0 : ℝ)..(2 * π), Real.cos θ ^ 4 = 3 * π / 4 := by
  let F : ℝ → ℝ := fun θ ↦ (3 / 8) * θ + Real.sin (2 * θ) / 4 + Real.sin (4 * θ) / 32
  have hF : ∀ θ : ℝ, HasDerivAt F (Real.cos θ ^ 4) θ := by
    intro θ
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 8 : ℝ) * t) (3 / 8) θ := by
      simpa using (hasDerivAt_id θ).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * θ) / 2) θ := by
      have hs := (Real.hasDerivAt_sin (2 * θ)).comp θ ((hasDerivAt_id θ).const_mul 2)
      refine (hs.div_const 4).congr_deriv ?_
      simp only [mul_one]
      ring
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t) / 32) (Real.cos (4 * θ) / 8) θ := by
      have hs := (Real.hasDerivAt_sin (4 * θ)).comp θ ((hasDerivAt_id θ).const_mul 4)
      refine (hs.div_const 32).congr_deriv ?_
      simp only [mul_one]
      ring
    refine ((h1.add h2).add h3).congr_deriv ?_
    have h2m : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
    have h4m : Real.cos (4 * θ) = 2 * Real.cos (2 * θ) ^ 2 - 1 := by
      rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul]
    rw [h4m, h2m]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
    (fun θ _hθ ↦ hF θ) (ii_cont (Real.continuous_cos.pow 4))
  rw [h]
  simp only [F, mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
  rw [show 2 * (2 * π) = (4 : ℕ) * π by ring,
    show 4 * (2 * π) = (8 : ℕ) * π by ring,
    Real.sin_nat_mul_pi, Real.sin_nat_mul_pi]
  ring

end IntegrationHelpers

section ContinuousTwoPiErratum

/-- Unadjusted steady-state 1D slab Boltzmann transport equation carrying the extra factor
`1 / (4 * π)` on the azimuthally integrated scattering operator. -/
def paperUnadjustedContinuousBTE (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
      (σs x / (4 * π)) * (∫ μ' in (-1 : ℝ)..1, azimuthalAvg fs μ' μ * ψ x μ') +
        (1 / (4 * π)) * q x) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)

/-- Characterization of `paperUnadjustedContinuousBTE`. -/
@[simp]
theorem paperUnadjustedContinuousBTE_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (ψ : ℝ → ℝ → ℝ) :
    paperUnadjustedContinuousBTE σt σs fs q ψInPos ψInNeg X ψ ↔
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
          (σs x / (4 * π)) * (∫ μ' in (-1 : ℝ)..1, azimuthalAvg fs μ' μ * ψ x μ') +
            (1 / (4 * π)) * q x) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :=
  Iff.rfl

/-- Unadjusted continuous high-order transport equation carrying `1 / 2` and `3 / 2` scattering
prefactors instead of `1 / (4 * π)` and `3 / (4 * π)` alongside `2 * π`-normalized moments. -/
def paperUnadjustedProlongedRHS (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
    μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
      (1 / 2) * σs x *
        (phaseLegendreCoeff fs 0 +
          (5 / 4) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) *
            (3 * eddingtonFactor ψ x - 1) +
          2 * residualFactor fs ψ x μ) * φ x +
        (3 / 2) * σs x * phaseLegendreCoeff fs 1 * μ * J x +
        (1 / (4 * π)) * q x) ∧
  (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
  (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ)

/-- Characterization of `paperUnadjustedProlongedRHS`. -/
@[simp]
theorem paperUnadjustedProlongedRHS_iff (σt σs fs q ψInPos ψInNeg : ℝ → ℝ) (X : ℝ)
    (φ J : ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) :
    paperUnadjustedProlongedRHS σt σs fs q ψInPos ψInNeg X φ J ψ ↔
      (∀ x ∈ Set.Icc 0 X, ∀ μ ∈ Set.Icc (-1 : ℝ) 1,
        μ * deriv (fun y ↦ ψ y μ) x + σt x * ψ x μ =
          (1 / 2) * σs x *
            (phaseLegendreCoeff fs 0 +
              (5 / 4) * phaseLegendreCoeff fs 2 * (3 * μ ^ 2 - 1) *
                (3 * eddingtonFactor ψ x - 1) +
              2 * residualFactor fs ψ x μ) * φ x +
            (3 / 2) * σs x * phaseLegendreCoeff fs 1 * μ * J x +
            (1 / (4 * π)) * q x) ∧
      (∀ μ ∈ Set.Ioc (0 : ℝ) 1, ψ 0 μ = ψInPos μ) ∧
      (∀ μ ∈ Set.Ico (-1 : ℝ) 0, ψ X μ = ψInNeg μ) :=
  Iff.rfl

/-- Counterexample demonstrating the factor-of-$2\pi$ mismatch in the continuous BTE and
prolonged high-order transport scattering operators on a uniform isotropic slab problem. -/
theorem erratum_continuous_two_pi_discrepancy :
    let X : ℝ := 1
    let σt : ℝ → ℝ := fun _ ↦ 1
    let σs : ℝ → ℝ := fun _ ↦ 1 / 2
    let fs : ℝ → ℝ := fun _ ↦ 1 / (4 * π)
    let q : ℝ → ℝ := fun _ ↦ 2 * π
    let ψInPos : ℝ → ℝ := fun _ ↦ 1
    let ψInNeg : ℝ → ℝ := fun _ ↦ 1
    let ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let φ : ℝ → ℝ := scalarFlux ψ
    let J : ℝ → ℝ := angularCurrent ψ
    0 < X ∧ (∀ x, 0 < σt x) ∧ (∀ x, 0 < σs x) ∧ (∀ μ₀, 0 < fs μ₀) ∧
      phaseLegendreCoeff fs 0 = 1 ∧ (∀ x, 0 < q x) ∧
      (∀ μ, 0 < ψInPos μ ∧ 0 < ψInNeg μ) ∧ (∀ x μ, 0 < ψ x μ) ∧
      (∀ x, φ x ≠ 0) ∧
      HoldsContinuousBTE σt σs fs q ψInPos ψInNeg X ψ ∧
      HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ ∧
      HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X φ J ψ ∧
      ¬ paperUnadjustedContinuousBTE σt σs fs q ψInPos ψInNeg X ψ ∧
      ¬ paperUnadjustedProlongedRHS σt σs fs q ψInPos ψInNeg X φ J ψ := by
  intro X σt σs fs q ψInPos ψInNeg ψ φ J
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have haz : ∀ μ' μ : ℝ, azimuthalAvg fs μ' μ = 1 / 2 := by
    intro μ' μ
    rw [azimuthalAvg_eq_single_integral, integral_const_Icc]
    field_simp [hpi]
    ring
  have hfc0 : phaseLegendreCoeff fs 0 = 1 := by
    rw [phaseLegendreCoeff_def]
    simp only [Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
    rw [integral_const_Icc]
    field_simp [hpi]
    ring
  have hfc1 : phaseLegendreCoeff fs 1 = 0 := by
    rw [phaseLegendreCoeff_def]
    have hexp : (fun μ₀ : ℝ ↦ fs μ₀ * (Polynomial.legendre 1).eval μ₀) =
        fun μ₀ : ℝ ↦ (1 / (4 * π)) * μ₀ := by
      ext μ₀
      simp only [fs, Polynomial.legendre_one, Polynomial.eval_X]
    rw [hexp, intervalIntegral.integral_const_mul, integral_id_Icc, mul_zero, mul_zero]
  have hfc2 : phaseLegendreCoeff fs 2 = 0 := by
    rw [phaseLegendreCoeff_def]
    have hexp : (fun μ₀ : ℝ ↦ fs μ₀ * (Polynomial.legendre 2).eval μ₀) =
        fun μ₀ : ℝ ↦ (3 / (8 * π)) * μ₀ ^ 2 - 1 / (8 * π) := by
      ext μ₀
      simp only [fs, Polynomial.legendre_two, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    rw [hexp, intervalIntegral.integral_sub
        (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (3 / (8 * π)) * μ₀ ^ 2))
        (ii_cont (by fun_prop : Continuous fun _ : ℝ ↦ (1 / (8 * π) : ℝ))),
      intervalIntegral.integral_const_mul, integral_sq_Icc, integral_const_Icc]
    field_simp [hpi]
    ring
  have hφ_eq : ∀ x : ℝ, φ x = 4 * π := by
    intro x
    rw [show φ x = scalarFlux ψ x from rfl, scalarFlux_def, integral_const_Icc]
    ring
  have hJ_eq : ∀ x : ℝ, J x = 0 := by
    intro x
    rw [show J x = angularCurrent ψ x from rfl, angularCurrent_def]
    simp only [ψ, mul_one, integral_id_Icc, mul_zero]
  have hbte : HoldsContinuousBTE σt σs fs q ψInPos ψInNeg X ψ := by
    rw [HoldsContinuousBTE_iff]
    refine ⟨fun x _hx μ _hμ ↦ ?_, fun _μ _hμ ↦ rfl, fun _μ _hμ ↦ rfl⟩
    have hd : deriv (fun y ↦ ψ y μ) x = 0 := deriv_const x (1 : ℝ)
    have hdir : directScatteringRHS σs fs ψ x μ = 1 / 2 := by
      rw [directScatteringRHS_def]
      simp_rw [ψ, mul_one, haz]
      rw [integral_const_Icc]
      ring
    rw [hd, hdir]
    simp only [σt, q, ψ, mul_zero, zero_add, mul_one]
    field_simp [hpi]
    ring
  have hflux_ne : ∀ x : ℝ, φ x ≠ 0 := by
    intro x
    rw [hφ_eq x]
    positivity
  have hderiv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun y ↦ ψ y p.2) p.1) = fun _ ↦ 0 from
      funext fun p ↦ deriv_const p.1 (1 : ℝ)]
    exact continuous_const
  have hnsm : HoldsContinuousHighOrder σt σs fs q ψInPos ψInNeg X φ J ψ ∧
      HoldsContinuousLOSM σt σs fs q ψInPos ψInNeg X φ J ψ :=
    (continuousNSM_iff_bte zero_lt_one continuous_const.continuousOn
      (fun _x _hx ↦ zero_lt_one) continuous_const
      (by rw [show φ = fun _ ↦ 4 * π from funext hφ_eq]; exact contDiff_const)
      (by rw [show J = fun _ ↦ 0 from funext hJ_eq]; exact contDiff_const)
      continuous_const (fun _μ _hμ ↦ differentiable_const (1 : ℝ))
      hderiv_cont (fun x _hx ↦ hflux_ne x)).mpr
      ⟨hbte, fun _x _hx ↦ ⟨rfl, rfl⟩⟩
  refine ⟨zero_lt_one, fun _x ↦ zero_lt_one, fun _x ↦ by norm_num, fun _μ₀ ↦ by positivity,
    hfc0, fun _x ↦ by positivity, fun _μ ↦ ⟨zero_lt_one, zero_lt_one⟩,
    fun _x _μ ↦ zero_lt_one, hflux_ne, hbte, hnsm.1, hnsm.2, ?_, ?_⟩
  · intro hunadj
    rw [paperUnadjustedContinuousBTE_iff] at hunadj
    have h0 := hunadj.1 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨by norm_num, by norm_num⟩
    have hd : deriv (fun y ↦ ψ y 0) 0 = 0 := deriv_const 0 (1 : ℝ)
    rw [hd] at h0
    simp_rw [ψ, mul_one, haz] at h0
    rw [integral_const_Icc] at h0
    simp only [σt, σs, q, zero_mul, zero_add] at h0
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hdiv : ((1 / 2 : ℝ) / (4 * π)) * ((1 - -1) * (1 / 2)) + 1 / (4 * π) * (2 * π) =
        1 / (8 * π) + 1 / 2 := by
      field_simp [hpi]
      ring
    rw [hdiv] at h0
    have hmul : (8 * π : ℝ) * 1 = (8 * π : ℝ) * (1 / (8 * π) + 1 / 2) :=
      congrArg ((8 * π : ℝ) * ·) h0
    have hring : (8 * π : ℝ) * (1 / (8 * π) + 1 / 2) = 1 + 4 * π := by
      field_simp [hpi]
      ring
    linarith
  · intro hunadj
    rw [paperUnadjustedProlongedRHS_iff] at hunadj
    have h0 := hunadj.1 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨by norm_num, by norm_num⟩
    have hd : deriv (fun y ↦ ψ y 0) 0 = 0 := deriv_const 0 (1 : ℝ)
    have hres0 : residualFactor fs ψ 0 0 = 0 := by
      rw [residualFactor_def]
      have hpr : phaseResidual fs = fun _ ↦ 0 := by
        ext μ'
        rw [phaseResidual_def, hfc0, hfc1, hfc2]
        simp only [fs, mul_zero, zero_mul, add_zero]
        ring
      rw [hpr]
      simp_rw [azimuthalAvg_eq_single_integral, integral_const_Icc, mul_zero, zero_mul]
      rw [intervalIntegral.integral_zero, zero_div]
    rw [hd, hfc0, hfc1, hfc2, hres0, hφ_eq 0, hJ_eq 0] at h0
    dsimp only [σt, σs, q, ψ] at h0
    have hpi3 : (3 : ℝ) < π := Real.pi_gt_three
    have hsimp : (1 / 2 : ℝ) * (1 / 2) * (1 + 0 + 0) * (4 * π) + 0 + 1 / (4 * π) * (2 * π) =
        π + 1 / 2 := by
      field_simp [hpi]
      ring
    linarith

end ContinuousTwoPiErratum

section LLDStreamingDxErratum

/-- Uniform 2-cell spatial mesh on `[0, 1]` with interface at `x₁ = 1 / 2` and uniform cell
widths `Δx₀ = Δx₁ = 1 / 2`. -/
def uniformTwoCellMesh : SpatialMesh where
  nx := 2
  nx_pos := Nat.zero_lt_succ 1
  edges := ![0, 1 / 2, 1]
  edges_zero := rfl
  strictMono_edges := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all
    norm_num

/-- Definitional unfolding of `uniformTwoCellMesh`. -/
theorem uniformTwoCellMesh_def :
    uniformTwoCellMesh =
      { nx := 2
        nx_pos := Nat.zero_lt_succ 1
        edges := ![0, 1 / 2, 1]
        edges_zero := rfl
        strictMono_edges := uniformTwoCellMesh.strictMono_edges } :=
  rfl

/-- Cell count of `uniformTwoCellMesh`. -/
@[simp]
theorem uniformTwoCellMesh_nx : uniformTwoCellMesh.nx = 2 := rfl

/-- Interface coordinates of `uniformTwoCellMesh`. -/
@[simp]
theorem uniformTwoCellMesh_edges : uniformTwoCellMesh.edges = ![0, 1 / 2, 1] := rfl

/-- Uniform cell width `1 / 2` on `uniformTwoCellMesh`. -/
@[simp]
theorem uniformTwoCellMesh_cellWidth (i : Fin uniformTwoCellMesh.nx) :
    cellWidth uniformTwoCellMesh i = 1 / 2 := by
  rw [cellWidth_def]
  fin_cases i
  · change (1 / 2 : ℝ) - 0 = 1 / 2; norm_num
  · change (1 : ℝ) - 1 / 2 = 1 / 2; norm_num

/-- Total domain length `1` of `uniformTwoCellMesh`. -/
@[simp]
theorem uniformTwoCellMesh_domainLength : domainLength uniformTwoCellMesh = 1 := by
  rw [domainLength_def]
  change (1 : ℝ) = 1
  rfl

/-- Unadjusted LLD discrete-ordinates high-order transport equation multiplying the streaming
operator `μ_m (L^b ψ_{m,i}^b + L ψ_{m,i})` by an extraneous `cellWidth mesh i` while retaining
consistent `1 / (4 * π)` and `3 / (4 * π)` prolonged scattering prefactors. -/
def paperUnadjustedDiscreteLLD (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) : Prop :=
  ∀ i m, (cellWidth mesh i * quad.mu m) •
      (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
        lldInteriorMatrix *ᵥ ψ m i) +
    (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
    discreteProlongedRHS quad mesh σs fs q φ J ψ m i

/-- Characterization of `paperUnadjustedDiscreteLLD`. -/
@[simp]
theorem paperUnadjustedDiscreteLLD_iff (quad : AngularQuadrature) (mesh : SpatialMesh)
    (σt σs : Fin mesh.nx → ℝ) (fs : Fin mesh.nx → ℝ → ℝ) (q : Fin mesh.nx → Fin 2 → ℝ)
    (ψInPos ψInNeg : Fin quad.nmu → ℝ) (φ J : Fin mesh.nx → Fin 2 → ℝ)
    (ψ : Fin quad.nmu → Fin mesh.nx → Fin 2 → ℝ) :
    paperUnadjustedDiscreteLLD quad mesh σt σs fs q ψInPos ψInNeg φ J ψ ↔
      ∀ i m, (cellWidth mesh i * quad.mu m) •
          (lldBoundaryMatrix *ᵥ upwindCellTrace quad ψInPos ψInNeg ψ m i +
            lldInteriorMatrix *ᵥ ψ m i) +
        (cellWidth mesh i * σt i) • (lldMassMatrix *ᵥ ψ m i) =
        discreteProlongedRHS quad mesh σs fs q φ J ψ m i :=
  Iff.rfl

private theorem s2_nmu : s2Quadrature.nmu = 2 := rfl
private def s2Idx0 : Fin s2Quadrature.nmu := ⟨0, s2Quadrature.nmu_pos⟩
private def s2Idx1 : Fin s2Quadrature.nmu := ⟨1, by rw [s2_nmu]; decide⟩
private theorem s2_mu0 : s2Quadrature.mu s2Idx0 = -(1 / Real.sqrt 3) := rfl
private theorem s2_mu1 : s2Quadrature.mu s2Idx1 = 1 / Real.sqrt 3 := rfl
private theorem s2_w0 : s2Quadrature.weight s2Idx0 = 1 := rfl
private theorem s2_w1 : s2Quadrature.weight s2Idx1 = 1 := rfl

private theorem s2_eq_idx0_or_idx1 (m : Fin s2Quadrature.nmu) :
    m = s2Idx0 ∨ m = s2Idx1 := by
  rcases m with ⟨v, hv⟩
  have hv2 : v < 2 := by rw [← s2_nmu]; exact hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private def meshIdx0 : Fin uniformTwoCellMesh.nx := ⟨0, by decide⟩
private def meshIdx1 : Fin uniformTwoCellMesh.nx := ⟨1, by decide⟩

private theorem mesh_eq_idx0_or_idx1 (i : Fin uniformTwoCellMesh.nx) :
    i = meshIdx0 ∨ i = meshIdx1 := by
  rcases i with ⟨v, hv⟩
  have hv2 : v < 2 := hv
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem fin2_eq_zero_or_one (α : Fin 2) : α = 0 ∨ α = 1 := by
  rcases α with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem sum_s2 (g : Fin s2Quadrature.nmu → ℝ) :
    ∑ m : Fin s2Quadrature.nmu, g m = g s2Idx0 + g s2Idx1 := by
  have heq : (∑ m : Fin s2Quadrature.nmu, g m) =
      ∑ m : Fin 2, g ⟨m.val, by rw [s2_nmu]; exact m.isLt⟩ :=
    (Fintype.sum_equiv (Fin.castOrderIso s2_nmu).toEquiv _ _ (fun _ ↦ rfl)).symm
  rw [heq, Fin.sum_univ_two]
  rfl

private def linearAnisoPhase (μ₀ : ℝ) : ℝ := (1 / (4 * π)) * (1 + μ₀)

private theorem linearAnisoPhase_nonneg {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ linearAnisoPhase μ₀ := by
  rw [linearAnisoPhase]
  have h1 : 0 ≤ 1 + μ₀ := by linarith [hμ₀.1]
  positivity

private theorem azimuthalAvg_linearAnisoPhase (μ' μ : ℝ) :
    azimuthalAvg linearAnisoPhase μ' μ = 1 / 2 + (1 / 2) * μ * μ' := by
  rw [azimuthalAvg_eq_single_integral]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hexp : (fun γ' : ℝ ↦ linearAnisoPhase (scatteringCos μ μ' 0 γ')) =
      fun γ' : ℝ ↦ ((1 / (4 * π)) * S) * Real.cos γ' + (1 / (4 * π)) * (1 + μ * μ') := by
    ext γ'
    rw [linearAnisoPhase, scatteringCos_def, zero_sub, Real.cos_neg]
    ring
  rw [hexp, intervalIntegral.integral_add
      (ii_cont (by fun_prop : Continuous fun γ' : ℝ ↦ ((1 / (4 * π)) * S) * Real.cos γ'))
      (ii_cont (by fun_prop : Continuous fun _ : ℝ ↦ (1 / (4 * π)) * (1 + μ * μ'))),
    intervalIntegral.integral_const_mul, integral_cos_two_pi, mul_zero, zero_add,
    integral_const_Icc]
  field_simp [Real.pi_ne_zero]
  ring

private theorem linearAnisoPhase_coeff0 : phaseLegendreCoeff linearAnisoPhase 0 = 1 := by
  rw [phaseLegendreCoeff_def]
  have hexp : (fun μ₀ : ℝ ↦ linearAnisoPhase μ₀ * (Polynomial.legendre 0).eval μ₀) =
      fun μ₀ : ℝ ↦ (1 / (4 * π)) * (1 + μ₀) := by
    ext μ₀
    simp only [linearAnisoPhase, Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  rw [hexp, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (ii_cont (by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ)))
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ μ₀)),
    integral_const_Icc, integral_id_Icc]
  field_simp [Real.pi_ne_zero]
  ring

private theorem linearAnisoPhase_coeff1 : phaseLegendreCoeff linearAnisoPhase 1 = 1 / 3 := by
  rw [phaseLegendreCoeff_def]
  have hexp : (fun μ₀ : ℝ ↦ linearAnisoPhase μ₀ * (Polynomial.legendre 1).eval μ₀) =
      fun μ₀ : ℝ ↦ (1 / (4 * π)) * μ₀ + (1 / (4 * π)) * μ₀ ^ 2 := by
    ext μ₀
    simp only [linearAnisoPhase, Polynomial.legendre_one, Polynomial.eval_X]
    ring
  rw [hexp, intervalIntegral.integral_add
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (1 / (4 * π)) * μ₀))
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (1 / (4 * π)) * μ₀ ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id_Icc, integral_sq_Icc]
  field_simp [Real.pi_ne_zero]
  ring

private theorem linearAnisoPhase_coeff2 : phaseLegendreCoeff linearAnisoPhase 2 = 0 := by
  rw [phaseLegendreCoeff_def]
  have hexp : (fun μ₀ : ℝ ↦ linearAnisoPhase μ₀ * (Polynomial.legendre 2).eval μ₀) =
      fun μ₀ : ℝ ↦ ((1 / (8 * π)) * (3 * μ₀ ^ 2 - 1) +
        (3 / (8 * π)) * μ₀ ^ 3) - (1 / (8 * π)) * μ₀ := by
    ext μ₀
    simp only [linearAnisoPhase, Polynomial.legendre_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  have h3 : ∫ μ₀ in (-1 : ℝ)..1, μ₀ ^ 3 = 0 := by
    rw [integral_pow_Icc 3]; norm_num
  have h21 : ∫ μ₀ in (-1 : ℝ)..1, (3 * μ₀ ^ 2 - 1 : ℝ) = 0 := by
    rw [intervalIntegral.integral_sub
        (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ 3 * μ₀ ^ 2))
        (ii_cont (by fun_prop : Continuous fun _ : ℝ ↦ (1 : ℝ))),
      intervalIntegral.integral_const_mul, integral_sq_Icc, integral_const_Icc]
    norm_num
  rw [hexp, intervalIntegral.integral_sub
      (ii_cont (by fun_prop :
        Continuous fun μ₀ : ℝ ↦ (1 / (8 * π)) * (3 * μ₀ ^ 2 - 1) + (3 / (8 * π)) * μ₀ ^ 3))
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (1 / (8 * π)) * μ₀)),
    intervalIntegral.integral_add
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (1 / (8 * π)) * (3 * μ₀ ^ 2 - 1)))
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (3 / (8 * π)) * μ₀ ^ 3)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h21, h3, integral_id_Icc]
  ring

private theorem linearAnisoPhase_residual_zero :
    phaseResidual linearAnisoPhase = fun _ ↦ 0 := by
  ext μ₀
  rw [phaseResidual_def, linearAnisoPhase_coeff0, linearAnisoPhase_coeff1,
    linearAnisoPhase_coeff2, linearAnisoPhase]
  ring

private def uniformNode (i : Fin uniformTwoCellMesh.nx) (α : Fin 2) : ℝ :=
  uniformTwoCellMesh.edges ⟨i.val + α.val,
    Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp α.isLt)⟩

private theorem uniformNode_00 : uniformNode meshIdx0 0 = 0 := rfl
private theorem uniformNode_01 : uniformNode meshIdx0 1 = 1 / 2 := rfl
private theorem uniformNode_10 : uniformNode meshIdx1 0 = 1 / 2 := rfl
private theorem uniformNode_11 : uniformNode meshIdx1 1 = 1 := rfl

private theorem uniformNode_nonneg (i : Fin uniformTwoCellMesh.nx) (α : Fin 2) :
    0 ≤ uniformNode i α := by
  rcases mesh_eq_idx0_or_idx1 i with rfl | rfl <;>
    rcases fin2_eq_zero_or_one α with rfl | rfl
  · rw [uniformNode_00]
  · rw [uniformNode_01]; norm_num
  · rw [uniformNode_10]; norm_num
  · rw [uniformNode_11]; norm_num

/-- Counterexample demonstrating that the extraneous `Δx_i` factor on the LLD streaming term
breaks consistency with both the discrete BTE and discrete LOSM equations on `uniformTwoCellMesh`
with `s2Quadrature` and strictly positive linear angular flux. -/
theorem erratum_lld_streaming_dx_discrepancy :
    let σt : Fin uniformTwoCellMesh.nx → ℝ := fun _ ↦ 1
    let σs : Fin uniformTwoCellMesh.nx → ℝ := fun _ ↦ 1
    let fs : Fin uniformTwoCellMesh.nx → ℝ → ℝ := fun _ μ₀ ↦ (1 / (4 * π)) * (1 + μ₀)
    let q : Fin uniformTwoCellMesh.nx → Fin 2 → ℝ := fun _ _ ↦ 0
    let ψInPos : Fin s2Quadrature.nmu → ℝ := fun m ↦ 2 - (3 / 2) * s2Quadrature.mu m
    let ψInNeg : Fin s2Quadrature.nmu → ℝ := fun m ↦ 3 - (3 / 2) * s2Quadrature.mu m
    let ψ : Fin s2Quadrature.nmu → Fin uniformTwoCellMesh.nx → Fin 2 → ℝ :=
      fun m i α ↦
        2 + uniformTwoCellMesh.edges ⟨i.val + α.val,
          Nat.add_lt_add_of_lt_of_le i.isLt (Nat.lt_succ_iff.mp α.isLt)⟩ -
          (3 / 2) * s2Quadrature.mu m
    let φ : Fin uniformTwoCellMesh.nx → Fin 2 → ℝ := discreteCellScalarFlux s2Quadrature ψ
    let J : Fin uniformTwoCellMesh.nx → Fin 2 → ℝ := discreteCellCurrent s2Quadrature ψ
    (∀ i, 0 < cellWidth uniformTwoCellMesh i) ∧
      (∀ i, 0 < σt i ∧ 0 < σs i) ∧
      (∀ i μ₀, μ₀ ∈ Set.Icc (-1 : ℝ) 1 → 0 ≤ fs i μ₀) ∧
      (∀ i, phaseLegendreCoeff (fs i) 0 = 1) ∧
      (∀ m, 0 < ψInPos m ∧ 0 < ψInNeg m) ∧
      (∀ m i α, 0 < ψ m i α) ∧
      (∀ i α, φ i α ≠ 0) ∧
      HoldsDiscreteBTELLD s2Quadrature uniformTwoCellMesh σt σs fs q ψInPos ψInNeg ψ ∧
      HoldsDiscreteLOSMLLD s2Quadrature uniformTwoCellMesh σt σs fs q ψInPos ψInNeg φ J ψ ∧
      ¬ paperUnadjustedDiscreteLLD s2Quadrature uniformTwoCellMesh σt σs fs q ψInPos ψInNeg
          φ J ψ := by
  intro σt σs fs q ψInPos ψInNeg ψ φ J
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_cube : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ, hsqrt3_sq]
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hfs_eq : ∀ i, fs i = linearAnisoPhase := fun _i ↦ rfl
  have hψ_eq : ∀ m i α, ψ m i α = 2 + uniformNode i α - (3 / 2) * s2Quadrature.mu m :=
    fun _m _i _α ↦ rfl
  have hup : ∀ m i α, upwindCellTrace s2Quadrature ψInPos ψInNeg ψ m i α = ψ m i α := by
    intro m i α
    have h0_eq : (meshIdx0 : ℕ) = 0 := rfl
    have h0_lt : (meshIdx0 : ℕ) + 1 < uniformTwoCellMesh.nx := by change 0 + 1 < 2; decide
    have h1_ne : ¬ ((meshIdx1 : ℕ) = 0) := by decide
    have h1_nlt : ¬ ((meshIdx1 : ℕ) + 1 < uniformTwoCellMesh.nx) := by
      change ¬ (1 + 1 < 2); decide
    rw [upwindCellTrace_def]
    rcases mesh_eq_idx0_or_idx1 i with rfl | rfl <;>
      rcases fin2_eq_zero_or_one α with rfl | rfl <;>
      rcases lt_trichotomy (s2Quadrature.mu m) 0 with hneg | hzero | hpos
    · rw [ite_eq_left rfl, ite_eq_right (not_lt.mpr hneg.le)]
    · exact absurd hzero (s2Quadrature.mu_ne_zero m)
    · rw [ite_eq_left rfl, ite_eq_left hpos, ite_eq_left h0_eq]
      rw [hψ_eq m meshIdx0 0, uniformNode_00, add_zero]
    · rw [ite_eq_right one_ne_zero, ite_eq_left hneg, dite_eq_left h0_lt]
      rw [hψ_eq m ⟨(meshIdx0 : ℕ) + 1, h0_lt⟩ 0, hψ_eq m meshIdx0 1]
      have hidx : (⟨(meshIdx0 : ℕ) + 1, h0_lt⟩ : Fin uniformTwoCellMesh.nx) =
          meshIdx1 := rfl
      rw [hidx, uniformNode_01, uniformNode_10]
    · exact absurd hzero (s2Quadrature.mu_ne_zero m)
    · rw [ite_eq_right one_ne_zero, ite_eq_right (not_lt.mpr hpos.le)]
    · rw [ite_eq_left rfl, ite_eq_right (not_lt.mpr hneg.le)]
    · exact absurd hzero (s2Quadrature.mu_ne_zero m)
    · rw [ite_eq_left rfl, ite_eq_left hpos, ite_eq_right h1_ne]
      rw [hψ_eq m ⟨(meshIdx1 : ℕ) - 1, by omega⟩ 1, hψ_eq m meshIdx1 0]
      have hidx : (⟨(meshIdx1 : ℕ) - 1, by omega⟩ : Fin uniformTwoCellMesh.nx) =
          meshIdx0 := rfl
      rw [hidx, uniformNode_01, uniformNode_10]
    · rw [ite_eq_right one_ne_zero, ite_eq_left hneg, dite_eq_right h1_nlt]
      rw [hψ_eq m meshIdx1 1, uniformNode_11]
      dsimp only [ψInNeg]
      ring
    · exact absurd hzero (s2Quadrature.mu_ne_zero m)
    · rw [ite_eq_right one_ne_zero, ite_eq_right (not_lt.mpr hpos.le)]
  have hbte : HoldsDiscreteBTELLD s2Quadrature uniformTwoCellMesh σt σs fs q ψInPos ψInNeg ψ := by
    rw [HoldsDiscreteBTELLD_iff]
    intro i m
    have hupm : upwindCellTrace s2Quadrature ψInPos ψInNeg ψ m i = ψ m i :=
      funext (hup m i)
    rw [hupm]
    ext α
    rw [discreteBTERHS_def]
    rcases fin2_eq_zero_or_one α with rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lldBoundaryMatrix_mulVec_zero,
        lldInteriorMatrix_mulVec_zero, lldMassMatrix_mulVec_zero, sum_s2]
      dsimp only [σt, σs, q]
      rw [hfs_eq i, azimuthalAvg_linearAnisoPhase, azimuthalAvg_linearAnisoPhase,
        hψ_eq s2Idx0 i 0, hψ_eq s2Idx1 i 0, hψ_eq m i 0, hψ_eq m i 1,
        s2_w0, s2_w1, uniformTwoCellMesh_cellWidth i]
      rcases mesh_eq_idx0_or_idx1 i with rfl | rfl <;>
        rcases s2_eq_idx0_or_idx1 m with rfl | rfl
      · rw [s2_mu0, s2_mu1, uniformNode_00, uniformNode_01]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_00, uniformNode_01]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_10, uniformNode_11]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_10, uniformNode_11]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lldBoundaryMatrix_mulVec_one,
        lldInteriorMatrix_mulVec_one, lldMassMatrix_mulVec_one, sum_s2]
      dsimp only [σt, σs, q]
      rw [hfs_eq i, azimuthalAvg_linearAnisoPhase, azimuthalAvg_linearAnisoPhase,
        hψ_eq s2Idx0 i 1, hψ_eq s2Idx1 i 1, hψ_eq m i 0, hψ_eq m i 1,
        s2_w0, s2_w1, uniformTwoCellMesh_cellWidth i]
      rcases mesh_eq_idx0_or_idx1 i with rfl | rfl <;>
        rcases s2_eq_idx0_or_idx1 m with rfl | rfl
      · rw [s2_mu0, s2_mu1, uniformNode_00, uniformNode_01]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_00, uniformNode_01]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_10, uniformNode_11]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
      · rw [s2_mu0, s2_mu1, uniformNode_10, uniformNode_11]
        field_simp [hsqrt3_ne, Real.pi_ne_zero]; ring_nf; rw [hsqrt3_cube, hsqrt3_sq]; ring
  have hflux_ne : ∀ i α, φ i α ≠ 0 := by
    intro i α
    rw [show φ i α = discreteCellScalarFlux s2Quadrature ψ i α from rfl,
      discreteCellScalarFlux_apply, sum_s2, hψ_eq s2Idx0 i α, hψ_eq s2Idx1 i α,
      s2_w0, s2_w1, s2_mu0, s2_mu1]
    have hnn := uniformNode_nonneg i α
    have hsum : 1 * (2 + uniformNode i α - (3 / 2) * -(1 / Real.sqrt 3)) +
        1 * (2 + uniformNode i α - (3 / 2) * (1 / Real.sqrt 3)) = 4 + 2 * uniformNode i α := by
      ring
    rw [hsum]
    positivity
  have hres : QuadratureVanishesResidual s2Quadrature fs := by
    rw [QuadratureVanishesResidual_iff]
    intro i m'
    rw [hfs_eq i, linearAnisoPhase_residual_zero]
    simp_rw [azimuthalAvg_eq_single_integral, integral_const_Icc]
    simp
  have hho : HoldsDiscreteHighOrderLLD s2Quadrature uniformTwoCellMesh σt σs fs q
      ψInPos ψInNeg φ J ψ := by
    rw [HoldsDiscreteHighOrderLLD_iff]
    intro i m
    rw [show φ = discreteCellScalarFlux s2Quadrature ψ from rfl,
      show J = discreteCellCurrent s2Quadrature ψ from rfl,
      discreteProlongedRHS_eq_discreteBTERHS (fun j ↦ by
        rw [hfs_eq j, show linearAnisoPhase = fun μ₀ : ℝ ↦ (1 / (4 * π)) * (1 + μ₀) from rfl]
        fun_prop) hflux_ne m i]
    exact (HoldsDiscreteBTELLD_iff s2Quadrature uniformTwoCellMesh σt σs fs q
      ψInPos ψInNeg ψ).mp hbte i m
  have hlosm : HoldsDiscreteLOSMLLD s2Quadrature uniformTwoCellMesh σt σs fs q
      ψInPos ψInNeg φ J ψ :=
    discreteHighOrderLLD_moments_eq_discreteLOSMLLD hho hres rfl rfl
  refine ⟨fun i ↦ cellWidth_pos uniformTwoCellMesh i,
    fun _i ↦ ⟨zero_lt_one, zero_lt_one⟩,
    fun i _μ₀ hμ₀ ↦ by rw [hfs_eq i]; exact linearAnisoPhase_nonneg hμ₀,
    fun i ↦ by rw [hfs_eq i]; exact linearAnisoPhase_coeff0,
    fun m ↦ ⟨by dsimp only [ψInPos]; linarith [(s2Quadrature.mu_mem_Icc m).2],
      by dsimp only [ψInNeg]; linarith [(s2Quadrature.mu_mem_Icc m).2]⟩,
    fun m i α ↦ by
      rw [hψ_eq m i α]
      linarith [(s2Quadrature.mu_mem_Icc m).2, uniformNode_nonneg i α],
    hflux_ne, hbte, hlosm, ?_⟩
  intro hunadj
  rw [paperUnadjustedDiscreteLLD_iff] at hunadj
  have heq_unadj := congrFun (hunadj meshIdx0 s2Idx0) 0
  have heq_ho := congrFun ((HoldsDiscreteHighOrderLLD_iff s2Quadrature uniformTwoCellMesh
    σt σs fs q ψInPos ψInNeg φ J ψ).mp hho meshIdx0 s2Idx0) 0
  have hdiff : ((cellWidth uniformTwoCellMesh meshIdx0 * s2Quadrature.mu s2Idx0) •
        (lldBoundaryMatrix *ᵥ upwindCellTrace s2Quadrature ψInPos ψInNeg ψ s2Idx0 meshIdx0 +
          lldInteriorMatrix *ᵥ ψ s2Idx0 meshIdx0)) 0 =
      (s2Quadrature.mu s2Idx0 •
        (lldBoundaryMatrix *ᵥ upwindCellTrace s2Quadrature ψInPos ψInNeg ψ s2Idx0 meshIdx0 +
          lldInteriorMatrix *ᵥ ψ s2Idx0 meshIdx0)) 0 := by
    simp only [Pi.add_apply] at heq_unadj heq_ho
    linear_combination heq_unadj - heq_ho
  have hup0 : upwindCellTrace s2Quadrature ψInPos ψInNeg ψ s2Idx0 meshIdx0 = ψ s2Idx0 meshIdx0 :=
    funext (hup s2Idx0 meshIdx0)
  rw [hup0] at hdiff
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, lldBoundaryMatrix_mulVec_zero,
    lldInteriorMatrix_mulVec_zero, uniformTwoCellMesh_cellWidth, s2_mu0] at hdiff
  rw [hψ_eq s2Idx0 meshIdx0 0, hψ_eq s2Idx0 meshIdx0 1, uniformNode_00, uniformNode_01,
    s2_mu0] at hdiff
  have hzero : (1 / (8 * Real.sqrt 3) : ℝ) = 0 := by linear_combination hdiff
  have hpos : (0 : ℝ) < 1 / (8 * Real.sqrt 3) := by positivity
  linarith

end LLDStreamingDxErratum

section InflowFluxTwoPiErratum

/-- Unadjusted left-boundary incoming scalar flux omitting the `2 * π` azimuthal factor:
`∫ μ in 0..1, ψInPos μ`. -/
def paperUnadjustedInflowFluxPos (ψInPos : ℝ → ℝ) : ℝ :=
  ∫ μ in (0 : ℝ)..1, ψInPos μ

/-- Definitional unfolding of `paperUnadjustedInflowFluxPos`. -/
theorem paperUnadjustedInflowFluxPos_def (ψInPos : ℝ → ℝ) :
    paperUnadjustedInflowFluxPos ψInPos = ∫ μ in (0 : ℝ)..1, ψInPos μ :=
  rfl

/-- Unadjusted initial left-boundary Marshak closure `(1 / 2) * φ_{in,unadj}^+ - J_{in}^+` using
the unadjusted inflow scalar flux alongside the `2 * π`-normalized inflow current. -/
def paperUnadjustedInitB0 (ψInPos : ℝ → ℝ) : ℝ :=
  (1 / 2) * paperUnadjustedInflowFluxPos ψInPos - inflowCurrentPos ψInPos

/-- Definitional unfolding of `paperUnadjustedInitB0`. -/
theorem paperUnadjustedInitB0_def (ψInPos : ℝ → ℝ) :
    paperUnadjustedInitB0 ψInPos =
      (1 / 2) * paperUnadjustedInflowFluxPos ψInPos - inflowCurrentPos ψInPos :=
  rfl

private theorem integral_half_sub_abs_neg_one_one :
    ∫ μ in (-1 : ℝ)..1, (1 / 2 - |μ|) = 0 := by
  have hi_neg : IntervalIntegrable (fun μ : ℝ ↦ 1 / 2 - |μ|) volume (-1) 0 :=
    (continuous_const.sub continuous_abs).intervalIntegrable (-1) 0
  have hi_pos : IntervalIntegrable (fun μ : ℝ ↦ 1 / 2 - |μ|) volume 0 1 :=
    (continuous_const.sub continuous_abs).intervalIntegrable 0 1
  rw [← intervalIntegral.integral_add_adjacent_intervals hi_neg hi_pos]
  have hneg : ∫ μ in (-1 : ℝ)..0, (1 / 2 - |μ|) = 0 := by
    have hcongr : ∀ μ ∈ Set.uIcc (-1 : ℝ) 0, (1 / 2 - |μ|) = 1 / 2 + μ := by
      intro μ hμ
      rw [Set.uIcc_of_le (by norm_num)] at hμ
      rw [abs_of_nonpos hμ.2]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x + x ^ 2 / 2)
        (f' := fun x : ℝ ↦ 1 / 2 + x) (a := (-1 : ℝ)) (b := 0)
        (fun x _hx ↦ (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).add
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
        (ii_cont (by fun_prop : Continuous fun x : ℝ ↦ 1 / 2 + x))]
    norm_num
  have hpos : ∫ μ in (0 : ℝ)..1, (1 / 2 - |μ|) = 0 := by
    have hcongr : ∀ μ ∈ Set.uIcc (0 : ℝ) 1, (1 / 2 - |μ|) = 1 / 2 - μ := by
      intro μ hμ
      rw [Set.uIcc_of_le (by norm_num)] at hμ
      rw [abs_of_nonneg hμ.1]
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x - x ^ 2 / 2)
        (f' := fun x : ℝ ↦ 1 / 2 - x) (a := (0 : ℝ)) (b := 1)
        (fun x _hx ↦ (((hasDerivAt_id x).const_mul (1 / 2 : ℝ)).sub
          ((hasDerivAt_pow 2 x).div_const 2)).congr_deriv (by ring))
        (ii_cont (by fun_prop : Continuous fun x : ℝ ↦ 1 / 2 - x))]
    norm_num
  rw [hneg, hpos, add_zero]

/-- Counterexample demonstrating that omitting the `2 * π` factor in the initial inflow scalar
flux `φ_{in}^+` yields `B₀^{(0)} = 1 / 2 - π ≠ 0` on constant unit incoming angular flux
`ψ_{in}^+(μ) = 1`, whereas both the exact boundary closure `boundaryClosureB0 ψ` and the
`2 * π`-consistent initialization `nsmInitB0 ψInPos` vanish. -/
theorem erratum_inflow_flux_two_pi_discrepancy :
    let ψ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψInPos : ℝ → ℝ := fun _ ↦ 1
    (∀ x μ, 0 < ψ x μ) ∧
      (∀ μ, 0 < ψInPos μ) ∧
      boundaryClosureB0 ψ = 0 ∧
      nsmInitB0 ψInPos = 0 ∧
      paperUnadjustedInitB0 ψInPos = 1 / 2 - π ∧
      paperUnadjustedInitB0 ψInPos ≠ 0 := by
  intro ψ ψInPos
  have hb0 : boundaryClosureB0 ψ = 0 := by
    rw [boundaryClosureB0_def]
    simp only [ψ, mul_one, integral_half_sub_abs_neg_one_one, mul_zero]
  have hjpos : inflowCurrentPos ψInPos = π := by
    rw [inflowCurrentPos_def]
    simp only [ψInPos, mul_one]
    have h01 : ∫ μ in (0 : ℝ)..1, μ = 1 / 2 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ x ^ 2 / 2) (f' := fun x : ℝ ↦ x) (a := (0 : ℝ)) (b := 1)
        (fun x _hx ↦ ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring))
        (ii_cont (by fun_prop : Continuous fun x : ℝ ↦ x))]
      norm_num
    rw [h01]
    ring
  have hfpos : inflowFluxPos ψInPos = 2 * π := by
    rw [inflowFluxPos_def, integral_const_Icc]
    ring
  have hinit_ok : nsmInitB0 ψInPos = 0 := by
    rw [nsmInitB0_def, hfpos, hjpos]
    ring
  have hinit_unadj : paperUnadjustedInitB0 ψInPos = 1 / 2 - π := by
    rw [paperUnadjustedInitB0_def, paperUnadjustedInflowFluxPos_def, integral_const_Icc, hjpos]
    ring
  have hne : paperUnadjustedInitB0 ψInPos ≠ 0 := by
    rw [hinit_unadj]
    linarith [Real.pi_gt_three]
  exact ⟨fun _x _μ ↦ zero_lt_one, fun _μ ↦ zero_lt_one, hb0, hinit_ok, hinit_unadj, hne⟩

end InflowFluxTwoPiErratum

section QuadratureResidualErratum

private def quarticPhase (μ₀ : ℝ) : ℝ := (5 / (4 * π)) * μ₀ ^ 4

private theorem quarticPhase_nonneg (μ₀ : ℝ) : 0 ≤ quarticPhase μ₀ := by
  rw [quarticPhase]
  positivity

private theorem quarticPhase_coeff0 : phaseLegendreCoeff quarticPhase 0 = 1 := by
  rw [phaseLegendreCoeff_def]
  simp only [quarticPhase, Polynomial.legendre_zero, Polynomial.eval_one, mul_one]
  rw [intervalIntegral.integral_const_mul, integral_pow_four_Icc]
  field_simp [Real.pi_ne_zero]
  ring

private theorem quarticPhase_coeff1 : phaseLegendreCoeff quarticPhase 1 = 0 := by
  rw [phaseLegendreCoeff_def]
  have hexp : (fun μ₀ : ℝ ↦ quarticPhase μ₀ * (Polynomial.legendre 1).eval μ₀) =
      fun μ₀ : ℝ ↦ (5 / (4 * π)) * μ₀ ^ 5 := by
    ext μ₀
    simp only [quarticPhase, Polynomial.legendre_one, Polynomial.eval_X]
    ring
  rw [hexp, intervalIntegral.integral_const_mul, integral_pow_five_Icc, mul_zero, mul_zero]

private theorem quarticPhase_coeff2 : phaseLegendreCoeff quarticPhase 2 = 4 / 7 := by
  rw [phaseLegendreCoeff_def]
  have hexp : (fun μ₀ : ℝ ↦ quarticPhase μ₀ * (Polynomial.legendre 2).eval μ₀) =
      fun μ₀ : ℝ ↦ (15 / (8 * π)) * μ₀ ^ 6 - (5 / (8 * π)) * μ₀ ^ 4 := by
    ext μ₀
    simp only [quarticPhase, Polynomial.legendre_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    ring
  rw [hexp, intervalIntegral.integral_sub
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (15 / (8 * π)) * μ₀ ^ 6))
      (ii_cont (by fun_prop : Continuous fun μ₀ : ℝ ↦ (5 / (8 * π)) * μ₀ ^ 4)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_pow_six_Icc, integral_pow_four_Icc]
  field_simp [Real.pi_ne_zero]
  ring

private theorem quarticPhase_residual_eq (μ₀ : ℝ) :
    phaseResidual quarticPhase μ₀ = (35 * μ₀ ^ 4 - 30 * μ₀ ^ 2 + 3) / (28 * π) := by
  rw [phaseResidual_def, quarticPhase_coeff0, quarticPhase_coeff1, quarticPhase_coeff2,
    quarticPhase]
  field_simp [Real.pi_ne_zero]
  ring

private theorem azimuthalAvg_quarticPhase_residual {μ' μ : ℝ}
    (hμ' : μ' ∈ Set.Icc (-1 : ℝ) 1) (hμ : μ ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (phaseResidual quarticPhase) μ' μ =
      (1 / 112) * (105 * (1 - μ ^ 2) ^ 2 * (1 - μ' ^ 2) ^ 2 +
        840 * (1 - μ ^ 2) * (1 - μ' ^ 2) * μ ^ 2 * μ' ^ 2 +
        280 * μ ^ 4 * μ' ^ 4 -
        120 * (1 - μ ^ 2) * (1 - μ' ^ 2) -
        240 * μ ^ 2 * μ' ^ 2 + 24) := by
  rw [azimuthalAvg_eq_single_integral]
  simp_rw [quarticPhase_residual_eq]
  set S : ℝ := Real.sqrt ((1 - μ ^ 2) * (1 - μ' ^ 2))
  have hS_sq : S ^ 2 = (1 - μ ^ 2) * (1 - μ' ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by nlinarith [hμ.1, hμ.2]) (by nlinarith [hμ'.1, hμ'.2]))
  have hexp : ∀ θ : ℝ, (35 * scatteringCos μ μ' 0 θ ^ 4 -
      30 * scatteringCos μ μ' 0 θ ^ 2 + 3) / (28 * π) =
      ((35 * S ^ 4) / (28 * π)) * Real.cos θ ^ 4 +
      ((140 * S ^ 3 * μ * μ') / (28 * π)) * Real.cos θ ^ 3 +
      ((210 * S ^ 2 * μ ^ 2 * μ' ^ 2 - 30 * S ^ 2) / (28 * π)) * Real.cos θ ^ 2 +
      ((140 * S * μ ^ 3 * μ' ^ 3 - 60 * S * μ * μ') / (28 * π)) * Real.cos θ +
      ((35 * μ ^ 4 * μ' ^ 4 - 30 * μ ^ 2 * μ' ^ 2 + 3) / (28 * π)) := by
    intro θ
    rw [scatteringCos_def, zero_sub, Real.cos_neg]
    ring
  simp_rw [hexp]
  have hi4 := ii_cont (a := (0 : ℝ)) (b := 2 * π) (by fun_prop :
    Continuous fun θ : ℝ ↦ ((35 * S ^ 4) / (28 * π)) * Real.cos θ ^ 4)
  have hi3 := ii_cont (a := (0 : ℝ)) (b := 2 * π) (by fun_prop :
    Continuous fun θ : ℝ ↦ ((140 * S ^ 3 * μ * μ') / (28 * π)) * Real.cos θ ^ 3)
  have hi2 := ii_cont (a := (0 : ℝ)) (b := 2 * π) (by fun_prop :
    Continuous fun θ : ℝ ↦ ((210 * S ^ 2 * μ ^ 2 * μ' ^ 2 - 30 * S ^ 2) / (28 * π)) *
      Real.cos θ ^ 2)
  have hi1 := ii_cont (a := (0 : ℝ)) (b := 2 * π) (by fun_prop :
    Continuous fun θ : ℝ ↦ ((140 * S * μ ^ 3 * μ' ^ 3 - 60 * S * μ * μ') / (28 * π)) *
      Real.cos θ)
  have hi0 := ii_cont (a := (0 : ℝ)) (b := 2 * π) (by fun_prop :
    Continuous fun _ : ℝ ↦ (35 * μ ^ 4 * μ' ^ 4 - 30 * μ ^ 2 * μ' ^ 2 + 3) / (28 * π))
  rw [intervalIntegral.integral_add (((hi4.add hi3).add hi2).add hi1) hi0,
    intervalIntegral.integral_add ((hi4.add hi3).add hi2) hi1,
    intervalIntegral.integral_add (hi4.add hi3) hi2,
    intervalIntegral.integral_add hi4 hi3,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_pow_four_two_pi, integral_cos_cube_two_pi, integral_cos_sq_two_pi,
    integral_cos_two_pi, integral_const_Icc]
  have hS_four : S ^ 4 = (1 - μ ^ 2) ^ 2 * (1 - μ' ^ 2) ^ 2 := by
    calc
      S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ = ((1 - μ ^ 2) * (1 - μ' ^ 2)) ^ 2 := by rw [hS_sq]
      _ = (1 - μ ^ 2) ^ 2 * (1 - μ' ^ 2) ^ 2 := by ring
  rw [hS_four, hS_sq]
  field_simp [Real.pi_ne_zero]
  ring

/-- Counterexample demonstrating that an `S₂` Gauss-Legendre angular quadrature (exact up to degree
`3`) fails to annihilate the `0`-th discrete quadrature moment of the azimuthally averaged
`P₂`-truncated residual for a normalized non-negative quartic phase function
`f_s(μ₀) = (5 / (4 * π)) μ₀⁴`, yielding `14 / 81 ≠ 0` at `m' = 0`. -/
theorem erratum_quadrature_residual_discrepancy :
    let fs : ℝ → ℝ := fun μ₀ ↦ (5 / (4 * π)) * μ₀ ^ 4
    let m0 : Fin s2Quadrature.nmu := ⟨0, s2Quadrature.nmu_pos⟩
    (∀ μ₀ : ℝ, 0 ≤ fs μ₀) ∧
      phaseLegendreCoeff fs 0 = 1 ∧
      (∑ m : Fin s2Quadrature.nmu, s2Quadrature.weight m *
          azimuthalAvg (phaseResidual fs) (s2Quadrature.mu m0) (s2Quadrature.mu m) =
        14 / 81) ∧
      ¬ QuadratureVanishesResidual s2Quadrature (fun (_ : Fin 1) ↦ fs) := by
  intro fs m0
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq3_neg : (-(1 / Real.sqrt 3)) ^ 2 = 1 / 3 := by
    rw [neg_sq, one_div, inv_pow, hsqrt3_sq]; norm_num
  have hsq3_pos : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
    rw [one_div, inv_pow, hsqrt3_sq]; norm_num
  have hpow4_neg : (-(1 / Real.sqrt 3)) ^ 4 = 1 / 9 := by
    rw [show (-(1 / Real.sqrt 3)) ^ 4 = ((-(1 / Real.sqrt 3)) ^ 2) ^ 2 by ring, hsq3_neg]
    norm_num
  have hpow4_pos : (1 / Real.sqrt 3) ^ 4 = 1 / 9 := by
    rw [show (1 / Real.sqrt 3) ^ 4 = ((1 / Real.sqrt 3) ^ 2) ^ 2 by ring, hsq3_pos]
    norm_num
  have haz_val : ∀ m1 m2 : Fin s2Quadrature.nmu,
      azimuthalAvg (phaseResidual quarticPhase)
        (s2Quadrature.mu m1) (s2Quadrature.mu m2) = 7 / 81 := by
    intro m1 m2
    rw [azimuthalAvg_quarticPhase_residual
      (s2Quadrature.mu_mem_Icc m1) (s2Quadrature.mu_mem_Icc m2)]
    rcases s2_eq_idx0_or_idx1 m1 with rfl | rfl <;>
      rcases s2_eq_idx0_or_idx1 m2 with rfl | rfl
    · rw [s2_mu0, hpow4_neg, hsq3_neg]; norm_num
    · rw [s2_mu0, s2_mu1, hpow4_neg, hpow4_pos, hsq3_neg, hsq3_pos]; norm_num
    · rw [s2_mu1, s2_mu0, hpow4_pos, hpow4_neg, hsq3_pos, hsq3_neg]; norm_num
    · rw [s2_mu1, hpow4_pos, hsq3_pos]; norm_num
  have hsum_val : ∑ m : Fin s2Quadrature.nmu, s2Quadrature.weight m *
      azimuthalAvg (phaseResidual fs) (s2Quadrature.mu m0) (s2Quadrature.mu m) = 14 / 81 := by
    change ∑ m : Fin s2Quadrature.nmu, s2Quadrature.weight m *
      azimuthalAvg (phaseResidual quarticPhase) (s2Quadrature.mu m0) (s2Quadrature.mu m) = 14 / 81
    rw [sum_s2, s2_w0, s2_w1, haz_val m0 s2Idx0, haz_val m0 s2Idx1]
    norm_num
  refine ⟨quarticPhase_nonneg, quarticPhase_coeff0, hsum_val, ?_⟩
  intro hvan
  rw [QuadratureVanishesResidual_iff] at hvan
  have hzero := (hvan ⟨0, Nat.zero_lt_one⟩ m0).1
  rw [hsum_val] at hzero
  norm_num at hzero

end QuadratureResidualErratum

end Papers.arxiv_2607_03967

