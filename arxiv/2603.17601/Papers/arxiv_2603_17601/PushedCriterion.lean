module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca M. Crossley, Carles Falcó, Ruth E.
   Baker, "An Optimal Control Approach to Nonlinear Wave Speed Selection in Reaction-Diffusion
   Equations", arXiv:2603.17601 (v1), https://arxiv.org/abs/2603.17601v1, DOI:
   https://doi.org/10.1137/26m186345x. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17601.VariationalPrinciple

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Criterion for Nonlinear Wave Speed Selection in Reaction–Diffusion Equations

This module formalizes Subsection 3.1 of `arXiv:2603.17601v1`
(`main.tex`) under standard Lean axioms, deriving an explicit
analytical diagnostic criterion from the one-species Benguria–Depassier Beta variational functional
`F(β)` (`betaVariationalFunctional`) that predicts when travelling-wave speeds are governed by
interior nonlinear ("pushed") dynamics (`c > c_L`) rather than leading-edge linearization
(`c = c_L = 2 * √(D(0) * f'(0))`).

## Main declarations

- `mul_beta_two_sub_two_add`, `mul_beta_two_sub_one_add`,
  `hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six`,
  `hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two`, `tendsto_mul_beta_two_sub_two_add`,
  `tendsto_beta_two_sub_two_add_sub_inv`, `tendsto_beta_two_sub_one_add_sub_inv`: exact Gamma
  regularizations and asymptotic pole-subtraction limits `B(2 - β, 2 + β) - (2 - β)⁻¹ → -11 / 6`
  and `B(2 - β, 1 + β) - (2 - β)⁻¹ → -3 / 2` as `β → 2⁻`.
- `tendsto_two_sub_mul_numerator_integral`, `tendsto_betaVariationalFunctional_of_hasDerivAt`,
  `tendsto_betaVariationalFunctional`, `two_mul_le_sSup_betaVariationalFunctional`,
  `linearMarginalSpeed_le_of_flux_bound`: leading-edge limit `lim_{β ↗ 2} F(β) = 2 * D(0) * f'(0)`
  and variational recovery of the linear marginal stability speed bound
  `linearMarginalSpeed (D 0) (deriv f 0) ≤ c`.
- `linearMarginalSpeed_eq_zero_of_mul_eq_zero`, `betaVariationalFunctional_nonneg`,
  `betaVariationalFunctional_pos_of_continuousOn`,
  `linearMarginalSpeed_lt_of_mul_deriv_eq_zero_flux_bound`: zero-linearization regime
  `D(0) * f'(0) = 0` (`c_L = 0`) and strict nonlinear speed selection `c > c_L`.
- `extendedBetaFunctional`, `exists_mem_Ioo_lt_of_hasDerivWithinAt_neg`,
  `lt_sSup_Ico_of_hasDerivWithinAt_neg`, `exists_mem_Ico_lt_iff_neg_of_concaveOn`: continuous
  extension of `F(β)` to `β = 2`, sufficiency of a negative left-derivative `F'(2⁻) < 0` for an
  interior point exceeding `F(2)`, and exact equivalence when `F` is concave on `[0, 2]`.
- `pushedCriterionIntegral`, `hasDerivAt_mul_at_zero`, `deriv_mul_at_zero`,
  `integrableOn_sub_div_of_holder`, `integrableOn_pushedCriterion_integrand`,
  `integrableOn_mul_rpow_of_dini`, `integral_mul_perCapita_eq_beta_add`,
  `tendsto_perCapita_remainder_integral`, `tendsto_numerator_sub_pole`,
  `hasDerivWithinAt_extendedBetaFunctional`, `pushed_leftDeriv_neg_iff`,
  `exists_lt_betaVariationalFunctional_of_pushedCriterion`, `two_mul_lt_sSup_of_pushedCriterion`,
  `exists_lt_betaVariationalFunctional_iff_pushedCriterion_of_concaveOn`,
  `linearMarginalSpeed_lt_of_pushedCriterion_flux_bound`: per-capita reaction factorization
  `f(u) = u * R(u)`, exact numerator decomposition and left-derivative formula at `β = 2⁻` under
  Dini integrability of `(D(u) * R(u) - D(0) * R(0)) / u`, and the explicit integral criterion
  `∫_0^1 ((D(u) * R(u) - D(0) * R(0)) / u) * (1 - u)² du > 1 / 6 * D(0) * R(0)` for nonlinear
  pushed wave speed selection `c > c_L`.
- `integrableOn_stokesRogersJames_dini`, `pushedCriterionIntegral_stokesRogersJames`,
  `pushedCriterion_stokesRogersJames_iff`, `betaVariationalFunctional_stokesRogersJames`,
  `concaveOn_extendedBetaFunctional_stokesRogersJames`,
  `exists_lt_betaVariationalFunctional_stokesRogersJames_iff`,
  `pushedCriterion_scalarWave_benchmark`: exact evaluation of the criterion on the
  Stokes–Rogers–James degenerate-diffusion logistic family `D(u) = u + δ`, `f(u) = u * (1 - u)`
  (recovering the sharp threshold `δ < 1 / 2`) and joint PDE/ODE non-vacuity verification on an
  explicit pushed travelling wave.

## Source correspondence

- `\label{sec:criterion}` (lines 454–466, Beta pole expansion, leading-edge limit
  `lim_{β ↗ 2} F(β) = 2 D(0) f'(0)`, and recovery of `c ≥ c_L`):
  `mul_beta_two_sub_two_add`, `hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six`,
  `tendsto_beta_two_sub_two_add_sub_inv`, `tendsto_two_sub_mul_numerator_integral`,
  `tendsto_betaVariationalFunctional`, `linearMarginalSpeed_le_of_flux_bound`.
- `\label{eq:beta_criteria}` and zero-linearization discussion (lines 468–482, negative
  left-derivative criterion at `β = 2⁻`, concavity converse, and `D(0) f'(0) = 0` nonlinear
  selection):
  `extendedBetaFunctional`, `exists_mem_Ioo_lt_of_hasDerivWithinAt_neg`,
  `lt_sSup_Ico_of_hasDerivWithinAt_neg`, `exists_mem_Ico_lt_iff_neg_of_concaveOn`,
  `linearMarginalSpeed_eq_zero_of_mul_eq_zero`, `betaVariationalFunctional_nonneg`,
  `betaVariationalFunctional_pos_of_continuousOn`,
  `linearMarginalSpeed_lt_of_mul_deriv_eq_zero_flux_bound`.
- `\label{eq: criterion one species}` and Stokes–Rogers–James example (lines 483–507, per-capita
  decomposition `f(u) = u R(u)`, asymptotic expansion of `N(β)` and `F(β)` at `β = 2⁻`, explicit
  integral criterion, and `δ < 1 / 2` threshold):
  `pushedCriterionIntegral`, `hasDerivAt_mul_at_zero`, `integrableOn_sub_div_of_holder`,
  `integral_mul_perCapita_eq_beta_add`, `mul_beta_two_sub_one_add`,
  `hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two`, `tendsto_beta_two_sub_one_add_sub_inv`,
  `tendsto_perCapita_remainder_integral`, `tendsto_numerator_sub_pole`,
  `hasDerivWithinAt_extendedBetaFunctional`, `pushed_leftDeriv_neg_iff`,
  `exists_lt_betaVariationalFunctional_of_pushedCriterion`,
  `exists_lt_betaVariationalFunctional_iff_pushedCriterion_of_concaveOn`,
  `linearMarginalSpeed_lt_of_pushedCriterion_flux_bound`,
  `pushedCriterionIntegral_stokesRogersJames`, `pushedCriterion_stokesRogersJames_iff`,
  `betaVariationalFunctional_stokesRogersJames`,
  `exists_lt_betaVariationalFunctional_stokesRogersJames_iff`,
  `pushedCriterion_scalarWave_benchmark`.

## Formalization Notes

None (two minor prose remarks in `arXiv:2603.17601v1` do not affect any formal statement: line 480
writes the example Allee reaction as `u(u - a)(1 - a)` for `u(1 - u)(u - a)` as written properly in
`\label{eq:allee}`, and line 491 remarks that Dini integrability of
`(D(u) R(u) - D(0) R(0)) / u` means `O(u ^ a)` for `a > 0`, whereas Hölder decay for some `a > 0`
is a sufficient condition for Dini integrability as proved in `integrableOn_sub_div_of_holder`,
while all main theorems require only Dini integrability itself).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. Euler Beta pole expansions as `β → 2⁻` -/

section BetaAsymptotics

private lemma Gamma_three_eq : Real.Gamma 3 = 2 := by
  have h2 : Real.Gamma 2 = 1 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  rw [show (3 : ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one two_ne_zero, h2, mul_one]

private lemma Gamma_four_eq : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Gamma_three_eq]
  norm_num

private lemma hasDerivAt_Gamma_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.Gamma (Real.Gamma x * Real.digamma x) x := by
  have hx_reg : ∀ m : ℕ, x ≠ -(m : ℝ) := fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hlog : HasDerivAt (fun y ↦ Real.log (Real.Gamma y)) (Real.digamma x) x :=
    Real.hasDerivAt_log_Gamma hx_reg
  have hexp : HasDerivAt (fun y ↦ Real.exp (Real.log (Real.Gamma y)))
      (Real.exp (Real.log (Real.Gamma x)) * Real.digamma x) x :=
    hlog.exp
  have hcongr : (fun y ↦ Real.exp (Real.log (Real.Gamma y))) =ᶠ[𝓝 x] Real.Gamma := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact Real.exp_log (Real.Gamma_pos_of_pos hy)
  refine (hexp.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  rw [Real.exp_log (Real.Gamma_pos_of_pos hx)]

/-- Away from the simple pole at `β = 2`, multiplying `B(2 - β, 2 + β)` by `2 - β` removes the
singularity and yields `Γ(3 - β) * Γ(2 + β) / 6`. -/
theorem mul_beta_two_sub_two_add {β : ℝ} (hβ : β ≠ 2) :
    (2 - β) * ProbabilityTheory.beta (2 - β) (2 + β) =
      Real.Gamma (3 - β) * Real.Gamma (2 + β) / 6 := by
  have hsub : 2 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hrec : Real.Gamma (3 - β) = (2 - β) * Real.Gamma (2 - β) := by
    rw [show 3 - β = (2 - β) + 1 by ring, Real.Gamma_add_one hsub]
  rw [ProbabilityTheory.beta, show (2 - β) + (2 + β) = 4 by ring, Gamma_four_eq, hrec]
  ring

/-- Away from the simple pole at `β = 2`, multiplying `B(2 - β, 1 + β)` by `2 - β` removes the
singularity and yields `Γ(3 - β) * Γ(1 + β) / 2`. -/
theorem mul_beta_two_sub_one_add {β : ℝ} (hβ : β ≠ 2) :
    (2 - β) * ProbabilityTheory.beta (2 - β) (1 + β) =
      Real.Gamma (3 - β) * Real.Gamma (1 + β) / 2 := by
  have hsub : 2 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hrec : Real.Gamma (3 - β) = (2 - β) * Real.Gamma (2 - β) := by
    rw [show 3 - β = (2 - β) + 1 by ring, Real.Gamma_add_one hsub]
  rw [ProbabilityTheory.beta, show (2 - β) + (1 + β) = 3 by ring, Gamma_three_eq, hrec]
  ring

/-- The regularized denominator factor `β ↦ Γ(3 - β) * Γ(2 + β) / 6` takes value `1` and has exact
derivative `ψ(4) - ψ(1) = 11 / 6` at `β = 2`. -/
theorem hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six :
    HasDerivAt (fun β ↦ Real.Gamma (3 - β) * Real.Gamma (2 + β) / 6) (11 / 6) 2 := by
  have h1 : HasDerivAt (fun β : ℝ ↦ Real.Gamma (3 - β))
      ((Real.Gamma (3 - 2) * Real.digamma (3 - 2)) * (-1)) 2 :=
    (hasDerivAt_Gamma_pos (by norm_num : (0 : ℝ) < 3 - 2)).comp 2
      ((hasDerivAt_id (2 : ℝ)).const_sub 3)
  have h2 : HasDerivAt (fun β : ℝ ↦ Real.Gamma (2 + β))
      ((Real.Gamma (2 + 2) * Real.digamma (2 + 2)) * 1) 2 :=
    (hasDerivAt_Gamma_pos (by norm_num : (0 : ℝ) < 2 + 2)).comp 2
      ((hasDerivAt_id (2 : ℝ)).const_add 2)
  have hreg : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun x hx m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hψ2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.digamma_apply_add_one (hreg 1 one_pos)
  have hψ3 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using Real.digamma_apply_add_one (hreg 2 two_pos)
  have hψ4 : Real.digamma 4 = Real.digamma 3 + 1 / 3 := by
    simpa [show (3 : ℝ) + 1 = 4 by norm_num] using Real.digamma_apply_add_one (hreg 3 (by norm_num))
  refine ((h1.mul h2).div_const 6).congr_deriv ?_
  rw [show (3 : ℝ) - 2 = 1 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num,
    Real.Gamma_one, Gamma_four_eq, hψ4, hψ3, hψ2]
  ring

/-- The regularized numerator factor `β ↦ Γ(3 - β) * Γ(1 + β) / 2` takes value `1` and has exact
derivative `ψ(3) - ψ(1) = 3 / 2` at `β = 2`. -/
theorem hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two :
    HasDerivAt (fun β ↦ Real.Gamma (3 - β) * Real.Gamma (1 + β) / 2) (3 / 2) 2 := by
  have h1 : HasDerivAt (fun β : ℝ ↦ Real.Gamma (3 - β))
      ((Real.Gamma (3 - 2) * Real.digamma (3 - 2)) * (-1)) 2 :=
    (hasDerivAt_Gamma_pos (by norm_num : (0 : ℝ) < 3 - 2)).comp 2
      ((hasDerivAt_id (2 : ℝ)).const_sub 3)
  have h2 : HasDerivAt (fun β : ℝ ↦ Real.Gamma (1 + β))
      ((Real.Gamma (1 + 2) * Real.digamma (1 + 2)) * 1) 2 :=
    (hasDerivAt_Gamma_pos (by norm_num : (0 : ℝ) < 1 + 2)).comp 2
      ((hasDerivAt_id (2 : ℝ)).const_add 1)
  have hreg : ∀ x : ℝ, 0 < x → ∀ m : ℕ, x ≠ -(m : ℝ) := fun x hx m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hψ2 : Real.digamma 2 = Real.digamma 1 + 1 := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using Real.digamma_apply_add_one (hreg 1 one_pos)
  have hψ3 : Real.digamma 3 = Real.digamma 2 + 1 / 2 := by
    simpa [show (2 : ℝ) + 1 = 3 by norm_num] using Real.digamma_apply_add_one (hreg 2 two_pos)
  refine ((h1.mul h2).div_const 2).congr_deriv ?_
  rw [show (3 : ℝ) - 2 = 1 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
    Real.Gamma_one, Gamma_three_eq, hψ3, hψ2]
  ring

/-- As `β → 2⁻`, `(2 - β) * B(2 - β, 2 + β) → 1`. -/
theorem tendsto_mul_beta_two_sub_two_add :
    Tendsto (fun β : ℝ ↦ (2 - β) * ProbabilityTheory.beta (2 - β) (2 + β)) (𝓝[<] 2) (𝓝 1) := by
  have hcont : Tendsto (fun β : ℝ ↦ Real.Gamma (3 - β) * Real.Gamma (2 + β) / 6)
      (𝓝[<] 2) (𝓝 1) := by
    have h := hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 2))
    rwa [show (3 : ℝ) - 2 = 1 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num,
      Real.Gamma_one, Gamma_four_eq, one_mul, div_self (by norm_num)] at h
  refine hcont.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 2)
  exact (mul_beta_two_sub_two_add hβ.ne).symm

private lemma tendsto_div_two_sub_sub_inv {g B : ℝ → ℝ} {L : ℝ}
    (hg2 : g 2 = 1) (hd : HasDerivAt g L 2)
    (hB : ∀ β, β ≠ 2 → (2 - β) * B β = g β) :
    Tendsto (fun β : ℝ ↦ B β - (2 - β)⁻¹) (𝓝[<] 2) (𝓝 (-L)) := by
  have hsl : Tendsto (fun β : ℝ ↦ -slope g 2 β) (𝓝[<] 2) (𝓝 (-L)) :=
    ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsLT_le_nhdsNE 2)).neg
  refine hsl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 2)
  have hsub : 2 - β ≠ 0 := sub_ne_zero.mpr hβ.ne.symm
  have hsub' : β - 2 ≠ 0 := sub_ne_zero.mpr hβ.ne
  have hB_eq : B β = g β / (2 - β) := by rw [eq_div_iff hsub, mul_comm]; exact hB β hβ.ne
  rw [slope_def_field, hg2, hB_eq]
  field_simp [hsub, hsub']
  ring

/-- Asymptotic pole subtraction for `B(2 - β, 2 + β)` as `β → 2⁻`:
`B(2 - β, 2 + β) - (2 - β)⁻¹ → -11 / 6`. -/
theorem tendsto_beta_two_sub_two_add_sub_inv :
    Tendsto (fun β : ℝ ↦ ProbabilityTheory.beta (2 - β) (2 + β) - (2 - β)⁻¹)
      (𝓝[<] 2) (𝓝 (-11 / 6)) := by
  rw [show (-11 / 6 : ℝ) = -(11 / 6 : ℝ) by ring]
  refine tendsto_div_two_sub_sub_inv ?_ hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six
    fun _ hβ ↦ mul_beta_two_sub_two_add hβ
  rw [show (3 : ℝ) - 2 = 1 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num,
    Real.Gamma_one, Gamma_four_eq]
  norm_num

/-- Asymptotic pole subtraction for `B(2 - β, 1 + β)` as `β → 2⁻`:
`B(2 - β, 1 + β) - (2 - β)⁻¹ → -3 / 2`. -/
theorem tendsto_beta_two_sub_one_add_sub_inv :
    Tendsto (fun β : ℝ ↦ ProbabilityTheory.beta (2 - β) (1 + β) - (2 - β)⁻¹)
      (𝓝[<] 2) (𝓝 (-3 / 2)) := by
  rw [show (-3 / 2 : ℝ) = -(3 / 2 : ℝ) by ring]
  refine tendsto_div_two_sub_sub_inv ?_ hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two
    fun _ hβ ↦ mul_beta_two_sub_one_add hβ
  rw [show (3 : ℝ) - 2 = 1 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
    Real.Gamma_one, Gamma_three_eq]
  norm_num

end BetaAsymptotics

/-! ### 2. Leading-edge limit `lim_{β ↗ 2} F(β) = 2 D(0) f'(0)` and linear marginal speed bound -/

section LeadingEdgeLimit

private lemma rpow_one_sub_mul_u {u β : ℝ} (hu : 0 < u) :
    u * u ^ (-β) = u ^ ((2 - β) - 1) := by
  calc u * u ^ (-β) = u ^ (-β) * u := mul_comm _ _
    _ = u ^ (-β + 1) := (Real.rpow_add_one hu.ne' (-β)).symm
    _ = u ^ ((2 - β) - 1) := by congr 1; ring

private lemma tendsto_two_sub_mul_weighted_zero
    {q : ℝ → ℝ} {K : ℝ}
    (hK_nonneg : 0 ≤ K)
    (hq_lim : Tendsto q (𝓝[>] 0) (𝓝 0))
    (hq_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |q u| ≤ K)
    (hq_int : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 2 → IntegrableOn
      (fun u ↦ q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun β : ℝ ↦ (2 - β) *
      ∫ u in Ioo (0 : ℝ) 1, q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)))
      (𝓝[<] 2) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ₂, hδ₂_pos, hδ₂_le⟩ := Metric.tendsto_nhdsWithin_nhds.mp hq_lim (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₂ (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ₂_pos (by norm_num)
  have htail : Tendsto (fun β : ℝ ↦ (2 - β) * (K * δ ^ (1 - β))) (𝓝[<] 2) (𝓝 0) := by
    have hc : ContinuousAt (fun β : ℝ ↦ (2 - β) * (K * δ ^ (1 - β))) 2 :=
      ((continuousAt_const.sub continuousAt_id).mul
        (continuousAt_const.mul
          ((Real.continuous_const_rpow hδ_pos.ne').comp
            (continuous_const.sub continuous_id)).continuousAt))
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 2))
    rwa [sub_self, zero_mul] at ht
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2),
    htail (Metric.ball_mem_nhds 0 (half_pos hε))] with β hβ hβ_tail
  rw [mem_preimage, Metric.mem_ball] at hβ_tail
  have h2β_pos : 0 < 2 - β := sub_pos.mpr hβ.2
  have hdom1 : IntegrableOn
      (fun u : ℝ ↦ (ε / 2) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 : ℝ) - 1))) (Ioo (0 : ℝ) 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 2 - β) (b := 1)).mpr
      ⟨h2β_pos, one_pos⟩).const_mul (ε / 2)
  have hdom2 : IntegrableOn (fun _ : ℝ ↦ K * δ ^ (1 - β)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp)
  have hpt : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))‖ ≤
        (ε / 2) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) + K * δ ^ (1 - β) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have h1u_le : (1 - u) ^ ((1 + β) - 1) ≤ 1 :=
      Real.rpow_le_one hu1.le (by linarith) (by linarith [hβ.1])
    have hexp : (2 - β) - 1 = 1 - β := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
      (Real.rpow_nonneg hu1.le _)), show (1 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one]
    rcases lt_or_ge u δ with hu_lt | hu_ge
    · have hdist : dist u 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
        exact lt_of_lt_of_le hu_lt (min_le_left _ _)
      have hq_small : |q u| ≤ ε / 2 := by
        have h := hδ₂_le hu0 hdist; rw [Real.dist_eq, sub_zero] at h; exact h.le
      have hterm1 : |q u| * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)) ≤
          (ε / 2) * u ^ ((2 - β) - 1) := by
        calc |q u| * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))
            ≤ (ε / 2) * (u ^ ((2 - β) - 1) * 1) :=
              mul_le_mul hq_small
                (mul_le_mul_of_nonneg_left h1u_le (Real.rpow_nonneg hu0.le _))
                (by positivity) (by positivity)
          _ = (ε / 2) * u ^ ((2 - β) - 1) := by ring
      exact le_add_of_le_of_nonneg hterm1 (mul_nonneg hK_nonneg (Real.rpow_nonneg hδ_pos.le _))
    · have hu_rpow : u ^ ((2 - β) - 1) ≤ δ ^ (1 - β) := by
        rw [hexp]; exact Real.rpow_le_rpow_of_nonpos hδ_pos hu_ge (by linarith [hβ.1])
      have hterm2 : |q u| * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)) ≤
          K * δ ^ (1 - β) := by
        calc |q u| * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))
            ≤ K * (δ ^ (1 - β) * 1) :=
              mul_le_mul (hq_bdd u hu)
                (mul_le_mul hu_rpow h1u_le (Real.rpow_nonneg hu1.le _)
                  (Real.rpow_nonneg hδ_pos.le _))
                (by positivity) hK_nonneg
          _ = K * δ ^ (1 - β) := by ring
      exact le_add_of_nonneg_of_le
        (mul_nonneg (half_pos hε).le (Real.rpow_nonneg hu0.le _)) hterm2
  have hint_le : ‖∫ u in Ioo (0 : ℝ) 1,
      q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))‖ ≤
        (ε / 2) * (1 / (2 - β)) + K * δ ^ (1 - β) := by
    calc ‖∫ u in Ioo (0 : ℝ) 1, q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))‖
        ≤ ∫ u in Ioo (0 : ℝ) 1,
            ‖q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioo (0 : ℝ) 1,
            ((ε / 2) * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) + K * δ ^ (1 - β)) :=
          integral_mono_ae (hq_int ⟨by linarith [hβ.1], hβ.2⟩).norm
            (Integrable.add hdom1 hdom2)
            (Filter.Eventually.mono (ae_restrict_mem measurableSet_Ioo) hpt)
      _ = (ε / 2) * (∫ u in Ioo (0 : ℝ) 1, u ^ ((2 - β) - 1) * (1 - u) ^ ((1 : ℝ) - 1)) +
            ∫ _ in Ioo (0 : ℝ) 1, K * δ ^ (1 - β) := by
          rw [integral_add hdom1 hdom2, integral_const_mul]
      _ = (ε / 2) * (1 / (2 - β)) + K * δ ^ (1 - β) := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
            TauCeti.integral_rpow_mul_one_sub_rpow h2β_pos (one_pos : (0 : ℝ) < 1),
            ProbabilityTheory.beta_one_right h2β_pos, setIntegral_const, Real.volume_real_Ioo,
            sub_zero, max_eq_left zero_le_one, one_smul]
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos h2β_pos, ← Real.norm_eq_abs]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hβ_tail
  calc (2 - β) * ‖∫ u in Ioo (0 : ℝ) 1,
        q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))‖
      ≤ (2 - β) * ((ε / 2) * (1 / (2 - β)) + K * δ ^ (1 - β)) :=
        mul_le_mul_of_nonneg_left hint_le h2β_pos.le
    _ = ε / 2 + (2 - β) * (K * δ ^ (1 - β)) := by field_simp [h2β_pos.ne']
    _ < ε := by linarith [hβ_tail]

/-- If `D` is continuous at `0`, `f 0 = 0`, `HasDerivAt f f'₀ 0`, and `D * f` is measurable and
bounded on `(0, 1)`, then `(2 - β) * ∫ u in (0, 1), D u * f u * u ^ (-β) * (1 - u) ^ β` converges to
`D 0 * f'₀` as `β → 2⁻`. -/
theorem tendsto_two_sub_mul_numerator_integral
    {D f : ℝ → ℝ} {f'₀ M : ℝ}
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf' : HasDerivAt f f'₀ 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M) :
    Tendsto (fun β : ℝ ↦ (2 - β) * ∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β)
      (𝓝[<] 2) (𝓝 (D 0 * f'₀)) := by
  let q : ℝ → ℝ := fun u ↦ D u * f u / u - D 0 * f'₀
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 0) := by
    have hf_div : Tendsto (fun u ↦ f u / u) (𝓝[>] 0) (𝓝 f'₀) := by
      have hsl := (hasDerivAt_iff_tendsto_slope.mp hf').mono_left (nhdsGT_le_nhdsNE 0)
      refine hsl.congr' (Eventually.of_forall fun u ↦ ?_)
      rw [slope_def_field, hf0, sub_zero, sub_zero]
    have hD_lim : Tendsto D (𝓝[>] 0) (𝓝 (D 0)) := hD.tendsto.mono_left nhdsWithin_le_nhds
    have hmul : Tendsto (fun u ↦ D u * (f u / u) - D 0 * f'₀) (𝓝[>] 0)
        (𝓝 (D 0 * f'₀ - D 0 * f'₀)) :=
      (hD_lim.mul hf_div).sub_const _
    rw [sub_self] at hmul
    exact hmul.congr fun u ↦ by dsimp [q]; ring
  obtain ⟨δ₀, hδ₀_pos, hδ₀_le⟩ := Metric.tendsto_nhdsWithin_nhds.mp hq_lim 1 one_pos
  let δ₁ : ℝ := min δ₀ (1 / 2)
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (by norm_num)
  let K : ℝ := max 1 (max M 0 / δ₁ + |D 0 * f'₀|)
  have hK_nonneg : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  have hq_bdd : ∀ u ∈ Ioo (0 : ℝ) 1, |q u| ≤ K := by
    intro u hu
    rcases lt_or_ge u δ₁ with hu_lt | hu_ge
    · have hdist : dist u 0 < δ₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
        exact lt_of_lt_of_le hu_lt (min_le_left _ _)
      have h1 := hδ₀_le hu.1 hdist
      rw [Real.dist_eq, sub_zero] at h1
      exact le_trans h1.le (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      dsimp [q]
      refine (abs_sub _ _).trans (add_le_add_left ?_ _)
      rw [abs_div, abs_of_pos hu.1]
      exact div_le_div₀ (le_max_right M 0) ((hf_bound u hu).trans (le_max_left M 0)) hδ₁_pos hu_ge
  have hq_meas : AEStronglyMeasurable q (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hdiv : q = fun u ↦ (D u * f u) * u⁻¹ - D 0 * f'₀ := by
      ext u; dsimp [q]; rw [div_eq_mul_inv]
    rw [hdiv]
    exact (hmeas.mul measurable_id.inv.aestronglyMeasurable).sub aestronglyMeasurable_const
  have hq_int : ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 2 → IntegrableOn
      (fun u ↦ q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))) (Ioo (0 : ℝ) 1) := by
    intro β hβ
    refine (((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 2 - β) (b := 1 + β)).mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul K).mono'
      (hq_meas.mul (by fun_prop : Measurable fun u : ℝ ↦
        u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hw_nonneg : 0 ≤ u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1) :=
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw_nonneg]
    exact mul_le_mul_of_nonneg_right (hq_bdd u hu) hw_nonneg
  have hmain : Tendsto (fun β : ℝ ↦ D 0 * f'₀ *
      ((2 - β) * ProbabilityTheory.beta (2 - β) (1 + β))) (𝓝[<] 2) (𝓝 (D 0 * f'₀)) := by
    have hg : Tendsto (fun β : ℝ ↦ Real.Gamma (3 - β) * Real.Gamma (1 + β) / 2)
        (𝓝[<] 2) (𝓝 1) := by
      have h := hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two.continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio 2))
      rwa [show (3 : ℝ) - 2 = 1 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
        Real.Gamma_one, Gamma_three_eq, one_mul, div_self two_ne_zero] at h
    have hm := hg.const_mul (D 0 * f'₀)
    rw [mul_one] at hm
    refine hm.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 2)
    rw [mul_beta_two_sub_one_add hβ.ne]
  have hsum := hmain.add (tendsto_two_sub_mul_weighted_zero hK_nonneg hq_lim hq_bdd hq_int)
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
  have hbeta_int : IntegrableOn
      (fun u : ℝ ↦ D 0 * f'₀ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))) (Ioo (0 : ℝ) 1) :=
    ((TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff (a := 2 - β) (b := 1 + β)).mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul (D 0 * f'₀)
  have hcongr : (∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β) =
      (∫ u in Ioo (0 : ℝ) 1,
        (D 0 * f'₀ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)) +
          q u * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)))) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    dsimp [q]
    have hu_eq := rpow_one_sub_mul_u hu.1 (β := β)
    have h1u_eq : (1 - u) ^ ((1 + β) - 1) = (1 - u) ^ β := by congr 1; ring
    rw [← hu_eq, h1u_eq]
    field_simp [hu.1.ne']
    ring
  have hbeta_val : ∫ u in Ioo (0 : ℝ) 1, u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1) =
      ProbabilityTheory.beta (2 - β) (1 + β) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith [hβ.1])
  rw [hcongr, integral_add hbeta_int (hq_int hβ), integral_const_mul, hbeta_val]
  ring

/-- Leading-edge limit `lim_{β ↗ 2} F(β) = 2 * D(0) * f'₀` when `D` is continuous at `0`,
`f 0 = 0`, `HasDerivAt f f'₀ 0`, and `D * f` is measurable and bounded on `(0, 1)`. -/
theorem tendsto_betaVariationalFunctional_of_hasDerivAt
    {D f : ℝ → ℝ} {f'₀ M : ℝ}
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf' : HasDerivAt f f'₀ 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M) :
    Tendsto (betaVariationalFunctional D f) (𝓝[<] 2) (𝓝 (2 * D 0 * f'₀)) := by
  have hβ_lim : Tendsto id (𝓝[<] (2 : ℝ)) (𝓝 2) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hnum := tendsto_two_sub_mul_numerator_integral hD hf0 hf' hmeas hf_bound
  have hquot := (hβ_lim.mul hnum).div tendsto_mul_beta_two_sub_two_add one_ne_zero
  rw [div_one, ← mul_assoc] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 2)
  have hsub : 2 - β ≠ 0 := sub_ne_zero.mpr hβ.ne.symm
  rw [betaVariationalFunctional_apply]
  simp only [Pi.div_apply, id_eq]
  field_simp [hsub]

/-- Leading-edge limit `lim_{β ↗ 2} F(β) = 2 * D(0) * deriv f 0` when `D` is continuous at `0`,
`f 0 = 0`, `f` is differentiable at `0`, and `D * f` is measurable and bounded on `(0, 1)`. -/
theorem tendsto_betaVariationalFunctional
    {D f : ℝ → ℝ} {M : ℝ}
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf_diff : DifferentiableAt ℝ f 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M) :
    Tendsto (betaVariationalFunctional D f) (𝓝[<] 2) (𝓝 (2 * D 0 * deriv f 0)) :=
  tendsto_betaVariationalFunctional_of_hasDerivAt hD hf0 hf_diff.hasDerivAt hmeas hf_bound

/-- Whenever `betaVariationalFunctional D f` is bounded above on `[0, 2)` and satisfies the
leading-edge hypotheses at `u = 0`, its supremum over `[0, 2)` is at least
`2 * D(0) * deriv f 0`. -/
theorem two_mul_le_sSup_betaVariationalFunctional
    {D f : ℝ → ℝ} {M : ℝ}
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf_diff : DifferentiableAt ℝ f 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M)
    (hbdd : BddAbove (betaVariationalFunctional D f '' Ico (0 : ℝ) 2)) :
    2 * D 0 * deriv f 0 ≤ sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) := by
  refine le_of_tendsto (tendsto_betaVariationalFunctional hD hf0 hf_diff hmeas hf_bound) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
  exact le_csSup hbdd ⟨β, ⟨hβ.1.le, hβ.2⟩, rfl⟩

/-- Recovery of the linear marginal stability speed bound `c_L ≤ c` from the variational supremum
inequality `sup_{β ∈ [0, 2)} F(β) ≤ 1 / 2 * c ^ 2`. -/
private theorem linearMarginalSpeed_le_of_sSup_le_half_sq
    {c M : ℝ} {D f : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hDf0 : 0 ≤ D 0 * deriv f 0)
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf_diff : DifferentiableAt ℝ f 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M)
    (hbdd : BddAbove (betaVariationalFunctional D f '' Ico (0 : ℝ) 2))
    (hsSup : sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2) :
    linearMarginalSpeed (D 0) (deriv f 0) ≤ c := by
  have hle : 2 * D 0 * deriv f 0 ≤ 1 / 2 * c ^ 2 :=
    (two_mul_le_sSup_betaVariationalFunctional hD hf0 hf_diff hmeas hf_bound hbdd).trans hsSup
  rw [linearMarginalSpeed_apply]
  have hsq : (2 * Real.sqrt (D 0 * deriv f 0)) ^ 2 ≤ c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDf0]
    linarith
  nlinarith [Real.sqrt_nonneg (D 0 * deriv f 0)]

/-- Variational proof of the linear marginal stability bound
`linearMarginalSpeed (D 0) (deriv f 0) ≤ c` for any scalar phase-plane travelling wave satisfying
endpoint linear bounds on `D * f` and `D * v`. -/
theorem linearMarginalSpeed_le_of_flux_bound
    {c M_f M_p : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hc : 0 ≤ c)
    (hDf0 : 0 ≤ D 0 * deriv f 0)
    (hD : ContinuousAt D 0)
    (hf0 : f 0 = 0)
    (hf_diff : DifferentiableAt ℝ f 0)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M_f * (u * (1 - u)))
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u))) :
    linearMarginalSpeed (D 0) (deriv f 0) ≤ c := by
  have hf_bdd_const : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ max M_f 0 := fun u hu ↦ by
    have hu_prod : u * (1 - u) ≤ 1 := by nlinarith [hu.1, hu.2]
    calc |D u * f u| ≤ M_f * (u * (1 - u)) := hf_bound u hu
      _ ≤ max M_f 0 * (u * (1 - u)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hu.1.le (sub_pos.mpr hu.2).le)
      _ ≤ max M_f 0 * 1 := mul_le_mul_of_nonneg_left hu_prod (le_max_right _ _)
      _ = max M_f 0 := mul_one _
  exact linearMarginalSpeed_le_of_sSup_le_half_sq hc hDf0 hD hf0 hf_diff hmeas hf_bdd_const
    (bddAbove_betaVariationalFunctional_of_flux_bound hode hmeas hf_bound hp_bound)
    (sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hode hmeas hf_bound hp_bound)

end LeadingEdgeLimit

/-! ### 3. Zero-linearization nonlinear speed selection (`D(0) f'(0) = 0`) -/

section ZeroLinearization

/-- When the leading-edge product vanishes (`D₀ * f'₀ = 0`), as in degenerate-diffusion
Porous–Fisher models (`D(0) = 0`) or neutral leading-edge reaction models (`f'(0) = 0`), the linear
marginal speed `linearMarginalSpeed D₀ f'₀` equals `0`. -/
theorem linearMarginalSpeed_eq_zero_of_mul_eq_zero {D₀ f'₀ : ℝ} (h : D₀ * f'₀ = 0) :
    linearMarginalSpeed D₀ f'₀ = 0 := by
  rw [linearMarginalSpeed_apply, h, Real.sqrt_zero, mul_zero]

/-- Whenever `D(u) * f(u) ≥ 0` on `(0, 1)`, `betaVariationalFunctional D f β ≥ 0` for every
`β ∈ [0, 2)`. -/
theorem betaVariationalFunctional_nonneg
    {D f : ℝ → ℝ} {β : ℝ}
    (hβ : β ∈ Ico (0 : ℝ) 2)
    (hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ D u * f u) :
    0 ≤ betaVariationalFunctional D f β := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]
  · rw [betaVariationalFunctional_apply]
    have hbeta_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
      ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith)
    have hint_nonneg : 0 ≤ ∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β :=
      setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        mul_nonneg (mul_nonneg (hnonneg u hu) (Real.rpow_nonneg hu.1.le _))
          (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
    exact div_nonneg (mul_nonneg hβ_pos.le hint_nonneg) hbeta_pos.le

/-- If `D * f` is continuous and nonnegative on `(0, 1)` and strictly positive at some point of
`(0, 1)`, then `betaVariationalFunctional D f β > 0` for every `β ∈ (0, 2)` with integrable
numerator. -/
theorem betaVariationalFunctional_pos_of_continuousOn
    {D f : ℝ → ℝ} {β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2)
    (hcont : ContinuousOn (fun u ↦ D u * f u) (Ioo (0 : ℝ) 1))
    (hint : IntegrableOn (fun u ↦ D u * f u * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ D u * f u)
    (hpos : ∃ u₀ ∈ Ioo (0 : ℝ) 1, 0 < D u₀ * f u₀) :
    0 < betaVariationalFunctional D f β := by
  obtain ⟨u₀, hu₀, hpos₀⟩ := hpos
  rw [betaVariationalFunctional_apply]
  have hbeta_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
    ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ.1])
  have hae_nonneg : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ D u * f u * u ^ (-β) * (1 - u) ^ β := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact mul_nonneg (mul_nonneg (hnonneg u hu) (Real.rpow_nonneg hu.1.le _))
      (Real.rpow_nonneg (sub_pos.mpr hu.2).le _)
  have hint_pos : 0 < ∫ u in Ioo (0 : ℝ) 1, D u * f u * u ^ (-β) * (1 - u) ^ β := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae hae_nonneg hint]
    have hnhds : {u | 0 < D u * f u} ∩ Ioo (0 : ℝ) 1 ∈ 𝓝 u₀ :=
      Filter.inter_mem
        ((hcont.continuousAt (Ioo_mem_nhds hu₀.1 hu₀.2)).preimage_mem_nhds (Ioi_mem_nhds hpos₀))
        (Ioo_mem_nhds hu₀.1 hu₀.2)
    obtain ⟨a, b, hab_mem, hab_sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
    have hsub_supp : Ioo a b ⊆
        Function.support (fun u ↦ D u * f u * u ^ (-β) * (1 - u) ^ β) ∩ Ioo (0 : ℝ) 1 := fun u hu ↦
      let ⟨hDf_u, hu_Ioo⟩ := hab_sub hu
      ⟨(mul_pos (mul_pos hDf_u (Real.rpow_pos_of_pos hu_Ioo.1 _))
        (Real.rpow_pos_of_pos (sub_pos.mpr hu_Ioo.2) _)).ne', hu_Ioo⟩
    have hvol_pos : (0 : ENNReal) < volume (Ioo a b) := by simp [hab_mem.1.trans hab_mem.2]
    exact hvol_pos.trans_le (measure_mono hsub_supp)
  exact div_pos (mul_pos hβ.1 hint_pos) hbeta_pos

/-- Strict nonlinear speed selection (`c > c_L = 0`) in the zero-linearization regime
`D(0) * f'₀ = 0` (`HasDerivAt f f'₀ 0`) whenever `betaVariationalFunctional D f` is strictly
positive at some `β ∈ (0, 2)` (covering both Porous–Fisher models with `D(0) = 0` and Allee-type
reactions where `f` is negative near `0` but `F(β) > 0` for some interior `β`). -/
private theorem linearMarginalSpeed_lt_of_mul_deriv_eq_zero
    {c f'₀ : ℝ} {D f : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hf' : HasDerivAt f f'₀ 0)
    (hzero : D 0 * f'₀ = 0)
    (hbdd : BddAbove (betaVariationalFunctional D f '' Ico (0 : ℝ) 2))
    (hsSup : sSup (betaVariationalFunctional D f '' Ico (0 : ℝ) 2) ≤ 1 / 2 * c ^ 2)
    (hpos : ∃ β ∈ Ioo (0 : ℝ) 2, 0 < betaVariationalFunctional D f β) :
    linearMarginalSpeed (D 0) (deriv f 0) < c := by
  obtain ⟨β, hβ, hF_pos⟩ := hpos
  rw [hf'.deriv, linearMarginalSpeed_eq_zero_of_mul_eq_zero hzero]
  have hcsq_pos : 0 < 1 / 2 * c ^ 2 :=
    hF_pos.trans_le ((le_csSup hbdd ⟨β, ⟨hβ.1.le, hβ.2⟩, rfl⟩).trans hsSup)
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · norm_num at hcsq_pos
  · exact hc_pos

/-- Phase-plane travelling-wave specialization of zero-linearization nonlinear speed selection: if
`HasDerivAt f f'₀ 0` with `D(0) * f'₀ = 0` and `D * f` is continuous, nonnegative, and not
identically zero on `(0, 1)`, then every travelling wave `c ≥ 0` satisfying endpoint flux bounds has
`linearMarginalSpeed (D 0) (deriv f 0) < c`. -/
theorem linearMarginalSpeed_lt_of_mul_deriv_eq_zero_flux_bound
    {c f'₀ M_f M_p : ℝ} {D f v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D f v)
    (hc : 0 ≤ c)
    (hf' : HasDerivAt f f'₀ 0)
    (hzero : D 0 * f'₀ = 0)
    (hcont : ContinuousOn (fun u ↦ D u * f u) (Ioo (0 : ℝ) 1))
    (hnonneg : ∀ u ∈ Ioo (0 : ℝ) 1, 0 ≤ D u * f u)
    (hpos : ∃ u₀ ∈ Ioo (0 : ℝ) 1, 0 < D u₀ * f u₀)
    (hf_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * f u| ≤ M_f * (u * (1 - u)))
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u))) :
    linearMarginalSpeed (D 0) (deriv f 0) < c := by
  have hmeas : AEStronglyMeasurable (fun u ↦ D u * f u) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    hcont.aestronglyMeasurable measurableSet_Ioo
  have hβ1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := ⟨one_pos, one_lt_two⟩
  exact linearMarginalSpeed_lt_of_mul_deriv_eq_zero hc hf' hzero
    (bddAbove_betaVariationalFunctional_of_flux_bound hode hmeas hf_bound hp_bound)
    (sSup_betaVariationalFunctional_le_half_sq_speed_of_flux_bound hode hmeas hf_bound hp_bound)
    ⟨1, hβ1, betaVariationalFunctional_pos_of_continuousOn hβ1 hcont
      (integrableOn_mul_rpow_of_le_mul_one_sub hmeas hf_bound ⟨by norm_num, one_lt_two⟩)
      hnonneg hpos⟩

end ZeroLinearization

/-! ### 4. Continuous extension to `β = 2`, negative left-derivative criterion, and concavity -/

section LeftDerivativeCriterion

/-- Continuous extension of the Beta variational functional for `f(u) = u * R(u)` across the
removable singularity at `β = 2`, assigning the leading-edge limit value `2 * D(0) * R(0)` at
`β = 2`. -/
noncomputable def extendedBetaFunctional (D R : ℝ → ℝ) (β : ℝ) : ℝ :=
  if β = 2 then 2 * D 0 * R 0 else betaVariationalFunctional D (fun u ↦ u * R u) β

/-- Definitional unfolding of `extendedBetaFunctional`. -/
theorem extendedBetaFunctional_def (D R : ℝ → ℝ) (β : ℝ) :
    extendedBetaFunctional D R β =
      if β = 2 then 2 * D 0 * R 0 else betaVariationalFunctional D (fun u ↦ u * R u) β :=
  rfl

@[simp, grind =]
theorem extendedBetaFunctional_apply (D R : ℝ → ℝ) (β : ℝ) :
    extendedBetaFunctional D R β =
      if β = 2 then 2 * D 0 * R 0 else betaVariationalFunctional D (fun u ↦ u * R u) β :=
  rfl

/-- Evaluation of `extendedBetaFunctional` at the pulled-wave boundary `β = 2`. -/
theorem extendedBetaFunctional_two (D R : ℝ → ℝ) :
    extendedBetaFunctional D R 2 = 2 * D 0 * R 0 := by
  simp

/-- Away from `β = 2`, `extendedBetaFunctional D R β` agrees with
`betaVariationalFunctional D (fun u ↦ u * R u) β`. -/
theorem extendedBetaFunctional_of_ne_two (D R : ℝ → ℝ) {β : ℝ} (hβ : β ≠ 2) :
    extendedBetaFunctional D R β = betaVariationalFunctional D (fun u ↦ u * R u) β := by
  simp [hβ]

/-- On `[0, 2)`, `extendedBetaFunctional D R` and `betaVariationalFunctional D (fun u ↦ u * R u)`
have the exact same image. -/
theorem image_extendedBetaFunctional_Ico (D R : ℝ → ℝ) :
    extendedBetaFunctional D R '' Ico (0 : ℝ) 2 =
      betaVariationalFunctional D (fun u ↦ u * R u) '' Ico (0 : ℝ) 2 :=
  image_congr fun _ hβ ↦ extendedBetaFunctional_of_ne_two D R hβ.2.ne

/-- Sufficient local criterion for interior supremum selection: if `F` has a strictly negative
left-derivative `L < 0` at `β = 2`, then there exists an interior point `β ∈ (0, 2)` with
`F 2 < F β`. -/
theorem exists_mem_Ioo_lt_of_hasDerivWithinAt_neg
    {F : ℝ → ℝ} {L : ℝ}
    (hderiv : HasDerivWithinAt F L (Iio 2) 2)
    (hL : L < 0) :
    ∃ β ∈ Ioo (0 : ℝ) 2, F 2 < F β := by
  have hsl : Tendsto (slope F 2) (𝓝[<] 2) (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (2 : ℝ))).mp hderiv
  have hev : ∀ᶠ β in 𝓝[<] (2 : ℝ), slope F 2 β < 0 ∧ β ∈ Ioo (0 : ℝ) 2 :=
    (hsl.eventually (Iio_mem_nhds hL)).and (Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2))
  obtain ⟨β, hslope, hβ⟩ := hev.exists
  rw [slope_def_field] at hslope
  have hneg : β - 2 < 0 := sub_neg.mpr hβ.2
  have hpos : 0 < F β - F 2 := by
    by_contra hle
    push Not at hle
    exact not_le_of_gt hslope (div_nonneg_of_nonpos hle hneg.le)
  exact ⟨β, hβ, sub_pos.mp hpos⟩

/-- If `F` has a strictly negative left-derivative at `β = 2` and is bounded above on `[0, 2)`, then
`F 2 < sSup (F '' [0, 2))`. -/
theorem lt_sSup_Ico_of_hasDerivWithinAt_neg
    {F : ℝ → ℝ} {L : ℝ}
    (hderiv : HasDerivWithinAt F L (Iio 2) 2)
    (hL : L < 0)
    (hbdd : BddAbove (F '' Ico (0 : ℝ) 2)) :
    F 2 < sSup (F '' Ico (0 : ℝ) 2) := by
  obtain ⟨β, hβ, hlt⟩ := exists_mem_Ioo_lt_of_hasDerivWithinAt_neg hderiv hL
  exact hlt.trans_le (le_csSup hbdd ⟨β, ⟨hβ.1.le, hβ.2⟩, rfl⟩)

/-- Concave converse for the negative left-derivative criterion: if `F` is concave on `[0, 2]` and
has left-derivative `L` at `β = 2`, then `F` exceeds `F 2` on `[0, 2)` if and only if `L < 0`. -/
theorem exists_mem_Ico_lt_iff_neg_of_concaveOn
    {F : ℝ → ℝ} {L : ℝ}
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 2) F)
    (hderiv : HasDerivWithinAt F L (Iio 2) 2) :
    (∃ β ∈ Ico (0 : ℝ) 2, F 2 < F β) ↔ L < 0 := by
  constructor
  · rintro ⟨β₀, hβ₀, hlt₀⟩
    have hsl : Tendsto (slope F 2) (𝓝[<] 2) (𝓝 L) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (2 : ℝ))).mp hderiv
    have hanti := hconc.antitoneOn_slope_lt ⟨zero_le_two, le_rfl⟩
    have hβ₀_mem : β₀ ∈ {y ∈ Icc (0 : ℝ) 2 | y < 2} := ⟨⟨hβ₀.1, hβ₀.2.le⟩, hβ₀.2⟩
    have hL_le : L ≤ slope F 2 β₀ := by
      refine le_of_tendsto hsl ?_
      filter_upwards [Ioo_mem_nhdsLT hβ₀.2] with β hβ
      exact hanti hβ₀_mem ⟨⟨hβ₀.1.trans hβ.1.le, hβ.2.le⟩, hβ.2⟩ hβ.1.le
    have hsl₀_neg : slope F 2 β₀ < 0 := by
      rw [slope_def_field]
      exact div_neg_of_pos_of_neg (sub_pos.mpr hlt₀) (sub_neg.mpr hβ₀.2)
    exact hL_le.trans_lt hsl₀_neg
  · intro hL
    obtain ⟨β, hβ, hlt⟩ := exists_mem_Ioo_lt_of_hasDerivWithinAt_neg hderiv hL
    exact ⟨β, ⟨hβ.1.le, hβ.2⟩, hlt⟩

end LeftDerivativeCriterion

/-! ### 5. Per-capita growth decomposition `f(u) = u R(u)` and explicit integral criterion -/

section ExplicitIntegralCriterion

/-- Explicit pushed-wave diagnostic integral
`∫ u in (0, 1), ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2` governing the sign of the
left-derivative `F'(2⁻)` of `betaVariationalFunctional` for `f(u) = u * R(u)`. -/
noncomputable def pushedCriterionIntegral (D R : ℝ → ℝ) : ℝ :=
  ∫ u in Ioo (0 : ℝ) 1, ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2

/-- Definitional unfolding of `pushedCriterionIntegral`. -/
theorem pushedCriterionIntegral_def (D R : ℝ → ℝ) :
    pushedCriterionIntegral D R =
      ∫ u in Ioo (0 : ℝ) 1, ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2 :=
  rfl

@[simp, grind =]
theorem pushedCriterionIntegral_apply (D R : ℝ → ℝ) :
    pushedCriterionIntegral D R =
      ∫ u in Ioo (0 : ℝ) 1, ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2 :=
  rfl

/-- If the per-capita growth rate `R` is continuous at `0`, then `f(u) = u * R(u)` is differentiable
at `0` with derivative `R 0`. -/
theorem hasDerivAt_mul_at_zero {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    HasDerivAt (fun u ↦ u * R u) (R 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine (hR.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [slope_def_field, zero_mul, sub_zero, sub_zero, mul_div_cancel_left₀ _ hu]

/-- Evaluation `deriv (fun u ↦ u * R u) 0 = R 0` whenever `R` is continuous at `0`. -/
theorem deriv_mul_at_zero {R : ℝ → ℝ} (hR : ContinuousAt R 0) :
    deriv (fun u ↦ u * R u) 0 = R 0 :=
  (hasDerivAt_mul_at_zero hR).deriv

/-- Any Hölder-continuous product `|D u * R u - D 0 * R 0| ≤ C * u ^ a` (`a > 0`) on `(0, 1)`
satisfies the Dini integrability hypothesis on `(D u * R u - D 0 * R 0) / u`. -/
theorem integrableOn_sub_div_of_holder
    {D R : ℝ → ℝ} {C a : ℝ}
    (ha : 0 < a)
    (hmeas : AEStronglyMeasurable (fun u ↦ D u * R u) (volume.restrict (Ioo (0 : ℝ) 1)))
    (hholder : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * R u - D 0 * R 0| ≤ C * u ^ a) :
    IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1) := by
  have hdom : IntegrableOn (fun u : ℝ ↦ max C 0 * (u ^ (a - 1) * (1 - u) ^ ((1 : ℝ) - 1)))
      (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨ha, one_pos⟩).const_mul (max C 0)
  have hmeas_div : AEStronglyMeasurable (fun u ↦ (D u * R u - D 0 * R 0) / u)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    have hdiv : (fun u ↦ (D u * R u - D 0 * R 0) / u) =
        fun u ↦ (D u * R u - D 0 * R 0) * u⁻¹ := by ext u; rw [div_eq_mul_inv]
    rw [hdiv]
    exact (hmeas.sub aestronglyMeasurable_const).mul measurable_id.inv.aestronglyMeasurable
  refine hdom.mono' hmeas_div ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hu.1, show (1 : ℝ) - 1 = 0 by norm_num,
    Real.rpow_zero, mul_one, Real.rpow_sub_one hu.1.ne', div_eq_mul_inv]
  calc |D u * R u - D 0 * R 0| * u⁻¹
      ≤ (C * u ^ a) * u⁻¹ := mul_le_mul_of_nonneg_right (hholder u hu) (inv_nonneg.mpr hu.1.le)
    _ ≤ (max C 0 * u ^ a) * u⁻¹ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hu.1.le _))
        (inv_nonneg.mpr hu.1.le)
    _ = max C 0 * (u ^ a * u⁻¹) := by ring

/-- Under Dini integrability of `(D u * R u - D 0 * R 0) / u` on `(0, 1)`, the integrand of
`pushedCriterionIntegral D R` is integrable on `(0, 1)`. -/
theorem integrableOn_pushedCriterion_integrand
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1)) :
    IntegrableOn (fun u ↦ ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2) (Ioo (0 : ℝ) 1) := by
  refine hint.norm.mono' (hint.aestronglyMeasurable.mul (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have h1u_sq : (1 - u) ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1 - u))]
  exact mul_le_of_le_one_right (abs_nonneg _) h1u_sq

private lemma rpow_two_sub_mul_one_sub_rpow_bounds
    {β u : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 ≤ u ^ (2 - β) * (1 - u) ^ β ∧ u ^ (2 - β) * (1 - u) ^ β ≤ 1 := by
  have hu_le : u ^ (2 - β) ≤ 1 := Real.rpow_le_one hu.1.le hu.2.le (by linarith [hβ.2])
  have h1u_le : (1 - u) ^ β ≤ 1 :=
    Real.rpow_le_one (sub_pos.mpr hu.2).le (by linarith [hu.1]) hβ.1.le
  exact ⟨mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg (sub_pos.mpr hu.2).le _),
    (mul_le_mul hu_le h1u_le (Real.rpow_nonneg (sub_pos.mpr hu.2).le _) zero_le_one).trans
      (by norm_num)⟩

private lemma integrableOn_perCapita_remainder
    {D R : ℝ → ℝ} {β : ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hβ : β ∈ Ioo (0 : ℝ) 2) :
    IntegrableOn (fun u ↦ ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β))
      (Ioo (0 : ℝ) 1) := by
  refine hint.norm.mono' (hint.aestronglyMeasurable.mul
    (by fun_prop : Measurable fun u : ℝ ↦ u ^ (2 - β) * (1 - u) ^ β).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨h0, h1⟩ := rpow_two_sub_mul_one_sub_rpow_bounds hβ hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
  exact mul_le_of_le_one_right (abs_nonneg _) h1

private lemma perCapita_integrand_split {D R : ℝ → ℝ} {β u : ℝ} (hu : 0 < u) :
    D u * (u * R u) * u ^ (-β) * (1 - u) ^ β =
      D 0 * R 0 * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)) +
        ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β) := by
  have hu1 : u * u ^ (-β) = u ^ ((2 - β) - 1) := rpow_one_sub_mul_u hu
  have hu2 : u ^ (2 - β) = u * u ^ ((2 - β) - 1) := by
    calc u ^ (2 - β) = u ^ (((2 - β) - 1) + 1) := by congr 1; ring
      _ = u ^ ((2 - β) - 1) * u := Real.rpow_add_one hu.ne' ((2 - β) - 1)
      _ = u * u ^ ((2 - β) - 1) := mul_comm _ _
  have h1u : (1 - u) ^ ((1 + β) - 1) = (1 - u) ^ β := by congr 1; ring
  rw [hu2, h1u, ← hu1]
  field_simp [hu.ne']
  ring

/-- Dini integrability of `(D u * R u - D 0 * R 0) / u` on `(0, 1)` implies integrability of the
Beta numerator `D u * (u * R u) * u ^ (-β) * (1 - u) ^ β` on `(0, 1)` for every `β ∈ (0, 2)`. -/
theorem integrableOn_mul_rpow_of_dini
    {D R : ℝ → ℝ} {β : ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hβ : β ∈ Ioo (0 : ℝ) 2) :
    IntegrableOn (fun u ↦ D u * (u * R u) * u ^ (-β) * (1 - u) ^ β) (Ioo (0 : ℝ) 1) := by
  have hmain : IntegrableOn
      (fun u : ℝ ↦ D 0 * R 0 * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))) (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul _
  exact (hmain.add (integrableOn_perCapita_remainder hint hβ)).congr_fun
    (fun u hu ↦ (perCapita_integrand_split hu.1).symm) measurableSet_Ioo

/-- Exact decomposition of the numerator integral `N(β)` for `f(u) = u * R(u)` and `β ∈ (0, 2)`
into the leading-edge Beta pole `D(0) * R(0) * B(2 - β, 1 + β)` plus the regular remainder
integral. -/
theorem integral_mul_perCapita_eq_beta_add
    {D R : ℝ → ℝ} {β : ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hβ : β ∈ Ioo (0 : ℝ) 2) :
    ∫ u in Ioo (0 : ℝ) 1, D u * (u * R u) * u ^ (-β) * (1 - u) ^ β =
      D 0 * R 0 * ProbabilityTheory.beta (2 - β) (1 + β) +
        ∫ u in Ioo (0 : ℝ) 1,
          ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β) := by
  have hmain : IntegrableOn
      (fun u : ℝ ↦ D 0 * R 0 * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1))) (Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
      ⟨by linarith [hβ.2], by linarith [hβ.1]⟩).const_mul _
  have hcongr : (∫ u in Ioo (0 : ℝ) 1, D u * (u * R u) * u ^ (-β) * (1 - u) ^ β) =
      ∫ u in Ioo (0 : ℝ) 1,
        (D 0 * R 0 * (u ^ ((2 - β) - 1) * (1 - u) ^ ((1 + β) - 1)) +
          ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ perCapita_integrand_split hu.1
  rw [hcongr, integral_add hmain (integrableOn_perCapita_remainder hint hβ), integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith [hβ.1])]

/-- By Lebesgue dominated convergence, under Dini integrability of `(D u * R u - D 0 * R 0) / u` on
`(0, 1)`, the per-capita remainder integral converges to `pushedCriterionIntegral D R` as
`β → 2⁻`. -/
theorem tendsto_perCapita_remainder_integral
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun β : ℝ ↦ ∫ u in Ioo (0 : ℝ) 1,
      ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β))
      (𝓝[<] 2) (𝓝 (pushedCriterionIntegral D R)) := by
  rw [pushedCriterionIntegral_apply]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun u ↦ ‖(D u * R u - D 0 * R 0) / u‖) ?_ ?_ hint.norm ?_
  · exact Eventually.of_forall fun β ↦ hint.aestronglyMeasurable.mul
      (by fun_prop : Measurable fun u : ℝ ↦ u ^ (2 - β) * (1 - u) ^ β).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    obtain ⟨h0, h1⟩ := rpow_two_sub_mul_one_sub_rpow_bounds hβ hu
    rw [norm_mul, Real.norm_of_nonneg h0]
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hc : ContinuousAt (fun β : ℝ ↦
        ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β)) 2 :=
      continuousAt_const.mul
        (((Real.continuous_const_rpow hu.1.ne').comp (continuous_const.sub continuous_id)).mul
          (Real.continuous_const_rpow (sub_pos.mpr hu.2).ne')).continuousAt
    have ht := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 2))
    rwa [sub_self, Real.rpow_zero, one_mul, Real.rpow_two] at ht

/-- Asymptotic pole subtraction for the numerator `N(β)` as `β → 2⁻`:
`N(β) - D(0) * R(0) / (2 - β) → -3 * D(0) * R(0) / 2 + pushedCriterionIntegral D R`. -/
theorem tendsto_numerator_sub_pole
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1)) :
    Tendsto (fun β : ℝ ↦
      (∫ u in Ioo (0 : ℝ) 1, D u * (u * R u) * u ^ (-β) * (1 - u) ^ β) - D 0 * R 0 / (2 - β))
      (𝓝[<] 2) (𝓝 (-3 * (D 0 * R 0) / 2 + pushedCriterionIntegral D R)) := by
  have h1 := (tendsto_beta_two_sub_one_add_sub_inv.const_mul (D 0 * R 0)).add
    (tendsto_perCapita_remainder_integral hint)
  have heq_lim : D 0 * R 0 * (-3 / 2) + pushedCriterionIntegral D R =
      -3 * (D 0 * R 0) / 2 + pushedCriterionIntegral D R := by ring
  rw [heq_lim] at h1
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
  rw [integral_mul_perCapita_eq_beta_add hint hβ, div_eq_mul_inv]
  ring

/-- Exact left-derivative of `extendedBetaFunctional D R` at `β = 2` under Dini integrability of
`(D u * R u - D 0 * R 0) / u`:
`F'(2⁻) = (2 / 3) * (1 / 2 * (D 0 * R 0) - 3 * pushedCriterionIntegral D R)`. -/
theorem hasDerivWithinAt_extendedBetaFunctional
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1)) :
    HasDerivWithinAt (extendedBetaFunctional D R)
      ((2 / 3) * (1 / 2 * (D 0 * R 0) - 3 * pushedCriterionIntegral D R)) (Iio 2) 2 := by
  let g_num : ℝ → ℝ := fun β ↦ Real.Gamma (3 - β) * Real.Gamma (1 + β) / 2
  let g_den : ℝ → ℝ := fun β ↦ Real.Gamma (3 - β) * Real.Gamma (2 + β) / 6
  let I : ℝ → ℝ := fun β ↦
    ∫ u in Ioo (0 : ℝ) 1, ((D u * R u - D 0 * R 0) / u) * (u ^ (2 - β) * (1 - u) ^ β)
  let H : ℝ → ℝ := fun β ↦ β * (D 0 * R 0 * g_num β + (2 - β) * I β) / g_den β
  have hg_num2 : g_num 2 = 1 := by
    dsimp [g_num]
    rw [show (3 : ℝ) - 2 = 1 by norm_num, show (1 : ℝ) + 2 = 3 by norm_num,
      Real.Gamma_one, Gamma_three_eq]
    norm_num
  have hg_den2 : g_den 2 = 1 := by
    dsimp [g_den]
    rw [show (3 : ℝ) - 2 = 1 by norm_num, show (2 : ℝ) + 2 = 4 by norm_num,
      Real.Gamma_one, Gamma_four_eq]
    norm_num
  have hrem_deriv : HasDerivWithinAt (fun β ↦ (2 - β) * I β)
      (-pushedCriterionIntegral D R) (Iio 2) 2 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (2 : ℝ))]
    refine (tendsto_perCapita_remainder_integral hint).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with β (hβ : β < 2)
    have hsub : β - 2 ≠ 0 := sub_ne_zero.mpr hβ.ne
    rw [slope_def_field, sub_self, zero_mul, sub_zero]
    dsimp only [I]
    field_simp [hsub]
    ring
  have hnum_deriv : HasDerivWithinAt (fun β ↦ β * (D 0 * R 0 * g_num β + (2 - β) * I β))
      (1 * (D 0 * R 0 * g_num 2 + (2 - 2) * I 2) +
        2 * (D 0 * R 0 * (3 / 2) + (-pushedCriterionIntegral D R))) (Iio 2) 2 :=
    (hasDerivWithinAt_id (2 : ℝ) (Iio 2)).mul
      ((hasDerivAt_Gamma_three_sub_mul_Gamma_one_add_div_two.hasDerivWithinAt.const_mul
        (D 0 * R 0)).add hrem_deriv)
  have hH_deriv : HasDerivWithinAt H
      ((2 / 3) * (1 / 2 * (D 0 * R 0) - 3 * pushedCriterionIntegral D R)) (Iio 2) 2 := by
    have hg_den2_ne : Real.Gamma (3 - 2) * Real.Gamma (2 + 2) / 6 ≠ 0 := by
      change g_den 2 ≠ 0; rw [hg_den2]; exact one_ne_zero
    refine (hnum_deriv.div
      hasDerivAt_Gamma_three_sub_mul_Gamma_two_add_div_six.hasDerivWithinAt
      hg_den2_ne).congr_deriv ?_
    change ((1 * (D 0 * R 0 * g_num 2 + (2 - 2) * I 2) +
        2 * (D 0 * R 0 * (3 / 2) + (-pushedCriterionIntegral D R))) * g_den 2 -
        2 * (D 0 * R 0 * g_num 2 + (2 - 2) * I 2) * (11 / 6)) / (g_den 2) ^ 2 = _
    rw [hg_num2, hg_den2]
    ring
  have hH_two : extendedBetaFunctional D R 2 = H 2 := by
    rw [extendedBetaFunctional_two]; dsimp only [H]; rw [hg_num2, hg_den2]; ring
  refine hH_deriv.congr_of_eventuallyEq ?_ hH_two
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
  have hsub : 2 - β ≠ 0 := sub_ne_zero.mpr hβ.2.ne.symm
  have hbeta_den : ProbabilityTheory.beta (2 - β) (2 + β) = g_den β / (2 - β) := by
    rw [eq_div_iff hsub, mul_comm]; exact mul_beta_two_sub_two_add hβ.2.ne
  have hbeta_num : ProbabilityTheory.beta (2 - β) (1 + β) = g_num β / (2 - β) := by
    rw [eq_div_iff hsub, mul_comm]; exact mul_beta_two_sub_one_add hβ.2.ne
  have hg_den_ne : g_den β ≠ 0 := by
    have hb_pos : 0 < ProbabilityTheory.beta (2 - β) (2 + β) :=
      ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ.1])
    have hm := mul_beta_two_sub_two_add hβ.2.ne
    change (2 - β) * ProbabilityTheory.beta (2 - β) (2 + β) = g_den β at hm
    rw [← hm]
    exact mul_ne_zero hsub hb_pos.ne'
  rw [extendedBetaFunctional_of_ne_two D R hβ.2.ne, betaVariationalFunctional_apply,
    integral_mul_perCapita_eq_beta_add hint hβ]
  change β * (D 0 * R 0 * ProbabilityTheory.beta (2 - β) (1 + β) + I β) /
      ProbabilityTheory.beta (2 - β) (2 + β) =
    β * (D 0 * R 0 * g_num β + (2 - β) * I β) / g_den β
  rw [hbeta_num, hbeta_den]
  field_simp [hsub, hg_den_ne]

/-- Equivalence between negativity of the left-derivative `F'(2⁻) < 0` and the explicit integral
criterion `1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R`. -/
theorem pushed_leftDeriv_neg_iff (D R : ℝ → ℝ) :
    (2 / 3 : ℝ) * (1 / 2 * (D 0 * R 0) - 3 * pushedCriterionIntegral D R) < 0 ↔
      1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R := by
  constructor <;> intro h <;> linarith

/-- Whenever `(D u * R u - D 0 * R 0) / u` is integrable on `(0, 1)` and
`1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R`, there exists an interior parameter
`β ∈ (0, 2)` at which `betaVariationalFunctional D (fun u ↦ u * R u) β` strictly exceeds the
leading-edge value `2 * (D 0 * R 0)`. -/
theorem exists_lt_betaVariationalFunctional_of_pushedCriterion
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hcrit : 1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R) :
    ∃ β ∈ Ioo (0 : ℝ) 2,
      2 * (D 0 * R 0) < betaVariationalFunctional D (fun u ↦ u * R u) β := by
  obtain ⟨β, hβ, hlt⟩ := exists_mem_Ioo_lt_of_hasDerivWithinAt_neg
    (hasDerivWithinAt_extendedBetaFunctional hint)
    ((pushed_leftDeriv_neg_iff D R).mpr hcrit)
  rw [extendedBetaFunctional_two, extendedBetaFunctional_of_ne_two D R hβ.2.ne, mul_assoc] at hlt
  exact ⟨β, hβ, hlt⟩

/-- Under Dini integrability, the explicit integral criterion, and boundedness above of `F` on
`[0, 2)`, the supremum `sSup (F '' [0, 2))` strictly exceeds `2 * (D 0 * R 0)`. -/
theorem two_mul_lt_sSup_of_pushedCriterion
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hcrit : 1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R)
    (hbdd : BddAbove (betaVariationalFunctional D (fun u ↦ u * R u) '' Ico (0 : ℝ) 2)) :
    2 * (D 0 * R 0) < sSup (betaVariationalFunctional D (fun u ↦ u * R u) '' Ico (0 : ℝ) 2) := by
  obtain ⟨β, hβ, hlt⟩ := exists_lt_betaVariationalFunctional_of_pushedCriterion hint hcrit
  exact hlt.trans_le (le_csSup hbdd ⟨β, ⟨hβ.1.le, hβ.2⟩, rfl⟩)

/-- When `extendedBetaFunctional D R` is concave on `[0, 2]` and `(D u * R u - D 0 * R 0) / u` is
integrable on `(0, 1)`, the criterion `1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R` is both
necessary and sufficient for `betaVariationalFunctional` to exceed `2 * (D 0 * R 0)` on `[0, 2)`. -/
theorem exists_lt_betaVariationalFunctional_iff_pushedCriterion_of_concaveOn
    {D R : ℝ → ℝ}
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hconc : ConcaveOn ℝ (Icc (0 : ℝ) 2) (extendedBetaFunctional D R)) :
    (∃ β ∈ Ico (0 : ℝ) 2,
      2 * (D 0 * R 0) < betaVariationalFunctional D (fun u ↦ u * R u) β) ↔
      1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R := by
  rw [← pushed_leftDeriv_neg_iff D R,
    ← exists_mem_Ico_lt_iff_neg_of_concaveOn hconc (hasDerivWithinAt_extendedBetaFunctional hint)]
  refine exists_congr fun β ↦ and_congr_right fun hβ ↦ ?_
  rw [extendedBetaFunctional_two, extendedBetaFunctional_of_ne_two D R hβ.2.ne, mul_assoc]

/-- Sufficient criterion for nonlinear ("pushed") wave speed selection `linearMarginalSpeed < c`
from the variational supremum bound `sup_{β ∈ [0, 2)} F(β) ≤ 1 / 2 * c ^ 2`. -/
private theorem linearMarginalSpeed_lt_of_pushedCriterion
    {c : ℝ} {D R : ℝ → ℝ}
    (hc : 0 ≤ c)
    (hDR0 : 0 ≤ D 0 * R 0)
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hcrit : 1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R)
    (hbdd : BddAbove (betaVariationalFunctional D (fun u ↦ u * R u) '' Ico (0 : ℝ) 2))
    (hsSup : sSup (betaVariationalFunctional D (fun u ↦ u * R u) '' Ico (0 : ℝ) 2) ≤
      1 / 2 * c ^ 2) :
    linearMarginalSpeed (D 0) (R 0) < c := by
  have hlt : 2 * (D 0 * R 0) < 1 / 2 * c ^ 2 :=
    (two_mul_lt_sSup_of_pushedCriterion hint hcrit hbdd).trans_le hsSup
  rw [linearMarginalSpeed_apply]
  have hsq : (2 * Real.sqrt (D 0 * R 0)) ^ 2 < c ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hDR0]; linarith
  by_contra hge
  push Not at hge
  exact not_le_of_gt hsq (pow_le_pow_left₀ hc hge 2)

private lemma tendsto_flux_sq_zero_of_bound
    {D v : ℝ → ℝ} {M_p β : ℝ}
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u)))
    (hβ : β ∈ Ioo (0 : ℝ) 2) :
    Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun u ↦ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2) (𝓝[<] 1) (𝓝 0) := by
  have hdom : ∀ u ∈ Ioo (0 : ℝ) 1,
      0 ≤ 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2 ∧
        1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2 ≤
          1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β)) := by
    intro u hu
    have hu0 : 0 < u := hu.1
    have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
    have hφ_pos : 0 < powerRatioTest β u := powerRatioTest_pos β hu
    have hsq : (D u) ^ 2 * (v u) ^ 2 ≤ (M_p * (u * (1 - u))) ^ 2 := by
      calc (D u) ^ 2 * (v u) ^ 2 = |D u * v u| ^ 2 := by rw [sq_abs]; ring
        _ ≤ (M_p * (u * (1 - u))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hp_bound u hu) 2
    have hu_r : u ^ (-β) * u ^ (2 : ℕ) = |u| ^ (2 - β) := by
      rw [abs_of_pos hu0, ← Real.rpow_natCast u 2, ← Real.rpow_add hu0]; congr 1; push_cast; ring
    have h1u_r : (1 - u) ^ β * (1 - u) ^ (2 : ℕ) = |1 - u| ^ (2 + β) := by
      rw [abs_of_pos hu1, ← Real.rpow_natCast (1 - u) 2, ← Real.rpow_add hu1]
      congr 1; push_cast; ring
    refine ⟨by positivity, ?_⟩
    calc 1 / 2 * powerRatioTest β u * (D u) ^ 2 * (v u) ^ 2
        = 1 / 2 * powerRatioTest β u * ((D u) ^ 2 * (v u) ^ 2) := by ring
      _ ≤ 1 / 2 * powerRatioTest β u * (M_p * (u * (1 - u))) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 1 / 2 * M_p ^ 2 * ((u ^ (-β) * u ^ (2 : ℕ)) * ((1 - u) ^ β * (1 - u) ^ (2 : ℕ))) := by
          rw [powerRatioTest_eq_mul_rpow β hu]; ring
      _ = 1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β)) := by rw [hu_r, h1u_r]
  have hcont : Continuous (fun u : ℝ ↦
      1 / 2 * M_p ^ 2 * (|u| ^ (2 - β) * |1 - u| ^ (2 + β))) :=
    continuous_const.mul
      ((continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith [hβ.2])).mul
        ((continuous_const.sub continuous_id).abs.rpow_const fun _ ↦ Or.inr (by linarith [hβ.1])))
  refine ⟨?_, ?_⟩
  · have ht0 := hcont.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
    rw [abs_zero, Real.zero_rpow (by linarith [hβ.2]), zero_mul, mul_zero] at ht0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ (hdom u hu).1)
      (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun u hu ↦ (hdom u hu).2)
  · have ht1 := hcont.continuousWithinAt (s := Iio 1) (x := 1) |>.tendsto
    rw [sub_self, abs_zero, Real.zero_rpow (by linarith [hβ.1]), mul_zero, mul_zero] at ht1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht1
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hdom u hu).1)
      (Filter.Eventually.mono (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ (hdom u hu).2)

/-- Self-contained phase-plane nonlinear wave speed selection theorem: for any travelling wave
`IsScalarPhasePlaneODE c D (fun u ↦ u * R u) v` with `0 ≤ c`, `0 ≤ D 0 * R 0`, Dini-integrable
`(D u * R u - D 0 * R 0) / u`, endpoint flux bound `|D u * v u| ≤ M_p * (u * (1 - u))`, and
`1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R`, the wave speed strictly exceeds the linear
marginal stability prediction (`linearMarginalSpeed (D 0) (R 0) < c`). -/
theorem linearMarginalSpeed_lt_of_pushedCriterion_flux_bound
    {c M_p : ℝ} {D R v : ℝ → ℝ}
    (hode : IsScalarPhasePlaneODE c D (fun u ↦ u * R u) v)
    (hc : 0 ≤ c)
    (hDR0 : 0 ≤ D 0 * R 0)
    (hint : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1))
    (hcrit : 1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R)
    (hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ M_p * (u * (1 - u))) :
    linearMarginalSpeed (D 0) (R 0) < c :=
  linearMarginalSpeed_lt_of_pushedCriterion hc hDR0 hint hcrit
    (bddAbove_betaVariationalFunctional hode
      (fun _ hβ ↦ integrableOn_mul_rpow_of_dini hint hβ)
      (fun _ hβ ↦ (tendsto_flux_sq_zero_of_bound hp_bound hβ).1)
      (fun _ hβ ↦ (tendsto_flux_sq_zero_of_bound hp_bound hβ).2))
    (sSup_betaVariationalFunctional_le_half_sq_speed hode
      (fun _ hβ ↦ integrableOn_mul_rpow_of_dini hint hβ)
      (fun _ hβ ↦ (tendsto_flux_sq_zero_of_bound hp_bound hβ).1)
      (fun _ hβ ↦ (tendsto_flux_sq_zero_of_bound hp_bound hβ).2))

end ExplicitIntegralCriterion

/-! ### 6. Stokes–Rogers–James benchmark and joint pushed-wave PDE witness -/

section Benchmarks

/-- For the Stokes–Rogers–James model `D(u) = u + δ`, `R(u) = 1 - u`, the Dini quotient
`((u + δ) * (1 - u) - δ) / u` equals `1 - u - δ` on `(0, 1)` and is integrable on `(0, 1)`. -/
theorem integrableOn_stokesRogersJames_dini (δ : ℝ) :
    IntegrableOn (fun u ↦ ((u + δ) * (1 - u) - (0 + δ) * (1 - 0)) / u) (Ioo (0 : ℝ) 1) := by
  have hlin : IntegrableOn (fun u : ℝ ↦ 1 - u - δ) (Ioo (0 : ℝ) 1) :=
    ((continuous_const.sub continuous_id).sub continuous_const).continuousOn.integrableOn_Icc
      |>.mono_set Ioo_subset_Icc_self
  refine hlin.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
  field_simp [hu.1.ne']
  ring

/-- Exact evaluation `pushedCriterionIntegral (fun u ↦ u + δ) (fun u ↦ 1 - u) = 1 / 4 - δ / 3`
for the Stokes–Rogers–James density-dependent diffusion model. -/
theorem pushedCriterionIntegral_stokesRogersJames (δ : ℝ) :
    pushedCriterionIntegral (fun u ↦ u + δ) (fun u ↦ 1 - u) = 1 / 4 - δ / 3 := by
  rw [pushedCriterionIntegral_apply]
  have hcongr : (∫ u in Ioo (0 : ℝ) 1,
      (((u + δ) * (1 - u) - (0 + δ) * (1 - 0)) / u) * (1 - u) ^ 2) =
      ∫ u in Ioo (0 : ℝ) 1, ((1 - u) ^ 3 - δ * (1 - u) ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    field_simp [hu.1.ne']
    ring
  rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let P : ℝ → ℝ := fun u ↦ -(1 - u) ^ 4 / 4 + δ * (1 - u) ^ 3 / 3
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1, HasDerivAt P ((1 - u) ^ 3 - δ * (1 - u) ^ 2) u := fun u _ ↦ by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
    refine ((((hsub.pow 4).neg.div_const 4).add
      (((hsub.pow 3).const_mul δ).div_const 3)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have hint_iv : IntervalIntegrable (fun u : ℝ ↦ (1 - u) ^ 3 - δ * (1 - u) ^ 2) volume 0 1 :=
    (by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ 3 - δ * (1 - u) ^ 2).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
  dsimp [P]
  ring

/-- On `D(u) = u + δ`, `f(u) = u * (1 - u)`, the explicit pushed-wave integral criterion holds if
and only if `δ < 1 / 2`. -/
theorem pushedCriterion_stokesRogersJames_iff (δ : ℝ) :
    1 / 6 * ((0 + δ) * (1 - 0)) < pushedCriterionIntegral (fun u ↦ u + δ) (fun u ↦ 1 - u) ↔
      δ < 1 / 2 := by
  rw [pushedCriterionIntegral_stokesRogersJames]
  constructor <;> intro h <;> linarith

/-- Explicit evaluation of `betaVariationalFunctional` for `D(u) = u + δ` and `f(u) = u * (1 - u)`
on `β ∈ [0, 2)`: `F(β) = β * ((2 - β) / 4 + δ)`. -/
theorem betaVariationalFunctional_stokesRogersJames
    {δ β : ℝ} (hβ : β ∈ Ico (0 : ℝ) 2) :
    betaVariationalFunctional (fun u ↦ u + δ) (fun u ↦ u * (1 - u)) β =
      β * ((2 - β) / 4 + δ) := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · rw [betaVariationalFunctional_zero]; ring
  · rw [betaVariationalFunctional_apply]
    have hint1 : IntegrableOn
        (fun u : ℝ ↦ u ^ ((3 - β) - 1) * (1 - u) ^ ((2 + β) - 1)) (Ioo (0 : ℝ) 1) :=
      TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith [hβ.2], by linarith⟩
    have hint2 : IntegrableOn
        (fun u : ℝ ↦ δ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1))) (Ioo (0 : ℝ) 1) :=
      (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr
        ⟨by linarith [hβ.2], by linarith⟩).const_mul δ
    have hcongr : (∫ u in Ioo (0 : ℝ) 1,
        (u + δ) * (u * (1 - u)) * u ^ (-β) * (1 - u) ^ β) =
        ∫ u in Ioo (0 : ℝ) 1,
          (u ^ ((3 - β) - 1) * (1 - u) ^ ((2 + β) - 1) +
            δ * (u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1))) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hu_a : u * u ^ (-β) = u ^ ((2 - β) - 1) := rpow_one_sub_mul_u hu.1
      have hu_b : u * (u * u ^ (-β)) = u ^ ((3 - β) - 1) := by
        rw [hu_a]
        calc u * u ^ ((2 - β) - 1) = u ^ ((2 - β) - 1) * u := mul_comm _ _
          _ = u ^ (((2 - β) - 1) + 1) := (Real.rpow_add_one hu.1.ne' _).symm
          _ = u ^ ((3 - β) - 1) := by congr 1; ring
      have h1u_a : (1 - u) * (1 - u) ^ β = (1 - u) ^ ((2 + β) - 1) := by
        calc (1 - u) * (1 - u) ^ β = (1 - u) ^ β * (1 - u) := mul_comm _ _
          _ = (1 - u) ^ (β + 1) := (Real.rpow_add_one (sub_pos.mpr hu.2).ne' β).symm
          _ = (1 - u) ^ ((2 + β) - 1) := by congr 1; ring
      calc (u + δ) * (u * (1 - u)) * u ^ (-β) * (1 - u) ^ β
          = (u * (u * u ^ (-β))) * ((1 - u) * (1 - u) ^ β) +
              δ * ((u * u ^ (-β)) * ((1 - u) * (1 - u) ^ β)) := by ring
        _ = _ := by rw [hu_b, hu_a, h1u_a]
    have hb1 : ∫ u in Ioo (0 : ℝ) 1, u ^ ((3 - β) - 1) * (1 - u) ^ ((2 + β) - 1) =
        (2 - β) / 4 * ProbabilityTheory.beta (2 - β) (2 + β) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
        TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith)]
      have hstep := ProbabilityTheory.beta_add_one_left (a := 2 - β) (b := 2 + β)
        (by linarith [hβ.2]) (by linarith)
      rw [show (2 - β) + 1 = 3 - β by ring, show (2 - β) + (2 + β) = 4 by ring] at hstep
      exact hstep
    have hb2 : ∫ u in Ioo (0 : ℝ) 1, u ^ ((2 - β) - 1) * (1 - u) ^ ((2 + β) - 1) =
        ProbabilityTheory.beta (2 - β) (2 + β) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
      exact TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) (by linarith)
    have hbeta_ne : ProbabilityTheory.beta (2 - β) (2 + β) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith)).ne'
    rw [hcongr, integral_add hint1 hint2, integral_const_mul, hb1, hb2]
    field_simp [hbeta_ne]

/-- Concavity of `extendedBetaFunctional` on `[0, 2]` for the Stokes–Rogers–James model
`D(u) = u + δ`, `R(u) = 1 - u`. -/
theorem concaveOn_extendedBetaFunctional_stokesRogersJames (δ : ℝ) :
    ConcaveOn ℝ (Icc (0 : ℝ) 2) (extendedBetaFunctional (fun u ↦ u + δ) (fun u ↦ 1 - u)) := by
  let Q : ℝ → ℝ := fun β ↦ β * ((2 - β) / 4 + δ)
  have hQ_conc : ConcaveOn ℝ univ Q := by
    have hd1 : ∀ β : ℝ, HasDerivAt Q (-1 / 2 * β + (1 / 2 + δ)) β := fun β ↦ by
      refine (((hasDerivAt_id β).mul
        ((((hasDerivAt_id β).const_sub 2).div_const 4).add_const δ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      simp only [id_eq]; ring
    have hanti : Antitone (deriv Q) := fun x y hxy ↦ by
      rw [(hd1 x).deriv, (hd1 y).deriv]; linarith
    exact hanti.concaveOn_univ_of_deriv (fun β ↦ (hd1 β).differentiableAt)
  refine (hQ_conc.subset (subset_univ _) (convex_Icc 0 2)).congr fun β hβ ↦ ?_
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ_lt
  · rw [extendedBetaFunctional_two]; dsimp [Q]; ring
  · rw [extendedBetaFunctional_of_ne_two _ _ hβ_lt.ne,
      betaVariationalFunctional_stokesRogersJames ⟨hβ.1, hβ_lt⟩]

/-- On `D(u) = u + δ` and `f(u) = u * (1 - u)`, `betaVariationalFunctional` strictly exceeds the
leading-edge value `2 * δ` at some `β ∈ [0, 2)` if and only if `δ < 1 / 2`. -/
theorem exists_lt_betaVariationalFunctional_stokesRogersJames_iff (δ : ℝ) :
    (∃ β ∈ Ico (0 : ℝ) 2,
      2 * δ < betaVariationalFunctional (fun u ↦ u + δ) (fun u ↦ u * (1 - u)) β) ↔
      δ < 1 / 2 := by
  have heq := exists_lt_betaVariationalFunctional_iff_pushedCriterion_of_concaveOn
    (integrableOn_stokesRogersJames_dini δ)
    (concaveOn_extendedBetaFunctional_stokesRogersJames δ)
  rw [pushedCriterion_stokesRogersJames_iff δ] at heq
  simpa using heq

/-- Joint non-vacuity benchmark on the nonlinear pushed wave `D(u) = 1`,
`R(u) = (1 - u) * (1 / 2 + 2 * u)`, `c = 3 / 2`, `u₁(z) = (1 + exp z)⁻¹`, `v(u) = u * (1 - u)`,
verifying all hypotheses and conclusions of the explicit pushed-wave speed selection theorem on a
concrete solution of `IsScalarRDSolution`. -/
theorem pushedCriterion_scalarWave_benchmark :
    let D : ℝ → ℝ := fun _ ↦ 1
    let R : ℝ → ℝ := fun u ↦ (1 - u) * (1 / 2 + 2 * u)
    let c : ℝ := 3 / 2
    let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
    let v : ℝ → ℝ := fun u ↦ u * (1 - u)
    IsScalarRDSolution D (fun u ↦ u * R u) (fun x t ↦ u₁ (x - c * t)) ∧
      IsScalarTravellingWaveODE c D (fun u ↦ u * R u) u₁ (fun z ↦ v (u₁ z)) ∧
      IsScalarPhasePlaneODE c D (fun u ↦ u * R u) v ∧
      IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1) ∧
      pushedCriterionIntegral D R = 1 / 3 ∧
      1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R ∧
      HasDerivWithinAt (extendedBetaFunctional D R) (-1 / 2) (Iio 2) 2 ∧
      linearMarginalSpeed (D 0) (R 0) < c := by
  dsimp only
  let D : ℝ → ℝ := fun _ ↦ 1
  let R : ℝ → ℝ := fun u ↦ (1 - u) * (1 / 2 + 2 * u)
  let c : ℝ := 3 / 2
  let u₁ : ℝ → ℝ := fun z ↦ (1 + Real.exp z)⁻¹
  let v : ℝ → ℝ := fun u ↦ u * (1 - u)
  have hf_eq : (fun u : ℝ ↦ u * R u) = fun u ↦ u * (1 - u) * (1 / 2 + 2 * u) := by
    ext u; dsimp [R]; ring
  obtain ⟨hrd, htw, hpp, _, _, _⟩ := pushedScalarWave_benchmark
  rw [← hf_eq] at hrd htw hpp
  have hdini : IntegrableOn (fun u ↦ (D u * R u - D 0 * R 0) / u) (Ioo (0 : ℝ) 1) := by
    have hlin : IntegrableOn (fun u : ℝ ↦ 3 / 2 - 2 * u) (Ioo (0 : ℝ) 1) :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn.integrableOn_Icc
        |>.mono_set Ioo_subset_Icc_self
    refine hlin.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    dsimp [D, R]; field_simp [hu.1.ne']; ring
  have hpushed_eq : pushedCriterionIntegral D R = 1 / 3 := by
    rw [pushedCriterionIntegral_apply]
    have hcongr : (∫ u in Ioo (0 : ℝ) 1, ((D u * R u - D 0 * R 0) / u) * (1 - u) ^ 2) =
        ∫ u in Ioo (0 : ℝ) 1, (2 * (1 - u) ^ 3 - 1 / 2 * (1 - u) ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      dsimp [D, R]; field_simp [hu.1.ne']; ring
    rw [hcongr, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    let P : ℝ → ℝ := fun u ↦ -(1 - u) ^ 4 / 2 + (1 - u) ^ 3 / 6
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt P (2 * (1 - u) ^ 3 - 1 / 2 * (1 - u) ^ 2) u := fun u _ ↦ by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      refine ((((hsub.pow 4).neg.div_const 2).add
        ((hsub.pow 3).div_const 6)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      ring
    have hint_iv : IntervalIntegrable
        (fun u : ℝ ↦ 2 * (1 - u) ^ 3 - 1 / 2 * (1 - u) ^ 2) volume 0 1 :=
      (by fun_prop : Continuous fun u : ℝ ↦
        2 * (1 - u) ^ 3 - 1 / 2 * (1 - u) ^ 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_iv]
    dsimp [P]; ring
  have hcrit : 1 / 6 * (D 0 * R 0) < pushedCriterionIntegral D R := by
    rw [hpushed_eq]; dsimp [D, R]; norm_num
  have hderiv_ext : HasDerivWithinAt (extendedBetaFunctional D R) (-1 / 2) (Iio 2) 2 := by
    refine (hasDerivWithinAt_extendedBetaFunctional hdini).congr_deriv ?_
    rw [hpushed_eq]; dsimp [D, R]; ring
  have hp_bound : ∀ u ∈ Ioo (0 : ℝ) 1, |D u * v u| ≤ 1 * (u * (1 - u)) := fun u hu ↦ by
    dsimp [D, v]; rw [one_mul, abs_of_pos (mul_pos hu.1 (sub_pos.mpr hu.2))]
  have hc_lt : linearMarginalSpeed (D 0) (R 0) < c :=
    linearMarginalSpeed_lt_of_pushedCriterion_flux_bound hpp (by norm_num)
      (by dsimp [D, R]; norm_num) hdini hcrit hp_bound
  exact ⟨hrd, htw, hpp, hdini, hpushed_eq, hcrit, hderiv_ext, hc_lt⟩

end Benchmarks

end Papers.arxiv_2603_17601
