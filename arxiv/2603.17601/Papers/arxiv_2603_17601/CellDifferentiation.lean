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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2603_17601.TwoSpeciesWeakCoupling

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds

/-!
# Cell Invasion with Cell Differentiation: Weak-Coupling Variational Bound and Large-κ Asymptotics

Formalizes Subsection 4.2 (`main.tex`, lines 775–837) of
`arXiv:2603.17601v1` under standard Lean axioms.

## Main declarations

- `IsCellDifferentiationSolution`, `cellDifferentiation_steadyState_iff`,
  `differentiationReaction`, `isCellDifferentiationSolution_iff_multispecies`,
  `linearMarginalSpeed_differentiation`.
- `differentiationLeadingOrderProfile`, `eq_differentiationLeadingOrderProfile_of_ode`,
  `twoSpeciesBetaNumerator_differentiation`, `differentiationVariationalFormula`,
  `twoSpeciesBetaFunctional_differentiation`, `tendsto_differentiationVariationalFormula_two`,
  `two_mul_one_sub_lt_sSup_differentiationVariationalFormula`.
- `mul_adjoint_differentiation_powerRatioTest_eq`, `differentiation_residual_bounds`,
  `tendsto_differentiation_residual_atTop`, `tendsto_differentiationAdjointIntegral_div_atTop`,
  `cellDifferentiation_benchmark`.

## Source correspondence

- Governing PDE, reduction, boundary limits, and linear speed (lines 775–797): Section 1.
- `M(β)`, `G(β)`, `G(2) = 2(1 - λ)`, and pushed speed improvement (lines 798–823): Section 2.
- Adjoint integral, Laplace asymptotics, and `O(c λ)` residual bound (lines 824–836): Section 3.

## Formalization Notes

None (line 830's shorthand `~` omits the `κ`-independent factor `λ (1 - u₁)^(1 + β)`, proved
sharply in `tendsto_differentiationAdjointIntegral_div_atTop`; line 834 restores `λ` in `O(c λ)`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2603_17601

/-! ### 1. Landman–Trewenack cell differentiation PDE, steady states, and reduction -/

/-- Classical solution predicate on `x ∈ ℝ, t ≥ 0` for the Landman–Trewenack PDE
`∂_t c_pop = ∂_x² c_pop + c_pop * (1 - c_pop) - lam * c_pop * (1 - K * n_pop)` and
`∂_t n_pop = lam * c_pop * (1 - K * n_pop)`, with explicit differentiability guards. -/
def IsCellDifferentiationSolution (lam K : ℝ) (c_pop n_pop : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t : ℝ, 0 ≤ t →
    DifferentiableAt ℝ (fun s ↦ c_pop x s) t ∧ DifferentiableAt ℝ (fun y ↦ c_pop y t) x ∧
    DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x ∧
    DifferentiableAt ℝ (fun s ↦ n_pop x s) t ∧
    deriv (fun s ↦ c_pop x s) t = deriv (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x +
      c_pop x t * (1 - c_pop x t) - lam * c_pop x t * (1 - K * n_pop x t) ∧
    deriv (fun s ↦ n_pop x s) t = lam * c_pop x t * (1 - K * n_pop x t)

/-- Definitional unfolding of `IsCellDifferentiationSolution`. -/
theorem isCellDifferentiationSolution_def (lam K : ℝ) (c_pop n_pop : ℝ → ℝ → ℝ) :
    IsCellDifferentiationSolution lam K c_pop n_pop = ∀ x t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ (fun s ↦ c_pop x s) t ∧ DifferentiableAt ℝ (fun y ↦ c_pop y t) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ n_pop x s) t ∧
      deriv (fun s ↦ c_pop x s) t = deriv (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x +
        c_pop x t * (1 - c_pop x t) - lam * c_pop x t * (1 - K * n_pop x t) ∧
      deriv (fun s ↦ n_pop x s) t = lam * c_pop x t * (1 - K * n_pop x t) := by rfl

@[simp, grind =]
theorem isCellDifferentiationSolution_iff {lam K : ℝ} {c_pop n_pop : ℝ → ℝ → ℝ} :
    IsCellDifferentiationSolution lam K c_pop n_pop ↔ ∀ x t : ℝ, 0 ≤ t →
      DifferentiableAt ℝ (fun s ↦ c_pop x s) t ∧ DifferentiableAt ℝ (fun y ↦ c_pop y t) x ∧
      DifferentiableAt ℝ (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x ∧
      DifferentiableAt ℝ (fun s ↦ n_pop x s) t ∧
      deriv (fun s ↦ c_pop x s) t = deriv (fun y ↦ deriv (fun y' ↦ c_pop y' t) y) x +
        c_pop x t * (1 - c_pop x t) - lam * c_pop x t * (1 - K * n_pop x t) ∧
      deriv (fun s ↦ n_pop x s) t = lam * c_pop x t * (1 - K * n_pop x t) := by exact Iff.rfl

/-- Homogeneous steady-state classification for `lam ≠ 0` and `K ≠ 0`: both reaction rates vanish
iff `c_pop = 0` (covering `(0, n*)` for all `n*`) or `(c_pop, n_pop) = (1, 1 / K)`. -/
theorem cellDifferentiation_steadyState_iff {lam K c_pop n_pop : ℝ}
    (hlam : lam ≠ 0) (hK : K ≠ 0) :
    c_pop * (1 - c_pop) - lam * c_pop * (1 - K * n_pop) = 0 ∧
        lam * c_pop * (1 - K * n_pop) = 0 ↔ c_pop = 0 ∨ c_pop = 1 ∧ n_pop = 1 / K := by
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, ?_⟩
  · rcases mul_eq_zero.mp (by linarith : c_pop * (1 - c_pop) = 0) with rfl | hc1
    · exact Or.inl rfl
    · obtain rfl : c_pop = 1 := by linarith
      have hKn := (mul_eq_zero.mp h2).resolve_left (by simpa only [mul_one] using hlam)
      exact Or.inr ⟨rfl, (eq_div_iff hK).mpr (by linarith)⟩
  · rintro (rfl | ⟨rfl, rfl⟩)
    · simp
    · rw [one_div, mul_inv_cancel₀ hK]; norm_num

/-- When `K ≠ 0`, the constant state `(1, 1 / K)` solves `IsCellDifferentiationSolution lam K`. -/
theorem isCellDifferentiationSolution_const_carrying {lam K : ℝ} (hK : K ≠ 0) :
    IsCellDifferentiationSolution lam K (fun _ _ ↦ 1) (fun _ _ ↦ 1 / K) := by
  intro x t _; simp [differentiableAt_const, mul_inv_cancel₀ hK]

/-- Reduced motile reaction `f(ρ₁, ρ₂) = ρ₁ * (1 - ρ₁ - lam * ρ₂)` under `ρ₂ = 1 - K * n_pop`. -/
def differentiationReaction (lam ρ₁ ρ₂ : ℝ) : ℝ := ρ₁ * (1 - ρ₁ - lam * ρ₂)

/-- Definitional unfolding of `differentiationReaction`. -/
theorem differentiationReaction_def (lam ρ₁ ρ₂ : ℝ) :
    differentiationReaction lam ρ₁ ρ₂ = ρ₁ * (1 - ρ₁ - lam * ρ₂) := by rfl

@[simp, grind =]
theorem differentiationReaction_apply (lam ρ₁ ρ₂ : ℝ) :
    differentiationReaction lam ρ₁ ρ₂ = ρ₁ * (1 - ρ₁ - lam * ρ₂) := by rfl

/-- Reduction via `ρ₁ = c_pop`, `ρ₂ = 1 - K * n_pop` to `IsMultispeciesRDSolution`. -/
theorem IsCellDifferentiationSolution.isMultispeciesRDSolution {lam K : ℝ}
    {c_pop n_pop : ℝ → ℝ → ℝ} (hsol : IsCellDifferentiationSolution lam K c_pop n_pop) :
    IsMultispeciesRDSolution (fun _ _ ↦ 1) (differentiationReaction lam)
      (degradationReaction (lam * K)) c_pop (fun x t ↦ 1 - K * n_pop x t) := by
  intro x t ht
  obtain ⟨hc_t, hc_x, hc_xx, hn_t, hpde_c, hpde_n⟩ := hsol x t ht
  have hρ₂_d : HasDerivAt (fun s ↦ 1 - K * n_pop x s)
      (-(lam * K) * c_pop x t * (1 - K * n_pop x t)) t :=
    ((hn_t.hasDerivAt.const_mul K).const_sub 1).congr_deriv (by rw [hpde_n]; ring)
  refine ⟨hc_t, hc_x, by simpa only [one_mul] using hc_xx, hρ₂_d.differentiableAt, ?_, ?_⟩
  · simp only [one_mul, differentiationReaction_apply]; linarith
  · rw [hρ₂_d.deriv, degradationReaction_apply]

/-- Bidirectional PDE equivalence under `ρ₁ = c_pop`, `ρ₂ = 1 - K * n_pop` when `K ≠ 0`. -/
theorem isCellDifferentiationSolution_iff_multispecies {lam K : ℝ}
    {c_pop n_pop : ℝ → ℝ → ℝ} (hK : K ≠ 0) :
    IsCellDifferentiationSolution lam K c_pop n_pop ↔
      IsMultispeciesRDSolution (fun _ _ ↦ 1) (differentiationReaction lam)
        (degradationReaction (lam * K)) c_pop (fun x t ↦ 1 - K * n_pop x t) := by
  refine ⟨IsCellDifferentiationSolution.isMultispeciesRDSolution, fun hms x t ht ↦ ?_⟩
  obtain ⟨hc_t, hc_x, hc_xx, hρ₂_t, hp1, hp2⟩ := hms x t ht
  simp only [one_mul, differentiationReaction_apply, degradationReaction_apply] at hc_xx hp1 hp2
  have hn_eq : (fun s ↦ n_pop x s) = fun s ↦ K⁻¹ * (1 - (1 - K * n_pop x s)) := by
    ext s; field_simp [hK]; ring
  have hn_d : HasDerivAt (fun s ↦ n_pop x s) (lam * c_pop x t * (1 - K * n_pop x t)) t := by
    rw [hn_eq]; exact ((hρ₂_t.hasDerivAt.const_sub 1).const_mul K⁻¹).congr_deriv
      (by rw [hp2]; field_simp [hK])
  exact ⟨hc_t, hc_x, hc_xx, hn_d.differentiableAt, by linarith, hn_d.deriv⟩

/-- Asymptotic boundary equivalence under `ρ₁ = c_pop`, `ρ₂ = 1 - K * n_pop` when `K ≠ 0`. -/
theorem cellDifferentiation_boundary_iff {K t : ℝ} {c_pop n_pop : ℝ → ℝ → ℝ} (hK : K ≠ 0) :
    (Tendsto (fun x ↦ c_pop x t) atBot (𝓝 1) ∧ Tendsto (fun x ↦ n_pop x t) atBot (𝓝 (1 / K)) ∧
      Tendsto (fun x ↦ c_pop x t) atTop (𝓝 0) ∧ Tendsto (fun x ↦ n_pop x t) atTop (𝓝 0)) ↔
    (Tendsto (fun x ↦ c_pop x t) atBot (𝓝 1) ∧ Tendsto (fun x ↦ 1 - K * n_pop x t) atBot (𝓝 0) ∧
      Tendsto (fun x ↦ c_pop x t) atTop (𝓝 0) ∧
      Tendsto (fun x ↦ 1 - K * n_pop x t) atTop (𝓝 1)) := by
  have hn_eq : (fun x ↦ n_pop x t) = fun x ↦ 1 / K * (1 - (1 - K * n_pop x t)) := by
    ext x; field_simp [hK]; ring
  constructor
  · rintro ⟨hc1, hn1, hc2, hn2⟩; refine ⟨hc1, ?_, hc2, ?_⟩
    · simpa only [mul_one_div_cancel hK, sub_self] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hn1.const_mul K)
    · simpa only [mul_zero, sub_zero] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (hn2.const_mul K)
  · rintro ⟨hc1, hρ1, hc2, hρ2⟩; refine ⟨hc1, ?_, hc2, ?_⟩ <;> rw [hn_eq]
    · simpa only [sub_zero, mul_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ1).const_mul (1 / K)
    · simpa only [sub_self, mul_zero] using
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hρ2).const_mul (1 / K)

/-- Leading-edge growth derivative `∂₁ f(0, 1) = 1 - lam` for `differentiationReaction`. -/
theorem deriv_differentiationReaction_at_zero (lam : ℝ) :
    deriv (fun u₁ ↦ differentiationReaction lam u₁ 1) 0 = 1 - lam := by
  have hlin := ((hasDerivAt_id' (0 : ℝ)).const_sub 1).sub_const (lam * 1)
  exact ((((hasDerivAt_id' (0 : ℝ)).mul hlin).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)).deriv

/-- Linear marginal speed `c_L = 2 * √(1 - lam)` ahead of the front `(D = 1, u₂ = 1)`. -/
theorem linearMarginalSpeed_differentiation (lam : ℝ) :
    linearMarginalSpeed 1 (deriv (fun u₁ ↦ differentiationReaction lam u₁ 1) 0) =
      2 * Real.sqrt (1 - lam) := by
  rw [deriv_differentiationReaction_at_zero, linearMarginalSpeed_apply, one_mul]

/-! ### 2. Leading-order secondary profile `u₂`, Beta integral `M(β)`, and closed-form `G(β)` -/

private lemma hasDerivAt_one_sub (x : ℝ) : HasDerivAt (fun q : ℝ ↦ 1 - q) (-1) x :=
  (hasDerivAt_id' x).const_sub 1

private lemma rpow_kernel_eq {r s β u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β =
      u ^ ((r + 1 - β) - 1) * (1 - u) ^ ((s + 1 + β) - 1) := by
  rw [show u ^ r * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β =
      (u ^ r * u ^ (-β)) * ((1 - u) ^ s * (1 - u) ^ β) by ring,
    ← Real.rpow_add hu.1, ← Real.rpow_add (sub_pos.mpr hu.2),
    show r + -β = (r + 1 - β) - 1 by ring, show s + β = (s + 1 + β) - 1 by ring]

private lemma gamma_four_eq : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  norm_num [Nat.factorial]

/-- Leading-order secondary profile `u₂(u₁) = (1 - u₁) ^ (β * κ / c ^ 2)` at `D = 1`. -/
noncomputable def differentiationLeadingOrderProfile (κ c β u₁ : ℝ) : ℝ :=
  (1 - u₁) ^ (β * κ / c ^ 2)

/-- Definitional unfolding of `differentiationLeadingOrderProfile`. -/
theorem differentiationLeadingOrderProfile_def (κ c β u₁ : ℝ) :
    differentiationLeadingOrderProfile κ c β u₁ = (1 - u₁) ^ (β * κ / c ^ 2) := by rfl

@[simp, grind =]
theorem differentiationLeadingOrderProfile_apply (κ c β u₁ : ℝ) :
    differentiationLeadingOrderProfile κ c β u₁ = (1 - u₁) ^ (β * κ / c ^ 2) := by rfl

/-- Leading-edge boundary value `u₂(0) = 1` of `differentiationLeadingOrderProfile`. -/
theorem differentiationLeadingOrderProfile_zero (κ c β : ℝ) :
    differentiationLeadingOrderProfile κ c β 0 = 1 := by simp

/-- Back-edge vanishing limit `u₂(u₁) → 0` as `u₁ → 1⁻` whenever `0 < β * κ / c ^ 2`. -/
theorem tendsto_differentiationLeadingOrderProfile_one_zero {κ c β : ℝ}
    (hexp : 0 < β * κ / c ^ 2) :
    Tendsto (differentiationLeadingOrderProfile κ c β) (𝓝[<] 1) (𝓝 0) := by
  have hc_sub : Continuous fun u₁ : ℝ ↦ 1 - u₁ := continuous_const.sub continuous_id
  have hsub : Tendsto (fun u₁ : ℝ ↦ 1 - u₁) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self] using (hc_sub.tendsto 1).mono_left nhdsWithin_le_nhds
  have hlim := ((Real.continuous_rpow_const hexp.le).tendsto 0).comp hsub
  rw [Real.zero_rpow hexp.ne'] at hlim; exact hlim.congr fun _ ↦ rfl

/-- `differentiationLeadingOrderProfile` solves the leading-order secondary ODE on `(0, 1)`. -/
theorem hasDerivAt_differentiationLeadingOrderProfile_ode {κ c β u₁ : ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (differentiationLeadingOrderProfile κ c β)
      (-(κ / c) * (u₁ * differentiationLeadingOrderProfile κ c β u₁ /
        twoSpeciesOptimalSlope c (fun _ _ ↦ 1) (powerRatioTest β) (powerRatioTestNegDeriv β)
          (differentiationLeadingOrderProfile κ c β) u₁)) u₁ := by
  have hu1_ne : 1 - u₁ ≠ 0 := (sub_pos.mpr hu₁.2).ne'
  refine (((hasDerivAt_one_sub u₁).rpow_const (Or.inl hu1_ne)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  rw [leadingOrder_secondary_ode_powerRatioTest_eq hc hβ hu₁ one_ne_zero,
    differentiationLeadingOrderProfile_apply,
    show (1 - u₁) ^ (β * κ / c ^ 2) = (1 - u₁) ^ (β * κ / c ^ 2 - 1) * (1 - u₁) by
      rw [← Real.rpow_add_one hu1_ne, sub_add_cancel]]
  field_simp [hu1_ne]

/-- Uniqueness on `[0, 1)` of the leading-order secondary profile with `u₂ 0 = 1`. -/
theorem eq_differentiationLeadingOrderProfile_of_ode {κ c β : ℝ} {u₂ : ℝ → ℝ}
    (hc : c ≠ 0) (hβ : β ≠ 0) (hu₂_cont : ContinuousOn u₂ (Ico (0 : ℝ) 1)) (hu₂_zero : u₂ 0 = 1)
    (hu₂_ode : ∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q /
      twoSpeciesOptimalSlope c (fun _ _ ↦ 1) (powerRatioTest β) (powerRatioTestNegDeriv β)
        u₂ q)) q) :
    ∀ u₁ ∈ Ico (0 : ℝ) 1, u₂ u₁ = differentiationLeadingOrderProfile κ c β u₁ := by
  intro u₁ hu₁
  rcases eq_or_lt_of_le hu₁.1 with rfl | hu₁_pos
  · rw [hu₂_zero, differentiationLeadingOrderProfile_zero]
  · let p : ℝ := β * κ / c ^ 2
    let Φ : ℝ → ℝ := fun q ↦ (1 - q) ^ (-p)
    have hsub : Icc (0 : ℝ) u₁ ⊆ Ico (0 : ℝ) 1 := fun q hq ↦ ⟨hq.1, lt_of_le_of_lt hq.2 hu₁.2⟩
    have hΦ_cont : ContinuousOn Φ (Icc (0 : ℝ) u₁) := fun q hq ↦
      ((continuousAt_const.sub continuousAt_id).rpow_const
        (Or.inl (sub_pos.mpr (lt_of_le_of_lt hq.2 hu₁.2)).ne')).continuousWithinAt
    have hg_deriv : ∀ q ∈ Ioo (0 : ℝ) u₁, HasDerivAt (fun r ↦ u₂ r * Φ r) 0 q := fun q hq ↦ by
      have hq_Ioo : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, lt_trans hq.2 hu₁.2⟩
      have h1q_ne : 1 - q ≠ 0 := (sub_pos.mpr hq_Ioo.2).ne'
      have hΦ_d : HasDerivAt Φ (-1 * (-p) * (1 - q) ^ (-p - 1)) q :=
        (hasDerivAt_one_sub q).rpow_const (Or.inl h1q_ne)
      refine (((hu₂_ode q hq_Ioo |>.congr_deriv
        (leadingOrder_secondary_ode_powerRatioTest_eq hc hβ hq_Ioo one_ne_zero)).mul
          hΦ_d).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
      dsimp only [Φ, p]
      rw [show (1 - q) ^ (-(β * κ / c ^ 2)) = (1 - q) ^ (-(β * κ / c ^ 2) - 1) * (1 - q) by
        rw [← Real.rpow_add_one h1q_ne, sub_add_cancel]]
      field_simp [h1q_ne]; ring
    have hint_zero := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hu₁_pos.le
      ((hu₂_cont.mono hsub).mul hΦ_cont) (fun q hq ↦ (hg_deriv q hq).hasDerivWithinAt)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero, Pi.mul_apply] at hint_zero
    have hprod_eq : u₂ u₁ * Φ u₁ = 1 := by linarith [show u₂ 0 * Φ 0 = 1 by simp [Φ, hu₂_zero]]
    calc u₂ u₁ = (u₂ u₁ * Φ u₁) * (1 - u₁) ^ p := by
          dsimp only [Φ]; rw [mul_assoc, ← Real.rpow_add (sub_pos.mpr hu₁.2), neg_add_cancel,
            Real.rpow_zero, mul_one]
      _ = differentiationLeadingOrderProfile κ c β u₁ := by
          rw [hprod_eq, one_mul, differentiationLeadingOrderProfile_apply]

/-- Exact Euler Beta evaluation of `M(β)` on `β ∈ (0, 2)` when `0 ≤ κ` and `c ≠ 0`. -/
theorem twoSpeciesBetaNumerator_differentiation (lam : ℝ) {κ c β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    twoSpeciesBetaNumerator (fun _ _ ↦ 1) (differentiationReaction lam)
        (differentiationLeadingOrderProfile κ c β) β =
      ProbabilityTheory.beta (2 - β) (2 + β) -
        lam * ProbabilityTheory.beta (2 - β) (1 + β + β * κ / c ^ 2) := by
  have hb2 : 0 < 1 + β + β * κ / c ^ 2 :=
    by linarith [hβ.1, div_nonneg (mul_nonneg hβ.1.le hκ) (sq_pos_of_ne_zero hc).le]
  have hk_int {s : ℝ} (hs : 0 < s + 1 + β) :
      IntegrableOn (fun u : ℝ ↦ u ^ (1 : ℝ) * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β) (Ioo 0 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith [hβ.2], hs⟩).congr_fun
      (fun _ hu ↦ (rpow_kernel_eq hu).symm) measurableSet_Ioo
  have hk_val {s : ℝ} (hs : 0 < s + 1 + β) :
      (∫ u in Ioo (0 : ℝ) 1, u ^ (1 : ℝ) * (1 - u) ^ s * u ^ (-β) * (1 - u) ^ β) =
        ProbabilityTheory.beta (2 - β) (s + 1 + β) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun _ hu ↦ rpow_kernel_eq hu),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      TauCeti.integral_rpow_mul_one_sub_rpow (by linarith [hβ.2]) hs,
      show (1 : ℝ) + 1 - β = 2 - β by ring]
  have hcongr : (∫ u₁ in Ioo (0 : ℝ) 1, (1 : ℝ) * differentiationReaction lam u₁
      (differentiationLeadingOrderProfile κ c β u₁) * u₁ ^ (-β) * (1 - u₁) ^ β) =
      ∫ u₁ in Ioo (0 : ℝ) 1, (u₁ ^ (1 : ℝ) * (1 - u₁) ^ (1 : ℝ) * u₁ ^ (-β) * (1 - u₁) ^ β -
        lam * (u₁ ^ (1 : ℝ) * (1 - u₁) ^ (β * κ / c ^ 2) * u₁ ^ (-β) * (1 - u₁) ^ β)) :=
    setIntegral_congr_fun measurableSet_Ioo fun u₁ _ ↦ by
      rw [differentiationReaction_apply, differentiationLeadingOrderProfile_apply,
        Real.rpow_one, Real.rpow_one]; ring
  rw [twoSpeciesBetaNumerator_eq_integral_rpow, hcongr,
    integral_sub (hk_int (by linarith [hβ.1])) ((hk_int (by linarith)).const_mul lam),
    integral_const_mul, hk_val (by linarith [hβ.1]), hk_val (by linarith),
    show (1 : ℝ) + 1 + β = 2 + β by ring,
    show β * κ / c ^ 2 + 1 + β = 1 + β + β * κ / c ^ 2 by ring]

/-- Closed-form Gamma expression `G(β)` for the cell differentiation variational functional. -/
noncomputable def differentiationVariationalFormula (lam κ c β : ℝ) : ℝ :=
  β * (1 - 6 * lam * (Real.Gamma (1 + β + β * κ / c ^ 2) /
    (Real.Gamma (3 + β * κ / c ^ 2) * Real.Gamma (2 + β))))

/-- Definitional unfolding of `differentiationVariationalFormula`. -/
theorem differentiationVariationalFormula_def (lam κ c β : ℝ) :
    differentiationVariationalFormula lam κ c β =
      β * (1 - 6 * lam * (Real.Gamma (1 + β + β * κ / c ^ 2) /
        (Real.Gamma (3 + β * κ / c ^ 2) * Real.Gamma (2 + β)))) := by rfl

@[simp, grind =]
theorem differentiationVariationalFormula_apply (lam κ c β : ℝ) :
    differentiationVariationalFormula lam κ c β =
      β * (1 - 6 * lam * (Real.Gamma (1 + β + β * κ / c ^ 2) /
        (Real.Gamma (3 + β * κ / c ^ 2) * Real.Gamma (2 + β)))) := by rfl

/-- Equality on `β ∈ [0, 2)` (`0 ≤ κ`, `c ≠ 0`) between `twoSpeciesBetaFunctional` and `G(β)`. -/
theorem twoSpeciesBetaFunctional_differentiation (lam : ℝ) {κ c β : ℝ}
    (hβ : β ∈ Ico (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    twoSpeciesBetaFunctional (fun _ _ ↦ 1) (differentiationReaction lam)
        (differentiationLeadingOrderProfile κ c β) β =
      differentiationVariationalFormula lam κ c β := by
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ_pos
  · simp
  · have hp_nn : 0 ≤ β * κ / c ^ 2 := div_nonneg (mul_nonneg hβ.1 hκ) (sq_pos_of_ne_zero hc).le
    have hden_ne : ProbabilityTheory.beta (2 - β) (2 + β) ≠ 0 :=
      (ProbabilityTheory.beta_pos (by linarith [hβ.2]) (by linarith [hβ_pos])).ne'
    have hΓ_2sub : Real.Gamma (2 - β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ.2])).ne'
    have hΓ_2add : Real.Gamma (2 + β) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith [hβ_pos])).ne'
    have hΓ_3p : Real.Gamma (3 + β * κ / c ^ 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [hp_nn])).ne'
    have hratio : ProbabilityTheory.beta (2 - β) (1 + β + β * κ / c ^ 2) /
          ProbabilityTheory.beta (2 - β) (2 + β) =
        6 * (Real.Gamma (1 + β + β * κ / c ^ 2) /
          (Real.Gamma (3 + β * κ / c ^ 2) * Real.Gamma (2 + β))) := by
      rw [ProbabilityTheory.beta, ProbabilityTheory.beta,
        show (2 - β) + (1 + β + β * κ / c ^ 2) = 3 + β * κ / c ^ 2 by ring,
        show (2 - β) + (2 + β) = 4 by ring, gamma_four_eq]
      field_simp [hΓ_2sub, hΓ_2add, hΓ_3p]
    rw [twoSpeciesBetaFunctional_apply,
      twoSpeciesBetaNumerator_differentiation lam ⟨hβ_pos, hβ.2⟩ hκ hc,
      differentiationVariationalFormula_apply, mul_div_assoc, sub_div, div_self hden_ne,
      mul_div_assoc, hratio]; ring

/-- Leading-edge evaluation `differentiationVariationalFormula lam κ c 2 = 2 * (1 - lam)`. -/
theorem differentiationVariationalFormula_two (lam : ℝ) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    differentiationVariationalFormula lam κ c 2 = 2 * (1 - lam) := by
  have h3p : Real.Gamma (3 + 2 * κ / c ^ 2) ≠ 0 := (Real.Gamma_pos_of_pos
    (by linarith [div_nonneg (mul_nonneg zero_le_two hκ) (sq_pos_of_ne_zero hc).le])).ne'
  rw [differentiationVariationalFormula_apply,
    show (1 : ℝ) + 2 + 2 * κ / c ^ 2 = 3 + 2 * κ / c ^ 2 by ring,
    show (2 : ℝ) + 2 = 4 by ring, gamma_four_eq]; field_simp [h3p]

private lemma continuousAt_differentiationVariationalFormula (lam : ℝ) {κ c β : ℝ}
    (hβ : 0 ≤ β) (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    ContinuousAt (differentiationVariationalFormula lam κ c) β := by
  have hp_nn : 0 ≤ β * κ / c ^ 2 := div_nonneg (mul_nonneg hβ hκ) (sq_pos_of_ne_zero hc).le
  have hc_Γ {x : ℝ} (hx : 0 < x) : ContinuousAt Real.Gamma x :=
    (Real.differentiableAt_Gamma fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt
  have hc_num : ContinuousAt (fun r ↦ Real.Gamma (1 + r + r * κ / c ^ 2)) β :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun r ↦ 1 + r + r * κ / c ^ 2)
      (hc_Γ (by linarith)) (by fun_prop)
  have hc_d1 : ContinuousAt (fun r ↦ Real.Gamma (3 + r * κ / c ^ 2)) β :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun r ↦ 3 + r * κ / c ^ 2)
      (hc_Γ (by linarith)) (by fun_prop)
  have hc_d2 : ContinuousAt (fun r ↦ Real.Gamma (2 + r)) β :=
    ContinuousAt.comp (g := Real.Gamma) (f := fun r ↦ 2 + r) (hc_Γ (by linarith)) (by fun_prop)
  have hden_ne := mul_ne_zero (Real.Gamma_pos_of_pos (by linarith : 0 < 3 + β * κ / c ^ 2)).ne'
    (Real.Gamma_pos_of_pos (by linarith : 0 < 2 + β)).ne'
  exact continuousAt_id.mul (continuousAt_const.sub
    (continuousAt_const.mul (hc_num.div (hc_d1.mul hc_d2) hden_ne)))

private lemma bddAbove_differentiationVariationalFormula_Ioo (lam : ℝ) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    BddAbove (differentiationVariationalFormula lam κ c '' Ioo (0 : ℝ) 2) :=
  (isCompact_Icc.bddAbove_image (fun _ hβ ↦
    (continuousAt_differentiationVariationalFormula lam hβ.1 hκ hc).continuousWithinAt)).mono
    (image_mono Ioo_subset_Icc_self)

/-- Left-endpoint limit `G(β) → 2 * (1 - lam)` as `β → 2⁻` when `0 ≤ κ` and `c ≠ 0`. -/
theorem tendsto_differentiationVariationalFormula_two (lam : ℝ) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    Tendsto (differentiationVariationalFormula lam κ c) (𝓝[<] 2) (𝓝 (2 * (1 - lam))) := by
  simpa only [differentiationVariationalFormula_two lam hκ hc] using
    (continuousAt_differentiationVariationalFormula lam zero_le_two hκ hc).tendsto.mono_left
      nhdsWithin_le_nhds

/-- Recovery of the linear marginal bound `2 * (1 - lam) ≤ sup_{β ∈ (0, 2)} G(β)`. -/
theorem two_mul_one_sub_le_sSup_differentiationVariationalFormula (lam : ℝ) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    2 * (1 - lam) ≤ sSup (differentiationVariationalFormula lam κ c '' Ioo (0 : ℝ) 2) := by
  refine le_of_tendsto (tendsto_differentiationVariationalFormula_two lam hκ hc) ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_two : (0 : ℝ) < 2)] with β hβ
  exact le_csSup (bddAbove_differentiationVariationalFormula_Ioo lam hκ hc)
    (mem_image_of_mem _ hβ)

/-- From `sSup_{β ∈ (0, 2)} G(β) ≤ c ^ 2 / 2` one recovers `4 * (1 - lam) ≤ c ^ 2`. -/
theorem four_mul_one_sub_le_sq_of_sSup_differentiationVariationalFormula_le (lam : ℝ) {κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≠ 0)
    (hvp : sSup (differentiationVariationalFormula lam κ c '' Ioo (0 : ℝ) 2) ≤ c ^ 2 / 2) :
    4 * (1 - lam) ≤ c ^ 2 := by
  linarith [two_mul_one_sub_le_sSup_differentiationVariationalFormula lam hκ hc]

/-- Evaluation `differentiationVariationalFormula lam κ c 1 = 1 - 3 * lam / (2 + κ / c ^ 2)`
when `0 ≤ κ` and `c ≠ 0`. -/
theorem differentiationVariationalFormula_one (lam : ℝ) {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    differentiationVariationalFormula lam κ c 1 = 1 - 3 * lam / (2 + κ / c ^ 2) := by
  have h2p_pos : 0 < 2 + κ / c ^ 2 := by linarith [div_nonneg hκ (sq_pos_of_ne_zero hc).le]
  have hΓ_2p : Real.Gamma (2 + κ / c ^ 2) ≠ 0 := (Real.Gamma_pos_of_pos h2p_pos).ne'
  have hΓ_3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [differentiationVariationalFormula_apply, one_mul, one_mul,
    show (1 : ℝ) + 1 + κ / c ^ 2 = 2 + κ / c ^ 2 by ring,
    show (3 : ℝ) + κ / c ^ 2 = (2 + κ / c ^ 2) + 1 by ring,
    show (2 : ℝ) + 1 = 3 by ring, Real.Gamma_add_one h2p_pos.ne', hΓ_3]
  field_simp [h2p_pos.ne', hΓ_2p]; ring

/-- Algebraic threshold for `G(1) > G(2)` when `0 ≤ κ` and `c ≠ 0`. -/
theorem differentiationVariationalFormula_two_lt_one_iff {lam κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≠ 0) :
    differentiationVariationalFormula lam κ c 2 < differentiationVariationalFormula lam κ c 1 ↔
      2 - lam < (2 * lam - 1) * (κ / c ^ 2) := by
  have h2p_pos : 0 < 2 + κ / c ^ 2 := by linarith [div_nonneg hκ (sq_pos_of_ne_zero hc).le]
  rw [differentiationVariationalFormula_two lam hκ hc,
    differentiationVariationalFormula_one lam hκ hc]
  constructor <;> intro h
  · linarith [(div_lt_iff₀ h2p_pos).mp (by linarith : 3 * lam / (2 + κ / c ^ 2) < 2 * lam - 1)]
  · linarith [(div_lt_iff₀ h2p_pos).mpr (by linarith : 3 * lam < (2 * lam - 1) * (2 + κ / c ^ 2))]

/-- Strict pushed-wave improvement `2 * (1 - lam) < sup_{β ∈ (0, 2)} G(β)` whenever `0 ≤ κ`,
`c ≠ 0`, and `2 - lam < (2 * lam - 1) * (κ / c ^ 2)`. -/
theorem two_mul_one_sub_lt_sSup_differentiationVariationalFormula {lam κ c : ℝ}
    (hκ : 0 ≤ κ) (hc : c ≠ 0) (hpushed : 2 - lam < (2 * lam - 1) * (κ / c ^ 2)) :
    2 * (1 - lam) < sSup (differentiationVariationalFormula lam κ c '' Ioo (0 : ℝ) 2) := by
  rw [← differentiationVariationalFormula_two lam hκ hc]
  exact lt_of_lt_of_le ((differentiationVariationalFormula_two_lt_one_iff hκ hc).mpr hpushed)
    (le_csSup (bddAbove_differentiationVariationalFormula_Ioo lam hκ hc)
      (mem_image_of_mem _ ⟨zero_lt_one, one_lt_two⟩))

/-! ### 3. Large-`κ`, small-`λ` adjoint integral, `O(c λ)` bound, and Laplace asymptotics -/

/-- Secondary-variable derivative `∂₂ f(q, y) = -lam * q` of `differentiationReaction`. -/
theorem deriv_differentiationReaction_right (lam q y : ℝ) :
    deriv (differentiationReaction lam q) y = -lam * q := by
  have hd := (((hasDerivAt_id' y).const_mul lam).const_sub (1 - q)).const_mul q
  exact (hd.congr_deriv (by ring)).deriv

/-- Exact adjoint product identity for `(D = 1, f = differentiationReaction lam)` along any
velocity profile `v` with `u₂ 1 * ω 1 = 0`. -/
theorem mul_adjoint_differentiation_eq_integral
    {c κ lam u₁ : ℝ} {φ v u₂ ω : ℝ → ℝ} (hu₁ : u₁ ≤ 1)
    (hcont : ContinuousOn (fun q ↦ u₂ q * ω q) (Icc u₁ 1)) (hterm : u₂ 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt u₂ (-(κ / c) * (q * u₂ q / v q)) q ∧
      HasDerivAt ω (-lam * q * φ q + (κ / c) * (q * ω q / v q)) q)
    (hint : IntervalIntegrable (fun q ↦ q * φ q * u₂ q) volume u₁ 1) :
    ω u₁ * u₂ u₁ = lam * ∫ q in u₁..1, q * φ q * u₂ q := by
  have hint_eq (q : ℝ) : u₂ q * ((0 : ℝ → ℝ) q * (1 : ℝ) * (v q) ^ 2 - c * v q * φ q) *
      deriv (fun _ : ℝ ↦ (1 : ℝ)) (u₂ q) +
      u₂ q * deriv (fun y ↦ (1 : ℝ) * differentiationReaction lam q y) (u₂ q) * φ q =
      -lam * (q * φ q * u₂ q) := by
    simp only [deriv_const, mul_zero, zero_add, one_mul, deriv_differentiationReaction_right]
    ring
  rw [mul_comm, mul_adjoint_eq_neg_integral (D := fun _ _ ↦ 1) (f := differentiationReaction lam)
    (ϕ := 0) hu₁ hcont hterm (fun q hq ↦ ⟨(hodes q hq).1, (hodes q hq).2.congr_deriv (by
      simp only [deriv_const, mul_zero, zero_add, one_mul, deriv_differentiationReaction_right])⟩)
    ((hint.const_mul (-lam)).congr fun q _ ↦ (hint_eq q).symm),
    intervalIntegral.integral_congr fun q _ ↦ hint_eq q, intervalIntegral.integral_const_mul]
  ring

private lemma intervalIntegrable_differentiationAdjointKernel
    {κ c β u₁ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : c ≠ 0) (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun q ↦ q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) volume u₁ 1 := by
  have hb : 0 < 1 + β + κ * β / c ^ 2 :=
    by linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_ne_zero hc).le]
  simpa only [show (2 : ℝ) - β - 1 = 1 - β by ring,
    show 1 + β + κ * β / c ^ 2 - 1 = β + κ * β / c ^ 2 by ring] using
    TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (by linarith [hβ.2] : 0 < 2 - β) hb hu₁
      ⟨zero_le_one, le_rfl⟩

private lemma kernel_eq_mul_profile {κ c β q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    q * powerRatioTest β q * differentiationLeadingOrderProfile κ c β q =
      q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2) := by
  rw [powerRatioTest_eq_mul_rpow β hq, differentiationLeadingOrderProfile_apply,
    show q * (q ^ (-β) * (1 - q) ^ β) * (1 - q) ^ (β * κ / c ^ 2) =
      (q ^ (1 : ℝ) * q ^ (-β)) * ((1 - q) ^ β * (1 - q) ^ (β * κ / c ^ 2)) by
        rw [Real.rpow_one]; ring,
    ← Real.rpow_add hq.1, ← Real.rpow_add (sub_pos.mpr hq.2),
    show (1 : ℝ) + -β = 1 - β by ring, show β + β * κ / c ^ 2 = β + κ * β / c ^ 2 by ring]

/-- Specialization of the adjoint product integral to `φ = powerRatioTest β` and
`u₂ = differentiationLeadingOrderProfile κ c β` on `u₁ ∈ (0, 1)`. -/
theorem mul_adjoint_differentiation_powerRatioTest_eq {c κ lam β u₁ : ℝ} {v ω : ℝ → ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : c ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hcont : ContinuousOn (fun q ↦ differentiationLeadingOrderProfile κ c β q * ω q) (Icc u₁ 1))
    (hterm : differentiationLeadingOrderProfile κ c β 1 * ω 1 = 0)
    (hodes : ∀ q ∈ Ioo u₁ 1, HasDerivAt (differentiationLeadingOrderProfile κ c β)
        (-(κ / c) * (q * differentiationLeadingOrderProfile κ c β q / v q)) q ∧
      HasDerivAt ω (-lam * q * powerRatioTest β q + (κ / c) * (q * ω q / v q)) q) :
    ω u₁ * differentiationLeadingOrderProfile κ c β u₁ =
      lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2) := by
  have hint_ker := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.2.le).mp
    (intervalIntegrable_differentiationAdjointKernel hβ hκ hc ⟨hu₁.1.le, hu₁.2.le⟩)
  have hint_prod := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu₁.2.le).mpr
    (hint_ker.congr_fun (fun q hq ↦ (kernel_eq_mul_profile ⟨lt_trans hu₁.1 hq.1, hq.2⟩).symm)
      measurableSet_Ioo)
  rw [mul_adjoint_differentiation_eq_integral hu₁.2.le hcont hterm hodes hint_prod,
    intervalIntegral.integral_of_le hu₁.2.le, intervalIntegral.integral_of_le hu₁.2.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact congrArg (lam * ·) (setIntegral_congr_fun measurableSet_Ioo fun q hq ↦
    kernel_eq_mul_profile ⟨lt_trans hu₁.1 hq.1, hq.2⟩)

private lemma differentiationAdjointIntegral_nonneg {κ c β u₁ : ℝ} (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    0 ≤ ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2) := by
  rw [intervalIntegral.integral_of_le hu₁.2.le, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_nonneg measurableSet_Ioo fun q hq ↦ mul_nonneg
    (Real.rpow_nonneg (lt_trans hu₁.1 hq.1).le _) (Real.rpow_nonneg (sub_pos.mpr hq.2).le _)

private lemma kappa_div_linear_le {κ c m β : ℝ} (hβ : 0 < β) (hc : 0 < c) (hm : 0 ≤ m)
    (hp1 : 0 < 1 + β + κ * β / c ^ 2) :
    (κ * m / c) / (1 + β + κ * β / c ^ 2) ≤ c * m / β := by
  rw [div_le_div_iff₀ hp1 hβ,
    show (κ * m / c) * β = (c * m) * (κ * β / c ^ 2) by field_simp [hc.ne']]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hc.le hm)

private lemma mul_differentiationAdjointIntegral_le
    {κ c β u₁ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : c ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    u₁ * (∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) ≤
      (1 - u₁) ^ (1 + β + κ * β / c ^ 2) / (1 + β + κ * β / c ^ 2) := by
  let p : ℝ := β + κ * β / c ^ 2
  have hp : -1 < p :=
    by dsimp [p]; linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_ne_zero hc).le]
  have hnorm := TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left
    (f := fun q ↦ u₁ * (q ^ (1 - β) * (1 - q) ^ p)) (a := u₁) (b := 1) (K := 1) hp hu₁.2.le ?_
  · rw [intervalIntegral.integral_const_mul, one_mul, Real.norm_eq_abs] at hnorm
    exact (le_abs_self _).trans
      (hnorm.trans_eq (by dsimp [p]; rw [show p + 1 = 1 + β + κ * β / c ^ 2 by ring]))
  · refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun q hq ↦ ?_)
    have hq0 : 0 < q := lt_trans hu₁.1 hq.1
    have h1q_nn : 0 ≤ 1 - q := sub_nonneg.mpr hq.2
    have huq : u₁ * q ^ (1 - β) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hq.1.le (Real.rpow_pos_of_pos hq0 _).le).trans
        (by rw [← Real.rpow_one_add' hq0.le (by linarith [hβ.2]),
              show (1 : ℝ) + (1 - β) = 2 - β by ring]
            exact Real.rpow_le_one hq0.le hq.2 (by linarith [hβ.2]))
    rw [Real.norm_eq_abs, one_mul, abs_of_nonneg (mul_nonneg hu₁.1.le
      (mul_nonneg (Real.rpow_pos_of_pos hq0 _).le (Real.rpow_nonneg h1q_nn _))), ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right huq (Real.rpow_nonneg h1q_nn _)).trans_eq (one_mul _)

/-- Sharp nonnegativity, rational `(κ * lam / c) / (1 + β + κ * β / c ^ 2)` bound, and uniform
`c * lam / β` bound on `(κ / c) * (ω u₁ * u₁ * u₂ u₁)` across `β ∈ (0, 2)`, `u₁ ∈ (0, 1)`,
`0 ≤ κ`, `0 < c`, and `0 ≤ lam`. -/
theorem differentiation_residual_bounds {κ c lam β u₁ ω_val u₂_val : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : 0 < c) (hlam : 0 ≤ lam) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hprod : ω_val * u₂_val =
      lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) :
    0 ≤ (κ / c) * (ω_val * u₁ * u₂_val) ∧
    (κ / c) * (ω_val * u₁ * u₂_val) ≤ (κ * lam / c) / (1 + β + κ * β / c ^ 2) ∧
    (κ / c) * (ω_val * u₁ * u₂_val) ≤ c * lam / β := by
  have hp1 : 0 < 1 + β + κ * β / c ^ 2 :=
    by linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_pos hc).le]
  have h1u := div_le_div_of_nonneg_right
    (Real.rpow_le_one (sub_pos.mpr hu₁.2).le (by linarith [hu₁.1]) hp1.le) hp1.le
  have hdiv : (κ / c) * (ω_val * u₁ * u₂_val) ≤ (κ * lam / c) / (1 + β + κ * β / c ^ 2) := by
    rw [show (κ / c) * (ω_val * u₁ * u₂_val) = (κ * lam / c) *
      (u₁ * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) by
        rw [show ω_val * u₁ * u₂_val = u₁ * (ω_val * u₂_val) by ring, hprod]; ring]
    exact (mul_le_mul_of_nonneg_left
      ((mul_differentiationAdjointIntegral_le hβ hκ hc.ne' hu₁).trans h1u)
      (div_nonneg (mul_nonneg hκ hlam) hc.le)).trans_eq (by ring)
  refine ⟨?_, hdiv, hdiv.trans (kappa_div_linear_le hβ.1 hc hlam hp1)⟩
  rw [show ω_val * u₁ * u₂_val = u₁ * (ω_val * u₂_val) by ring, hprod]
  exact mul_nonneg (div_nonneg hκ hc.le)
    (mul_nonneg hu₁.1.le (mul_nonneg hlam (differentiationAdjointIntegral_nonneg hu₁)))

/-- Strict uniform inequality `(κ / c) * (ω u₁ * u₁ * u₂ u₁) < c * lam / β` when `0 < lam`. -/
theorem differentiation_residual_lt_mul_div {κ c lam β u₁ ω_val u₂_val : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hκ : 0 ≤ κ) (hc : 0 < c) (hlam : 0 < lam) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hprod : ω_val * u₂_val =
      lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) :
    (κ / c) * (ω_val * u₁ * u₂_val) < c * lam / β := by
  refine lt_of_le_of_lt (differentiation_residual_bounds hβ hκ hc hlam.le hu₁ hprod).2.1 ?_
  rw [div_lt_div_iff₀
      (by linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_pos hc).le]) hβ.1,
    show (κ * lam / c) * β = (c * lam) * (κ * β / c ^ 2) by field_simp [hc.ne']]
  exact mul_lt_mul_of_pos_left (by linarith [hβ.1]) (mul_pos hc hlam)

/-- Uniform bound `(κ / c) * (ω u₁ * u₁ * u₂ u₁) ≤ c * lam` on `β ∈ [1, 2)` and `u₁ ∈ (0, 1)`. -/
theorem differentiation_residual_le_mul {κ c lam β u₁ ω_val u₂_val : ℝ}
    (hβ : β ∈ Ico (1 : ℝ) 2) (hκ : 0 ≤ κ) (hc : 0 < c) (hlam : 0 ≤ lam) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hprod : ω_val * u₂_val =
      lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) :
    (κ / c) * (ω_val * u₁ * u₂_val) ≤ c * lam :=
  (differentiation_residual_bounds ⟨lt_of_lt_of_le zero_lt_one hβ.1, hβ.2⟩
    hκ hc hlam hu₁ hprod).2.2.trans (div_le_self (mul_nonneg hc.le hlam) hβ.1)

/-- Pointwise limit `(κ / c) * (ω(κ) * u₁ * u₂(κ)) → 0` as `κ → +∞` for fixed `u₁ ∈ (0, 1)`. -/
theorem tendsto_differentiation_residual_atTop (lam : ℝ) {c β u₁ : ℝ} {ω_fn u₂_fn : ℝ → ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 2) (hc : 0 < c) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1)
    (hprod : ∀ κ, 0 ≤ κ → ω_fn κ * u₂_fn κ =
      lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) :
    Tendsto (fun κ ↦ (κ / c) * (ω_fn κ * u₁ * u₂_fn κ)) atTop (𝓝 0) := by
  have hu1_pos : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have hrpow_zero : Tendsto (fun κ : ℝ ↦ (1 - u₁) ^ (κ * (β / c ^ 2))) atTop (𝓝 0) :=
    (tendsto_rpow_atTop_of_base_lt_one (1 - u₁) (by linarith) (by linarith [hu₁.1])).comp
      (tendsto_id.atTop_mul_const (div_pos hβ.1 (sq_pos_of_pos hc)))
  refine squeeze_zero_norm' ?_
    (by simpa only [mul_zero] using hrpow_zero.const_mul ((c * |lam| / β) * (1 - u₁) ^ (1 + β)))
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with κ hκ
  have hp1 : 0 < 1 + β + κ * β / c ^ 2 :=
    by linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_pos hc).le]
  rw [Real.norm_eq_abs, show ω_fn κ * u₁ * u₂_fn κ = u₁ * (ω_fn κ * u₂_fn κ) by ring, hprod κ hκ,
    show κ / c * (u₁ * (lam * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2))) =
      (κ * lam / c) * (u₁ * ∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) by ring,
    abs_mul, abs_div, abs_mul, abs_of_nonneg hκ, abs_of_pos hc,
    abs_of_nonneg (mul_nonneg hu₁.1.le (differentiationAdjointIntegral_nonneg hu₁))]
  have h1 := (mul_le_mul_of_nonneg_left (mul_differentiationAdjointIntegral_le hβ hκ hc.ne' hu₁)
    (div_nonneg (mul_nonneg hκ (abs_nonneg lam)) hc.le)).trans_eq
      (show κ * |lam| / c * ((1 - u₁) ^ (1 + β + κ * β / c ^ 2) / (1 + β + κ * β / c ^ 2)) =
        (κ * |lam| / c) / (1 + β + κ * β / c ^ 2) * (1 - u₁) ^ (1 + β + κ * β / c ^ 2) by ring)
  exact (h1.trans (mul_le_mul_of_nonneg_right (kappa_div_linear_le hβ.1 hc (abs_nonneg lam) hp1)
    (Real.rpow_nonneg hu1_pos.le _))).trans_eq (by
      rw [show 1 + β + κ * β / c ^ 2 = (1 + β) + κ * (β / c ^ 2) by ring, Real.rpow_add hu1_pos]
      ring)

/-- Exact Laplace asymptotic equivalence as `κ → +∞` for fixed `u₁ ∈ (0, 1)`, `β ∈ (0, 2)`, and
`c ≠ 0` (the informal `~` omits the `κ`-independent factor `lam * (1 - u₁) ^ (1 + β)`). -/
theorem tendsto_differentiationAdjointIntegral_div_atTop
    {c β u₁ : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 2) (hc : c ≠ 0) (hu₁ : u₁ ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun κ ↦ (∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ (β + κ * β / c ^ 2)) /
      (u₁ ^ (1 - β) * (1 - u₁) ^ (1 + β + κ * β / c ^ 2) / (1 + β + κ * β / c ^ 2)))
      atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let L : ℝ := |1 - β| * u₁ ^ (-β)
  have hu1_pos : 0 < 1 - u₁ := sub_pos.mpr hu₁.2
  have hmvt : ∀ q ∈ Icc u₁ 1, |q ^ (1 - β) - u₁ ^ (1 - β)| ≤ L * (q - u₁) := fun q hq ↦ by
    have hderiv_sub : ∀ x ∈ Icc u₁ q,
        HasDerivWithinAt (fun r : ℝ ↦ r ^ (1 - β)) ((1 - β) * x ^ (-β)) (Icc u₁ q) x :=
      fun x hx ↦ (((hasDerivAt_id' x).rpow_const
        (Or.inl (lt_of_lt_of_le hu₁.1 hx.1).ne')).congr_deriv
          (by rw [show 1 - β - 1 = -β by ring]; ring)).hasDerivWithinAt
    have hnorm_le : ∀ x ∈ Icc u₁ q, ‖(1 - β) * x ^ (-β)‖ ≤ L := fun x hx ↦ by
      have hx_pos : 0 < x := lt_of_lt_of_le hu₁.1 hx.1
      dsimp only [L]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _),
        Real.rpow_neg hx_pos.le, Real.rpow_neg hu₁.1.le]
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (Real.rpow_pos_of_pos hu₁.1 β) (Real.rpow_le_rpow hu₁.1.le hx.1 hβ.1.le))
        (abs_nonneg _)
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hq.1)] using
      (convex_Icc u₁ q).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv_sub hnorm_le
        (left_mem_Icc.mpr hq.1) (right_mem_Icc.mpr hq.1)
  have hden_top : Tendsto (fun κ : ℝ ↦ u₁ * ((2 + β) + κ * (β / c ^ 2))) atTop atTop :=
    (tendsto_atTop_add_const_left atTop (2 + β)
      (tendsto_id.atTop_mul_const (div_pos hβ.1 (sq_pos_of_ne_zero hc)))).const_mul_atTop hu₁.1
  have hrhs_zero : Tendsto
      (fun κ : ℝ ↦ |1 - β| * (1 - u₁) / (u₁ * (2 + β + κ * β / c ^ 2))) atTop (𝓝 0) := by
    simpa only [mul_div_assoc] using
      (tendsto_const_nhds (x := |1 - β| * (1 - u₁))).div_atTop hden_top
  refine squeeze_zero_norm' ?_ hrhs_zero
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with κ hκ
  let p : ℝ := β + κ * β / c ^ 2
  have hp_pos : 0 < p :=
    by dsimp [p]; linarith [hβ.1, div_nonneg (mul_nonneg hκ hβ.1.le) (sq_pos_of_ne_zero hc).le]
  have hp1_pos : 0 < p + 1 := by linarith
  have hp2_pos : 0 < p + 2 := by linarith
  have hI0_pos : 0 < u₁ ^ (1 - β) * (1 - u₁) ^ (p + 1) / (p + 1) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hu₁.1 _) (Real.rpow_pos_of_pos hu1_pos _)) hp1_pos
  have hint_ker := intervalIntegrable_differentiationAdjointKernel hβ hκ hc ⟨hu₁.1.le, hu₁.2.le⟩
  have hint_p := TauCeti.intervalIntegrable_sub_rpow (r := p) (by linarith) u₁ 1
  have hint_p1 := TauCeti.intervalIntegrable_sub_rpow (r := p + 1) (by linarith) u₁ 1
  have hdiff_int : |(∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ p) -
        (∫ q in u₁..1, u₁ ^ (1 - β) * (1 - q) ^ p)| ≤
      L * ((1 - u₁) ^ (p + 2) / ((p + 1) * (p + 2))) := by
    rw [← intervalIntegral.integral_sub hint_ker (hint_p.const_mul _), ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le hu₁.2.le
      (Eventually.of_forall fun q hq ↦ ?_)
      ((hint_p.const_mul (L * (1 - u₁))).sub (hint_p1.const_mul L))).trans_eq ?_
    · rw [Real.norm_eq_abs, show q ^ (1 - β) * (1 - q) ^ p - u₁ ^ (1 - β) * (1 - q) ^ p =
          (q ^ (1 - β) - u₁ ^ (1 - β)) * (1 - q) ^ p by ring,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hq.2) p)]
      by_cases h1q : 1 - q = 0
      · obtain rfl : q = 1 := by linarith
        simp [Real.zero_rpow hp_pos.ne', Real.zero_rpow hp1_pos.ne']
      · rw [Real.rpow_add_one h1q]; linarith [mul_le_mul_of_nonneg_right (hmvt q ⟨hq.1.le, hq.2⟩)
          (Real.rpow_nonneg (sub_nonneg.mpr hq.2) p)]
    · rw [intervalIntegral.integral_sub (hint_p.const_mul _) (hint_p1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        TauCeti.integral_sub_rpow (by linarith : -1 < p),
        TauCeti.integral_sub_rpow (by linarith : -1 < p + 1), show p + 1 + 1 = p + 2 by ring,
        show (1 - u₁) ^ (p + 2) = (1 - u₁) ^ (p + 1) * (1 - u₁) by
          rw [show p + 2 = (p + 1) + 1 by ring, Real.rpow_add_one hu1_pos.ne']]
      field_simp [hp1_pos.ne', hp2_pos.ne']; ring
  have hdiv_sub : (∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ p) /
        (u₁ ^ (1 - β) * (1 - u₁) ^ (p + 1) / (p + 1)) - 1 =
      ((∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ p) - ∫ q in u₁..1, u₁ ^ (1 - β) * (1 - q) ^ p) /
        (u₁ ^ (1 - β) * (1 - u₁) ^ (p + 1) / (p + 1)) := by
    rw [div_sub_one hI0_pos.ne', intervalIntegral.integral_const_mul,
      TauCeti.integral_sub_rpow (by linarith)]; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
    show 1 + β + κ * β / c ^ 2 = p + 1 by dsimp [p]; ring,
    show 2 + β + κ * β / c ^ 2 = p + 2 by dsimp [p]; ring]
  change |(∫ q in u₁..1, q ^ (1 - β) * (1 - q) ^ p) /
      (u₁ ^ (1 - β) * (1 - u₁) ^ (p + 1) / (p + 1)) - 1| ≤ |1 - β| * (1 - u₁) / (u₁ * (p + 2))
  rw [hdiv_sub, abs_div, abs_of_pos hI0_pos]
  refine (div_le_div_of_nonneg_right hdiff_int hI0_pos.le).trans_eq ?_
  have hu_ne : u₁ ^ (-β) ≠ 0 := (Real.rpow_pos_of_pos hu₁.1 _).ne'
  have h1u_ne : (1 - u₁) ^ (p + 1) ≠ 0 := (Real.rpow_pos_of_pos hu1_pos _).ne'
  dsimp only [L]
  rw [show u₁ ^ (1 - β) = u₁ ^ (-β) * u₁ by
      rw [show 1 - β = -β + 1 by ring, Real.rpow_add_one hu₁.1.ne'],
    show (1 - u₁) ^ (p + 2) = (1 - u₁) ^ (p + 1) * (1 - u₁) by
      rw [show p + 2 = (p + 1) + 1 by ring, Real.rpow_add_one hu1_pos.ne']];
    field_simp [hu₁.1.ne', hu_ne, h1u_ne, hp1_pos.ne', hp2_pos.ne']

/-- Joint non-vacuity benchmark on `lam = 3 / 4 > 0`, `K = 16 > 0`, `c = 2 > 0` (`κ = 12`). -/
theorem cellDifferentiation_benchmark :
    ∃ (lam K c : ℝ) (c_pop n_pop : ℝ → ℝ → ℝ) (u₂ : ℝ → ℝ) (ω_half : ℝ),
      0 < lam ∧ 0 < K ∧ 0 < c ∧ IsCellDifferentiationSolution lam K c_pop n_pop ∧
      IsMultispeciesRDSolution (fun _ _ ↦ 1) (differentiationReaction lam)
        (degradationReaction (lam * K)) c_pop (fun x t ↦ 1 - K * n_pop x t) ∧
      linearMarginalSpeed 1 (deriv (fun u₁ ↦ differentiationReaction lam u₁ 1) 0) = 1 ∧
      twoSpeciesBetaFunctional (fun _ _ ↦ 1) (differentiationReaction lam) u₂ 1 =
        differentiationVariationalFormula lam (lam * K) c 1 ∧
      2 * (1 - lam) < sSup (differentiationVariationalFormula lam (lam * K) c '' Ioo (0 : ℝ) 2) ∧
      (∀ q ∈ Ioo (0 : ℝ) 1, HasDerivAt u₂ (-(lam * K / c) * (q * u₂ q /
        twoSpeciesOptimalSlope c (fun _ _ ↦ 1) (powerRatioTest 1) (powerRatioTestNegDeriv 1)
          u₂ q)) q) ∧
      0 ≤ (lam * K / c) * (ω_half * (1 / 2) * u₂ (1 / 2)) ∧
      (lam * K / c) * (ω_half * (1 / 2) * u₂ (1 / 2)) ≤ c * lam := by
  let u₂ := differentiationLeadingOrderProfile 12 2 1
  let I_half := ∫ q in (1 / 2 : ℝ)..1, q ^ ((1 : ℝ) - 1) * (1 - q) ^ (1 + 12 * 1 / (2 : ℝ) ^ 2)
  have hu₂_ne : u₂ (1 / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2) _).ne'
  have hprod : ((3 / 4 : ℝ) * I_half / u₂ (1 / 2)) * u₂ (1 / 2) = (3 / 4 : ℝ) * I_half :=
    div_mul_cancel₀ _ hu₂_ne
  have h12 : (3 / 4 : ℝ) * 16 = 12 := by norm_num
  have hsol := isCellDifferentiationSolution_const_carrying (lam := 3 / 4) (K := 16) (by norm_num)
  refine ⟨3 / 4, 16, 2, (fun _ _ ↦ 1), (fun _ _ ↦ 1 / 16), u₂, (3 / 4 : ℝ) * I_half / u₂ (1 / 2),
    by norm_num, by norm_num, by norm_num, hsol, hsol.isMultispeciesRDSolution,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [linearMarginalSpeed_differentiation, show (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num
  · rw [h12]; exact twoSpeciesBetaFunctional_differentiation (3 / 4) ⟨zero_le_one, one_lt_two⟩
      (by norm_num) (by norm_num)
  · rw [h12]; exact two_mul_one_sub_lt_sSup_differentiationVariationalFormula
      (by norm_num) (by norm_num) (by norm_num)
  · intro q hq; rw [h12]
    exact hasDerivAt_differentiationLeadingOrderProfile_ode (by norm_num) one_ne_zero hq
  · rw [h12]; exact (differentiation_residual_bounds ⟨zero_lt_one, one_lt_two⟩ (by norm_num)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hprod).1
  · rw [h12]; exact differentiation_residual_le_mul ⟨le_rfl, one_lt_two⟩ (by norm_num)
      (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hprod

end Papers.arxiv_2603_17601
