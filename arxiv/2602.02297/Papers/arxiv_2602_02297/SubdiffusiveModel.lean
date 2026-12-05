module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicos Makris, "Spectral Analysis of
   Brownian Motion with its Rheological Analogues", arXiv:2602.02297 (v1),
   https://arxiv.org/abs/2602.02297. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2602_02297.CorrespondencePrinciple
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Subdiffusive Scott Blair Springpot Model for Brownian Motion

Formalizes the fractional calculus relations, Laplace-domain viscoelastic reciprocity, complex
dynamic modulus, complex dynamic fluidity, and closed-form power spectral density for Brownian
motion in subdiffusive materials modeled by a Scott Blair springpot in parallel with an inerter
(equations (52)–(62) and Figures 8–9 of Nicos Makris, *Spectral Analysis of Brownian Motion with
its Rheological Analogues*, `arXiv:2602.02297v1`).

## Main declarations

* `Papers.arxiv_2602_02297.springpotStress`, `springpotRelaxationModulus`,
  `springpotCreepCompliance`, `springpotInerterStress`, `springpotInerterStress_eq_add`:
  constitutive stress relations and power-law viscoelastic kernels of the Scott Blair springpot
  and parallel springpot–inerter network (Eqs. (52), (55)–(57)).
* `Papers.arxiv_2602_02297.riemannLiouvilleIntegral_unitStep`, `springpotStress_unitStep`,
  `springpotStress_heaviside`, `springpotStress_zero`, `springpotInerterStress_zero`,
  `laplaceTransform_springpot_duality`: exact fractional step-strain responses for both `1` and
  the causal Heaviside indicator `U(t - 0)`, `α = 0` Hookean elastic-spring limits, and
  Laplace-domain reciprocity `ℒ{G_{ve}}(s) ℒ{J_{ve}}(s) = 1 / s²` via
  `LaplaceTransform.realLaplaceTransform` (Eqs. (53)–(56)).
* `Papers.arxiv_2602_02297.cpow_I_mul_ofReal`, `springpotMaterialModulus`,
  `springpotInerterModulus`, `springpotInerterModulus_eq_parallel`,
  `springpotInerterModulus_polar`, `springpotMaterialModulus_zero`,
  `springpotInerterModulus_zero`, `springpotMaterialModulus_one`,
  `springpotInerterModulus_one`: principal-branch fractional power `(iω)^α`, complex dynamic
  modulus of the parallel springpot–inerter network, and its `α = 0` elastic-spring and `α = 1`
  Newtonian dashpot limits (Eqs. (52), (58)–(59)).
* `Papers.arxiv_2602_02297.springpotCharacteristicTime`, `springpotCharacteristicTime_identity`,
  `springpotInerterFluidity_eq`, `springpotInerterFluidity_re`,
  `springpotInerterFluidity_re_zero`, `springpotInerterPSD_eq`,
  `springpotInerterPSD_one`: characteristic time scaling, complex dynamic fluidity (including the
  `α = 0` purely imaginary boundary), closed-form PSD, and `α = 1` Newtonian viscous limit for
  subdiffusive materials (Eqs. (52), (60)–(62)).

## Source correspondence

* Eqs. (52)–(56): `springpotStress`, `springpotRelaxationModulus`, `springpotCreepCompliance`,
  `riemannLiouvilleIntegral_unitStep`, `springpotStress_unitStep`, `springpotStress_heaviside`,
  `springpotStress_zero`, `laplaceTransform_springpot_duality`.
* Eqs. (57)–(59): `springpotInerterStress`, `springpotInerterStress_eq_add`,
  `springpotInerterStress_zero`, `springpotMaterialModulus`, `springpotInerterModulus`,
  `cpow_I_mul_ofReal`, `springpotInerterModulus_eq_parallel`, `springpotInerterModulus_polar`,
  `springpotMaterialModulus_zero`, `springpotInerterModulus_zero`,
  `springpotMaterialModulus_one`, `springpotInerterModulus_one`.
* Eqs. (60)–(62): `springpotCharacteristicTime`, `springpotCharacteristicTime_identity`,
  `springpotInerterFluidity_eq`, `springpotInerterFluidity_re`,
  `springpotInerterFluidity_re_zero`, `springpotInerterPSD_eq`, `springpotInerterPSD_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real Topology

namespace Papers.arxiv_2602_02297

/-! ### 1. Fractional Constitutive Relations and Springpot Kernels (Eqs. (52)–(56)) -/

/-- Constitutive stress `τ(t) = μ_α D_{0^+}^α γ(t)` of a Scott Blair springpot element
(Eq. (52)). -/
@[expose] def springpotStress (μ α : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  μ * MeasureTheory.riemannLiouvilleDeriv α 0 γ t

/-- Relaxation modulus `G_{ve}(t) = (μ_α / Γ(1 - α)) t^{-α}` (step-strain response) of the
Scott Blair springpot element (Eq. (55)). -/
@[expose] def springpotRelaxationModulus (μ α t : ℝ) : ℝ :=
  μ * (1 / Real.Gamma (1 - α)) * t ^ (-α)

/-- Creep compliance `J_{ve}(t) = (1 / (μ_α Γ(1 + α))) t^α` (step-stress response) of the
Scott Blair springpot element (Eq. (56)). -/
@[expose] def springpotCreepCompliance (μ α t : ℝ) : ℝ :=
  (1 / μ) * (1 / Real.Gamma (1 + α)) * t ^ α

/-- Constitutive stress `τ(t) = μ_α D_{0^+}^α γ(t) + m_R d²γ(t)/dt²` of the parallel
springpot–inerter network (Eq. (57)). -/
@[expose] def springpotInerterStress (μ mR α : ℝ) (γ : ℝ → ℝ) (t : ℝ) : ℝ :=
  μ * MeasureTheory.riemannLiouvilleDeriv α 0 γ t + mR * deriv (deriv γ) t

theorem springpotStress_def (μ α : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    springpotStress μ α γ t = μ * MeasureTheory.riemannLiouvilleDeriv α 0 γ t := rfl

theorem springpotRelaxationModulus_def (μ α t : ℝ) :
    springpotRelaxationModulus μ α t = μ * (1 / Real.Gamma (1 - α)) * t ^ (-α) := rfl

theorem springpotCreepCompliance_def (μ α t : ℝ) :
    springpotCreepCompliance μ α t = (1 / μ) * (1 / Real.Gamma (1 + α)) * t ^ α := rfl

theorem springpotInerterStress_def (μ mR α : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    springpotInerterStress μ mR α γ t =
      μ * MeasureTheory.riemannLiouvilleDeriv α 0 γ t + mR * deriv (deriv γ) t := rfl

/-- The parallel springpot–inerter stress decomposes as the springpot stress plus the
inerter inertial stress `m_R d²γ(t)/dt²` (Eq. (57)). -/
theorem springpotInerterStress_eq_add (μ mR α : ℝ) (γ : ℝ → ℝ) (t : ℝ) :
    springpotInerterStress μ mR α γ t =
      springpotStress μ α γ t + mR * deriv (deriv γ) t := rfl

/-- Riemann–Liouville fractional integral of the unit step function `1` on `(0, t)`:
`I_{0^+}^α (1)(t) = t^α / Γ(α + 1)` for `α > 0` and `t ≥ 0` (Eq. (53)). -/
theorem riemannLiouvilleIntegral_unitStep {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    MeasureTheory.riemannLiouvilleIntegral α 0 (fun _ : ℝ ↦ (1 : ℝ)) t =
      t ^ α / Real.Gamma (α + 1) := by
  rw [MeasureTheory.riemannLiouvilleIntegral_const hα ht (1 : ℝ), sub_zero, smul_eq_mul, mul_one]

/-- The springpot stress response to a unit step strain `γ(t) = 1` for `α < 1` and `t > 0`
equals the relaxation modulus `G_{ve}(t) = (μ_α / Γ(1 - α)) t^{-α}` (Eqs. (54)–(55)). -/
theorem springpotStress_unitStep {μ α t : ℝ} (hα1 : α < 1) (ht : 0 < t) :
    springpotStress μ α (fun _ : ℝ ↦ (1 : ℝ)) t = springpotRelaxationModulus μ α t := by
  rw [springpotStress_def, springpotRelaxationModulus_def]
  rw [MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add hα1
    (contDiffOn_const : ContDiffOn ℝ 1 (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 (t + 1)))
    ⟨ht, by linarith⟩, MeasureTheory.caputoDeriv_const]
  simp only [zero_add, sub_zero, smul_eq_mul, mul_one]
  ring

/-- Exact step-strain response for the causal Heaviside strain `γ(t) = U(t - 0)` represented as
`Set.indicator (Ici 0) 1`, for `α < 1` and `t > 0` (Eq. (55)). -/
theorem springpotStress_heaviside {μ α t : ℝ} (hα1 : α < 1) (ht : 0 < t) :
    springpotStress μ α (Set.indicator (Ici 0) (fun _ : ℝ ↦ (1 : ℝ))) t =
      springpotRelaxationModulus μ α t := by
  have hint_eq :
      MeasureTheory.riemannLiouvilleIntegral (1 - α) 0
          (Set.indicator (Ici 0) (fun _ : ℝ ↦ (1 : ℝ))) =
        MeasureTheory.riemannLiouvilleIntegral (1 - α) 0 (fun _ : ℝ ↦ (1 : ℝ)) :=
    funext fun x ↦ MeasureTheory.riemannLiouvilleIntegral_congr fun s hs ↦
      Set.indicator_of_mem hs.1.le _
  rw [springpotStress_def, MeasureTheory.riemannLiouvilleDeriv_def, hint_eq,
    ← MeasureTheory.riemannLiouvilleDeriv_def, ← springpotStress_def]
  exact springpotStress_unitStep hα1 ht

/-- Hookean elastic-spring boundary (`α = 0`, lines 933–934): for a strain history `γ` continuous
on `[0, b]` and `t ∈ (0, b)`, the zero-order springpot stress reduces to `μ_0 γ(t)`. -/
theorem springpotStress_zero {μ b t : ℝ} {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    springpotStress μ 0 γ t = μ * γ t := by
  rw [springpotStress_def, MeasureTheory.riemannLiouvilleDeriv_def, sub_zero]
  have hev : MeasureTheory.riemannLiouvilleIntegral 1 0 γ =ᶠ[𝓝 t]
      fun y ↦ ∫ s in (0 : ℝ)..y, γ s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
    rw [MeasureTheory.riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1.le]
  have hint : IntervalIntegrable γ volume 0 t := by
    refine ContinuousOn.intervalIntegrable (hγ.mono ?_)
    rw [Set.uIcc_of_le ht.1.le]
    exact Icc_subset_Icc_right ht.2.le
  have hmeas : StronglyMeasurableAtFilter γ (𝓝 t) volume :=
    (hγ.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht
  have hcont : ContinuousAt γ t :=
    (hγ.mono Ioo_subset_Icc_self).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hderiv : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, γ s) (γ t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  rw [hev.deriv_eq, hderiv.deriv]

/-- Hookean elastic-spring boundary (`α = 0`, lines 933–934): for a strain history `γ` continuous
on `[0, b]` and `t ∈ (0, b)`, the parallel springpot–inerter stress reduces to
`μ_0 γ(t) + m_R d²γ(t)/dt²`. -/
theorem springpotInerterStress_zero {μ mR b t : ℝ} {γ : ℝ → ℝ}
    (hγ : ContinuousOn γ (Icc 0 b)) (ht : t ∈ Ioo 0 b) :
    springpotInerterStress μ mR 0 γ t = μ * γ t + mR * deriv (deriv γ) t := by
  rw [springpotInerterStress_eq_add, springpotStress_zero hγ ht]

/-- Laplace-domain viscoelastic reciprocity between the springpot relaxation modulus `G_{ve}(t)`
and creep compliance `J_{ve}(t)` (Eqs. (55)–(56)):
`ℒ{G_{ve}}(s) · ℒ{J_{ve}}(s) = 1 / s²` for `0 < α < 1`, `μ > 0`, and `s > 0`. -/
theorem laplaceTransform_springpot_duality {μ α s : ℝ}
    (hμ : 0 < μ) (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    LaplaceTransform.realLaplaceTransform (springpotRelaxationModulus μ α) s *
      LaplaceTransform.realLaplaceTransform (springpotCreepCompliance μ α) s = 1 / s ^ 2 := by
  have hG_lap :
      LaplaceTransform.realLaplaceTransform (springpotRelaxationModulus μ α) s =
        μ * s ^ (α - 1) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hpt : ∀ t : ℝ, Real.exp (-s * t) * springpotRelaxationModulus μ α t =
        (μ * (1 / Real.Gamma (1 - α))) * (t ^ (-α) * Real.exp (-s * t ^ (1 : ℝ))) := by
      intro t
      rw [springpotRelaxationModulus_def, Real.rpow_one]
      ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith) hs]
    have hgam : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
    have hexp : -(-α + 1) / 1 = α - 1 := by ring
    have harg : (-α + 1) / 1 = 1 - α := by ring
    rw [hexp, harg]
    field_simp
  have hJ_lap :
      LaplaceTransform.realLaplaceTransform (springpotCreepCompliance μ α) s =
        (1 / μ) * s ^ (-α - 1) := by
    rw [LaplaceTransform.realLaplaceTransform_def]
    have hpt : ∀ t : ℝ, Real.exp (-s * t) * springpotCreepCompliance μ α t =
        ((1 / μ) * (1 / Real.Gamma (1 + α))) * (t ^ α * Real.exp (-s * t ^ (1 : ℝ))) := by
      intro t
      rw [springpotCreepCompliance_def, Real.rpow_one]
      ring
    simp_rw [hpt, integral_const_mul]
    rw [integral_rpow_mul_exp_neg_mul_rpow zero_lt_one (by linarith) hs]
    have hgam : Real.Gamma (1 + α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hexp : -(α + 1) / 1 = -α - 1 := by ring
    have harg : (α + 1) / 1 = 1 + α := by ring
    rw [hexp, harg]
    field_simp
  rw [hG_lap, hJ_lap]
  have hs_ne : s ≠ 0 := hs.ne'
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hexp_sum : (α - 1) + (-α - 1) = -((2 : ℕ) : ℝ) := by push_cast; ring
  calc
    μ * s ^ (α - 1) * ((1 / μ) * s ^ (-α - 1))
        = (μ * (1 / μ)) * (s ^ (α - 1) * s ^ (-α - 1)) := by ring
    _ = 1 * s ^ ((α - 1) + (-α - 1)) := by
          rw [mul_one_div_cancel hμ_ne, ← Real.rpow_add hs]
    _ = 1 / s ^ 2 := by
          rw [hexp_sum, Real.rpow_neg hs.le, Real.rpow_natCast, one_mul, one_div]

/-! ### 2. Complex Dynamic Modulus, Fluidity, and PSD (Eqs. (58)–(62)) -/

/-- Complex dynamic modulus `𝒢_{ve}(ω) = μ_α (iω)^α` of a Scott Blair springpot (Eq. (58)). -/
@[expose] def springpotMaterialModulus (μ α ω : ℝ) : ℂ :=
  (μ : ℂ) * (Complex.I * (ω : ℂ)) ^ (α : ℂ)

/-- Complex dynamic modulus `G(ω) = μ_α (iω)^α - m_R ω²` of the parallel springpot–inerter
network (Eq. (59)). -/
@[expose] def springpotInerterModulus (μ mR α ω : ℝ) : ℂ :=
  springpotMaterialModulus μ α ω - (mR : ℂ) * (ω : ℂ) ^ 2

/-- Characteristic time `λ = (m_R / μ_α)^{1 / (2 - α)}` of the springpot–inerter network
(line 1086). -/
@[expose] def springpotCharacteristicTime (mR μ α : ℝ) : ℝ :=
  (mR / μ) ^ (1 / (2 - α))

theorem springpotMaterialModulus_def (μ α ω : ℝ) :
    springpotMaterialModulus μ α ω = (μ : ℂ) * (Complex.I * (ω : ℂ)) ^ (α : ℂ) := rfl

theorem springpotInerterModulus_def (μ mR α ω : ℝ) :
    springpotInerterModulus μ mR α ω =
      springpotMaterialModulus μ α ω - (mR : ℂ) * (ω : ℂ) ^ 2 := rfl

theorem springpotCharacteristicTime_def (mR μ α : ℝ) :
    springpotCharacteristicTime mR μ α = (mR / μ) ^ (1 / (2 - α)) := rfl

/-- Principal-branch polar form `(iω)^α = ω^α (cos(απ/2) + i sin(απ/2))` for `ω > 0`
(Eq. (58)). -/
theorem cpow_I_mul_ofReal {ω : ℝ} (hω : 0 < ω) (α : ℝ) :
    (Complex.I * (ω : ℂ)) ^ (α : ℂ) =
      ((ω ^ α : ℝ) : ℂ) *
        (Real.cos (α * Real.pi / 2) + Complex.I * Real.sin (α * Real.pi / 2)) := by
  rw [mul_comm, TauCeti.ofReal_mul_cpow hω.le, ← Complex.ofReal_cpow hω.le α,
    Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I]
  congr 1
  have harg : (Real.pi : ℂ) / 2 * Complex.I * (α : ℂ) =
      ((α * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  ring

theorem springpotInerterModulus_eq_parallel (μ mR α ω : ℝ) :
    springpotInerterModulus μ mR α ω =
      parallelInerterModulus (springpotMaterialModulus μ α) mR ω := rfl

/-- Polar representation of the complex dynamic modulus of the parallel springpot–inerter
network for `ω > 0` (Eq. (59)). -/
theorem springpotInerterModulus_polar {μ mR α ω : ℝ} (hω : 0 < ω) :
    springpotInerterModulus μ mR α ω =
      (μ : ℂ) * (((ω ^ α : ℝ) : ℂ) *
        (Real.cos (α * Real.pi / 2) + Complex.I * Real.sin (α * Real.pi / 2))) -
      (mR : ℂ) * (ω : ℂ) ^ 2 := by
  rw [springpotInerterModulus_def, springpotMaterialModulus_def, cpow_I_mul_ofReal hω α]

/-- Elastic-spring boundary (`α = 0`): the springpot complex dynamic modulus reduces to the
purely real elastic modulus `μ_0` since `(iω)^0 = 1` (Eqs. (52), (58)). -/
theorem springpotMaterialModulus_zero (μ ω : ℝ) :
    springpotMaterialModulus μ 0 ω = (μ : ℂ) := by
  rw [springpotMaterialModulus_def]
  simp only [Complex.ofReal_zero, Complex.cpow_zero, mul_one]

/-- Elastic-spring boundary (`α = 0`): the parallel springpot–inerter complex dynamic modulus
reduces to the purely real dynamic stiffness `μ_0 - m_R ω²` (Eqs. (52), (59)). -/
theorem springpotInerterModulus_zero (μ mR ω : ℝ) :
    springpotInerterModulus μ mR 0 ω = ((μ - mR * ω ^ 2 : ℝ) : ℂ) := by
  rw [springpotInerterModulus_def, springpotMaterialModulus_zero]
  push_cast
  ring

/-- Newtonian dashpot specialization (`α = 1`, `μ₁ = η`, line 1160): the springpot complex
dynamic modulus reduces to `iωη` since `(iω)^1 = iω` (Eqs. (52), (58)). -/
theorem springpotMaterialModulus_one (η ω : ℝ) :
    springpotMaterialModulus η 1 ω = Complex.I * ω * η := by
  rw [springpotMaterialModulus_def]
  simp only [Complex.ofReal_one, Complex.cpow_one]
  ring

/-- Newtonian dashpot specialization (`α = 1`, `μ₁ = η`, line 1160): the parallel
springpot–inerter complex dynamic modulus reduces to `iωη - m_R ω²` (Eqs. (52), (59)). -/
theorem springpotInerterModulus_one (η mR ω : ℝ) :
    springpotInerterModulus η mR 1 ω = Complex.I * ω * η - (mR : ℂ) * (ω : ℂ) ^ 2 := by
  rw [springpotInerterModulus_def, springpotMaterialModulus_one]

/-- Scaling identities for `λ = (m_R / μ_α)^{1 / (2 - α)}` (lines 1116 and 1126):
`λ^{2 - α} (μ_α / m_R) = 1` and `λ / m_R = 1 / (μ_α m_R^{1 - α})^{1 / (2 - α)}`. -/
theorem springpotCharacteristicTime_identity {mR μ α : ℝ}
    (hmR : 0 < mR) (hμ : 0 < μ) (hα : α < 2) :
    springpotCharacteristicTime mR μ α ^ (2 - α) * (μ / mR) = 1 ∧
    springpotCharacteristicTime mR μ α / mR =
      1 / (μ * mR ^ (1 - α)) ^ (1 / (2 - α)) := by
  have h2α : 2 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hratio : 0 < mR / μ := div_pos hmR hμ
  have hpow1 : springpotCharacteristicTime mR μ α ^ (2 - α) = mR / μ := by
    rw [springpotCharacteristicTime_def, ← Real.rpow_mul hratio.le, one_div_mul_cancel h2α,
      Real.rpow_one]
  refine ⟨?_, ?_⟩
  · rw [hpow1]
    field_simp
  · rw [springpotCharacteristicTime_def, Real.div_rpow hmR.le hμ.le,
      div_eq_mul_inv (mR ^ (1 / (2 - α)) / μ ^ (1 / (2 - α))) mR,
      ← Real.rpow_neg_one mR]
    have hprod_pos : 0 < μ * mR ^ (1 - α) := by positivity
    rw [one_div ((μ * mR ^ (1 - α)) ^ (1 / (2 - α))), ← Real.inv_rpow hprod_pos.le, mul_inv,
      Real.mul_rpow (x := μ⁻¹) (y := (mR ^ (1 - α))⁻¹) (inv_nonneg.mpr hμ.le)
        (inv_nonneg.mpr (Real.rpow_nonneg hmR.le _)),
      Real.inv_rpow hμ.le, Real.inv_rpow (Real.rpow_nonneg hmR.le _),
      ← Real.rpow_mul hmR.le, ← Real.rpow_neg hmR.le]
    have hexp : (1 / (2 - α)) + (-1) = -((1 - α) * (1 / (2 - α))) := by
      field_simp
      ring
    rw [div_eq_mul_inv, mul_comm (mR ^ (1 / (2 - α))), mul_assoc, ← Real.rpow_add hmR, hexp]

/-- Complex dynamic fluidity `φ(ω) = iω / G(ω)` of the parallel springpot–inerter network
in rectangular denominator form (Eq. (60)). -/
theorem springpotInerterFluidity_eq {μ mR α ω : ℝ}
    (hμ : 0 < μ) (hmR : 0 < mR) (hα0 : 0 < α) (hα2 : α < 2) (hω : 0 < ω) :
    complexDynamicFluidity (springpotInerterModulus μ mR α) ω =
      (1 / (mR : ℂ)) * ((Complex.I * (ω : ℂ)) /
        ((((μ / mR) * ω ^ α * Real.cos (α * Real.pi / 2) - ω ^ 2 : ℝ) : ℂ) +
          Complex.I * (((μ / mR) * ω ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ))) := by
  have hsin : 0 < Real.sin (α * Real.pi / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have := Real.pi_pos
      nlinarith
  have hmR_c : (mR : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmR.ne'
  have hden_im : (μ / mR) * ω ^ α * Real.sin (α * Real.pi / 2) ≠ 0 := by positivity
  have hden : ((((μ / mR) * ω ^ α * Real.cos (α * Real.pi / 2) - ω ^ 2 : ℝ) : ℂ) +
      Complex.I * (((μ / mR) * ω ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ)) ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_mul, one_mul, zero_add, Complex.zero_im] at him
    exact hden_im him
  have hsplit : springpotInerterModulus μ mR α ω =
      (mR : ℂ) * ((((μ / mR) * ω ^ α * Real.cos (α * Real.pi / 2) - ω ^ 2 : ℝ) : ℂ) +
        Complex.I * (((μ / mR) * ω ^ α * Real.sin (α * Real.pi / 2) : ℝ) : ℂ)) := by
    rw [springpotInerterModulus_polar hω]
    push_cast
    field_simp [hmR_c]
    ring
  rw [complexDynamicFluidity_def, hsplit]
  field_simp [hmR_c, hden]

/-- Real part of the complex dynamic fluidity `φ(ω) = iω / G(ω)` of the springpot–inerter
network in terms of the dimensionless frequency `ωλ` (Eq. (61)). -/
theorem springpotInerterFluidity_re {μ mR α ω : ℝ}
    (hμ : 0 < μ) (hmR : 0 < mR) (hα0 : 0 < α) (hα2 : α < 2) (hω : 0 < ω) :
    (complexDynamicFluidity (springpotInerterModulus μ mR α) ω).re =
      (springpotCharacteristicTime mR μ α / mR) *
        (((ω * springpotCharacteristicTime mR μ α) ^ (α + 1) * Real.sin (α * Real.pi / 2)) /
          (((ω * springpotCharacteristicTime mR μ α) ^ α * Real.cos (α * Real.pi / 2) -
              (ω * springpotCharacteristicTime mR μ α) ^ 2) ^ 2 +
            ((ω * springpotCharacteristicTime mR μ α) ^ α * Real.sin (α * Real.pi / 2)) ^ 2)) := by
  let lam := springpotCharacteristicTime mR μ α
  have hlam : 0 < lam := Real.rpow_pos_of_pos (div_pos hmR hμ) _
  have hsin : 0 < Real.sin (α * Real.pi / 2) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · have := Real.pi_pos
      nlinarith
  have hscale := (springpotCharacteristicTime_identity hmR hμ hα2).1
  rw [complexDynamicFluidity_def, springpotInerterModulus_polar hω]
  have hre : ((Complex.I * (ω : ℂ)) /
      ((μ : ℂ) * (((ω ^ α : ℝ) : ℂ) *
          (Real.cos (α * Real.pi / 2) + Complex.I * Real.sin (α * Real.pi / 2))) -
        (mR : ℂ) * (ω : ℂ) ^ 2)).re =
      (ω * (μ * ω ^ α * Real.sin (α * Real.pi / 2))) /
        ((μ * ω ^ α * Real.cos (α * Real.pi / 2) - mR * ω ^ 2) ^ 2 +
          (μ * ω ^ α * Real.sin (α * Real.pi / 2)) ^ 2) := by
    rw [← Complex.ofReal_pow, Complex.div_re]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply, zero_mul, one_mul, mul_zero, add_zero, zero_add, sub_zero]
    ring
  rw [hre]
  have hω_lam_pos : 0 < ω * lam := mul_pos hω hlam
  have h_rpow_rel : ω ^ α = (ω * lam) ^ α * lam ^ (-α) := by
    rw [Real.mul_rpow hω.le hlam.le, mul_assoc, ← Real.rpow_add hlam, add_neg_cancel,
      Real.rpow_zero, mul_one]
  have h_lam_split : lam ^ (2 - α) = lam ^ (2 : ℝ) * lam ^ (-α) := by
    rw [← Real.rpow_add hlam, sub_eq_add_neg]
  have h_coeff : μ * ω ^ α = (mR / lam ^ 2) * (ω * lam) ^ α := by
    rw [h_rpow_rel]
    have hlam2 : lam ^ (2 : ℝ) = lam ^ 2 := Real.rpow_two lam
    have hμ_eq : μ = mR / (lam ^ 2 * lam ^ (-α)) := by
      have hmR_ne : mR ≠ 0 := hmR.ne'
      have hlam_ne : lam ≠ 0 := hlam.ne'
      have hlam_neg_ne : lam ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
      rw [← hlam2, ← h_lam_split]
      field_simp at hscale ⊢
      linarith
    rw [hμ_eq]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    have hlam_neg_ne : lam ^ (-α) ≠ 0 := (Real.rpow_pos_of_pos hlam _).ne'
    field_simp
  have h_rpow_succ : (ω * lam) ^ (α + 1) = (ω * lam) ^ α * (ω * lam) := by
    rw [Real.rpow_add hω_lam_pos, Real.rpow_one]
  rw [h_coeff, h_rpow_succ]
  have hmR_ne : mR ≠ 0 := hmR.ne'
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hden_pos : 0 < ((ω * lam) ^ α * Real.cos (α * Real.pi / 2) - (ω * lam) ^ 2) ^ 2 +
      ((ω * lam) ^ α * Real.sin (α * Real.pi / 2)) ^ 2 := by
    have : 0 < ((ω * lam) ^ α * Real.sin (α * Real.pi / 2)) ^ 2 := by positivity
    linarith [sq_nonneg ((ω * lam) ^ α * Real.cos (α * Real.pi / 2) - (ω * lam) ^ 2)]
  have hden_ne : ((ω * lam) ^ α * Real.cos (α * Real.pi / 2) - (ω * lam) ^ 2) ^ 2 +
      ((ω * lam) ^ α * Real.sin (α * Real.pi / 2)) ^ 2 ≠ 0 := hden_pos.ne'
  have hden_orig_ne :
      (mR / lam ^ 2 * (ω * lam) ^ α * Real.cos (α * Real.pi / 2) - mR * ω ^ 2) ^ 2 +
        (mR / lam ^ 2 * (ω * lam) ^ α * Real.sin (α * Real.pi / 2)) ^ 2 ≠ 0 := by
    have : 0 < (mR / lam ^ 2 * (ω * lam) ^ α * Real.sin (α * Real.pi / 2)) ^ 2 := by positivity
    linarith [sq_nonneg
      (mR / lam ^ 2 * (ω * lam) ^ α * Real.cos (α * Real.pi / 2) - mR * ω ^ 2)]
  dsimp only [lam] at *
  field_simp

/-- Elastic-spring boundary (`α = 0`, `μ_0 ≠ m_R ω²`, Eqs. (52), (60)): at `α = 0`, `G(ω)` is
purely real and non-zero, so the complex dynamic fluidity `φ(ω) = iω / (μ_0 - m_R ω²)` is
purely imaginary and its real part vanishes. -/
theorem springpotInerterFluidity_re_zero {μ mR ω : ℝ} (hres : μ ≠ mR * ω ^ 2) :
    (complexDynamicFluidity (springpotInerterModulus μ mR 0) ω).re = 0 := by
  have hden : ((μ - mR * ω ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hres)
  have hφ : complexDynamicFluidity (springpotInerterModulus μ mR 0) ω =
      Complex.I * ((ω / (μ - mR * ω ^ 2) : ℝ) : ℂ) := by
    rw [complexDynamicFluidity_def, springpotInerterModulus_zero, Complex.ofReal_div]
    field_simp [hden]
  rw [hφ]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self]

/-- Closed-form power spectral density of Brownian motion in a subdiffusive material modeled
with a Scott Blair springpot (Eq. (62)). -/
theorem springpotInerterPSD_eq (N : ℕ) (kB T : ℝ) {R μ α m ω : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hα0 : 0 < α) (hα2 : α < 2) (hm : 0 < m) (hω : 0 < ω) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (springpotInerterModulus μ (distributedInertance m R) α)) ω =
      ((N * kB * T) / (3 * Real.pi * R)) *
        (1 / (μ * (distributedInertance m R) ^ (1 - α)) ^ (1 / (2 - α))) *
        (((ω * springpotCharacteristicTime (distributedInertance m R) μ α) ^ (1 + α) *
            Real.sin (α * Real.pi / 2)) /
          (((ω * springpotCharacteristicTime (distributedInertance m R) μ α) ^ α *
              Real.cos (α * Real.pi / 2) -
            (ω * springpotCharacteristicTime (distributedInertance m R) μ α) ^ 2) ^ 2 +
            ((ω * springpotCharacteristicTime (distributedInertance m R) μ α) ^ α *
              Real.sin (α * Real.pi / 2)) ^ 2)) := by
  have hmR : 0 < distributedInertance m R := by
    rw [distributedInertance_def]; positivity
  rw [brownianPSDFromFluidity_def, springpotInerterFluidity_re hμ hmR hα0 hα2 hω,
    (springpotCharacteristicTime_identity hmR hμ hα2).2, add_comm (1 : ℝ) α]
  ring

/-- Newtonian viscous specialization (`α = 1`, `μ₁ = η`, lines 1160–1166): the subdiffusive
power spectral density Eq. (62) reduces to the memoryless viscous fluid PSD Eq. (15). -/
theorem springpotInerterPSD_one (N : ℕ) (kB T : ℝ) {R η m ω : ℝ}
    (hR : 0 < R) (hη : 0 < η) (hm : 0 < m) (hω : 0 < ω) :
    brownianPSDFromFluidity N kB T R
        (complexDynamicFluidity (springpotInerterModulus η (distributedInertance m R) 1)) ω =
      viscousFluidPSD N kB T R η (dissipationTime m R η) ω := by
  rw [springpotInerterPSD_eq N kB T hR hη zero_lt_one one_lt_two hm hω, viscousFluidPSD_def]
  have hlam : springpotCharacteristicTime (distributedInertance m R) η 1 =
      dissipationTime m R η := by
    rw [springpotCharacteristicTime_def, distributedInertance_div_viscosity]
    norm_num
  have hpref : (η * (distributedInertance m R) ^ (1 - (1 : ℝ))) ^ (1 / (2 - (1 : ℝ))) = η := by
    norm_num
  have hsin : Real.sin (1 * Real.pi / 2) = 1 := by
    rw [one_mul, Real.sin_pi_div_two]
  have hcos : Real.cos (1 * Real.pi / 2) = 0 := by
    rw [one_mul, Real.cos_pi_div_two]
  rw [hlam, hpref, hsin, hcos]
  norm_num
  have hτ : 0 < dissipationTime m R η := by rw [dissipationTime_def]; positivity
  have hx : ω * dissipationTime m R η ≠ 0 := mul_ne_zero hω.ne' hτ.ne'
  have hfrac : (ω * dissipationTime m R η) ^ 2 /
      (((ω * dissipationTime m R η) ^ 2) ^ 2 + (ω * dissipationTime m R η) ^ 2) =
      1 / (1 + (ω * dissipationTime m R η) ^ 2) := by
    field_simp
    ring
  rw [hfrac]
  ring

end Papers.arxiv_2602_02297
