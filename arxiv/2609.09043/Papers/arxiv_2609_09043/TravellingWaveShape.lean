module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Falcó, Rebecca M. Crossley, Martina
   Conte, Tommaso Lorenzi, "Speed and stability of segregated waves in a pressure-based model of
   heterogeneous cell populations", arXiv:2609.09043 (v1), https://arxiv.org/abs/2609.09043.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shape of One-Dimensional Segregated Travelling Waves

This module formalizes the barotropic pressure laws, pressure-dependent net growth kinetics, and
the analytical construction of one-dimensional segregated travelling wave profiles in the
two-population reaction-cross-diffusion model.

## Main declarations

* `BarotropicPressureLaw`: monotone density-based pressure relation `P(ρ)` with `P(0) = 0` and
  `P'(ρ) > 0` for `ρ > 0`, bundled with its inverse `P⁻¹` on `[0, ∞)`.
* `NetGrowthKinetics`: pressure-dependent net proliferation rate `G(p)` with homeostatic pressure
  `pBar > 0`, `G(pBar) = 0`, `G(p) > 0` on `[0, pBar)`, and `G'(p) < 0` on `(0, pBar)`.
* `powerLawPressure`, `powerLawPressureLaw`: the stiff power-law pressure
  `P_γ(σ) = ((γ+1)/γ) σ^γ`.
* `SegregatedWaveProfile`: segregated 1D travelling wave `(u, v)` with non-proliferative cells at
  the leading edge `[0, ℓ)` and proliferative cells in `(-∞, 0)`.
* `nonproliferative_pressure_slope`, `nonproliferative_profile_explicit`: explicit linear pressure
  `p(z) = (c/ν)(ℓ - z)` and front profile `v(z) = P⁻¹((c/ν)(ℓ - z))`.
* `interface_conditions_explicit`: continuity of pressure and flux at `z = 0` giving
  `p(0) = (c/ν) ℓ`, `p'(0⁻) = -c/μ`, and `u'(0⁻) = -(c/μ) / P'(u(0⁻))`.
* `powerLaw_mass_width_identity`, `powerLaw_nonproliferative_explicit`: exact power-law front
  width `ℓ_γ`, interface density `ϱ_{c_γ, γ}`, and profile `v_γ(z)`.
* `tendsto_rhoInterface_atTop`, `tendsto_widthPowerLaw_atTop`: incompressible limit `γ → ∞`
  showing `ϱ_{c, γ} → 1` and `ℓ_γ → m_v`.

## Source correspondence

* Section 1 (`eq:p-bmod1pop`, `ass:G`, `eq:full_model`, `ass:pressure`, `eq: pl pressure`).
* Section 2.1 (`sec: travelling wave constructiongp`, Eqs. `eq:TWansatz`–`eq:spec_rho_eq_z`).
* Section 2.2 (`sec: travelling wave constructionplp`,
  Eqs. `def:rhocgamma`–`eq:spec_rho_eq_z_powerlaw`).
* Section 2.3 (`sec: travelling wave constructionplpincomp`, Eq. `eq:incompressible_pressure`).

## Formalization Notes

* None in this section (a minor notation slip in Eq. `eq:incompressible_pressure` writes `c`
  instead of `c_∞` in `p_∞(0) = (c/ν) ℓ_∞`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2609_09043

/-- A monotone barotropic pressure law `P(ρ)` satisfying `P(0) = 0` and `P'(ρ) > 0` for `ρ > 0`,
together with its inverse `P⁻¹` on `[0, ∞)`. -/
structure BarotropicPressureLaw where
  /-- The pressure function `P : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- Zero density gives zero pressure: `P(0) = 0`. -/
  map_zero : toFun 0 = 0
  /-- `P` is continuous on `[0, ∞)`. -/
  continuousOn_nonneg : ContinuousOn toFun (Ici 0)
  /-- `P` is differentiable on `(0, ∞)`. -/
  differentiableOn_pos : DifferentiableOn ℝ toFun (Ioi 0)
  /-- `P'(ρ) > 0` for all `ρ > 0`. -/
  deriv_pos : ∀ {ρ : ℝ}, 0 < ρ → 0 < deriv toFun ρ
  /-- Inverse pressure function `P⁻¹ : ℝ → ℝ` on `[0, ∞)`. -/
  invFun : ℝ → ℝ
  /-- `P⁻¹(0) = 0`. -/
  invFun_zero : invFun 0 = 0
  /-- `P⁻¹(p) > 0` for `p > 0`. -/
  invFun_pos : ∀ {p : ℝ}, 0 < p → 0 < invFun p
  /-- Left inverse identity `P⁻¹(P(ρ)) = ρ` for `ρ ≥ 0`. -/
  left_inv : ∀ {ρ : ℝ}, 0 ≤ ρ → invFun (toFun ρ) = ρ
  /-- Right inverse identity `P(P⁻¹(p)) = p` for `p ≥ 0`. -/
  right_inv : ∀ {p : ℝ}, 0 ≤ p → toFun (invFun p) = p

instance : CoeFun BarotropicPressureLaw (fun _ => ℝ → ℝ) where
  coe := BarotropicPressureLaw.toFun

@[simp]
theorem BarotropicPressureLaw.apply_zero (P : BarotropicPressureLaw) : P 0 = 0 :=
  P.map_zero

@[simp]
theorem BarotropicPressureLaw.invFun_apply_zero (P : BarotropicPressureLaw) : P.invFun 0 = 0 :=
  P.invFun_zero

@[simp]
theorem BarotropicPressureLaw.left_inv_apply (P : BarotropicPressureLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    P.invFun (P ρ) = ρ :=
  P.left_inv hρ

@[simp]
theorem BarotropicPressureLaw.right_inv_apply (P : BarotropicPressureLaw) {p : ℝ} (hp : 0 ≤ p) :
    P (P.invFun p) = p :=
  P.right_inv hp

/-- `P` is strictly increasing on `[0, ∞)`. -/
theorem BarotropicPressureLaw.strictMonoOn_nonneg (P : BarotropicPressureLaw) :
    StrictMonoOn P (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) P.continuousOn_nonneg fun x hx => ?_
  rw [interior_Ici] at hx
  exact P.deriv_pos hx

/-- `P(ρ) > 0` for `ρ > 0`. -/
theorem BarotropicPressureLaw.pos_of_pos (P : BarotropicPressureLaw) {ρ : ℝ} (hρ : 0 < ρ) :
    0 < P ρ := by
  rw [← P.map_zero]
  exact P.strictMonoOn_nonneg (le_refl 0) hρ.le hρ

/-- `P(ρ) ≥ 0` for `ρ ≥ 0`. -/
theorem BarotropicPressureLaw.nonneg_of_nonneg (P : BarotropicPressureLaw) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ≤ P ρ := by
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · simp
  · exact (P.pos_of_pos hpos).le

/-- `P⁻¹(p) ≥ 0` for `p ≥ 0`. -/
theorem BarotropicPressureLaw.invFun_nonneg (P : BarotropicPressureLaw) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ P.invFun p := by
  rcases eq_or_lt_of_le hp with rfl | hpos
  · simp
  · exact (P.invFun_pos hpos).le

/-- Pressure-dependent net cell growth rate `G(p)` with homeostatic pressure `pBar > 0`,
satisfying `G(pBar) = 0`, `G(p) > 0` on `[0, pBar)`, and `G'(p) < 0` on `(0, pBar)`. -/
structure NetGrowthKinetics where
  /-- The net growth rate function `G : ℝ → ℝ`. -/
  toFun : ℝ → ℝ
  /-- The homeostatic pressure `p̄ > 0` at which proliferation arrests. -/
  homeostaticPressure : ℝ
  /-- Positivity of the homeostatic pressure. -/
  homeostaticPressure_pos : 0 < homeostaticPressure
  /-- `G(p̄) = 0`. -/
  map_homeostatic : toFun homeostaticPressure = 0
  /-- `G(p) > 0` for `0 ≤ p < p̄`. -/
  pos_of_lt : ∀ {p : ℝ}, 0 ≤ p → p < homeostaticPressure → 0 < toFun p
  /-- `G` is continuous on `[0, p̄]`. -/
  continuousOn : ContinuousOn toFun (Icc 0 homeostaticPressure)
  /-- `G` is differentiable on `(0, p̄)`. -/
  differentiableOn : DifferentiableOn ℝ toFun (Ioo 0 homeostaticPressure)
  /-- `G'(p) < 0` for `0 < p < p̄`. -/
  deriv_neg : ∀ {p : ℝ}, p ∈ Ioo 0 homeostaticPressure → deriv toFun p < 0

instance : CoeFun NetGrowthKinetics (fun _ => ℝ → ℝ) where
  coe := NetGrowthKinetics.toFun

@[simp]
theorem NetGrowthKinetics.apply_homeostatic (G : NetGrowthKinetics) :
    G G.homeostaticPressure = 0 :=
  G.map_homeostatic

/-- `G` is strictly decreasing on `[0, p̄]`. -/
theorem NetGrowthKinetics.strictAntiOn (G : NetGrowthKinetics) :
    StrictAntiOn G (Icc 0 G.homeostaticPressure) := by
  have hmono : StrictMonoOn (fun p => -G p) (Icc 0 G.homeostaticPressure) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 G.homeostaticPressure) G.continuousOn.neg
      fun x hx => ?_
    rw [interior_Icc] at hx
    have hdiff : DifferentiableAt ℝ G x :=
      (G.differentiableOn x hx).differentiableAt (Ioo_mem_nhds hx.1 hx.2)
    have hneg : HasDerivAt (fun p => -G p) (-deriv G x) x := hdiff.hasDerivAt.neg
    rw [hneg.deriv]
    linarith [G.deriv_neg hx]
  intro a ha b hb hab
  linarith [hmono ha hb hab]

/-- Power-law barotropic pressure `P_γ(σ) = ((γ + 1) / γ) σ^γ` for `γ ≥ 1`. -/
def powerLawPressure (γ σ : ℝ) : ℝ :=
  ((γ + 1) / γ) * σ ^ γ

theorem powerLawPressure_def (γ σ : ℝ) :
    powerLawPressure γ σ = ((γ + 1) / γ) * σ ^ γ := by
  unfold powerLawPressure; rfl

/-- Inverse of the power-law pressure: `P_γ⁻¹(p) = ((γ / (γ + 1)) p)^(1 / γ)`. -/
def powerLawPressureInv (γ p : ℝ) : ℝ :=
  ((γ / (γ + 1)) * p) ^ (1 / γ)

theorem powerLawPressureInv_def (γ p : ℝ) :
    powerLawPressureInv γ p = ((γ / (γ + 1)) * p) ^ (1 / γ) := by
  unfold powerLawPressureInv; rfl

/-- `powerLawPressure γ` satisfies all axioms of `BarotropicPressureLaw` for `γ ≥ 1`. -/
def powerLawPressureLaw (γ : ℝ) (hγ : 1 ≤ γ) : BarotropicPressureLaw where
  toFun := powerLawPressure γ
  map_zero := by
    have hγ0 : γ ≠ 0 := by linarith
    simp [powerLawPressure_def, Real.zero_rpow hγ0]
  continuousOn_nonneg := by
    unfold powerLawPressure
    exact continuousOn_const.mul
      (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr (by linarith))
  differentiableOn_pos := by
    unfold powerLawPressure
    intro x hx
    exact ((differentiableAt_id.rpow_const (Or.inl hx.ne')).const_mul _).differentiableWithinAt
  deriv_pos := by
    intro ρ hρ
    have hγ0 : γ ≠ 0 := by linarith
    have hderiv : HasDerivAt (powerLawPressure γ) (((γ + 1) / γ) * (γ * ρ ^ (γ - 1))) ρ := by
      unfold powerLawPressure
      exact (Real.hasDerivAt_rpow_const (Or.inl hρ.ne')).const_mul ((γ + 1) / γ)
    rw [hderiv.deriv]
    have hsimp : ((γ + 1) / γ) * (γ * ρ ^ (γ - 1)) = (γ + 1) * ρ ^ (γ - 1) := by
      field_simp [hγ0]
    rw [hsimp]
    positivity
  invFun := powerLawPressureInv γ
  invFun_zero := by
    have hinv0 : γ⁻¹ ≠ 0 := inv_ne_zero (by linarith)
    simp [powerLawPressureInv_def, Real.zero_rpow hinv0]
  invFun_pos := by
    intro p hp
    unfold powerLawPressureInv
    have hγpos : 0 < γ := by linarith
    have h1pos : 0 < γ + 1 := by linarith
    positivity
  left_inv := by
    intro ρ hρ
    unfold powerLawPressureInv powerLawPressure
    have hγpos : 0 < γ := by linarith
    have h1pos : 0 < γ + 1 := by linarith
    have hcancel : (γ / (γ + 1)) * (((γ + 1) / γ) * ρ ^ γ) = ρ ^ γ := by
      field_simp [hγpos.ne', h1pos.ne']
    rw [hcancel, ← Real.rpow_mul hρ, mul_one_div_cancel hγpos.ne', Real.rpow_one]
  right_inv := by
    intro p hp
    unfold powerLawPressureInv powerLawPressure
    have hγpos : 0 < γ := by linarith
    have h1pos : 0 < γ + 1 := by linarith
    have hbase : 0 ≤ (γ / (γ + 1)) * p := by positivity
    rw [← Real.rpow_mul hbase, one_div_mul_cancel hγpos.ne', Real.rpow_one]
    field_simp [hγpos.ne', h1pos.ne']

/-- Prototype linear logistic growth kinetics `G(p) = α (1 - p / p̄)` with `α > 0` and `p̄ > 0`. -/
def logisticGrowthKinetics (α pBar : ℝ) (hα : 0 < α) (hpBar : 0 < pBar) : NetGrowthKinetics where
  toFun p := α * (1 - p / pBar)
  homeostaticPressure := pBar
  homeostaticPressure_pos := hpBar
  map_homeostatic := by simp [div_self hpBar.ne']
  pos_of_lt := by
    intro p _ hp
    have hdiv : p / pBar < 1 := (div_lt_one hpBar).mpr hp
    nlinarith
  continuousOn := by fun_prop
  differentiableOn := by
    intro x _
    exact (((differentiableAt_id.div_const pBar).const_sub 1).const_mul α).differentiableWithinAt
  deriv_neg := by
    intro p _
    have hd : HasDerivAt (fun q => α * (1 - q / pBar)) (-α / pBar) p := by
      refine (((hasDerivAt_id' p).div_const pBar).const_sub 1).const_mul α |>.congr_deriv ?_
      field_simp [hpBar.ne']
    rw [hd.deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hα) hpBar

@[simp]
theorem logisticGrowthKinetics_apply (α pBar : ℝ) (hα : 0 < α) (hpBar : 0 < pBar) (p : ℝ) :
    (logisticGrowthKinetics α pBar hα hpBar) p = α * (1 - p / pBar) := by
  unfold logisticGrowthKinetics; rfl

/-- A one-dimensional segregated travelling wave `(u, v)` of speed `c > 0`, front width `ℓ > 0`,
mobilities `μ, ν > 0`, and non-proliferative mass `m_v > 0` for pressure law `P` and growth rate
`G`. One-sided slopes at the interface `z = 0` are recorded via `HasDerivWithinAt` on `[0, ∞)` and
limit relations so corner derivatives are handled without totalization ambiguity. -/
structure SegregatedWaveProfile (P : BarotropicPressureLaw) (G : NetGrowthKinetics) where
  /-- Proliferative cell density profile `u(z)`. -/
  u : ℝ → ℝ
  /-- Non-proliferative cell density profile `v(z)`. -/
  v : ℝ → ℝ
  /-- Cellular pressure profile `p(z)`. -/
  p : ℝ → ℝ
  /-- Travelling wave speed `c > 0`. -/
  c : ℝ
  c_pos : 0 < c
  /-- Width `ℓ > 0` of the non-proliferative front `[0, ℓ)`. -/
  width : ℝ
  width_pos : 0 < width
  /-- Proliferative cell mobility `μ > 0`. -/
  mu : ℝ
  mu_pos : 0 < mu
  /-- Non-proliferative cell mobility `ν > 0`. -/
  nu : ℝ
  nu_pos : 0 < nu
  /-- Total mass `m_v > 0` of non-proliferative cells. -/
  massV : ℝ
  massV_pos : 0 < massV
  /-- `u(z) > 0` in the proliferative region `(-∞, 0)`. -/
  u_pos_left : ∀ {z : ℝ}, z < 0 → 0 < u z
  /-- `v(z) = 0` for `z < 0`. -/
  v_eq_zero_left : ∀ {z : ℝ}, z < 0 → v z = 0
  /-- `u(z) = 0` for `z ≥ 0`. -/
  u_eq_zero_right : ∀ {z : ℝ}, 0 ≤ z → u z = 0
  /-- `v(z) > 0` in the front region `[0, ℓ)`. -/
  v_pos_front : ∀ {z : ℝ}, 0 ≤ z → z < width → 0 < v z
  /-- `v(z) = 0` ahead of the front `z ≥ ℓ`. -/
  v_eq_zero_ahead : ∀ {z : ℝ}, width ≤ z → v z = 0
  /-- Continuity of `v` on `[0, ℓ]`. -/
  v_continuousOn_front : ContinuousOn v (Icc 0 width)
  /-- Mass conservation `∫_0^ℓ v(z) dz = m_v`. -/
  mass_conservation : ∫ z in (0 : ℝ)..width, v z = massV
  /-- Barotropic pressure `p(z) = P(u(z))` on `(-∞, 0)`. -/
  pressure_left : ∀ {z : ℝ}, z < 0 → p z = P (u z)
  /-- Barotropic pressure `p(z) = P(v(z))` on `[0, ℓ]`. -/
  pressure_front : ∀ {z : ℝ}, 0 ≤ z → z ≤ width → p z = P (v z)
  /-- `p` is continuous on `[0, ℓ]`. -/
  p_continuousOn_front : ContinuousOn p (Icc 0 width)
  /-- `p` is differentiable on `(0, ℓ)`. -/
  p_differentiableOn_front : DifferentiableOn ℝ p (Ioo 0 width)
  /-- Integrated non-proliferative transport equation `c v + ν v p' = 0` on `(0, ℓ)`. -/
  flux_v_const_front : ∀ {z : ℝ}, z ∈ Ioo 0 width → c * v z + nu * v z * deriv p z = 0
  /-- Left limit of `u` at `z = 0⁻`. -/
  uLeftZero : ℝ
  uLeftZero_pos : 0 < uLeftZero
  tendsto_u_left_zero : Tendsto u (𝓝[<] 0) (𝓝 uLeftZero)
  /-- Left derivative `u'(0⁻)` at the interface. -/
  uLeftDerivZero : ℝ
  /-- Left derivative `p'(0⁻)` at the interface. -/
  pLeftDerivZero : ℝ
  /-- Right derivative `p'(0⁺)` at the interface. -/
  pRightDerivZero : ℝ
  hasDerivWithinAt_p_right_zero : HasDerivWithinAt p pRightDerivZero (Ici 0) 0
  /-- Continuity of pressure across `z = 0`: `p(0⁻) = p(0⁺)`. -/
  interface_pressure_cont : Tendsto p (𝓝[<] 0) (𝓝 (p 0))
  /-- Continuity of normal Darcy velocity across `z = 0`: `μ p'(0⁻) = ν p'(0⁺)`. -/
  interface_flux_cont : mu * pLeftDerivZero = nu * pRightDerivZero
  /-- Chain rule at `z = 0⁻`: `p'(0⁻) = P'(u(0⁻)) u'(0⁻)`. -/
  interface_chain_rule : pLeftDerivZero = deriv P uLeftZero * uLeftDerivZero

/-- On `(0, ℓ)`, the pressure gradient in the non-proliferative front is constant:
`p'(z) = -c / ν` (`eq:poell`). -/
theorem nonproliferative_pressure_slope {P : BarotropicPressureLaw} {G : NetGrowthKinetics}
    (W : SegregatedWaveProfile P G) {z : ℝ} (hz : z ∈ Ioo 0 W.width) :
    deriv W.p z = -W.c / W.nu := by
  have hvpos : 0 < W.v z := W.v_pos_front hz.1.le hz.2
  have heq := W.flux_v_const_front hz
  have hnu : W.nu ≠ 0 := W.nu_pos.ne'
  have hv0 : W.v z ≠ 0 := hvpos.ne'
  have h1 : W.v z * (W.c + W.nu * deriv W.p z) = 0 := by linarith
  have h2 : W.c + W.nu * deriv W.p z = 0 := (mul_eq_zero.mp h1).resolve_left hv0
  field_simp [hnu]
  linarith

/-- Explicit linear pressure profile across the non-proliferative front `[0, ℓ]`:
`p(z) = (c / ν) (ℓ - z)` (`eq:eta_explicit`). -/
theorem nonproliferative_pressure_explicit {P : BarotropicPressureLaw} {G : NetGrowthKinetics}
    (W : SegregatedWaveProfile P G) {z : ℝ} (hz0 : 0 ≤ z) (hzℓ : z ≤ W.width) :
    W.p z = (W.c / W.nu) * (W.width - z) := by
  have hplen : W.p W.width = 0 := by
    rw [W.pressure_front W.width_pos.le (le_refl _), W.v_eq_zero_ahead (le_refl _), P.apply_zero]
  have hcont : ContinuousOn W.p (Icc z W.width) :=
    W.p_continuousOn_front.mono (Icc_subset_Icc_left hz0)
  have hderiv : ∀ x ∈ Ioo z W.width, HasDerivAt W.p (-W.c / W.nu) x := by
    intro x hx
    have hx' : x ∈ Ioo 0 W.width := ⟨lt_of_le_of_lt hz0 hx.1, hx.2⟩
    rw [← nonproliferative_pressure_slope W hx']
    exact (DifferentiableWithinAt.differentiableAt (W.p_differentiableOn_front x hx')
      (Ioo_mem_nhds hx'.1 hx'.2)).hasDerivAt
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hzℓ hcont hderiv
    intervalIntegrable_const
  rw [intervalIntegral.integral_const, smul_eq_mul, hplen] at hint
  have hnu : W.nu ≠ 0 := W.nu_pos.ne'
  field_simp [hnu] at hint ⊢
  linarith

/-- Explicit profile of the non-proliferative cell density `v(z)` on `ℝ` and mass-width integral
equation (`eq:eta_explicit` and `eq:ellgenericPi`). -/
theorem nonproliferative_profile_explicit {P : BarotropicPressureLaw} {G : NetGrowthKinetics}
    (W : SegregatedWaveProfile P G) :
    (∀ z ∈ Icc 0 W.width, W.v z = P.invFun ((W.c / W.nu) * (W.width - z))) ∧
      (∀ z, z < 0 ∨ W.width < z → W.v z = 0) ∧
      (∫ z in (0 : ℝ)..W.width, P.invFun ((W.c / W.nu) * (W.width - z))) = W.massV := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have hvnonneg : 0 ≤ W.v z := by
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · rw [W.v_eq_zero_ahead (le_refl _)]
      · exact (W.v_pos_front hz.1 hlt).le
    rw [← P.left_inv_apply hvnonneg, ← W.pressure_front hz.1 hz.2,
      nonproliferative_pressure_explicit W hz.1 hz.2]
  · intro z hz
    rcases hz with hlt | hgt
    · exact W.v_eq_zero_left hlt
    · exact W.v_eq_zero_ahead hgt.le
  · rw [← W.mass_conservation]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le W.width_pos.le] at hz
    have hvnonneg : 0 ≤ W.v z := by
      rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · rw [W.v_eq_zero_ahead (le_refl _)]
      · exact (W.v_pos_front hz.1 hlt).le
    rw [← P.left_inv_apply hvnonneg, ← W.pressure_front hz.1 hz.2,
      nonproliferative_pressure_explicit W hz.1 hz.2]

/-- Interface conditions at `z = 0` (`eq:propinterfp` and `eq:spec_rho_eq_z`):
`p(0) = (c/ν) ℓ`, `p'(0⁺) = -c/ν`, `p'(0⁻) = -c/μ`, `u(0⁻) = P⁻¹((c/ν) ℓ)`, and
`u'(0⁻) = -(c/μ) / P'(u(0⁻))`. -/
theorem interface_conditions_explicit {P : BarotropicPressureLaw} {G : NetGrowthKinetics}
    (W : SegregatedWaveProfile P G) :
    W.p 0 = (W.c / W.nu) * W.width ∧
      W.pRightDerivZero = -W.c / W.nu ∧
      W.pLeftDerivZero = -W.c / W.mu ∧
      W.uLeftZero = P.invFun ((W.c / W.nu) * W.width) ∧
      W.uLeftDerivZero = (-W.c / W.mu) / deriv P W.uLeftZero := by
  have hp0 : W.p 0 = (W.c / W.nu) * W.width := by
    simpa using nonproliferative_pressure_explicit W (le_refl 0) W.width_pos.le
  have hpR : W.pRightDerivZero = -W.c / W.nu := by
    have hlin :
        HasDerivWithinAt (fun z => (W.c / W.nu) * (W.width - z)) (-W.c / W.nu) (Ici 0) 0 := by
      have hd : HasDerivAt (fun z => (W.c / W.nu) * (W.width - z)) (-W.c / W.nu) 0 := by
        refine (((hasDerivAt_id' (0 : ℝ)).const_sub W.width).const_mul (W.c / W.nu)).congr_deriv ?_
        ring
      exact hd.hasDerivWithinAt
    have hcongr : EqOn W.p (fun z => (W.c / W.nu) * (W.width - z)) (Icc 0 W.width) :=
      fun z hz => nonproliferative_pressure_explicit W hz.1 hz.2
    have hmem : Icc (0 : ℝ) W.width ∈ 𝓝[≥] (0 : ℝ) := Icc_mem_nhdsGE W.width_pos
    have h1 := W.hasDerivWithinAt_p_right_zero.congr_of_eventuallyEq
      (eventuallyEq_of_mem hmem hcongr.symm) (by simpa using hp0.symm)
    exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ h1 hlin
  have hpL : W.pLeftDerivZero = -W.c / W.mu := by
    have hflux := W.interface_flux_cont
    rw [hpR] at hflux
    have hmu : W.mu ≠ 0 := W.mu_pos.ne'
    have hnu : W.nu ≠ 0 := W.nu_pos.ne'
    field_simp [hmu, hnu] at hflux ⊢
    linarith
  have hu0 : W.uLeftZero = P.invFun ((W.c / W.nu) * W.width) := by
    have ht1 : Tendsto W.p (𝓝[<] 0) (𝓝 (P W.uLeftZero)) := by
      have hcontAt : ContinuousAt P W.uLeftZero :=
        (DifferentiableWithinAt.differentiableAt
          (P.differentiableOn_pos W.uLeftZero W.uLeftZero_pos)
          (Ioi_mem_nhds W.uLeftZero_pos)).continuousAt
      refine (hcontAt.tendsto.comp W.tendsto_u_left_zero).congr' ?_
      exact eventually_nhdsWithin_of_forall fun z hz => (W.pressure_left hz).symm
    have hp0eq : P W.uLeftZero = W.p 0 := tendsto_nhds_unique ht1 W.interface_pressure_cont
    rw [← hp0, ← hp0eq, P.left_inv_apply W.uLeftZero_pos.le]
  have huL : W.uLeftDerivZero = (-W.c / W.mu) / deriv P W.uLeftZero := by
    have hcr := W.interface_chain_rule
    rw [hpL] at hcr
    have hdpos : deriv P W.uLeftZero ≠ 0 := (P.deriv_pos W.uLeftZero_pos).ne'
    exact eq_div_of_mul_eq hdpos (by linarith)
  exact ⟨hp0, hpR, hpL, hu0, huL⟩

/-- Interface cell density `ϱ_{c_γ, γ} = (m_{v_γ} c_γ / ν)^{1 / (γ + 1)}` (`def:rhocgamma`). -/
def rhoInterface (c γ ν mV : ℝ) : ℝ :=
  (mV * c / ν) ^ (1 / (γ + 1))

theorem rhoInterface_def (c γ ν mV : ℝ) :
    rhoInterface c γ ν mV = (mV * c / ν) ^ (1 / (γ + 1)) := by
  unfold rhoInterface; rfl

/-- Explicit non-proliferative front width `ℓ_γ = ((γ+1)/γ) (ν/c_γ)^{1/(γ+1)} m_{v_γ}^{γ/(γ+1)}`
under the power-law pressure `P_γ` (`eq:ell_explicit_powerlaw`). -/
def widthPowerLaw (c γ ν mV : ℝ) : ℝ :=
  ((γ + 1) / γ) * (ν / c) ^ (1 / (γ + 1)) * mV ^ (γ / (γ + 1))

theorem widthPowerLaw_def (c γ ν mV : ℝ) :
    widthPowerLaw c γ ν mV = ((γ + 1) / γ) * (ν / c) ^ (1 / (γ + 1)) * mV ^ (γ / (γ + 1)) := by
  unfold widthPowerLaw; rfl

/-- Helper integral `∫_0^ℓ x^p dx = ℓ^(p + 1) / (p + 1)` for `ℓ > 0` and `p > 0`. -/
private theorem integral_rpow_zero_to_pos {ℓ p : ℝ} (hℓ : 0 < ℓ) (hp : 0 < p) :
    (∫ x in (0 : ℝ)..ℓ, x ^ p) = ℓ ^ (p + 1) / (p + 1) := by
  have hp1 : 0 < p + 1 := by linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ (p + 1) / (p + 1)) (Icc 0 ℓ) :=
    (continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hp1.le).div_const _
  have hderiv : ∀ x ∈ Ioo 0 ℓ, HasDerivAt (fun t : ℝ => t ^ (p + 1) / (p + 1)) (x ^ p) x := by
    intro x hx
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).div_const (p + 1)).congr_deriv ?_
    have hsub : p + 1 - 1 = p := by ring
    rw [hsub]
    field_simp [hp1.ne']
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 ℓ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hℓ.le]
    exact continuous_id.continuousOn.rpow_const fun _ _ => Or.inr hp.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hℓ.le hcont hderiv hint
  rw [hftc, Real.zero_rpow hp1.ne', zero_div, sub_zero]

/-- Exact power-law mass-width relation (`eq:ell_explicit_powerlaw`):
`∫_0^ℓ P_γ⁻¹((c/ν)(ℓ - z)) dz = (γ/(γ+1))^{(γ+1)/γ} ℓ^{(γ+1)/γ} (c/ν)^{1/γ}`,
and equality with `m_v` holds if and only if `ℓ = widthPowerLaw c γ ν m_v`. -/
theorem powerLaw_mass_width_identity {c γ ν ℓ mV : ℝ}
    (hc : 0 < c) (hγ : 1 ≤ γ) (hν : 0 < ν) (hℓ : 0 < ℓ) (hmV : 0 < mV) :
    (∫ z in (0 : ℝ)..ℓ, powerLawPressureInv γ ((c / ν) * (ℓ - z))) =
      (γ / (γ + 1)) ^ ((γ + 1) / γ) * ℓ ^ ((γ + 1) / γ) * (c / ν) ^ (1 / γ) ∧
    ((∫ z in (0 : ℝ)..ℓ, powerLawPressureInv γ ((c / ν) * (ℓ - z))) = mV ↔
      ℓ = widthPowerLaw c γ ν mV) := by
  have hγpos : 0 < γ := by linarith
  have h1pos : 0 < γ + 1 := by linarith
  have hA : 0 < (γ / (γ + 1)) * (c / ν) := by positivity
  have hint_eq : (∫ z in (0 : ℝ)..ℓ, powerLawPressureInv γ ((c / ν) * (ℓ - z))) =
      ((γ / (γ + 1)) * (c / ν)) ^ (1 / γ) * ∫ z in (0 : ℝ)..ℓ, (ℓ - z) ^ (1 / γ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz => ?_
    rw [uIcc_of_le hℓ.le] at hz
    unfold powerLawPressureInv
    have h1 : (γ / (γ + 1)) * ((c / ν) * (ℓ - z)) = ((γ / (γ + 1)) * (c / ν)) * (ℓ - z) := by
      ring
    rw [h1, Real.mul_rpow hA.le (sub_nonneg.mpr hz.2)]
  have hpow_int :
      (∫ z in (0 : ℝ)..ℓ, (ℓ - z) ^ (1 / γ)) = ℓ ^ ((γ + 1) / γ) / ((γ + 1) / γ) := by
    have hcomp :=
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ (1 / γ)) ℓ (a := 0) (b := ℓ)
    simp only [sub_zero, sub_self] at hcomp
    rw [hcomp, integral_rpow_zero_to_pos hℓ (by positivity)]
    have h1g : 1 / γ + 1 = (γ + 1) / γ := by field_simp [hγpos.ne']; ring
    rw [h1g]
  have hval : (∫ z in (0 : ℝ)..ℓ, powerLawPressureInv γ ((c / ν) * (ℓ - z))) =
      (γ / (γ + 1)) ^ ((γ + 1) / γ) * ℓ ^ ((γ + 1) / γ) * (c / ν) ^ (1 / γ) := by
    rw [hint_eq, hpow_int, Real.mul_rpow (by positivity) (by positivity)]
    have hdiv : (γ / (γ + 1)) ^ (1 / γ) / ((γ + 1) / γ) = (γ / (γ + 1)) ^ ((γ + 1) / γ) := by
      have hinv : ((γ + 1) / γ)⁻¹ = γ / (γ + 1) := by field_simp [hγpos.ne', h1pos.ne']
      rw [div_eq_mul_inv, hinv, ← Real.rpow_add_one (by positivity)]
      congr 1
      field_simp [hγpos.ne']
      ring
    calc
      (γ / (γ + 1)) ^ (1 / γ) * (c / ν) ^ (1 / γ) * (ℓ ^ ((γ + 1) / γ) / ((γ + 1) / γ))
          = ((γ / (γ + 1)) ^ (1 / γ) / ((γ + 1) / γ)) * ℓ ^ ((γ + 1) / γ) * (c / ν) ^ (1 / γ) := by
            ring
      _ = (γ / (γ + 1)) ^ ((γ + 1) / γ) * ℓ ^ ((γ + 1) / γ) * (c / ν) ^ (1 / γ) := by
            rw [hdiv]
  refine ⟨hval, ?_⟩
  rw [hval]
  constructor
  · intro hm
    have hpow := congrArg (fun x : ℝ => x ^ (γ / (γ + 1))) hm
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hℓ.le,
      ← Real.rpow_mul (by positivity)] at hpow
    have h1 : ((γ + 1) / γ) * (γ / (γ + 1)) = 1 := by field_simp [hγpos.ne', h1pos.ne']
    have h2 : (1 / γ) * (γ / (γ + 1)) = 1 / (γ + 1) := by field_simp [hγpos.ne', h1pos.ne']
    rw [h1, h2, Real.rpow_one, Real.rpow_one] at hpow
    have hinv_c : ((c / ν) ^ (1 / (γ + 1)))⁻¹ = (ν / c) ^ (1 / (γ + 1)) := by
      rw [← Real.inv_rpow (by positivity), inv_div]
    have hinv_g : (γ / (γ + 1))⁻¹ = (γ + 1) / γ := by field_simp [hγpos.ne', h1pos.ne']
    calc
      ℓ = ((γ / (γ + 1)) * ℓ * (c / ν) ^ (1 / (γ + 1))) * (γ / (γ + 1))⁻¹ *
            ((c / ν) ^ (1 / (γ + 1)))⁻¹ := by
          field_simp [hγpos.ne', h1pos.ne', (Real.rpow_pos_of_pos (by positivity) _).ne']
      _ = mV ^ (γ / (γ + 1)) * ((γ + 1) / γ) * (ν / c) ^ (1 / (γ + 1)) := by
          rw [hpow, hinv_g, hinv_c]
      _ = widthPowerLaw c γ ν mV := by
          unfold widthPowerLaw; ring
  · intro hℓeq
    rw [hℓeq]
    unfold widthPowerLaw
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity)]
    have h1 : (1 / (γ + 1)) * ((γ + 1) / γ) = 1 / γ := by field_simp [hγpos.ne', h1pos.ne']
    have h2 : (γ / (γ + 1)) * ((γ + 1) / γ) = 1 := by field_simp [hγpos.ne', h1pos.ne']
    rw [h1, h2, Real.rpow_one]
    have hcancel_g : (γ / (γ + 1)) ^ ((γ + 1) / γ) * ((γ + 1) / γ) ^ ((γ + 1) / γ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hmul : (γ / (γ + 1)) * ((γ + 1) / γ) = 1 := by field_simp [hγpos.ne', h1pos.ne']
      rw [hmul, Real.one_rpow]
    have hcancel_c : (ν / c) ^ (1 / γ) * (c / ν) ^ (1 / γ) = 1 := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      have hmul : (ν / c) * (c / ν) = 1 := by field_simp [hc.ne', hν.ne']
      rw [hmul, Real.one_rpow]
    calc
      (γ / (γ + 1)) ^ ((γ + 1) / γ) *
          (((γ + 1) / γ) ^ ((γ + 1) / γ) * (ν / c) ^ (1 / γ) * mV) * (c / ν) ^ (1 / γ)
          = ((γ / (γ + 1)) ^ ((γ + 1) / γ) * ((γ + 1) / γ) ^ ((γ + 1) / γ)) *
              ((ν / c) ^ (1 / γ) * (c / ν) ^ (1 / γ)) * mV := by ring
      _ = mV := by rw [hcancel_g, hcancel_c, one_mul, one_mul]

/-- Explicit power-law front profile `v_γ(z) = ϱ_{c_γ, γ} (1 - z / ℓ_γ)^{1/γ}` on `[0, ℓ_γ]`
and proliferative interface slope `u_γ'(0⁻) = -c_γ / (μ (γ + 1) ϱ_{c_γ, γ}^{γ - 1})`
(`eq:eta_explicit_powerlaw` and `eq:spec_rho_eq_z_powerlaw`). -/
theorem powerLaw_nonproliferative_explicit {γ : ℝ} (hγ : 1 ≤ γ) {G : NetGrowthKinetics}
    (W : SegregatedWaveProfile (powerLawPressureLaw γ hγ) G) :
    W.width = widthPowerLaw W.c γ W.nu W.massV ∧
      W.uLeftZero = rhoInterface W.c γ W.nu W.massV ∧
      W.uLeftDerivZero =
        -W.c / (W.mu * (γ + 1) * (rhoInterface W.c γ W.nu W.massV) ^ (γ - 1)) ∧
      ∀ z ∈ Icc 0 W.width,
        W.v z = rhoInterface W.c γ W.nu W.massV * (1 - z / W.width) ^ (1 / γ) := by
  have hγpos : 0 < γ := by linarith
  have h1pos : 0 < γ + 1 := by linarith
  have hcpos : 0 < W.c := W.c_pos
  have hnupos : 0 < W.nu := W.nu_pos
  have hmVpos : 0 < W.massV := W.massV_pos
  have hwpos : 0 < W.width := W.width_pos
  obtain ⟨hv_eq, _, hint_eq⟩ := nonproliferative_profile_explicit W
  have hwidth : W.width = widthPowerLaw W.c γ W.nu W.massV :=
    ((powerLaw_mass_width_identity hcpos hγ hnupos hwpos hmVpos).2).mp hint_eq
  have hrho_eq : (powerLawPressureLaw γ hγ).invFun ((W.c / W.nu) * W.width) =
      rhoInterface W.c γ W.nu W.massV := by
    change powerLawPressureInv γ ((W.c / W.nu) * W.width) = rhoInterface W.c γ W.nu W.massV
    rw [hwidth]
    unfold powerLawPressureInv widthPowerLaw rhoInterface
    have h1 : (γ / (γ + 1)) * ((W.c / W.nu) * (((γ + 1) / γ) * (W.nu / W.c) ^ (1 / (γ + 1)) *
        W.massV ^ (γ / (γ + 1)))) =
        ((W.c / W.nu) * (W.nu / W.c) ^ (1 / (γ + 1))) * W.massV ^ (γ / (γ + 1)) := by
      field_simp [hγpos.ne', h1pos.ne']
    have h2 : (W.c / W.nu) * (W.nu / W.c) ^ (1 / (γ + 1)) = (W.c / W.nu) ^ (γ / (γ + 1)) := by
      have hinv : (W.nu / W.c) ^ (1 / (γ + 1)) = (W.c / W.nu) ^ (-(1 / (γ + 1))) := by
        have hbase : W.nu / W.c = (W.c / W.nu)⁻¹ := by field_simp [hcpos.ne', hnupos.ne']
        rw [hbase, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity)]
      calc
        (W.c / W.nu) * (W.nu / W.c) ^ (1 / (γ + 1))
            = (W.c / W.nu) ^ (1 : ℝ) * (W.c / W.nu) ^ (-(1 / (γ + 1))) := by
                rw [Real.rpow_one, hinv]
        _ = (W.c / W.nu) ^ ((1 : ℝ) + -(1 / (γ + 1))) :=
                (Real.rpow_add (by positivity) _ _).symm
        _ = (W.c / W.nu) ^ (γ / (γ + 1)) := by
                congr 1; field_simp [h1pos.ne']; ring
    rw [h1, h2, ← Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity)]
    have hmul : (W.c / W.nu) * W.massV = W.massV * W.c / W.nu := by ring
    have hexp : (γ / (γ + 1)) * (1 / γ) = 1 / (γ + 1) := by field_simp [hγpos.ne', h1pos.ne']
    rw [hmul, hexp]
  obtain ⟨_, _, _, hu0, huL⟩ := interface_conditions_explicit W
  have hu0' : W.uLeftZero = rhoInterface W.c γ W.nu W.massV := hu0.trans hrho_eq
  have hdP : deriv (powerLawPressureLaw γ hγ) W.uLeftZero = (γ + 1) * W.uLeftZero ^ (γ - 1) := by
    have hderiv : HasDerivAt (powerLawPressure γ)
        (((γ + 1) / γ) * (γ * W.uLeftZero ^ (γ - 1))) W.uLeftZero :=
      (Real.hasDerivAt_rpow_const (Or.inl W.uLeftZero_pos.ne')).const_mul ((γ + 1) / γ)
    change deriv (powerLawPressure γ) W.uLeftZero = _
    rw [hderiv.deriv]
    field_simp [hγpos.ne']
  have huL' : W.uLeftDerivZero =
      -W.c / (W.mu * (γ + 1) * (rhoInterface W.c γ W.nu W.massV) ^ (γ - 1)) := by
    rw [huL, hdP, hu0']
    field_simp [W.mu_pos.ne', h1pos.ne']
  refine ⟨hwidth, hu0', huL', ?_⟩
  intro z hz
  rw [hv_eq z hz]
  change powerLawPressureInv γ ((W.c / W.nu) * (W.width - z)) = _
  have hfac : (W.c / W.nu) * (W.width - z) = ((W.c / W.nu) * W.width) * (1 - z / W.width) := by
    field_simp [hwpos.ne']
  have h1z : 0 ≤ 1 - z / W.width := by
    have : z / W.width ≤ 1 := (div_le_one hwpos).mpr hz.2
    linarith
  unfold powerLawPressureInv
  rw [hfac, ← mul_assoc, Real.mul_rpow (by positivity) h1z]
  congr 1

/-- In the incompressible limit `γ → ∞`, the interface density `ϱ_{c, γ}` converges to `1`
(`main.tex:270`). -/
theorem tendsto_rhoInterface_atTop {c ν mV : ℝ} (hc : 0 < c) (hν : 0 < ν) (hmV : 0 < mV) :
    Tendsto (fun γ => rhoInterface c γ ν mV) atTop (𝓝 1) := by
  have hbase : 0 < mV * c / ν := by positivity
  have hexp : Tendsto (fun γ : ℝ => 1 / (γ + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have hcomp : Tendsto (fun γ : ℝ => (mV * c / ν) ^ (1 / (γ + 1))) atTop
      (𝓝 ((mV * c / ν) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hbase.ne').tendsto.comp hexp
  rw [Real.rpow_zero] at hcomp
  exact hcomp

/-- In the incompressible limit `γ → ∞`, the front width `ℓ_γ` converges to the total mass `m_v`
(`main.tex:270`). -/
theorem tendsto_widthPowerLaw_atTop {c ν mV : ℝ} (hc : 0 < c) (hν : 0 < ν) (hmV : 0 < mV) :
    Tendsto (fun γ => widthPowerLaw c γ ν mV) atTop (𝓝 mV) := by
  have h1 : Tendsto (fun γ : ℝ => (γ + 1) / γ) atTop (𝓝 1) := by
    have heq : (fun γ : ℝ => (γ + 1) / γ) =ᶠ[atTop] (fun γ : ℝ => 1 + 1 / γ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
      field_simp [hγ.ne']
    rw [tendsto_congr' heq]
    have hlim : Tendsto (fun γ : ℝ => (1 : ℝ) + 1 / γ) atTop (𝓝 ((1 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rwa [add_zero] at hlim
  have h2 : Tendsto (fun γ : ℝ => (ν / c) ^ (1 / (γ + 1))) atTop (𝓝 1) := by
    have hbase : 0 < ν / c := by positivity
    have hexp : Tendsto (fun γ : ℝ => 1 / (γ + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
    have hcomp : Tendsto (fun γ : ℝ => (ν / c) ^ (1 / (γ + 1))) atTop (𝓝 ((ν / c) ^ (0 : ℝ))) :=
      (Real.continuousAt_const_rpow hbase.ne').tendsto.comp hexp
    rwa [Real.rpow_zero] at hcomp
  have h3 : Tendsto (fun γ : ℝ => mV ^ (γ / (γ + 1))) atTop (𝓝 mV) := by
    have hexp : Tendsto (fun γ : ℝ => γ / (γ + 1)) atTop (𝓝 1) := by
      have heq : (fun γ : ℝ => γ / (γ + 1)) =ᶠ[atTop] (fun γ : ℝ => 1 - 1 / (γ + 1)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
        have h1g : γ + 1 ≠ 0 := by linarith
        field_simp [h1g]
        ring
      rw [tendsto_congr' heq]
      have hlim : Tendsto (fun γ : ℝ => (1 : ℝ) - 1 / (γ + 1)) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds))
      rwa [sub_zero] at hlim
    have hcomp : Tendsto (fun γ : ℝ => mV ^ (γ / (γ + 1))) atTop (𝓝 (mV ^ (1 : ℝ))) :=
      (Real.continuousAt_const_rpow hmV.ne').tendsto.comp hexp
    rwa [Real.rpow_one] at hcomp
  have hprod : Tendsto (fun γ : ℝ => ((γ + 1) / γ) * (ν / c) ^ (1 / (γ + 1)) * mV ^ (γ / (γ + 1)))
      atTop (𝓝 (1 * 1 * mV)) :=
    (h1.mul h2).mul h3
  rwa [one_mul, one_mul] at hprod

/-- Intended-domain inhabitation check confirming that `SegregatedWaveProfile` is non-vacuous:
for linear pressure `P₁(ρ) = 2 ρ` (`γ = 1`) and logistic kinetics `G(p) = 1 - p / 2`, the piecewise
exponential-linear wave `(u(z), v(z))` with `u(z) = 1 - (1/2) e^{2z}` (`z < 0`),
`v(z) = (1 - z) / 2` (`0 ≤ z < 1`), `c = 1`, `ℓ = 1`, `μ = 1/2`, `ν = 1`, and `m_v = 1/4`
satisfies all structure fields. -/
theorem segregatedWaveProfile_nonempty :
    Nonempty (SegregatedWaveProfile
      (powerLawPressureLaw 1 (le_refl 1))
      (logisticGrowthKinetics 1 2 zero_lt_one zero_lt_two)) := by
  classical
  let u : ℝ → ℝ := fun z => if z < 0 then 1 - (1 / 2) * Real.exp (2 * z) else 0
  let v : ℝ → ℝ := fun z => if 0 ≤ z ∧ z < 1 then (1 - z) / 2 else 0
  let p : ℝ → ℝ := fun z => if z < 0 then 2 - Real.exp (2 * z) else if z ≤ 1 then 1 - z else 0
  have hv_front : EqOn v (fun z => (1 - z) / 2) (Icc 0 1) := by
    intro z hz
    dsimp [v]
    split_ifs with h
    · rfl
    · have hz1 : z = 1 := by
        by_contra hne
        exact h ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩
      subst hz1; norm_num
  have hp_front : EqOn p (fun z => 1 - z) (Icc 0 1) := by
    intro z hz
    dsimp [p]
    rw [ite_eq_right (not_lt.mpr hz.1), ite_eq_left hz.2]
  refine ⟨{
    u := u, v := v, p := p,
    c := 1, c_pos := zero_lt_one,
    width := 1, width_pos := zero_lt_one,
    mu := 1 / 2, mu_pos := by norm_num,
    nu := 1, nu_pos := zero_lt_one,
    massV := 1 / 4, massV_pos := by norm_num,
    u_pos_left := fun {z} hz => by
      dsimp [u]; rw [ite_eq_left hz]
      have hexp : Real.exp (2 * z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith,
    v_eq_zero_left := fun {z} hz => by
      dsimp [v]; rw [ite_eq_right (fun h => not_le.mpr hz h.1)],
    u_eq_zero_right := fun {z} hz => by
      dsimp [u]; rw [ite_eq_right (not_lt.mpr hz)],
    v_pos_front := fun {z} hz0 hz1 => by
      dsimp [v]; rw [ite_eq_left ⟨hz0, hz1⟩]; linarith,
    v_eq_zero_ahead := fun {z} hz => by
      dsimp [v]; rw [ite_eq_right (fun h => not_lt.mpr hz h.2)],
    v_continuousOn_front := (by fun_prop : Continuous fun z : ℝ => (1 - z) / 2).continuousOn.congr
      hv_front,
    mass_conservation := by
      have hcongr : (∫ z in (0 : ℝ)..1, v z) = ∫ z in (0 : ℝ)..1, (1 - z) / 2 :=
        intervalIntegral.integral_congr fun z hz => by
          rw [uIcc_of_le zero_le_one] at hz; exact hv_front hz
      rw [hcongr]
      have hcont : ContinuousOn (fun z : ℝ => -(1 - z) ^ 2 / 4) (Icc 0 1) := by fun_prop
      have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => -(1 - x) ^ 2 / 4) ((1 - z) / 2) z := by
        intro z _
        have hd1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
        have hd2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (2 * (1 - z) * (-1)) z := by
          convert hd1.mul hd1 using 2 <;> simp [Pi.mul_apply] <;> ring
        refine (hd2.neg.div_const 4).congr_deriv ?_; ring
      have hint : IntervalIntegrable (fun z : ℝ => (1 - z) / 2) volume 0 1 :=
        (by fun_prop : Continuous fun z : ℝ => (1 - z) / 2).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hcont hderiv hint]
      norm_num,
    pressure_left := fun {z} hz => by
      dsimp [p, u]; rw [ite_eq_left hz, ite_eq_left hz]
      change 2 - Real.exp (2 * z) = ((1 + 1) / 1) * (1 - 1 / 2 * Real.exp (2 * z)) ^ (1 : ℝ)
      rw [Real.rpow_one]; ring,
    pressure_front := fun {z} hz0 hz1 => by
      rw [hp_front ⟨hz0, hz1⟩, hv_front ⟨hz0, hz1⟩]
      change 1 - z = ((1 + 1) / 1) * ((1 - z) / 2) ^ (1 : ℝ)
      rw [Real.rpow_one]; ring,
    p_continuousOn_front := (by fun_prop : Continuous fun z : ℝ => 1 - z).continuousOn.congr
      hp_front,
    p_differentiableOn_front :=
      ((by fun_prop : Differentiable ℝ fun z : ℝ => 1 - z).differentiableOn).congr
        (hp_front.mono Ioo_subset_Icc_self),
    flux_v_const_front := fun {z} hz => by
      have hpz : deriv p z = -1 := by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) z := by
          simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
        have h1 : HasDerivWithinAt p (-1) (Ioo 0 1) z :=
          hlin.hasDerivWithinAt.congr_of_eventuallyEq
            (eventuallyEq_of_mem (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hz))
              (hp_front.mono Ioo_subset_Icc_self))
            (hp_front ⟨hz.1.le, hz.2.le⟩)
        exact (h1.hasDerivAt (isOpen_Ioo.mem_nhds hz)).deriv
      rw [hpz]; ring,
    uLeftZero := 1 / 2, uLeftZero_pos := by norm_num,
    tendsto_u_left_zero := by
      have hcont : Continuous (fun z : ℝ => 1 - (1 / 2) * Real.exp (2 * z)) := by fun_prop
      have hlim : Tendsto (fun z : ℝ => 1 - (1 / 2) * Real.exp (2 * z)) (𝓝[<] 0)
          (𝓝 (1 - (1 / 2) * Real.exp (2 * 0))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simp only [mul_zero, Real.exp_zero, mul_one] at hlim
      norm_num at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      dsimp [u]; rw [ite_eq_left hz],
    uLeftDerivZero := -1, pLeftDerivZero := -2, pRightDerivZero := -1,
    hasDerivWithinAt_p_right_zero := by
      have h1 : HasDerivWithinAt (fun z : ℝ => 1 - z) (-1) (Ici 0) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).hasDerivWithinAt
      exact h1.congr_of_eventuallyEq (eventuallyEq_of_mem (Icc_mem_nhdsGE zero_lt_one) hp_front)
        (hp_front ⟨le_refl 0, zero_le_one⟩),
    interface_pressure_cont := by
      have hp0 : p 0 = 1 := by simpa using hp_front ⟨le_refl 0, zero_le_one⟩
      rw [hp0]
      have hcont : Continuous (fun z : ℝ => 2 - Real.exp (2 * z)) := by fun_prop
      have hlim : Tendsto (fun z : ℝ => 2 - Real.exp (2 * z)) (𝓝[<] 0)
          (𝓝 (2 - Real.exp (2 * 0))) :=
        hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simp only [mul_zero, Real.exp_zero] at hlim
      norm_num at hlim
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z < 0)
      dsimp [p]; rw [ite_eq_left hz],
    interface_flux_cont := by norm_num,
    interface_chain_rule := by
      have hd : HasDerivAt (powerLawPressure 1) 2 (1 / 2 : ℝ) := by
        unfold powerLawPressure
        refine ((Real.hasDerivAt_rpow_const (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))).const_mul
          ((1 + 1) / 1)).congr_deriv ?_
        norm_num
      change (-2 : ℝ) = deriv (powerLawPressure 1) (1 / 2) * (-1)
      rw [hd.deriv]; norm_num
  }⟩

end Papers.arxiv_2609_09043
