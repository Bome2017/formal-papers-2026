module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yavkreet Swami and Amneet Pal Singh Bhalla, "Self-similar structure of non-isothermal
variable-density mushy Stefan problems and an improved low-Mach enthalpy method",
arXiv:2608.00960, https://arxiv.org/abs/2608.00960. Original paper copyright (c) 2026
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2608_00960.SimilarityCalculus
public import Papers.arxiv_2608_00960.EqualDensityODE

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Unequal-Density Physical PDE Reductions and Liquid Similarity Solution

Spatial uniformity of liquid velocity from constant-density mass conservation, conservative-to-
nonconservative enthalpy PDE reductions in the liquid and mushy regions, similarity velocity
ansätze, convective liquid heat PDE–similarity ODE equivalence, and closed-form shifted
complementary-error-function liquid similarity temperature solution with $C^2$ uniqueness for the
1D unequal-density mushy Stefan solidification problem under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_00960.liquid_velocity_deriv_zero_of_mass`,
  `liquid_velocity_const_on_Ioi`, `liquid_velocity_const_on_Ici`,
  `liquid_velocity_const_on_Icc`
- `Papers.arxiv_2608_00960.liquid_enthalpy_eq_heat_unmatched_iff`,
  `liquid_linear_enthalpy_eq_heat_unmatched_iff`,
  `enthalpyDeriv_eq_Γ_div_mushyDensity`, `mushy_noncons_enthalpy_eq`,
  `mushy_conservative_enthalpy_eq`, `mushy_enthalpy_eq_heat_unmatched_iff`
- `Papers.arxiv_2608_00960.mushyVelocityPhys`, `hasDerivAt_mushyVelocityPhys_x`,
  `liquidVelocityPhys`, `liquidVelocityPhys_mass_conservation`,
  `liquid_heat_unmatched_eq_similarity_ode_iff`
- `Papers.arxiv_2608_00960.thetaLiquidUnmatched`, `thetaLiquidUnmatchedDeriv`,
  `thetaLiquidUnmatched_eq_shift`, `thetaLiquidUnmatchedDeriv_eq_shift`,
  `tendsto_thetaLiquidUnmatched_atTop`, `tendsto_thetaLiquidUnmatched_initial`,
  `strictMono_thetaLiquidUnmatched`, `thetaLiquidUnmatchedDeriv_pos`,
  `hasDerivAt_thetaLiquidUnmatched`, `hasDerivAt_thetaLiquidUnmatchedDeriv`,
  `thetaLiquidUnmatched_satisfies_ode`, `hasDerivAt_liquid_integrating_factor`,
  `eq_thetaLiquidUnmatched_of_ode`

## Source correspondence

Compiled source `paper.tex` (`arXiv:2608.00960`,
`subsec_unmatched_density_mushy_stefan`):
- `\label{eqn_mushy_density_unmatched_T}`, `\label{eqn_liquid_heat_unmatched}`:
  `liquid_velocity_deriv_zero_of_mass`, `liquid_velocity_const_on_Ioi`,
  `liquid_velocity_const_on_Ici`, `liquid_velocity_const_on_Icc`,
  `liquid_enthalpy_eq_heat_unmatched_iff`, `liquid_linear_enthalpy_eq_heat_unmatched_iff`,
  `enthalpyDeriv_eq_Γ_div_mushyDensity`, `mushy_noncons_enthalpy_eq`,
  `mushy_conservative_enthalpy_eq`, `mushy_enthalpy_eq_heat_unmatched_iff`.
- `\label{eqn_velocity_similarity_unmatched}`,
  `\label{eqn_theta_l_unmatched}`: `mushyVelocityPhys`, `liquidVelocityPhys`,
  `liquid_heat_unmatched_eq_similarity_ode_iff`, `thetaLiquidUnmatched`,
  `thetaLiquidUnmatchedDeriv`, boundary and initial limit laws, strict monotonicity,
  `thetaLiquidUnmatched_satisfies_ode`, `hasDerivAt_liquid_integrating_factor`,
  `eq_thetaLiquidUnmatched_of_ode`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Filter MeasureTheory Set TauCeti.Real
open scoped Topology

/-! ### 1. Liquid Velocity Uniformity from Mass Conservation -/

/-- Constant-density liquid mass conservation $\partial_x(\rho^{\mathrm{L}} u^{\mathrm{L}}) = 0$
with $\rho^{\mathrm{L}} > 0$ implies $\partial_x u^{\mathrm{L}}(x) = 0$. -/
theorem liquid_velocity_deriv_zero_of_mass (p : ThermophysicalParams) {uL : ℝ → ℝ} {x : ℝ}
    (huL : DifferentiableAt ℝ uL x)
    (hmass : deriv (fun y ↦ p.ρL * uL y) x = 0) : deriv uL x = 0 := by
  have hmul : deriv (fun y ↦ p.ρL * uL y) x = p.ρL * deriv uL x :=
    (huL.hasDerivAt.const_mul p.ρL).deriv
  exact (mul_eq_zero.mp (hmul ▸ hmass)).resolve_left p.hρL.ne'

/-- Constant-density liquid mass conservation on $(a, \infty)$ implies that the liquid velocity
is spatially uniform on $(a, \infty)$. -/
theorem liquid_velocity_const_on_Ioi (p : ThermophysicalParams) {a : ℝ} {uL : ℝ → ℝ}
    (hd : DifferentiableOn ℝ uL (Ioi a))
    (hmass : ∀ x ∈ Ioi a, deriv (fun y ↦ p.ρL * uL y) x = 0) :
    ∀ x ∈ Ioi a, ∀ y ∈ Ioi a, uL x = uL y := by
  have hconst : ∀ u v : ℝ, u ∈ Ioi a → v ∈ Ioi a → u ≤ v → uL v = uL u := by
    intro u v hu _ huv
    have hsub : Icc u v ⊆ Ioi a := fun z hz ↦ hu.trans_le hz.1
    exact eq_of_continuousOn_deriv_zero huv (hd.continuousOn.mono hsub)
      (hd.mono (Ioo_subset_Icc_self.trans hsub)) fun z hz ↦
      liquid_velocity_deriv_zero_of_mass p
        (hd.differentiableAt (isOpen_Ioi.mem_nhds (hsub (Ioo_subset_Icc_self hz))))
        (hmass z (hsub (Ioo_subset_Icc_self hz)))
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact (hconst x y hx hy hxy).symm
  · exact hconst y x hy hx hyx

/-- Constant-density liquid mass conservation on $(a, \infty)$ together with continuity on
$[a, \infty)$ implies $u^{\mathrm{L}}(x) = u^{\mathrm{L}}(a)$ for all $x \ge a$. -/
theorem liquid_velocity_const_on_Ici (p : ThermophysicalParams) {a : ℝ} {uL : ℝ → ℝ}
    (hc : ContinuousOn uL (Ici a)) (hd : DifferentiableOn ℝ uL (Ioi a))
    (hmass : ∀ x ∈ Ioi a, deriv (fun y ↦ p.ρL * uL y) x = 0) :
    ∀ x ∈ Ici a, uL x = uL a := fun _ hx ↦
  eq_of_continuousOn_Ici_deriv_zero hx hc hd fun y hy ↦
    liquid_velocity_deriv_zero_of_mass p (hd.differentiableAt (isOpen_Ioi.mem_nhds hy))
      (hmass y hy)

/-- Constant-density liquid mass conservation on $(a, b)$ together with continuity on $[a, b]$
implies $u^{\mathrm{L}}(x) = u^{\mathrm{L}}(a)$ for all $x \in [a, b]$. -/
theorem liquid_velocity_const_on_Icc (p : ThermophysicalParams) {a b : ℝ} {uL : ℝ → ℝ}
    (hc : ContinuousOn uL (Icc a b)) (hd : DifferentiableOn ℝ uL (Ioo a b))
    (hmass : ∀ x ∈ Ioo a b, deriv (fun y ↦ p.ρL * uL y) x = 0) :
    ∀ x ∈ Icc a b, uL x = uL a := fun _ hx ↦
  eq_of_continuousOn_deriv_zero hx.1 (hc.mono (Icc_subset_Icc_right hx.2))
    (hd.mono (Ioo_subset_Ioo_right hx.2)) fun y hy ↦
    liquid_velocity_deriv_zero_of_mass p
      (hd.differentiableAt (isOpen_Ioo.mem_nhds ⟨hy.1, hy.2.trans_le hx.2⟩))
      (hmass y ⟨hy.1, hy.2.trans_le hx.2⟩)

/-! ### 2. Conservative-to-Nonconservative Liquid and Mushy Enthalpy PDE Reductions -/

private lemma conservative_enthalpy_eq_of_const_density {ρ c : ℝ} {h : ℝ → ℝ}
    {T u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hh : HasDerivAt h c (T x t))
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x)
    (hdux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hmass : deriv (fun y ↦ ρ * u y t) x = 0) :
    deriv (fun s ↦ ρ * h (T x s)) t + deriv (fun y ↦ ρ * u y t * h (T y t)) x =
      ρ * c * (deriv (fun s ↦ T x s) t + u x t * deriv (fun y ↦ T y t) x) := by
  have hdt : HasDerivAt (fun s ↦ ρ * h (T x s)) (ρ * (c * deriv (fun s ↦ T x s) t)) t :=
    (hh.comp t hdTt.hasDerivAt).const_mul ρ
  have hρu : HasDerivAt (fun y ↦ ρ * u y t) (deriv (fun y ↦ ρ * u y t) x) x :=
    (hdux.hasDerivAt.const_mul ρ).differentiableAt.hasDerivAt
  have hhx : HasDerivAt (fun y ↦ h (T y t)) (c * deriv (fun y ↦ T y t) x) x :=
    hh.comp x hdTx.hasDerivAt
  have hdx := hρu.mul hhx
  change HasDerivAt (fun y ↦ ρ * u y t * h (T y t)) _ x at hdx
  rw [hdt.deriv, hdx.deriv, hmass, zero_mul, zero_add]
  ring

/-- Bidirectional equivalence of the conservative liquid enthalpy equation (with
`enthalpyImproved`) and mass conservation $\partial_x (\rho^{\mathrm{L}} u^{\mathrm{L}}) = 0$
with the convective liquid heat equation
$\rho^{\mathrm{L}} C^{\mathrm{L}}(\partial_t T + u^{\mathrm{L}} \partial_x T) =
\kappa^{\mathrm{L}} \partial_{xx} T$ for $T(x, t) > T^{\mathrm{liq}}$. -/
theorem liquid_enthalpy_eq_heat_unmatched_iff (p : ThermophysicalParams) {T uL : ℝ → ℝ → ℝ}
    {x t : ℝ} (hT : p.Tliq < T x t)
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x)
    (hdux : DifferentiableAt ℝ (fun y ↦ uL y t) x)
    (hmass : deriv (fun y ↦ p.ρL * uL y t) x = 0) :
    (deriv (fun s ↦ p.ρL * p.enthalpyImproved (T x s)) t +
        deriv (fun y ↦ p.ρL * uL y t * p.enthalpyImproved (T y t)) x =
      p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
    (p.ρL * p.CL * (deriv (fun s ↦ T x s) t + uL x t * deriv (fun y ↦ T y t) x) =
      p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  have hh := p.hasDerivAt_enthalpyImproved_of_gt hT
  rw [p.enthalpyDeriv_of_ge hT.le] at hh
  rw [conservative_enthalpy_eq_of_const_density hh hdTt hdTx hdux hmass]

/-- Equivalence of the conservative liquid enthalpy equation using $h^{\mathrm{L}}(T) =
h^{\mathrm{liq}} + C^{\mathrm{L}}(T - T^{\mathrm{liq}})$ and mass conservation
$\partial_x (\rho^{\mathrm{L}} u^{\mathrm{L}}) = 0$ with the convective liquid heat equation. -/
theorem liquid_linear_enthalpy_eq_heat_unmatched_iff (p : ThermophysicalParams)
    {T uL : ℝ → ℝ → ℝ} {x t : ℝ}
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x)
    (hdux : DifferentiableAt ℝ (fun y ↦ uL y t) x)
    (hmass : deriv (fun y ↦ p.ρL * uL y t) x = 0) :
    let hLin : ℝ → ℝ := fun τ ↦ p.hliq + p.CL * (τ - p.Tliq)
    (deriv (fun s ↦ p.ρL * hLin (T x s)) t +
        deriv (fun y ↦ p.ρL * uL y t * hLin (T y t)) x =
      p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
    (p.ρL * p.CL * (deriv (fun s ↦ T x s) t + uL x t * deriv (fun y ↦ T y t) x) =
      p.κL * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  intro hLin
  have hh : HasDerivAt hLin p.CL (T x t) := by
    have h1 := (((hasDerivAt_id (T x t)).sub_const p.Tliq).const_mul p.CL).const_add p.hliq
    have h2 : (fun τ ↦ p.hliq + p.CL * (id τ - p.Tliq)) = hLin := by rfl
    rw [h2] at h1; simpa only [mul_one] using h1
  rw [conservative_enthalpy_eq_of_const_density hh hdTt hdTx hdux hmass]

/-- Temperature-dependent effective heat capacity in the mushy region:
$\frac{\mathrm{d}h}{\mathrm{d}T}(T) = \Gamma(T)/\rho(T)$ for
$T \in [T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem enthalpyDeriv_eq_Γ_div_mushyDensity (p : ThermophysicalParams) {T : ℝ}
    (hT : T ∈ Ico p.Tsol p.Tliq) : p.enthalpyDeriv T = p.Γ T / p.mushyDensity T := by
  rw [eq_div_iff (p.mushyDensity_pos hT.1 hT.2.le).ne', mul_comm]
  exact p.mushyDensity_mul_enthalpyDeriv_eq_Γ hT.1 hT.2

/-- Non-conservative mushy enthalpy material derivative identity:
$\rho(T)(\partial_t h_2(T) + u^{\mathrm{M}} \partial_x h_2(T)) =
\Gamma(T)(\partial_t T + u^{\mathrm{M}} \partial_x T)$ for
$T(x, t) \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem mushy_noncons_enthalpy_eq (p : ThermophysicalParams) {T uM : ℝ → ℝ → ℝ}
    {x t : ℝ} (hT : T x t ∈ Ioo p.Tsol p.Tliq)
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x) :
    p.mushyDensity (T x t) *
        (deriv (fun s ↦ p.enthalpyImproved (T x s)) t +
          uM x t * deriv (fun y ↦ p.enthalpyImproved (T y t)) x) =
      p.Γ (T x t) * (deriv (fun s ↦ T x s) t + uM x t * deriv (fun y ↦ T y t) x) := by
  have hh := p.hasDerivAt_enthalpyImproved_of_mem hT
  have hht := hh.comp t hdTt.hasDerivAt; have hhx := hh.comp x hdTx.hasDerivAt
  change HasDerivAt (fun s ↦ p.enthalpyImproved (T x s)) _ t at hht
  change HasDerivAt (fun y ↦ p.enthalpyImproved (T y t)) _ x at hhx
  rw [hht.deriv, hhx.deriv, ← p.mushyDensity_mul_enthalpyDeriv_eq_Γ hT.1.le hT.2]; ring

/-- Conservative-to-nonconservative mushy enthalpy reduction: under mushy mass conservation
$\partial_t(\rho(T)) + \partial_x(\rho(T) u^{\mathrm{M}}) = 0$ and
$T(x, t) \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$, the conservative enthalpy transport equals
$\Gamma(T)(\partial_t T + u^{\mathrm{M}} \partial_x T)$. -/
theorem mushy_conservative_enthalpy_eq (p : ThermophysicalParams) {T uM : ℝ → ℝ → ℝ}
    {x t : ℝ} (hT : T x t ∈ Ioo p.Tsol p.Tliq)
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x)
    (hdux : DifferentiableAt ℝ (fun y ↦ uM y t) x)
    (hmass : deriv (fun s ↦ p.mushyDensity (T x s)) t +
      deriv (fun y ↦ p.mushyDensity (T y t) * uM y t) x = 0) :
    deriv (fun s ↦ p.mushyDensity (T x s) * p.enthalpyImproved (T x s)) t +
        deriv (fun y ↦ p.mushyDensity (T y t) * uM y t * p.enthalpyImproved (T y t)) x =
      p.Γ (T x t) * (deriv (fun s ↦ T x s) t + uM x t * deriv (fun y ↦ T y t) x) := by
  have hρ := p.hasDerivAt_mushyDensity (T x t)
  have hh := p.hasDerivAt_enthalpyImproved_of_mem hT
  have hρt := hρ.comp t hdTt.hasDerivAt
  have hht := hh.comp t hdTt.hasDerivAt
  have hρx := hρ.comp x hdTx.hasDerivAt
  have hhx := hh.comp x hdTx.hasDerivAt
  change HasDerivAt (fun s ↦ p.mushyDensity (T x s)) _ t at hρt
  change HasDerivAt (fun s ↦ p.enthalpyImproved (T x s)) _ t at hht
  change HasDerivAt (fun y ↦ p.mushyDensity (T y t)) _ x at hρx
  change HasDerivAt (fun y ↦ p.enthalpyImproved (T y t)) _ x at hhx
  have hρu : HasDerivAt (fun y ↦ p.mushyDensity (T y t) * uM y t)
      (deriv (fun y ↦ p.mushyDensity (T y t) * uM y t) x) x :=
    (hρx.mul hdux.hasDerivAt).differentiableAt.hasDerivAt
  have hdt := hρt.mul hht
  have hdx := hρu.mul hhx
  change HasDerivAt (fun s ↦ p.mushyDensity (T x s) * p.enthalpyImproved (T x s)) _ t at hdt
  change HasDerivAt (fun y ↦ p.mushyDensity (T y t) * uM y t * p.enthalpyImproved (T y t)) _ x
    at hdx
  have hid : p.ρT * deriv (fun s ↦ T x s) t * p.enthalpyImproved (T x t) +
      p.mushyDensity (T x t) * (p.enthalpyDeriv (T x t) * deriv (fun s ↦ T x s) t) +
      (deriv (fun y ↦ p.mushyDensity (T y t) * uM y t) x * p.enthalpyImproved (T x t) +
        p.mushyDensity (T x t) * uM x t * (p.enthalpyDeriv (T x t) * deriv (fun y ↦ T y t) x)) =
      (p.ρT * deriv (fun s ↦ T x s) t +
        deriv (fun y ↦ p.mushyDensity (T y t) * uM y t) x) * p.enthalpyImproved (T x t) +
        (p.mushyDensity (T x t) * p.enthalpyDeriv (T x t)) *
          (deriv (fun s ↦ T x s) t + uM x t * deriv (fun y ↦ T y t) x) := by ring
  rw [hdt.deriv, hdx.deriv, hid, ← hρt.deriv, hmass, zero_mul, zero_add,
    p.mushyDensity_mul_enthalpyDeriv_eq_Γ hT.1.le hT.2]

/-- Bidirectional equivalence between the conservative mushy enthalpy PDE (under mushy mass
conservation) and the physical non-isothermal mushy heat equation
$\Gamma(T)(\partial_t T + u^{\mathrm{M}} \partial_x T) = \kappa^{\mathrm{M}} \partial_{xx} T$
for $T(x, t) \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
theorem mushy_enthalpy_eq_heat_unmatched_iff (p : ThermophysicalParams) {T uM : ℝ → ℝ → ℝ}
    {x t : ℝ} (hT : T x t ∈ Ioo p.Tsol p.Tliq)
    (hdTt : DifferentiableAt ℝ (fun s ↦ T x s) t)
    (hdTx : DifferentiableAt ℝ (fun y ↦ T y t) x)
    (hdux : DifferentiableAt ℝ (fun y ↦ uM y t) x)
    (hmass : deriv (fun s ↦ p.mushyDensity (T x s)) t +
      deriv (fun y ↦ p.mushyDensity (T y t) * uM y t) x = 0) :
    (deriv (fun s ↦ p.mushyDensity (T x s) * p.enthalpyImproved (T x s)) t +
        deriv (fun y ↦ p.mushyDensity (T y t) * uM y t * p.enthalpyImproved (T y t)) x =
      p.κM * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) ↔
    (p.Γ (T x t) * (deriv (fun s ↦ T x s) t + uM x t * deriv (fun y ↦ T y t) x) =
      p.κM * deriv (fun y ↦ deriv (fun z ↦ T z t) y) x) := by
  rw [mushy_conservative_enthalpy_eq p hT hdTt hdTx hdux hmass]

/-! ### 3. Similarity Velocity Ansätze and Convective Liquid Heat PDE–ODE Equivalence -/

/-- Mushy-region physical velocity ansatz $u^{\mathrm{M}}(x, t) = V(\eta) / \sqrt{t}$ with
$\eta = x / (2\sqrt{t})$. -/
noncomputable def mushyVelocityPhys (V : ℝ → ℝ) (x t : ℝ) : ℝ :=
  V (similarityVar x t) / Real.sqrt t

/-- Unfolding identity for `mushyVelocityPhys`. -/
lemma mushyVelocityPhys_def (V : ℝ → ℝ) (x t : ℝ) :
    mushyVelocityPhys V x t = V (similarityVar x t) / Real.sqrt t := by rfl

/-- Evaluating `mushyVelocityPhys` along $x = 2\lambda\sqrt{t}$ yields $V(\lambda) / \sqrt{t}$
for $t > 0$. -/
@[simp] lemma mushyVelocityPhys_frontPos (V : ℝ → ℝ) (lambdaVal : ℝ) {t : ℝ} (ht : 0 < t) :
    mushyVelocityPhys V (frontPos lambdaVal t) t = V lambdaVal / Real.sqrt t := by
  rw [mushyVelocityPhys_def, similarityVar_frontPos lambdaVal ht]

/-- Spatial derivative of `mushyVelocityPhys`: $\partial_x u^{\mathrm{M}}(x, t) = V'(\eta)/(2t)$
for $t > 0$. -/
lemma hasDerivAt_mushyVelocityPhys_x {V : ℝ → ℝ} {dV x t : ℝ} (ht : 0 < t)
    (hV : HasDerivAt V dV (similarityVar x t)) :
    HasDerivAt (fun y ↦ mushyVelocityPhys V y t) (dV / (2 * t)) x := by
  have hc := (hV.comp x (hasDerivAt_similarityVar_x x t)).div_const (Real.sqrt t)
  change HasDerivAt (fun y ↦ mushyVelocityPhys V y t)
      (dV * (1 / (2 * Real.sqrt t)) / Real.sqrt t) x at hc
  have hsq := Real.sq_sqrt ht.le
  convert hc using 1
  field_simp [(Real.sqrt_pos.mpr ht).ne']; rw [hsq]

/-- Liquid-region physical velocity ansatz $u^{\mathrm{L}}(t) = V_l / \sqrt{t}$. -/
noncomputable def liquidVelocityPhys (Vl t : ℝ) : ℝ := Vl / Real.sqrt t

/-- Unfolding identity for `liquidVelocityPhys`. -/
lemma liquidVelocityPhys_def (Vl t : ℝ) : liquidVelocityPhys Vl t = Vl / Real.sqrt t := by rfl

/-- Vanishing liquid velocity ansatz when $V_l = 0$. -/
@[simp] lemma liquidVelocityPhys_zero (t : ℝ) : liquidVelocityPhys 0 t = 0 := by
  rw [liquidVelocityPhys_def, zero_div]

/-- Spatially uniform `liquidVelocityPhys` satisfies constant-density liquid mass conservation
$\partial_x(\rho^{\mathrm{L}} u^{\mathrm{L}}(t)) = 0$. -/
lemma liquidVelocityPhys_mass_conservation (p : ThermophysicalParams) (Vl x t : ℝ) :
    deriv (fun _ : ℝ ↦ p.ρL * liquidVelocityPhys Vl t) x = 0 := by simp

/-- Bidirectional equivalence between the convective liquid heat PDE with
$T(x, t) = \Theta^{\mathrm{L}}(\eta)$ and $u^{\mathrm{L}}(t) = V_l / \sqrt{t}$ and the shifted
liquid similarity ODE $\alpha^{\mathrm{L}} \Theta''_{\mathrm{L}} +
2(\eta - V_l)\Theta'_{\mathrm{L}} = 0$ for $t > 0$. -/
theorem liquid_heat_unmatched_eq_similarity_ode_iff (p : ThermophysicalParams)
    {ΘL ΘL' : ℝ → ℝ} {d2 x t Vl : ℝ} (ht : 0 < t)
    (hΘL1 : ∀ᶠ η in 𝓝 (similarityVar x t), HasDerivAt ΘL (ΘL' η) η)
    (hΘL2 : HasDerivAt ΘL' d2 (similarityVar x t)) :
    (p.ρL * p.CL * (deriv (fun s ↦ ΘL (similarityVar x s)) t +
        liquidVelocityPhys Vl t * deriv (fun y ↦ ΘL (similarityVar y t)) x) =
      p.κL * deriv (fun y ↦ deriv (fun z ↦ ΘL (similarityVar z t)) y) x) ↔
      (p.αL * d2 + 2 * (similarityVar x t - Vl) * ΘL' (similarityVar x t) = 0) := by
  rw [deriv_similarity_t ht hΘL1.self_of_nhds, deriv_similarity_x hΘL1.self_of_nhds,
    deriv_similarity_xx ht hΘL1 hΘL2, liquidVelocityPhys_def, p.αL_def]
  have hρC : p.ρL * p.CL ≠ 0 := (mul_pos p.hρL p.hCL).ne'
  have hsq : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have ht_ne : t ≠ 0 := ht.ne'
  have hconv : -(similarityVar x t / (2 * t)) * ΘL' (similarityVar x t) +
      Vl / Real.sqrt t * (1 / (2 * Real.sqrt t) * ΘL' (similarityVar x t)) =
      -((similarityVar x t - Vl) / (2 * t)) * ΘL' (similarityVar x t) := by
    field_simp [hsq, ht_ne]; rw [htsq]; ring
  rw [hconv]
  have hid : (p.κL / (p.ρL * p.CL)) * d2 +
      2 * (similarityVar x t - Vl) * ΘL' (similarityVar x t) =
      (4 * t / (p.ρL * p.CL)) * (p.κL * (1 / (4 * t) * d2) -
        p.ρL * p.CL * (-((similarityVar x t - Vl) / (2 * t)) * ΘL' (similarityVar x t))) := by
    apply mul_left_cancel₀ hρC
    rw [mul_add, ← mul_assoc _ (p.κL / (p.ρL * p.CL)), mul_div_cancel₀ _ hρC]
    rw [← mul_assoc (p.ρL * p.CL) (4 * t / (p.ρL * p.CL)), mul_div_cancel₀ _ hρC]
    calc p.κL * d2 + p.ρL * p.CL * (2 * (similarityVar x t - Vl) * ΘL' (similarityVar x t))
        = (p.κL * d2 + 2 * (p.ρL * p.CL) * (similarityVar x t - Vl) *
            ΘL' (similarityVar x t)) * (t / t) := by rw [div_self ht_ne, mul_one]; ring
      _ = 4 * t * (p.κL * (1 / (4 * t) * d2) - p.ρL * p.CL *
            (-((similarityVar x t - Vl) / (2 * t)) * ΘL' (similarityVar x t))) := by
          rw [mul_div_assoc']; field_simp [ht_ne]; ring
  constructor <;> intro h
  · rw [hid, h, sub_self, mul_zero]
  · have hmul : p.κL * (1 / (4 * t) * d2) -
        p.ρL * p.CL * (-((similarityVar x t - Vl) / (2 * t)) * ΘL' (similarityVar x t)) = 0 :=
      (mul_eq_zero.mp (hid.symm.trans h)).resolve_left (div_ne_zero (by positivity) hρC)
    linarith

/-! ### 4. Closed-Form Unequal-Density Liquid Similarity Solution and ODE Uniqueness -/

/-- Closed-form liquid-region similarity temperature solution in the unequal-density problem:
$\Theta^{\mathrm{L}}(\eta) = T_i + (T^{\mathrm{liq}} - T_i)
\frac{\mathrm{erfc}((\eta - V_l)/\sqrt{\alpha^{\mathrm{L}}})}
{\mathrm{erfc}((\lambda_l - V_l)/\sqrt{\alpha^{\mathrm{L}}})}$. -/
noncomputable def thetaLiquidUnmatched (p : BoundaryTempParams) (lambdal Vl η : ℝ) : ℝ :=
  p.Ti + (p.Tliq - p.Ti) * erfc ((η - Vl) / Real.sqrt p.αL) /
    erfc ((lambdal - Vl) / Real.sqrt p.αL)

/-- Unfolding identity for `thetaLiquidUnmatched`. -/
lemma thetaLiquidUnmatched_def (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    thetaLiquidUnmatched p lambdal Vl η =
      p.Ti + (p.Tliq - p.Ti) * erfc ((η - Vl) / Real.sqrt p.αL) /
        erfc ((lambdal - Vl) / Real.sqrt p.αL) := by rfl

/-- First derivative of `thetaLiquidUnmatched` with respect to $\eta$. -/
noncomputable def thetaLiquidUnmatchedDeriv (p : BoundaryTempParams)
    (lambdal Vl η : ℝ) : ℝ :=
  (p.Ti - p.Tliq) / erfc ((lambdal - Vl) / Real.sqrt p.αL) *
    (2 / (Real.sqrt Real.pi * Real.sqrt p.αL) * Real.exp (-((η - Vl) ^ 2 / p.αL)))

/-- Unfolding identity for `thetaLiquidUnmatchedDeriv`. -/
lemma thetaLiquidUnmatchedDeriv_def (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    thetaLiquidUnmatchedDeriv p lambdal Vl η =
      (p.Ti - p.Tliq) / erfc ((lambdal - Vl) / Real.sqrt p.αL) *
        (2 / (Real.sqrt Real.pi * Real.sqrt p.αL) * Real.exp (-((η - Vl) ^ 2 / p.αL))) := by rfl

/-- Reduction of `thetaLiquidUnmatched` to `thetaLiquidEqual` via shift by $V_l$. -/
lemma thetaLiquidUnmatched_eq_shift (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    thetaLiquidUnmatched p lambdal Vl η = thetaLiquidEqual p (lambdal - Vl) (η - Vl) := by
  rw [thetaLiquidUnmatched_def, thetaLiquidEqual_def]

/-- Reduction of `thetaLiquidUnmatchedDeriv` to `thetaLiquidEqualDeriv` via shift by $V_l$. -/
lemma thetaLiquidUnmatchedDeriv_eq_shift (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    thetaLiquidUnmatchedDeriv p lambdal Vl η =
      thetaLiquidEqualDeriv p (lambdal - Vl) (η - Vl) := by
  rw [thetaLiquidUnmatchedDeriv_def, thetaLiquidEqualDeriv_def]

/-- Specialization of `thetaLiquidUnmatched` at $V_l = 0$ recovers `thetaLiquidEqual`. -/
@[simp] lemma thetaLiquidUnmatched_eq_zero_vel (p : BoundaryTempParams) (lambdal η : ℝ) :
    thetaLiquidUnmatched p lambdal 0 η = thetaLiquidEqual p lambdal η := by
  rw [thetaLiquidUnmatched_eq_shift, sub_zero, sub_zero]

/-- Specialization of `thetaLiquidUnmatchedDeriv` at $V_l = 0$ recovers
`thetaLiquidEqualDeriv`. -/
@[simp] lemma thetaLiquidUnmatchedDeriv_eq_zero_vel (p : BoundaryTempParams) (lambdal η : ℝ) :
    thetaLiquidUnmatchedDeriv p lambdal 0 η = thetaLiquidEqualDeriv p lambdal η := by
  rw [thetaLiquidUnmatchedDeriv_eq_shift, sub_zero, sub_zero]

/-- Liquidus interface boundary condition $\Theta^{\mathrm{L}}(\lambda_l) = T^{\mathrm{liq}}$. -/
@[simp] lemma thetaLiquidUnmatched_lambdal (p : BoundaryTempParams) (lambdal Vl : ℝ) :
    thetaLiquidUnmatched p lambdal Vl lambdal = p.Tliq := by
  rw [thetaLiquidUnmatched_eq_shift, thetaLiquidEqual_lambdal]

/-- Far-field boundary condition $\Theta^{\mathrm{L}}(\eta) \to T_i$ as $\eta \to +\infty$. -/
theorem tendsto_thetaLiquidUnmatched_atTop (p : BoundaryTempParams) (lambdal Vl : ℝ) :
    Tendsto (thetaLiquidUnmatched p lambdal Vl) atTop (𝓝 p.Ti) := by
  have hshift : Tendsto (fun η : ℝ ↦ η - Vl) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-Vl) tendsto_id
  refine ((tendsto_thetaLiquidEqual_atTop p (lambdal - Vl)).comp hshift).congr fun η ↦ ?_
  exact (thetaLiquidUnmatched_eq_shift p lambdal Vl η).symm

/-- Initial condition at $t \to 0^+$: for any fixed $x > 0$,
$\Theta^{\mathrm{L}}(x / (2\sqrt{t})) \to T_i$ as $t \to 0^+$. -/
theorem tendsto_thetaLiquidUnmatched_initial (p : BoundaryTempParams) (lambdal Vl : ℝ)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ thetaLiquidUnmatched p lambdal Vl (similarityVar x t))
      (𝓝[>] 0) (𝓝 p.Ti) :=
  (tendsto_thetaLiquidUnmatched_atTop p lambdal Vl).comp
    (tendsto_similarityVar_initial_atTop hx)

/-- Strict monotonicity of `thetaLiquidUnmatched` on $\mathbb{R}$. -/
theorem strictMono_thetaLiquidUnmatched (p : BoundaryTempParams) (lambdal Vl : ℝ) :
    StrictMono (thetaLiquidUnmatched p lambdal Vl) := fun a b hab ↦ by
  rw [thetaLiquidUnmatched_eq_shift, thetaLiquidUnmatched_eq_shift]
  exact strictMono_thetaLiquidEqual p (lambdal - Vl) (sub_lt_sub_right hab Vl)

/-- Strict positivity of `thetaLiquidUnmatchedDeriv` everywhere on $\mathbb{R}$. -/
theorem thetaLiquidUnmatchedDeriv_pos (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    0 < thetaLiquidUnmatchedDeriv p lambdal Vl η := by
  rw [thetaLiquidUnmatchedDeriv_def]
  exact mul_pos (div_pos (sub_pos.mpr p.hTi) (erfc_pos _))
    (mul_pos (div_pos (by norm_num) (mul_pos (Real.sqrt_pos.mpr Real.pi_pos)
      (Real.sqrt_pos.mpr p.αL_pos))) (Real.exp_pos _))

/-- First derivative identity for `thetaLiquidUnmatched`. -/
theorem hasDerivAt_thetaLiquidUnmatched (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    HasDerivAt (thetaLiquidUnmatched p lambdal Vl)
      (thetaLiquidUnmatchedDeriv p lambdal Vl η) η := by
  have hcomp := (hasDerivAt_thetaLiquidEqual p (lambdal - Vl) (η - Vl)).comp η
    ((hasDerivAt_id η).sub_const Vl)
  convert hcomp using 1
  · funext z; exact thetaLiquidUnmatched_eq_shift p lambdal Vl z
  · rw [thetaLiquidUnmatchedDeriv_eq_shift, mul_one]

/-- First derivative identity for `thetaLiquidUnmatchedDeriv`. -/
theorem hasDerivAt_thetaLiquidUnmatchedDeriv (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    HasDerivAt (thetaLiquidUnmatchedDeriv p lambdal Vl)
      (-(2 * (η - Vl) / p.αL) * thetaLiquidUnmatchedDeriv p lambdal Vl η) η := by
  have hcomp := (hasDerivAt_thetaLiquidEqualDeriv p (lambdal - Vl) (η - Vl)).comp η
    ((hasDerivAt_id η).sub_const Vl)
  convert hcomp using 1
  · funext z; exact thetaLiquidUnmatchedDeriv_eq_shift p lambdal Vl z
  · rw [thetaLiquidUnmatchedDeriv_eq_shift, mul_one]

/-- `thetaLiquidUnmatched` satisfies the liquid similarity ODE
$\alpha^{\mathrm{L}} \Theta'' + 2(\eta - V_l) \Theta' = 0$ everywhere on $\mathbb{R}$. -/
theorem thetaLiquidUnmatched_satisfies_ode (p : BoundaryTempParams) (lambdal Vl η : ℝ) :
    p.αL * deriv (thetaLiquidUnmatchedDeriv p lambdal Vl) η +
      2 * (η - Vl) * thetaLiquidUnmatchedDeriv p lambdal Vl η = 0 := by
  rw [(hasDerivAt_thetaLiquidUnmatchedDeriv p lambdal Vl η).deriv]
  have hα := p.αL_ne_zero; field_simp [hα]; ring

/-- Shifted integrating-factor derivative identity: any $C^2$ solution of
$\alpha^{\mathrm{L}} y'' + 2(\eta - V_l) y' = 0$ satisfies
$\frac{\mathrm{d}}{\mathrm{d}\eta}\left[\exp((\eta - V_l)^2/\alpha^{\mathrm{L}})\,y'(\eta)
\right] = 0$. -/
theorem hasDerivAt_liquid_integrating_factor (p : BoundaryTempParams) {Vl η : ℝ} {y' : ℝ → ℝ}
    (hy' : DifferentiableAt ℝ y' η)
    (hode : p.αL * deriv y' η + 2 * (η - Vl) * y' η = 0) :
    HasDerivAt (fun z ↦ Real.exp ((z - Vl) ^ 2 / p.αL) * y' z) 0 η := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - Vl) 1 η := (hasDerivAt_id η).sub_const Vl
  have hsq : HasDerivAt (fun z : ℝ ↦ (z - Vl) ^ 2) (2 * (η - Vl)) η := by
    have hp := (hasDerivAt_pow 2 (η - Vl)).comp η hsub
    simpa [Function.comp_def, mul_one] using hp
  have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp ((z - Vl) ^ 2 / p.αL))
      (Real.exp ((η - Vl) ^ 2 / p.αL) * (2 * (η - Vl) / p.αL)) η := by
    have hc := (hsq.div_const p.αL).exp
    convert hc using 1
  have hdiv : deriv y' η = -(2 * (η - Vl) / p.αL) * y' η := by
    field_simp [p.αL_ne_zero]; linarith
  have hprod := hexp.mul hy'.hasDerivAt
  rw [hdiv] at hprod
  exact hprod.congr_deriv (by ring)

/-- Uniqueness of the unequal-density liquid similarity ODE solution on $[\lambda_l, \infty)$
under $\Theta(\lambda_l) = T^{\mathrm{liq}}$ and $\Theta(\eta) \to T_i$ as $\eta \to +\infty$,
via reduction to the shifted integrating factor $\exp((\eta - V_l)^2/\alpha^{\mathrm{L}}) y'(\eta)
= \mathrm{const}$. -/
theorem eq_thetaLiquidUnmatched_of_ode (p : BoundaryTempParams) (lambdal Vl : ℝ)
    {y y' : ℝ → ℝ} (hy_cont : ContinuousOn y (Ici lambdal))
    (hy1 : ∀ η ∈ Ioi lambdal, HasDerivAt y (y' η) η)
    (hy2 : ∀ η ∈ Ioi lambdal, DifferentiableAt ℝ y' η)
    (hode : ∀ η ∈ Ioi lambdal, p.αL * deriv y' η + 2 * (η - Vl) * y' η = 0)
    (hbcl : y lambdal = p.Tliq) (hbc_inf : Tendsto y atTop (𝓝 p.Ti)) :
    ∀ η ∈ Ici lambdal, y η = thetaLiquidUnmatched p lambdal Vl η := by
  let z : ℝ → ℝ := fun ξ ↦ y (ξ + Vl)
  let z' : ℝ → ℝ := fun ξ ↦ y' (ξ + Vl)
  have hz_cont : ContinuousOn z (Ici (lambdal - Vl)) :=
    hy_cont.comp (continuous_id.add continuous_const).continuousOn
      fun ξ (hξ : lambdal - Vl ≤ ξ) ↦ show lambdal ≤ ξ + Vl by linarith
  have hz1 : ∀ ξ ∈ Ioi (lambdal - Vl), HasDerivAt z (z' ξ) ξ := fun ξ hξ ↦ by
    have hξ' : ξ + Vl ∈ Ioi lambdal := by dsimp [Ioi] at hξ ⊢; linarith
    have hc := (hy1 (ξ + Vl) hξ').comp ξ ((hasDerivAt_id ξ).add_const Vl)
    simpa [z, z', Function.comp_def, mul_one] using hc
  have hz2 : ∀ ξ ∈ Ioi (lambdal - Vl), DifferentiableAt ℝ z' ξ := fun ξ hξ ↦ by
    have hξ' : ξ + Vl ∈ Ioi lambdal := by dsimp [Ioi] at hξ ⊢; linarith
    exact ((hy2 (ξ + Vl) hξ').hasDerivAt.comp ξ
      ((hasDerivAt_id ξ).add_const Vl)).differentiableAt
  have hz_ode : ∀ ξ ∈ Ioi (lambdal - Vl), p.αL * deriv z' ξ + 2 * ξ * z' ξ = 0 := fun ξ hξ ↦ by
    have hξ' : ξ + Vl ∈ Ioi lambdal := by dsimp [Ioi] at hξ ⊢; linarith
    have hcomp : HasDerivAt z' (deriv y' (ξ + Vl) * 1) ξ :=
      ((hy2 (ξ + Vl) hξ').hasDerivAt).comp ξ ((hasDerivAt_id ξ).add_const Vl)
    rw [hcomp.deriv, mul_one]
    simpa [z', add_sub_cancel_right] using hode (ξ + Vl) hξ'
  have hz_bc : z (lambdal - Vl) = p.Tliq := by dsimp [z]; rw [sub_add_cancel, hbcl]
  have hz_inf : Tendsto z atTop (𝓝 p.Ti) :=
    hbc_inf.comp (tendsto_atTop_add_const_right atTop Vl tendsto_id)
  have heq := eq_thetaLiquidEqual_of_ode p (lambdal - Vl) hz_cont hz1 hz2 hz_ode hz_bc hz_inf
  intro η hη
  have hη_mem : η - Vl ∈ Ici (lambdal - Vl) := sub_le_sub_right hη Vl
  have hres := heq (η - Vl) hη_mem
  dsimp [z] at hres; rw [sub_add_cancel] at hres
  rw [hres, thetaLiquidUnmatched_eq_shift]

end Papers.arxiv_2608_00960
