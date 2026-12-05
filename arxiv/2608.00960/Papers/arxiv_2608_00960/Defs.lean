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

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Shared Definitions, Thermophysical Parameters, and Staggered Grid

Core parameter records, derived thermophysical scalars, mixture density and bulk-volume enthalpy
closure, 2D uniform staggered Cartesian grid carrier, and aluminum solidification benchmark
instantiations for the variable-density mushy Stefan problem and improved low-Mach enthalpy
method.

## Main declarations

- `Papers.arxiv_2608_00960.ThermophysicalParams`,
  `Papers.arxiv_2608_00960.BoundaryTempParams`,
  `Papers.arxiv_2608_00960.StaggeredGrid2D`
- `Papers.arxiv_2608_00960.ThermophysicalParams.ΔT`, `hsol`, `hliq`, `effectiveHeatCap`,
  `ρT`, `αS`, `αL`, `αM`, `densityOfFraction`, `SatisfiesEnthalpyClosure`, `mushyDensity`, `Γ`
- `Papers.arxiv_2608_00960.aluminumBase`, `Papers.arxiv_2608_00960.aluminumEqualDensity`,
  `Papers.arxiv_2608_00960.aluminumLowRatio`, `Papers.arxiv_2608_00960.aluminumLargeRatio`,
  `Papers.arxiv_2608_00960.aluminumLargeRatioRapid`

## Source correspondence

- `paper.tex`:
  - `sec_enthalpy_justification`, `eq:hsol_general`, `eq:hliq_general`, `eqn_rho_mixture`,
    `eqn_mushy_enthalpy_closure`, `eqn_mushy_density_unmatched_T`, `eqn_hm`:
    thermophysical parameters, derived scalars, mixture density, and volumetric heat capacity.
  - `subsec_sharpvsmushy_results`, `tab_thermophys_properties_Al`, `subsec_no_volume_change`,
    `subsec_Low_volume_expansion_case`, `subsec_Large_volume_expansion_case`,
    `sec_large_ratio_faster_phase_change`: aluminum benchmark parameter sets.
  - `Spatial discretization`, `fig_cfd_grid`: `StaggeredGrid2D`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_00960

open Set

/-! ### Thermophysical Parameter and Boundary Temperature Structures -/

/-- Thermophysical properties of a phase-change material across solid, mushy, and liquid
regions, including densities, specific heats, conductivities, latent heat, and phase-change
and reference temperatures. -/
@[ext]
structure ThermophysicalParams where
  /-- Solid-phase density $\rho^{\mathrm{S}} > 0$. -/
  ρS : ℝ
  /-- Liquid-phase density $\rho^{\mathrm{L}} > 0$. -/
  ρL : ℝ
  /-- Solid-phase specific heat capacity $C^{\mathrm{S}} > 0$. -/
  CS : ℝ
  /-- Liquid-phase specific heat capacity $C^{\mathrm{L}} > 0$. -/
  CL : ℝ
  /-- Mushy-region sensible specific heat capacity $\bar{C} > 0$. -/
  Cbar : ℝ
  /-- Solid-phase thermal conductivity $\kappa^{\mathrm{S}} > 0$. -/
  κS : ℝ
  /-- Liquid-phase thermal conductivity $\kappa^{\mathrm{L}} > 0$. -/
  κL : ℝ
  /-- Mushy-region thermal conductivity $\kappa^{\mathrm{M}} > 0$. -/
  κM : ℝ
  /-- Latent heat of melting $L \ge 0$. -/
  L : ℝ
  /-- Solidus temperature $T^{\mathrm{sol}}$. -/
  Tsol : ℝ
  /-- Liquidus temperature $T^{\mathrm{liq}} > T^{\mathrm{sol}}$. -/
  Tliq : ℝ
  /-- Reference temperature $T_r$. -/
  Tr : ℝ
  /-- Positivity of solid density. -/
  hρS : 0 < ρS
  /-- Positivity of liquid density. -/
  hρL : 0 < ρL
  /-- Positivity of solid specific heat capacity. -/
  hCS : 0 < CS
  /-- Positivity of liquid specific heat capacity. -/
  hCL : 0 < CL
  /-- Positivity of mushy sensible specific heat capacity. -/
  hCbar : 0 < Cbar
  /-- Positivity of solid thermal conductivity. -/
  hκS : 0 < κS
  /-- Positivity of liquid thermal conductivity. -/
  hκL : 0 < κL
  /-- Positivity of mushy thermal conductivity. -/
  hκM : 0 < κM
  /-- Nonnegativity of latent heat of melting. -/
  hL : 0 ≤ L
  /-- Strict ordering $T^{\mathrm{sol}} < T^{\mathrm{liq}}$. -/
  hT_lt : Tsol < Tliq

/-- Thermophysical parameters extended with boundary solidification temperature $T_0$,
initial/far-field liquid temperature $T_i$, and melting isotherm temperature $T_m$ satisfying
$T_0 < T^{\mathrm{sol}} < T_m < T^{\mathrm{liq}} < T_i$. -/
@[ext]
structure BoundaryTempParams extends ThermophysicalParams where
  /-- Left boundary solidification temperature $T_0 < T^{\mathrm{sol}}$. -/
  T0 : ℝ
  /-- Initial and right-boundary liquid temperature $T_i > T^{\mathrm{liq}}$. -/
  Ti : ℝ
  /-- Melting isotherm temperature $T_m \in (T^{\mathrm{sol}}, T^{\mathrm{liq}})$. -/
  Tm : ℝ
  /-- Left boundary temperature lies strictly below $T^{\mathrm{sol}}$. -/
  hT0 : T0 < Tsol
  /-- Initial liquid temperature lies strictly above $T^{\mathrm{liq}}$. -/
  hTi : Tliq < Ti
  /-- Melting temperature lies strictly above $T^{\mathrm{sol}}$. -/
  hTm_lo : Tsol < Tm
  /-- Melting temperature lies strictly below $T^{\mathrm{liq}}$. -/
  hTm_hi : Tm < Tliq

/-- Uniform two-dimensional staggered Cartesian grid with $N_x \times N_y$ cells and positive cell
spacings $\Delta x, \Delta y > 0$. -/
@[ext]
structure StaggeredGrid2D where
  /-- Number of grid cells in the $x$-direction. -/
  Nx : ℕ
  /-- Number of grid cells in the $y$-direction. -/
  Ny : ℕ
  /-- Positivity of `Nx`. -/
  hNx : 0 < Nx
  /-- Positivity of `Ny`. -/
  hNy : 0 < Ny
  /-- Uniform cell width $\Delta x > 0$. -/
  Δx : ℝ
  /-- Uniform cell height $\Delta y > 0$. -/
  Δy : ℝ
  /-- Positivity of `Δx`. -/
  hΔx : 0 < Δx
  /-- Positivity of `Δy`. -/
  hΔy : 0 < Δy

/-- `NeZero` instance for `g.Nx` derived from `g.hNx`. -/
instance instNeZeroNx (g : StaggeredGrid2D) : NeZero g.Nx := ⟨g.hNx.ne'⟩

/-- `NeZero` instance for `g.Ny` derived from `g.hNy`. -/
instance instNeZeroNy (g : StaggeredGrid2D) : NeZero g.Ny := ⟨g.hNy.ne'⟩

namespace ThermophysicalParams

variable (p : ThermophysicalParams)

/-! ### Derived Thermophysical Quantities -/

/-- Phase-change temperature interval $\Delta T = T^{\mathrm{liq}} - T^{\mathrm{sol}}$. -/
def ΔT : ℝ := p.Tliq - p.Tsol

/-- Unfolding identity for `ThermophysicalParams.ΔT`. -/
lemma ΔT_def : p.ΔT = p.Tliq - p.Tsol := by rfl

/-- Positivity of the phase-change temperature interval $\Delta T > 0$. -/
lemma ΔT_pos : 0 < p.ΔT := sub_pos.mpr p.hT_lt

/-- Nonvanishing of the phase-change temperature interval $\Delta T \ne 0$. -/
lemma ΔT_ne_zero : p.ΔT ≠ 0 := p.ΔT_pos.ne'

/-- Solidus specific enthalpy $h^{\mathrm{sol}} = C^{\mathrm{S}}(T^{\mathrm{sol}} - T_r)$. -/
def hsol : ℝ := p.CS * (p.Tsol - p.Tr)

/-- Unfolding identity for `ThermophysicalParams.hsol`. -/
lemma hsol_def : p.hsol = p.CS * (p.Tsol - p.Tr) := by rfl

/-- Liquidus specific enthalpy $h^{\mathrm{liq}} = h^{\mathrm{sol}} + L + \bar{C}\Delta T$. -/
def hliq : ℝ := p.hsol + p.L + p.Cbar * p.ΔT

/-- Unfolding identity for `ThermophysicalParams.hliq`. -/
lemma hliq_def : p.hliq = p.hsol + p.L + p.Cbar * p.ΔT := by rfl

/-- Constant effective heat capacity parameter $A = \bar{C} + L / \Delta T$. -/
noncomputable def effectiveHeatCap : ℝ := p.Cbar + p.L / p.ΔT

/-- Unfolding identity for `ThermophysicalParams.effectiveHeatCap`. -/
lemma effectiveHeatCap_def : p.effectiveHeatCap = p.Cbar + p.L / p.ΔT := by rfl

/-- Positivity of `effectiveHeatCap`. -/
lemma effectiveHeatCap_pos : 0 < p.effectiveHeatCap := by
  rw [effectiveHeatCap_def]; linarith [p.hCbar, div_nonneg p.hL p.ΔT_pos.le]

/-- Nonvanishing of `effectiveHeatCap`. -/
lemma effectiveHeatCap_ne_zero : p.effectiveHeatCap ≠ 0 := p.effectiveHeatCap_pos.ne'

/-- Identity $h^{\mathrm{liq}} - h^{\mathrm{sol}} = A\,\Delta T$. -/
lemma hliq_sub_hsol : p.hliq - p.hsol = p.effectiveHeatCap * p.ΔT := by
  rw [hliq_def, effectiveHeatCap_def]; have hΔ := p.ΔT_ne_zero; field_simp [hΔ]; ring

/-- Strict ordering $h^{\mathrm{sol}} < h^{\mathrm{liq}}$. -/
lemma hsol_lt_hliq : p.hsol < p.hliq := by
  linarith [p.hliq_sub_hsol, mul_pos p.effectiveHeatCap_pos p.ΔT_pos]

/-- Nonvanishing of $h^{\mathrm{liq}} - h^{\mathrm{sol}}$. -/
lemma hliq_sub_hsol_ne_zero : p.hliq - p.hsol ≠ 0 := (sub_pos.mpr p.hsol_lt_hliq).ne'

/-- Mushy-region density slope $\rho_T = (\rho^{\mathrm{L}} - \rho^{\mathrm{S}})/\Delta T$. -/
noncomputable def ρT : ℝ := (p.ρL - p.ρS) / p.ΔT

/-- Unfolding identity for `ThermophysicalParams.ρT`. -/
lemma ρT_def : p.ρT = (p.ρL - p.ρS) / p.ΔT := by rfl

/-- The density slope $\rho_T$ vanishes iff $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$. -/
@[simp] lemma ρT_eq_zero_iff : p.ρT = 0 ↔ p.ρS = p.ρL := by
  rw [ρT_def, div_eq_zero_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ absurd h2 p.ΔT_ne_zero),
    fun h ↦ Or.inl (by linarith)⟩

/-- Strict positivity of $\rho_T$ when $\rho^{\mathrm{S}} < \rho^{\mathrm{L}}$. -/
lemma ρT_pos (hρ : p.ρS < p.ρL) : 0 < p.ρT := by
  rw [ρT_def]; exact div_pos (sub_pos.mpr hρ) p.ΔT_pos

/-- Solid thermal diffusivity
$\alpha^{\mathrm{S}} = \kappa^{\mathrm{S}}/(\rho^{\mathrm{S}} C^{\mathrm{S}})$. -/
noncomputable def αS : ℝ := p.κS / (p.ρS * p.CS)

/-- Unfolding identity for `ThermophysicalParams.αS`. -/
lemma αS_def : p.αS = p.κS / (p.ρS * p.CS) := by rfl

/-- Positivity of solid thermal diffusivity $\alpha^{\mathrm{S}} > 0$. -/
lemma αS_pos : 0 < p.αS := div_pos p.hκS (mul_pos p.hρS p.hCS)

/-- Nonvanishing of solid thermal diffusivity $\alpha^{\mathrm{S}} \ne 0$. -/
lemma αS_ne_zero : p.αS ≠ 0 := p.αS_pos.ne'

/-- Liquid thermal diffusivity
$\alpha^{\mathrm{L}} = \kappa^{\mathrm{L}}/(\rho^{\mathrm{L}} C^{\mathrm{L}})$. -/
noncomputable def αL : ℝ := p.κL / (p.ρL * p.CL)

/-- Unfolding identity for `ThermophysicalParams.αL`. -/
lemma αL_def : p.αL = p.κL / (p.ρL * p.CL) := by rfl

/-- Positivity of liquid thermal diffusivity $\alpha^{\mathrm{L}} > 0$. -/
lemma αL_pos : 0 < p.αL := div_pos p.hκL (mul_pos p.hρL p.hCL)

/-- Nonvanishing of liquid thermal diffusivity $\alpha^{\mathrm{L}} \ne 0$. -/
lemma αL_ne_zero : p.αL ≠ 0 := p.αL_pos.ne'

/-- Mushy thermal diffusivity
$\alpha^{\mathrm{M}} = \kappa^{\mathrm{M}}/(\rho^{\mathrm{S}} A)$. -/
noncomputable def αM : ℝ := p.κM / (p.ρS * p.effectiveHeatCap)

/-- Unfolding identity for `ThermophysicalParams.αM`. -/
lemma αM_def : p.αM = p.κM / (p.ρS * p.effectiveHeatCap) := by rfl

/-- Positivity of mushy thermal diffusivity $\alpha^{\mathrm{M}} > 0$. -/
lemma αM_pos : 0 < p.αM := div_pos p.hκM (mul_pos p.hρS p.effectiveHeatCap_pos)

/-- Nonvanishing of mushy thermal diffusivity $\alpha^{\mathrm{M}} \ne 0$. -/
lemma αM_ne_zero : p.αM ≠ 0 := p.αM_pos.ne'

/-! ### Mixture Density, Bulk-Volume Enthalpy Closure, and Volumetric Heat Capacity -/

/-- Mixture density
$\rho(\varphi) = \varphi \rho^{\mathrm{L}} + (1 - \varphi)\rho^{\mathrm{S}}$. -/
def densityOfFraction (φ : ℝ) : ℝ := φ * p.ρL + (1 - φ) * p.ρS

/-- Unfolding identity for `ThermophysicalParams.densityOfFraction`. -/
lemma densityOfFraction_def (φ : ℝ) :
    p.densityOfFraction φ = φ * p.ρL + (1 - φ) * p.ρS := by rfl

/-- At solid fraction ($\varphi = 0$), the mixture density equals $\rho^{\mathrm{S}}$. -/
@[simp] lemma densityOfFraction_zero : p.densityOfFraction 0 = p.ρS := by
  rw [densityOfFraction_def]; ring

/-- At liquid fraction ($\varphi = 1$), the mixture density equals $\rho^{\mathrm{L}}$. -/
@[simp] lemma densityOfFraction_one : p.densityOfFraction 1 = p.ρL := by
  rw [densityOfFraction_def]; ring

/-- Positivity of the mixture density for $\varphi \in [0, 1]$. -/
lemma densityOfFraction_pos {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) : 0 < p.densityOfFraction φ := by
  rw [densityOfFraction_def]
  rcases eq_or_lt_of_le h0 with rfl | h0'
  · linarith [p.hρS]
  · linarith [mul_pos h0' p.hρL, mul_nonneg (sub_nonneg.mpr h1) p.hρS.le]

/-- Lower bound $\min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}}) \le \rho(\varphi)$ on $[0, 1]$. -/
lemma min_le_densityOfFraction {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    min p.ρS p.ρL ≤ p.densityOfFraction φ := by
  rw [densityOfFraction_def]
  nlinarith [min_le_left p.ρS p.ρL, min_le_right p.ρS p.ρL, sub_nonneg.mpr h1]

/-- Upper bound $\rho(\varphi) \le \max(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$ on $[0, 1]$. -/
lemma densityOfFraction_le_max {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ 1) :
    p.densityOfFraction φ ≤ max p.ρS p.ρL := by
  rw [densityOfFraction_def]
  nlinarith [le_max_left p.ρS p.ρL, le_max_right p.ρS p.ρL, sub_nonneg.mpr h1]

/-- For equal densities $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$, mixture density is constant. -/
lemma densityOfFraction_eq_of_eq_density (hρ : p.ρS = p.ρL) (φ : ℝ) :
    p.densityOfFraction φ = p.ρS := by
  rw [densityOfFraction_def, ← hρ]; ring

/-- Derivative of `densityOfFraction` with respect to $\varphi$. -/
lemma hasDerivAt_densityOfFraction (φ : ℝ) :
    HasDerivAt p.densityOfFraction (p.ρL - p.ρS) φ := by
  have heq : p.densityOfFraction = fun z ↦ z * p.ρL + (1 - z) * p.ρS :=
    funext fun z ↦ p.densityOfFraction_def z
  rw [heq]
  have h1 : HasDerivAt (fun z ↦ z * p.ρL) (1 * p.ρL) φ :=
    HasDerivAt.mul_const (hasDerivAt_id φ) p.ρL
  have h2 : HasDerivAt (fun z ↦ (1 - z) * p.ρS) (-1 * p.ρS) φ :=
    HasDerivAt.mul_const (HasDerivAt.const_sub 1 (hasDerivAt_id φ)) p.ρS
  refine (h1.add h2).congr_deriv ?_; ring

/-- Bulk-volume linear enthalpy closure condition:
$\rho(\varphi)\,h^{\mathrm{M}} = (1 - \varphi)\rho^{\mathrm{S}} h^{\mathrm{sol}} +
\varphi \rho^{\mathrm{L}} h^{\mathrm{liq}}$. -/
def SatisfiesEnthalpyClosure (φ hm : ℝ) : Prop :=
  p.densityOfFraction φ * hm = (1 - φ) * p.ρS * p.hsol + φ * p.ρL * p.hliq

/-- Unfolding identity for `SatisfiesEnthalpyClosure`. -/
lemma satisfiesEnthalpyClosure_def (φ hm : ℝ) :
    p.SatisfiesEnthalpyClosure φ hm =
      (p.densityOfFraction φ * hm = (1 - φ) * p.ρS * p.hsol + φ * p.ρL * p.hliq) := by rfl

/-- Equivalent incremental form of `SatisfiesEnthalpyClosure`. -/
lemma satisfiesEnthalpyClosure_iff (φ hm : ℝ) :
    p.SatisfiesEnthalpyClosure φ hm ↔
      p.densityOfFraction φ * (hm - p.hsol) = φ * p.ρL * (p.hliq - p.hsol) := by
  rw [satisfiesEnthalpyClosure_def, densityOfFraction_def]; constructor <;> intro h <;> linarith

/-- Mushy-region density $\rho(T) = \rho^{\mathrm{S}} + \rho_T(T - T^{\mathrm{sol}})$. -/
noncomputable def mushyDensity (T : ℝ) : ℝ := p.ρS + p.ρT * (T - p.Tsol)

/-- Unfolding identity for `ThermophysicalParams.mushyDensity`. -/
lemma mushyDensity_def (T : ℝ) : p.mushyDensity T = p.ρS + p.ρT * (T - p.Tsol) := by rfl

/-- At the solidus temperature, `mushyDensity` equals $\rho^{\mathrm{S}}$. -/
@[simp] lemma mushyDensity_Tsol : p.mushyDensity p.Tsol = p.ρS := by rw [mushyDensity_def]; ring

/-- At the liquidus temperature, `mushyDensity` equals $\rho^{\mathrm{L}}$. -/
@[simp] lemma mushyDensity_Tliq : p.mushyDensity p.Tliq = p.ρL := by
  rw [mushyDensity_def, ρT_def, ← ΔT_def, div_mul_cancel₀ _ p.ΔT_ne_zero]; ring

/-- Positivity of `mushyDensity` on $[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma mushyDensity_pos {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    0 < p.mushyDensity T := by
  rw [mushyDensity_def, ρT_def]
  have hΔ := p.ΔT_ne_zero
  have h1 : (p.ρS + (p.ρL - p.ρS) / p.ΔT * (T - p.Tsol)) * p.ΔT =
      p.ρS * (p.Tliq - T) + p.ρL * (T - p.Tsol) := by
    rw [ΔT_def] at *; field_simp [hΔ]; ring
  have hrhs : 0 < p.ρS * (p.Tliq - T) + p.ρL * (T - p.Tsol) := by
    rcases eq_or_lt_of_le hlo with rfl | hlo'
    · linarith [mul_pos p.hρS (sub_pos.mpr p.hT_lt)]
    · linarith [mul_nonneg p.hρS.le (sub_nonneg.mpr hhi), mul_pos p.hρL (sub_pos.mpr hlo')]
  nlinarith [p.ΔT_pos]

/-- Lower bound $\min(\rho^{\mathrm{S}}, \rho^{\mathrm{L}}) \le \rho(T)$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma min_le_mushyDensity {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    min p.ρS p.ρL ≤ p.mushyDensity T := by
  rw [mushyDensity_def, ρT_def]
  have hmul : (p.ρS + (p.ρL - p.ρS) / p.ΔT * (T - p.Tsol) - min p.ρS p.ρL) * p.ΔT =
      (p.ρS - min p.ρS p.ρL) * (p.Tliq - T) + (p.ρL - min p.ρS p.ρL) * (T - p.Tsol) := by
    have hΔ := p.ΔT_ne_zero; rw [ΔT_def] at *; field_simp [hΔ]; ring
  have hnn : 0 ≤ (p.ρS - min p.ρS p.ρL) * (p.Tliq - T) +
      (p.ρL - min p.ρS p.ρL) * (T - p.Tsol) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (min_le_left _ _)) (sub_nonneg.mpr hhi))
      (mul_nonneg (sub_nonneg.mpr (min_le_right _ _)) (sub_nonneg.mpr hlo))
  nlinarith [p.ΔT_pos]

/-- Upper bound $\rho(T) \le \max(\rho^{\mathrm{S}}, \rho^{\mathrm{L}})$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma mushyDensity_le_max {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.mushyDensity T ≤ max p.ρS p.ρL := by
  rw [mushyDensity_def, ρT_def]
  have hmul : (max p.ρS p.ρL - (p.ρS + (p.ρL - p.ρS) / p.ΔT * (T - p.Tsol))) * p.ΔT =
      (max p.ρS p.ρL - p.ρS) * (p.Tliq - T) + (max p.ρS p.ρL - p.ρL) * (T - p.Tsol) := by
    have hΔ := p.ΔT_ne_zero; rw [ΔT_def] at *; field_simp [hΔ]; ring
  have hnn : 0 ≤ (max p.ρS p.ρL - p.ρS) * (p.Tliq - T) +
      (max p.ρS p.ρL - p.ρL) * (T - p.Tsol) :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr (le_max_left _ _)) (sub_nonneg.mpr hhi))
      (mul_nonneg (sub_nonneg.mpr (le_max_right _ _)) (sub_nonneg.mpr hlo))
  nlinarith [p.ΔT_pos]

/-- Derivative of `mushyDensity` with respect to temperature. -/
lemma hasDerivAt_mushyDensity (T : ℝ) : HasDerivAt p.mushyDensity p.ρT T := by
  have heq : p.mushyDensity = fun x ↦ p.ρS + p.ρT * (x - p.Tsol) :=
    funext fun x ↦ p.mushyDensity_def x
  rw [heq]
  have h1 : HasDerivAt (fun x ↦ p.ρS + p.ρT * (x - p.Tsol)) (p.ρT * 1) T :=
    (((hasDerivAt_id T).sub_const p.Tsol).const_mul p.ρT).const_add p.ρS
  rw [mul_one] at h1; exact h1

/-- Effective volumetric heat capacity $\Gamma(T) = \rho^{\mathrm{L}} \rho^{\mathrm{S}} A /
\rho(T)$. -/
noncomputable def Γ (T : ℝ) : ℝ := p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity T

/-- Unfolding identity for `ThermophysicalParams.Γ`. -/
lemma Γ_def (T : ℝ) : p.Γ T = p.ρL * p.ρS * p.effectiveHeatCap / p.mushyDensity T := by rfl

/-- Positivity of $\Gamma(T)$ on $[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma Γ_pos {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) : 0 < p.Γ T :=
  div_pos (mul_pos (mul_pos p.hρL p.hρS) p.effectiveHeatCap_pos) (p.mushyDensity_pos hlo hhi)

/-- Cancellation identity $\Gamma(T)\,\rho(T) = \rho^{\mathrm{L}} \rho^{\mathrm{S}} A$ on
$[T^{\mathrm{sol}}, T^{\mathrm{liq}}]$. -/
lemma Γ_mul_mushyDensity {T : ℝ} (hlo : p.Tsol ≤ T) (hhi : T ≤ p.Tliq) :
    p.Γ T * p.mushyDensity T = p.ρL * p.ρS * p.effectiveHeatCap := by
  rw [Γ_def, div_mul_cancel₀ _ (p.mushyDensity_pos hlo hhi).ne']

/-- Equal-density specialization $\Gamma(T) = \rho^{\mathrm{S}} A$. -/
lemma Γ_eq_of_eq_density (hρ : p.ρS = p.ρL) (T : ℝ) : p.Γ T = p.ρS * p.effectiveHeatCap := by
  rw [Γ_def, mushyDensity_def, ρT_def, ← hρ]; have hρS_ne := p.hρS.ne'; field_simp [hρS_ne]; ring

end ThermophysicalParams

/-! ### Concrete Aluminum Benchmark Parameter Instantiations -/

/-- Shared constructor for the aluminum solidification benchmark cases with solid density
$\rho^{\mathrm{S}}$, left boundary temperature $T_0$, and symmetric mushy width $\Delta T$. -/
noncomputable def aluminumBase (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) : BoundaryTempParams where
  ρS := ρS
  ρL := 2700
  CS := 910
  CL := 1042.4
  Cbar := (910 + 1042.4) / 2
  κS := 211
  κL := 91
  κM := (211 + 91) / 2
  L := 383840
  Tsol := 933.6 - ΔT / 2
  Tliq := 933.6 + ΔT / 2
  Tr := 933.6
  T0 := T0
  Ti := 978.6
  Tm := 933.6
  hρS := hρS
  hρL := by norm_num
  hCS := by norm_num
  hCL := by norm_num
  hCbar := by norm_num
  hκS := by norm_num
  hκL := by norm_num
  hκM := by norm_num
  hL := by norm_num
  hT_lt := by linarith
  hT0 := hT0
  hTi := by linarith
  hTm_lo := by linarith
  hTm_hi := by linarith

/-- Field projection formulas for `aluminumBase`. -/
@[simp] lemma aluminumBase_ρS (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).ρS = ρS := by rfl

@[simp] lemma aluminumBase_ρL (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).ρL = 2700 := by rfl

@[simp] lemma aluminumBase_CS (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).CS = 910 := by rfl

@[simp] lemma aluminumBase_CL (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).CL = 1042.4 := by rfl

@[simp] lemma aluminumBase_Cbar (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Cbar = (910 + 1042.4) / 2 := by rfl

@[simp] lemma aluminumBase_κS (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).κS = 211 := by rfl

@[simp] lemma aluminumBase_κL (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).κL = 91 := by rfl

@[simp] lemma aluminumBase_κM (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).κM = (211 + 91) / 2 := by rfl

@[simp] lemma aluminumBase_L (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).L = 383840 := by rfl

@[simp] lemma aluminumBase_Tsol (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Tsol = 933.6 - ΔT / 2 := by rfl

@[simp] lemma aluminumBase_Tliq (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Tliq = 933.6 + ΔT / 2 := by rfl

@[simp] lemma aluminumBase_Tr (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Tr = 933.6 := by rfl

@[simp] lemma aluminumBase_T0 (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).T0 = T0 := by rfl

@[simp] lemma aluminumBase_Ti (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Ti = 978.6 := by rfl

@[simp] lemma aluminumBase_Tm (ρS T0 ΔT : ℝ) (hρS : 0 < ρS) (hΔT : 0 < ΔT)
    (hT0 : T0 < 933.6 - ΔT / 2) (hΔT_lt : ΔT < 90) :
    (aluminumBase ρS T0 ΔT hρS hΔT hT0 hΔT_lt).Tm = 933.6 := by rfl

/-- Equal-density aluminum benchmark ($\rho^{\mathrm{S}} = \rho^{\mathrm{L}} = 2700$,
$T_0 = 298.6$, $T_m = T_r = 933.6$, $T_i = 978.6$) for $\Delta T \in (0, 90)$. -/
noncomputable def aluminumEqualDensity (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    BoundaryTempParams :=
  aluminumBase 2700 298.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt

/-- Unfolding identity for `aluminumEqualDensity`. -/
lemma aluminumEqualDensity_def (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    aluminumEqualDensity ΔT hΔT hΔT_lt =
      aluminumBase 2700 298.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt := by rfl

/-- Low-density-ratio aluminum benchmark ($\rho^{\mathrm{S}} = 1350$, $\rho^{\mathrm{L}} =
2700$, $T_0 = 298.6$, $T_m = T_r = 933.6$, $T_i = 978.6$) for $\Delta T \in (0, 90)$. -/
noncomputable def aluminumLowRatio (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    BoundaryTempParams :=
  aluminumBase 1350 298.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt

/-- Unfolding identity for `aluminumLowRatio`. -/
lemma aluminumLowRatio_def (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    aluminumLowRatio ΔT hΔT hΔT_lt =
      aluminumBase 1350 298.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt := by rfl

/-- Large-density-ratio aluminum benchmark ($\rho^{\mathrm{S}} = 5$, $\rho^{\mathrm{L}} =
2700$, $T_0 = 833.6$, $T_m = T_r = 933.6$, $T_i = 978.6$) for $\Delta T \in (0, 90)$. -/
noncomputable def aluminumLargeRatio (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    BoundaryTempParams :=
  aluminumBase 5 833.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt

/-- Unfolding identity for `aluminumLargeRatio`. -/
lemma aluminumLargeRatio_def (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    aluminumLargeRatio ΔT hΔT hΔT_lt =
      aluminumBase 5 833.6 ΔT (by norm_num) hΔT (by linarith) hΔT_lt := by rfl

/-- Rapid-solidification large-density-ratio aluminum benchmark ($\rho^{\mathrm{S}} = 5$,
$\rho^{\mathrm{L}} = 2700$, $T_0 = 533.6$, $\Delta T = 44$, $T_m = T_r = 933.6$,
$T_i = 978.6$). -/
noncomputable def aluminumLargeRatioRapid : BoundaryTempParams :=
  aluminumBase 5 533.6 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unfolding identity for `aluminumLargeRatioRapid`. -/
lemma aluminumLargeRatioRapid_def :
    aluminumLargeRatioRapid =
      aluminumBase 5 533.6 44 (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by rfl

/-- The equal-density aluminum benchmark satisfies $\rho^{\mathrm{S}} = \rho^{\mathrm{L}}$. -/
lemma aluminumEqualDensity_eq_density (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    (aluminumEqualDensity ΔT hΔT hΔT_lt).ρS = (aluminumEqualDensity ΔT hΔT hΔT_lt).ρL := by
  rw [aluminumEqualDensity_def, aluminumBase_ρS, aluminumBase_ρL]

/-- In the equal-density aluminum benchmark,
$\kappa^{\mathrm{M}} = (\kappa^{\mathrm{S}} + \kappa^{\mathrm{L}}) / 2$. -/
theorem aluminumEqualDensity_kappaM (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    (aluminumEqualDensity ΔT hΔT hΔT_lt).κM =
      ((aluminumEqualDensity ΔT hΔT hΔT_lt).κS +
        (aluminumEqualDensity ΔT hΔT hΔT_lt).κL) / 2 := by
  rw [aluminumEqualDensity_def, aluminumBase_κM, aluminumBase_κS, aluminumBase_κL]

/-- In the equal-density aluminum benchmark, $\bar{C} = (C^{\mathrm{S}} + C^{\mathrm{L}}) / 2$. -/
theorem aluminumEqualDensity_Cbar (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    (aluminumEqualDensity ΔT hΔT hΔT_lt).Cbar =
      ((aluminumEqualDensity ΔT hΔT hΔT_lt).CS +
        (aluminumEqualDensity ΔT hΔT hΔT_lt).CL) / 2 := by
  rw [aluminumEqualDensity_def, aluminumBase_Cbar, aluminumBase_CS, aluminumBase_CL]

/-- The low-density-ratio aluminum benchmark satisfies $\rho^{\mathrm{L}} / \rho^{\mathrm{S}}
= 2$. -/
lemma aluminumLowRatio_ratio (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    (aluminumLowRatio ΔT hΔT hΔT_lt).ρL / (aluminumLowRatio ΔT hΔT hΔT_lt).ρS = 2 := by
  rw [aluminumLowRatio_def, aluminumBase_ρL, aluminumBase_ρS]; norm_num

/-- The large-density-ratio aluminum benchmark satisfies $\rho^{\mathrm{L}} /
\rho^{\mathrm{S}} = 540$. -/
lemma aluminumLargeRatio_ratio (ΔT : ℝ) (hΔT : 0 < ΔT) (hΔT_lt : ΔT < 90) :
    (aluminumLargeRatio ΔT hΔT hΔT_lt).ρL / (aluminumLargeRatio ΔT hΔT hΔT_lt).ρS = 540 := by
  rw [aluminumLargeRatio_def, aluminumBase_ρL, aluminumBase_ρS]; norm_num

/-- The rapid-solidification aluminum benchmark satisfies $\rho^{\mathrm{L}} /
\rho^{\mathrm{S}} = 540$. -/
lemma aluminumLargeRatioRapid_ratio :
    aluminumLargeRatioRapid.ρL / aluminumLargeRatioRapid.ρS = 540 := by
  rw [aluminumLargeRatioRapid_def, aluminumBase_ρL, aluminumBase_ρS]; norm_num

/-- The rapid-solidification aluminum benchmark has phase-change interval $\Delta T = 44$. -/
lemma aluminumLargeRatioRapid_ΔT :
    aluminumLargeRatioRapid.toThermophysicalParams.ΔT = 44 := by
  rw [ThermophysicalParams.ΔT_def, aluminumLargeRatioRapid_def, aluminumBase_Tliq,
    aluminumBase_Tsol]
  norm_num

end Papers.arxiv_2608_00960
