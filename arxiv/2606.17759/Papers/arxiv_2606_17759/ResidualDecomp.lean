module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, "Time integration as
filtering: a space–time discretization-aware LES formulation", arXiv:2606.17759 (v1),
https://arxiv.org/abs/2606.17759v1. Original paper copyright (c) 2026 Syver Døving Agdestein,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See Papers/arxiv_2606_17759/README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection
public import Papers.arxiv_2606_17759.FilterSwap

import Mathlib.Analysis.Calculus.Taylor

/-!
# Space–Time Residual Flux Decomposition, Quadrature Order, and Lax–Wendroff Closures

Formalization of Section 3 (with connections to the Abstract, Section 2, and Section 5) of Syver
Døving Agdestein, *"Time integration as filtering: a space–time discretization-aware LES
formulation"* (`arXiv:2606.17759v1`).

In $\partial_t^\tau \bar{u}^h + \partial_x^h \overline{F(u)}^\tau = 0$, the space–time residual
flux $r^{h, \tau}(u) = \overline{F(u)}^\tau - f^h(\bar{u}^h)$ splits into three
$\tau$-independent spatial errors $(r^h_{\mathrm{LES}}, r^h_{\mathrm{num}}, r^h_{\mathrm{div}})$
plus a pure flux time-quadrature error $r^\tau_{\mathrm{time}}(u) = \overline{F(u)}^\tau - F(u)$
with zero temporal commutation term. Expanding $r^\tau_{\mathrm{time}}$ on classical solutions of
$\partial_t u + \partial_x f(u) = 0$ yields the Lax–Wendroff diffusion
$-\frac{\tau}{2}(f'(u))^2 \partial_x u + O(\tau^2)$, motivating the closure $m^{h, \tau}$.

## Main declarations

* `residualFlux`, `rLESFlux`, `rNumFlux`, `rDivFlux`, `rTimeFlux`, `residualFlux_eq_sum_four`,
  `rSpatialSum_eq`, `residualFlux_eq_spatial_add_rTimeFlux`,
  `residualFlux_sub_residualFlux_step_eq`: space–time residual flux and four-term decomposition.
* `fNum_add_residualFlux`, `stepAwareNumFlux_residualFlux_eq_target`,
  `forwardEulerFVStep_stepAware_residualFlux_eq_filtered`,
  `forwardEulerFVRollout_stepAware_residualFlux_eq_filtered`,
  `forwardEulerFVRollout_stepAware_residualFlux_conservationLaw`,
  `forwardEulerFVRollout_stepAware_residualFlux_viscousBurgers`: zero-error target reproduction.
* `mul_rTimeFlux_eq_integral_sub`, `rTimeFlux_eq_integral_sub_instantaneous`,
  `quadratureFluxError`, `quadratureFluxError_forwardEuler`,
  `quadratureFluxError_forwardEulerTableau`, `quadratureFluxError_monomial_eq_zero`,
  `abs_quadratureFluxError_le`, `quadratureFluxError_isBigO_pow`,
  `quadratureFluxError_isBigO_pow_of_hasQuadratureOrder`, `rTimeFlux_isBigO_tau`,
  `quadratureFluxError_implicitMidpoint_isBigO_sq`, `quadratureFluxError_heun_isBigO_sq`:
  left-rectangle quadrature identity and $O(\tau^p)$ quadrature error scaling.
* `abs_rTimeFlux_sub_half_tau_deriv_le`, `rTimeFlux_sub_half_tau_deriv_isBigO`,
  `deriv_flux_time_eq_neg_sq_deriv_space`,
  `deriv_flux_time_eq_neg_sq_deriv_space_of_conservationSolution`,
  `abs_rTimeFlux_convective_sub_laxWendroff_le`, `rTimeFlux_convective_laxWendroff_isBigO`,
  `rTimeFlux_convective_laxWendroff_isBigO_of_conservationSolution`, `laxWendroffViscosity`,
  `laxWendroffViscosity_nonneg`, `laxWendroffViscosity_pos`: Lax–Wendroff leading-order expansion.
* `smagorinskyFlux`, `laxWendroffClosureTerm`, `spaceTimeSmagorinskyFlux`,
  `spaceTimeSmagorinskyFlux_eq_add`, `spaceTimeSmagorinskyFlux_zero_tau`,
  `spaceTimeSmagorinskyFlux_zero_thetaTau`, `spaceTimeSmagorinskyFlux_noModel`,
  `laxWendroffClosureTerm_half_eq_viscosity`, `spaceTimeSmagorinskyFlux_dissipation_nonneg`:
  discretization-aware spatial and space–time Smagorinsky closures.
* `contDiffOn_burgersFoot_sin_add_const_time`, `contDiffOn_burgersClassicalSol_sin_add_const_time`,
  `contDiffAt_burgersClassicalSol_sin_add_two_time`,
  `laxWendroffViscosity_burgersClassicalSol_sin_add_two_pos`,
  `rTimeFlux_burgersClassicalSol_sin_add_two_sub_half_tau_deriv_isBigO`,
  `rTimeFlux_burgersClassicalSol_sin_add_two_laxWendroff_isBigO`,
  `laxWendroffLeadingTerm_burgersClassicalSol_sin_add_two_half`: periodic pre-breaking Burgers
  benchmark (`u₀(θ) = sin θ + 2`).

## Source correspondence

- `agdestein.tex` (`arXiv:2606.17759v1`):
- `\label{ag:sec:decomp}`, `\label{ag:eq:residual}`, `\label{ag:eq:decomp}` (`134-177`, `339-342`):
  `residualFlux`, `rLESFlux`, `rNumFlux`, `rDivFlux`, `rTimeFlux`, `residualFlux_eq_sum_four`,
  `rSpatialSum_eq`, `residualFlux_eq_spatial_add_rTimeFlux`, `fNum_add_residualFlux`,
  `forwardEulerFVRollout_stepAware_residualFlux_eq_filtered`.
- Abstract (`43-46`), Section 3 (`174-177`), Section 5 (`341-342`):
  `mul_rTimeFlux_eq_integral_sub`, `quadratureFluxError`, `quadratureFluxError_forwardEuler`,
  `quadratureFluxError_isBigO_pow`, `quadratureFluxError_isBigO_pow_of_hasQuadratureOrder`.
- `\label{ag:eq:lw}` (`189-199`): `abs_rTimeFlux_sub_half_tau_deriv_le`,
  `rTimeFlux_sub_half_tau_deriv_isBigO`, `deriv_flux_time_eq_neg_sq_deriv_space`,
  `abs_rTimeFlux_convective_sub_laxWendroff_le`, `rTimeFlux_convective_laxWendroff_isBigO`,
  `laxWendroffViscosity`, `laxWendroffViscosity_nonneg`, `laxWendroffViscosity_pos`.
- `\label{ag:eq:smag-h}`, `\label{ag:eq:smag-ht}` (`180-208`, `289-302`):
  `smagorinskyFlux`, `laxWendroffClosureTerm`, `spaceTimeSmagorinskyFlux`,
  `spaceTimeSmagorinskyFlux_eq_add`, `laxWendroffClosureTerm_half_eq_viscosity`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2606_17759
open Filter MeasureTheory Set Topology NumericalAnalysis

/-! ### 1. Space–Time Residual Flux, Four-Term Decomposition, and Zero-Error Target Closure -/

section ResidualFluxDecomposition

/-- Space–time residual flux $r^{h, \tau}(u)(x, t) = \overline{F(u)}^\tau(x, t) -
f^h(\bar{u}^h(\cdot, t))(x)$ between the time-averaged exact spatial flux operator `F` and the
instantaneous numerical flux operator `fNum` evaluated on the spatially top-hat-filtered field. -/
def residualFlux (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t -
    fNum (spatialTopHatFilter h (fun y ↦ u y t)) x
theorem residualFlux_def (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ) (u : ℝ → ℝ → ℝ) :
    residualFlux F fNum h τ u = fun x t ↦ temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t -
      fNum (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
@[simp, grind =] theorem residualFlux_apply (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : residualFlux F fNum h τ u x t =
      temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t -
        fNum (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
/-- Classical spatial LES sub-filter commutator $r^h_{\mathrm{LES}}(u)(x, t) =
\overline{F(u(\cdot, t))}^h(x) - F(\bar{u}^h(\cdot, t))(x)$. -/
def rLESFlux (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  spatialTopHatFilter h (F (fun y ↦ u y t)) x - F (spatialTopHatFilter h (fun y ↦ u y t)) x
theorem rLESFlux_def (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) :
    rLESFlux F h u = fun x t ↦ spatialTopHatFilter h (F (fun y ↦ u y t)) x -
      F (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
@[simp, grind =] theorem rLESFlux_apply (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : rLESFlux F h u x t = spatialTopHatFilter h (F (fun y ↦ u y t)) x -
      F (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
/-- Numerical-flux approximation error $r^h_{\mathrm{num}}(u)(x, t) =
F(\bar{u}^h(\cdot, t))(x) - f^h(\bar{u}^h(\cdot, t))(x)$ on the spatially filtered field. -/
def rNumFlux (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F (spatialTopHatFilter h (fun y ↦ u y t)) x - fNum (spatialTopHatFilter h (fun y ↦ u y t)) x
theorem rNumFlux_def (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) :
    rNumFlux F fNum h u = fun x t ↦ F (spatialTopHatFilter h (fun y ↦ u y t)) x -
      fNum (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
@[simp, grind =] theorem rNumFlux_apply (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : rNumFlux F fNum h u x t = F (spatialTopHatFilter h (fun y ↦ u y t)) x -
      fNum (spatialTopHatFilter h (fun y ↦ u y t)) x := rfl
/-- Discrete-divergence deconvolution error $r^h_{\mathrm{div}}(u)(x, t) =
F(u(\cdot, t))(x) - \overline{F(u(\cdot, t))}^h(x)$ correcting $r^h_{\mathrm{LES}}$ for the
unfiltered flux in $\partial_x^h F(u)$. -/
def rDivFlux (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  F (fun y ↦ u y t) x - spatialTopHatFilter h (F (fun y ↦ u y t)) x
theorem rDivFlux_def (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) : rDivFlux F h u =
    fun x t ↦ F (fun y ↦ u y t) x - spatialTopHatFilter h (F (fun y ↦ u y t)) x := rfl
@[simp, grind =] theorem rDivFlux_apply (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : rDivFlux F h u x t =
      F (fun y ↦ u y t) x - spatialTopHatFilter h (F (fun y ↦ u y t)) x := rfl
/-- Temporal flux-quadrature error $r^\tau_{\mathrm{time}}(u)(x, t) =
\overline{F(u)}^\tau(x, t) - F(u(\cdot, t))(x)$ between the step-averaged flux and its
instantaneous start-of-step value. -/
def rTimeFlux (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t - F (fun y ↦ u y t) x
theorem rTimeFlux_def (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ) : rTimeFlux F τ u =
    fun x t ↦ temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t - F (fun y ↦ u y t) x := rfl
@[simp, grind =] theorem rTimeFlux_apply (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : rTimeFlux F τ u x t =
      temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t - F (fun y ↦ u y t) x := rfl
/-- For a linear advection flux $F(w)(y) = c\,w(y)$, `rLESFlux` vanishes identically. -/
theorem rLESFlux_linear (c h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rLESFlux (fun w y ↦ c * w y) h u x t = 0 := by
  rw [rLESFlux_apply]
  simpa [smul_eq_mul] using sub_eq_zero.mpr (spatialTopHatFilter_smul h c (fun y ↦ u y t) x)
/-- When the numerical flux equals the exact flux operator $F$, `rNumFlux` vanishes identically. -/
theorem rNumFlux_self (F : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rNumFlux F F h u x t = 0 := sub_self _
/-- For a stationary field $u(y, s) = w(y)$ and $\tau \neq 0$, `rTimeFlux` vanishes identically. -/
theorem rTimeFlux_stationary {τ : ℝ} (hτ : τ ≠ 0) (F : (ℝ → ℝ) → (ℝ → ℝ)) (w : ℝ → ℝ)
    (x t : ℝ) : rTimeFlux F τ (fun y _ ↦ w y) x t = 0 := by
  rw [rTimeFlux_apply, temporalTopHatFilter_const hτ, sub_self]
/-- **Exact four-term space–time residual flux decomposition**:
$r^{h, \tau} = r^h_{\mathrm{LES}} + r^h_{\mathrm{num}} + r^h_{\mathrm{div}} +
r^\tau_{\mathrm{time}}$. -/
theorem residualFlux_eq_sum_four (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : residualFlux F fNum h τ u x t =
      rLESFlux F h u x t + rNumFlux F fNum h u x t + rDivFlux F h u x t + rTimeFlux F τ u x t := by
  simp only [residualFlux_apply, rLESFlux_apply, rNumFlux_apply, rDivFlux_apply, rTimeFlux_apply]
  ring
/-- The three spatial residual terms telescope to the instantaneous discretization-aware spatial
residual $F(u(\cdot, t))(x) - f^h(\bar{u}^h(\cdot, t))(x)$ and are independent of $\tau$. -/
theorem rSpatialSum_eq (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    rLESFlux F h u x t + rNumFlux F fNum h u x t + rDivFlux F h u x t =
      F (fun y ↦ u y t) x - fNum (spatialTopHatFilter h (fun y ↦ u y t)) x := by
  simp only [rLESFlux_apply, rNumFlux_apply, rDivFlux_apply]; ring
/-- Splitting `residualFlux` into the $\tau$-independent instantaneous spatial residual plus
`rTimeFlux`, with zero separate temporal commutation error. -/
theorem residualFlux_eq_spatial_add_rTimeFlux (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : residualFlux F fNum h τ u x t =
      (F (fun y ↦ u y t) x - fNum (spatialTopHatFilter h (fun y ↦ u y t)) x) +
        rTimeFlux F τ u x t := by rw [residualFlux_eq_sum_four, rSpatialSum_eq]
/-- Varying $\tau$ at fixed grid width $h$ changes `residualFlux` purely via `rTimeFlux`. -/
theorem residualFlux_sub_residualFlux_step_eq (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ₁ τ₂ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    residualFlux F fNum h τ₁ u x t - residualFlux F fNum h τ₂ u x t =
      rTimeFlux F τ₁ u x t - rTimeFlux F τ₂ u x t := by
  rw [residualFlux_eq_spatial_add_rTimeFlux, residualFlux_eq_spatial_add_rTimeFlux]; ring

/-- Adding `residualFlux F fNum h τ u` to `fNum` recovers $\overline{F(u)}^\tau$ identically. -/
theorem fNum_add_residualFlux (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    fNum (spatialTopHatFilter h (fun y ↦ u y t)) x + residualFlux F fNum h τ u x t =
      temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t := add_sub_cancel _ _
/-- Expressing the exact a-posteriori target closure via `stepAwareNumFlux`. -/
theorem stepAwareNumFlux_residualFlux_eq_target (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (h τ : ℝ)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    stepAwareNumFlux fNum (fun _ y ↦ residualFlux F fNum h τ u y t)
        (spatialTopHatFilter h (fun y ↦ u y t)) x =
      temporalTopHatFilter τ (fun s ↦ F (fun y ↦ u y s) x) t := by
  rw [stepAwareNumFlux_apply, fNum_add_residualFlux]

/-- **Single-step zero-error closure reproduction**: augmenting any numerical flux `fNum` by
`residualFlux F fNum h τ u` at cell faces reproduces $\bar{u}^h(x_i, t + \tau)$ in one step. -/
theorem forwardEulerFVStep_stepAware_residualFlux_eq_filtered {F fNum : (ℝ → ℝ) → (ℝ → ℝ)}
    {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t : ℝ} {faceFlux v : ℤ → ℝ} {i : ℤ}
    (hbal : IsClassicalFluxBalanceOn u (fun x s ↦ F (fun y ↦ u y s) x) Ω I)
    (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hstep : Set.uIcc t (t + τ) ⊆ I) (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I))
    (hF : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ F (fun y ↦ u y s) x) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv : v i = spatialTopHatFilter h (fun y ↦ u y t) (FiniteVolume.cellCenter h i))
    (hflux_r : faceFlux i = stepAwareNumFlux fNum (fun _ y ↦ residualFlux F fNum h τ u y t)
      (spatialTopHatFilter h (fun y ↦ u y t)) (FiniteVolume.cellRightEdge h i))
    (hflux_l : faceFlux (i - 1) = stepAwareNumFlux fNum (fun _ y ↦ residualFlux F fNum h τ u y t)
      (spatialTopHatFilter h (fun y ↦ u y t)) (FiniteVolume.cellRightEdge h (i - 1))) :
    forwardEulerFVStep h τ faceFlux v i =
      spatialTopHatFilter h (fun y ↦ u y (t + τ)) (FiniteVolume.cellCenter h i) := by
  rw [stepAwareNumFlux_residualFlux_eq_target] at hflux_r hflux_l
  exact forwardEulerFVStep_exact_target_flux hbal hΩ_open hI_open hcell hstep hu hF hτ hv
    hflux_r hflux_l

/-- **Multi-step zero-error target-closure rollout**: when `forwardEulerFVRollout` combines *any*
numerical flux operator `fNum` with `residualFlux F fNum h τ u` at the coarse cell faces
`FiniteVolume.cellRightEdge h j`, the rollout reproduces $\bar{u}^h(x_i, t_0 + n\tau)$ identically
for all $n \le N$. -/
theorem forwardEulerFVRollout_stepAware_residualFlux_eq_filtered {F fNum : (ℝ → ℝ) → (ℝ → ℝ)}
    {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t₀ : ℝ} {faceFluxSeq : ℕ → ℤ → ℝ} {v₀ : ℤ → ℝ}
    {N : ℕ} {i : ℤ} (hbal : IsClassicalFluxBalanceOn u (fun x s ↦ F (fun y ↦ u y s) x) Ω I)
    (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hI_sub : Set.uIcc t₀ (t₀ + (N : ℝ) * τ) ⊆ I)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I))
    (hF : ContDiffOn ℝ 1 (Function.uncurry fun x s ↦ F (fun y ↦ u y s) x) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv₀ : v₀ i = spatialTopHatFilter h (fun y ↦ u y t₀) (FiniteVolume.cellCenter h i))
    (hflux : ∀ m < N, ∀ j : ℤ, faceFluxSeq m j =
      stepAwareNumFlux fNum (fun _ y ↦ residualFlux F fNum h τ u y (t₀ + (m : ℝ) * τ))
        (spatialTopHatFilter h (fun y ↦ u y (t₀ + (m : ℝ) * τ)))
        (FiniteVolume.cellRightEdge h j))
    {n : ℕ} (hn : n ≤ N) : forwardEulerFVRollout h τ faceFluxSeq v₀ n i =
      spatialTopHatFilter h (fun y ↦ u y (t₀ + (n : ℝ) * τ)) (FiniteVolume.cellCenter h i) := by
  refine forwardEulerFVRollout_exact_target_flux hbal hΩ_open hI_open hcell hI_sub hu hF hτ hv₀
    (fun m hm j ↦ ?_) hn
  rw [hflux m hm j, stepAwareNumFlux_residualFlux_eq_target]

/-- Scalar conservation-law specialization of
`forwardEulerFVRollout_stepAware_residualFlux_eq_filtered` for $F(w) = f \circ w$. -/
theorem forwardEulerFVRollout_stepAware_residualFlux_conservationLaw {f : ℝ → ℝ}
    {fNum : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t₀ : ℝ}
    {faceFluxSeq : ℕ → ℤ → ℝ} {v₀ : ℤ → ℝ} {N : ℕ} {i : ℤ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1))
    (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hI_sub : Set.uIcc t₀ (t₀ + (N : ℝ) * τ) ⊆ I)
    (hf : ContDiff ℝ 1 f) (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv₀ : v₀ i = spatialTopHatFilter h (fun y ↦ u y t₀) (FiniteVolume.cellCenter h i))
    (hflux : ∀ m < N, ∀ j : ℤ, faceFluxSeq m j =
      stepAwareNumFlux fNum
        (fun _ y ↦ residualFlux (fun w z ↦ f (w z)) fNum h τ u y (t₀ + (m : ℝ) * τ))
        (spatialTopHatFilter h (fun y ↦ u y (t₀ + (m : ℝ) * τ)))
        (FiniteVolume.cellRightEdge h j))
    {n : ℕ} (hn : n ≤ N) : forwardEulerFVRollout h τ faceFluxSeq v₀ n i =
      spatialTopHatFilter h (fun y ↦ u y (t₀ + (n : ℝ) * τ)) (FiniteVolume.cellCenter h i) :=
  forwardEulerFVRollout_stepAware_residualFlux_eq_filtered (F := fun w z ↦ f (w z))
    (isClassicalFluxBalanceOn_of_conservationSolution hsol) hΩ_open hI_open hcell hI_sub hu
    (hf.comp_contDiffOn hu) hτ hv₀ hflux hn

/-- Viscous Burgers specialization of `forwardEulerFVRollout_stepAware_residualFlux_eq_filtered`
for the differential flux operator `viscousBurgersFluxOp ν`. -/
theorem forwardEulerFVRollout_stepAware_residualFlux_viscousBurgers {ν : ℝ}
    {fNum : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {Ω I : Set ℝ} {h τ t₀ : ℝ}
    {faceFluxSeq : ℕ → ℤ → ℝ} {v₀ : ℤ → ℝ} {N : ℕ} {i : ℤ}
    (hsol : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Ω I)
    (hΩ_open : IsOpen Ω) (hI_open : IsOpen I)
    (hcell : Set.uIcc (FiniteVolume.cellLeftEdge h i) (FiniteVolume.cellRightEdge h i) ⊆ Ω)
    (hI_sub : Set.uIcc t₀ (t₀ + (N : ℝ) * τ) ⊆ I)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) (Ω ×ˢ I)) (hτ : τ ≠ 0)
    (hv₀ : v₀ i = spatialTopHatFilter h (fun y ↦ u y t₀) (FiniteVolume.cellCenter h i))
    (hflux : ∀ m < N, ∀ j : ℤ, faceFluxSeq m j =
      stepAwareNumFlux fNum
        (fun _ y ↦ residualFlux (viscousBurgersFluxOp ν) fNum h τ u y (t₀ + (m : ℝ) * τ))
        (spatialTopHatFilter h (fun y ↦ u y (t₀ + (m : ℝ) * τ)))
        (FiniteVolume.cellRightEdge h j))
    {n : ℕ} (hn : n ≤ N) : forwardEulerFVRollout h τ faceFluxSeq v₀ n i =
      spatialTopHatFilter h (fun y ↦ u y (t₀ + (n : ℝ) * τ)) (FiniteVolume.cellCenter h i) := by
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u) (Ω ×ˢ I) := hu.of_le (by norm_num)
  have hS : IsOpen (Ω ×ˢ I) := hΩ_open.prod hI_open
  let ev10 : (ℝ × ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1, 0)
  have hux_eq : Set.EqOn (fun p : ℝ × ℝ ↦ deriv (fun y ↦ u y p.2) p.1)
      (fun p : ℝ × ℝ ↦ ev10 (fderiv ℝ (Function.uncurry u) p)) (Ω ×ˢ I) := fun ⟨x, s⟩ hp ↦ by
    have hdiff := ((hu1 (x, s) hp).contDiffAt (hS.mem_nhds hp)).differentiableAt one_ne_zero
    exact (hdiff.hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const s x))).hasDerivAt.deriv
  have hF_c1 : ContDiffOn ℝ 1
      (Function.uncurry fun x s ↦ viscousBurgersFluxOp ν (fun y ↦ u y s) x) (Ω ×ˢ I) := by
    rw [show (Function.uncurry fun x s ↦ viscousBurgersFluxOp ν (fun y ↦ u y s) x) =
        fun p : ℝ × ℝ ↦ (Function.uncurry u p) ^ 2 / 2 - ν * deriv (fun y ↦ u y p.2) p.1 from
      funext fun ⟨x, s⟩ ↦ viscousBurgersFluxOp_apply ν (fun y ↦ u y s) x]
    exact ((hu1.pow 2).div_const 2).sub (contDiffOn_const.mul ((ev10.contDiff.comp_contDiffOn
      (hu.fderiv_of_isOpen hS (by norm_num))).congr hux_eq))
  exact forwardEulerFVRollout_stepAware_residualFlux_eq_filtered (F := viscousBurgersFluxOp ν)
    (isClassicalFluxBalanceOn_of_viscousBurgers hsol) hΩ_open hI_open hcell hI_sub hu1 hF_c1 hτ
    hv₀ hflux hn

end ResidualFluxDecomposition

/-! ### 2. Flux Time-Quadrature Error and Shrinking with Quadrature Order -/

section QuadratureOrderFluxError

/-- **Left-rectangle quadrature identity**: for $\tau \neq 0$, $\tau\,r^\tau_{\mathrm{time}}$
equals $\int_0^\tau F(u(\cdot, t + s))(x)\,ds - \tau\,F(u(\cdot, t))(x)$. -/
theorem mul_rTimeFlux_eq_integral_sub (F : (ℝ → ℝ) → (ℝ → ℝ)) {τ : ℝ} (hτ : τ ≠ 0)
    (u : ℝ → ℝ → ℝ) (x t : ℝ) : τ * rTimeFlux F τ u x t =
      (∫ s in (0 : ℝ)..τ, F (fun y ↦ u y (t + s)) x) - τ * F (fun y ↦ u y t) x := by
  rw [rTimeFlux_apply, temporalTopHatFilter_apply, smul_eq_mul, mul_sub, ← mul_assoc,
    mul_inv_cancel₀ hτ, one_mul]
/-- Integral-average representation of `rTimeFlux` for $\tau \neq 0$ when $s \mapsto F(u(\cdot, t +
s))(x)$ is interval integrable on $(0, \tau)$. -/
theorem rTimeFlux_eq_integral_sub_instantaneous (F : (ℝ → ℝ) → (ℝ → ℝ)) {τ : ℝ} (hτ : τ ≠ 0)
    {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hint : IntervalIntegrable (fun s ↦ F (fun y ↦ u y (t + s)) x) volume 0 τ) :
    rTimeFlux F τ u x t =
      τ⁻¹ * ∫ s in (0 : ℝ)..τ, (F (fun y ↦ u y (t + s)) x - F (fun y ↦ u y t) x) := by
  rw [rTimeFlux_apply, temporalTopHatFilter_apply, smul_eq_mul,
    intervalIntegral.integral_sub hint intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hτ, one_mul]

/-- Normalized $s$-stage flux time-quadrature error on $[t, t + \tau]$:
$\overline{F(u)}^\tau(x, t) - \sum_{j = 1}^s b_j\,F(u(\cdot, t + c_j \tau))(x)$. -/
def quadratureFluxError {s : ℕ} (weights nodes : Fin s → ℝ) (F : (ℝ → ℝ) → (ℝ → ℝ))
    (τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  temporalTopHatFilter τ (fun r ↦ F (fun y ↦ u y r) x) t -
    ∑ j : Fin s, weights j * F (fun y ↦ u y (t + nodes j * τ)) x
theorem quadratureFluxError_def {s : ℕ} (weights nodes : Fin s → ℝ) (F : (ℝ → ℝ) → (ℝ → ℝ))
    (τ : ℝ) (u : ℝ → ℝ → ℝ) : quadratureFluxError weights nodes F τ u = fun x t ↦
      temporalTopHatFilter τ (fun r ↦ F (fun y ↦ u y r) x) t -
        ∑ j : Fin s, weights j * F (fun y ↦ u y (t + nodes j * τ)) x := rfl
@[simp, grind =] theorem quadratureFluxError_apply {s : ℕ} (weights nodes : Fin s → ℝ)
    (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    quadratureFluxError weights nodes F τ u x t =
      temporalTopHatFilter τ (fun r ↦ F (fun y ↦ u y r) x) t -
        ∑ j : Fin s, weights j * F (fun y ↦ u y (t + nodes j * τ)) x := rfl

/-- Single-stage left-endpoint (`c = 0`, `b = 1`) reduction of `quadratureFluxError` to
`rTimeFlux`. -/
theorem quadratureFluxError_forwardEuler (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) : quadratureFluxError (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 0) F τ u x t =
      rTimeFlux F τ u x t := by simp [quadratureFluxError_apply, rTimeFlux_apply]
/-- Tableau-level forward-Euler reduction: `quadratureFluxError` with `forwardEulerTableau` equals
`rTimeFlux`. -/
theorem quadratureFluxError_forwardEulerTableau (F : (ℝ → ℝ) → (ℝ → ℝ)) (τ : ℝ) (u : ℝ → ℝ → ℝ)
    (x t : ℝ) :
    quadratureFluxError forwardEulerTableau.weights forwardEulerTableau.nodes F τ u x t =
      rTimeFlux F τ u x t := by simp [quadratureFluxError_apply, rTimeFlux_apply]

/-- Exact monomial cancellation: if $\sum_j b_j c_j^k = 1 / (k + 1)$ and $\tau \neq 0$, then
`quadratureFluxError` vanishes on $r \mapsto (r - t)^k$. -/
theorem quadratureFluxError_monomial_eq_zero {s : ℕ} {weights nodes : Fin s → ℝ} {k : ℕ} {τ : ℝ}
    (hτ : τ ≠ 0) (hmom : (∑ j : Fin s, weights j * nodes j ^ k) = 1 / ((k : ℝ) + 1)) (x t : ℝ) :
    quadratureFluxError weights nodes (fun w _ ↦ w 0) τ (fun _ r ↦ (r - t) ^ k) x t = 0 := by
  rw [quadratureFluxError_apply, temporalTopHatFilter_apply, smul_eq_mul,
    show (fun s : ℝ ↦ (t + s - t) ^ k) = fun s : ℝ ↦ s ^ k from funext fun s ↦ by ring_nf,
    integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, pow_succ', ← mul_div_assoc, ← mul_assoc,
    inv_mul_cancel₀ hτ, one_mul]
  have hsum : (∑ j : Fin s, weights j * (t + nodes j * τ - t) ^ k) =
      (∑ j : Fin s, weights j * nodes j ^ k) * τ ^ k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_sub_cancel_left, mul_pow, mul_assoc]
  rw [hsum, hmom]; ring

private def taylorShiftPoly (g : ℝ → ℝ) (m : ℕ) (t ξ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g t) * ξ ^ k

private lemma abs_sub_taylorShiftPoly_le {g : ℝ → ℝ} {m : ℕ} {a b t M : ℝ}
    (ht_mem : t ∈ Set.Icc a b) (hg : ContDiffOn ℝ (m + 1 : ℕ) g (Set.Icc a b))
    (htay : ∀ ξ, t ≠ t + ξ → taylorWithinEval g m (Set.uIcc t (t + ξ)) t (t + ξ) =
      taylorShiftPoly g m t ξ)
    (hM : ∀ y ∈ Set.Ioo a b, |iteratedDeriv (m + 1) g y| ≤ M)
    {ξ : ℝ} (hξ_mem : t + ξ ∈ Set.Icc a b) :
    |g (t + ξ) - taylorShiftPoly g m t ξ| ≤ (M / ((m + 1).factorial : ℝ)) * |ξ| ^ (m + 1) := by
  by_cases h0 : ξ = 0
  · subst h0; simp [taylorShiftPoly, Finset.sum_range_succ']
  · have hne : t ≠ t + ξ := fun heq ↦ h0 (by linarith)
    obtain ⟨y, hy, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := m) hne
      (hg.mono (Set.uIcc_subset_Icc ht_mem hξ_mem))
    have hy_Ioo : y ∈ Set.Ioo a b := by
      have h1 : min t (t + ξ) < y ∧ y < max t (t + ξ) := by simpa [Set.uIoo] using hy
      exact ⟨lt_of_le_of_lt (le_min ht_mem.1 hξ_mem.1) h1.1,
        lt_of_lt_of_le h1.2 (max_le ht_mem.2 hξ_mem.2)⟩
    rw [htay ξ hne, add_sub_cancel_left] at hrem
    rw [hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast, div_eq_mul_inv, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hM y hy_Ioo) (inv_nonneg.mpr (Nat.cast_nonneg _)))
      (pow_nonneg (abs_nonneg ξ) _)

private lemma taylorWithinEval_eq_taylorShiftPoly_of_contDiffAt {g : ℝ → ℝ} {m : ℕ} {t ξ : ℝ}
    (hne : t ≠ t + ξ) (hg : ContDiffAt ℝ (m + 1 : ℕ) g t) :
    taylorWithinEval g m (Set.uIcc t (t + ξ)) t (t + ξ) = taylorShiftPoly g m t ξ := by
  rw [taylor_within_apply, taylorShiftPoly]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : (k : WithTop ℕ∞) ≤ ((m + 1 : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (Nat.le_succ m)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) (hg.of_le hkm)
    Set.left_mem_uIcc, smul_eq_mul, add_sub_cancel_left]; ring

private lemma taylorShiftPoly_quadrature_eq {s m : ℕ} {weights nodes : Fin s → ℝ} {g : ℝ → ℝ}
    {t τ : ℝ} (hτ : τ ≠ 0)
    (hmom : ∀ k < m + 1, (∑ j : Fin s, weights j * nodes j ^ k) = 1 / ((k : ℝ) + 1)) :
    τ⁻¹ * (∫ r in (0 : ℝ)..τ, taylorShiftPoly g m t r) =
      ∑ j : Fin s, weights j * taylorShiftPoly g m t (nodes j * τ) := by
  simp only [taylorShiftPoly]
  rw [intervalIntegral.integral_finsetSum (fun k _ ↦
    (by fun_prop : Continuous fun r : ℝ ↦
      ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g t) * r ^ k).intervalIntegrable 0 τ), Finset.mul_sum]
  have hrhs : (∑ j : Fin s, weights j *
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g t) *
        (nodes j * τ) ^ k) =
      ∑ k ∈ Finset.range (m + 1), ((k.factorial : ℝ)⁻¹ * iteratedDeriv k g t) *
        ((∑ j : Fin s, weights j * nodes j ^ k) * τ ^ k) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm (∑ j : Fin s, weights j * nodes j ^ k) (τ ^ k), ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow]; ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k),
    sub_zero, hmom k (Finset.mem_range.mp hk), pow_succ']
  field_simp [hτ, show (k : ℝ) + 1 ≠ 0 by positivity]

private lemma exists_contDiffOn_Icc_and_iteratedDeriv_bound {p : ℕ} {g : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ p g t) :
    ∃ r₀ > 0, ∃ M ≥ 0, ContDiffOn ℝ p g (Set.Icc (t - r₀) (t + r₀)) ∧
      ∀ y ∈ Set.Icc (t - r₀) (t + r₀), |iteratedDeriv p g y| ≤ M := by
  obtain ⟨U, hU_open, htU, hgU⟩ := hg.contDiffOn' le_rfl (by simp)
  rw [Set.insert_eq_of_mem (Set.mem_univ t), Set.univ_inter] at hgU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open t htU
  have hK_sub : Set.Icc (t - ε / 2) (t + ε / 2) ⊆ U := fun y hy ↦ hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hg_iter_cont : ContinuousOn (iteratedDeriv p g) (Set.Icc (t - ε / 2) (t + ε / 2)) :=
    ((hgU.continuousOn_iteratedDerivWithin le_rfl hU_open.uniqueDiffOn).mono hK_sub).congr
      fun y hy ↦ (iteratedDerivWithin_eq_iteratedDeriv hU_open.uniqueDiffOn
        (hgU.contDiffAt (hU_open.mem_nhds (hK_sub hy))) (hK_sub hy)).symm
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_iter_cont
  exact ⟨ε / 2, half_pos hε, |M|, abs_nonneg M, hgU.mono hK_sub,
    fun y hy ↦ (hM y hy).trans (le_abs_self M)⟩

private lemma abs_inv_tau_integral_remainder_le {err : ℝ → ℝ} {τ C : ℝ} {k : ℕ} (hτ : 0 < τ)
    (hbound : ∀ r ∈ Set.Ioc (0 : ℝ) τ, |err r| ≤ C * r ^ k) :
    |τ⁻¹ * ∫ r in (0 : ℝ)..τ, err r| ≤ (C / ((k : ℝ) + 1)) * τ ^ k := by
  rw [abs_mul, abs_of_pos (inv_pos.mpr hτ)]
  have hnorm_int : ‖∫ r in (0 : ℝ)..τ, err r‖ ≤ ∫ r in (0 : ℝ)..τ, C * r ^ k := by
    refine intervalIntegral.norm_integral_le_of_norm_le hτ.le ?_
      ((by fun_prop : Continuous fun r : ℝ ↦ C * r ^ k).intervalIntegrable 0 τ)
    filter_upwards with r hr; simpa [Real.norm_eq_abs] using hbound r hr
  rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, integral_pow,
    zero_pow (Nat.succ_ne_zero k), sub_zero] at hnorm_int
  exact (mul_le_mul_of_nonneg_left hnorm_int (inv_nonneg.mpr hτ.le)).trans_eq
    (by rw [pow_succ']; field_simp [hτ.ne', show (k : ℝ) + 1 ≠ 0 by positivity])

/-- **Quantitative $s$-stage flux quadrature error bound**: if an $s$-stage quadrature rule
satisfies the order-$p$ moment conditions ($1 \le p$), the temporal flux slice $g(r) =
F(u(\cdot, r))(x)$ is $C^p$ on $[t - r_0, t + r_0]$ and $C^p$ at $t$ with $|g^{(p)}| \le M$ on
$(t - r_0, t + r_0)$, and $0 < \tau \le r_0$ with $|c_j|\,\tau \le r_0$ for every stage $j$, then
`quadratureFluxError` is bounded by explicit $O(\tau^p)$ Taylor remainders. -/
theorem abs_quadratureFluxError_le {s p : ℕ} {weights nodes : Fin s → ℝ}
    {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t τ r₀ M : ℝ} (hp : 1 ≤ p) (hτ : 0 < τ)
    (hτ_le : τ ≤ r₀) (hnodes : ∀ j : Fin s, |nodes j| * τ ≤ r₀)
    (hmom : ∀ k < p, (∑ j : Fin s, weights j * nodes j ^ k) = 1 / ((k : ℝ) + 1))
    (hg : ContDiffOn ℝ p (fun r ↦ F (fun y ↦ u y r) x) (Set.Icc (t - r₀) (t + r₀)))
    (hgt : ContDiffAt ℝ p (fun r ↦ F (fun y ↦ u y r) x) t)
    (hM : ∀ y ∈ Set.Ioo (t - r₀) (t + r₀),
      |iteratedDeriv p (fun r ↦ F (fun y ↦ u y r) x) y| ≤ M) :
    |quadratureFluxError weights nodes F τ u x t| ≤
      ((M / (p.factorial : ℝ)) * ((1 / ((p : ℝ) + 1)) + ∑ j : Fin s, |weights j| * |nodes j| ^ p)) *
        τ ^ p := by
  obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, (Nat.sub_add_cancel hp).symm⟩
  let g : ℝ → ℝ := fun r ↦ F (fun y ↦ u y r) x
  have hr₀ : 0 ≤ r₀ := hτ.le.trans hτ_le
  have hpt : ∀ {ξ : ℝ}, |ξ| ≤ r₀ → |g (t + ξ) - taylorShiftPoly g m t ξ| ≤
      (M / ((m + 1).factorial : ℝ)) * |ξ| ^ (m + 1) := fun hξ ↦
    abs_sub_taylorShiftPoly_le ⟨by linarith, by linarith⟩ hg
      (fun _ hne ↦ taylorWithinEval_eq_taylorShiftPoly_of_contDiffAt hne hgt) hM
      ⟨by linarith [(abs_le.mp hξ).1], by linarith [(abs_le.mp hξ).2]⟩
  have hquad_split : quadratureFluxError weights nodes F τ u x t =
      τ⁻¹ * (∫ r in (0 : ℝ)..τ, (g (t + r) - taylorShiftPoly g m t r)) -
        ∑ j : Fin s, weights j * (g (t + nodes j * τ) - taylorShiftPoly g m t (nodes j * τ)) := by
    have hg_cont : ContinuousOn (fun r ↦ g (t + r)) (Set.Icc 0 τ) :=
      hg.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
        ⟨by linarith [hr.1, hr₀], by linarith [hr.2, hτ_le]⟩
    have hP_cont : Continuous (taylorShiftPoly g m t) := by unfold taylorShiftPoly; fun_prop
    have hint_rem : IntervalIntegrable (fun r ↦ g (t + r) - taylorShiftPoly g m t r) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mpr
        (ContinuousOn.sub hg_cont hP_cont.continuousOn).integrableOn_Icc
    rw [quadratureFluxError_apply]
    change temporalTopHatFilter τ g t - ∑ j : Fin s, weights j * g (t + nodes j * τ) = _
    rw [temporalTopHatFilter_apply, smul_eq_mul,
      show ∫ s in (0 : ℝ)..τ, g (t + s) =
          (∫ r in (0 : ℝ)..τ, (g (t + r) - taylorShiftPoly g m t r)) +
            ∫ r in (0 : ℝ)..τ, taylorShiftPoly g m t r from by
        rw [← intervalIntegral.integral_add hint_rem (hP_cont.intervalIntegrable 0 τ)]
        simp_rw [sub_add_cancel],
      mul_add, taylorShiftPoly_quadrature_eq hτ.ne' hmom]
    simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
  set C : ℝ := M / ((m + 1).factorial : ℝ)
  have hbound_int : |τ⁻¹ * ∫ r in (0 : ℝ)..τ, (g (t + r) - taylorShiftPoly g m t r)| ≤
      (C / (((m + 1 : ℕ) : ℝ) + 1)) * τ ^ (m + 1) :=
    abs_inv_tau_integral_remainder_le hτ fun r hr ↦ by
      have hb := hpt (by rw [abs_of_pos hr.1]; exact hr.2.trans hτ_le)
      rwa [abs_of_pos hr.1] at hb
  have hbound_sum : |∑ j : Fin s,
        weights j * (g (t + nodes j * τ) - taylorShiftPoly g m t (nodes j * τ))| ≤
      C * (∑ j : Fin s, |weights j| * |nodes j| ^ (m + 1)) * τ ^ (m + 1) := by
    calc |∑ j : Fin s, weights j * (g (t + nodes j * τ) - taylorShiftPoly g m t (nodes j * τ))|
        ≤ ∑ j : Fin s,
            |weights j * (g (t + nodes j * τ) - taylorShiftPoly g m t (nodes j * τ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin s, |weights j| * (C * |nodes j * τ| ^ (m + 1)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_; rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hpt (by rw [abs_mul, abs_of_pos hτ]; exact hnodes j))
            (abs_nonneg _)
      _ = C * (∑ j : Fin s, |weights j| * |nodes j| ^ (m + 1)) * τ ^ (m + 1) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_pos hτ, mul_pow]; ring
  rw [hquad_split]
  exact (abs_sub _ _).trans ((add_le_add hbound_int hbound_sum).trans_eq (by ring))

/-- **Flux quadrature error shrinks with quadrature order ($O(\tau^p)$)**: if an $s$-stage rule
$(b_j, c_j)$ satisfies the order-$p$ moment conditions $\sum_j b_j c_j^k = 1 / (k + 1)$ for all
$k < p$ ($1 \le p$) and $r \mapsto F(u(\cdot, r))(x)$ is $C^p$ at $t$, then
`quadratureFluxError weights nodes F τ u x t = O(τ^p)` as $\tau \to 0^+$. -/
theorem quadratureFluxError_isBigO_pow {s p : ℕ} {weights nodes : Fin s → ℝ}
    {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ} (hp : 1 ≤ p)
    (hmom : ∀ k < p, (∑ j : Fin s, weights j * nodes j ^ k) = 1 / ((k : ℝ) + 1))
    (hg : ContDiffAt ℝ p (fun r ↦ F (fun y ↦ u y r) x) t) :
    (fun τ ↦ quadratureFluxError weights nodes F τ u x t) =O[𝓝[>] 0] (fun τ ↦ τ ^ p) := by
  obtain ⟨r₀, hr₀, M, _, hgIcc, hM⟩ := exists_contDiffOn_Icc_and_iteratedDeriv_bound hg
  set B : ℝ := 1 + ∑ j : Fin s, |nodes j|
  have hB_ge_one : 1 ≤ B := by
    linarith [show 0 ≤ ∑ j : Fin s, |nodes j| from Finset.sum_nonneg fun _ _ ↦ abs_nonneg _]
  have hB_pos : 0 < B := zero_lt_one.trans_le hB_ge_one
  refine Asymptotics.isBigO_iff.mpr
    ⟨(M / (p.factorial : ℝ)) * ((1 / ((p : ℝ) + 1)) + ∑ j : Fin s, |weights j| * |nodes j| ^ p), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (div_pos hr₀ hB_pos)] with τ hτ
  have hτ_le_r₀ : τ ≤ r₀ := by nlinarith [(le_div_iff₀ hB_pos).mp hτ.2.le]
  have hnodes_le : ∀ j : Fin s, |nodes j| * τ ≤ r₀ := fun j ↦ by
    have hj_le : |nodes j| ≤ B := by
      linarith [Finset.single_le_sum (fun i _ ↦ abs_nonneg (nodes i)) (Finset.mem_univ j)]
    exact (mul_le_mul_of_nonneg_right hj_le hτ.1.le).trans
      ((mul_le_mul_of_nonneg_left hτ.2.le hB_pos.le).trans_eq (mul_div_cancel₀ r₀ hB_pos.ne'))
  have hle := abs_quadratureFluxError_le hp hτ.1 hτ_le_r₀ hnodes_le hmom hgIcc hg
    fun y hy ↦ hM y (Set.Ioo_subset_Icc_self hy)
  simpa [Real.norm_eq_abs, abs_of_pos hτ.1] using hle

/-- **Runge–Kutta Butcher $B(p)$ bridge**: for any Butcher tableau `T` satisfying
`T.HasQuadratureOrder p` ($1 \le p$) and any $C^p$-in-time flux trajectory at $t$,
`quadratureFluxError T.weights T.nodes F τ u x t = O(τ^p)` as $\tau \to 0^+$. -/
theorem quadratureFluxError_isBigO_pow_of_hasQuadratureOrder {s p : ℕ} {T : ButcherTableau s}
    {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ} (hp : 1 ≤ p)
    (hT : T.HasQuadratureOrder p)
    (hg : ContDiffAt ℝ p (fun r ↦ F (fun y ↦ u y r) x) t) :
    (fun τ ↦ quadratureFluxError T.weights T.nodes F τ u x t) =O[𝓝[>] 0] (fun τ ↦ τ ^ p) := by
  refine quadratureFluxError_isBigO_pow hp (fun k hk ↦ ?_) hg
  simpa [Nat.add_sub_cancel, one_div, Nat.cast_add, Nat.cast_one] using
    ButcherTableau.hasQuadratureOrder_iff.mp hT (k + 1) (Nat.le_add_left 1 k) (Nat.succ_le_of_lt hk)

/-- First-order $O(\tau)$ shrinking of `rTimeFlux` (forward Euler, $B(1)$) for $C^1$-in-time flux
trajectories. -/
theorem rTimeFlux_isBigO_tau {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 1 (fun r ↦ F (fun y ↦ u y r) x) t) :
    (fun τ ↦ rTimeFlux F τ u x t) =O[𝓝[>] 0] (fun τ ↦ τ) := by
  simpa [quadratureFluxError_forwardEulerTableau] using
    quadratureFluxError_isBigO_pow_of_hasQuadratureOrder le_rfl
      forwardEulerTableau_hasQuadratureOrder_one hg
/-- Second-order $O(\tau^2)$ flux quadrature error for the 1-stage Implicit Midpoint rule ($B(2)$).
-/
theorem quadratureFluxError_implicitMidpoint_isBigO_sq {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hg : ContDiffAt ℝ 2 (fun r ↦ F (fun y ↦ u y r) x) t) :
    (fun τ ↦ quadratureFluxError implicitMidpointTableau.weights implicitMidpointTableau.nodes
      F τ u x t) =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) :=
  quadratureFluxError_isBigO_pow_of_hasQuadratureOrder (by omega)
    implicitMidpointTableau_hasQuadratureOrder_two hg
/-- Second-order $O(\tau^2)$ flux quadrature error for the 2-stage Explicit Heun rule ($B(2)$). -/
theorem quadratureFluxError_heun_isBigO_sq {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 2 (fun r ↦ F (fun y ↦ u y r) x) t) :
    (fun τ ↦ quadratureFluxError heunTableau.weights heunTableau.nodes F τ u x t)
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) :=
  quadratureFluxError_isBigO_pow_of_hasQuadratureOrder (by omega)
    heunTableau_hasQuadratureOrder_two hg

end QuadratureOrderFluxError

/-! ### 3. Lax–Wendroff Leading-Order Expansion and Effective Viscosity -/

section LaxWendroffExpansion

/-- **Quantitative Lax–Wendroff Taylor bound (temporal-derivative form)**: if
$g(s) = F(u(\cdot, s))(x)$ is $C^2$ on $[t, t + \tau]$ ($\tau > 0$), differentiable at $t$, and
satisfies $|g''(s)| \le M_2$ on $(t, t + \tau)$, then
$|r^\tau_{\mathrm{time}}(u)(x, t) - \frac{\tau}{2}\,\partial_t F(u)(x, t)| \le \frac{M_2}{6}\tau^2$.
-/
theorem abs_rTimeFlux_sub_half_tau_deriv_le {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ}
    {τ x t M₂ : ℝ} (hτ : 0 < τ)
    (hg : ContDiffOn ℝ 2 (fun s ↦ F (fun y ↦ u y s) x) (Set.Icc t (t + τ)))
    (hgt : DifferentiableAt ℝ (fun s ↦ F (fun y ↦ u y s) x) t)
    (hM₂ : ∀ s ∈ Set.Ioo t (t + τ),
      |iteratedDeriv 2 (fun r ↦ F (fun y ↦ u y r) x) s| ≤ M₂) :
    |rTimeFlux F τ u x t - (τ / 2) * deriv (fun s ↦ F (fun y ↦ u y s) x) t| ≤
      (M₂ / 6) * τ ^ 2 := by
  let g : ℝ → ℝ := fun s ↦ F (fun y ↦ u y s) x
  have hrem_pt : ∀ r ∈ Set.Ioc (0 : ℝ) τ,
      |g (t + r) - taylorShiftPoly g 1 t r| ≤ (M₂ / 2) * r ^ 2 := fun r hr ↦ by
    have hb := abs_sub_taylorShiftPoly_le (g := g) (m := 1) (a := t) (b := t + τ)
      ⟨le_rfl, by linarith⟩ hg (fun ξ hne ↦ by
        rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
          hgt.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc hne) t Set.left_mem_uIcc),
          add_sub_cancel_left, smul_eq_mul, taylorShiftPoly, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp [iteratedDeriv_zero, iteratedDeriv_one]; ring) hM₂ (ξ := r)
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    simpa [abs_of_pos hr.1] using hb
  have htay_eq : ∀ r : ℝ, taylorShiftPoly g 1 t r = g t + deriv g t * r := fun r ↦ by
    simp [taylorShiftPoly, Finset.sum_range_succ, iteratedDeriv_zero, iteratedDeriv_one]
  have hdiff_eq : rTimeFlux F τ u x t - (τ / 2) * deriv g t =
      τ⁻¹ * ∫ r in (0 : ℝ)..τ, (g (t + r) - taylorShiftPoly g 1 t r) := by
    have hg_shift_cont : ContinuousOn (fun r ↦ g (t + r)) (Set.Icc 0 τ) :=
      hg.continuousOn.comp (continuous_const.add continuous_id).continuousOn fun r hr ↦
        ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hP_cont : Continuous (taylorShiftPoly g 1 t) := by unfold taylorShiftPoly; fun_prop
    have hlin_int : ∫ r in (0 : ℝ)..τ, taylorShiftPoly g 1 t r =
        τ * g t + (τ ^ 2 / 2) * deriv g t := by
      simp_rw [htay_eq]
      rw [intervalIntegral.integral_add intervalIntegrable_const
          ((by fun_prop : Continuous fun r : ℝ ↦ deriv g t * r).intervalIntegrable 0 τ),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
      simp [smul_eq_mul]; ring
    rw [rTimeFlux_apply, temporalTopHatFilter_apply, smul_eq_mul]
    change τ⁻¹ * (∫ s in (0 : ℝ)..τ, g (t + s)) - g t - (τ / 2) * deriv g t = _
    rw [intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ.le).mpr hg_shift_cont.integrableOn_Icc)
        (hP_cont.intervalIntegrable 0 τ), hlin_int]
    field_simp [hτ.ne']; ring
  rw [hdiff_eq]
  exact (abs_inv_tau_integral_remainder_le hτ hrem_pt).trans_eq (by ring)

/-- **Asymptotic Lax–Wendroff expansion (temporal-derivative form)**: for any spatial
flux operator `F` such that $s \mapsto F(u(\cdot, s))(x)$ is $C^2$ at $t$,
$r^\tau_{\mathrm{time}}(u)(x, t) - \frac{\tau}{2}\,\partial_t F(u)(x, t) = O(\tau^2)$ as
$\tau \to 0^+$. -/
theorem rTimeFlux_sub_half_tau_deriv_isBigO {F : (ℝ → ℝ) → (ℝ → ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hg : ContDiffAt ℝ 2 (fun s ↦ F (fun y ↦ u y s) x) t) :
    (fun τ ↦ rTimeFlux F τ u x t - (τ / 2) * deriv (fun s ↦ F (fun y ↦ u y s) x) t)
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  obtain ⟨r₀, hr₀, M₂, _, hgIcc, hM₂⟩ := exists_contDiffOn_Icc_and_iteratedDeriv_bound hg
  refine Asymptotics.isBigO_iff.mpr ⟨M₂ / 6, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hr₀] with τ hτ
  have hsub_τ : Set.Icc t (t + τ) ⊆ Set.Icc (t - r₀) (t + r₀) :=
    Set.Icc_subset_Icc (by linarith) (by linarith [hτ.2])
  have hle := abs_rTimeFlux_sub_half_tau_deriv_le hτ.1 (hgIcc.mono hsub_τ)
    (hg.differentiableAt (by norm_num)) fun s hs ↦ hM₂ s (hsub_τ (Set.Ioo_subset_Icc_self hs))
  simpa [Real.norm_eq_abs, abs_of_pos hτ.1] using hle

/-- **Conservation-law time-flux chain rule**: if $u$ satisfies the quasilinear transport equation
$\partial_t u + f'(u)\,\partial_x u = 0$ on $I \times \Omega$, then at every $(t, x) \in I \times
\Omega$ one has $\partial_t(f(u))(x, t) = -(f'(u(x, t)))^2\,\partial_x u(x, t)$. -/
theorem deriv_flux_time_eq_neg_sq_deriv_space {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hsol : TauCeti.PDE.IsQuasilinearTransportSolution f I Ω (fun p ↦ u p.2 p.1))
    (ht : t ∈ I) (hx : x ∈ Ω) :
    deriv (fun s ↦ f (u x s)) t = -(deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x := by
  obtain ⟨hut, _, hfu, hpde⟩ := TauCeti.PDE.isQuasilinearTransportSolution_iff.mp hsol t ht x hx
  have hcomp : HasDerivAt (fun s ↦ f (u x s)) (deriv f (u x t) * deriv (fun s ↦ u x s) t) t :=
    hfu.hasDerivAt.comp t hut.hasDerivAt
  rw [hcomp.deriv]; linear_combination deriv f (u x t) * hpde
/-- Classical conservation-law version of `deriv_flux_time_eq_neg_sq_deriv_space`, deduced via
`TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution` when $f$ is
differentiable and $y \mapsto u(y, t)$ is differentiable at $x$. -/
theorem deriv_flux_time_eq_neg_sq_deriv_space_of_conservationSolution {f : ℝ → ℝ} {I Ω : Set ℝ}
    {u : ℝ → ℝ → ℝ} {x t : ℝ}
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1))
    (hf : Differentiable ℝ f) (hux : DifferentiableAt ℝ (fun y ↦ u y t) x)
    (ht : t ∈ I) (hx : x ∈ Ω) :
    deriv (fun s ↦ f (u x s)) t = -(deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x := by
  have hql : TauCeti.PDE.IsQuasilinearTransportSolution f {t} {x} (fun p ↦ u p.2 p.1) :=
    (TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution hf
      fun s hs y hy ↦ by
        rw [Set.mem_singleton_iff] at hs hy; subst hs hy; exact hux).mp
      (hsol.mono (Set.singleton_subset_iff.mpr ht) (Set.singleton_subset_iff.mpr hx))
  exact deriv_flux_time_eq_neg_sq_deriv_space hql (Set.mem_singleton t) (Set.mem_singleton x)

/-- **Quantitative convective Lax–Wendroff bound (diffusive chain-rule form)**: for a
quasilinear transport solution $u$ on $I \times \Omega$ at $(t, x) \in I \times \Omega$ with
$s \mapsto f(u(x, s))$ of class $C^2$ on $[t, t + \tau]$ ($\tau > 0$) and second time derivative
bounded by $M_2$ on $(t, t + \tau)$,
$|r^\tau_{\mathrm{time}}(u)(x, t) - (-\frac{\tau}{2}(f'(u))^2 \partial_x u)| \le
\frac{M_2}{6}\tau^2$. -/
theorem abs_rTimeFlux_convective_sub_laxWendroff_le {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    {τ x t M₂ : ℝ} (hτ : 0 < τ)
    (hsol : TauCeti.PDE.IsQuasilinearTransportSolution f I Ω (fun p ↦ u p.2 p.1))
    (ht : t ∈ I) (hx : x ∈ Ω) (hg : ContDiffOn ℝ 2 (fun s ↦ f (u x s)) (Set.Icc t (t + τ)))
    (hM₂ : ∀ s ∈ Set.Ioo t (t + τ), |iteratedDeriv 2 (fun r ↦ f (u x r)) s| ≤ M₂) :
    |rTimeFlux (fun w y ↦ f (w y)) τ u x t -
        (-(τ / 2) * (deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x)| ≤ (M₂ / 6) * τ ^ 2 := by
  obtain ⟨hut, _, hfu, _⟩ := TauCeti.PDE.isQuasilinearTransportSolution_iff.mp hsol t ht x hx
  have hbound := abs_rTimeFlux_sub_half_tau_deriv_le (F := fun w y ↦ f (w y)) hτ hg
    (hfu.hasDerivAt.comp t hut.hasDerivAt).differentiableAt hM₂
  have hterm : (τ / 2) * deriv (fun s ↦ f (u x s)) t =
      -(τ / 2) * (deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x := by
    rw [deriv_flux_time_eq_neg_sq_deriv_space hsol ht hx]; ring
  rwa [hterm] at hbound

/-- **Asymptotic convective Lax–Wendroff expansion (diffusive chain-rule form)**: if
$f \in C^2(\mathbb{R})$, $u$ satisfies `TauCeti.PDE.IsQuasilinearTransportSolution` at $(t, x) \in I
\times \Omega$, and $s \mapsto u(x, s)$ is $C^2$ at $t$, then
$r^\tau_{\mathrm{time}}(u)(x, t) = -\frac{\tau}{2}(f'(u(x, t)))^2\,\partial_x u(x, t) + O(\tau^2)$
as $\tau \to 0^+$. -/
theorem rTimeFlux_convective_laxWendroff_isBigO {f : ℝ → ℝ} {I Ω : Set ℝ} {u : ℝ → ℝ → ℝ}
    {x t : ℝ} (hf : ContDiff ℝ 2 f)
    (hsol : TauCeti.PDE.IsQuasilinearTransportSolution f I Ω (fun p ↦ u p.2 p.1))
    (ht : t ∈ I) (hx : x ∈ Ω) (hut : ContDiffAt ℝ 2 (u x) t) :
    (fun τ ↦ rTimeFlux (fun w y ↦ f (w y)) τ u x t -
        (-(τ / 2) * (deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x))
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  refine (rTimeFlux_sub_half_tau_deriv_isBigO (F := fun w y ↦ f (w y)) (hf.contDiffAt.comp t hut)
    ).congr' (Eventually.of_forall fun τ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [deriv_flux_time_eq_neg_sq_deriv_space hsol ht hx]; ring

/-- Classical conservation-law wrapper for `rTimeFlux_convective_laxWendroff_isBigO` when
`Function.uncurry u` is $C^2$ on an open neighborhood $S \subseteq \mathbb{R} \times \mathbb{R}$ of
$(x, t)$. -/
theorem rTimeFlux_convective_laxWendroff_isBigO_of_conservationSolution {f : ℝ → ℝ}
    {I Ω : Set ℝ} {S : Set (ℝ × ℝ)} {u : ℝ → ℝ → ℝ} {x t : ℝ} (hf : ContDiff ℝ 2 f)
    (hsol : TauCeti.PDE.IsClassicalConservationSolution f I Ω (fun p ↦ u p.2 p.1))
    (ht : t ∈ I) (hx : x ∈ Ω) (hS : IsOpen S) (hxt : (x, t) ∈ S)
    (hu : ContDiffOn ℝ 2 (Function.uncurry u) S) :
    (fun τ ↦ rTimeFlux (fun w y ↦ f (w y)) τ u x t -
        (-(τ / 2) * (deriv f (u x t)) ^ 2 * deriv (fun y ↦ u y t) x))
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  have hu_at : ContDiffAt ℝ 2 (Function.uncurry u) (x, t) := hu.contDiffAt (hS.mem_nhds hxt)
  have hux : DifferentiableAt ℝ (fun y ↦ u y t) x :=
    (hu_at.comp x (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num)
  have hql : TauCeti.PDE.IsQuasilinearTransportSolution f {t} {x} (fun p ↦ u p.2 p.1) :=
    (TauCeti.PDE.isClassicalConservationSolution_iff_isQuasilinearTransportSolution
      (hf.differentiable (by norm_num)) fun s hs y hy ↦ by
        rw [Set.mem_singleton_iff] at hs hy; subst hs hy; exact hux).mp
      (hsol.mono (Set.singleton_subset_iff.mpr ht) (Set.singleton_subset_iff.mpr hx))
  exact rTimeFlux_convective_laxWendroff_isBigO hf hql (Set.mem_singleton t) (Set.mem_singleton x)
    (hu_at.comp t (contDiffAt_const.prodMk contDiffAt_id))

/-- Effective Lax–Wendroff diffusion viscosity $\nu_{\mathrm{LW}}(w) = \frac{\tau}{2}(f'(w))^2$
induced by forward-Euler time averaging of a convective flux $f$. -/
def laxWendroffViscosity (f : ℝ → ℝ) (τ w : ℝ) : ℝ := (τ / 2) * (deriv f w) ^ 2
theorem laxWendroffViscosity_def (f : ℝ → ℝ) (τ : ℝ) :
    laxWendroffViscosity f τ = fun w ↦ (τ / 2) * (deriv f w) ^ 2 := rfl
@[simp, grind =] theorem laxWendroffViscosity_apply (f : ℝ → ℝ) (τ w : ℝ) :
    laxWendroffViscosity f τ w = (τ / 2) * (deriv f w) ^ 2 := rfl
/-- Non-negativity by construction: for $\tau \ge 0$, `laxWendroffViscosity f τ w ≥ 0`. -/
theorem laxWendroffViscosity_nonneg {τ : ℝ} (hτ : 0 ≤ τ) (f : ℝ → ℝ) (w : ℝ) :
    0 ≤ laxWendroffViscosity f τ w := by rw [laxWendroffViscosity_apply]; positivity
/-- Strict positivity of `laxWendroffViscosity` whenever $\tau > 0$ and $f'(w) \neq 0$. -/
theorem laxWendroffViscosity_pos {f : ℝ → ℝ} {τ w : ℝ} (hτ : 0 < τ) (hf : deriv f w ≠ 0) :
    0 < laxWendroffViscosity f τ w :=
  mul_pos (half_pos hτ) (sq_pos_of_ne_zero hf)
/-- For the inviscid Burgers flux $f(w) = \frac{1}{2} w^2$, `laxWendroffViscosity` equals
$\frac{\tau}{2} w^2$. -/
theorem laxWendroffViscosity_burgersFlux (τ w : ℝ) :
    laxWendroffViscosity TauCeti.PDE.burgersFlux τ w = (τ / 2) * w ^ 2 := by
  rw [laxWendroffViscosity_apply, TauCeti.PDE.deriv_burgersFlux]

end LaxWendroffExpansion

/-! ### 4. Discretization-Aware Spatial and Space–Time Smagorinsky Closures -/

section SpaceTimeSmagorinskyClosures

/-- Discretization-aware spatial Smagorinsky closure flux
$m^h(v)(x) = -\theta^2 h^2\,|\partial_x^h v(x)|\,\partial_x^h v(x)$. -/
def smagorinskyFlux (θ h : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -θ ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x
theorem smagorinskyFlux_def (θ h : ℝ) (v : ℝ → ℝ) : smagorinskyFlux θ h v =
    fun x ↦ -θ ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x := rfl
@[simp, grind =] theorem smagorinskyFlux_apply (θ h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    smagorinskyFlux θ h v x = -θ ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x := rfl
/-- At $\theta = 0$, `smagorinskyFlux` vanishes identically. -/
theorem smagorinskyFlux_zero_theta (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    smagorinskyFlux 0 h v x = 0 := by simp
/-- On spatially constant profiles, `smagorinskyFlux` vanishes identically. -/
theorem smagorinskyFlux_const (θ h c x : ℝ) : smagorinskyFlux θ h (fun _ ↦ c) x = 0 := by
  simp [smagorinskyFlux_apply]
/-- Pointwise resolved-scale dissipation $-m^h(v)(x)\,\partial_x^h v(x) \ge 0$. -/
theorem smagorinskyFlux_dissipation_nonneg (θ h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ -smagorinskyFlux θ h v x * centralDiffOp h v x := by
  rw [smagorinskyFlux_apply, show -(-θ ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x) *
      centralDiffOp h v x = θ ^ 2 * h ^ 2 * |centralDiffOp h v x| * (centralDiffOp h v x) ^ 2 by
    ring]
  positivity

/-- Step-aware Lax–Wendroff diffusive closure term
$m^\tau_{\mathrm{LW}}(v)(x) = -\theta_\tau\,\tau\,(f'(v(x)))^2\,\partial_x^h v(x)$. -/
def laxWendroffClosureTerm (f : ℝ → ℝ) (θτ h τ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x
theorem laxWendroffClosureTerm_def (f : ℝ → ℝ) (θτ h τ : ℝ) (v : ℝ → ℝ) :
    laxWendroffClosureTerm f θτ h τ v =
      fun x ↦ -θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x := rfl
@[simp, grind =] theorem laxWendroffClosureTerm_apply (f : ℝ → ℝ) (θτ h τ : ℝ) (v : ℝ → ℝ)
    (x : ℝ) : laxWendroffClosureTerm f θτ h τ v x =
      -θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x := rfl
/-- At $\theta_\tau = \frac{1}{2}$, `laxWendroffClosureTerm` equals
$-\nu_{\mathrm{LW}}(v(x))\,\partial_x^h v(x)$. -/
theorem laxWendroffClosureTerm_half_eq_viscosity (f : ℝ → ℝ) (h τ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    laxWendroffClosureTerm f (1 / 2) h τ v x =
      -laxWendroffViscosity f τ (v x) * centralDiffOp h v x := by
  rw [laxWendroffClosureTerm_apply, laxWendroffViscosity_apply]; ring
/-- Linear scaling of `laxWendroffClosureTerm` with the coarse time step $\tau$. -/
theorem laxWendroffClosureTerm_mul_step (f : ℝ → ℝ) (θτ h c τ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    laxWendroffClosureTerm f θτ h (c * τ) v x = c * laxWendroffClosureTerm f θτ h τ v x := by
  simp only [laxWendroffClosureTerm_apply]; ring
/-- Pointwise resolved-scale dissipation of `laxWendroffClosureTerm` is non-negative when
$\theta_\tau \ge 0$ and $\tau \ge 0$. -/
theorem laxWendroffClosureTerm_dissipation_nonneg (f : ℝ → ℝ) {θτ τ : ℝ} (hθτ : 0 ≤ θτ)
    (hτ : 0 ≤ τ) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ -laxWendroffClosureTerm f θτ h τ v x * centralDiffOp h v x := by
  rw [laxWendroffClosureTerm_apply, show -(-θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x) *
      centralDiffOp h v x = θτ * τ * (deriv f (v x)) ^ 2 * (centralDiffOp h v x) ^ 2 by ring]
  positivity

/-- Space–time discretization-aware Smagorinsky closure flux
$m^{h, \tau}(v)(x) = -\theta_h^2 h^2\,|\partial_x^h v(x)|\,\partial_x^h v(x) -
\theta_\tau\,\tau\,(f'(v(x)))^2\,\partial_x^h v(x)$. -/
def spaceTimeSmagorinskyFlux (f : ℝ → ℝ) (θh θτ h τ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -θh ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x -
    θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x
theorem spaceTimeSmagorinskyFlux_def (f : ℝ → ℝ) (θh θτ h τ : ℝ) (v : ℝ → ℝ) :
    spaceTimeSmagorinskyFlux f θh θτ h τ v = fun x ↦
      -θh ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x -
        θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x := rfl
@[simp, grind =] theorem spaceTimeSmagorinskyFlux_apply (f : ℝ → ℝ) (θh θτ h τ : ℝ) (v : ℝ → ℝ)
    (x : ℝ) : spaceTimeSmagorinskyFlux f θh θτ h τ v x =
      -θh ^ 2 * h ^ 2 * |centralDiffOp h v x| * centralDiffOp h v x -
        θτ * τ * (deriv f (v x)) ^ 2 * centralDiffOp h v x := rfl
/-- Additive decomposition of `spaceTimeSmagorinskyFlux` into `smagorinskyFlux` plus
`laxWendroffClosureTerm`. -/
theorem spaceTimeSmagorinskyFlux_eq_add (f : ℝ → ℝ) (θh θτ h τ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    spaceTimeSmagorinskyFlux f θh θτ h τ v x =
      smagorinskyFlux θh h v x + laxWendroffClosureTerm f θτ h τ v x := by
  simp only [spaceTimeSmagorinskyFlux_apply, smagorinskyFlux_apply, laxWendroffClosureTerm_apply]
  ring
/-- At $\tau = 0$, `spaceTimeSmagorinskyFlux` reduces to `smagorinskyFlux`. -/
theorem spaceTimeSmagorinskyFlux_zero_tau (f : ℝ → ℝ) (θh θτ h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    spaceTimeSmagorinskyFlux f θh θτ h 0 v x = smagorinskyFlux θh h v x := by
  rw [spaceTimeSmagorinskyFlux_eq_add]; simp
/-- At $\theta_\tau = 0$, `spaceTimeSmagorinskyFlux` reduces to `smagorinskyFlux`. -/
theorem spaceTimeSmagorinskyFlux_zero_thetaTau (f : ℝ → ℝ) (θh h τ : ℝ) (v : ℝ → ℝ)
    (x : ℝ) : spaceTimeSmagorinskyFlux f θh 0 h τ v x = smagorinskyFlux θh h v x := by
  rw [spaceTimeSmagorinskyFlux_eq_add]; simp
/-- In the no-model limit $\theta_h = 0, \theta_\tau = 0$, `spaceTimeSmagorinskyFlux` vanishes. -/
theorem spaceTimeSmagorinskyFlux_noModel (f : ℝ → ℝ) (h τ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    spaceTimeSmagorinskyFlux f 0 0 h τ v x = 0 := by simp
/-- Pointwise resolved-scale dissipation $-m^{h, \tau}(v)(x)\,\partial_x^h v(x) \ge 0$ whenever
$\theta_\tau \ge 0$ and $\tau \ge 0$. -/
theorem spaceTimeSmagorinskyFlux_dissipation_nonneg (f : ℝ → ℝ) (θh : ℝ) {θτ τ : ℝ}
    (hθτ : 0 ≤ θτ) (hτ : 0 ≤ τ) (h : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    0 ≤ -spaceTimeSmagorinskyFlux f θh θτ h τ v x * centralDiffOp h v x := by
  rw [spaceTimeSmagorinskyFlux_eq_add, neg_add, add_mul]
  exact add_nonneg (smagorinskyFlux_dissipation_nonneg θh h v x)
    (laxWendroffClosureTerm_dissipation_nonneg f hθτ hτ h v x)

end SpaceTimeSmagorinskyClosures

/-! ### 5. Non-Degenerate Periodic Pre-Breaking Inviscid Burgers Benchmark -/

section PeriodicBurgersBenchmark

private lemma contDiff_burgersFlux : ContDiff ℝ (⊤ : ℕ∞) TauCeti.PDE.burgersFlux := by
  rw [show TauCeti.PDE.burgersFlux = fun v ↦ (1 / 2 : ℝ) * v ^ 2 from
    funext TauCeti.PDE.burgersFlux_apply]
  fun_prop

/-- Temporal $C^2$ regularity of the characteristic foot `TauCeti.PDE.burgersFoot` for the periodic
initial profile $u_0(\theta) = \sin\theta + c$ across the pre-breaking interval $(0, 1)$. -/
theorem contDiffOn_burgersFoot_sin_add_const_time (c x : ℝ) :
    ContDiffOn ℝ 2 (fun s ↦ TauCeti.PDE.burgersFoot (fun θ ↦ Real.sin θ + c) s x)
      (Set.Ioo 0 1) := by
  let u₀ : ℝ → ℝ := fun θ ↦ Real.sin θ + c
  let ξ : ℝ → ℝ := fun s ↦ TauCeti.PDE.burgersFoot u₀ s x
  have hden_ne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, 1 + s * Real.cos (ξ s) ≠ 0 := fun s hs ↦ by
    linarith [hs.2, mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (ξ s)) hs.1.le]
  have hξ_hasDeriv : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ξ (-u₀ (ξ s) / (1 + s * Real.cos (ξ s))) s := fun s hs ↦
    TauCeti.PDE.hasDerivAt_burgersFoot_time (fun θ ↦ (Real.hasDerivAt_sin θ).add_const c)
      one_pos Real.neg_one_le_cos ⟨1, forall_mem_range.2 Real.cos_le_one⟩
      ⟨hs.1.le, by simpa using hs.2⟩ x
  have hξ_diffOn : DifferentiableOn ℝ ξ (Set.Ioo 0 1) :=
    fun s hs ↦ (hξ_hasDeriv s hs).differentiableAt.differentiableWithinAt
  have hderiv_eq : Set.EqOn (deriv ξ) (fun s ↦ -u₀ (ξ s) / (1 + s * Real.cos (ξ s)))
      (Set.Ioo 0 1) := fun s hs ↦ (hξ_hasDeriv s hs).deriv
  have hξ_c1 : ContDiffOn ℝ 1 ξ (Set.Ioo 0 1) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) isOpen_Ioo).mpr
      ⟨hξ_diffOn, by simp, contDiffOn_zero.mpr (ContinuousOn.congr ?_ hderiv_eq)⟩
    exact (((by unfold u₀; fun_prop : Continuous u₀).comp_continuousOn
      hξ_diffOn.continuousOn).neg).div (continuousOn_const.add
        (continuousOn_id.mul (Real.continuous_cos.comp_continuousOn hξ_diffOn.continuousOn)))
      hden_ne
  refine (contDiffOn_succ_iff_deriv_of_isOpen (n := 1) isOpen_Ioo).mpr
    ⟨hξ_diffOn, by simp, ContDiffOn.congr ?_ hderiv_eq⟩
  exact (((by unfold u₀; fun_prop : ContDiff ℝ 1 u₀).comp_contDiffOn hξ_c1).neg).div
    (contDiffOn_const.add (contDiffOn_id.mul (Real.contDiff_cos.comp_contDiffOn hξ_c1))) hden_ne

/-- Temporal $C^2$ regularity of `TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + c)` on the
open pre-breaking interval $(0, 1)$. -/
theorem contDiffOn_burgersClassicalSol_sin_add_const_time (c x : ℝ) :
    ContDiffOn ℝ 2 (fun s ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + c) s x)
      (Set.Ioo 0 1) := by
  rw [show (fun s ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + c) s x) =
      (fun θ ↦ Real.sin θ + c) ∘
        (fun s ↦ TauCeti.PDE.burgersFoot (fun θ ↦ Real.sin θ + c) s x) from
    funext fun s ↦ TauCeti.PDE.burgersClassicalSol_def _ s x]
  exact (by fun_prop : ContDiff ℝ 2 (fun θ : ℝ ↦ Real.sin θ + c)).comp_contDiffOn
    (contDiffOn_burgersFoot_sin_add_const_time c x)
/-- Pointwise temporal `ContDiffAt ℝ 2` regularity of the periodic pre-breaking Burgers benchmark
$u(x, t) = \mathrm{burgersClassicalSol}(\sin\theta + 2, t, x)$ for every $t \in (0, 1)$. -/
theorem contDiffAt_burgersClassicalSol_sin_add_two_time (x : ℝ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    ContDiffAt ℝ 2 (fun s ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) s x) t :=
  (contDiffOn_burgersClassicalSol_sin_add_const_time 2 x).contDiffAt (isOpen_Ioo.mem_nhds ht)

/-- Uniform lower bound $u(x, t) \ge 1$ for `burgersClassicalSol (fun θ ↦ Real.sin θ + 2)`. -/
theorem burgersClassicalSol_sin_add_two_ge_one (t x : ℝ) :
    1 ≤ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t x := by
  rw [TauCeti.PDE.burgersClassicalSol_def]
  linarith [Real.neg_one_le_sin (TauCeti.PDE.burgersFoot (fun θ ↦ Real.sin θ + 2) t x)]
/-- Strict positivity of the Lax–Wendroff viscosity for the periodic Burgers benchmark
$u_0(\theta) = \sin\theta + 2$ at every space–time point $(x, t)$ and every step size $\tau > 0$. -/
theorem laxWendroffViscosity_burgersClassicalSol_sin_add_two_pos (x t : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    0 < laxWendroffViscosity TauCeti.PDE.burgersFlux τ
      (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t x) := by
  refine laxWendroffViscosity_pos hτ ?_
  rw [TauCeti.PDE.deriv_burgersFlux]; linarith [burgersClassicalSol_sin_add_two_ge_one t x]

/-- **First Lax–Wendroff expansion on the periodic Burgers benchmark**: for $u(x, t) =
\mathrm{burgersClassicalSol}(\sin\theta + 2, t, x)$ and any $t \in (0, 1)$,
$r^\tau_{\mathrm{time}}(u)(x, t) - \frac{\tau}{2}\,\partial_t(f_{\mathrm{B}}(u))(x, t) =
O(\tau^2)$ as $\tau \to 0^+$. -/
theorem rTimeFlux_burgersClassicalSol_sin_add_two_sub_half_tau_deriv_isBigO (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    (fun τ ↦ rTimeFlux (fun w y ↦ TauCeti.PDE.burgersFlux (w y)) τ
        (fun y s ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) s y) x t -
      (τ / 2) * deriv (fun s ↦ TauCeti.PDE.burgersFlux
        (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) s x)) t)
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) :=
  rTimeFlux_sub_half_tau_deriv_isBigO
    ((contDiff_burgersFlux.of_le (by simp)).contDiffAt.comp t
      (contDiffAt_burgersClassicalSol_sin_add_two_time x ht))

/-- **Diffusive Lax–Wendroff expansion on the periodic Burgers benchmark**: for $u(x, t) =
\mathrm{burgersClassicalSol}(\sin\theta + 2, t, x)$ and any $t \in (0, 1)$, `rTimeFlux` satisfies
the second-order diffusive asymptotic expansion:
$r^\tau_{\mathrm{time}}(u)(x, t) - (-\frac{\tau}{2}(f_{\mathrm{B}}'(u(x, t)))^2\,\partial_x u(x, t))
= O(\tau^2)$ as $\tau \to 0^+$. -/
theorem rTimeFlux_burgersClassicalSol_sin_add_two_laxWendroff_isBigO (x : ℝ) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 1) :
    (fun τ ↦ rTimeFlux (fun w y ↦ TauCeti.PDE.burgersFlux (w y)) τ
        (fun y s ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) s y) x t -
      (-(τ / 2) * (deriv TauCeti.PDE.burgersFlux
          (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t x)) ^ 2 *
        deriv (fun y ↦ TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t y) x))
      =O[𝓝[>] 0] (fun τ ↦ τ ^ 2) := by
  have hql := TauCeti.PDE.isQuasilinearTransportSolution_burgersClassicalSol
    (u₀ := fun θ ↦ Real.sin θ + 2) (u₀' := Real.cos) (M := 1)
    (fun θ ↦ (Real.hasDerivAt_sin θ).add_const 2) one_pos Real.neg_one_le_cos
    ⟨1, forall_mem_range.2 Real.cos_le_one⟩
  exact rTimeFlux_convective_laxWendroff_isBigO (contDiff_burgersFlux.of_le (by simp)) hql
    ⟨ht.1.le, by simpa using ht.2⟩ (Set.mem_univ x)
    (contDiffAt_burgersClassicalSol_sin_add_two_time x ht)

/-- Non-vanishing leading-order Lax–Wendroff diffusion witness at
$(x, t) = (\pi + 1, \tfrac{1}{2})$: the leading $O(\tau)$ Lax–Wendroff diffusion term evaluates to
$4\tau$, confirming that `rTimeFlux` is genuinely first-order in $\tau$ rather than $O(\tau^2)$. -/
theorem laxWendroffLeadingTerm_burgersClassicalSol_sin_add_two_half (τ : ℝ) :
    -(τ / 2) * (deriv TauCeti.PDE.burgersFlux
        (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) (1 / 2) (Real.pi + 1))) ^ 2 *
      deriv (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) (1 / 2)) (Real.pi + 1) =
      4 * τ := by
  have hbij := TauCeti.PDE.bijective_charMap_sin_add_const 2 (t := 1 / 2) (by norm_num)
    (by norm_num)
  have hu_val : TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) (1 / 2) (Real.pi + 1) =
      2 := by
    rw [show Real.pi + 1 = Real.pi + (1 / 2 : ℝ) * (Real.sin Real.pi + 2) by rw [Real.sin_pi]; ring,
      TauCeti.PDE.burgersClassicalSol_charMap hbij.1 Real.pi, Real.sin_pi, zero_add]
  have hd := TauCeti.PDE.deriv_burgersClassicalSol_sin_add_const_pi 2 (t := 1 / 2) (by norm_num)
    (by norm_num)
  rw [show Real.pi + (1 / 2 : ℝ) * 2 = Real.pi + 1 by ring] at hd
  rw [hu_val, TauCeti.PDE.deriv_burgersFlux, hd]; ring

end PeriodicBurgersBenchmark

end Papers.arxiv_2606_17759
