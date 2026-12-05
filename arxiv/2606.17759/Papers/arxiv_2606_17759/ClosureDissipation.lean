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

public import Papers.arxiv_2606_17759.DiscreteGrid
public import Papers.arxiv_2606_17759.ResidualDecomp

/-!
# Periodic Closure Dissipation, Residual Orthogonality, and Space–Time LES Synthesis

Formalization of discrete closure-dissipation calculus, dissipation matching, orthogonal
eddy-viscosity versus non-dissipative residual projection, and unified space–time LES benchmarks
from Sections 3–5 of Syver Døving Agdestein, *"Time integration as filtering: a space–time
discretization-aware LES formulation"* (`arXiv:2606.17759v1`), uniting `FilterSwap`,
`DiscreteGrid`, and `ResidualDecomp`.

1. **Sampling, discrete closures, and stability**: `sampleCellCenters` and `sampleCellFaces`
   intertwine `centralDiffOp` with `periodicFaceGrad` on $N h$-periodic profiles and map
   `smagorinskyFlux`, `laxWendroffClosureTerm`, and `spaceTimeSmagorinskyFlux` onto `ZMod N → ℝ`.
   Lax–Wendroff dissipation scales linearly in $\tau$, whereas $\tau$-agnostic fluxes with nonzero
   divergence increase forward-Euler kinetic energy once
   $\tau > 2 D(F, v) / \langle (\partial_x^h F)^2 \rangle$.
2. **Four-term dissipation, upwind fit, and orthogonal residual split**: Face-sampling splits
   $D(r^{h, \tau}, v)$ into three $\tau$-independent spatial terms plus
   $D(r^\tau_{\mathrm{time}}, v)$. Continuum periodic scalar fluxes exert zero convective
   dissipation, whereas upwind over-dissipates and requires $c_h < 0$ in `signedSmagorinskyFlux`.
   Projecting onto $-\nu_{\mathrm{fit}}\,\partial_x^h v$ orthogonally separates
   `dissipativeProjFlux` from `nonDissipativeFlux`.
3. **Joint space–time LES benchmarks**: Unites all modules on Wood's viscous Burgers solution
   ($\nu = 5 \times 10^{-4}$, $h = 2\pi / 300$, $t_0 = 1/10$), $2\pi$-periodic pre-breaking inviscid
   Burgers $u_0(\theta) = \sin\theta + 2$ on `ZMod 3`, and the $13\,500 \to 300$ discrete DNS
   rollout ($K = 45$, $M \in \{25, 50, 100, 200, 400\}$).

## Main declarations

* `sampleCellCenters`, `sampleCellFaces`, `sampleCellFaces_centralDiffOp_eq_periodicFaceGrad`,
  `periodicFaceAvg`, `periodicSmagorinskyFlux`, `periodicLaxWendroffFlux`,
  `periodicSpaceTimeSmagFlux`, `sampleCellFaces_smagorinskyFlux`,
  `sampleCellFaces_laxWendroffClosureTerm`, `sampleCellFaces_spaceTimeSmagorinskyFlux`.
* `periodicDissipationRate_smagorinsky`, `periodicDissipationRate_smagorinsky_nonneg`,
  `periodicDissipationRate_smagorinsky_pos`, `periodicDissipationRate_laxWendroff`,
  `periodicDissipationRate_laxWendroff_nonneg`, `periodicDissipationRate_laxWendroff_pos`,
  `periodicDissipationRate_laxWendroff_div_tau`, `periodicDissipationRate_spaceTimeSmag`,
  `periodicKineticEnergy_periodicFVStep_le_iff`,
  `periodicKineticEnergy_gt_of_stepAgnostic_large_tau`.
* `periodicDissipationRate_residualFlux_eq_sum_four`, `periodicDissipationRate_rSpatialSum_eq`,
  `integral_flux_mul_deriv_periodic_of_hasDerivAt`, `integral_flux_mul_deriv_periodic_eq_zero`,
  `integral_burgersFlux_mul_deriv_periodic_eq_zero`, `signedSmagorinskyFlux`,
  `dissipationMatchedSmagCoeff`, `periodicDissipationRate_signedSmagorinsky_eq_iff`,
  `dissipationMatchedSmagCoeff_pos_iff`, `dissipationMatchedSmagCoeff_neg_iff`,
  `fittedEddyViscosity`, `dissipativeProjFlux`, `nonDissipativeFlux`,
  `eq_dissipativeProjFlux_add_nonDissipativeFlux`, `periodicDissipationRate_dissipativeProjFlux`,
  `periodicDissipationRate_nonDissipativeFlux`,
  `periodicGridMean_sq_eq_dissipativeProjFlux_add_nonDissipativeFlux`,
  `nonDissipativeFlux_zmod3_witness`.
* `joint_viscousBurgers_spaceTimeLES_witness`, `joint_periodicInviscidBurgers_laxWendroff_witness`,
  `joint_discreteExperiment_13500_to_300_witness`.

## Source correspondence

- `agdestein.tex` (`arXiv:2606.17759v1`):
- `\label{ag:sec:decomp}`, `\label{ag:eq:smag-h}`, `\label{ag:eq:lw}`, `\label{ag:eq:smag-ht}`
  (`179-208`): `sampleCellCenters`, `sampleCellFaces`,
  `sampleCellFaces_centralDiffOp_eq_periodicFaceGrad`, `periodicFaceAvg`,
  `periodicSmagorinskyFlux`, `periodicLaxWendroffFlux`, `periodicSpaceTimeSmagFlux`,
  `sampleCellFaces_smagorinskyFlux`, `sampleCellFaces_laxWendroffClosureTerm`,
  `sampleCellFaces_spaceTimeSmagorinskyFlux`, `periodicDissipationRate_smagorinsky`,
  `periodicDissipationRate_laxWendroff`, `periodicDissipationRate_spaceTimeSmag`.
- `\label{ag:sec:experiment}` (`260-274`, `289-327`), `\label{ag:sec:conclusion}` (`345-350`):
  `periodicDissipationRate_laxWendroff_div_tau`,
  `periodicKineticEnergy_gt_of_stepAgnostic_large_tau`,
  `periodicDissipationRate_residualFlux_eq_sum_four`, `periodicDissipationRate_rSpatialSum_eq`,
  `integral_flux_mul_deriv_periodic_eq_zero`, `signedSmagorinskyFlux`,
  `dissipationMatchedSmagCoeff`, `dissipationMatchedSmagCoeff_pos_iff`,
  `dissipationMatchedSmagCoeff_neg_iff`, `fittedEddyViscosity`, `dissipativeProjFlux`,
  `nonDissipativeFlux`, `periodicDissipationRate_dissipativeProjFlux`,
  `periodicDissipationRate_nonDissipativeFlux`,
  `periodicGridMean_sq_eq_dissipativeProjFlux_add_nonDissipativeFlux`,
  `nonDissipativeFlux_zmod3_witness`.
- Sections 2–5 unified benchmarks (`103-235`, `333-352`):
  `joint_viscousBurgers_spaceTimeLES_witness`,
  `joint_periodicInviscidBurgers_laxWendroff_witness`,
  `joint_discreteExperiment_13500_to_300_witness`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2606_17759
open Filter MeasureTheory Set Topology NumericalAnalysis

/-! ### 1. Periodic Continuum-to-Grid Sampling, Discrete Closures, and Step-Agnostic Instability -/

section PeriodicSamplingDefs
variable {N : ℕ}

/-- Cell-center sampling $v_i = v(x_0 + i h)$ of a continuum spatial profile on `ZMod N`. -/
def sampleCellCenters (x₀ h : ℝ) (v : ℝ → ℝ) (i : ZMod N) : ℝ := v (x₀ + (i.val : ℝ) * h)
theorem sampleCellCenters_def (x₀ h : ℝ) (v : ℝ → ℝ) :
    sampleCellCenters x₀ h v = fun i : ZMod N ↦ v (x₀ + (i.val : ℝ) * h) := rfl
@[simp, grind =] theorem sampleCellCenters_apply (x₀ h : ℝ) (v : ℝ → ℝ) (i : ZMod N) :
    sampleCellCenters x₀ h v i = v (x₀ + (i.val : ℝ) * h) := rfl

/-- Right-face sampling $\varphi_{i + 1/2} = \varphi(x_0 + (i + \tfrac{1}{2}) h)$ on `ZMod N`. -/
def sampleCellFaces (x₀ h : ℝ) (φ : ℝ → ℝ) (i : ZMod N) : ℝ := φ (x₀ + ((i.val : ℝ) + 1 / 2) * h)
theorem sampleCellFaces_def (x₀ h : ℝ) (φ : ℝ → ℝ) :
    sampleCellFaces x₀ h φ = fun i : ZMod N ↦ φ (x₀ + ((i.val : ℝ) + 1 / 2) * h) := rfl
@[simp, grind =] theorem sampleCellFaces_apply (x₀ h : ℝ) (φ : ℝ → ℝ) (i : ZMod N) :
    sampleCellFaces x₀ h φ i = φ (x₀ + ((i.val : ℝ) + 1 / 2) * h) := rfl
/-- Pointwise additivity of `sampleCellFaces`. -/
theorem sampleCellFaces_add (x₀ h : ℝ) (φ₁ φ₂ : ℝ → ℝ) (i : ZMod N) :
    sampleCellFaces x₀ h (fun y ↦ φ₁ y + φ₂ y) i =
      sampleCellFaces x₀ h φ₁ i + sampleCellFaces x₀ h φ₂ i := rfl
/-- Pointwise subtraction linearity of `sampleCellFaces`. -/
theorem sampleCellFaces_sub (x₀ h : ℝ) (φ₁ φ₂ : ℝ → ℝ) (i : ZMod N) :
    sampleCellFaces x₀ h (fun y ↦ φ₁ y - φ₂ y) i =
      sampleCellFaces x₀ h φ₁ i - sampleCellFaces x₀ h φ₂ i := rfl

/-- Midpoint face reconstruction $\bar{v}_{i + 1/2} = (v_i + v_{i + 1}) / 2$ on `ZMod N`. -/
def periodicFaceAvg (v : ZMod N → ℝ) (i : ZMod N) : ℝ := (v i + v (i + 1)) / 2
theorem periodicFaceAvg_def (v : ZMod N → ℝ) : periodicFaceAvg v = fun i ↦ (v i + v (i + 1)) / 2 :=
  rfl
@[simp, grind =] theorem periodicFaceAvg_apply (v : ZMod N → ℝ) (i : ZMod N) :
    periodicFaceAvg v i = (v i + v (i + 1)) / 2 := rfl
/-- Midpoint face reconstruction preserves constant periodic states. -/
theorem periodicFaceAvg_const (c : ℝ) (i : ZMod N) : periodicFaceAvg (fun _ : ZMod N ↦ c) i = c :=
  by rw [periodicFaceAvg_apply]; ring

/-- Discrete periodic Smagorinsky closure $m^h_i(v) = -\theta^2 h^2\,|(\partial_x^h v)_i|\,
(\partial_x^h v)_i$ on `ZMod N`. -/
def periodicSmagorinskyFlux (θ h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -θ ^ 2 * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i
theorem periodicSmagorinskyFlux_def (θ h : ℝ) (v : ZMod N → ℝ) : periodicSmagorinskyFlux θ h v =
    fun i ↦ -θ ^ 2 * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem periodicSmagorinskyFlux_apply (θ h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    periodicSmagorinskyFlux θ h v i =
      -θ ^ 2 * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i := rfl
/-- On constant periodic profiles, `periodicSmagorinskyFlux` vanishes identically. -/
theorem periodicSmagorinskyFlux_const (θ h c : ℝ) (i : ZMod N) :
    periodicSmagorinskyFlux θ h (fun _ : ZMod N ↦ c) i = 0 := by
  rw [periodicSmagorinskyFlux_apply, periodicFaceGrad_const, abs_zero]; ring

/-- Discrete periodic Lax–Wendroff closure $m^\tau_{\mathrm{LW}, i} =
-\theta_\tau\,\tau\,(f'(v_{\mathrm{face}, i}))^2\,(\partial_x^h v)_i$. -/
def periodicLaxWendroffFlux (f : ℝ → ℝ) (θτ h τ : ℝ) (vFace v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -θτ * τ * (deriv f (vFace i)) ^ 2 * periodicFaceGrad h v i
theorem periodicLaxWendroffFlux_def (f : ℝ → ℝ) (θτ h τ : ℝ) (vFace v : ZMod N → ℝ) :
    periodicLaxWendroffFlux f θτ h τ vFace v =
      fun i ↦ -θτ * τ * (deriv f (vFace i)) ^ 2 * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem periodicLaxWendroffFlux_apply (f : ℝ → ℝ) (θτ h τ : ℝ)
    (vFace v : ZMod N → ℝ) (i : ZMod N) : periodicLaxWendroffFlux f θτ h τ vFace v i =
      -θτ * τ * (deriv f (vFace i)) ^ 2 * periodicFaceGrad h v i := rfl
/-- Linear scaling of `periodicLaxWendroffFlux` with the coarse time step $\tau$. -/
theorem periodicLaxWendroffFlux_mul_step (f : ℝ → ℝ) (θτ h c τ : ℝ) (vFace v : ZMod N → ℝ)
    (i : ZMod N) : periodicLaxWendroffFlux f θτ h (c * τ) vFace v i =
      c * periodicLaxWendroffFlux f θτ h τ vFace v i := by
  rw [periodicLaxWendroffFlux_apply, periodicLaxWendroffFlux_apply]; ring
/-- At $\theta_\tau = \frac{1}{2}$, `periodicLaxWendroffFlux` equals
$-\nu_{\mathrm{LW}}(v_{\mathrm{face}, i})\,(\partial_x^h v)_i$. -/
theorem periodicLaxWendroffFlux_half_eq_viscosity (f : ℝ → ℝ) (h τ : ℝ) (vFace v : ZMod N → ℝ)
    (i : ZMod N) : periodicLaxWendroffFlux f (1 / 2) h τ vFace v i =
      -laxWendroffViscosity f τ (vFace i) * periodicFaceGrad h v i := by
  rw [periodicLaxWendroffFlux_apply, laxWendroffViscosity_apply]; ring

/-- Discrete periodic space–time Smagorinsky closure combining `periodicSmagorinskyFlux` and
`periodicLaxWendroffFlux` on `ZMod N`. -/
def periodicSpaceTimeSmagFlux (f : ℝ → ℝ) (θh θτ h τ : ℝ) (vFace v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  periodicSmagorinskyFlux θh h v i + periodicLaxWendroffFlux f θτ h τ vFace v i
theorem periodicSpaceTimeSmagFlux_def (f : ℝ → ℝ) (θh θτ h τ : ℝ) (vFace v : ZMod N → ℝ) :
    periodicSpaceTimeSmagFlux f θh θτ h τ vFace v = fun i ↦
      periodicSmagorinskyFlux θh h v i + periodicLaxWendroffFlux f θτ h τ vFace v i := rfl
@[simp, grind =] theorem periodicSpaceTimeSmagFlux_apply (f : ℝ → ℝ) (θh θτ h τ : ℝ)
    (vFace v : ZMod N → ℝ) (i : ZMod N) : periodicSpaceTimeSmagFlux f θh θτ h τ vFace v i =
      periodicSmagorinskyFlux θh h v i + periodicLaxWendroffFlux f θτ h τ vFace v i := rfl
/-- At $\tau = 0$, `periodicSpaceTimeSmagFlux` reduces to `periodicSmagorinskyFlux`. -/
theorem periodicSpaceTimeSmagFlux_zero_tau (f : ℝ → ℝ) (θh θτ h : ℝ) (vFace v : ZMod N → ℝ)
    (i : ZMod N) :
    periodicSpaceTimeSmagFlux f θh θτ h 0 vFace v i = periodicSmagorinskyFlux θh h v i := by
  rw [periodicSpaceTimeSmagFlux_apply, periodicLaxWendroffFlux_apply]; ring

end PeriodicSamplingDefs

section PeriodicClosureDissipation
variable {N : ℕ} [NeZero N]

/-- **Continuum-to-grid difference intertwining**: for any $N h$-periodic profile $v : \mathbb{R}
\to \mathbb{R}$, sampling `centralDiffOp h v` at cell faces equals `periodicFaceGrad` of
`sampleCellCenters x₀ h v` on `ZMod N`, including across the periodic wrap-around face. -/
theorem sampleCellFaces_centralDiffOp_eq_periodicFaceGrad {x₀ h : ℝ} {v : ℝ → ℝ}
    (hv : Function.Periodic v ((N : ℝ) * h)) (i : ZMod N) :
    sampleCellFaces x₀ h (centralDiffOp h v) i =
      periodicFaceGrad h (sampleCellCenters x₀ h v) i := by
  rw [sampleCellFaces_apply, centralDiffOp_apply, periodicFaceGrad_apply, sampleCellCenters_apply,
    sampleCellCenters_apply, smul_eq_mul,
    show x₀ + ((i.val : ℝ) + 1 / 2) * h + h / 2 = x₀ + ((i.val : ℝ) + 1) * h by ring,
    show x₀ + ((i.val : ℝ) + 1 / 2) * h - h / 2 = x₀ + (i.val : ℝ) * h by ring]
  have hcast : i + 1 = ((i.val + 1 : ℕ) : ZMod N) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one]
  have hval : (i + 1).val = (i.val + 1) % N := by rw [hcast, ZMod.val_natCast]
  have hright : v (x₀ + ((i.val : ℝ) + 1) * h) = v (x₀ + (((i + 1).val : ℕ) : ℝ) * h) := by
    rcases (show i.val + 1 ≤ N from ZMod.val_lt i).eq_or_lt with heq | hlt
    · have hcastR : (i.val : ℝ) + 1 = (N : ℝ) := by exact_mod_cast heq
      rw [hval, heq, Nat.mod_self, Nat.cast_zero, zero_mul, add_zero, hcastR, hv x₀]
    · rw [hval, Nat.mod_eq_of_lt hlt, Nat.cast_add, Nat.cast_one]
  rw [hright, div_eq_inv_mul]
/-- Sampling `smagorinskyFlux` of an $N h$-periodic profile yields `periodicSmagorinskyFlux`. -/
theorem sampleCellFaces_smagorinskyFlux (θ x₀ h : ℝ) {v : ℝ → ℝ}
    (hv : Function.Periodic v ((N : ℝ) * h)) (i : ZMod N) :
    sampleCellFaces x₀ h (smagorinskyFlux θ h v) i =
      periodicSmagorinskyFlux θ h (sampleCellCenters x₀ h v) i := by
  have hdiff := sampleCellFaces_centralDiffOp_eq_periodicFaceGrad (x₀ := x₀) hv i
  rw [sampleCellFaces_apply] at hdiff
  rw [sampleCellFaces_apply, smagorinskyFlux_apply, periodicSmagorinskyFlux_apply, hdiff]
/-- Sampling `laxWendroffClosureTerm` of an $N h$-periodic profile yields
`periodicLaxWendroffFlux`. -/
theorem sampleCellFaces_laxWendroffClosureTerm (f : ℝ → ℝ) (θτ x₀ h τ : ℝ) {v : ℝ → ℝ}
    (hv : Function.Periodic v ((N : ℝ) * h)) (i : ZMod N) :
    sampleCellFaces x₀ h (laxWendroffClosureTerm f θτ h τ v) i =
      periodicLaxWendroffFlux f θτ h τ (sampleCellFaces x₀ h v) (sampleCellCenters x₀ h v) i := by
  have hdiff := sampleCellFaces_centralDiffOp_eq_periodicFaceGrad (x₀ := x₀) hv i
  rw [sampleCellFaces_apply] at hdiff
  rw [sampleCellFaces_apply, laxWendroffClosureTerm_apply, periodicLaxWendroffFlux_apply,
    sampleCellFaces_apply, hdiff]
/-- Sampling `spaceTimeSmagorinskyFlux` of an $N h$-periodic profile yields
`periodicSpaceTimeSmagFlux`. -/
theorem sampleCellFaces_spaceTimeSmagorinskyFlux (f : ℝ → ℝ) (θh θτ x₀ h τ : ℝ) {v : ℝ → ℝ}
    (hv : Function.Periodic v ((N : ℝ) * h)) (i : ZMod N) :
    sampleCellFaces x₀ h (spaceTimeSmagorinskyFlux f θh θτ h τ v) i =
      periodicSpaceTimeSmagFlux f θh θτ h τ (sampleCellFaces x₀ h v) (sampleCellCenters x₀ h v) i :=
by
  rw [show spaceTimeSmagorinskyFlux f θh θτ h τ v =
      fun y ↦ smagorinskyFlux θh h v y + laxWendroffClosureTerm f θτ h τ v y from
      funext (spaceTimeSmagorinskyFlux_eq_add f θh θτ h τ v),
    sampleCellFaces_add, sampleCellFaces_smagorinskyFlux θh x₀ h hv i,
    sampleCellFaces_laxWendroffClosureTerm f θτ x₀ h τ hv i, periodicSpaceTimeSmagFlux_apply]

/-- **Exact Smagorinsky resolved-scale dissipation identity**:
$D(m^h(v), v) = \theta^2 h^2\,\langle |\partial_x^h v|^3 \rangle$. -/
theorem periodicDissipationRate_smagorinsky (θ h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (periodicSmagorinskyFlux θ h v) v =
      θ ^ 2 * h ^ 2 * periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3) := by
  rw [periodicDissipationRate_def]
  have hpt : (fun i ↦ periodicSmagorinskyFlux θ h v i * periodicFaceGrad h v i) =
      fun i ↦ -(θ ^ 2 * h ^ 2) * |periodicFaceGrad h v i| ^ 3 := funext fun i ↦ by
    rw [periodicSmagorinskyFlux_apply]
    have hsq : periodicFaceGrad h v i * periodicFaceGrad h v i = |periodicFaceGrad h v i| ^ 2 := by
      rw [← sq, sq_abs]
    linear_combination -θ ^ 2 * h ^ 2 * |periodicFaceGrad h v i| * hsq
  rw [hpt, periodicGridMean_const_mul]; ring
/-- Unconditional non-negativity of Smagorinsky resolved-scale dissipation. -/
theorem periodicDissipationRate_smagorinsky_nonneg (θ h : ℝ) (v : ZMod N → ℝ) :
    0 ≤ periodicDissipationRate h (periodicSmagorinskyFlux θ h v) v := by
  rw [periodicDissipationRate_smagorinsky]
  exact mul_nonneg (by positivity)
    (periodicGridMean_nonneg fun i ↦ pow_nonneg (abs_nonneg (periodicFaceGrad h v i)) 3)
/-- Strict positivity of Smagorinsky dissipation on non-constant periodic states when
$\theta \neq 0$ and $h \neq 0$. -/
theorem periodicDissipationRate_smagorinsky_pos {θ h : ℝ} {v : ZMod N → ℝ}
    (hθ : θ ≠ 0) (hh : h ≠ 0) (hv : ∃ i, v (i + 1) ≠ v i) :
    0 < periodicDissipationRate h (periodicSmagorinskyFlux θ h v) v := by
  rcases hv with ⟨i₀, hi₀⟩; rw [periodicDissipationRate_smagorinsky]
  have hgrad_ne : periodicFaceGrad h v i₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hi₀) hh
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hθ) (sq_pos_of_ne_zero hh))
    (periodicGridMean_pos_of_nonneg (fun i ↦ pow_nonneg (abs_nonneg _) 3)
      ⟨i₀, pow_pos (abs_pos.mpr hgrad_ne) 3⟩)

/-- **Exact Lax–Wendroff resolved-scale dissipation identity**:
$D(m^\tau_{\mathrm{LW}}, v) = \theta_\tau\,\tau\,\langle (f'(v_{\mathrm{face}}))^2\,
(\partial_x^h v)^2 \rangle$. -/
theorem periodicDissipationRate_laxWendroff (f : ℝ → ℝ) (θτ h τ : ℝ) (vFace v : ZMod N → ℝ) :
    periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ vFace v) v =
      θτ * τ *
        periodicGridMean (fun i ↦ (deriv f (vFace i)) ^ 2 * (periodicFaceGrad h v i) ^ 2) := by
  rw [periodicDissipationRate_def]
  have hpt : (fun i ↦ periodicLaxWendroffFlux f θτ h τ vFace v i * periodicFaceGrad h v i) =
      fun i ↦ -(θτ * τ) * ((deriv f (vFace i)) ^ 2 * (periodicFaceGrad h v i) ^ 2) :=
    funext fun i ↦ by rw [periodicLaxWendroffFlux_apply]; ring
  rw [hpt, periodicGridMean_const_mul]; ring
/-- Non-negativity of Lax–Wendroff dissipation when $\theta_\tau \ge 0$ and $\tau \ge 0$. -/
theorem periodicDissipationRate_laxWendroff_nonneg (f : ℝ → ℝ) {θτ τ : ℝ}
    (hθτ : 0 ≤ θτ) (hτ : 0 ≤ τ) (h : ℝ) (vFace v : ZMod N → ℝ) :
    0 ≤ periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ vFace v) v := by
  rw [periodicDissipationRate_laxWendroff]
  exact mul_nonneg (mul_nonneg hθτ hτ)
    (periodicGridMean_nonneg fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
/-- Strict positivity of Lax–Wendroff dissipation when $\theta_\tau > 0$, $\tau > 0$, $h \neq 0$,
and at least one active jump face has $f'(v_{\mathrm{face}, i}) \neq 0$. -/
theorem periodicDissipationRate_laxWendroff_pos {f : ℝ → ℝ} {θτ h τ : ℝ} {vFace v : ZMod N → ℝ}
    (hθτ : 0 < θτ) (hτ : 0 < τ) (hh : h ≠ 0)
    (hact : ∃ i, deriv f (vFace i) ≠ 0 ∧ v (i + 1) ≠ v i) :
    0 < periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ vFace v) v := by
  rcases hact with ⟨i₀, hfp, hjump⟩; rw [periodicDissipationRate_laxWendroff]
  have hgrad_ne : periodicFaceGrad h v i₀ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hjump) hh
  exact mul_pos (mul_pos hθτ hτ)
    (periodicGridMean_pos_of_nonneg (fun i ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      ⟨i₀, mul_pos (sq_pos_of_ne_zero hfp) (sq_pos_of_ne_zero hgrad_ne)⟩)
/-- **Exact linear-in-$\tau$ scaling of Lax–Wendroff dissipation**: for $\tau \neq 0$,
$D(m^\tau_{\mathrm{LW}}, v) / \tau = \theta_\tau\,\langle (f'(v_{\mathrm{face}}))^2\,
(\partial_x^h v)^2 \rangle$ is independent of $\tau$. -/
theorem periodicDissipationRate_laxWendroff_div_tau (f : ℝ → ℝ) (θτ h : ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (vFace v : ZMod N → ℝ) :
    periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ vFace v) v / τ =
      θτ * periodicGridMean (fun i ↦ (deriv f (vFace i)) ^ 2 * (periodicFaceGrad h v i) ^ 2) := by
  rw [periodicDissipationRate_laxWendroff, mul_right_comm θτ τ _, mul_div_cancel_right₀ _ hτ]
/-- Additive dissipation rate of `periodicSpaceTimeSmagFlux` into Smagorinsky plus Lax–Wendroff. -/
theorem periodicDissipationRate_spaceTimeSmag (f : ℝ → ℝ) (θh θτ h τ : ℝ) (vFace v : ZMod N → ℝ) :
    periodicDissipationRate h (periodicSpaceTimeSmagFlux f θh θτ h τ vFace v) v =
      periodicDissipationRate h (periodicSmagorinskyFlux θh h v) v +
        periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ vFace v) v :=
  periodicDissipationRate_add h (periodicSmagorinskyFlux θh h v)
    (periodicLaxWendroffFlux f θτ h τ vFace v) v
/-- Non-negativity of `periodicSpaceTimeSmagFlux` dissipation for $\theta_\tau, \tau \ge 0$. -/
theorem periodicDissipationRate_spaceTimeSmag_nonneg (f : ℝ → ℝ) (θh : ℝ) {θτ τ : ℝ}
    (hθτ : 0 ≤ θτ) (hτ : 0 ≤ τ) (h : ℝ) (vFace v : ZMod N → ℝ) :
    0 ≤ periodicDissipationRate h (periodicSpaceTimeSmagFlux f θh θτ h τ vFace v) v := by
  rw [periodicDissipationRate_spaceTimeSmag]
  exact add_nonneg (periodicDissipationRate_smagorinsky_nonneg θh h v)
    (periodicDissipationRate_laxWendroff_nonneg f hθτ hτ h vFace v)

/-- Forward-Euler kinetic-energy stability threshold for any periodic flux $F$ with positive
discrete divergence norm and $\tau > 0$. -/
theorem periodicKineticEnergy_periodicFVStep_le_iff {h τ : ℝ} {F v : ZMod N → ℝ}
    (hdiv : 0 < periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2)) (hτ : 0 < τ) :
    periodicKineticEnergy (periodicFVStep h τ F v) ≤ periodicKineticEnergy v ↔
      τ ≤ 2 * periodicDissipationRate h F v /
        periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2) := by
  have hbal := periodicKineticEnergy_periodicFVStep h τ F v
  set D := periodicDissipationRate h F v
  set M := periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2)
  have hfac : -τ * D + τ ^ 2 / 2 * M = (τ / 2) * (τ * M - 2 * D) := by ring
  refine ⟨fun hle ↦ (le_div_iff₀ hdiv).mpr ?_, fun hbound ↦ ?_⟩
  · have hnp : (τ / 2) * (τ * M - 2 * D) ≤ 0 := by linarith
    linarith [nonpos_of_mul_nonpos_right hnp (half_pos hτ)]
  · have hle0 : τ * M - 2 * D ≤ 0 := by linarith [(le_div_iff₀ hdiv).mp hbound]
    linarith [mul_nonpos_of_nonneg_of_nonpos (half_pos hτ).le hle0]
/-- **Forward-Euler large-$\tau$ energy blow-up for step-agnostic closures**: for any flux
$F : \mathrm{ZMod}\;N \to \mathbb{R}$ independent of $\tau$ with $\langle (\partial_x^h F)^2
\rangle > 0$, every step size exceeding $2 D(F, v) / \langle (\partial_x^h F)^2 \rangle$ strictly
increases discrete kinetic energy. -/
theorem periodicKineticEnergy_gt_of_stepAgnostic_large_tau {h τ : ℝ} {F v : ZMod N → ℝ}
    (hdiv : 0 < periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2)) (hτ_pos : 0 < τ)
    (hτ_large : 2 * periodicDissipationRate h F v /
      periodicGridMean (fun i ↦ (periodicFluxDiv h F i) ^ 2) < τ) :
    periodicKineticEnergy v < periodicKineticEnergy (periodicFVStep h τ F v) := by
  by_contra hnot; push Not at hnot
  exact not_le_of_gt hτ_large ((periodicKineticEnergy_periodicFVStep_le_iff hdiv hτ_pos).mp hnot)

end PeriodicClosureDissipation

/-! ### 2. Four-Term Dissipation Split, Upwind Anti-Dissipative Fit, and Residual Orthogonality -/

section FourTermDissipationSplit
variable {N : ℕ} [NeZero N]

/-- **Four-term resolved-scale dissipation split**: sampling `residualFlux` at periodic cell faces
splits $D(r^{h, \tau}, v)$ into the dissipation rates of `rLESFlux`, `rNumFlux`, `rDivFlux`, and
`rTimeFlux`. -/
theorem periodicDissipationRate_residualFlux_eq_sum_four (F fNum : (ℝ → ℝ) → (ℝ → ℝ))
    (x₀ h τ t : ℝ) (u : ℝ → ℝ → ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ residualFlux F fNum h τ u y t)) v =
      periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rLESFlux F h u y t)) v +
        periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rNumFlux F fNum h u y t)) v +
        periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rDivFlux F h u y t)) v +
        periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rTimeFlux F τ u y t)) v := by
  have hsum : sampleCellFaces (N := N) x₀ h (fun y ↦ residualFlux F fNum h τ u y t) =
      fun i ↦ sampleCellFaces x₀ h (fun y ↦ rLESFlux F h u y t) i +
        sampleCellFaces x₀ h (fun y ↦ rNumFlux F fNum h u y t) i +
        sampleCellFaces x₀ h (fun y ↦ rDivFlux F h u y t) i +
        sampleCellFaces x₀ h (fun y ↦ rTimeFlux F τ u y t) i :=
    funext fun i ↦ by
      simp only [sampleCellFaces_apply]; exact residualFlux_eq_sum_four F fNum h τ u _ t
  rw [hsum, periodicDissipationRate_add, periodicDissipationRate_add, periodicDissipationRate_add]
/-- The three spatial residual dissipation rates sum to $D(F(u) - f^h(\bar{u}^h), v)$, independent
of $\tau$. -/
theorem periodicDissipationRate_rSpatialSum_eq (F fNum : (ℝ → ℝ) → (ℝ → ℝ))
    (x₀ h t : ℝ) (u : ℝ → ℝ → ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rLESFlux F h u y t)) v +
        periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rNumFlux F fNum h u y t)) v +
        periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rDivFlux F h u y t)) v =
      periodicDissipationRate h (sampleCellFaces x₀ h
        (fun y ↦ F (fun z ↦ u z t) y - fNum (spatialTopHatFilter h (fun z ↦ u z t)) y)) v := by
  rw [← periodicDissipationRate_add, ← periodicDissipationRate_add]
  exact congrArg (fun r ↦ periodicDissipationRate h r v)
    (funext fun i ↦ by simp only [sampleCellFaces_apply]; exact rSpatialSum_eq F fNum h u _ t)
/-- Decomposition of total residual dissipation into $\tau$-independent spatial dissipation plus
$D(r^\tau_{\mathrm{time}}, v)$. -/
theorem periodicDissipationRate_residualFlux_eq_spatial_add_rTimeFlux
    (F fNum : (ℝ → ℝ) → (ℝ → ℝ)) (x₀ h τ t : ℝ) (u : ℝ → ℝ → ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ residualFlux F fNum h τ u y t)) v =
      periodicDissipationRate h (sampleCellFaces x₀ h
        (fun y ↦ F (fun z ↦ u z t) y - fNum (spatialTopHatFilter h (fun z ↦ u z t)) y)) v +
      periodicDissipationRate h (sampleCellFaces x₀ h (fun y ↦ rTimeFlux F τ u y t)) v := by
  rw [periodicDissipationRate_residualFlux_eq_sum_four, periodicDissipationRate_rSpatialSum_eq]

end FourTermDissipationSplit

section ConvectiveZeroDissipationAndUpwindFit

/-- **Continuum periodic convective zero-dissipation (explicit primitive form)**: if $\Phi' = f$ on
$\mathbb{R}$, $f$ is continuous, and $w \in C^1(\mathbb{R})$ is $L$-periodic, then
$\int_a^{a + L} f(w(x))\,w'(x)\,dx = 0$. -/
theorem integral_flux_mul_deriv_periodic_of_hasDerivAt {f Φ w : ℝ → ℝ} {a L : ℝ}
    (hΦ : ∀ z, HasDerivAt Φ (f z) z) (hf : Continuous f) (hw : ContDiff ℝ 1 w)
    (hper : Function.Periodic w L) : (∫ x in a..(a + L), f (w x) * deriv w x) = 0 := by
  have hw_diff : Differentiable ℝ w := hw.differentiable one_ne_zero
  have hcomp : ∀ x ∈ Set.uIcc a (a + L), HasDerivAt (fun y ↦ Φ (w y)) (f (w x) * deriv w x) x :=
    fun x _ ↦ (hΦ (w x)).comp x (hw_diff x).hasDerivAt
  have hint : IntervalIntegrable (fun x ↦ f (w x) * deriv w x) volume a (a + L) :=
    ((hf.comp hw.continuous).mul (hw.continuous_deriv le_rfl)).intervalIntegrable a (a + L)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint, hper a, sub_self]
/-- **Continuum periodic convective zero-dissipation**: for any continuous scalar flux $f$ and any
$L$-periodic $w \in C^1(\mathbb{R})$, $\int_a^{a + L} f(w(x))\,w'(x)\,dx = 0$. -/
theorem integral_flux_mul_deriv_periodic_eq_zero {f w : ℝ → ℝ} {a L : ℝ}
    (hf : Continuous f) (hw : ContDiff ℝ 1 w) (hper : Function.Periodic w L) :
    (∫ x in a..(a + L), f (w x) * deriv w x) = 0 :=
  integral_flux_mul_deriv_periodic_of_hasDerivAt (Φ := fun z ↦ ∫ u in (0 : ℝ)..z, f u)
    (fun z ↦ intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 z)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt) hf hw hper
/-- Continuum periodic zero convective dissipation specialized to `TauCeti.PDE.burgersFlux`. -/
theorem integral_burgersFlux_mul_deriv_periodic_eq_zero {w : ℝ → ℝ} {a L : ℝ}
    (hw : ContDiff ℝ 1 w) (hper : Function.Periodic w L) :
    (∫ x in a..(a + L), TauCeti.PDE.burgersFlux (w x) * deriv w x) = 0 :=
  integral_flux_mul_deriv_periodic_of_hasDerivAt (Φ := fun z ↦ z ^ 3 / 6)
    (fun z ↦ by
      rw [TauCeti.PDE.burgersFlux_apply]
      exact (((hasDerivAt_pow 3 z).div_const 6).congr_deriv (by ring)))
    (by
      rw [show TauCeti.PDE.burgersFlux = fun z ↦ (1 / 2 : ℝ) * z ^ 2 from
        funext TauCeti.PDE.burgersFlux_apply]; fun_prop) hw hper

/-- Relative to `burgersCentralViscFlux`, the numerical gap
`burgersCentralViscFlux ν h v - burgersUpwindViscFlux ν h v` is anti-dissipative for $h > 0$. -/
theorem periodicDissipationRate_central_sub_upwind_viscFlux_nonpos {N : ℕ} [NeZero N]
    (ν : ℝ) {h : ℝ} (hh : 0 < h) (v : ZMod N → ℝ) :
    periodicDissipationRate h
        (fun i ↦ burgersCentralViscFlux ν h v i - burgersUpwindViscFlux ν h v i) v ≤ 0 := by
  rw [periodicDissipationRate_sub]
  linarith [periodicDissipationRate_burgersCentralViscFlux_le_burgersUpwindViscFlux ν hh v]
/-- Strict anti-dissipation ($< 0$) of the upwind numerical-flux gap on `burgersPulseZMod3` for
$h > 0$, showing that upwind over-dissipation requires the residual to return energy. -/
theorem periodicDissipationRate_central_sub_upwind_viscFlux_zmod3_neg (ν : ℝ) {h : ℝ} (hh : 0 < h) :
    periodicDissipationRate h
        (fun i ↦ burgersCentralViscFlux ν h burgersPulseZMod3 i -
          burgersUpwindViscFlux ν h burgersPulseZMod3 i) burgersPulseZMod3 < 0 := by
  have hdiff : (fun i ↦ burgersCentralViscFlux ν h burgersPulseZMod3 i -
      burgersUpwindViscFlux ν h burgersPulseZMod3 i) =
      fun i ↦ burgersCentralConvFlux burgersPulseZMod3 i -
        burgersUpwindConvFlux burgersPulseZMod3 i := funext fun i ↦ by
    rw [burgersCentralViscFlux_apply, burgersUpwindViscFlux_apply]; ring
  rw [hdiff, periodicDissipationRate_sub, periodicDissipationRate_burgersCentralConvFlux, zero_sub]
  exact neg_lt_zero.mpr (periodicDissipationRate_burgersUpwindConvFlux_zmod3_pos hh)

section SignedSmagorinsky
variable {N : ℕ}

/-- Signed discretization-aware Smagorinsky flux $m^h_{\mathrm{signed}}(c_h, v)_i =
-c_h\,h^2\,|(\partial_x^h v)_i|\,(\partial_x^h v)_i$, allowing $c_h < 0$ for upwind fluxes. -/
def signedSmagorinskyFlux (ch h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -ch * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i
theorem signedSmagorinskyFlux_def (ch h : ℝ) (v : ZMod N → ℝ) : signedSmagorinskyFlux ch h v =
    fun i ↦ -ch * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem signedSmagorinskyFlux_apply (ch h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    signedSmagorinskyFlux ch h v i =
      -ch * h ^ 2 * |periodicFaceGrad h v i| * periodicFaceGrad h v i := rfl
/-- When $c_h = \theta^2 \ge 0$, `signedSmagorinskyFlux` coincides with `periodicSmagorinskyFlux`.
-/
theorem signedSmagorinskyFlux_sq (θ h : ℝ) (v : ZMod N → ℝ) (i : ZMod N) :
    signedSmagorinskyFlux (θ ^ 2) h v i = periodicSmagorinskyFlux θ h v i := rfl

end SignedSmagorinsky

section SignedSmagorinskyMatching
variable {N : ℕ} [NeZero N]

/-- Resolved-scale dissipation rate of `signedSmagorinskyFlux`:
$D(m^h_{\mathrm{signed}}(c_h, v), v) = c_h\,h^2\,\langle |\partial_x^h v|^3 \rangle$. -/
theorem periodicDissipationRate_signedSmagorinsky (ch h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (signedSmagorinskyFlux ch h v) v =
      ch * (h ^ 2 * periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) := by
  rw [periodicDissipationRate_def]
  have hpt : (fun i ↦ signedSmagorinskyFlux ch h v i * periodicFaceGrad h v i) =
      fun i ↦ -(ch * h ^ 2) * |periodicFaceGrad h v i| ^ 3 := funext fun i ↦ by
    rw [signedSmagorinskyFlux_apply]
    have hsq : periodicFaceGrad h v i * periodicFaceGrad h v i = |periodicFaceGrad h v i| ^ 2 := by
      rw [← sq, sq_abs]
    linear_combination -ch * h ^ 2 * |periodicFaceGrad h v i| * hsq
  rw [hpt, periodicGridMean_const_mul]; ring
/-- Exact a-priori dissipation-matched signed Smagorinsky parameter
$c_h = D_{\mathrm{target}} / (h^2\,\langle |\partial_x^h v|^3 \rangle)$. -/
def dissipationMatchedSmagCoeff (targetDissipation h : ℝ) (v : ZMod N → ℝ) : ℝ :=
  targetDissipation / (h ^ 2 * periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3))
theorem dissipationMatchedSmagCoeff_def (targetDissipation h : ℝ) (v : ZMod N → ℝ) :
    dissipationMatchedSmagCoeff targetDissipation h v =
      targetDissipation / (h ^ 2 * periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) := rfl
/-- **Unique signed Smagorinsky dissipation matching**: for $h \neq 0$ and
$\langle |\partial_x^h v|^3 \rangle > 0$, `signedSmagorinskyFlux ch h v` matches `targetDissipation`
if and only if `ch = dissipationMatchedSmagCoeff targetDissipation h v`. -/
theorem periodicDissipationRate_signedSmagorinsky_eq_iff {ch targetDissipation h : ℝ}
    {v : ZMod N → ℝ} (hh : h ≠ 0)
    (hgrad : 0 < periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) :
    periodicDissipationRate h (signedSmagorinskyFlux ch h v) v = targetDissipation ↔
      ch = dissipationMatchedSmagCoeff targetDissipation h v := by
  rw [periodicDissipationRate_signedSmagorinsky, dissipationMatchedSmagCoeff_def,
    eq_div_iff (mul_pos (sq_pos_of_ne_zero hh) hgrad).ne']
/-- Evaluating `signedSmagorinskyFlux` at `dissipationMatchedSmagCoeff` reproduces
`targetDissipation` identically whenever $h \neq 0$ and $\langle |\partial_x^h v|^3 \rangle > 0$. -/
theorem periodicDissipationRate_dissipationMatchedSmagCoeff (targetDissipation : ℝ) {h : ℝ}
    {v : ZMod N → ℝ} (hh : h ≠ 0)
    (hgrad : 0 < periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) :
    periodicDissipationRate h
        (signedSmagorinskyFlux (dissipationMatchedSmagCoeff targetDissipation h v) h v) v =
      targetDissipation :=
  (periodicDissipationRate_signedSmagorinsky_eq_iff hh hgrad).mpr rfl
/-- Under-dissipative regime (central flux): `0 < dissipationMatchedSmagCoeff` iff
`0 < targetDissipation`. -/
theorem dissipationMatchedSmagCoeff_pos_iff {targetDissipation h : ℝ} {v : ZMod N → ℝ}
    (hh : h ≠ 0) (hgrad : 0 < periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) :
    0 < dissipationMatchedSmagCoeff targetDissipation h v ↔ 0 < targetDissipation := by
  rw [dissipationMatchedSmagCoeff_def, lt_div_iff₀ (mul_pos (sq_pos_of_ne_zero hh) hgrad), zero_mul]
/-- Over-dissipative regime (upwind flux): `dissipationMatchedSmagCoeff < 0` iff
`targetDissipation < 0`. -/
theorem dissipationMatchedSmagCoeff_neg_iff {targetDissipation h : ℝ} {v : ZMod N → ℝ}
    (hh : h ≠ 0) (hgrad : 0 < periodicGridMean (fun i ↦ |periodicFaceGrad h v i| ^ 3)) :
    dissipationMatchedSmagCoeff targetDissipation h v < 0 ↔ targetDissipation < 0 := by
  rw [dissipationMatchedSmagCoeff_def, div_lt_iff₀ (mul_pos (sq_pos_of_ne_zero hh) hgrad), zero_mul]
/-- No classical non-negative Smagorinsky closure `periodicSmagorinskyFlux θ h v` ($\theta \in
\mathbb{R}$) can match an anti-dissipative target $D_{\mathrm{target}} < 0$. -/
theorem periodicDissipationRate_smagorinsky_ne_of_neg {targetDissipation : ℝ}
    (hneg : targetDissipation < 0) (θ h : ℝ) (v : ZMod N → ℝ) :
    periodicDissipationRate h (periodicSmagorinskyFlux θ h v) v ≠ targetDissipation :=
  ne_of_gt (lt_of_lt_of_le hneg (periodicDissipationRate_smagorinsky_nonneg θ h v))

end SignedSmagorinskyMatching
end ConvectiveZeroDissipationAndUpwindFit

section OrthogonalResidualProjection
variable {N : ℕ} [NeZero N]

/-- Dissipation-matched constant eddy viscosity
$\nu_{\mathrm{fit}}(r, v) = D(r, v) / \langle (\partial_x^h v)^2 \rangle$ on `ZMod N`. -/
def fittedEddyViscosity (h : ℝ) (r v : ZMod N → ℝ) : ℝ :=
  periodicDissipationRate h r v / periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)
theorem fittedEddyViscosity_def (h : ℝ) (r v : ZMod N → ℝ) : fittedEddyViscosity h r v =
    periodicDissipationRate h r v / periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2) := rfl

/-- Eddy-viscosity ($L^2$-projected dissipative) component
$r^{\mathrm{diss}}_i = -\nu_{\mathrm{fit}}(r, v)\,(\partial_x^h v)_i$ of a face residual `r`. -/
def dissipativeProjFlux (h : ℝ) (r v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  -fittedEddyViscosity h r v * periodicFaceGrad h v i
theorem dissipativeProjFlux_def (h : ℝ) (r v : ZMod N → ℝ) :
    dissipativeProjFlux h r v = fun i ↦ -fittedEddyViscosity h r v * periodicFaceGrad h v i := rfl
@[simp, grind =] theorem dissipativeProjFlux_apply (h : ℝ) (r v : ZMod N → ℝ) (i : ZMod N) :
    dissipativeProjFlux h r v i = -fittedEddyViscosity h r v * periodicFaceGrad h v i := rfl

/-- Non-dissipative orthogonal complement $r^{\mathrm{non\text{-}diss}}_i = r_i -
r^{\mathrm{diss}}_i$ of a periodic face residual flux `r`. -/
def nonDissipativeFlux (h : ℝ) (r v : ZMod N → ℝ) (i : ZMod N) : ℝ :=
  r i - dissipativeProjFlux h r v i
theorem nonDissipativeFlux_def (h : ℝ) (r v : ZMod N → ℝ) :
    nonDissipativeFlux h r v = fun i ↦ r i - dissipativeProjFlux h r v i := rfl
@[simp, grind =] theorem nonDissipativeFlux_apply (h : ℝ) (r v : ZMod N → ℝ) (i : ZMod N) :
    nonDissipativeFlux h r v i = r i - dissipativeProjFlux h r v i := rfl
/-- Exact pointwise decomposition $r_i = r^{\mathrm{diss}}_i + r^{\mathrm{non\text{-}diss}}_i$. -/
theorem eq_dissipativeProjFlux_add_nonDissipativeFlux (h : ℝ) (r v : ZMod N → ℝ) (i : ZMod N) :
    r i = dissipativeProjFlux h r v i + nonDissipativeFlux h r v i := by
  rw [nonDissipativeFlux_apply, add_sub_cancel]
/-- **Exact dissipation matching of `dissipativeProjFlux`**: whenever
$\langle (\partial_x^h v)^2 \rangle > 0$, `dissipativeProjFlux h r v` carries the entire
resolved-scale dissipation rate of `r`. -/
theorem periodicDissipationRate_dissipativeProjFlux {h : ℝ} {r v : ZMod N → ℝ}
    (hgrad : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)) :
    periodicDissipationRate h (dissipativeProjFlux h r v) v = periodicDissipationRate h r v := by
  rw [periodicDissipationRate_def]
  have hpt : (fun i ↦ dissipativeProjFlux h r v i * periodicFaceGrad h v i) =
      fun i ↦ -fittedEddyViscosity h r v * (periodicFaceGrad h v i) ^ 2 := funext fun i ↦ by
    rw [dissipativeProjFlux_apply]; ring
  rw [hpt, periodicGridMean_const_mul, fittedEddyViscosity_def]; field_simp [hgrad.ne']
/-- **Zero resolved-scale dissipation of `nonDissipativeFlux`**: whenever
$\langle (\partial_x^h v)^2 \rangle > 0$, `nonDissipativeFlux h r v` exerts identically zero
dissipation on `v` and is invisible to resolved-scale dissipation matching. -/
theorem periodicDissipationRate_nonDissipativeFlux {h : ℝ} {r v : ZMod N → ℝ}
    (hgrad : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)) :
    periodicDissipationRate h (nonDissipativeFlux h r v) v = 0 := by
  rw [nonDissipativeFlux_def, periodicDissipationRate_sub,
    periodicDissipationRate_dissipativeProjFlux hgrad, sub_self]
/-- Discrete $L^2$-orthogonality $\langle r^{\mathrm{diss}} \cdot r^{\mathrm{non\text{-}diss}}
\rangle = 0$ on `ZMod N`. -/
theorem periodicGridMean_dissipativeProjFlux_mul_nonDissipativeFlux {h : ℝ} {r v : ZMod N → ℝ}
    (hgrad : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)) :
    periodicGridMean (fun i ↦ dissipativeProjFlux h r v i * nonDissipativeFlux h r v i) = 0 := by
  have hpt : (fun i ↦ dissipativeProjFlux h r v i * nonDissipativeFlux h r v i) =
      fun i ↦ (-fittedEddyViscosity h r v) *
        (nonDissipativeFlux h r v i * periodicFaceGrad h v i) := funext fun i ↦ by
    rw [dissipativeProjFlux_apply]; ring
  have hzero := periodicDissipationRate_nonDissipativeFlux (r := r) hgrad
  rw [periodicDissipationRate_def] at hzero
  rw [hpt, periodicGridMean_const_mul, neg_eq_zero.mp hzero, mul_zero]
/-- **Pythagorean $L^2$ norm decomposition**: whenever $\langle (\partial_x^h v)^2 \rangle > 0$,
$\langle r^2 \rangle = \langle (r^{\mathrm{diss}})^2 \rangle +
\langle (r^{\mathrm{non\text{-}diss}})^2 \rangle$. -/
theorem periodicGridMean_sq_eq_dissipativeProjFlux_add_nonDissipativeFlux {h : ℝ}
    {r v : ZMod N → ℝ} (hgrad : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)) :
    periodicGridMean (fun i ↦ (r i) ^ 2) =
      periodicGridMean (fun i ↦ (dissipativeProjFlux h r v i) ^ 2) +
        periodicGridMean (fun i ↦ (nonDissipativeFlux h r v i) ^ 2) := by
  have hexp : (fun i ↦ (r i) ^ 2) =
      fun i ↦ (dissipativeProjFlux h r v i) ^ 2 + (nonDissipativeFlux h r v i) ^ 2 +
        2 * (dissipativeProjFlux h r v i * nonDissipativeFlux h r v i) := funext fun i ↦ by
    conv_lhs => rw [eq_dissipativeProjFlux_add_nonDissipativeFlux h r v i]
    ring
  rw [hexp, periodicGridMean_add, periodicGridMean_add, periodicGridMean_const_mul,
    periodicGridMean_dissipativeProjFlux_mul_nonDissipativeFlux hgrad, mul_zero, add_zero]
/-- **Irreducible $L^2$ approximation floor for constant-viscosity closures**: for every constant
eddy viscosity $\nu \in \mathbb{R}$, $\langle (r + \nu\,\partial_x^h v)^2 \rangle \ge
\langle (r^{\mathrm{non\text{-}diss}})^2 \rangle$. -/
theorem periodicGridMean_nonDissipativeFlux_sq_le_eddyViscosity_error {h : ℝ} {r v : ZMod N → ℝ}
    (hgrad : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad h v i) ^ 2)) (ν : ℝ) :
    periodicGridMean (fun i ↦ (nonDissipativeFlux h r v i) ^ 2) ≤
      periodicGridMean (fun i ↦ (r i - (-ν * periodicFaceGrad h v i)) ^ 2) := by
  set d := fun i ↦ (ν - fittedEddyViscosity h r v) * periodicFaceGrad h v i
  have horth : periodicGridMean (fun i ↦ nonDissipativeFlux h r v i * d i) = 0 := by
    have hpt : (fun i ↦ nonDissipativeFlux h r v i * d i) =
        fun i ↦ (ν - fittedEddyViscosity h r v) *
          (nonDissipativeFlux h r v i * periodicFaceGrad h v i) := funext fun _ ↦ by dsimp [d]; ring
    have hz := periodicDissipationRate_nonDissipativeFlux (r := r) hgrad
    rw [periodicDissipationRate_def] at hz
    rw [hpt, periodicGridMean_const_mul, neg_eq_zero.mp hz, mul_zero]
  have hexp : (fun i ↦ (r i - (-ν * periodicFaceGrad h v i)) ^ 2) =
      fun i ↦ (nonDissipativeFlux h r v i) ^ 2 + (d i) ^ 2 +
        2 * (nonDissipativeFlux h r v i * d i) := funext fun i ↦ by
    conv_lhs => rw [eq_dissipativeProjFlux_add_nonDissipativeFlux h r v i]
    rw [dissipativeProjFlux_apply]; dsimp [d]; ring
  rw [hexp, periodicGridMean_add, periodicGridMean_add, periodicGridMean_const_mul, horth,
    mul_zero, add_zero]
  linarith [periodicGridMean_nonneg fun i ↦ sq_nonneg (d i)]

/-- **Concrete `ZMod 3` non-dissipative residual witness**: on `ZMod 3` with $h = 1$,
`r := burgersCentralConvFlux burgersPulseZMod3` and `v := burgersPulseZMod3` satisfy
$\langle (\partial_x^1 v)^2 \rangle > 0$, $r \neq 0$, $\partial_x^1 r \neq 0$,
$D(r, v) = 0$, $r^{\mathrm{diss}} = 0$, and $r^{\mathrm{non\text{-}diss}} = r \neq 0$. -/
theorem nonDissipativeFlux_zmod3_witness :
    let v : ZMod 3 → ℝ := burgersPulseZMod3
    let r : ZMod 3 → ℝ := burgersCentralConvFlux v
    0 < periodicGridMean (fun i ↦ (periodicFaceGrad 1 v i) ^ 2) ∧
      r ≠ 0 ∧ (∃ i : ZMod 3, periodicFluxDiv 1 r i ≠ 0) ∧
      periodicDissipationRate 1 r v = 0 ∧
      dissipativeProjFlux 1 r v = 0 ∧ nonDissipativeFlux 1 r v = r := by
  intro v r
  have h10 : ((1 : ZMod 3) = 0) ↔ False := by decide
  have h20 : ((2 : ZMod 3) = 0) ↔ False := by decide
  have hgrad0 : periodicFaceGrad 1 v 0 ≠ 0 := by
    dsimp only [v]; simp only [periodicFaceGrad_apply, burgersPulseZMod3_apply, zero_add, h10,
      ite_false, ite_true]; norm_num
  have hgrad_pos : 0 < periodicGridMean (fun i ↦ (periodicFaceGrad 1 v i) ^ 2) :=
    periodicGridMean_pos_of_nonneg (fun i ↦ sq_nonneg _) ⟨0, sq_pos_of_ne_zero hgrad0⟩
  have hr_ne : r ≠ 0 := by
    intro hzero; have h0 : r 0 = 0 := congr_fun hzero 0; dsimp only [r, v] at h0
    simp only [burgersCentralConvFlux_apply, burgersPulseZMod3_apply, zero_add, h10, ite_false,
      ite_true] at h0; norm_num at h0
  have hdiv_ne : ∃ i : ZMod 3, periodicFluxDiv 1 r i ≠ 0 := ⟨1, by
    dsimp only [r, v]; simp only [periodicFluxDiv_apply, burgersCentralConvFlux_apply,
      burgersPulseZMod3_apply, sub_self, show (1 : ZMod 3) + 1 = 2 from rfl, zero_add, ite_true,
      h10, h20, ite_false]; norm_num⟩
  have hdiss_zero : periodicDissipationRate 1 r v = 0 :=
    periodicDissipationRate_burgersCentralConvFlux 1 v
  have hproj_zero : dissipativeProjFlux 1 r v = 0 := funext fun i ↦ by
    rw [dissipativeProjFlux_apply, fittedEddyViscosity_def, hdiss_zero, zero_div, neg_zero,
      zero_mul, Pi.zero_apply]
  have hnondiss_eq : nonDissipativeFlux 1 r v = r := funext fun i ↦ by
    rw [nonDissipativeFlux_apply, congr_fun hproj_zero i, Pi.zero_apply, sub_zero]
  exact ⟨hgrad_pos, hr_ne, hdiv_ne, hdiss_zero, hproj_zero, hnondiss_eq⟩

end OrthogonalResidualProjection

/-! ### 3. Master Joint Space–Time LES Synthesis and Non-Vacuity Benchmarks -/

section MasterSpaceTimeLESBenchmarks

private lemma sin_three_point_not_const (α : ℝ) :
    ¬ (Real.sin (α + 2 * Real.pi / 3) = Real.sin α ∧
        Real.sin (α + 4 * Real.pi / 3) = Real.sin α) := by
  rintro ⟨h1, h2⟩
  have hsin1 : Real.sin (α + 2 * Real.pi / 3) =
      -(1 / 2) * Real.sin α + (Real.sqrt 3 / 2) * Real.cos α := by
    rw [show α + 2 * Real.pi / 3 = (α - Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hsin2 : Real.sin (α + 4 * Real.pi / 3) =
      -(1 / 2) * Real.sin α - (Real.sqrt 3 / 2) * Real.cos α := by
    rw [show α + 4 * Real.pi / 3 = (α + Real.pi / 3) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  have hsin0 : Real.sin α = 0 := by linarith
  have hcos0 : Real.cos α = 0 :=
    (mul_eq_zero.mp (by linarith : Real.sqrt 3 * Real.cos α = 0)).resolve_left
      (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq := Real.sin_sq_add_cos_sq α; rw [hsin0, hcos0] at hsq; norm_num at hsq

/-- For every pre-breaking time $t_0 \in [0, 1)$ and every grid origin $x_0 \in \mathbb{R}$,
sampling `TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t₀` on `ZMod 3` at spacing
$h = 2\pi / 3$ yields a strictly non-constant periodic coarse profile. -/
theorem sampleCellCenters_burgersClassicalSol_sin_add_two_zmod3_nonconst (x₀ : ℝ) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (ht1 : t₀ < 1) :
    ∃ i : ZMod 3,
      sampleCellCenters x₀ (2 * Real.pi / 3)
          (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t₀) (i + 1) ≠
        sampleCellCenters x₀ (2 * Real.pi / 3)
          (TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t₀) i := by
  set w := TauCeti.PDE.burgersClassicalSol (fun θ ↦ Real.sin θ + 2) t₀
  set h : ℝ := 2 * Real.pi / 3; set v : ZMod 3 → ℝ := sampleCellCenters x₀ h w
  by_contra hconst; push Not at hconst
  have hv10 : v 1 = v 0 := by simpa using hconst 0
  have hv21 : v 2 = v 1 := by simpa [show (1 : ZMod 3) + 1 = 2 from rfl] using hconst 1
  have hbij := TauCeti.PDE.bijective_charMap_sin_add_const 2 ht0 ht1
  have himp0 := TauCeti.PDE.burgersClassicalSol_implicit hbij.2 x₀
  have himp1 := TauCeti.PDE.burgersClassicalSol_implicit hbij.2 (x₀ + 2 * Real.pi / 3)
  have himp2 := TauCeti.PDE.burgersClassicalSol_implicit hbij.2 (x₀ + 4 * Real.pi / 3)
  have hv0_eq : v 0 = w x₀ := by simp [v, sampleCellCenters_apply]
  have hv1_eq : v 1 = w (x₀ + 2 * Real.pi / 3) := by
    simp only [v, h, sampleCellCenters_apply, ZMod.val_one, Nat.cast_one, one_mul]
  have hv2_eq : v 2 = w (x₀ + 4 * Real.pi / 3) := by
    have hval2 : (2 : ZMod 3).val = 2 := rfl
    simp only [v, h, sampleCellCenters_apply, hval2, Nat.cast_ofNat]; exact congrArg w (by ring)
  have hw1 : w (x₀ + 2 * Real.pi / 3) = w x₀ := by linarith
  have hw2 : w (x₀ + 4 * Real.pi / 3) = w x₀ := by linarith
  change w x₀ = Real.sin (x₀ - t₀ * w x₀) + 2 at himp0
  change w (x₀ + 2 * Real.pi / 3) =
    Real.sin (x₀ + 2 * Real.pi / 3 - t₀ * w (x₀ + 2 * Real.pi / 3)) + 2 at himp1
  change w (x₀ + 4 * Real.pi / 3) =
    Real.sin (x₀ + 4 * Real.pi / 3 - t₀ * w (x₀ + 4 * Real.pi / 3)) + 2 at himp2
  rw [hw1, show x₀ + 2 * Real.pi / 3 - t₀ * w x₀ = (x₀ - t₀ * w x₀) + 2 * Real.pi / 3 by ring]
    at himp1
  rw [hw2, show x₀ + 4 * Real.pi / 3 - t₀ * w x₀ = (x₀ - t₀ * w x₀) + 4 * Real.pi / 3 by ring]
    at himp2
  exact sin_three_point_not_const (x₀ - t₀ * w x₀) ⟨by linarith, by linarith⟩

/-- **Master continuum-to-discrete viscous Burgers space–time LES synthesis**: for Wood's smooth
positive-viscosity Burgers solution $u = \mathrm{woodBurgersSol}(2, 5 \times 10^{-4})$ with coarse
grid width $h = 2\pi / 300 > 0$, observation time $t_0 = 1/10 > 0$, any time step $\tau > 0$, and
any numerical flux operator `fNum`, simultaneously verifies classical viscous Burgers satisfaction,
non-constancy at $t_0$, both exact spatial and space–time filtered laws, the four-term residual
decomposition, and zero-error multi-step forward-Euler rollout reproduction of
$\bar{u}^h(x_i, t_0 + n \tau)$ for all $n \in \mathbb{N}$ and $i \in \mathbb{Z}$. -/
theorem joint_viscousBurgers_spaceTimeLES_witness {τ : ℝ} (hτ : 0 < τ)
    (fNum : (ℝ → ℝ) → (ℝ → ℝ)) :
    let ν : ℝ := 5 / 10000; let h : ℝ := 2 * Real.pi / 300; let t₀ : ℝ := 1 / 10
    let u : ℝ → ℝ → ℝ := TauCeti.PDE.woodBurgersSol 2 ν
    let faceFluxSeq : ℕ → ℤ → ℝ := fun m j ↦ stepAwareNumFlux fNum
      (fun _ y ↦ residualFlux (viscousBurgersFluxOp ν) fNum h τ u y (t₀ + (m : ℝ) * τ))
      (spatialTopHatFilter h (fun y ↦ u y (t₀ + (m : ℝ) * τ))) (FiniteVolume.cellRightEdge h j)
    let v₀ : ℤ → ℝ := fun j ↦ spatialTopHatFilter h (fun y ↦ u y t₀) (FiniteVolume.cellCenter h j)
    0 < h ∧
      (TauCeti.PDE.IsClassicalViscousBurgersOn ν u Set.univ (Set.Ici 0) ∧
        ∃ x₁ x₂ : ℝ, u x₁ t₀ ≠ u x₂ t₀) ∧
      (∀ x : ℝ, deriv (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t₀ +
        centralDiffOp h (viscousBurgersFluxOp ν (fun y ↦ u y t₀)) x = 0) ∧
      (∀ x : ℝ, forwardTimeDiffOp τ (fun s ↦ spatialTopHatFilter h (fun y ↦ u y s) x) t₀ +
        centralDiffOp h (fun y ↦ temporalTopHatFilter τ
          (fun s ↦ viscousBurgersFluxOp ν (fun z ↦ u z s) y) t₀) x = 0) ∧
      (∀ x t : ℝ, residualFlux (viscousBurgersFluxOp ν) fNum h τ u x t =
        rLESFlux (viscousBurgersFluxOp ν) h u x t + rNumFlux (viscousBurgersFluxOp ν) fNum h u x t +
          rDivFlux (viscousBurgersFluxOp ν) h u x t + rTimeFlux (viscousBurgersFluxOp ν) τ u x t) ∧
      ∀ (n : ℕ) (i : ℤ), forwardEulerFVRollout h τ faceFluxSeq v₀ n i =
        spatialTopHatFilter h (fun y ↦ u y (t₀ + (n : ℝ) * τ)) (FiniteVolume.cellCenter h i) := by
  intro ν h t₀ u faceFluxSeq v₀
  have hh_pos : 0 < h := div_pos (mul_pos two_pos Real.pi_pos) (by norm_num)
  have ht₀_pos : 0 < t₀ := by norm_num
  have hsol_Ici : TauCeti.PDE.IsClassicalViscousBurgersOn ν u Set.univ (Set.Ici 0) :=
    TauCeti.PDE.isClassicalViscousBurgersOn_woodBurgersSol one_lt_two (by norm_num) Subset.rfl
  have hnonconst : ∃ x₁ x₂ : ℝ, u x₁ t₀ ≠ u x₂ t₀ := by
    by_contra hEq; push Not at hEq
    exact woodBurgersSol_experiment_nonconst ht₀_pos ⟨u 0 t₀, fun x ↦ hEq x 0⟩
  refine ⟨hh_pos, ⟨hsol_Ici, hnonconst⟩,
    fun x ↦ spatialFiltered_viscousBurgers_woodBurgersSol_eq_zero h x ht₀_pos,
    fun x ↦ spaceTimeFiltered_viscousBurgers_woodBurgersSol_eq_zero h x ht₀_pos
      (by linarith [ht₀_pos, hτ]),
    fun x t ↦ residualFlux_eq_sum_four (viscousBurgersFluxOp ν) fNum h τ u x t, fun n i ↦ ?_⟩
  have hI_sub : Set.uIcc t₀ (t₀ + (n : ℝ) * τ) ⊆ Set.Ioi 0 := by
    rw [Set.uIcc_of_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hτ.le))]
    exact fun s hs ↦ lt_of_lt_of_le ht₀_pos hs.1
  have hc2 : ContDiffOn ℝ 2 (Function.uncurry u) (Set.univ ×ˢ Set.Ioi 0) :=
    (contDiffOn_uncurry_woodBurgersSol one_lt_two (by norm_num)).of_le (by simp)
  exact forwardEulerFVRollout_stepAware_residualFlux_viscousBurgers
    (hsol_Ici.mono_time Set.Ioi_subset_Ici_self) isOpen_univ isOpen_Ioi (Set.subset_univ _)
    hI_sub hc2 hτ.ne' rfl (fun _ _ _ ↦ rfl) le_rfl

/-- **Master periodic inviscid Burgers and Lax–Wendroff dissipation synthesis**: for
$u(x, t) = \mathrm{burgersClassicalSol}(\sin\theta + 2, t, x)$, $f = \mathrm{burgersFlux}$,
$t_0 = 1/2 \in (0, 1)$, and grid width $h = 2\pi / 3 > 0$ on `ZMod 3`, simultaneously verifies
$2\pi$-periodicity, non-constancy, classical PDE satisfaction on $[0, 1) \times \mathbb{R}$, both
$O(\tau^2)$ Lax–Wendroff expansions with strictly positive pointwise viscosity, and strictly
positive discrete Smagorinsky and Lax–Wendroff dissipation rates on `sampleCellCenters x₀ h w`. -/
theorem joint_periodicInviscidBurgers_laxWendroff_witness (x₀ : ℝ) {θh θτ τ : ℝ}
    (hθh : θh ≠ 0) (hθτ : 0 < θτ) (hτ : 0 < τ) :
    let u₀ : ℝ → ℝ := fun θ ↦ Real.sin θ + 2; let f : ℝ → ℝ := TauCeti.PDE.burgersFlux
    let t₀ : ℝ := 1 / 2; let h : ℝ := 2 * Real.pi / 3
    let w : ℝ → ℝ := TauCeti.PDE.burgersClassicalSol u₀ t₀
    let v : ZMod 3 → ℝ := sampleCellCenters x₀ h w
    (Function.Periodic w (2 * Real.pi) ∧ (∃ x₁ x₂ : ℝ, w x₁ ≠ w x₂) ∧
        TauCeti.PDE.IsClassicalConservationSolution f (Set.Ico 0 1) Set.univ
          (fun q ↦ TauCeti.PDE.burgersClassicalSol u₀ q.1 q.2)) ∧
      (∀ x : ℝ,
        ((fun r ↦ rTimeFlux (fun g y ↦ f (g y)) r
            (fun y s ↦ TauCeti.PDE.burgersClassicalSol u₀ s y) x t₀ -
          (r / 2) * deriv (fun s ↦ f (TauCeti.PDE.burgersClassicalSol u₀ s x)) t₀)
          =O[𝓝[>] 0] (fun r ↦ r ^ 2)) ∧
        ((fun r ↦ rTimeFlux (fun g y ↦ f (g y)) r
            (fun y s ↦ TauCeti.PDE.burgersClassicalSol u₀ s y) x t₀ -
          (-(r / 2) * (deriv f (w x)) ^ 2 * deriv w x))
          =O[𝓝[>] 0] (fun r ↦ r ^ 2)) ∧
        0 < laxWendroffViscosity f τ (w x)) ∧
      (∃ i : ZMod 3, v (i + 1) ≠ v i) ∧
      0 < periodicDissipationRate h (periodicSmagorinskyFlux θh h v) v ∧
      0 < periodicDissipationRate h (periodicLaxWendroffFlux f θτ h τ (periodicFaceAvg v) v) v := by
  intro u₀ f t₀ h w v
  have ht0 : 0 ≤ t₀ := by norm_num
  have ht1 : t₀ < 1 := by norm_num
  have ht_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, ht1⟩
  have hh_pos : 0 < h := div_pos (mul_pos two_pos Real.pi_pos) (by norm_num)
  have hper : Function.Periodic w (2 * Real.pi) :=
    TauCeti.PDE.burgersClassicalSol_sin_add_const_periodic 2 ht0 ht1
  obtain ⟨i₀, hi₀⟩ := sampleCellCenters_burgersClassicalSol_sin_add_two_zmod3_nonconst x₀ ht0 ht1
  have hw_nonconst : ∃ x₁ x₂ : ℝ, w x₁ ≠ w x₂ :=
    ⟨x₀ + (((i₀ + 1).val : ℕ) : ℝ) * h, x₀ + (i₀.val : ℝ) * h, hi₀⟩
  have hsmag_pos : 0 < periodicDissipationRate h (periodicSmagorinskyFlux θh h v) v :=
    periodicDissipationRate_smagorinsky_pos hθh hh_pos.ne' ⟨i₀, hi₀⟩
  have hfp_ne : deriv f (periodicFaceAvg v i₀) ≠ 0 := by
    rw [TauCeti.PDE.deriv_burgersFlux, periodicFaceAvg_apply]
    have hge1 : 1 ≤ v i₀ := by
      dsimp only [v, w, u₀, sampleCellCenters_apply]
      exact burgersClassicalSol_sin_add_two_ge_one t₀ _
    have hge2 : 1 ≤ v (i₀ + 1) := by
      dsimp only [v, w, u₀, sampleCellCenters_apply]
      exact burgersClassicalSol_sin_add_two_ge_one t₀ _
    linarith
  have hlw_pos : 0 < periodicDissipationRate h
      (periodicLaxWendroffFlux f θτ h τ (periodicFaceAvg v) v) v :=
    periodicDissipationRate_laxWendroff_pos hθτ hτ hh_pos.ne' ⟨i₀, hfp_ne, hi₀⟩
  exact ⟨⟨hper, hw_nonconst,
      TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol_sin_add_const 2⟩,
    fun x ↦ ⟨rTimeFlux_burgersClassicalSol_sin_add_two_sub_half_tau_deriv_isBigO x ht_Ioo,
      rTimeFlux_burgersClassicalSol_sin_add_two_laxWendroff_isBigO x ht_Ioo,
      laxWendroffViscosity_burgersClassicalSol_sin_add_two_pos x t₀ hτ⟩,
    ⟨i₀, hi₀⟩, hsmag_pos, hlw_pos⟩

/-- **Master multi-scale discrete $13\,500 \to 300$ Burgers experiment synthesis**: for $N = 300$
coarse cells aggregating $K = 45$ fine cells each ($K N = 13\,500$), fine widths $\Delta x > 0$,
$\Delta t > 0$, and step multipliers $M \in \{25, 50, 100, 200, 400\}$ (or any $M > 0$), verifies
coarse/fine center coincidence at $45 I + 22$, non-degenerate $300$-periodic coarse-graining, and
zero-error coarse forward-Euler reproduction of `discreteSpatialBoxFilter 45` of the fine DNS. -/
theorem joint_discreteExperiment_13500_to_300_witness (x₀ : ℝ) {dx dt : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (fineFluxSeq : ℕ → ℤ → ℝ) (u₀ : ℤ → ℝ) :
    ((45 : ℕ) * 300 = 13500 ∧
      ∀ I : ℤ, coarseCellMidpoint x₀ dx 45 I = fineCellCenter x₀ dx (45 * I + 22)) ∧
    ((∃ w₀ : ℤ → ℝ, Function.Periodic w₀ 13500 ∧
        discreteSpatialBoxFilter 45 w₀ 0 ≠ discreteSpatialBoxFilter 45 w₀ 1) ∧
      ((∀ k : ℕ, Function.Periodic (fineFluxSeq k) 13500) → Function.Periodic u₀ 13500 →
        ∀ k : ℕ, Function.Periodic
          (discreteSpatialBoxFilter 45 (fineFVRollout dx dt fineFluxSeq u₀ k)) 300)) ∧
    (∀ {M : ℕ}, 0 < M → ∀ (n : ℕ) (I : ℤ),
      fineFVRollout (45 * dx) ((M : ℝ) * dt) (recordedCoarseTargetFlux 45 M fineFluxSeq)
          (discreteSpatialBoxFilter 45 u₀) n I =
        discreteSpatialBoxFilter 45 (fineFVRollout dx dt fineFluxSeq u₀ (n * M)) I) ∧
    ∀ M ∈ ({25, 50, 100, 200, 400} : Finset ℕ), ∀ (n : ℕ) (I : ℤ),
      fineFVRollout (45 * dx) ((M : ℝ) * dt) (recordedCoarseTargetFlux 45 M fineFluxSeq)
          (discreteSpatialBoxFilter 45 u₀) n I =
        discreteSpatialBoxFilter 45 (fineFVRollout dx dt fineFluxSeq u₀ (n * M)) I := by
  have hw₀ : ∃ w₀ : ℤ → ℝ, Function.Periodic w₀ 13500 ∧
      discreteSpatialBoxFilter 45 w₀ 0 ≠ discreteSpatialBoxFilter 45 w₀ 1 := by
    let w₀ : ℤ → ℝ := fun j ↦ if j % 13500 < 45 then 1 else 0
    refine ⟨w₀, fun j ↦ by simp [w₀, Int.add_emod_right], ?_⟩
    have h0 : discreteSpatialBoxFilter 45 w₀ 0 = 1 := by
      rw [discreteSpatialBoxFilter_apply]
      have hc : ∀ r ∈ Finset.range 45, w₀ ((45 : ℕ) * (0 : ℤ) + (r : ℤ)) = 1 := fun r hr ↦ by
        dsimp only [w₀]; have hr_lt : (r : ℤ) < 45 := by exact_mod_cast Finset.mem_range.mp hr
        rw [mul_zero, zero_add, Int.emod_eq_of_lt (Nat.cast_nonneg r) (by omega)]
        simp only [hr_lt, ite_true]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
    have h1 : discreteSpatialBoxFilter 45 w₀ 1 = 0 := by
      rw [discreteSpatialBoxFilter_apply]
      have hsum : (∑ r ∈ Finset.range 45, w₀ ((45 : ℕ) * (1 : ℤ) + (r : ℤ))) = 0 :=
        Finset.sum_eq_zero fun r hr ↦ by
          dsimp only [w₀]; have hr_lt : (r : ℤ) < 45 := by exact_mod_cast Finset.mem_range.mp hr
          have hr_nn : (0 : ℤ) ≤ r := Nat.cast_nonneg r
          rw [mul_one, Int.emod_eq_of_lt (by omega) (by omega)]
          split_ifs with hlt
          · omega
          · rfl
      rw [hsum, mul_zero]
    rw [h0, h1]; exact one_ne_zero
  have hper_pres : (∀ k : ℕ, Function.Periodic (fineFluxSeq k) 13500) →
      Function.Periodic u₀ 13500 →
      ∀ k : ℕ, Function.Periodic
        (discreteSpatialBoxFilter 45 (fineFVRollout dx dt fineFluxSeq u₀ k)) 300 :=
    fun hFlux hu₀ k ↦ discreteSpatialBoxFilter_periodic (K := 45) (N := 300)
      (by simpa using fineFVRollout_periodic hFlux hu₀ k)
  have hexact : ∀ {M : ℕ}, 0 < M → ∀ (n : ℕ) (I : ℤ),
      fineFVRollout (45 * dx) ((M : ℝ) * dt) (recordedCoarseTargetFlux 45 M fineFluxSeq)
          (discreteSpatialBoxFilter 45 u₀) n I =
        discreteSpatialBoxFilter 45 (fineFVRollout dx dt fineFluxSeq u₀ (n * M)) I := by
    intro M hM n I
    simpa using coarseFVRollout_recordedTargetFlux_eq_filtered_fineDNS (K := 45) (M := M)
      (by norm_num) hM hdx.ne' hdt.ne' fineFluxSeq u₀ n I
  refine ⟨⟨by norm_num, coarseCellMidpoint_fortyFive_eq_fineCellCenter x₀ dx⟩, ⟨hw₀, hper_pres⟩,
    hexact, fun M hM n I ↦ hexact ?_ n I⟩
  fin_cases hM <;> norm_num

end MasterSpaceTimeLESBenchmarks

end Papers.arxiv_2606_17759
