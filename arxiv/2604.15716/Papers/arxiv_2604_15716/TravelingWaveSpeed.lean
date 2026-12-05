module

/- Source paper attribution (adapted work):
   Adapted from: Chathranee Jayathilaka and Mark B. Flegg,
   "Mathematical modeling of biochemical signal propagation in many-stage enzymatic pathways",
   arXiv:2604.15716 (v1), https://arxiv.org/abs/2604.15716v1.
   Copyright (c) 2026 Chathranee Jayathilaka, Mark B. Flegg; licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (CC BY 4.0 Section 5). Modifications: AI-generated Lean 4 formalization adapted from
   the preprint; no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2604_15716.HeterogeneousRescaling
public import Papers.arxiv_2604_15716.PathwayModel

import PaperLib.Analysis.ODE.NonlinearComparison

/-!
# Traveling-Wave Propagation Speed and Cross-Section Bridges in Enzymatic Pathways

Traveling-wave ansatz reduction on doubly-infinite lattices, bistable wave-regime criteria,
least-squares velocity and shape-residual identities, leading-edge linear stability and pushed-wave
dissipativity at the resting state `x = -1`, activation–inhibition wave-speed conjugacy, linear
wave-speed scaling in the catalytic timescale `α`, bias monotonicity of activation cascades, and a
joint heterogeneous bistable cascade benchmark for Jayathilaka and Flegg, *Mathematical modeling of
biochemical signal propagation in many-stage enzymatic pathways* (`arXiv:2604.15716v1`,
Section 2.4 and cross-section bridges to Sections 2.1–2.2 and Section 3).

## Main declarations

- Traveling-wave ansatz and bistability: `IsInfiniteCascadeSolution`,
  `IsTravelingWaveProfile`, `isTravelingWaveProfile_iff_deriv`,
  `isTravelingWaveProfile_iff_hasDerivAt_div`, `IsActivationWaveProfile`,
  `IsInhibitoryWaveProfile`, `isInfiniteCascadeSolution_of_travelingWave_eq`,
  `isInfiniteCascadeSolution_travelingWave_iff`,
  `IsTravelingWaveProfile.isInfiniteCascadeSolution`,
  `isTravelingWaveProfile_sub_const_iff`, `isActivationWaveProfile_sub_const_iff`,
  `isInhibitoryWaveProfile_sub_const_iff`,
  `bistable_uniform_equilibria_iff`, `pos_speed_of_antitone_isActivationWaveProfile`,
  `not_isActivationWaveProfile_neg_one_of_pos`.
- Least-squares velocity and shape objectives: `rescaledVelocityObjective_eq_zero_iff`,
  `velocityObjective_eq_zero_iff`, `uniformProfileInterp_eq_affine_on_Icc`,
  `velocityObjective_travelingWave_nat_shift_eq_zero`,
  `globalShapeResidual_travelingWave_nat_shift_eq_zero`,
  `rescaledVelocityObjective_temporal_scaling`, `velocityObjective_temporal_scaling`.
- Leading-edge linear stability at `x = -1`: `leadingEdgeUpstreamDeriv`,
  `leadingEdgeStateDeriv`, `hasDerivAt_pathwayEdgeRate_upstream_neg_one`,
  `hasDerivAt_pathwayEdgeRate_state_neg_one`, `abs_leadingEdgeUpstreamDeriv_add_stateDeriv`,
  `abs_leadingEdgeUpstreamDeriv_add_stateDeriv_eq_deriv_uniform`,
  `abs_leadingEdgeUpstreamDeriv_add_stateDeriv_neg_iff`, `leadingEdgeDecayRate`,
  `leadingEdgeDecayRate_pos_iff`, `IsLinearizedLeadingEdgeSolution`,
  `abs_le_exp_of_isLinearizedLeadingEdgeSolution`,
  `tendsto_zero_of_isLinearizedLeadingEdgeSolution`.
- Activation–inhibition symmetry, linear `α`-scaling, and Section 3 bridges:
  `isInfiniteCascadeSolution_neg_iff`, `isTravelingWaveProfile_neg_iff`,
  `isInhibitoryWaveProfile_iff_neg_activation`,
  `isActivationWaveProfile_neg_bias_iff_neg_inhibitory`,
  `exists_isInhibitoryWaveProfile_iff_exists_isActivationWaveProfile`,
  `pos_speed_of_monotone_isInhibitoryWaveProfile`, `not_isInhibitoryWaveProfile_one_of_pos`,
  `activation_inhibition_cascade_conjugacy`, `isTravelingWaveProfile_mul_alpha_iff`,
  `isActivationWaveProfile_mul_alpha_iff`, `isInhibitoryWaveProfile_mul_alpha_iff`,
  `isActivationWaveProfile_alpha_mul_speed_iff`, `meanNormalizedSpeed_alpha_scaling`,
  `rescaledCoord_alpha_scaling`, `cascade_alpha_rescaling_bridge`.
- Bias monotonicity and joint heterogeneous benchmark: `activation_cascade_le_of_bias_le`,
  `activation_cascade_threshold_of_bias_le`, `activation_cascade_hittingTime_le_of_bias_le`,
  `exists_heterogeneous_bistable_cascade_benchmark`.

## Source correspondence

- Section 2.4 (`\label{sec:wavespeed}`, `Main_v1.tex` lines 299–313):
  `IsInfiniteCascadeSolution`, `IsTravelingWaveProfile`, `IsActivationWaveProfile`,
  `IsInhibitoryWaveProfile`, `isInfiniteCascadeSolution_travelingWave_iff`,
  `isActivationWaveProfile_sub_const_iff`, `bistable_uniform_equilibria_iff`,
  `pos_speed_of_antitone_isActivationWaveProfile`,
  `not_isActivationWaveProfile_neg_one_of_pos`.
- Section 2.4, Eq. `\label{eq:cj}` (`Main_v1.tex` lines 314–323) and Section 3,
  Eq. `\label{eq:shape_res}` (lines 393–399): `velocityObjective_eq_zero_iff`,
  `rescaledVelocityObjective_eq_zero_iff`, `uniformProfileInterp_eq_affine_on_Icc`,
  `velocityObjective_travelingWave_nat_shift_eq_zero`,
  `globalShapeResidual_travelingWave_nat_shift_eq_zero`,
  `velocityObjective_temporal_scaling`, `rescaledVelocityObjective_temporal_scaling`.
- Section 2.4 (`Main_v1.tex` line 348): `leadingEdgeUpstreamDeriv`, `leadingEdgeStateDeriv`,
  `hasDerivAt_pathwayEdgeRate_upstream_neg_one`, `hasDerivAt_pathwayEdgeRate_state_neg_one`,
  `abs_leadingEdgeUpstreamDeriv_add_stateDeriv_neg_iff`, `IsLinearizedLeadingEdgeSolution`,
  `abs_le_exp_of_isLinearizedLeadingEdgeSolution`,
  `tendsto_zero_of_isLinearizedLeadingEdgeSolution`, `activation_cascade_le_of_bias_le`,
  `activation_cascade_hittingTime_le_of_bias_le`.
- Section 2.4 (`Main_v1.tex` line 350): `isTravelingWaveProfile_neg_iff`,
  `isInhibitoryWaveProfile_iff_neg_activation`,
  `exists_isInhibitoryWaveProfile_iff_exists_isActivationWaveProfile`,
  `pos_speed_of_monotone_isInhibitoryWaveProfile`, `not_isInhibitoryWaveProfile_one_of_pos`,
  `activation_inhibition_cascade_conjugacy`.
- Section 2.4 (`Main_v1.tex` line 354) and Section 3 (`\label{eq:rescaling}`, lines 357–415):
  `isTravelingWaveProfile_mul_alpha_iff`, `isActivationWaveProfile_alpha_mul_speed_iff`,
  `meanNormalizedSpeed_alpha_scaling`, `rescaledCoord_alpha_scaling`,
  `cascade_alpha_rescaling_bridge`, `exists_heterogeneous_bistable_cascade_benchmark`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2604_15716

private lemma hasDerivAt_neg_real {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ -f s) (-f') t :=
  ((hf.const_mul (-1)).congr_of_eventuallyEq (.of_forall fun _ ↦ by ring)).congr_deriv (by ring)

private lemma nonpos_of_antitone_hasDerivAt {W : ℝ → ℝ} {d ζ : ℝ} (hanti : Antitone W)
    (hd : HasDerivAt W d ζ) : d ≤ 0 := by
  refine le_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE ζ)) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : ζ < y)
  rw [slope_def_field]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hanti hy.le)) (sub_pos.mpr hy).le

/-! ### 1. Infinite-Lattice Traveling-Wave Ansatz and Bistability Criterion -/

/-- A spacetime trajectory `x : ℝ → ℤ → ℝ` solves the uniform doubly-infinite enzymatic pathway
cascade with kinetic parameters `(α, β, φ)` if every lattice site `i : ℤ` satisfies
`(d/dt)(x_i(t)) = pathwayEdgeRate α β φ (x_{i-1}(t)) (x_i(t))` for all `t : ℝ`. -/
def IsInfiniteCascadeSolution (α β φ : ℝ) (x : ℝ → ℤ → ℝ) : Prop :=
  ∀ t : ℝ, ∀ i : ℤ, HasDerivAt (fun s ↦ x s i) (pathwayEdgeRate α β φ (x t (i - 1)) (x t i)) t

/-- Explicit definition of `ODE.IsInfiniteCascadeSolution`. -/
theorem isInfiniteCascadeSolution_def (α β φ : ℝ) (x : ℝ → ℤ → ℝ) :
    IsInfiniteCascadeSolution α β φ x = (∀ t : ℝ, ∀ i : ℤ,
      HasDerivAt (fun s ↦ x s i) (pathwayEdgeRate α β φ (x t (i - 1)) (x t i)) t) := by rfl

@[simp, grind =]
theorem isInfiniteCascadeSolution_iff {α β φ : ℝ} {x : ℝ → ℤ → ℝ} :
    IsInfiniteCascadeSolution α β φ x ↔ ∀ t : ℝ, ∀ i : ℤ,
      HasDerivAt (fun s ↦ x s i) (pathwayEdgeRate α β φ (x t (i - 1)) (x t i)) t := by rfl

/-- A profile `W : ℝ → ℝ` is a traveling-wave profile of propagation speed `c` for the uniform
pathway with parameters `(α, β, φ)` if `W` takes values in `[-1, 1]` and admits a derivative `W'`
satisfying `-c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)` at every wave coordinate `ζ`. -/
def IsTravelingWaveProfile (α β φ c : ℝ) (W : ℝ → ℝ) : Prop :=
  (∀ ζ : ℝ, W ζ ∈ Icc (-1) 1) ∧
    ∃ W' : ℝ → ℝ, (∀ ζ : ℝ, HasDerivAt W (W' ζ) ζ) ∧
      ∀ ζ : ℝ, -c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)

/-- Explicit definition of `ODE.IsTravelingWaveProfile`. -/
theorem isTravelingWaveProfile_def (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsTravelingWaveProfile α β φ c W = ((∀ ζ : ℝ, W ζ ∈ Icc (-1) 1) ∧
      ∃ W' : ℝ → ℝ, (∀ ζ : ℝ, HasDerivAt W (W' ζ) ζ) ∧
        ∀ ζ : ℝ, -c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)) := by rfl

@[simp, grind =]
theorem isTravelingWaveProfile_iff {α β φ c : ℝ} {W : ℝ → ℝ} :
    IsTravelingWaveProfile α β φ c W ↔ (∀ ζ : ℝ, W ζ ∈ Icc (-1) 1) ∧
      ∃ W' : ℝ → ℝ, (∀ ζ : ℝ, HasDerivAt W (W' ζ) ζ) ∧
        ∀ ζ : ℝ, -c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ) := by rfl

/-- Every traveling-wave profile is continuous on `ℝ`. -/
theorem IsTravelingWaveProfile.continuous {α β φ c : ℝ} {W : ℝ → ℝ}
    (hW : IsTravelingWaveProfile α β φ c W) : Continuous W := by
  obtain ⟨_, W', hW', _⟩ := hW
  exact continuous_iff_continuousAt.mpr fun ζ ↦ (hW' ζ).continuousAt

/-- Characterization of `ODE.IsTravelingWaveProfile` via `Differentiable ℝ W` and `deriv W`. -/
theorem isTravelingWaveProfile_iff_deriv (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsTravelingWaveProfile α β φ c W ↔
      (∀ ζ : ℝ, W ζ ∈ Icc (-1) 1) ∧ Differentiable ℝ W ∧
        ∀ ζ : ℝ, -c * deriv W ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ) := by
  refine ⟨?_, fun ⟨hmem, hdiff, heq⟩ ↦ ⟨hmem, deriv W, fun ζ ↦ (hdiff ζ).hasDerivAt, heq⟩⟩
  rintro ⟨hmem, W', hW', heq⟩
  exact ⟨hmem, fun ζ ↦ (hW' ζ).differentiableAt, fun ζ ↦ by rw [(hW' ζ).deriv, heq ζ]⟩

/-- For nonzero wave speed `c ≠ 0`, `ODE.IsTravelingWaveProfile` is equivalent to the explicit
delay-differential form `HasDerivAt W (-pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ) / c) ζ`. -/
theorem isTravelingWaveProfile_iff_hasDerivAt_div {c : ℝ} (hc : c ≠ 0) (α β φ : ℝ) (W : ℝ → ℝ) :
    IsTravelingWaveProfile α β φ c W ↔
      (∀ ζ : ℝ, W ζ ∈ Icc (-1) 1) ∧
        ∀ ζ : ℝ, HasDerivAt W (-pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ) / c) ζ := by
  constructor
  · rintro ⟨hmem, W', hW', heq⟩
    exact ⟨hmem, fun ζ ↦ (hW' ζ).congr_deriv (by rw [eq_div_iff hc]; linarith [heq ζ])⟩
  · exact fun ⟨hmem, hderiv⟩ ↦ ⟨hmem, _, hderiv, fun ζ ↦ by field_simp [hc]⟩

/-- An activation traveling-wave profile connects the active wake `W(-∞) = 1` (`ζ → -∞`) to the
resting inactive state `W(+∞) = -1` (`ζ → +∞`). -/
def IsActivationWaveProfile (α β φ c : ℝ) (W : ℝ → ℝ) : Prop :=
  IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 (-1))

/-- Explicit definition of `ODE.IsActivationWaveProfile`. -/
theorem isActivationWaveProfile_def (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsActivationWaveProfile α β φ c W =
      (IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 (-1))) := by
  rfl

@[simp, grind =]
theorem isActivationWaveProfile_iff {α β φ c : ℝ} {W : ℝ → ℝ} :
    IsActivationWaveProfile α β φ c W ↔
      IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 1) ∧ Tendsto W atTop (𝓝 (-1)) := by rfl

/-- An inhibitory traveling-wave profile connects the inhibited wake `W(-∞) = -1` (`ζ → -∞`) to
the resting active state `W(+∞) = 1` (`ζ → +∞`). -/
def IsInhibitoryWaveProfile (α β φ c : ℝ) (W : ℝ → ℝ) : Prop :=
  IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1)

/-- Explicit definition of `ODE.IsInhibitoryWaveProfile`. -/
theorem isInhibitoryWaveProfile_def (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsInhibitoryWaveProfile α β φ c W =
      (IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1)) := by
  rfl

@[simp, grind =]
theorem isInhibitoryWaveProfile_iff {α β φ c : ℝ} {W : ℝ → ℝ} :
    IsInhibitoryWaveProfile α β φ c W ↔
      IsTravelingWaveProfile α β φ c W ∧ Tendsto W atBot (𝓝 (-1)) ∧ Tendsto W atTop (𝓝 1) := by rfl

/-- Forward traveling-wave ansatz reduction (for every `c : ℝ`): if `W` has derivative `W'`
satisfying `-c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)`, then `x(t, i) = W(i - c * t)`
solves `ODE.IsInfiniteCascadeSolution`. -/
theorem isInfiniteCascadeSolution_of_travelingWave_eq {α β φ c : ℝ} {W W' : ℝ → ℝ}
    (hW' : ∀ ζ : ℝ, HasDerivAt W (W' ζ) ζ)
    (heq : ∀ ζ : ℝ, -c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)) :
    IsInfiniteCascadeSolution α β φ (fun t (i : ℤ) ↦ W ((i : ℝ) - c * t)) := by
  intro t i
  have hlin : HasDerivAt (fun s : ℝ ↦ (i : ℝ) - c * s) (-c) t :=
    ((hasDerivAt_const t (i : ℝ)).sub ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
  have hshift : (((i - 1 : ℤ) : ℝ) - c * t) = ((i : ℝ) - c * t) - 1 := by push_cast; ring
  refine ((hW' ((i : ℝ) - c * t)).comp t hlin).congr_deriv ?_
  dsimp only; rw [hshift, ← heq ((i : ℝ) - c * t)]; ring

/-- **Exact traveling-wave ansatz equivalence for nonzero wave speed `c ≠ 0`**: given `W` with
derivative `W'`, `x(t, i) = W(i - c * t)` solves `ODE.IsInfiniteCascadeSolution` if and only if
`-c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ)` holds for every `ζ : ℝ`. -/
theorem isInfiniteCascadeSolution_travelingWave_iff {α β φ c : ℝ} (hc : c ≠ 0) {W W' : ℝ → ℝ}
    (hW' : ∀ ζ : ℝ, HasDerivAt W (W' ζ) ζ) :
    IsInfiniteCascadeSolution α β φ (fun t (i : ℤ) ↦ W ((i : ℝ) - c * t)) ↔
      ∀ ζ : ℝ, -c * W' ζ = pathwayEdgeRate α β φ (W (ζ - 1)) (W ζ) := by
  refine ⟨fun hsol ζ ↦ ?_, isInfiniteCascadeSolution_of_travelingWave_eq hW'⟩
  let t₀ : ℝ := -ζ / c
  have ht₀ : ((0 : ℤ) : ℝ) - c * t₀ = ζ := by dsimp [t₀]; field_simp [hc]; ring
  have hprev : (((0 : ℤ) - 1 : ℤ) : ℝ) - c * t₀ = ζ - 1 := by
    dsimp [t₀]; push_cast; field_simp [hc]; ring
  have hlin : HasDerivAt (fun s : ℝ ↦ ((0 : ℤ) : ℝ) - c * s) (-c) t₀ :=
    ((hasDerivAt_const t₀ ((0 : ℤ) : ℝ)).sub ((hasDerivAt_id t₀).const_mul c)).congr_deriv (by ring)
  have hd₁ : HasDerivAt (fun s : ℝ ↦ W (((0 : ℤ) : ℝ) - c * s)) (-c * W' ζ) t₀ := by
    have hcomp := (hW' (((0 : ℤ) : ℝ) - c * t₀)).comp t₀ hlin
    rw [ht₀] at hcomp; exact hcomp.congr_deriv (by ring)
  have hd₂ := hsol t₀ 0
  dsimp only at hd₂; rw [ht₀, hprev] at hd₂
  exact hd₁.unique hd₂

/-- Every `ODE.IsTravelingWaveProfile` induces an exact `ODE.IsInfiniteCascadeSolution` via
`x(t, i) = W(i - c * t)` taking values in `[-1, 1]`. -/
theorem IsTravelingWaveProfile.isInfiniteCascadeSolution {α β φ c : ℝ} {W : ℝ → ℝ}
    (hW : IsTravelingWaveProfile α β φ c W) :
    (∀ t : ℝ, ∀ i : ℤ, W ((i : ℝ) - c * t) ∈ Icc (-1) 1) ∧
      IsInfiniteCascadeSolution α β φ (fun t (i : ℤ) ↦ W ((i : ℝ) - c * t)) := by
  obtain ⟨hmem, W', hW', heq⟩ := hW
  exact ⟨fun _ _ ↦ hmem _, isInfiniteCascadeSolution_of_travelingWave_eq hW' heq⟩

private lemma isTravelingWaveProfile_shift {α β φ c : ℝ} {W : ℝ → ℝ} (ζ₀ : ℝ)
    (hW : IsTravelingWaveProfile α β φ c W) :
    IsTravelingWaveProfile α β φ c (fun ζ ↦ W (ζ - ζ₀)) := by
  obtain ⟨hmem, W', hW', heq⟩ := hW
  refine ⟨fun ζ ↦ hmem (ζ - ζ₀), fun ζ ↦ W' (ζ - ζ₀), fun ζ ↦ ?_, fun ζ ↦ ?_⟩
  · have hsub : HasDerivAt (fun z : ℝ ↦ z - ζ₀) 1 ζ :=
      ((hasDerivAt_id ζ).sub_const ζ₀).congr_deriv (by ring)
    exact ((hW' (ζ - ζ₀)).comp ζ hsub).congr_deriv (mul_one _)
  · dsimp only; rw [show ζ - 1 - ζ₀ = (ζ - ζ₀) - 1 by ring, heq (ζ - ζ₀)]

/-- Spatial translation invariance of `ODE.IsTravelingWaveProfile`. -/
theorem isTravelingWaveProfile_sub_const_iff (α β φ c : ℝ) (W : ℝ → ℝ) (ζ₀ : ℝ) :
    IsTravelingWaveProfile α β φ c (fun ζ ↦ W (ζ - ζ₀)) ↔ IsTravelingWaveProfile α β φ c W := by
  refine ⟨fun h ↦ ?_, isTravelingWaveProfile_shift ζ₀⟩
  simpa [sub_neg_eq_add, sub_add_cancel] using isTravelingWaveProfile_shift (-ζ₀) h

private lemma tendsto_sub_const_atBot_iff {W : ℝ → ℝ} (ζ₀ a : ℝ) :
    Tendsto (fun ζ ↦ W (ζ - ζ₀)) atBot (𝓝 a) ↔ Tendsto W atBot (𝓝 a) := by
  have hs : ∀ d : ℝ, Tendsto (fun ζ : ℝ ↦ ζ - d) atBot atBot := fun d ↦
    tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + d, fun _ hζ ↦ by linarith⟩
  exact ⟨fun h ↦ by simpa [Function.comp_def, sub_neg_eq_add] using h.comp (hs (-ζ₀)),
    fun h ↦ h.comp (hs ζ₀)⟩

private lemma tendsto_sub_const_atTop_iff {W : ℝ → ℝ} (ζ₀ a : ℝ) :
    Tendsto (fun ζ ↦ W (ζ - ζ₀)) atTop (𝓝 a) ↔ Tendsto W atTop (𝓝 a) := by
  have hs : ∀ d : ℝ, Tendsto (fun ζ : ℝ ↦ ζ - d) atTop atTop := fun d ↦
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + d, fun _ hζ ↦ by linarith⟩
  exact ⟨fun h ↦ by simpa [Function.comp_def, sub_neg_eq_add] using h.comp (hs (-ζ₀)),
    fun h ↦ h.comp (hs ζ₀)⟩

/-- Spatial translation invariance of `ODE.IsActivationWaveProfile`. -/
theorem isActivationWaveProfile_sub_const_iff (α β φ c : ℝ) (W : ℝ → ℝ) (ζ₀ : ℝ) :
    IsActivationWaveProfile α β φ c (fun ζ ↦ W (ζ - ζ₀)) ↔ IsActivationWaveProfile α β φ c W := by
  rw [isActivationWaveProfile_iff, isActivationWaveProfile_iff,
    isTravelingWaveProfile_sub_const_iff, tendsto_sub_const_atBot_iff, tendsto_sub_const_atTop_iff]

/-- Spatial translation invariance of `ODE.IsInhibitoryWaveProfile`. -/
theorem isInhibitoryWaveProfile_sub_const_iff (α β φ c : ℝ) (W : ℝ → ℝ) (ζ₀ : ℝ) :
    IsInhibitoryWaveProfile α β φ c (fun ζ ↦ W (ζ - ζ₀)) ↔ IsInhibitoryWaveProfile α β φ c W := by
  rw [isInhibitoryWaveProfile_iff, isInhibitoryWaveProfile_iff,
    isTravelingWaveProfile_sub_const_iff, tendsto_sub_const_atBot_iff, tendsto_sub_const_atTop_iff]

/-- **Bistable uniform steady-state criterion (Region 2 characterization)**: for `0 < α` and
`1 < β`, the inactive (`x = -1`) and active (`x = 1`) uniform steady states are simultaneously
linearly stable if and only if `-pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β`. -/
theorem bistable_uniform_equilibria_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) :
    deriv (uniformPathwayRate α β φ) (-1) < 0 ∧ deriv (uniformPathwayRate α β φ) 1 < 0 ↔
      -pathwayCriticalBias β < φ ∧ φ < pathwayCriticalBias β := by
  rw [deriv_uniformPathwayRate_neg_one_neg_iff hα hβ, deriv_uniformPathwayRate_one_neg_iff hα hβ,
    and_comm]

/-- **Strict forward propagation of monotone activation waves above the lower bifurcation
threshold**: for `0 < α`, `1 < β`, `φ ∈ [-1, 1]`, and `-pathwayCriticalBias β < φ` (including all
of Region 2), every antitone activation wave profile `W` propagates downstream with strictly
positive speed `0 < c` (ruling out stationary `c = 0` and receding `c < 0` fronts). -/
theorem pos_speed_of_antitone_isActivationWaveProfile {α β φ c : ℝ} {W : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : φ ∈ Icc (-1) 1) (hφ_low : -pathwayCriticalBias β < φ)
    (hanti : Antitone W) (hact : IsActivationWaveProfile α β φ c W) : 0 < c := by
  obtain ⟨hW, hbot, htop⟩ := hact
  have hcont : Continuous W := hW.continuous
  obtain ⟨hmem, W', hW', heq⟩ := hW
  have hξ_lt : pathwaySeparatrix β φ < 1 := by
    have hB : 0 < 2 * β - 1 := by linarith
    have hneg : -(1 / (2 * β - 1)) = (-1) / (2 * β - 1) := by ring
    rw [pathwayCriticalBias_def, hneg, div_lt_iff₀ hB] at hφ_low
    rw [pathwaySeparatrix_def]; linarith
  let m : ℝ := (max (-1) (pathwaySeparatrix β φ) + 1) / 2
  have hmax_lt : max (-1) (pathwaySeparatrix β φ) < 1 := max_lt (by norm_num) hξ_lt
  have hm_mem : m ∈ Ioo (-1) 1 :=
    ⟨by dsimp [m]; linarith [le_max_left (-1) (pathwaySeparatrix β φ)], by dsimp [m]; linarith⟩
  have hξ_lt_m : pathwaySeparatrix β φ < m := by
    dsimp [m]; linarith [le_max_right (-1) (pathwaySeparatrix β φ)]
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually (Ioi_mem_nhds hm_mem.2))
  obtain ⟨B, hB_top⟩ := eventually_atTop.mp (htop.eventually (Iio_mem_nhds hm_mem.1))
  have hab : min A B ≤ max A B := (min_le_left A B).trans (le_max_left A B)
  obtain ⟨ζ₀, _, hWζ₀⟩ := intermediate_value_Icc' hab hcont.continuousOn
    ⟨(hB_top _ (le_max_right A B)).le, (hA _ (min_le_left A B)).le⟩
  have hrate_pos : 0 < uniformPathwayRate α β φ (W ζ₀) :=
    hWζ₀.symm ▸ (uniformPathwayRate_pos_iff_of_mem_Ioo hα hβ hm_mem).mpr hξ_lt_m
  have hedge_pos : 0 < -c * W' ζ₀ := by
    rw [heq ζ₀]
    refine hrate_pos.trans_le ?_
    rw [← pathwayEdgeRate_self_eq_uniformPathwayRate_of_mem_Icc hβ (hmem ζ₀)]
    exact monotone_pathwayEdgeRate_upstream hα.le hβ hφ (hmem ζ₀) (hanti (by linarith))
  have hd_nonpos : W' ζ₀ ≤ 0 := nonpos_of_antitone_hasDerivAt hanti (hW' ζ₀)
  by_contra hc_not_pos
  linarith [mul_nonpos_of_nonneg_of_nonpos (neg_nonneg.mpr (le_of_not_gt hc_not_pos)) hd_nonpos]

/-- **Non-existence of positive-speed activation waves at extreme negative bias `φ = -1`**: when
`0 ≤ α`, `1 < β`, and `0 < c`, no activation wave profile exists because the edge rate is
everywhere nonpositive on `[-1, 1] × [-1, 1]`. -/
theorem not_isActivationWaveProfile_neg_one_of_pos {α β c : ℝ} {W : ℝ → ℝ}
    (hα : 0 ≤ α) (hβ : 1 < β) (hc : 0 < c) : ¬ IsActivationWaveProfile α β (-1) c W := by
  rintro ⟨⟨hmem, W', hW', heq⟩, hbot, htop⟩
  have hmono : Monotone W := by
    refine monotone_of_deriv_nonneg (fun ζ ↦ (hW' ζ).differentiableAt) fun ζ ↦ ?_
    rw [(hW' ζ).deriv]
    have hrate_nonpos : pathwayEdgeRate α β (-1) (W (ζ - 1)) (W ζ) ≤ 0 := by
      rw [pathwayEdgeRate_def]
      have hd2 : 0 < 2 * β - (1 - W ζ) := pathway_denom_sub_pos hβ (hmem ζ)
      have hβ0 : 0 ≤ β := (zero_lt_one.trans hβ).le
      have hu : 0 ≤ 1 - W (ζ - 1) := sub_nonneg.mpr (hmem (ζ - 1)).2
      have hx : 0 ≤ 1 + W ζ := by linarith [(hmem ζ).1]
      have hterm : 0 ≤ (1 - (-1 : ℝ)) / 4 * (1 - W (ζ - 1)) *
          (α * β * (1 + W ζ) / (2 * β - (1 - W ζ))) := by positivity
      have hz : (1 + (-1 : ℝ)) / 4 * (1 + W (ζ - 1)) *
          (α * β * (1 - W ζ) / (2 * β - (1 + W ζ))) = 0 := by ring
      linarith
    nlinarith [(heq ζ).trans_le hrate_nonpos]
  obtain ⟨A, hA⟩ := eventually_atBot.mp (hbot.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  obtain ⟨B, hB_top⟩ := eventually_atTop.mp
    (htop.eventually (Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  linarith [hA (min A B) (min_le_left A B), hB_top (max A B) (le_max_right A B),
    hmono ((min_le_left A B).trans (le_max_left A B))]

/-! ### 2. Connection to Least-Squares Velocity and Shape Objectives -/

/-- Exact vanishing criterion for `ODE.rescaledVelocityObjective` on a spatial grid `s`. -/
theorem rescaledVelocityObjective_eq_zero_iff {N : ℕ} (s : Fin (N + 1) → ℝ) (x₀ : ℝ)
    (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    rescaledVelocityObjective s x₀ xCurr xNext δt v = 0 ↔ ∀ i : Fin N,
      xNext i = gridProfileInterp s (pathwayFullProfile x₀ xCurr) (s i.succ - v * δt) := by
  rw [rescaledVelocityObjective_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by rw [h i, sub_self, sq, zero_mul]⟩

/-- Exact vanishing criterion for `ODE.velocityObjective` on the uniform integer grid. -/
theorem velocityObjective_eq_zero_iff {N : ℕ} (x₀ : ℝ) (xCurr xNext : Fin N → ℝ) (δt v : ℝ) :
    velocityObjective x₀ xCurr xNext δt v = 0 ↔
      ∀ i : Fin N, xNext i = uniformProfileInterp x₀ xCurr ((i.succ : ℝ) - v * δt) := by
  rw [velocityObjective_eq_rescaledVelocityObjective_uniformGrid,
    rescaledVelocityObjective_eq_zero_iff]
  simp only [uniformProfileInterp_def, uniformGrid_apply]

/-- Sub-node exactness of `ODE.uniformProfileInterp` on affine ramps `W z = a + slope * z` across
every real coordinate `z ∈ [0, N]`. -/
theorem uniformProfileInterp_eq_affine_on_Icc {N : ℕ} (a slope : ℝ) {z : ℝ}
    (hz : z ∈ Icc 0 (N : ℝ)) :
    uniformProfileInterp a (fun i : Fin N ↦ a + slope * (i.succ : ℝ)) z = a + slope * z := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [le_antisymm (by simpa using hz.2) hz.1, uniformProfileInterp_zero, mul_zero, add_zero]
  · rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · rw [uniformProfileInterp_of_natCast_le _ _ le_rfl]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      rw [show (Fin.last (m + 1) : Fin (m + 2)) = (Fin.last m).succ from rfl,
        pathwayFullProfile_succ]
      simp [Fin.last]
    · let k : Fin N := ⟨⌊z⌋₊, (Nat.floor_lt hz.1).mpr hlt⟩
      have hk_cell : z ∈ Icc (uniformGrid N k.castSucc) (uniformGrid N k.succ) := by
        rw [uniformGrid_apply, uniformGrid_apply, Fin.val_castSucc, Fin.val_succ, Nat.cast_add,
          Nat.cast_one]
        exact ⟨Nat.floor_le hz.1, (Nat.lt_floor_add_one z).le⟩
      rw [uniformProfileInterp_def,
        gridProfileInterp_on_cell (strictMono_uniformGrid N) _ k hk_cell]
      have hy_cast : pathwayFullProfile a (fun i : Fin N ↦ a + slope * (i.succ : ℝ)) k.castSucc =
          a + slope * (k.castSucc : ℝ) := by
        refine Fin.cases ?_ (fun _ ↦ ?_) k.castSucc
        · simp
        · rw [pathwayFullProfile_succ]
      have hy_succ : pathwayFullProfile a (fun i : Fin N ↦ a + slope * (i.succ : ℝ)) k.succ =
          a + slope * (k.succ : ℝ) := pathwayFullProfile_succ _ _ k
      have hk_succ : (k.succ : ℝ) = (k.castSucc : ℝ) + 1 := by
        rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      have hstep : uniformGrid N k.succ - uniformGrid N k.castSucc = 1 := by
        rw [uniformGrid_apply, uniformGrid_apply, hk_succ]; ring
      rw [hy_cast, hy_succ, hstep, uniformGrid_apply, hk_succ, div_one]; ring

/-- Exact zero-objective tracking for integer-step traveling-wave shifts: if `x(t)_i = W(i+1 - c t)`
with upstream wake plateau `W ζ = x₀` for `ζ ≤ -c * t` and `c * δt = (m : ℝ)` (`m : ℕ`), then
`velocityObjective` vanishes identically at the true wave speed `v = c`. -/
theorem velocityObjective_travelingWave_nat_shift_eq_zero {N : ℕ} (W : ℝ → ℝ) (x₀ c t δt : ℝ)
    (m : ℕ) (hm : c * δt = (m : ℝ)) (hwake : ∀ ζ ≤ -c * t, W ζ = x₀) :
    velocityObjective x₀ (fun i : Fin N ↦ W ((i.succ : ℝ) - c * t))
      (fun i : Fin N ↦ W ((i.succ : ℝ) - c * (t + δt))) δt c = 0 := by
  rw [velocityObjective_eq_zero_iff]; intro i; rw [hm]
  rcases le_or_gt m (i : ℕ) with hle | hgt
  · let k : Fin N := ⟨(i : ℕ) - m, by omega⟩
    have hcoord : (i.succ : ℝ) - (m : ℝ) = (k.succ : ℝ) := by
      have hnat : (k.succ : ℕ) + m = (i.succ : ℕ) := by dsimp [k]; omega
      linarith [show ((k.succ : ℕ) : ℝ) + (m : ℝ) = (i.succ : ℝ) by exact_mod_cast hnat]
    rw [hcoord, uniformProfileInterp_succ]; congr 1; rw [← hcoord, ← hm]; ring
  · have hnonpos : (i.succ : ℝ) - (m : ℝ) ≤ 0 := by
      linarith [show (i.succ : ℝ) ≤ (m : ℝ) by exact_mod_cast (hgt : (i.succ : ℕ) ≤ m)]
    rw [uniformProfileInterp_of_nonpos _ _ hnonpos]
    exact hwake _ (by linarith [show (i.succ : ℝ) - c * (t + δt) =
      ((i.succ : ℝ) - (m : ℝ)) - c * t by rw [← hm]; ring])

/-- Under the hypotheses of `ODE.velocityObjective_travelingWave_nat_shift_eq_zero`, the uniform
`globalShapeResidual` between consecutive snapshots `t` and `t + δt` vanishes (`0 < N`). -/
theorem globalShapeResidual_travelingWave_nat_shift_eq_zero {N : ℕ} (hN : 0 < N) (W : ℝ → ℝ)
    (x₀ c t δt : ℝ) (m : ℕ) (hm : c * δt = (m : ℝ)) (hwake : ∀ ζ ≤ -c * t, W ζ = x₀) :
    globalShapeResidual x₀ (fun i : Fin N ↦ W ((i.succ : ℝ) - c * t))
      (fun i : Fin N ↦ W ((i.succ : ℝ) - c * (t + δt))) = 0 := by
  rw [globalShapeResidual_eq_zero_iff hN]
  exact ⟨c * δt, (velocityObjective_eq_zero_iff x₀ _ _ δt c).mp
    (velocityObjective_travelingWave_nat_shift_eq_zero W x₀ c t δt m hm hwake)⟩

/-- Temporal rescaling covariance of `ODE.rescaledVelocityObjective` for `κ ≠ 0`: evaluating the
objective on `y s = x (κ * s)` with step `δt / κ` at speed `κ * v` recovers the objective at step
`δt` and speed `v`. -/
theorem rescaledVelocityObjective_temporal_scaling {N : ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    (s : Fin (N + 1) → ℝ) (x₀ : ℝ) (x : ℝ → Fin N → ℝ) (t δt v : ℝ) :
    rescaledVelocityObjective s x₀ (x (κ * t)) (x (κ * (t + δt / κ))) (δt / κ) (κ * v) =
      rescaledVelocityObjective s x₀ (x (κ * t)) (x (κ * t + δt)) δt v := by
  have ht : κ * (t + δt / κ) = κ * t + δt := by rw [mul_add, mul_div_cancel₀ δt hκ]
  have hv : (κ * v) * (δt / κ) = v * δt := by field_simp [hκ]
  rw [rescaledVelocityObjective_def, rescaledVelocityObjective_def, ht, hv]

/-- Temporal rescaling covariance of `ODE.velocityObjective` for `κ ≠ 0`. -/
theorem velocityObjective_temporal_scaling {N : ℕ} {κ : ℝ} (hκ : κ ≠ 0) (x₀ : ℝ)
    (x : ℝ → Fin N → ℝ) (t δt v : ℝ) :
    velocityObjective x₀ (x (κ * t)) (x (κ * (t + δt / κ))) (δt / κ) (κ * v) =
      velocityObjective x₀ (x (κ * t)) (x (κ * t + δt)) δt v := by
  rw [velocityObjective_eq_rescaledVelocityObjective_uniformGrid,
    velocityObjective_eq_rescaledVelocityObjective_uniformGrid]
  exact rescaledVelocityObjective_temporal_scaling hκ (uniformGrid N) x₀ x t δt v

/-! ### 3. Leading-Edge Linear Stability and Pushed-Wave Dissipativity at `x = -1` -/

/-- Upstream partial derivative `∂_u f(-1, -1) = α * (1 + φ) / 4` of `ODE.pathwayEdgeRate` at the
resting inactive steady state `(u, x) = (-1, -1)`. -/
def leadingEdgeUpstreamDeriv (α φ : ℝ) : ℝ := α * (1 + φ) / 4

/-- Explicit formula for `ODE.leadingEdgeUpstreamDeriv`. -/
theorem leadingEdgeUpstreamDeriv_def (α φ : ℝ) :
    leadingEdgeUpstreamDeriv α φ = α * (1 + φ) / 4 := by rfl

/-- Nonnegativity of `ODE.leadingEdgeUpstreamDeriv` for `0 ≤ α` and `-1 ≤ φ`. -/
theorem leadingEdgeUpstreamDeriv_nonneg {α φ : ℝ} (hα : 0 ≤ α) (hφ : -1 ≤ φ) :
    0 ≤ leadingEdgeUpstreamDeriv α φ := by
  rw [leadingEdgeUpstreamDeriv_def]; have : 0 ≤ 1 + φ := by linarith
  positivity

/-- Local downstream restoration derivative `∂_x f(-1, -1) = -α * β * (1 - φ) / (4 * (β - 1))` of
`ODE.pathwayEdgeRate` at the resting inactive steady state `(u, x) = (-1, -1)`. -/
def leadingEdgeStateDeriv (α β φ : ℝ) : ℝ := -α * β * (1 - φ) / (4 * (β - 1))

/-- Explicit formula for `ODE.leadingEdgeStateDeriv`. -/
theorem leadingEdgeStateDeriv_def (α β φ : ℝ) :
    leadingEdgeStateDeriv α β φ = -α * β * (1 - φ) / (4 * (β - 1)) := by rfl

/-- Strict negativity of the local restoration rate `ODE.leadingEdgeStateDeriv` for `0 < α`,
`1 < β`, and `φ < 1`. -/
theorem leadingEdgeStateDeriv_neg {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) (hφ : φ < 1) :
    leadingEdgeStateDeriv α β φ < 0 := by
  rw [leadingEdgeStateDeriv_def]
  have hd : 0 < 4 * (β - 1) := by linarith
  have hnum : 0 < α * β * (1 - φ) := mul_pos (mul_pos hα (zero_lt_one.trans hβ)) (sub_pos.mpr hφ)
  rw [div_lt_iff₀ hd, zero_mul]; linarith

/-- Exact upstream partial derivative of `ODE.pathwayEdgeRate` at `(u, x) = (-1, -1)` (`1 < β`). -/
theorem hasDerivAt_pathwayEdgeRate_upstream_neg_one {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    HasDerivAt (fun u ↦ pathwayEdgeRate α β φ u (-1)) (leadingEdgeUpstreamDeriv α φ) (-1) := by
  have hβ_ne : β ≠ 0 := (zero_lt_one.trans hβ).ne'
  refine (hasDerivAt_pathwayEdgeRate_upstream α β φ (-1) (-1)).congr_deriv ?_
  rw [leadingEdgeUpstreamDeriv_def]; field_simp [hβ_ne]; ring

/-- Exact downstream state partial derivative of `ODE.pathwayEdgeRate` at `(u, x) = (-1, -1)`
(`1 < β`). -/
theorem hasDerivAt_pathwayEdgeRate_state_neg_one {β : ℝ} (hβ : 1 < β) (α φ : ℝ) :
    HasDerivAt (fun x ↦ pathwayEdgeRate α β φ (-1) x) (leadingEdgeStateDeriv α β φ) (-1) := by
  have hx : |(-1 : ℝ)| < 2 * β - 1 :=
    abs_lt_two_mul_sub_one_of_mem_Icc hβ ⟨le_rfl, by norm_num⟩
  have hβ1_ne : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  have hd_ne : 2 * β - (1 - (-1 : ℝ)) ≠ 0 := by linarith
  refine (hasDerivAt_pathwayEdgeRate_state hx (α := α) (φ := φ) (u := -1)).congr_deriv ?_
  rw [leadingEdgeStateDeriv_def]; field_simp [hβ1_ne, hd_ne]; ring

/-- Exact `ℓ^∞` logarithmic norm of the leading-edge Jacobian at `x = -1`: for `0 ≤ α`, `1 < β`,
and `-1 ≤ φ`, `|∂_u f(-1, -1)| + ∂_x f(-1, -1) = α * (φ * (2 * β - 1) - 1) / (4 * (β - 1))`. -/
theorem abs_leadingEdgeUpstreamDeriv_add_stateDeriv {α β φ : ℝ} (hα : 0 ≤ α) (hβ : 1 < β)
    (hφ : -1 ≤ φ) :
    |leadingEdgeUpstreamDeriv α φ| + leadingEdgeStateDeriv α β φ =
      α * (φ * (2 * β - 1) - 1) / (4 * (β - 1)) := by
  have hβ1 : β - 1 ≠ 0 := (sub_pos.mpr hβ).ne'
  rw [abs_of_nonneg (leadingEdgeUpstreamDeriv_nonneg hα hφ), leadingEdgeUpstreamDeriv_def,
    leadingEdgeStateDeriv_def]
  field_simp [hβ1]; ring

/-- The leading-edge `ℓ^∞` logarithmic norm coincides with `deriv (uniformPathwayRate α β φ) (-1)`
for `0 ≤ α`, `1 < β`, and `-1 ≤ φ`. -/
theorem abs_leadingEdgeUpstreamDeriv_add_stateDeriv_eq_deriv_uniform {α β φ : ℝ}
    (hα : 0 ≤ α) (hβ : 1 < β) (hφ : -1 ≤ φ) :
    |leadingEdgeUpstreamDeriv α φ| + leadingEdgeStateDeriv α β φ =
      deriv (uniformPathwayRate α β φ) (-1) := by
  rw [abs_leadingEdgeUpstreamDeriv_add_stateDeriv hα hβ hφ,
    (hasDerivAt_uniformPathwayRate_neg_one hβ α φ).deriv]

/-- **Strict `ℓ^∞` dissipativity of the resting leading edge in Region 2**: for `0 < α`, `1 < β`,
and `-1 ≤ φ`, `|∂_u f(-1, -1)| + ∂_x f(-1, -1) < 0 ↔ φ < pathwayCriticalBias β`. -/
theorem abs_leadingEdgeUpstreamDeriv_add_stateDeriv_neg_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β)
    (hφ : -1 ≤ φ) :
    |leadingEdgeUpstreamDeriv α φ| + leadingEdgeStateDeriv α β φ < 0 ↔
      φ < pathwayCriticalBias β := by
  rw [abs_leadingEdgeUpstreamDeriv_add_stateDeriv_eq_deriv_uniform hα.le hβ hφ,
    deriv_uniformPathwayRate_neg_one_neg_iff hα hβ]

/-- Exponential `ℓ^∞` decay rate `γ = -(|∂_u f(-1, -1)| + ∂_x f(-1, -1))` of leading-edge
perturbations around the resting uniform state `x ≡ -1`. -/
def leadingEdgeDecayRate (α β φ : ℝ) : ℝ :=
  -(|leadingEdgeUpstreamDeriv α φ| + leadingEdgeStateDeriv α β φ)

/-- Explicit definition of `ODE.leadingEdgeDecayRate`. -/
theorem leadingEdgeDecayRate_def (α β φ : ℝ) :
    leadingEdgeDecayRate α β φ =
      -(|leadingEdgeUpstreamDeriv α φ| + leadingEdgeStateDeriv α β φ) := by rfl

/-- Positivity criterion for `ODE.leadingEdgeDecayRate` (`0 < α`, `1 < β`, `-1 ≤ φ`). -/
theorem leadingEdgeDecayRate_pos_iff {α β φ : ℝ} (hα : 0 < α) (hβ : 1 < β) (hφ : -1 ≤ φ) :
    0 < leadingEdgeDecayRate α β φ ↔ φ < pathwayCriticalBias β := by
  rw [leadingEdgeDecayRate_def, neg_pos,
    abs_leadingEdgeUpstreamDeriv_add_stateDeriv_neg_iff hα hβ hφ]

/-- Homogeneous linearized leading-edge `N`-node cascade ODE around `x ≡ -1` with zero boundary
perturbation `δx₀ = 0`. -/
def IsLinearizedLeadingEdgeSolution {N : ℕ} (α β φ : ℝ) (δx : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ≥ 0, ∀ i : Fin N, HasDerivAt (fun s ↦ δx s i)
    (leadingEdgeUpstreamDeriv α φ * pathwayUpstream 0 (δx t) i +
      leadingEdgeStateDeriv α β φ * δx t i) t

/-- Explicit definition of `ODE.IsLinearizedLeadingEdgeSolution`. -/
theorem isLinearizedLeadingEdgeSolution_def {N : ℕ} (α β φ : ℝ) (δx : ℝ → Fin N → ℝ) :
    IsLinearizedLeadingEdgeSolution α β φ δx = (∀ t ≥ 0, ∀ i : Fin N, HasDerivAt (fun s ↦ δx s i)
      (leadingEdgeUpstreamDeriv α φ * pathwayUpstream 0 (δx t) i +
        leadingEdgeStateDeriv α β φ * δx t i) t) := by rfl

@[simp, grind =]
theorem isLinearizedLeadingEdgeSolution_iff {N : ℕ} {α β φ : ℝ} {δx : ℝ → Fin N → ℝ} :
    IsLinearizedLeadingEdgeSolution α β φ δx ↔ ∀ t ≥ 0, ∀ i : Fin N, HasDerivAt (fun s ↦ δx s i)
      (leadingEdgeUpstreamDeriv α φ * pathwayUpstream 0 (δx t) i +
        leadingEdgeStateDeriv α β φ * δx t i) t := by rfl

/-- **Global exponential decay of leading-edge perturbations in Region 2**: for `0 < α`, `1 < β`,
`-1 ≤ φ`, and `φ < pathwayCriticalBias β`, every solution `δx` of the linearized leading-edge
cascade satisfies `|δx t i| ≤ (∑ j, |δx 0 j|) * exp(-leadingEdgeDecayRate α β φ * t)` for all
`t ≥ 0` and `i : Fin N`. -/
theorem abs_le_exp_of_isLinearizedLeadingEdgeSolution {N : ℕ} {α β φ : ℝ} {δx : ℝ → Fin N → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : -1 ≤ φ) (hφ_crit : φ < pathwayCriticalBias β)
    (hsol : IsLinearizedLeadingEdgeSolution α β φ δx) :
    ∀ t ≥ 0, ∀ i : Fin N,
      |δx t i| ≤ (∑ j : Fin N, |δx 0 j|) * Real.exp (-leadingEdgeDecayRate α β φ * t) := by
  let a : ℝ := leadingEdgeUpstreamDeriv α φ; let b : ℝ := leadingEdgeStateDeriv α β φ
  let γ : ℝ := leadingEdgeDecayRate α β φ; let M : ℝ := ∑ j : Fin N, |δx 0 j|
  have ha_nonneg : 0 ≤ a := leadingEdgeUpstreamDeriv_nonneg hα.le hφ
  have hb_neg : b < 0 :=
    leadingEdgeStateDeriv_neg hα hβ (hφ_crit.trans (pathwayCriticalBias_lt_one hβ))
  have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ abs_nonneg (δx 0 j)
  have hγ_eq : -γ = |a| + b := by dsimp [γ, a, b]; rw [leadingEdgeDecayRate_def, neg_neg]
  let env : ℝ → ℝ := fun s ↦ M * Real.exp (-γ * s)
  have henv_deriv : ∀ s : ℝ, HasDerivAt env ((|a| + b) * env s) s := fun s ↦ by
    have hlin : HasDerivAt (fun r : ℝ ↦ -γ * r) (-γ) s := by
      simpa using (hasDerivAt_id s).const_mul (-γ)
    exact ((hlin.exp).const_mul M).congr_deriv (by dsimp [env]; rw [hγ_eq]; ring)
  have henv_cont : ∀ T : ℝ, ContinuousOn env (Icc 0 T) := fun _ ↦ by dsimp [env]; fun_prop
  have hstep : ∀ (i : Fin N) (T : ℝ), 0 ≤ T →
      (∀ s ∈ Icc 0 T, |pathwayUpstream 0 (δx s) i| ≤ env s) →
      ∀ t ∈ Icc 0 T, |δx t i| ≤ env t := by
    intro i T _ hu_le
    let F : ℝ → ℝ → ℝ := fun s y ↦ |a| * env s + b * y
    have hF_anti : ∀ s ∈ Ioo 0 T, ∀ y₁ y₂, y₂ ≤ y₁ → F s y₁ - F s y₂ ≤ 0 * (y₁ - y₂) := by
      intro s _ y₁ y₂ hy; dsimp [F]; nlinarith [sub_nonneg.mpr hy]
    have hδ_cont : ContinuousOn (fun s ↦ δx s i) (Icc 0 T) :=
      fun s hs ↦ (hsol s hs.1 i).continuousAt.continuousWithinAt
    have hinit_abs : |δx 0 i| ≤ env 0 := by
      dsimp [env, M]; rw [mul_zero, Real.exp_zero, mul_one]
      exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (δx 0 j)) (Finset.mem_univ i)
    have hupper : ∀ t ∈ Icc 0 T, δx t i ≤ env t :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl hδ_cont (henv_cont T)
        (fun s hs ↦ hsol s hs.1.le i) (fun s _ ↦ henv_deriv s) hF_anti
        (fun s hs ↦ by
          dsimp [F]; rw [abs_of_nonneg ha_nonneg]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hu_le s (Ioo_subset_Icc_self hs))) ha_nonneg) _)
        (fun _ _ ↦ by dsimp [F]; linarith) ((le_abs_self _).trans hinit_abs)
    have hlower : ∀ t ∈ Icc 0 T, -δx t i ≤ env t :=
      ODE.ode_comparison_le_of_le (F := F) le_rfl hδ_cont.neg (henv_cont T)
        (fun s hs ↦ hasDerivAt_neg_real (hsol s hs.1.le i))
        (fun s _ ↦ henv_deriv s) hF_anti
        (fun s hs ↦ by
          dsimp [F]
          have hrew : -(a * pathwayUpstream 0 (δx s) i + b * δx s i) =
              a * (-pathwayUpstream 0 (δx s) i) + b * (-δx s i) := by ring
          rw [hrew, abs_of_nonneg ha_nonneg]
          exact add_le_add_left (mul_le_mul_of_nonneg_left
            ((neg_le_abs _).trans (hu_le s (Ioo_subset_Icc_self hs))) ha_nonneg) _)
        (fun _ _ ↦ by dsimp [F]; linarith) ((neg_le_abs _).trans hinit_abs)
    exact fun t ht ↦ abs_le.mpr ⟨by linarith [hlower t ht], hupper t ht⟩
  suffices hind : ∀ k : ℕ, ∀ (i : Fin N), (i : ℕ) = k → ∀ T ≥ 0, ∀ t ∈ Icc 0 T,
      |δx t i| ≤ env t from fun t ht i ↦ hind (i : ℕ) i rfl t ht t ⟨ht, le_rfl⟩
  intro k; induction k with
  | zero =>
    intro i hi0 T hT; refine hstep i T hT fun s _ ↦ ?_
    simp only [pathwayUpstream_def, hi0, ↓reduceIte, abs_zero]
    exact mul_nonneg hM_nonneg (Real.exp_pos _).le
  | succ k ih =>
    intro i hik T hT
    have hik_ne : (i : ℕ) ≠ 0 := by omega
    let j : Fin N := ⟨k, by omega⟩
    refine hstep i T hT fun s hs ↦ ?_
    simp only [pathwayUpstream_def, hik_ne, ↓reduceIte]
    rw [show (⟨(i : ℕ) - 1, by omega⟩ : Fin N) = j by ext; dsimp [j]; omega]
    exact ih j rfl T hT s hs

/-- Asymptotic convergence `δx_i(t) → 0` as `t → ∞` for every node of the linearized leading-edge
cascade whenever `0 < α`, `1 < β`, `-1 ≤ φ`, and `φ < pathwayCriticalBias β`. -/
theorem tendsto_zero_of_isLinearizedLeadingEdgeSolution {N : ℕ} {α β φ : ℝ} {δx : ℝ → Fin N → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : -1 ≤ φ) (hφ_crit : φ < pathwayCriticalBias β)
    (hsol : IsLinearizedLeadingEdgeSolution α β φ δx) (i : Fin N) :
    Tendsto (fun t ↦ δx t i) atTop (𝓝 0) := by
  have hγ : 0 < leadingEdgeDecayRate α β φ := (leadingEdgeDecayRate_pos_iff hα hβ hφ).mpr hφ_crit
  have hbot : Tendsto (fun t : ℝ ↦ -leadingEdgeDecayRate α β φ * t) atTop atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atTop.mpr
      ⟨-b / leadingEdgeDecayRate α β φ, fun t ht ↦ by nlinarith [div_mul_cancel₀ (-b) hγ.ne']⟩
  have hexp : Tendsto (fun t : ℝ ↦ (∑ j : Fin N, |δx 0 j|) *
      Real.exp (-leadingEdgeDecayRate α β φ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp hbot).const_mul (∑ j : Fin N, |δx 0 j|)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with t ht
  simpa only [Real.norm_eq_abs] using
    abs_le_exp_of_isLinearizedLeadingEdgeSolution hα hβ hφ hφ_crit hsol t ht i

/-! ### 4. Activation–Inhibition Wave-Speed Symmetry -/

/-- Reflection conjugacy of `ODE.IsInfiniteCascadeSolution` under `(φ, x) ↦ (-φ, -x)`. -/
theorem isInfiniteCascadeSolution_neg_iff (α β φ : ℝ) (x : ℝ → ℤ → ℝ) :
    IsInfiniteCascadeSolution α β (-φ) (fun t i ↦ -x t i) ↔ IsInfiniteCascadeSolution α β φ x :=
  ⟨fun h t i ↦ by simpa [pathwayEdgeRate_neg] using hasDerivAt_neg_real (h t i),
   fun h t i ↦ by simpa [pathwayEdgeRate_neg] using hasDerivAt_neg_real (h t i)⟩

private lemma isTravelingWaveProfile_neg_aux {α β φ c : ℝ} {W : ℝ → ℝ}
    (hW : IsTravelingWaveProfile α β (-φ) c W) :
    IsTravelingWaveProfile α β φ c (fun ζ ↦ -W ζ) := by
  obtain ⟨hmem, W', hW', heq⟩ := hW
  refine ⟨fun ζ ↦ ⟨by linarith [(hmem ζ).2], by linarith [(hmem ζ).1]⟩,
    fun ζ ↦ -W' ζ, fun ζ ↦ hasDerivAt_neg_real (hW' ζ), fun ζ ↦ ?_⟩
  have hsym := pathwayEdgeRate_neg α β φ (-W (ζ - 1)) (-W ζ)
  simp only [neg_neg] at hsym; linarith [heq ζ]

/-- Reflection symmetry of `ODE.IsTravelingWaveProfile`: negating the bias `φ ↦ -φ` is equivalent
to negating the wave profile `W ↦ -W` at identical wave speed `c`. -/
theorem isTravelingWaveProfile_neg_iff (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsTravelingWaveProfile α β (-φ) c W ↔ IsTravelingWaveProfile α β φ c (fun ζ ↦ -W ζ) := by
  refine ⟨isTravelingWaveProfile_neg_aux, fun h ↦ ?_⟩
  have h' : IsTravelingWaveProfile α β (-(-φ)) c (fun ζ ↦ -W ζ) := by rwa [neg_neg]
  simpa only [neg_neg] using isTravelingWaveProfile_neg_aux h'

/-- **Exact activation–inhibition wave-speed equivalence**: `W` is an inhibitory traveling wave of
speed `c` at bias `φ` if and only if `-W` is an activation traveling wave of the same speed `c` at
reflected bias `-φ`. -/
theorem isInhibitoryWaveProfile_iff_neg_activation (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsInhibitoryWaveProfile α β φ c W ↔
      IsActivationWaveProfile α β (-φ) c (fun ζ ↦ -W ζ) := by
  have htr : IsTravelingWaveProfile α β φ c W ↔
      IsTravelingWaveProfile α β (-φ) c (fun ζ ↦ -W ζ) := by
    simpa only [neg_neg] using isTravelingWaveProfile_neg_iff α β (-φ) c W
  rw [isInhibitoryWaveProfile_iff, isActivationWaveProfile_iff, htr]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨hbot, htop⟩ ↦ ⟨by simpa using hbot.neg, by simpa using htop.neg⟩,
     fun ⟨hbot, htop⟩ ↦ ⟨by simpa using hbot.neg, by simpa using htop.neg⟩⟩

/-- Dual form of activation–inhibition wave-speed equivalence: `W` is an activation traveling wave
of speed `c` at bias `-φ` iff `-W` is an inhibitory traveling wave of speed `c` at bias `φ`. -/
theorem isActivationWaveProfile_neg_bias_iff_neg_inhibitory (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsActivationWaveProfile α β (-φ) c W ↔ IsInhibitoryWaveProfile α β φ c (fun ζ ↦ -W ζ) := by
  rw [isInhibitoryWaveProfile_iff_neg_activation]; simp only [neg_neg]

/-- Wave-speed spectrum equality between inhibitory waves at `φ` and activation waves at `-φ`. -/
theorem exists_isInhibitoryWaveProfile_iff_exists_isActivationWaveProfile (α β φ c : ℝ) :
    (∃ W, IsInhibitoryWaveProfile α β φ c W) ↔ (∃ W, IsActivationWaveProfile α β (-φ) c W) :=
  ⟨fun ⟨W, hW⟩ ↦ ⟨fun ζ ↦ -W ζ, (isInhibitoryWaveProfile_iff_neg_activation α β φ c W).mp hW⟩,
   fun ⟨W, hW⟩ ↦ ⟨fun ζ ↦ -W ζ,
     (isActivationWaveProfile_neg_bias_iff_neg_inhibitory α β φ c W).mp hW⟩⟩

/-- **Strict forward propagation of monotone inhibitory waves below the upper bifurcation
threshold**: for `0 < α`, `1 < β`, `φ ∈ [-1, 1]`, and `φ < pathwayCriticalBias β` (including all
of Region 2), every monotone inhibitory wave profile `W` propagates downstream with `0 < c`. -/
theorem pos_speed_of_monotone_isInhibitoryWaveProfile {α β φ c : ℝ} {W : ℝ → ℝ}
    (hα : 0 < α) (hβ : 1 < β) (hφ : φ ∈ Icc (-1) 1) (hφ_high : φ < pathwayCriticalBias β)
    (hmono : Monotone W) (hinh : IsInhibitoryWaveProfile α β φ c W) : 0 < c :=
  pos_speed_of_antitone_isActivationWaveProfile hα hβ ⟨by linarith [hφ.2], by linarith [hφ.1]⟩
    (neg_lt_neg hφ_high) (fun _ _ h ↦ neg_le_neg (hmono h))
    ((isInhibitoryWaveProfile_iff_neg_activation α β φ c W).mp hinh)

/-- **Non-existence of positive-speed inhibitory waves at extreme positive bias `φ = 1`** (`0 ≤ α`,
`1 < β`, `0 < c`), deduced via activation–inhibition reflection symmetry. -/
theorem not_isInhibitoryWaveProfile_one_of_pos {α β c : ℝ} {W : ℝ → ℝ}
    (hα : 0 ≤ α) (hβ : 1 < β) (hc : 0 < c) : ¬ IsInhibitoryWaveProfile α β 1 c W :=
  fun hinh ↦ not_isActivationWaveProfile_neg_one_of_pos hα hβ hc
    ((isInhibitoryWaveProfile_iff_neg_activation α β 1 c W).mp hinh)

/-- **Finite-cascade activation–inhibition trajectory and velocity-objective conjugacy**: `x`
solves the `N`-node cascade initialized at `-1` with boundary stimulus `1` and bias `-φ` if and
only if `-x` solves the cascade initialized at `1` with boundary stimulus `-1` and bias `φ`, with
identical `velocityObjective` at every time `t`, step `δt`, and candidate velocity `v`. -/
theorem activation_inhibition_cascade_conjugacy {N : ℕ} (α β φ : Fin N → ℝ) (x : ℝ → Fin N → ℝ) :
    (x 0 = (fun _ ↦ -1) ∧ IsPathwayCascadeSolution α β (-φ) (fun _ ↦ 1) x ↔
      (-x) 0 = (fun _ ↦ 1) ∧ IsPathwayCascadeSolution α β φ (fun _ ↦ -1) (-x)) ∧
    ∀ t δt v : ℝ,
      velocityObjective (-1) ((-x) t) ((-x) (t + δt)) δt v =
        velocityObjective 1 (x t) (x (t + δt)) δt v := by
  refine ⟨?_, fun t δt v ↦ velocityObjective_neg 1 (x t) (x (t + δt)) δt v⟩
  have hneg_x0 : -(fun _ : ℝ ↦ (-1 : ℝ)) = (fun _ : ℝ ↦ (1 : ℝ)) := by ext; norm_num
  have hsol_iff : IsPathwayCascadeSolution α β (-φ) (fun _ ↦ 1) x ↔
      IsPathwayCascadeSolution α β φ (fun _ ↦ -1) (-x) := by
    simpa only [neg_neg, hneg_x0] using isPathwayCascadeSolution_neg_iff α β φ (fun _ ↦ -1) (-x)
  have hinit_iff : x 0 = (fun _ ↦ -1) ↔ (-x) 0 = (fun _ ↦ 1) := by
    constructor <;> intro h <;> ext i <;>
      { have hi := congrFun h i; simp only [Pi.neg_apply] at hi ⊢; linarith }
  exact and_congr hinit_iff hsol_iff

/-! ### 5. Linear Wave-Speed Scaling with `α` and Heterogeneous Rescaling Invariance -/

private lemma isTravelingWaveProfile_mul_alpha (κ : ℝ) {α β φ c : ℝ} {W : ℝ → ℝ}
    (hW : IsTravelingWaveProfile α β φ c W) : IsTravelingWaveProfile (κ * α) β φ (κ * c) W := by
  obtain ⟨hmem, W', hW', heq⟩ := hW
  exact ⟨hmem, W', hW', fun ζ ↦ by rw [pathwayEdgeRate_mul_alpha, ← heq ζ]; ring⟩

/-- **Linear wave-speed scaling with catalytic rate `α`**: for `0 < κ`, multiplying `α` and `c` by
`κ` preserves `ODE.IsTravelingWaveProfile` for the identical spatial waveform `W`. -/
theorem isTravelingWaveProfile_mul_alpha_iff {κ : ℝ} (hκ : 0 < κ) (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsTravelingWaveProfile (κ * α) β φ (κ * c) W ↔ IsTravelingWaveProfile α β φ c W := by
  refine ⟨fun h ↦ ?_, isTravelingWaveProfile_mul_alpha κ⟩
  simpa [inv_mul_cancel_left₀ hκ.ne'] using isTravelingWaveProfile_mul_alpha κ⁻¹ h

/-- Linear timescale scaling of `ODE.IsActivationWaveProfile` for `0 < κ`. -/
theorem isActivationWaveProfile_mul_alpha_iff {κ : ℝ} (hκ : 0 < κ) (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsActivationWaveProfile (κ * α) β φ (κ * c) W ↔ IsActivationWaveProfile α β φ c W := by
  rw [isActivationWaveProfile_iff, isActivationWaveProfile_iff,
    isTravelingWaveProfile_mul_alpha_iff hκ]

/-- Linear timescale scaling of `ODE.IsInhibitoryWaveProfile` for `0 < κ`. -/
theorem isInhibitoryWaveProfile_mul_alpha_iff {κ : ℝ} (hκ : 0 < κ) (α β φ c : ℝ) (W : ℝ → ℝ) :
    IsInhibitoryWaveProfile (κ * α) β φ (κ * c) W ↔ IsInhibitoryWaveProfile α β φ c W := by
  rw [isInhibitoryWaveProfile_iff, isInhibitoryWaveProfile_iff,
    isTravelingWaveProfile_mul_alpha_iff hκ]

/-- **Unit-timescale reduction and spatial width invariance**: for `0 < α`, `W` is an activation
traveling wave of speed `α * c` at catalytic rate `α` if and only if the exact same spatial profile
`W` is an activation wave of speed `c` at unit catalytic rate `α = 1`. -/
theorem isActivationWaveProfile_alpha_mul_speed_iff {α : ℝ} (hα : 0 < α) (β φ c : ℝ) (W : ℝ → ℝ) :
    IsActivationWaveProfile α β φ (α * c) W ↔ IsActivationWaveProfile 1 β φ c W := by
  simpa only [mul_one] using isActivationWaveProfile_mul_alpha_iff hα 1 β φ c W

/-- Under local edge speeds `c_i = α_i * cUnit_i`, uniform scaling `α_i ↦ κ * α_i` scales
`ODE.meanNormalizedSpeed` linearly by `κ`. -/
theorem meanNormalizedSpeed_alpha_scaling {N : ℕ} (κ : ℝ) (α cUnit : Fin N → ℝ) :
    meanNormalizedSpeed (fun i ↦ (κ * α i) * cUnit i) =
      κ * meanNormalizedSpeed (fun i ↦ α i * cUnit i) := by
  rw [show (fun i ↦ (κ * α i) * cUnit i) = fun i ↦ κ * (α i * cUnit i) by ext; ring,
    meanNormalizedSpeed_const_mul]

/-- Under local edge speeds `c_i = α_i * cUnit_i`, uniform scaling `α_i ↦ κ * α_i` (`0 < κ`) leaves
the reciprocal-velocity rescaled grid `ODE.rescaledCoord` strictly invariant. -/
theorem rescaledCoord_alpha_scaling {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (α cUnit : Fin N → ℝ) :
    rescaledCoord (fun i ↦ (κ * α i) * cUnit i) = rescaledCoord (fun i ↦ α i * cUnit i) := by
  rw [show (fun i ↦ (κ * α i) * cUnit i) = fun i ↦ κ * (α i * cUnit i) by ext; ring,
    rescaledCoord_const_mul hκ]

/-- **Cross-section timescale bridge between cascade ODE dynamics and reciprocal-velocity
rescaling**: for `0 < κ` and heterogeneous edge speeds `c_i = α_i * cUnit_i`, rescaling time by
`y t = x (κ * t)` maps solutions of `IsPathwayCascadeSolution α β φ` to solutions of
`IsPathwayCascadeSolution (fun i ↦ κ * α i) β φ` while leaving `rescaledCoord`, the time-rescaled
`rescaledVelocityObjective`, and `rescaledShapeResidual` strictly invariant. -/
theorem cascade_alpha_rescaling_bridge {N : ℕ} {κ : ℝ} (hκ : 0 < κ) (α β φ cUnit : Fin N → ℝ)
    (x₀ : ℝ) (x : ℝ → Fin N → ℝ) :
    (IsPathwayCascadeSolution (fun i ↦ κ * α i) β φ (fun _ ↦ x₀) (fun t ↦ x (κ * t)) ↔
      IsPathwayCascadeSolution α β φ (fun _ ↦ x₀) x) ∧
    rescaledCoord (fun i ↦ (κ * α i) * cUnit i) = rescaledCoord (fun i ↦ α i * cUnit i) ∧
    (∀ t δt v : ℝ,
      rescaledVelocityObjective (rescaledCoord (fun i ↦ (κ * α i) * cUnit i)) x₀
        (x (κ * t)) (x (κ * (t + δt / κ))) (δt / κ) (κ * v) =
      rescaledVelocityObjective (rescaledCoord (fun i ↦ α i * cUnit i)) x₀
        (x (κ * t)) (x (κ * t + δt)) δt v) ∧
    (∀ tRef t : ℝ,
      rescaledShapeResidual (fun i ↦ (κ * α i) * cUnit i) x₀ (x (κ * (tRef / κ)))
        (x (κ * (t / κ))) =
      rescaledShapeResidual (fun i ↦ α i * cUnit i) x₀ (x tRef) (x t)) := by
  have hc_eq : (fun i ↦ (κ * α i) * cUnit i) = fun i ↦ κ * (α i * cUnit i) := by ext; ring
  refine ⟨isPathwayCascadeSolution_comp_mul hκ α β φ (fun _ ↦ x₀) x,
    rescaledCoord_alpha_scaling hκ α cUnit, fun t δt v ↦ ?_, fun tRef t ↦ ?_⟩
  · rw [rescaledCoord_alpha_scaling hκ]
    exact rescaledVelocityObjective_temporal_scaling hκ.ne' _ x₀ x t δt v
  · rw [mul_div_cancel₀ tRef hκ.ne', mul_div_cancel₀ t hκ.ne', rescaledShapeResidual_def,
      rescaledShapeResidual_def, hc_eq, rescaledCoord_const_mul hκ, rescaledStep_const_mul hκ]

/-! ### 6. Bias Monotonicity of Activation Cascades and Joint Heterogeneous Benchmark -/

/-- **Pointwise bias monotonicity of activation cascades**: for two cascades sharing `(α, β)`
(`0 < α_i`, `1 < β_i`), boundary input `x₀ ∈ [-1, 1]`, and resting initial state `-1`, if
`-1 ≤ φ₁ ≤ φ₂ ≤ 1` edgewise, then `x₁ t i ≤ x₂ t i` for all `t ≥ 0` and `i : Fin N`. -/
theorem activation_cascade_le_of_bias_le {N : ℕ} {α β φ₁ φ₂ : Fin N → ℝ} {x₀ : ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i)
    (hφ₁ : ∀ i, -1 ≤ φ₁ i) (hφ₂ : ∀ i, φ₂ i ≤ 1) (hφ_le : ∀ i, φ₁ i ≤ φ₂ i) (hx₀ : x₀ ∈ Icc (-1) 1)
    (hx₁_mem : ∀ t ≥ 0, ∀ i, x₁ t i ∈ Icc (-1) 1) (hx₂_mem : ∀ t ≥ 0, ∀ i, x₂ t i ∈ Icc (-1) 1)
    (hinit₁ : x₁ 0 = fun _ ↦ -1) (hinit₂ : x₂ 0 = fun _ ↦ -1)
    (hsol₁ : IsPathwayCascadeSolution α β φ₁ (fun _ ↦ x₀) x₁)
    (hsol₂ : IsPathwayCascadeSolution α β φ₂ (fun _ ↦ x₀) x₂) :
    ∀ t ≥ 0, ∀ i : Fin N, x₁ t i ≤ x₂ t i :=
  le_of_isPathwayCascadeSolution hα hβ hφ₁ hφ₂ hφ_le (fun _ _ ↦ hx₀) (fun _ _ ↦ hx₀)
    (fun _ _ ↦ le_rfl) hx₁_mem hx₂_mem (fun i ↦ by rw [hinit₁, hinit₂]) hsol₁ hsol₂

/-- **Monotone threshold activation under increased bias**: whenever node `i` under bias `φ₁`
reaches threshold `θ` at time `t ≥ 0`, node `i` under bias `φ₂` (`φ₁ ≤ φ₂`) has also reached `θ`. -/
theorem activation_cascade_threshold_of_bias_le {N : ℕ} {α β φ₁ φ₂ : Fin N → ℝ} {x₀ θ : ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i)
    (hφ₁ : ∀ i, -1 ≤ φ₁ i) (hφ₂ : ∀ i, φ₂ i ≤ 1) (hφ_le : ∀ i, φ₁ i ≤ φ₂ i) (hx₀ : x₀ ∈ Icc (-1) 1)
    (hx₁_mem : ∀ t ≥ 0, ∀ i, x₁ t i ∈ Icc (-1) 1) (hx₂_mem : ∀ t ≥ 0, ∀ i, x₂ t i ∈ Icc (-1) 1)
    (hinit₁ : x₁ 0 = fun _ ↦ -1) (hinit₂ : x₂ 0 = fun _ ↦ -1)
    (hsol₁ : IsPathwayCascadeSolution α β φ₁ (fun _ ↦ x₀) x₁)
    (hsol₂ : IsPathwayCascadeSolution α β φ₂ (fun _ ↦ x₀) x₂)
    {t : ℝ} (ht : 0 ≤ t) {i : Fin N} (hθ : θ ≤ x₁ t i) : θ ≤ x₂ t i :=
  hθ.trans (activation_cascade_le_of_bias_le hα hβ hφ₁ hφ₂ hφ_le hx₀ hx₁_mem hx₂_mem hinit₁ hinit₂
    hsol₁ hsol₂ t ht i)

/-- **Earlier first-passage arrival time under increased bias**: if node `i` under lower bias `φ₁`
crosses threshold `θ` at some time `t₀ ≥ 0`, then the infimum hitting time of `θ` at node `i` under
higher bias `φ₂` is at most that under `φ₁`. -/
theorem activation_cascade_hittingTime_le_of_bias_le {N : ℕ} {α β φ₁ φ₂ : Fin N → ℝ} {x₀ θ : ℝ}
    {x₁ x₂ : ℝ → Fin N → ℝ} (hα : ∀ i, 0 < α i) (hβ : ∀ i, 1 < β i)
    (hφ₁ : ∀ i, -1 ≤ φ₁ i) (hφ₂ : ∀ i, φ₂ i ≤ 1) (hφ_le : ∀ i, φ₁ i ≤ φ₂ i) (hx₀ : x₀ ∈ Icc (-1) 1)
    (hx₁_mem : ∀ t ≥ 0, ∀ i, x₁ t i ∈ Icc (-1) 1) (hx₂_mem : ∀ t ≥ 0, ∀ i, x₂ t i ∈ Icc (-1) 1)
    (hinit₁ : x₁ 0 = fun _ ↦ -1) (hinit₂ : x₂ 0 = fun _ ↦ -1)
    (hsol₁ : IsPathwayCascadeSolution α β φ₁ (fun _ ↦ x₀) x₁)
    (hsol₂ : IsPathwayCascadeSolution α β φ₂ (fun _ ↦ x₀) x₂)
    {i : Fin N} (hreach : ∃ t ≥ 0, θ ≤ x₁ t i) :
    sInf {t : ℝ | 0 ≤ t ∧ θ ≤ x₂ t i} ≤ sInf {t : ℝ | 0 ≤ t ∧ θ ≤ x₁ t i} := by
  obtain ⟨t₀, ht₀, hθ₀⟩ := hreach
  refine csInf_le_csInf ⟨0, fun _ ht ↦ ht.1⟩ ⟨t₀, ht₀, hθ₀⟩ fun t ht ↦ ⟨ht.1, ?_⟩
  exact activation_cascade_threshold_of_bias_le hα hβ hφ₁ hφ₂ hφ_le hx₀ hx₁_mem hx₂_mem hinit₁
    hinit₂ hsol₁ hsol₂ ht.1 ht.2

/-- **Joint non-degenerate heterogeneous bistable cascade benchmark (`N = 3`)**: for the genuinely
heterogeneous 3-stage pathway with `α = ![1, 2, 3]`, `β = ![3 / 2, 2, 5 / 2]`,
`φ = ![0, 1 / 5, -1 / 5]`, sustained activating stimulus `x₀ = 1`, resting initial state
`xInit = fun _ ↦ -1`, and positive local edge speeds `c = ![1 / 2, 1, 3 / 2]`:
1. Every edge satisfies `0 < α i`, `1 < β i`, and strict Region-2 bistability
   `-pathwayCriticalBias (β i) < φ i ∧ φ i < pathwayCriticalBias (β i)`;
2. There exists a unique global `C^∞` cascade trajectory `x : ℝ → Fin 3 → ℝ` on `[0, ∞)` taking
   values in `[-1, 1]^3` with `x 0 = fun _ ↦ -1`, `IsPathwayCascadeSolution`, genuine downstream
   activation `-1 < x 1 0`, and vanishing reference shape residuals
   `globalShapeResidual 1 (x 1) (x 1) = 0 ∧ rescaledShapeResidual c 1 (x 1) (x 1) = 0`;
3. `StrictMono (rescaledCoord c)`, `rescaledCoord c 0 = 0`, `rescaledCoord c (Fin.last 3) = 1`,
   and `0 < meanNormalizedSpeed c`. -/
theorem exists_heterogeneous_bistable_cascade_benchmark :
    let α : Fin 3 → ℝ := ![1, 2, 3]
    let β : Fin 3 → ℝ := ![3 / 2, 2, 5 / 2]
    let φ : Fin 3 → ℝ := ![0, 1 / 5, -1 / 5]
    let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    (∀ i : Fin 3, 0 < α i ∧ 1 < β i ∧
      -pathwayCriticalBias (β i) < φ i ∧ φ i < pathwayCriticalBias (β i)) ∧
    (∃ x : ℝ → Fin 3 → ℝ,
      x 0 = (fun _ ↦ -1) ∧ (∀ t ≥ 0, ∀ i : Fin 3, x t i ∈ Icc (-1) 1) ∧
      ContDiffOn ℝ ∞ x (Ici 0) ∧ IsPathwayCascadeSolution α β φ (fun _ ↦ 1) x ∧ -1 < x 1 0 ∧
      (∀ y : ℝ → Fin 3 → ℝ, y 0 = (fun _ ↦ -1) → (∀ t ≥ 0, ∀ i : Fin 3, y t i ∈ Icc (-1) 1) →
        IsPathwayCascadeSolution α β φ (fun _ ↦ 1) y → ∀ t ≥ 0, y t = x t) ∧
      (globalShapeResidual 1 (x 1) (x 1) = 0 ∧ rescaledShapeResidual c 1 (x 1) (x 1) = 0)) ∧
    StrictMono (rescaledCoord c) ∧ rescaledCoord c 0 = 0 ∧ rescaledCoord c (Fin.last 3) = 1 ∧
    0 < meanNormalizedSpeed c := by
  dsimp only
  let α : Fin 3 → ℝ := ![1, 2, 3]; let β : Fin 3 → ℝ := ![3 / 2, 2, 5 / 2]
  let φ : Fin 3 → ℝ := ![0, 1 / 5, -1 / 5]; let c : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
  have hparams : ∀ i : Fin 3, 0 < α i ∧ 1 < β i ∧
      -pathwayCriticalBias (β i) < φ i ∧ φ i < pathwayCriticalBias (β i) := by
    simp only [Fin.forall_fin_succ, α, β, φ, pathwayCriticalBias_def, Matrix.cons_val_zero,
      Matrix.cons_val_succ]; norm_num
  have hα : ∀ i : Fin 3, 0 < α i := fun i ↦ (hparams i).1
  have hβ : ∀ i : Fin 3, 1 < β i := fun i ↦ (hparams i).2.1
  have hφ_mem : ∀ i : Fin 3, φ i ∈ Icc (-1) 1 := fun i ↦ by
    have hc_lt := pathwayCriticalBias_lt_one (hβ i)
    exact ⟨by linarith [(hparams i).2.2.1], by linarith [(hparams i).2.2.2]⟩
  have hc_pos : ∀ i : Fin 3, 0 < c i := by
    simp only [Fin.forall_fin_succ, c, Matrix.cons_val_zero, Matrix.cons_val_succ]; norm_num
  obtain ⟨x, hx0, hx_mem, hsol⟩ := exists_isPathwayCascadeSolution_const_input hα hβ hφ_mem
    (x₀ := 1) (xInit := fun _ ↦ -1) ⟨by norm_num, le_rfl⟩ (fun _ ↦ ⟨le_rfl, by norm_num⟩)
  have hpole : ∀ t ≥ 0, ∀ i : Fin 3, |x t i| < 2 * β i - 1 := fun t ht i ↦
    abs_lt_two_mul_sub_one_of_mem_Icc (hβ i) (hx_mem t ht i)
  have hsmooth : ContDiffOn ℝ ∞ x (Ici 0) :=
    contDiffOn_of_isPathwayCascadeSolution contDiffOn_const hpole hsol
  have hα0 : α 0 = 1 := rfl; have hβ0 : β 0 = 3 / 2 := rfl; have hφ0 : φ 0 = 0 := rfl
  have hx1_gt : -1 < x 1 0 := by
    have hmono0 : MonotoneOn (fun t ↦ x t 0) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (hsol.continuousOn_coord 0)
        (fun t ht ↦ (hsol t (interior_subset ht) 0).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hsol t ht0 0).deriv, pathwayUpstream_zero]
      have hmem0 := hx_mem t ht0 0
      have hd1 : 0 < 2 * (3 / 2 : ℝ) - (1 + x t 0) := by
        simpa only [hβ0] using pathway_denom_add_pos (hβ 0) hmem0
      have h1x : 0 ≤ 1 - x t 0 := sub_nonneg.mpr hmem0.2
      rw [pathwayEdgeRate_def, hα0, hβ0, hφ0]
      have hz : (1 - (0 : ℝ)) / 4 * (1 - 1) *
          (1 * (3 / 2) * (1 + x t 0) / (2 * (3 / 2) - (1 - x t 0))) = 0 := by ring
      rw [hz, sub_zero]; positivity
    refine lt_of_le_of_ne (hx_mem 1 (by norm_num) 0).1 fun h_eq ↦ ?_
    have hconst : ∀ s ∈ Ioo (0 : ℝ) 1, x s 0 = -1 := fun s hs ↦
      le_antisymm ((hmono0 hs.1.le (by norm_num) hs.2.le).trans h_eq.symm.le)
        (hx_mem s hs.1.le 0).1
    have hd_zero : HasDerivAt (fun s ↦ x s 0) 0 (1 / 2) :=
      (hasDerivAt_const (1 / 2 : ℝ) (-1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds (by norm_num) (by norm_num)) fun s hs ↦ hconst s hs)
    have hd_pos := hsol (1 / 2) (by norm_num) 0
    rw [pathwayUpstream_zero, hconst (1 / 2) ⟨by norm_num, by norm_num⟩,
      pathwayEdgeRate_at_neg_one_of_ne_zero (by rw [hβ0]; norm_num), hα0, hφ0] at hd_pos
    have hval := hd_zero.unique hd_pos
    norm_num at hval
  refine ⟨hparams, ⟨x, hx0, hx_mem, hsmooth, hsol, hx1_gt,
    fun y hy0 hy_mem hysol t ht ↦ eq_of_isPathwayCascadeSolution hα hβ hφ_mem
      (fun _ _ ↦ ⟨by norm_num, le_rfl⟩) hy_mem hx_mem (hy0.trans hx0.symm) hysol hsol t ht,
    ⟨globalShapeResidual_self 1 (x 1), rescaledShapeResidual_self hc_pos 1 (x 1)⟩⟩,
    strictMono_rescaledCoord hc_pos, rescaledCoord_zero c,
    rescaledCoord_last (by decide : 0 < 3) hc_pos,
    meanNormalizedSpeed_pos (by decide : 0 < 3) hc_pos⟩

end Papers.arxiv_2604_15716

end

end
