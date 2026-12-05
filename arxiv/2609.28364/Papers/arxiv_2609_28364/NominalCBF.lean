module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oswin So, Eric Yu, Chuchu Fan, "LEAP-CBF: A
   Safety Filter for Uncertain Systems with Least-Effort Adversarial Potentials",
   arXiv:2609.28364 (v1), https://arxiv.org/abs/2609.28364. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ZeroingControlBarrier
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Problem Setup, Disturbed Dynamics, and Control Barrier Functions

Formalizes Section II of *LEAP-CBF: A Safety Filter for Uncertain Systems with Least-Effort
Adversarial Potentials* (`arXiv:2609.28364v1`):

1. **Continuous-time disturbed and nominal dynamics (Eqs. 1–2)**: `nominalDynamics`,
   `IsDisturbedTrajectoryOn`, `IsGlobalDisturbedTrajectory`, time-restriction, time-shift, and
   piecewise trajectory gluing (`glueForward`, `glueRight`, `intervalIntegral_glueRight`).
2. **Control Barrier Functions and CBF-QP safety filters (Definition 1, Eqs. 3–4)**:
   `cbfDirectionalSup`, `IsCBF` (using canonical `ODE.IsExtendedClassK` from
   `PaperLib.Analysis.ODE.ZeroingControlBarrier` and $C^1$ regularity on $\mathcal{X}$),
   `cbfSafeSet`, forward invariance of `cbfSafeSet` along nominal closed-loop trajectories for any
   extended class-$\mathcal{K}$ function (`cbfSafeSet_forward_invariant`) and exponential lower
   bounds under linear gains (`cbfSafeSet_forward_invariant_linear`), plus the control-affine
   CBF-QP objective `cbfQPObjective`, constraint set `cbfQPFeasibleSet`, affine linearity
   (`fderiv_controlAffine_nominal`), and minimizers (`IsCBFQPMinimizer`).

## Main declarations

* `Papers.«arxiv-2609.28364».mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc`
* `Papers.«arxiv-2609.28364».nominalDynamics`
* `Papers.«arxiv-2609.28364».IsDisturbedTrajectoryOn`,
  `Papers.«arxiv-2609.28364».IsGlobalDisturbedTrajectory`
* `Papers.«arxiv-2609.28364».cbfDirectionalSup`, `Papers.«arxiv-2609.28364».IsCBF`
* `Papers.«arxiv-2609.28364».cbfSafeSet`,
  `Papers.«arxiv-2609.28364».cbfSafeSet_forward_invariant`,
  `Papers.«arxiv-2609.28364».cbfSafeSet_forward_invariant_linear`
* `Papers.«arxiv-2609.28364».cbfQPFeasibleSet`, `Papers.«arxiv-2609.28364».cbfQPObjective`,
  `Papers.«arxiv-2609.28364».fderiv_controlAffine_nominal`,
  `Papers.«arxiv-2609.28364».IsCBFQPMinimizer`
-/

public section

namespace Papers.arxiv_2609_28364

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology RealInnerProductSpace

/-- Right-derivative exponential Grönwall lower bound on `[a, b]`: if `V` is continuous on `[a, b]`
and has right derivative `V' s ≥ -κ * V s` on `[a, b)`, then `V t ≥ V a * exp (-κ * (t - a))` for
all `t ∈ [a, b]`. -/
theorem mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc {V V' : ℝ → ℝ} {a b κ : ℝ}
    (hV : ContinuousOn V (Icc a b))
    (hVd : ∀ s ∈ Ico a b, HasDerivWithinAt V (V' s) (Ici s) s)
    (hge : ∀ s ∈ Ico a b, -κ * V s ≤ V' s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    V a * Real.exp (-κ * (t - a)) ≤ V t := by
  have h := le_gronwallBound_of_liminf_deriv_right_le
    (f := fun s ↦ -V s) (f' := fun s ↦ -V' s) (δ := -V a) (K := -κ) (ε := 0) (a := a) (b := b)
    hV.neg (fun s hs _ hr ↦ (hVd s hs).neg.liminf_right_slope_le hr) le_rfl
    (fun s hs ↦ by linarith [hge s hs]) t ht
  rw [gronwallBound_ε0] at h
  linarith

/-! ## 1. Continuous-Time Disturbed and Nominal Dynamics (Eqs. 1–2) -/

section DynamicsAndTrajectories

variable {E U_type D_type : Type*}

/-- **Nominal system dynamics** $\bar{f}(x, u) \coloneqq f(x, u, 0)$ (Section II, Eq. 2). -/
def nominalDynamics [Zero D_type] (f : E → U_type → D_type → E) (x : E) (u : U_type) : E :=
  f x u 0

theorem nominalDynamics_def [Zero D_type] (f : E → U_type → D_type → E) (x : E) (u : U_type) :
    nominalDynamics f x u = f x u 0 := by rfl

@[simp, grind =]
theorem nominalDynamics_apply [Zero D_type] (f : E → U_type → D_type → E) (x : E) (u : U_type) :
    nominalDynamics f x u = f x u 0 := by simp only [nominalDynamics]

/-- Concatenation of two continuous trajectories `x₁` (on `[0, T₁]`) and `x₂` (shifted to
`[T₁, ∞)`). -/
noncomputable def glueForward {α : Type*} (T₁ : ℝ) (x₁ x₂ : ℝ → α) (t : ℝ) : α :=
  if t ≤ T₁ then x₁ t else x₂ (t - T₁)

theorem glueForward_def {α : Type*} (T₁ : ℝ) (x₁ x₂ : ℝ → α) (t : ℝ) :
    glueForward T₁ x₁ x₂ t = if t ≤ T₁ then x₁ t else x₂ (t - T₁) := by rfl

@[simp, grind =]
theorem glueForward_of_le {α : Type*} {T₁ t : ℝ} (x₁ x₂ : ℝ → α) (ht : t ≤ T₁) :
    glueForward T₁ x₁ x₂ t = x₁ t := ite_eq_left ht

@[simp, grind =]
theorem glueForward_of_gt {α : Type*} {T₁ t : ℝ} (x₁ x₂ : ℝ → α) (ht : T₁ < t) :
    glueForward T₁ x₁ x₂ t = x₂ (t - T₁) := ite_eq_right (not_le.mpr ht)

theorem glueForward_eq_right {α : Type*} {T₁ t : ℝ} {x₁ x₂ : ℝ → α}
    (hmatch : x₂ 0 = x₁ T₁) (ht : T₁ ≤ t) :
    glueForward T₁ x₁ x₂ t = x₂ (t - T₁) :=
  ht.eq_or_lt.elim (fun h ↦ by rw [← h, glueForward_of_le _ _ le_rfl, sub_self, hmatch])
    (glueForward_of_gt _ _)

/-- Right-continuous concatenation of two signals `w₁` (on `[0, T₁)`) and `w₂` (shifted to
`[T₁, ∞)`). -/
noncomputable def glueRight {α : Type*} (T₁ : ℝ) (w₁ w₂ : ℝ → α) (t : ℝ) : α :=
  if t < T₁ then w₁ t else w₂ (t - T₁)

theorem glueRight_def {α : Type*} (T₁ : ℝ) (w₁ w₂ : ℝ → α) (t : ℝ) :
    glueRight T₁ w₁ w₂ t = if t < T₁ then w₁ t else w₂ (t - T₁) := by rfl

@[simp, grind =]
theorem glueRight_of_lt {α : Type*} {T₁ t : ℝ} (w₁ w₂ : ℝ → α) (ht : t < T₁) :
    glueRight T₁ w₁ w₂ t = w₁ t := ite_eq_left ht

@[simp, grind =]
theorem glueRight_of_ge {α : Type*} {T₁ t : ℝ} (w₁ w₂ : ℝ → α) (ht : T₁ ≤ t) :
    glueRight T₁ w₁ w₂ t = w₂ (t - T₁) := ite_eq_right (not_lt.mpr ht)

/-- Interval integral of a concatenated right-continuous signal `glueRight T₁ g₁ g₂` splits
additively across `[0, T₁]` and `[0, T₂]`. -/
theorem intervalIntegral_glueRight {T₁ T₂ : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂)
    (hg₁ : IntervalIntegrable g₁ volume 0 T₁) (hg₂ : IntervalIntegrable g₂ volume 0 T₂) :
    IntervalIntegrable (glueRight T₁ g₁ g₂) volume 0 (T₁ + T₂) ∧
      (∫ t in (0 : ℝ)..(T₁ + T₂), glueRight T₁ g₁ g₂ t) =
        (∫ t in (0 : ℝ)..T₁, g₁ t) + ∫ t in (0 : ℝ)..T₂, g₂ t := by
  have hne_ae : ∀ᵐ t ∂volume, t ≠ T₁ := by
    rw [ae_iff]; simp
  have hae₁ : (glueRight T₁ g₁ g₂) =ᶠ[ae (volume.restrict (uIoc 0 T₁))] g₁ := by
    rw [uIoc_of_le hT₁]
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne_ae] with t ht hne
    exact glueRight_of_lt g₁ g₂ (lt_of_le_of_ne ht.2 hne)
  have hint₁ : IntervalIntegrable (glueRight T₁ g₁ g₂) volume 0 T₁ :=
    hg₁.congr_ae hae₁.symm
  have heq₁ : (∫ t in (0 : ℝ)..T₁, glueRight T₁ g₁ g₂ t) = ∫ t in (0 : ℝ)..T₁, g₁ t :=
    integral_congr_ae_restrict hae₁
  have hOn₂ : EqOn (glueRight T₁ g₁ g₂) (fun t ↦ g₂ (t - T₁)) (uIcc T₁ (T₁ + T₂)) := by
    rw [uIcc_of_le (le_add_of_nonneg_right hT₂)]
    intro t ht
    exact glueRight_of_ge g₁ g₂ ht.1
  have hint₂_shift : IntervalIntegrable (fun t ↦ g₂ (t - T₁)) volume T₁ (T₁ + T₂) := by
    have hshift := hg₂.comp_sub_right T₁
    rwa [zero_add, add_comm T₂ T₁] at hshift
  have hint₂ : IntervalIntegrable (glueRight T₁ g₁ g₂) volume T₁ (T₁ + T₂) :=
    hint₂_shift.congr (hOn₂.symm.mono uIoc_subset_uIcc)
  have heq₂ : (∫ t in T₁..(T₁ + T₂), glueRight T₁ g₁ g₂ t) = ∫ t in (0 : ℝ)..T₂, g₂ t := by
    rw [integral_congr hOn₂, integral_comp_sub_right g₂ T₁, sub_self, add_sub_cancel_left]
  refine ⟨hint₁.trans hint₂, ?_⟩
  rw [← integral_add_adjacent_intervals hint₁ hint₂, heq₁, heq₂]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a **disturbed trajectory** of $\dot{x}_t = f(x_t, u_t, d_t)$ on `[0, T]`
inside state domain `X` under control signal `u` and disturbance signal `d` (Eq. 1) if `0 ≤ T`,
`x` is continuous on `[0, T]`, stays in `X` on `[0, T]`, and has right-hand derivative
`f (x t) (u t) (d t)` within `[t, ∞)` at every `t ∈ [0, T)`. -/
def IsDisturbedTrajectoryOn (f : E → U_type → D_type → E) (X : Set E) (T : ℝ)
    (x : ℝ → E) (u : ℝ → U_type) (d : ℝ → D_type) : Prop :=
  0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧
    ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t

theorem isDisturbedTrajectoryOn_def (f : E → U_type → D_type → E) (X : Set E) (T : ℝ)
    (x : ℝ → E) (u : ℝ → U_type) (d : ℝ → D_type) :
    IsDisturbedTrajectoryOn f X T x u d =
      (0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t) := by rfl

@[grind =]
theorem isDisturbedTrajectoryOn_iff {f : E → U_type → D_type → E} {X : Set E} {T : ℝ}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type} :
    IsDisturbedTrajectoryOn f X T x u d ↔
      0 ≤ T ∧ ContinuousOn x (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, x t ∈ X) ∧
        ∀ t ∈ Ico 0 T, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t := Iff.rfl

/-- A curve `x : ℝ → E` is a **global disturbed trajectory** of $\dot{x}_t = f(x_t, u_t, d_t)$ on
`[0, ∞)` inside `X` from `x₀` if `x 0 = x₀`, `x` is continuous on `[0, ∞)`, stays in `X`, and has
right-hand derivative `f (x t) (u t) (d t)` within `[t, ∞)` for all `t ≥ 0`. -/
def IsGlobalDisturbedTrajectory (f : E → U_type → D_type → E) (X : Set E) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U_type) (d : ℝ → D_type) : Prop :=
  x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ici 0, x t ∈ X) ∧
    ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t

theorem isGlobalDisturbedTrajectory_def (f : E → U_type → D_type → E) (X : Set E) (x₀ : E)
    (x : ℝ → E) (u : ℝ → U_type) (d : ℝ → D_type) :
    IsGlobalDisturbedTrajectory f X x₀ x u d =
      (x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ici 0, x t ∈ X) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t) := by rfl

@[grind =]
theorem isGlobalDisturbedTrajectory_iff {f : E → U_type → D_type → E} {X : Set E} {x₀ : E}
    {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type} :
    IsGlobalDisturbedTrajectory f X x₀ x u d ↔
      x 0 = x₀ ∧ ContinuousOn x (Ici 0) ∧ (∀ t ∈ Ici 0, x t ∈ X) ∧
        ∀ t ∈ Ici 0, HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t := Iff.rfl

namespace IsDisturbedTrajectoryOn

variable {f : E → U_type → D_type → E} {X : Set E} {T T' : ℝ}
  {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}

theorem nonneg (hx : IsDisturbedTrajectoryOn f X T x u d) : 0 ≤ T := hx.1
theorem continuousOn (hx : IsDisturbedTrajectoryOn f X T x u d) : ContinuousOn x (Icc 0 T) :=
  hx.2.1
theorem mem_domain (hx : IsDisturbedTrajectoryOn f X T x u d) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t ∈ X := hx.2.2.1 t ht
theorem hasDerivWithinAt_Ici (hx : IsDisturbedTrajectoryOn f X T x u d) {t : ℝ}
    (ht : t ∈ Ico 0 T) : HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t := hx.2.2.2 t ht

/-- Degenerate disturbed trajectory on `[0, 0]` starting at `x 0 ∈ X`. -/
theorem of_zero (hx₀ : x 0 ∈ X) : IsDisturbedTrajectoryOn f X 0 x u d :=
  ⟨le_rfl, by rw [Icc_self]; exact continuousOn_singleton x 0,
    fun t ht ↦ by rw [le_antisymm ht.2 ht.1]; exact hx₀,
    fun _ ht ↦ (lt_irrefl 0 (ht.1.trans_lt ht.2)).elim⟩

/-- Restriction of a disturbed trajectory from `[0, T]` to `[0, T']` (`0 ≤ T' ≤ T`). -/
theorem restrict (hx : IsDisturbedTrajectoryOn f X T x u d) (h0 : 0 ≤ T') (hT' : T' ≤ T) :
    IsDisturbedTrajectoryOn f X T' x u d :=
  ⟨h0, hx.continuousOn.mono (Icc_subset_Icc_right hT'),
    fun _ ht ↦ hx.mem_domain ⟨ht.1, ht.2.trans hT'⟩,
    fun _ ht ↦ hx.hasDerivWithinAt_Ici ⟨ht.1, ht.2.trans_le hT'⟩⟩

/-- Time-shift of a disturbed trajectory on `[0, T]` by `s ∈ [0, T]` to `[0, T - s]`. -/
theorem shift (hx : IsDisturbedTrajectoryOn f X T x u d) {s : ℝ} (hs : s ∈ Icc 0 T) :
    IsDisturbedTrajectoryOn f X (T - s) (fun t ↦ x (t + s)) (fun t ↦ u (t + s))
      (fun t ↦ d (t + s)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t + s) (Icc 0 (T - s)) (Icc 0 T) :=
    fun _ ht ↦ ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
  refine ⟨sub_nonneg.mpr hs.2, hx.continuousOn.comp (continuousOn_id.add continuousOn_const) hmaps,
    fun _ ht ↦ hx.mem_domain (hmaps ht), fun t ht ↦ ?_⟩
  have hts : t + s ∈ Ico 0 T := ⟨by linarith [ht.1, hs.1], by linarith [ht.2]⟩
  have hmaps_Ici : MapsTo (fun τ : ℝ ↦ τ + s) (Ici t) (Ici (t + s)) :=
    fun τ (hτ : t ≤ τ) ↦ add_le_add_left hτ s
  simpa only [one_smul, Function.comp_def] using
    (hx.hasDerivWithinAt_Ici hts).scomp t
      ((hasDerivAt_id' t).add_const s).hasDerivWithinAt hmaps_Ici

/-- Congruence of control and disturbance signals on `[0, T)`. -/
theorem congr_signals {u' : ℝ → U_type} {d' : ℝ → D_type}
    (hx : IsDisturbedTrajectoryOn f X T x u d)
    (hu : EqOn u u' (Ico 0 T)) (hd : EqOn d d' (Ico 0 T)) :
    IsDisturbedTrajectoryOn f X T x u' d' :=
  ⟨hx.nonneg, hx.continuousOn, hx.2.2.1, fun t ht ↦ by
    rw [← hu ht, ← hd ht]; exact hx.hasDerivWithinAt_Ici ht⟩

/-- **Piecewise trajectory gluing**: concatenating a disturbed trajectory `x₁` on `[0, T₁]` with a
disturbed trajectory `x₂` on `[0, T₂]` satisfying `x₂ 0 = x₁ T₁` yields a disturbed trajectory on
`[0, T₁ + T₂]` under the concatenated control `glueRight T₁ u₁ u₂` and disturbance
`glueRight T₁ d₁ d₂`. -/
theorem glue {T₁ T₂ : ℝ} {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U_type} {d₁ d₂ : ℝ → D_type}
    (hx₁ : IsDisturbedTrajectoryOn f X T₁ x₁ u₁ d₁)
    (hx₂ : IsDisturbedTrajectoryOn f X T₂ x₂ u₂ d₂) (hmatch : x₂ 0 = x₁ T₁) :
    IsDisturbedTrajectoryOn f X (T₁ + T₂) (glueForward T₁ x₁ x₂)
      (glueRight T₁ u₁ u₂) (glueRight T₁ d₁ d₂) := by
  have hT₁ := hx₁.nonneg
  have hT₂ := hx₂.nonneg
  let g := glueForward T₁ x₁ x₂
  have hg₁ : EqOn g x₁ (Icc 0 T₁) := fun _ hs ↦ glueForward_of_le x₁ x₂ hs.2
  have hg₂ : EqOn g (fun s ↦ x₂ (s - T₁)) (Ici T₁) :=
    fun _ hs ↦ glueForward_eq_right hmatch hs
  have hcont₁ : ContinuousOn g (Icc 0 T₁) := hx₁.continuousOn.congr hg₁
  have hcont₂ : ContinuousOn g (Icc T₁ (T₁ + T₂)) := by
    have hmaps : MapsTo (fun s : ℝ ↦ s - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
      fun _ hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    exact (hx₂.continuousOn.comp (continuousOn_id.sub continuousOn_const) hmaps).congr
      (hg₂.mono Icc_subset_Ici_self)
  refine ⟨add_nonneg hT₁ hT₂, ?_, ?_, ?_⟩
  · rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
    exact hcont₁.union_of_isClosed hcont₂ isClosed_Icc isClosed_Icc
  · intro t ht
    by_cases hle : t ≤ T₁
    · rw [glueForward_of_le x₁ x₂ hle]; exact hx₁.mem_domain ⟨ht.1, hle⟩
    · have hgt : T₁ < t := not_le.mp hle
      rw [glueForward_of_gt x₁ x₂ hgt]
      exact hx₂.mem_domain ⟨by linarith, by linarith [ht.2]⟩
  · intro t ht
    change HasDerivWithinAt g (f (g t) (glueRight T₁ u₁ u₂ t) (glueRight T₁ d₁ d₂ t)) (Ici t) t
    by_cases hlt : t < T₁
    · rw [glueRight_of_lt u₁ u₂ hlt, glueRight_of_lt d₁ d₂ hlt, hg₁ ⟨ht.1, hlt.le⟩]
      have hd₁ := hx₁.hasDerivWithinAt_Ici ⟨ht.1, hlt⟩
      have hev : g =ᶠ[𝓝[Ici t] t] x₁ := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s (hs : s < T₁)
        exact glueForward_of_le x₁ x₂ hs.le
      exact hd₁.congr_of_eventuallyEq hev (glueForward_of_le x₁ x₂ hlt.le)
    · have hge : T₁ ≤ t := not_lt.mp hlt
      rw [glueRight_of_ge u₁ u₂ hge, glueRight_of_ge d₁ d₂ hge, hg₂ hge]
      have ht' : t - T₁ ∈ Ico 0 T₂ := ⟨sub_nonneg.mpr hge, by linarith [ht.2]⟩
      have hmaps : MapsTo (fun s : ℝ ↦ s - T₁) (Ici t) (Ici (t - T₁)) :=
        fun s (hs : t ≤ s) ↦ sub_le_sub_right hs T₁
      have hd₂ : HasDerivWithinAt (fun s ↦ x₂ (s - T₁))
          (f (x₂ (t - T₁)) (u₂ (t - T₁)) (d₂ (t - T₁))) (Ici t) t := by
        simpa only [one_smul, Function.comp_def] using
          (hx₂.hasDerivWithinAt_Ici ht').scomp t
            ((hasDerivAt_id' t).sub_const T₁).hasDerivWithinAt hmaps
      exact hd₂.congr (hg₂.mono (Ici_subset_Ici.mpr hge)) (hg₂ hge)

end IsDisturbedTrajectoryOn

namespace IsGlobalDisturbedTrajectory

variable {f : E → U_type → D_type → E} {X : Set E} {x₀ : E}
  {x : ℝ → E} {u : ℝ → U_type} {d : ℝ → D_type}

theorem init (hx : IsGlobalDisturbedTrajectory f X x₀ x u d) : x 0 = x₀ := hx.1
theorem continuousOn (hx : IsGlobalDisturbedTrajectory f X x₀ x u d) : ContinuousOn x (Ici 0) :=
  hx.2.1
theorem mem_domain (hx : IsGlobalDisturbedTrajectory f X x₀ x u d) {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ X := hx.2.2.1 t ht
theorem hasDerivWithinAt_Ici (hx : IsGlobalDisturbedTrajectory f X x₀ x u d) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt x (f (x t) (u t) (d t)) (Ici t) t := hx.2.2.2 t ht

/-- Every global disturbed trajectory restricts to a disturbed trajectory on `[0, T]` for
`0 ≤ T`. -/
theorem restrict_Icc (hx : IsGlobalDisturbedTrajectory f X x₀ x u d) {T : ℝ} (hT : 0 ≤ T) :
    IsDisturbedTrajectoryOn f X T x u d :=
  ⟨hT, hx.2.1.mono Icc_subset_Ici_self, fun _ ht ↦ hx.2.2.1 _ ht.1,
    fun _ ht ↦ hx.2.2.2 _ ht.1⟩

end IsGlobalDisturbedTrajectory

end DynamicsAndTrajectories

/-! ## 2. Control Barrier Functions and CBF-QP Safety Filter (Definition 1, Eqs. 3–4) -/

section ControlBarrierFunctions

variable {E U_type D_type : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Zero D_type]

/-- Extended-real supremum $\sup_{u \in \mathcal{U}} \nabla B(x)^\top \bar{f}(x, u)$ of the nominal
directional derivative of `B` over the admissible control set `U` (Eq. 3b). Evaluating the
supremum in `EReal` avoids Mathlib's totalized `0` default on empty or unbounded-above sets in
`ℝ`. -/
noncomputable def cbfDirectionalSup (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (x : E) : EReal :=
  ⨆ u ∈ U, ((fderiv ℝ B x (nominalDynamics f x u) : ℝ) : EReal)

theorem cbfDirectionalSup_def (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (x : E) :
    cbfDirectionalSup f U B x =
      ⨆ u ∈ U, ((fderiv ℝ B x (nominalDynamics f x u) : ℝ) : EReal) := by rfl

/-- Any admissible control `u ∈ U` satisfying `c ≤ fderiv ℝ B x (nominalDynamics f x u)` witnesses
`((c : ℝ) : EReal) ≤ cbfDirectionalSup f U B x`. -/
theorem le_cbfDirectionalSup_of_mem {f : E → U_type → D_type → E} {U : Set U_type}
    {B : E → ℝ} {x : E} {u : U_type} {c : ℝ}
    (hu : u ∈ U) (hc : c ≤ fderiv ℝ B x (nominalDynamics f x u)) :
    ((c : ℝ) : EReal) ≤ cbfDirectionalSup f U B x :=
  (EReal.coe_le_coe_iff.mpr hc).trans
    (le_biSup (fun u' ↦ ((fderiv ℝ B x (nominalDynamics f x u') : ℝ) : EReal)) hu)

/-- **Definition 1 (Control Barrier Function)** (`arxiv.tex`, lines 212–220):
A continuously differentiable function $B : \mathcal{X} \to \mathbb{R}$
(`∀ x ∈ X, ContDiffAt ℝ 1 B x`) is a (zeroing) Control Barrier Function (CBF) for the nominal
system $\dot{\bar{x}}_t = \bar{f}(\bar{x}_t, u_t)$ with state domain `X`, control set `U`, and
failure set `F` if there exists an extended class-$\mathcal{K}$ function `α`
(`ODE.IsExtendedClassK α`) such that:
1. $B(x) < 0$ for all $x \in \mathcal{F}$ (Eq. 3a), and
2. $B(x) \geq 0 \implies \sup_{u \in \mathcal{U}} \nabla B(x)^\top \bar{f}(x, u) \geq -\alpha(B(x))$
   for all $x \in \mathcal{X}$ (Eq. 3b). -/
def IsCBF (f : E → U_type → D_type → E) (X : Set E) (U : Set U_type) (F : Set E)
    (B : E → ℝ) : Prop :=
  (∀ x ∈ X, ContDiffAt ℝ 1 B x) ∧
    (∀ x ∈ F, B x < 0) ∧
    ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
      ∀ x ∈ X, 0 ≤ B x → ((-α (B x) : ℝ) : EReal) ≤ cbfDirectionalSup f U B x

theorem isCBF_def (f : E → U_type → D_type → E) (X : Set E) (U : Set U_type) (F : Set E)
    (B : E → ℝ) :
    IsCBF f X U F B =
      ((∀ x ∈ X, ContDiffAt ℝ 1 B x) ∧
        (∀ x ∈ F, B x < 0) ∧
        ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
          ∀ x ∈ X, 0 ≤ B x → ((-α (B x) : ℝ) : EReal) ≤ cbfDirectionalSup f U B x) := by rfl

@[grind =]
theorem isCBF_iff {f : E → U_type → D_type → E} {X : Set E} {U : Set U_type} {F : Set E}
    {B : E → ℝ} :
    IsCBF f X U F B ↔
      (∀ x ∈ X, ContDiffAt ℝ 1 B x) ∧
        (∀ x ∈ F, B x < 0) ∧
        ∃ α : ℝ → ℝ, ODE.IsExtendedClassK α ∧
          ∀ x ∈ X, 0 ≤ B x → ((-α (B x) : ℝ) : EReal) ≤ cbfDirectionalSup f U B x := Iff.rfl

/-- The **CBF safe set** $\mathcal{S} = \{x \in \mathcal{X} : B(x) \geq 0\}$ (Section II,
line 221). -/
def cbfSafeSet (X : Set E) (B : E → ℝ) : Set E :=
  {x ∈ X | 0 ≤ B x}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cbfSafeSet_def (X : Set E) (B : E → ℝ) :
    cbfSafeSet X B = {x ∈ X | 0 ≤ B x} := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =]
theorem mem_cbfSafeSet_iff {X : Set E} {B : E → ℝ} {x : E} :
    x ∈ cbfSafeSet X B ↔ x ∈ X ∧ 0 ≤ B x := Iff.rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- Every state in the CBF safe set $\mathcal{S} = \{x \in \mathcal{X} : B(x) \geq 0\}$ is outside
the failure set $\mathcal{F}$ whenever $B < 0$ on $\mathcal{F}$ (Eq. 3a). -/
theorem cbfSafeSet_disjoint_failureSet {X F : Set E} {B : E → ℝ}
    (hsign : ∀ x ∈ F, B x < 0) :
    cbfSafeSet X B ⊆ Fᶜ :=
  fun _ hx hxF ↦ not_lt_of_ge hx.2 (hsign _ hxF)

/-- **Forward invariance of the CBF safe set** $\mathcal{S} = \{x \in \mathcal{X} : B(x) \geq 0\}$
for any extended class-$\mathcal{K}$ function $\alpha$ (Section II, line 221):
if a nominal policy $\pi : E \to U_{\mathrm{type}}$ satisfies
$\nabla B(x)^\top \bar{f}(x, \pi(x)) \geq -\alpha(B(x))$ on `X`, then along any nominal trajectory
$\dot{\bar{x}}_t = \bar{f}(\bar{x}_t, \pi(\bar{x}_t))$ starting at $\bar{x}_0 \in \mathcal{S}$,
we have $\bar{x}_t \in \mathcal{S}$ for all $t \geq 0$. -/
theorem cbfSafeSet_forward_invariant {f : E → U_type → D_type → E} {X : Set E}
    {B : E → ℝ} {α : ℝ → ℝ} {π : E → U_type}
    (hα : ODE.IsExtendedClassK α)
    (hB_diff : ∀ x ∈ X, DifferentiableAt ℝ B x)
    (hdescent : ∀ x ∈ X, -α (B x) ≤ fderiv ℝ B x (nominalDynamics f x (π x)))
    {x₀ : E} (hx₀ : x₀ ∈ cbfSafeSet X B) {x : ℝ → E}
    (hx : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) (fun _ ↦ 0)) :
    ∀ t ≥ 0, x t ∈ cbfSafeSet X B := by
  intro t ht
  refine mem_cbfSafeSet_iff.mpr ⟨hx.mem_domain ht, ?_⟩
  by_contra hneg
  have hVt_neg : B (x t) < 0 := not_le.mp hneg
  have hB_cont : ContinuousOn B X := fun z hz ↦ (hB_diff z hz).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn (fun s ↦ B (x s)) (Icc 0 t) :=
    hB_cont.comp (hx.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦ hx.mem_domain hs.1
  let S : Set ℝ := {s ∈ Icc 0 t | 0 ≤ B (x s)}
  have hS_closed : IsClosed S := hV_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have h0_mem : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hx.init.symm ▸ (mem_cbfSafeSet_iff.mp hx₀).2⟩
  let s₀ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem ⟨0, h0_mem⟩ ⟨t, fun _ hs ↦ hs.1.2⟩
  have hs₀_lt : s₀ < t := lt_of_le_of_ne hs₀_mem.1.2 fun h ↦ not_lt_of_ge (h ▸ hs₀_mem.2) hVt_neg
  have hlt_after : ∀ s ∈ Ioc s₀ t, B (x s) < 0 := fun s hs ↦ by_contra fun hnot ↦
    not_le_of_gt hs.1 (le_csSup ⟨t, fun _ h ↦ h.1.2⟩
      ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, not_lt.mp hnot⟩)
  have hVs₀_le : B (x s₀) ≤ 0 := by
    have hcont : ContinuousWithinAt (fun s ↦ B (x s)) (Ioc s₀ t) s₀ :=
      (hV_cont s₀ hs₀_mem.1).mono fun s hs ↦ ⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩
    have hne : (𝓝[Ioc s₀ t] s₀).NeBot := by
      rw [nhdsWithin_Ioc_eq_nhdsGT hs₀_lt]; infer_instance
    exact le_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ (hlt_after s hs).le)
  have hVs₀_eq : B (x s₀) = 0 := le_antisymm hVs₀_le hs₀_mem.2
  have hV_deriv : ∀ s ∈ Ico s₀ t,
      HasDerivWithinAt (fun τ ↦ B (x τ))
        (fderiv ℝ B (x s) (nominalDynamics f (x s) (π (x s)))) (Ici s) s := by
    intro s hs
    have hs0 : 0 ≤ s := hs₀_mem.1.1.trans hs.1
    exact (hB_diff (x s) (hx.mem_domain hs0)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs0)
  have hV_ge : ∀ s ∈ Ico s₀ t,
      -(0 : ℝ) * B (x s) ≤ fderiv ℝ B (x s) (nominalDynamics f (x s) (π (x s))) := by
    intro s hs
    have hs0 : 0 ≤ s := hs₀_mem.1.1.trans hs.1
    have hVs_nonpos : B (x s) ≤ 0 :=
      hs.1.eq_or_lt.elim (fun h ↦ h ▸ hVs₀_eq.le) fun hgt ↦ (hlt_after s ⟨hgt, hs.2.le⟩).le
    have h0_le : 0 ≤ -α (B (x s)) := hα.zero_le_neg_of_nonpos hVs_nonpos
    have hdesc := hdescent (x s) (hx.mem_domain hs0)
    linarith
  have hbound := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc
    (hV_cont.mono (Icc_subset_Icc_left hs₀_mem.1.1)) hV_deriv hV_ge ⟨hs₀_lt.le, le_rfl⟩
  rw [hVs₀_eq, zero_mul] at hbound
  exact not_lt_of_ge hbound hVt_neg

/-- **Exponential decay lower bound for linear extended class-$\mathcal{K}$ CBFs** (Section II,
line 221): under the linear descent condition
$\nabla B(x)^\top \bar{f}(x, \pi(x)) \geq -\kappa B(x)$ on `X`, along any nominal trajectory from
$\bar{x}_0 \in \mathcal{S}$, we have $B(\bar{x}_t) \geq B(\bar{x}_0) e^{-\kappa t} \geq 0$ and
$\bar{x}_t \in \mathcal{S}$ for all $t \geq 0$. -/
theorem cbfSafeSet_forward_invariant_linear {f : E → U_type → D_type → E} {X : Set E}
    {B : E → ℝ} {π : E → U_type} {κ : ℝ}
    (hB_diff : ∀ x ∈ X, DifferentiableAt ℝ B x)
    (hdescent : ∀ x ∈ X, -κ * B x ≤ fderiv ℝ B x (nominalDynamics f x (π x)))
    {x₀ : E} (hx₀ : x₀ ∈ cbfSafeSet X B) {x : ℝ → E}
    (hx : IsGlobalDisturbedTrajectory f X x₀ x (fun t ↦ π (x t)) (fun _ ↦ 0)) :
    ∀ t ≥ 0, B (x t) ≥ B x₀ * Real.exp (-κ * t) ∧ x t ∈ cbfSafeSet X B := by
  intro t ht
  have hB_cont : ContinuousOn B X := fun z hz ↦ (hB_diff z hz).continuousAt.continuousWithinAt
  have hV_cont : ContinuousOn (fun s ↦ B (x s)) (Icc 0 t) :=
    hB_cont.comp (hx.continuousOn.mono Icc_subset_Ici_self) fun s hs ↦ hx.mem_domain hs.1
  have hV_deriv : ∀ s ∈ Ico 0 t,
      HasDerivWithinAt (fun τ ↦ B (x τ))
        (fderiv ℝ B (x s) (nominalDynamics f (x s) (π (x s)))) (Ici s) s := by
    intro s hs
    exact (hB_diff (x s) (hx.mem_domain hs.1)).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs.1)
  have hV_ge : ∀ s ∈ Ico 0 t,
      -κ * B (x s) ≤ fderiv ℝ B (x s) (nominalDynamics f (x s) (π (x s))) :=
    fun s hs ↦ hdescent (x s) (hx.mem_domain hs.1)
  have hB_ge := mul_exp_le_of_neg_mul_le_hasDerivWithinAt_Icc hV_cont hV_deriv hV_ge ⟨ht, le_rfl⟩
  rw [hx.init, sub_zero] at hB_ge
  refine ⟨hB_ge, mem_cbfSafeSet_iff.mpr ⟨hx.mem_domain ht, ?_⟩⟩
  exact (mul_nonneg (mem_cbfSafeSet_iff.mp hx₀).2 (Real.exp_nonneg _)).trans hB_ge

/-- **CBF-QP feasible control set** at state `x` (Section II, Eq. 4b):
$\{u \in \mathcal{U} : \nabla B(x)^\top \bar{f}(x, u) \geq -\alpha(B(x))\}$. -/
def cbfQPFeasibleSet (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (α : ℝ → ℝ) (x : E) : Set U_type :=
  {u ∈ U | -α (B x) ≤ fderiv ℝ B x (nominalDynamics f x u)}

theorem cbfQPFeasibleSet_def (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (α : ℝ → ℝ) (x : E) :
    cbfQPFeasibleSet f U B α x =
      {u ∈ U | -α (B x) ≤ fderiv ℝ B x (nominalDynamics f x u)} := by rfl

@[simp, grind =]
theorem mem_cbfQPFeasibleSet_iff {f : E → U_type → D_type → E} {U : Set U_type}
    {B : E → ℝ} {α : ℝ → ℝ} {x : E} {u : U_type} :
    u ∈ cbfQPFeasibleSet f U B α x ↔
      u ∈ U ∧ -α (B x) ≤ fderiv ℝ B x (nominalDynamics f x u) := Iff.rfl

variable [NormedAddCommGroup U_type]

/-- **CBF-QP objective** $\frac{1}{2} \|u - \pi_{\mathrm{nom}}(x)\|^2$ (Section II, Eq. 4a). -/
noncomputable def cbfQPObjective (π_nom : E → U_type) (x : E) (u : U_type) : ℝ :=
  (1 / 2 : ℝ) * ‖u - π_nom x‖ ^ 2

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cbfQPObjective_def (π_nom : E → U_type) (x : E) (u : U_type) :
    cbfQPObjective π_nom x u = (1 / 2 : ℝ) * ‖u - π_nom x‖ ^ 2 := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp, grind =]
theorem cbfQPObjective_apply (π_nom : E → U_type) (x : E) (u : U_type) :
    cbfQPObjective π_nom x u = (1 / 2 : ℝ) * ‖u - π_nom x‖ ^ 2 := by rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cbfQPObjective_nonneg (π_nom : E → U_type) (x : E) (u : U_type) :
    0 ≤ cbfQPObjective π_nom x u := by
  rw [cbfQPObjective_apply]; positivity

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem cbfQPObjective_self (π_nom : E → U_type) (x : E) :
    cbfQPObjective π_nom x (π_nom x) = 0 := by
  simp

/-- For control-affine nominal dynamics $\bar{f}(x, u) = f_0(x) + g(x) u$ (Eq. 4b), the directional
derivative $\nabla B(x)^\top (f_0(x) + g(x) u)$ splits affinely in `u`. -/
theorem fderiv_controlAffine_nominal [NormedSpace ℝ U_type]
    (B : E → ℝ) (f₀ : E → E) (g : E → (U_type →L[ℝ] E)) (x : E) (u : U_type) :
    fderiv ℝ B x (f₀ x + g x u) = fderiv ℝ B x (f₀ x) + ((fderiv ℝ B x).comp (g x)) u := by
  rw [map_add, ContinuousLinearMap.comp_apply]

/-- A control `uStar` is a **CBF-QP minimizer** at state `x` (Eq. 4) if it is feasible and
minimizes $\frac{1}{2} \|u - \pi_{\mathrm{nom}}(x)\|^2$ over `cbfQPFeasibleSet`. -/
def IsCBFQPMinimizer (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (α : ℝ → ℝ) (π_nom : E → U_type) (x : E) (uStar : U_type) : Prop :=
  uStar ∈ cbfQPFeasibleSet f U B α x ∧
    ∀ u ∈ cbfQPFeasibleSet f U B α x, cbfQPObjective π_nom x uStar ≤ cbfQPObjective π_nom x u

theorem isCBFQPMinimizer_def (f : E → U_type → D_type → E) (U : Set U_type)
    (B : E → ℝ) (α : ℝ → ℝ) (π_nom : E → U_type) (x : E) (uStar : U_type) :
    IsCBFQPMinimizer f U B α π_nom x uStar =
      (uStar ∈ cbfQPFeasibleSet f U B α x ∧
        ∀ u ∈ cbfQPFeasibleSet f U B α x,
          cbfQPObjective π_nom x uStar ≤ cbfQPObjective π_nom x u) := by rfl

@[grind =]
theorem isCBFQPMinimizer_iff {f : E → U_type → D_type → E} {U : Set U_type}
    {B : E → ℝ} {α : ℝ → ℝ} {π_nom : E → U_type} {x : E} {uStar : U_type} :
    IsCBFQPMinimizer f U B α π_nom x uStar ↔
      uStar ∈ cbfQPFeasibleSet f U B α x ∧
        ∀ u ∈ cbfQPFeasibleSet f U B α x,
          cbfQPObjective π_nom x uStar ≤ cbfQPObjective π_nom x u := Iff.rfl

/-- If the nominal command `π_nom x` already satisfies the CBF constraint (4b), then `π_nom x` is
an exact CBF-QP minimizer with objective value `0`. -/
theorem isCBFQPMinimizer_nominal_of_mem {f : E → U_type → D_type → E} {U : Set U_type}
    {B : E → ℝ} {α : ℝ → ℝ} {π_nom : E → U_type} {x : E}
    (hmem : π_nom x ∈ cbfQPFeasibleSet f U B α x) :
    IsCBFQPMinimizer f U B α π_nom x (π_nom x) :=
  ⟨hmem, fun u _ ↦ by rw [cbfQPObjective_self]; exact cbfQPObjective_nonneg π_nom x u⟩

end ControlBarrierFunctions

end Papers.arxiv_2609_28364
