module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Wendland, Nicolas Freitag, Maik
   Kschischo, "Observable Neural ODEs for Identifiable Causal Forecasting in Continuous Time",
   arXiv:2604.26070 (v3), https://arxiv.org/abs/2604.26070. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Continuous-Time State-Space Models and Uniform Observability

This module formalizes the deterministic controlled continuous-time state-space model,
Grönwall stability and uniqueness under Lipschitz dynamics, uniform observability on an open
state domain, existence of state-reconstruction functionals from output trajectories, and the
necessity of observability for causal identifiability under time-varying interventions. All
results are proved unconditionally under standard Lean axioms.

## Main declarations

- `IsControlledTrajectory`: predicate asserting that `z : ℝ → Ez` solves `ż(t) = f(z(t), a(t))`
  on `[t₀, t₀ + T]` in the sense of `HasDerivWithinAt`.
- `outputTrajectory`: observed output path `t ↦ h (z t)` induced by measurement map `h`.
- `trajectory_norm_sub_le_of_lipschitz` and `trajectory_eq_of_lipschitz`: Grönwall stability
  and uniqueness of controlled trajectories under `LipschitzOnWith` vector fields.
- `UniformlyObservable`: Definition 3.1 (`\label{def:observability}`), requiring initial-state
  injectivity of the control-to-output map over positive horizons `[0, T]` inside an open set `U`.
- `UniformlyObservable.trajectory_eqOn_of_lipschitz` and
  `exists_stateReconstruction_of_uniformlyObservable`: equality of full trajectories and
  existence of initial- and terminal-state reconstruction functionals under uniform observability
  and Lipschitz dynamics.
- `CausalIdentifiabilityObstruction`, `not_identifiable_of_output_eq_on`,
  `not_identifiable_of_history_determined`, and
  `exists_unobservable_linear_system_nonidentifiable`: necessity of observability for causal
  forecasting identifiability and an explicit two-dimensional bilinear counterexample.

## Source correspondence

- Equation `\eqref{eq:dssm}` (Section 3.1 of `arXiv:2604.26070v3`): `IsControlledTrajectory`,
  `outputTrajectory`, `trajectory_norm_sub_le_of_lipschitz`, `trajectory_eq_of_lipschitz`.
- Definition 3.1 (`\label{def:observability}`, Section 3.1 of `arXiv:2604.26070v3`):
  `UniformlyObservable`, `UniformlyObservable.trajectory_eqOn_of_lipschitz`,
  `exists_stateReconstruction_of_uniformlyObservable`.
- Section 1 and Section 4.1 (`arXiv:2604.26070v3`): `CausalIdentifiabilityObstruction`,
  `not_identifiable_of_output_eq_on`, `not_identifiable_of_history_determined`,
  `exists_unobservable_linear_system_nonidentifiable`.
-/

public section

namespace Papers.arxiv_2604_26070

/-! ### Controlled continuous-time state-space trajectories -/

/-- A trajectory `z : ℝ → Ez` is a controlled state trajectory of `ż(t) = f(z(t), a(t))` on
`[t₀, t₀ + T]` if `0 ≤ T` and `z` has derivative `f (z t) (a t)` within `Set.Icc t₀ (t₀ + T)`
at every `t ∈ Set.Icc t₀ (t₀ + T)`. -/
def IsControlledTrajectory {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (a : ℝ → Ea) (z : ℝ → Ez) (t₀ T : ℝ) : Prop :=
  0 ≤ T ∧ ∀ t ∈ Set.Icc t₀ (t₀ + T),
    HasDerivWithinAt z (f (z t) (a t)) (Set.Icc t₀ (t₀ + T)) t

/-- Definitional unfolding of `IsControlledTrajectory`. -/
theorem isControlledTrajectory_def {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (a : ℝ → Ea) (z : ℝ → Ez) (t₀ T : ℝ) :
    IsControlledTrajectory f a z t₀ T ↔
      0 ≤ T ∧ ∀ t ∈ Set.Icc t₀ (t₀ + T),
        HasDerivWithinAt z (f (z t) (a t)) (Set.Icc t₀ (t₀ + T)) t :=
  Iff.rfl

/-- Simplification lemma for `IsControlledTrajectory`. -/
@[simp]
theorem isControlledTrajectory_iff {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T : ℝ} :
    IsControlledTrajectory f a z t₀ T ↔
      0 ≤ T ∧ ∀ t ∈ Set.Icc t₀ (t₀ + T),
        HasDerivWithinAt z (f (z t) (a t)) (Set.Icc t₀ (t₀ + T)) t :=
  Iff.rfl

/-- A trajectory with global derivative `f (z t) (a t)` at every `t ∈ [t₀, t₀ + T]` (`0 ≤ T`)
is a controlled trajectory on `[t₀, t₀ + T]`. -/
theorem IsControlledTrajectory.of_hasDerivAt {Ez Ea : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T : ℝ}
    (hT : 0 ≤ T) (hz : ∀ t ∈ Set.Icc t₀ (t₀ + T), HasDerivAt z (f (z t) (a t)) t) :
    IsControlledTrajectory f a z t₀ T :=
  ⟨hT, fun t ht ↦ (hz t ht).hasDerivWithinAt⟩

/-- A controlled trajectory on `[t₀, t₀ + T]` has non-negative horizon `0 ≤ T`. -/
theorem IsControlledTrajectory.nonneg {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T : ℝ}
    (hz : IsControlledTrajectory f a z t₀ T) : 0 ≤ T :=
  hz.1

/-- Pointwise derivative condition along a controlled trajectory. -/
theorem IsControlledTrajectory.hasDerivWithinAt {Ez Ea : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T t : ℝ}
    (hz : IsControlledTrajectory f a z t₀ T) (ht : t ∈ Set.Icc t₀ (t₀ + T)) :
    HasDerivWithinAt z (f (z t) (a t)) (Set.Icc t₀ (t₀ + T)) t :=
  hz.2 t ht

/-- Every controlled trajectory is continuous on `[t₀, t₀ + T]`. -/
theorem IsControlledTrajectory.continuousOn {Ez Ea : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T : ℝ}
    (hz : IsControlledTrajectory f a z t₀ T) :
    ContinuousOn z (Set.Icc t₀ (t₀ + T)) :=
  fun t ht ↦ (hz.2 t ht).continuousWithinAt

/-- Restricting the domain of differentiation from `[t₀, t₀ + T]` to `[t, ∞)` for `t < t₀ + T`. -/
theorem IsControlledTrajectory.hasDerivWithinAt_Ici {Ez Ea : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T t : ℝ}
    (hz : IsControlledTrajectory f a z t₀ T) (ht : t ∈ Set.Ico t₀ (t₀ + T)) :
    HasDerivWithinAt z (f (z t) (a t)) (Set.Ici t) t := by
  refine (hz.2 t ⟨ht.1, le_of_lt ht.2⟩).mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Set.Iio (t₀ + T), isOpen_Iio, ht.2, ?_⟩
  exact fun s hs ↦ ⟨le_trans ht.1 hs.2, le_of_lt hs.1⟩

/-- Shifting a controlled trajectory on `[t₀, t₀ + T]` to the initial-value interval `[0, T]`. -/
theorem IsControlledTrajectory.shift {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z : ℝ → Ez} {t₀ T : ℝ}
    (hz : IsControlledTrajectory f a z t₀ T) :
    IsControlledTrajectory f (fun τ ↦ a (t₀ + τ)) (fun τ ↦ z (t₀ + τ)) 0 T := by
  refine ⟨hz.1, fun τ hτ ↦ ?_⟩
  rw [zero_add] at hτ
  have hmem : t₀ + τ ∈ Set.Icc t₀ (t₀ + T) := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmaps : Set.MapsTo (fun s : ℝ ↦ t₀ + s) (Set.Icc 0 T) (Set.Icc t₀ (t₀ + T)) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hlin : HasDerivWithinAt (fun s : ℝ ↦ t₀ + s) 1 (Set.Icc 0 T) τ :=
    ((hasDerivAt_id τ).const_add t₀).hasDerivWithinAt
  have hcomp := (hz.2 (t₀ + τ) hmem).scomp τ hlin hmaps
  rw [zero_add]
  rw [one_smul] at hcomp
  exact hcomp

/-- The observed output trajectory `t ↦ h (z t)` produced by measurement function `h`. -/
def outputTrajectory {Ez Ey : Type*} (h : Ez → Ey) (z : ℝ → Ez) (t : ℝ) : Ey :=
  h (z t)

/-- Function-level definitional identity for `outputTrajectory`. -/
theorem outputTrajectory_def {Ez Ey : Type*} (h : Ez → Ey) (z : ℝ → Ez) :
    outputTrajectory h z = fun t ↦ h (z t) := by
  rfl

/-- Pointwise evaluation of `outputTrajectory`. -/
@[simp]
theorem outputTrajectory_apply {Ez Ey : Type*} (h : Ez → Ey) (z : ℝ → Ez) (t : ℝ) :
    outputTrajectory h z t = h (z t) := by
  rfl

/-! ### Grönwall stability and uniqueness under Lipschitz dynamics -/

/-- Grönwall stability bound for two controlled state trajectories sharing the same control path
`a` inside a domain `U` on which `x ↦ f x (a t)` is uniformly `L`-Lipschitz. -/
theorem trajectory_norm_sub_le_of_lipschitz
    {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z₁ z₂ : ℝ → Ez} {U : Set Ez} {L : NNReal} {t₀ T : ℝ}
    (hLip : ∀ t ∈ Set.Icc t₀ (t₀ + T), LipschitzOnWith L (fun x ↦ f x (a t)) U)
    (hz₁ : IsControlledTrajectory f a z₁ t₀ T)
    (hz₂ : IsControlledTrajectory f a z₂ t₀ T)
    (hU₁ : Set.MapsTo z₁ (Set.Icc t₀ (t₀ + T)) U)
    (hU₂ : Set.MapsTo z₂ (Set.Icc t₀ (t₀ + T)) U) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T),
      ‖z₁ t - z₂ t‖ ≤ ‖z₁ t₀ - z₂ t₀‖ * Real.exp ((L : ℝ) * (t - t₀)) := by
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem
    (fun s hs ↦ hLip s ⟨hs.1, le_of_lt hs.2⟩)
    hz₁.continuousOn
    (fun s hs ↦ hz₁.hasDerivWithinAt_Ici hs)
    (fun s hs ↦ hU₁ ⟨hs.1, le_of_lt hs.2⟩)
    hz₂.continuousOn
    (fun s hs ↦ hz₂.hasDerivWithinAt_Ici hs)
    (fun s hs ↦ hU₂ ⟨hs.1, le_of_lt hs.2⟩)
    (by rw [dist_eq_norm]) t ht
  rwa [dist_eq_norm] at hdist

/-- Uniqueness of controlled state trajectories with identical initial state under `LipschitzOnWith`
dynamics on `U`. -/
theorem trajectory_eq_of_lipschitz
    {Ez Ea : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {a : ℝ → Ea} {z₁ z₂ : ℝ → Ez} {U : Set Ez} {L : NNReal} {t₀ T : ℝ}
    (hLip : ∀ t ∈ Set.Icc t₀ (t₀ + T), LipschitzOnWith L (fun x ↦ f x (a t)) U)
    (hz₁ : IsControlledTrajectory f a z₁ t₀ T)
    (hz₂ : IsControlledTrajectory f a z₂ t₀ T)
    (hU₁ : Set.MapsTo z₁ (Set.Icc t₀ (t₀ + T)) U)
    (hU₂ : Set.MapsTo z₂ (Set.Icc t₀ (t₀ + T)) U)
    (hinit : z₁ t₀ = z₂ t₀) :
    Set.EqOn z₁ z₂ (Set.Icc t₀ (t₀ + T)) := by
  intro t ht
  have hbound := trajectory_norm_sub_le_of_lipschitz hLip hz₁ hz₂ hU₁ hU₂ t ht
  rw [hinit, sub_self, norm_zero, zero_mul] at hbound
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hbound)

/-! ### Uniform observability and state reconstruction -/

/-- Definition 3.1 (`\label{def:observability}`, Section 3.1): the state-space model `(f, h)` is
uniformly observable on an open set `U` if for every positive horizon `T > 0` and every control
path `a`, any two controlled trajectories in `U` with identical output trajectories on `[0, T]`
must share the same initial state `z₁ 0 = z₂ 0`. -/
def UniformlyObservable {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (h : Ez → Ey) (U : Set Ez) : Prop :=
  IsOpen U ∧ ∀ (T : ℝ), 0 < T → ∀ (a : ℝ → Ea) (z₁ z₂ : ℝ → Ez),
    IsControlledTrajectory f a z₁ 0 T →
    IsControlledTrajectory f a z₂ 0 T →
    Set.MapsTo z₁ (Set.Icc 0 T) U →
    Set.MapsTo z₂ (Set.Icc 0 T) U →
    (∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) →
    z₁ 0 = z₂ 0

/-- Definitional unfolding of `UniformlyObservable`. -/
theorem uniformlyObservable_def {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (h : Ez → Ey) (U : Set Ez) :
    UniformlyObservable f h U ↔
      IsOpen U ∧ ∀ (T : ℝ), 0 < T → ∀ (a : ℝ → Ea) (z₁ z₂ : ℝ → Ez),
        IsControlledTrajectory f a z₁ 0 T →
        IsControlledTrajectory f a z₂ 0 T →
        Set.MapsTo z₁ (Set.Icc 0 T) U →
        Set.MapsTo z₂ (Set.Icc 0 T) U →
        (∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) →
        z₁ 0 = z₂ 0 :=
  Iff.rfl

/-- Simplification lemma for `UniformlyObservable`. -/
@[simp]
theorem uniformlyObservable_iff {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez} :
    UniformlyObservable f h U ↔
      IsOpen U ∧ ∀ (T : ℝ), 0 < T → ∀ (a : ℝ → Ea) (z₁ z₂ : ℝ → Ez),
        IsControlledTrajectory f a z₁ 0 T →
        IsControlledTrajectory f a z₂ 0 T →
        Set.MapsTo z₁ (Set.Icc 0 T) U →
        Set.MapsTo z₂ (Set.Icc 0 T) U →
        (∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) →
        z₁ 0 = z₂ 0 :=
  Iff.rfl

/-- A uniformly observable domain `U` is open. -/
theorem UniformlyObservable.isOpen {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez}
    (hObs : UniformlyObservable f h U) : IsOpen U :=
  hObs.1

/-- Uniform observability restricts to any open subset `V ⊆ U`. -/
theorem UniformlyObservable.mono_domain {Ez Ea Ey : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {h : Ez → Ey} {U V : Set Ez}
    (hObs : UniformlyObservable f h U) (hV : IsOpen V) (hVU : V ⊆ U) :
    UniformlyObservable f h V :=
  ⟨hV, fun T hT a z₁ z₂ hz₁ hz₂ hV₁ hV₂ hy ↦
    hObs.2 T hT a z₁ z₂ hz₁ hz₂ (hV₁.mono_right hVU) (hV₂.mono_right hVU) hy⟩

/-- Initial-state equality from output agreement under uniform observability. -/
theorem UniformlyObservable.initial_eq {Ez Ea Ey : Type*} [NormedAddCommGroup Ez]
    [NormedSpace ℝ Ez] {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez}
    (hObs : UniformlyObservable f h U) {T : ℝ} (hT : 0 < T)
    (a : ℝ → Ea) (z₁ z₂ : ℝ → Ez)
    (hz₁ : IsControlledTrajectory f a z₁ 0 T)
    (hz₂ : IsControlledTrajectory f a z₂ 0 T)
    (hU₁ : Set.MapsTo z₁ (Set.Icc 0 T) U)
    (hU₂ : Set.MapsTo z₂ (Set.Icc 0 T) U)
    (hy : ∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) :
    z₁ 0 = z₂ 0 :=
  hObs.2 T hT a z₁ z₂ hz₁ hz₂ hU₁ hU₂ hy

/-- Under uniform observability and Lipschitz dynamics on `U`, equal output trajectories on
`[0, T]` (`0 < T`) imply equality of the entire latent trajectories on `[0, T]`. -/
theorem UniformlyObservable.trajectory_eqOn_of_lipschitz
    {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez} {L : NNReal} {T : ℝ}
    (hObs : UniformlyObservable f h U) (hT : 0 < T)
    {a : ℝ → Ea} {z₁ z₂ : ℝ → Ez}
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun x ↦ f x (a t)) U)
    (hz₁ : IsControlledTrajectory f a z₁ 0 T)
    (hz₂ : IsControlledTrajectory f a z₂ 0 T)
    (hU₁ : Set.MapsTo z₁ (Set.Icc 0 T) U)
    (hU₂ : Set.MapsTo z₂ (Set.Icc 0 T) U)
    (hy : ∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) :
    Set.EqOn z₁ z₂ (Set.Icc 0 T) := by
  have hinit : z₁ 0 = z₂ 0 := hObs.initial_eq hT a z₁ z₂ hz₁ hz₂ hU₁ hU₂ hy
  have hLip' : ∀ t ∈ Set.Icc 0 (0 + T), LipschitzOnWith L (fun x ↦ f x (a t)) U := by
    simpa only [zero_add] using hLip
  have hU₁' : Set.MapsTo z₁ (Set.Icc 0 (0 + T)) U := by simpa only [zero_add] using hU₁
  have hU₂' : Set.MapsTo z₂ (Set.Icc 0 (0 + T)) U := by simpa only [zero_add] using hU₂
  have heq := trajectory_eq_of_lipschitz (t₀ := 0) (T := T) hLip' hz₁ hz₂ hU₁' hU₂' hinit
  simpa only [zero_add] using heq

/-- Under uniform observability and Lipschitz dynamics on `U`, equal output trajectories on
`[0, T]` (`0 < T`) imply equality of the terminal latent states `z₁ T = z₂ T`. -/
theorem UniformlyObservable.terminal_eq_of_lipschitz
    {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez} {L : NNReal} {T : ℝ}
    (hObs : UniformlyObservable f h U) (hT : 0 < T)
    {a : ℝ → Ea} {z₁ z₂ : ℝ → Ez}
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun x ↦ f x (a t)) U)
    (hz₁ : IsControlledTrajectory f a z₁ 0 T)
    (hz₂ : IsControlledTrajectory f a z₂ 0 T)
    (hU₁ : Set.MapsTo z₁ (Set.Icc 0 T) U)
    (hU₂ : Set.MapsTo z₂ (Set.Icc 0 T) U)
    (hy : ∀ t ∈ Set.Icc 0 T, outputTrajectory h z₁ t = outputTrajectory h z₂ t) :
    z₁ T = z₂ T :=
  hObs.trajectory_eqOn_of_lipschitz hT hLip hz₁ hz₂ hU₁ hU₂ hy ⟨le_of_lt hT, le_rfl⟩

/-- Existence of initial-state and terminal-state reconstruction functionals `Φ, Ψ : (ℝ → Ey) → Ez`
on `[0, T]` (`0 < T`) for any uniformly observable Lipschitz controlled state-space model. -/
theorem exists_stateReconstruction_of_uniformlyObservable
    {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez] [Nonempty Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {U : Set Ez} {L : NNReal} {T : ℝ}
    (hObs : UniformlyObservable f h U) (hT : 0 < T)
    {a : ℝ → Ea}
    (hLip : ∀ t ∈ Set.Icc 0 T, LipschitzOnWith L (fun x ↦ f x (a t)) U) :
    ∃ Φ Ψ : (ℝ → Ey) → Ez,
      ∀ z : ℝ → Ez,
        IsControlledTrajectory f a z 0 T →
        Set.MapsTo z (Set.Icc 0 T) U →
        Φ (outputTrajectory h z) = z 0 ∧ Ψ (outputTrajectory h z) = z T := by
  classical
  let P (y : ℝ → Ey) (z : ℝ → Ez) : Prop :=
    IsControlledTrajectory f a z 0 T ∧ Set.MapsTo z (Set.Icc 0 T) U ∧ outputTrajectory h z = y
  let z₀ : Ez := Classical.arbitrary Ez
  refine ⟨fun y ↦ if hy : ∃ z, P y z then hy.choose 0 else z₀,
    fun y ↦ if hy : ∃ z, P y z then hy.choose T else z₀, ?_⟩
  intro z hz hU
  have hy : ∃ z', P (outputTrajectory h z) z' := ⟨z, hz, hU, rfl⟩
  dsimp only
  split_ifs
  obtain ⟨hz', hU', hout⟩ := hy.choose_spec
  have heq : Set.EqOn hy.choose z (Set.Icc 0 T) :=
    hObs.trajectory_eqOn_of_lipschitz hT hLip hz' hz hU' hU fun t _ ↦ congr_fun hout t
  exact ⟨heq ⟨le_rfl, le_of_lt hT⟩, heq ⟨le_of_lt hT, le_rfl⟩⟩

/-! ### Necessity of observability for causal identifiability -/

/-- Witness of a causal identifiability obstruction across decision time `t_c` and forecast
horizon `s`: two historical controlled trajectories `z₁, z₂` under control `a` produce identical
outputs on `[0, t_c]`, yet their continuous post-intervention continuations `z₁', z₂'` under
counterfactual control `a'` produce distinct outcomes at `t_c + s`. -/
structure CausalIdentifiabilityObstruction
    {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    (f : Ez → Ea → Ez) (h : Ez → Ey) (t_c s : ℝ) (a a' : ℝ → Ea) : Type _ where
  /-- First historical latent trajectory on `[0, t_c]`. -/
  z₁ : ℝ → Ez
  /-- Second historical latent trajectory on `[0, t_c]`. -/
  z₂ : ℝ → Ez
  /-- First post-intervention latent continuation on `[t_c, t_c + s]`. -/
  z₁' : ℝ → Ez
  /-- Second post-intervention latent continuation on `[t_c, t_c + s]`. -/
  z₂' : ℝ → Ez
  /-- `z₁` is a controlled trajectory under `a` on `[0, t_c]`. -/
  hz₁ : IsControlledTrajectory f a z₁ 0 t_c
  /-- `z₂` is a controlled trajectory under `a` on `[0, t_c]`. -/
  hz₂ : IsControlledTrajectory f a z₂ 0 t_c
  /-- `z₁` and `z₂` produce identical outputs throughout `[0, t_c]`. -/
  hy : ∀ t ∈ Set.Icc 0 t_c, outputTrajectory h z₁ t = outputTrajectory h z₂ t
  /-- `z₁'` is a controlled trajectory under `a'` on `[t_c, t_c + s]`. -/
  hz₁' : IsControlledTrajectory f a' z₁' t_c s
  /-- `z₂'` is a controlled trajectory under `a'` on `[t_c, t_c + s]`. -/
  hz₂' : IsControlledTrajectory f a' z₂' t_c s
  /-- Continuous state gluing of the first trajectory at `t_c`. -/
  hinit₁ : z₁' t_c = z₁ t_c
  /-- Continuous state gluing of the second trajectory at `t_c`. -/
  hinit₂ : z₂' t_c = z₂ t_c
  /-- Distinct counterfactual outputs at `t_c + s`. -/
  hne : outputTrajectory h z₁' (t_c + s) ≠ outputTrajectory h z₂' (t_c + s)

/-- Any forecasting functional `F` taking the observed output restriction on `[0, t_c]` cannot
recover two distinct counterfactual outcomes produced by trajectories with identical outputs on
`[0, t_c]`. -/
theorem not_identifiable_of_output_eq_on
    {Ez Ea Ey : Type*} {h : Ez → Ey} {t_c s : ℝ} {a a' : ℝ → Ea}
    {z₁ z₂ z₁' z₂' : ℝ → Ez}
    (hy : ∀ t ∈ Set.Icc 0 t_c, outputTrajectory h z₁ t = outputTrajectory h z₂ t)
    (hne : outputTrajectory h z₁' (t_c + s) ≠ outputTrajectory h z₂' (t_c + s))
    (F : (ℝ → Ea) → (Set.Icc 0 t_c → Ey) → (ℝ → Ea) → Ey) :
    ¬ (F a ((Set.Icc 0 t_c).domRestrict (outputTrajectory h z₁)) a' =
         outputTrajectory h z₁' (t_c + s) ∧
       F a ((Set.Icc 0 t_c).domRestrict (outputTrajectory h z₂)) a' =
         outputTrajectory h z₂' (t_c + s)) := by
  rintro ⟨hF₁, hF₂⟩
  have hrest :
      (Set.Icc 0 t_c).domRestrict (outputTrajectory h z₁) =
        (Set.Icc 0 t_c).domRestrict (outputTrajectory h z₂) := by
    ext t
    exact hy t t.2
  apply hne
  rw [← hF₁, ← hF₂, hrest]

/-- Any history-determined forecasting functional `F : (ℝ → Ea) → (ℝ → Ey) → (ℝ → Ea) → Ey`
depending only on `(a, y|_{[0, t_c]}, a')` cannot identify both post-intervention outcomes when
two trajectories share outputs on `[0, t_c]` but diverge at `t_c + s`. -/
theorem not_identifiable_of_history_determined
    {Ez Ea Ey : Type*} {h : Ez → Ey} {t_c s : ℝ} {a a' : ℝ → Ea}
    {z₁ z₂ z₁' z₂' : ℝ → Ez}
    (hy : ∀ t ∈ Set.Icc 0 t_c, outputTrajectory h z₁ t = outputTrajectory h z₂ t)
    (hne : outputTrajectory h z₁' (t_c + s) ≠ outputTrajectory h z₂' (t_c + s))
    (F : (ℝ → Ea) → (ℝ → Ey) → (ℝ → Ea) → Ey)
    (hHist : ∀ y₁ y₂ : ℝ → Ey, (∀ t ∈ Set.Icc 0 t_c, y₁ t = y₂ t) → F a y₁ a' = F a y₂ a') :
    ¬ (F a (outputTrajectory h z₁) a' = outputTrajectory h z₁' (t_c + s) ∧
       F a (outputTrajectory h z₂) a' = outputTrajectory h z₂' (t_c + s)) := by
  rintro ⟨hF₁, hF₂⟩
  apply hne
  rw [← hF₁, ← hF₂]
  exact hHist (outputTrajectory h z₁) (outputTrajectory h z₂) hy

/-- A `CausalIdentifiabilityObstruction` precludes causal identification by any history-determined
forecasting functional. -/
theorem CausalIdentifiabilityObstruction.not_identifiable
    {Ez Ea Ey : Type*} [NormedAddCommGroup Ez] [NormedSpace ℝ Ez]
    {f : Ez → Ea → Ez} {h : Ez → Ey} {t_c s : ℝ} {a a' : ℝ → Ea}
    (obs : CausalIdentifiabilityObstruction f h t_c s a a')
    (F : (ℝ → Ea) → (ℝ → Ey) → (ℝ → Ea) → Ey)
    (hHist : ∀ y₁ y₂ : ℝ → Ey, (∀ t ∈ Set.Icc 0 t_c, y₁ t = y₂ t) → F a y₁ a' = F a y₂ a') :
    ¬ (F a (outputTrajectory h obs.z₁) a' = outputTrajectory h obs.z₁' (t_c + s) ∧
       F a (outputTrajectory h obs.z₂) a' = outputTrajectory h obs.z₂' (t_c + s)) :=
  not_identifiable_of_history_determined obs.hy obs.hne F hHist

/-! ### Explicit two-dimensional unobservable non-identifiable system -/

/-- Two-dimensional bilinear controlled drift `f(z₁, z₂, a) = (z₂ * a, 0)` on `Fin 2 → ℝ`.
Under `a = 0`, the unobserved second coordinate `z₂` has zero effect on the observed first
coordinate `z₁`, whereas under `a' = 1` it drives linear growth `ż₁ = z₂`. -/
def bilinearUnobservableDrift (z : Fin 2 → ℝ) (a : ℝ) : Fin 2 → ℝ :=
  ![z 1 * a, 0]

/-- Projection onto the observed first coordinate `h(z₁, z₂) = z₁`. -/
def firstCoordObservation (z : Fin 2 → ℝ) : ℝ :=
  z 0

/-- Pointwise evaluation of `bilinearUnobservableDrift`. -/
@[simp]
theorem bilinearUnobservableDrift_apply (z : Fin 2 → ℝ) (a : ℝ) :
    bilinearUnobservableDrift z a = ![z 1 * a, 0] := by
  rfl

/-- Pointwise evaluation of `firstCoordObservation`. -/
@[simp]
theorem firstCoordObservation_apply (z : Fin 2 → ℝ) :
    firstCoordObservation z = z 0 := by
  rfl

private theorem hasDerivAt_const_pair (c₁ c₂ t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ (![c₁, c₂] : Fin 2 → ℝ)) (![0, 0] : Fin 2 → ℝ) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const t c₁
  · exact hasDerivAt_const t c₂

private theorem hasDerivAt_linear_pair (c t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (![c * (τ - 1), c] : Fin 2 → ℝ)) (![c, 0] : Fin 2 → ℝ) t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · simpa using ((hasDerivAt_id t).sub_const 1).const_mul c
  · exact hasDerivAt_const t c

/-- Concrete two-dimensional counterexample showing that without uniform observability, causal
forecasting under interventions is non-identifiable:
1. `(bilinearUnobservableDrift, firstCoordObservation)` is not uniformly observable on `Set.univ`.
2. Initial states `(0, 1)` and `(0, 2)` generate controlled trajectories on `[0, 1]` under `a = 0`
   with identical observed outputs `0` throughout `[0, 1]`.
3. Under counterfactual control `a' = 1` on `[1, 2]`, their continuous extensions produce
   distinct outcomes `1 ≠ 2` at `t = 2`, so no history-determined forecasting functional `F` can
   identify the counterfactual outcome. -/
theorem exists_unobservable_linear_system_nonidentifiable :
    ∃ (f : (Fin 2 → ℝ) → ℝ → (Fin 2 → ℝ)) (h : (Fin 2 → ℝ) → ℝ),
      ¬ UniformlyObservable f h Set.univ ∧
      ∃ (z₁ z₂ z₁' z₂' : ℝ → (Fin 2 → ℝ)),
        z₁ 0 = ![0, 1] ∧
        z₂ 0 = ![0, 2] ∧
        IsControlledTrajectory f (fun _ ↦ 0) z₁ 0 1 ∧
        IsControlledTrajectory f (fun _ ↦ 0) z₂ 0 1 ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, outputTrajectory h z₁ t = 0) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, outputTrajectory h z₂ t = 0) ∧
        IsControlledTrajectory f (fun _ ↦ 1) z₁' 1 1 ∧
        IsControlledTrajectory f (fun _ ↦ 1) z₂' 1 1 ∧
        z₁' 1 = z₁ 1 ∧
        z₂' 1 = z₂ 1 ∧
        outputTrajectory h z₁' (1 + 1) = 1 ∧
        outputTrajectory h z₂' (1 + 1) = 2 ∧
        ∀ (F : (ℝ → ℝ) → (ℝ → ℝ) → (ℝ → ℝ) → ℝ),
          (∀ y₁ y₂ : ℝ → ℝ,
            (∀ t ∈ Set.Icc (0 : ℝ) 1, y₁ t = y₂ t) →
            F (fun _ ↦ 0) y₁ (fun _ ↦ 1) = F (fun _ ↦ 0) y₂ (fun _ ↦ 1)) →
          ¬ (F (fun _ ↦ 0) (outputTrajectory h z₁) (fun _ ↦ 1) =
               outputTrajectory h z₁' (1 + 1) ∧
             F (fun _ ↦ 0) (outputTrajectory h z₂) (fun _ ↦ 1) =
               outputTrajectory h z₂' (1 + 1)) := by
  let f := bilinearUnobservableDrift
  let h := firstCoordObservation
  let z₁ : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 1]
  let z₂ : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 2]
  let z₁' : ℝ → (Fin 2 → ℝ) := fun t ↦ ![1 * (t - 1), 1]
  let z₂' : ℝ → (Fin 2 → ℝ) := fun t ↦ ![2 * (t - 1), 2]
  have hz₁_traj : IsControlledTrajectory f (fun _ ↦ 0) z₁ 0 1 := by
    refine ⟨zero_le_one, fun t _ ↦ ?_⟩
    have hderiv : f (z₁ t) 0 = ![0, 0] := by
      ext i
      fin_cases i <;> simp [f, z₁]
    rw [hderiv]
    exact (hasDerivAt_const_pair 0 1 t).hasDerivWithinAt
  have hz₂_traj : IsControlledTrajectory f (fun _ ↦ 0) z₂ 0 1 := by
    refine ⟨zero_le_one, fun t _ ↦ ?_⟩
    have hderiv : f (z₂ t) 0 = ![0, 0] := by
      ext i
      fin_cases i <;> simp [f, z₂]
    rw [hderiv]
    exact (hasDerivAt_const_pair 0 2 t).hasDerivWithinAt
  have hy₁ : ∀ t ∈ Set.Icc (0 : ℝ) 1, outputTrajectory h z₁ t = 0 := fun _ _ ↦ rfl
  have hy₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, outputTrajectory h z₂ t = 0 := fun _ _ ↦ rfl
  have hnot_obs : ¬ UniformlyObservable f h Set.univ := by
    intro hObs
    have heq := hObs.initial_eq zero_lt_one (fun _ ↦ 0) z₁ z₂ hz₁_traj hz₂_traj
      (Set.mapsTo_univ _ _) (Set.mapsTo_univ _ _)
      (fun t ht ↦ (hy₁ t ht).trans (hy₂ t ht).symm)
    have h1 := congr_fun heq 1
    simp [z₁, z₂] at h1
  have hz₁'_traj : IsControlledTrajectory f (fun _ ↦ 1) z₁' 1 1 := by
    refine ⟨zero_le_one, fun t _ ↦ ?_⟩
    have hderiv : f (z₁' t) 1 = ![1, 0] := by
      ext i
      fin_cases i <;> simp [f, z₁']
    rw [hderiv]
    exact (hasDerivAt_linear_pair 1 t).hasDerivWithinAt
  have hz₂'_traj : IsControlledTrajectory f (fun _ ↦ 1) z₂' 1 1 := by
    refine ⟨zero_le_one, fun t _ ↦ ?_⟩
    have hderiv : f (z₂' t) 1 = ![2, 0] := by
      ext i
      fin_cases i <;> simp [f, z₂']
    rw [hderiv]
    exact (hasDerivAt_linear_pair 2 t).hasDerivWithinAt
  have hinit₁ : z₁' 1 = z₁ 1 := by
    ext i
    fin_cases i <;> simp [z₁, z₁']
  have hinit₂ : z₂' 1 = z₂ 1 := by
    ext i
    fin_cases i <;> simp [z₂, z₂']
  have hout₁ : outputTrajectory h z₁' (1 + 1) = 1 := by
    simp [h, z₁']
  have hout₂ : outputTrajectory h z₂' (1 + 1) = 2 := by
    simp [h, z₂']
  refine ⟨f, h, hnot_obs, z₁, z₂, z₁', z₂', rfl, rfl, hz₁_traj, hz₂_traj, hy₁, hy₂,
    hz₁'_traj, hz₂'_traj, hinit₁, hinit₂, hout₁, hout₂, ?_⟩
  intro F hHist
  exact not_identifiable_of_history_determined
    (fun t ht ↦ (hy₁ t ht).trans (hy₂ t ht).symm)
    (by rw [hout₁, hout₂]; norm_num) F hHist

end Papers.arxiv_2604_26070
