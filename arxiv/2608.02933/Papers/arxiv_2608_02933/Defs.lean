module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiguang Yu, Louis Shuo Wang, "From Flows to
   Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape", arXiv:2608.02933,
   https://arxiv.org/abs/2608.02933. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Analysis.ODE.CompactExit
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Autonomous Flows, Controlled Reachability, Attractors, and Intensity

Core dynamical and control-theoretic carriers and foundational lemmas for `arXiv:2608.02933`
(*From Flows to Maps: Sampling Laws for Attractor Intensity and Bounded-Noise Escape*):
forward-complete flows, compact containment, continuous/discrete attractors and basins,
$L^\infty$-controlled Carathéodory trajectories, reachable sets, intensities, the sampling basin
identity, step comparison functions $\alpha_h, \beta_h$, and skew-product cocycles.

## Main declarations

* `Papers.«arxiv-2608.02933».IsForwardComplete`, `Papers.«arxiv-2608.02933».forwardFlow`,
  `Papers.«arxiv-2608.02933».continuousOn_forwardFlow`
* `Papers.«arxiv-2608.02933».CompactlyContained`, `Papers.«arxiv-2608.02933».basin`,
  `Papers.«arxiv-2608.02933».IsAttractor`, `Papers.«arxiv-2608.02933».IsAttractor.isOpen_basin`
* `Papers.«arxiv-2608.02933».admissibleControls`, `Papers.«arxiv-2608.02933».controlledTrajectory`,
  `Papers.«arxiv-2608.02933».IsControlledTrajectoryOn`, `Papers.«arxiv-2608.02933».reachableSet`,
  `Papers.«arxiv-2608.02933».exactReachableSet`, `Papers.«arxiv-2608.02933».finiteReachableTube`,
  `Papers.«arxiv-2608.02933».continuousIntensityENNReal`,
  `Papers.«arxiv-2608.02933».continuousIntensity`
* `Papers.«arxiv-2608.02933».discreteBasin`, `Papers.«arxiv-2608.02933».IsDiscreteAttractor`,
  `Papers.«arxiv-2608.02933».discreteExactReachable`, `Papers.«arxiv-2608.02933».sampledIntensity`,
  `Papers.«arxiv-2608.02933».discreteReachableSet`, `Papers.«arxiv-2608.02933».discreteIntensity`,
  `Papers.«arxiv-2608.02933».discreteBasin_forwardFlow_eq_basin`,
  `Papers.«arxiv-2608.02933».alphaStep`, `Papers.«arxiv-2608.02933».betaStep`
* `Papers.«arxiv-2608.02933».IsNAControlledTrajectoryOn`,
  `Papers.«arxiv-2608.02933».naControlledTrajectory`, `Papers.«arxiv-2608.02933».naFlow`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`): `\label{eq:autonomous-system}`,
  `\label{def:attractor-basin}`, `\label{eq:controlled-system}`, `\label{eq:control-class}`,
  `\label{eq:exact-reachable-flow}`, `\label{eq:infinite-reachable-flow}`,
  `\label{def:continuous-intensity}`, `\label{def:discrete-intensity}`,
  `\label{lem:basin-identity}`, `\label{eq:alpha-h-definition}`, `\label{eq:beta-h-definition}`,
  `\label{subsec:skew-product-framework}`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Autonomous Forward-Complete Flows -/

section ForwardFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An autonomous vector field `f : E → E` is **forward complete** if every `x₀ : E` admits a
global forward ODE solution of $\dot{x} = f(x)$ on `[0, ∞)`. -/
def IsForwardComplete (f : E → E) : Prop :=
  ∀ x₀ : E, ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol f univ x₀ γ
theorem isForwardComplete_def (f : E → E) :
    IsForwardComplete f = ∀ x₀ : E, ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol f univ x₀ γ := rfl
@[simp, grind =] theorem isForwardComplete_iff {f : E → E} :
    IsForwardComplete f ↔ ∀ x₀ : E, ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol f univ x₀ γ := Iff.rfl

/-- Every globally Lipschitz vector field on a complete real normed space is forward complete. -/
theorem isForwardComplete_of_lipschitzWith [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) : IsForwardComplete f := fun x₀ ↦
  ⟨fun t ↦ TauCeti.flowOfLipschitz f hf t x₀, Flow.map_zero_apply _ x₀, fun _ _ ↦ trivial,
    fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hf x₀ t).hasDerivWithinAt⟩

/-- The **forward semiflow** `(t, x) ↦ forwardFlow f t x` of an autonomous vector field `f`. -/
def forwardFlow (f : E → E) (t : ℝ) (x : E) : E := by
  classical exact
    if h : ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol f univ x γ then h.choose (max t 0) else x

theorem forwardFlow_of_nonpos (f : E → E) {t : ℝ} (ht : t ≤ 0) (x : E) :
    forwardFlow f t x = x := by
  classical dsimp only [forwardFlow]; split_ifs with h
  · rw [max_eq_right ht, h.choose_spec.apply_zero]
  · rfl

@[simp, grind =] theorem forwardFlow_zero (f : E → E) (x : E) : forwardFlow f 0 x = x :=
  forwardFlow_of_nonpos f le_rfl x

/-- Under `IsForwardComplete f`, `t ↦ forwardFlow f t x` solves $\dot{x} = f(x)$ on `[0, ∞)`. -/
theorem isGlobalForwardODESol_forwardFlow {f : E → E} (hf : IsForwardComplete f) (x : E) :
    ODE.IsGlobalForwardODESol f univ x (fun t ↦ forwardFlow f t x) := by
  classical
  have h : ∃ γ : ℝ → E, ODE.IsGlobalForwardODESol f univ x γ := hf x
  refine h.choose_spec.congr fun t ht ↦ ?_
  dsimp only [forwardFlow]; split_ifs; exact congrArg h.choose (max_eq_left ht)

theorem hasDerivWithinAt_forwardFlow {f : E → E} (hf : IsForwardComplete f) (x : E) {t : ℝ}
    (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ forwardFlow f s x) (f (forwardFlow f t x)) (Ici 0) t :=
  (isGlobalForwardODESol_forwardFlow hf x).hasDerivWithinAt ht
theorem hasDerivAt_forwardFlow {f : E → E} (hf : IsForwardComplete f) (x : E) {t : ℝ}
    (ht : 0 < t) : HasDerivAt (fun s ↦ forwardFlow f s x) (f (forwardFlow f t x)) t :=
  (isGlobalForwardODESol_forwardFlow hf x).hasDerivAt ht
theorem continuousOn_forwardFlow_time {f : E → E} (hf : IsForwardComplete f) (x : E) :
    ContinuousOn (fun s ↦ forwardFlow f s x) (Ici 0) :=
  (isGlobalForwardODESol_forwardFlow hf x).continuousOn

/-- Local forward solutions on `[0, T]` agree with `forwardFlow` under `LocallyLipschitz f`. -/
theorem eq_forwardFlow_of_isLocalForwardODESol {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {x : E} {T : ℝ} {γ : ℝ → E}
    (hγ : ODE.IsLocalForwardODESol f univ x T γ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    γ t = forwardFlow f t x :=
  ODE.eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_univ.mpr hlip) hγ
    ((isGlobalForwardODESol_forwardFlow hf x).restrict_Icc hγ.nonneg) ht

/-- Global forward solutions on `[0, ∞)` agree with `forwardFlow` under `LocallyLipschitz f`. -/
theorem eq_forwardFlow_of_isGlobalForwardODESol {f : E → E} (hlip : LocallyLipschitz f) {x : E}
    {γ : ℝ → E} (hγ : ODE.IsGlobalForwardODESol f univ x γ) {t : ℝ} (ht : 0 ≤ t) :
    γ t = forwardFlow f t x := by
  classical
  have hex : ∃ η : ℝ → E, ODE.IsGlobalForwardODESol f univ x η := ⟨γ, hγ⟩
  dsimp only [forwardFlow]; split_ifs; rw [max_eq_left ht]
  exact ODE.eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_univ.mpr hlip) hγ hex.choose_spec ht

/-- Agreement between `forwardFlow` and `TauCeti.flowOfLipschitz` for `t ≥ 0`. -/
theorem forwardFlow_eq_flowOfLipschitz [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hv : LipschitzWith L f) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    forwardFlow f t x = TauCeti.flowOfLipschitz f hv t x :=
  (eq_forwardFlow_of_isGlobalForwardODESol hv.locallyLipschitz
    ⟨Flow.map_zero_apply _ x, fun _ _ ↦ trivial,
      fun s _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv x s).hasDerivWithinAt⟩ ht).symm

section Semiflow
variable {f : E → E}

/-- Semigroup property of `forwardFlow` for `t, s ≥ 0`. -/
theorem forwardFlow_add (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) (x : E) :
    forwardFlow f (t + s) x = forwardFlow f t (forwardFlow f s x) :=
  eq_forwardFlow_of_isGlobalForwardODESol hlip
    ((isGlobalForwardODESol_forwardFlow hf x).shift hs) ht

/-- Iteration identity `(forwardFlow f h)^[k] x = forwardFlow f (k * h) x` for `h ≥ 0`. -/
theorem forwardFlow_iterate (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {h : ℝ}
    (hh : 0 ≤ h) (k : ℕ) (x : E) :
    (forwardFlow f h)^[k] x = forwardFlow f (k * h) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih,
      ← forwardFlow_add hlip hf hh (mul_nonneg k.cast_nonneg hh)]
    congr 1; push_cast; ring

/-- Integral equation for `forwardFlow` on a Banach space for `t ≥ 0`. -/
theorem forwardFlow_eq_add_intervalIntegral [CompleteSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {t : ℝ} (ht : 0 ≤ t) (x : E) :
    forwardFlow f t x = x + ∫ s in 0..t, f (forwardFlow f s x) :=
  (isGlobalForwardODESol_forwardFlow hf x).to_isGlobalODESolutionIci.eq_add_intervalIntegral
    (hlip.continuous.comp_continuousOn (continuousOn_forwardFlow_time hf x)) ht

private lemma dist_forwardFlow_le_on_compact_tube [ProperSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) (x₀ : E) (T : ℝ) :
    ∃ L : ℝ≥0, ∃ r > (0 : ℝ), ∀ y : E, dist y x₀ < r → ∀ s ∈ Icc 0 T,
      dist (forwardFlow f s y) (forwardFlow f s x₀) ≤ dist y x₀ * Real.exp (L * T) := by
  let γ₀ : ℝ → E := fun s ↦ forwardFlow f s x₀
  have hγ₀_c : ContinuousOn γ₀ (Icc 0 T) :=
    (continuousOn_forwardFlow_time hf x₀).mono Icc_subset_Ici_self
  let K₀ : Set E := γ₀ '' Icc 0 T; let W : Set E := cthickening 1 K₀
  obtain ⟨L, hL⟩ := ((locallyLipschitzOn_univ.mpr hlip).mono W.subset_univ)
    |>.exists_lipschitzOnWith_of_compact (isCompact_Icc.image_of_continuousOn hγ₀_c).cthickening
  let r : ℝ := 1 / (2 * Real.exp (L * T))
  have hr_lt : r * Real.exp (L * T) < 1 := by
    dsimp only [r]; field_simp [(Real.exp_pos _).ne']; norm_num
  refine ⟨L, r, by positivity, fun y hy ↦ ?_⟩
  let γ : ℝ → E := fun s ↦ forwardFlow f s y
  have hγ_c : ContinuousOn γ (Icc 0 T) :=
    (continuousOn_forwardFlow_time hf y).mono Icc_subset_Ici_self
  have hgron : ∀ {b : ℝ}, b ≤ T → (∀ s ∈ Ico 0 b, dist (γ s) (γ₀ s) ≤ 1) →
      ∀ s ∈ Icc 0 b, dist (γ s) (γ₀ s) ≤ dist y x₀ * Real.exp (L * T) := fun {b} hbT hmem s hs ↦ by
    have hbd := dist_le_of_trajectories_ODE_of_mem (v := fun _ ↦ f) (s := fun _ ↦ W)
      (fun _ _ ↦ hL) (hγ_c.mono (Icc_subset_Icc_right hbT))
      (fun τ hτ ↦ (isGlobalForwardODESol_forwardFlow hf y).hasDerivWithinAt_Ici hτ.1)
      (fun τ hτ ↦ mem_cthickening_of_dist_le (γ τ) (γ₀ τ) 1 K₀
        ⟨τ, ⟨hτ.1, hτ.2.le.trans hbT⟩, rfl⟩ (hmem τ hτ))
      (hγ₀_c.mono (Icc_subset_Icc_right hbT))
      (fun τ hτ ↦ (isGlobalForwardODESol_forwardFlow hf x₀).hasDerivWithinAt_Ici hτ.1)
      (fun τ hτ ↦ self_subset_cthickening _ ⟨τ, ⟨hτ.1, hτ.2.le.trans hbT⟩, rfl⟩)
      (by simpa [γ, γ₀] using le_rfl) s hs
    rw [sub_zero] at hbd
    exact hbd.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hs.2.trans hbT) L.coe_nonneg)) dist_nonneg)
  have hstay : ∀ s ∈ Icc 0 T, dist (γ s) (γ₀ s) ≤ 1 := by
    by_contra! hbad; obtain ⟨s_bad, hs_bad, hgt⟩ := hbad
    let B : Set ℝ := Icc 0 T ∩ (fun s ↦ dist (γ s) (γ₀ s)) ⁻¹' Ici 1
    have hB_cl : IsClosed B := (continuous_dist.comp_continuousOn
      (hγ_c.prodMk hγ₀_c)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hB_bdd : BddBelow B := bddBelow_Icc.mono inter_subset_left
    have hs₁ : sInf B ∈ B := hB_cl.csInf_mem ⟨s_bad, hs_bad, hgt.le⟩ hB_bdd
    have hle₁ := hgron hs₁.1.2 (fun τ hτ ↦ le_of_not_ge fun hge ↦
      notMem_of_lt_csInf hτ.2 hB_bdd ⟨⟨hτ.1, hτ.2.le.trans hs₁.1.2⟩, hge⟩)
      (sInf B) ⟨hs₁.1.1, le_rfl⟩
    have hge₁ : 1 ≤ dist (γ (sInf B)) (γ₀ (sInf B)) := hs₁.2
    linarith [(mul_lt_mul_of_pos_right hy (Real.exp_pos _)).trans hr_lt]
  exact hgron le_rfl fun s hs ↦ hstay s (Ico_subset_Icc_self hs)

/-- Joint continuity of `(t, x) ↦ forwardFlow f t x` on `[0, ∞) × E` on a proper normed space. -/
theorem continuousOn_forwardFlow [ProperSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) :
    ContinuousOn (fun p : ℝ × E ↦ forwardFlow f p.1 p.2) (Ici 0 ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀ : 0 ≤ t₀, -⟩; rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨L, r, hr_pos, htube⟩ := dist_forwardFlow_le_on_compact_tube hlip hf x₀ (t₀ + 1)
  obtain ⟨δ₁, hδ₁, hcont_t⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_forwardFlow_time hf x₀ t₀ ht₀) (ε / 2) (half_pos hε)
  let δ₂ : ℝ := min r ((ε / 2) / Real.exp (L * (t₀ + 1)))
  refine ⟨min (min δ₁ 1) δ₂, lt_min (lt_min hδ₁ zero_lt_one)
    (lt_min hr_pos (div_pos (half_pos hε) (Real.exp_pos _))), ?_⟩
  rintro ⟨s, y⟩ ⟨hs : 0 ≤ s, -⟩ hdist; rw [Prod.dist_eq, max_lt_iff] at hdist
  have hds : dist s t₀ < min δ₁ 1 := hdist.1.trans_le (min_le_left _ _)
  have hdy : dist y x₀ < δ₂ := hdist.2.trans_le (min_le_right _ _)
  have hsT : s ∈ Icc 0 (t₀ + 1) := ⟨hs, by
    linarith [(abs_lt.mp (Real.dist_eq s t₀ ▸ hds.trans_le (min_le_right _ _))).2]⟩
  have h1 : dist (forwardFlow f s y) (forwardFlow f s x₀) < ε / 2 :=
    (htube y (hdy.trans_le (min_le_left _ _)) s hsT).trans_lt <|
      (mul_lt_mul_of_pos_right (hdy.trans_le (min_le_right _ _)) (Real.exp_pos _)).trans_eq
        (div_mul_cancel₀ _ (Real.exp_pos _).ne')
  exact (dist_triangle _ (forwardFlow f s x₀) _).trans_lt
    (by linarith [hcont_t hs (hds.trans_le (min_le_left _ _))])

/-- Continuity of the time-`t` map `x ↦ forwardFlow f t x` for `t ≥ 0` on a proper normed space. -/
theorem continuous_forwardFlow_apply [ProperSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {t : ℝ} (ht : 0 ≤ t) : Continuous (forwardFlow f t) :=
  (continuousOn_forwardFlow hlip hf).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ⟨ht, trivial⟩
end Semiflow
end ForwardFlow

/-! ## 2. Compact Containment, Continuous Attractors, and Basins -/

section CompactContainment
variable {X : Type*} [TopologicalSpace X]

/-- A set `K` is **compactly contained** in `U` (`K ⋐ U`) if `IsCompact K` and `K ⊆ interior U`. -/
def CompactlyContained (K U : Set X) : Prop := IsCompact K ∧ K ⊆ interior U
theorem compactlyContained_def (K U : Set X) :
    CompactlyContained K U = (IsCompact K ∧ K ⊆ interior U) := rfl
@[simp, grind =] theorem compactlyContained_iff {K U : Set X} :
    CompactlyContained K U ↔ IsCompact K ∧ K ⊆ interior U := Iff.rfl
theorem CompactlyContained.isCompact {K U : Set X} (h : CompactlyContained K U) : IsCompact K := h.1
theorem CompactlyContained.subset_interior {K U : Set X} (h : CompactlyContained K U) :
    K ⊆ interior U := h.2
theorem CompactlyContained.subset {K U : Set X} (h : CompactlyContained K U) : K ⊆ U :=
  h.2.trans interior_subset
theorem compactlyContained_of_isOpen {K U : Set X} (hU : IsOpen U) :
    CompactlyContained K U ↔ IsCompact K ∧ K ⊆ U := by rw [compactlyContained_iff, hU.interior_eq]
end CompactContainment

section ContinuousAttractor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **basin of attraction** $\mathcal{D}(A)$ of `A` under `forwardFlow f`. -/
def basin (f : E → E) (A : Set E) : Set E :=
  { x : E | Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0) }
theorem basin_def (f : E → E) (A : Set E) :
    basin f A = { x : E | Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0) } := rfl
@[simp, grind =] theorem mem_basin_iff {f : E → E} {A : Set E} {x : E} :
    x ∈ basin f A ↔ Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0) := Iff.rfl

/-- A set `A` is a **continuous-time attractor** of $\dot{x} = f(x)$ if `A` is nonempty, compact,
invariant under `forwardFlow f t` (`t ≥ 0`), and attracts an open neighborhood `U` of `A`. -/
def IsAttractor (f : E → E) (A : Set E) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ (∀ t ≥ 0, forwardFlow f t '' A = A) ∧
    ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
      ∀ x ∈ U, Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0)
theorem isAttractor_def (f : E → E) (A : Set E) :
    IsAttractor f A = (A.Nonempty ∧ IsCompact A ∧ (∀ t ≥ 0, forwardFlow f t '' A = A) ∧
      ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
        ∀ x ∈ U, Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0)) := rfl
@[grind =] theorem isAttractor_iff {f : E → E} {A : Set E} :
    IsAttractor f A ↔ A.Nonempty ∧ IsCompact A ∧ (∀ t ≥ 0, forwardFlow f t '' A = A) ∧
      ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
        ∀ x ∈ U, Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0) := Iff.rfl

namespace IsAttractor
section Accessors
variable {f : E → E} {A : Set E}
theorem nonempty (hA : IsAttractor f A) : A.Nonempty := hA.1
theorem isCompact (hA : IsAttractor f A) : IsCompact A := hA.2.1
theorem image_eq (hA : IsAttractor f A) {t : ℝ} (ht : 0 ≤ t) : forwardFlow f t '' A = A :=
  hA.2.2.1 t ht
theorem mapsTo (hA : IsAttractor f A) {t : ℝ} (ht : 0 ≤ t) : MapsTo (forwardFlow f t) A A :=
  mapsTo_iff_image_subset.mpr (hA.image_eq ht).le
theorem exists_open_attracting (hA : IsAttractor f A) : ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
    ∀ x ∈ U, Tendsto (fun t ↦ infDist (forwardFlow f t x) A) atTop (𝓝 0) := hA.2.2.2
theorem subset_basin (hA : IsAttractor f A) : A ⊆ basin f A :=
  let ⟨_, _, hAU, hattr⟩ := hA.exists_open_attracting; fun x hx ↦ hattr x (hAU hx)
end Accessors
end IsAttractor

/-- Positive invariance of `basin f A` under `forwardFlow f t` (`t ≥ 0`). -/
theorem mapsTo_forwardFlow_basin {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A : Set E} {t : ℝ} (ht : 0 ≤ t) :
    MapsTo (forwardFlow f t) (basin f A) (basin f A) := fun x hx ↦ by
  rw [mem_basin_iff] at hx ⊢
  refine (hx.comp (tendsto_atTop_add_const_right atTop t tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  simp only [Function.comp_apply, id_eq, forwardFlow_add hlip hf hs ht x]

theorem forwardFlow_mem_basin_iff {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A : Set E} {t : ℝ} (ht : 0 ≤ t) {x : E} :
    forwardFlow f t x ∈ basin f A ↔ x ∈ basin f A := by
  refine ⟨fun h ↦ ?_, fun h ↦ mapsTo_forwardFlow_basin hlip hf ht h⟩
  rw [mem_basin_iff] at h ⊢
  refine (h.comp (tendsto_atTop_add_const_right atTop (-t) tendsto_id)).congr' ?_
  filter_upwards [eventually_ge_atTop t] with s hs
  have heq : forwardFlow f (s - t) (forwardFlow f t x) = forwardFlow f s x := by
    rw [← forwardFlow_add hlip hf (sub_nonneg.mpr hs) ht x, sub_add_cancel]
  simpa only [Function.comp_apply, id_eq, sub_eq_add_neg] using congrArg (infDist · A) heq

/-- On a proper normed space, the basin of attraction of any continuous-time attractor is open. -/
theorem IsAttractor.isOpen_basin [ProperSpace E] {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A : Set E} (hA : IsAttractor f A) : IsOpen (basin f A) := by
  obtain ⟨U, hU_open, hAU, hattr⟩ := hA.exists_open_attracting
  obtain ⟨δ, hδ, hthick⟩ := hA.isCompact.exists_thickening_subset_open hU_open hAU
  have hbasin_eq : basin f A = ⋃ T : Ici (0 : ℝ), (forwardFlow f T.1) ⁻¹' U := by
    ext x; simp only [mem_iUnion, mem_preimage]
    refine ⟨fun hx ↦ ?_, fun ⟨T, hxU⟩ ↦ (forwardFlow_mem_basin_iff hlip hf T.2).mp (hattr _ hxU)⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds hδ))
    exact ⟨⟨max M 0, le_max_right _ _⟩,
      hthick ((mem_thickening_iff_infDist_lt hA.nonempty).mpr (hM _ (le_max_left _ _)))⟩
  rw [hbasin_eq]
  exact isOpen_iUnion fun T ↦ hU_open.preimage (continuous_forwardFlow_apply hlip hf T.2)
end ContinuousAttractor

/-! ## 3. Admissible Controls, Carathéodory Trajectories, Reachable Sets & Continuous Intensity -/

section ControlledReachability
variable {E : Type*} [NormedAddCommGroup E]

/-- The class $\mathcal{U}_r([0, t])$ of **admissible controls** with strict $L^\infty$ bound `r`
on `[0, t]`, equal to `{0}` for `r = 0` and `∅` for `r < 0`. -/
def admissibleControls (r t : ℝ) : Set (ℝ → E) :=
  if 0 < r then { u | AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
    eLpNorm u ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r }
  else if r = 0 then { 0 } else ∅
theorem admissibleControls_def (r t : ℝ) :
    (admissibleControls r t : Set (ℝ → E)) =
      if 0 < r then { u | AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
        eLpNorm u ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r }
      else if r = 0 then { 0 } else ∅ := rfl
@[simp, grind =] theorem mem_admissibleControls_of_pos {r t : ℝ} {u : ℝ → E} (hr : 0 < r) :
    u ∈ admissibleControls r t ↔ AEStronglyMeasurable u (volume.restrict (Icc 0 t)) ∧
      eLpNorm u ⊤ (volume.restrict (Icc 0 t)) < ENNReal.ofReal r := by simp [admissibleControls, hr]
@[simp, grind =] theorem admissibleControls_zero (t : ℝ) :
    (admissibleControls 0 t : Set (ℝ → E)) = { 0 } := by simp [admissibleControls]
@[simp, grind =] theorem admissibleControls_of_neg {r : ℝ} (hr : r < 0) (t : ℝ) :
    (admissibleControls r t : Set (ℝ → E)) = ∅ := by
  simp [admissibleControls, not_lt_of_gt hr, hr.ne]

theorem zero_mem_admissibleControls {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (0 : ℝ → E) ∈ admissibleControls r t := by
  rcases hr.eq_or_lt with rfl | hr_pos
  · simp
  · rw [mem_admissibleControls_of_pos hr_pos]
    exact ⟨aestronglyMeasurable_zero, by simpa using ENNReal.ofReal_pos.mpr hr_pos⟩

theorem admissibleControls_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (t : ℝ) :
    (admissibleControls r₁ t : Set (ℝ → E)) ⊆ admissibleControls r₂ t := by
  rcases lt_trichotomy r₁ 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg]; exact empty_subset _
  · rw [admissibleControls_zero, singleton_subset_iff]; exact zero_mem_admissibleControls hr t
  · intro u hu; rw [mem_admissibleControls_of_pos hpos] at hu
    exact (mem_admissibleControls_of_pos (hpos.trans_le hr)).mpr
      ⟨hu.1, hu.2.trans_le (ENNReal.ofReal_le_ofReal hr)⟩

theorem integrableOn_of_mem_admissibleControls {r t : ℝ} {u : ℝ → E}
    (hu : u ∈ admissibleControls r t) : IntegrableOn u (Icc 0 t) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu; exact hu.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu; subst hu; exact integrableOn_zero
  · rw [mem_admissibleControls_of_pos hpos] at hu
    have : Fact (volume (Icc 0 t) < ⊤) := Fact.mk isCompact_Icc.measure_lt_top
    exact MemLp.integrable le_top (hu.2.trans ENNReal.ofReal_lt_top)

theorem exists_lt_ae_norm_le_of_mem_admissibleControls {r t : ℝ} {u : ℝ → E} (hr : 0 < r)
    (hu : u ∈ admissibleControls r t) :
    ∃ r' ∈ Ico 0 r, ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖u s‖ ≤ r' := by
  rw [mem_admissibleControls_of_pos hr] at hu; let μ := volume.restrict (Icc 0 t)
  have hlt_top : eLpNorm u ⊤ μ ≠ ⊤ := (hu.2.trans ENNReal.ofReal_lt_top).ne
  have hc_lt : (eLpNorm u ⊤ μ).toReal < r := by
    rw [← ENNReal.ofReal_lt_ofReal_iff hr, ENNReal.ofReal_toReal hlt_top]; exact hu.2
  refine ⟨(eLpNorm u ⊤ μ).toReal, ⟨ENNReal.toReal_nonneg, hc_lt⟩, ?_⟩
  have htop_eq : eLpNorm u ⊤ μ = eLpNormEssSup u μ := eLpNorm_exponent_top hu.1
  filter_upwards [eNorm_ae_le_eLpNormEssSup u μ] with s hs
  simpa [htop_eq, eNorm_eq_nnNorm] using ENNReal.toReal_mono (htop_eq ▸ hlt_top) hs

theorem ae_norm_le_of_mem_admissibleControls {r t : ℝ} {u : ℝ → E} (hr : 0 ≤ r)
    (hu : u ∈ admissibleControls r t) : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖u s‖ ≤ r := by
  rcases hr.eq_or_lt with rfl | hpos
  · rw [admissibleControls_zero, mem_singleton_iff] at hu; subst hu; simp
  · obtain ⟨r', hr', hle⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hpos hu
    filter_upwards [hle] with s hs using hs.trans hr'.2.le

/-- An `L`-Lipschitz field plus an $L^1$ control on `[0, t]` is Carathéodory-Lipschitz. -/
theorem isCaratheodoryLipschitzOn_add_control {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    ODE.IsCaratheodoryLipschitzOn (fun τ x ↦ f x + u τ) 0 t (fun _ ↦ (L : ℝ)) :=
  ⟨ht, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ L.coe_nonneg,
    fun _ ↦ aestronglyMeasurable_const.add hu.aestronglyMeasurable,
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)).add hu,
    Eventually.of_forall fun _ x y ↦ by
      rw [add_sub_add_right_eq_sub]; simpa [dist_eq_norm] using hf.dist_le_mul x y⟩
end ControlledReachability

section ControlledTrajectories
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is a **controlled trajectory** of $\dot{x} = f(x) + u(t)$ on `[0, t]`
starting at `x₀`. -/
def IsControlledTrajectoryOn (f : E → E) (u : ℝ → E) (x₀ : E) (t : ℝ) (γ : ℝ → E) : Prop :=
  0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧ ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (γ τ) + u τ)
theorem isControlledTrajectoryOn_def (f : E → E) (u : ℝ → E) (x₀ : E) (t : ℝ) (γ : ℝ → E) :
    IsControlledTrajectoryOn f u x₀ t γ = (0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (γ τ) + u τ)) := rfl
@[grind =] theorem isControlledTrajectoryOn_iff {f : E → E} {u : ℝ → E} {x₀ : E} {t : ℝ}
    {γ : ℝ → E} : IsControlledTrajectoryOn f u x₀ t γ ↔ 0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (γ τ) + u τ) := Iff.rfl

namespace IsControlledTrajectoryOn
section Accessors
variable {f : E → E} {u : ℝ → E} {x₀ : E} {t : ℝ} {γ : ℝ → E}
theorem nonneg (hγ : IsControlledTrajectoryOn f u x₀ t γ) : 0 ≤ t := hγ.1
theorem continuousOn (hγ : IsControlledTrajectoryOn f u x₀ t γ) : ContinuousOn γ (Icc 0 t) := hγ.2.1
theorem eq_add_intervalIntegral (hγ : IsControlledTrajectoryOn f u x₀ t γ) {s : ℝ}
    (hs : s ∈ Icc 0 t) : γ s = x₀ + ∫ τ in 0..s, (f (γ τ) + u τ) := hγ.2.2 s hs
theorem apply_zero (hγ : IsControlledTrajectoryOn f u x₀ t γ) : γ 0 = x₀ := by
  simpa using hγ.eq_add_intervalIntegral ⟨le_rfl, hγ.nonneg⟩
theorem restrict (hγ : IsControlledTrajectoryOn f u x₀ t γ) {s : ℝ} (hs0 : 0 ≤ s) (hst : s ≤ t) :
    IsControlledTrajectoryOn f u x₀ s γ :=
  ⟨hs0, hγ.continuousOn.mono (Icc_subset_Icc_right hst),
    fun _ hr ↦ hγ.eq_add_intervalIntegral ⟨hr.1, hr.2.trans hst⟩⟩
end Accessors

/-- **Uniqueness of controlled trajectories** on `[0, t]` for locally Lipschitz `f`. -/
theorem eqOn_of_locallyLipschitz {f : E → E} {u₁ u₂ : ℝ → E} {x₀ : E} {t : ℝ} {γ₁ γ₂ : ℝ → E}
    (hlip : LocallyLipschitz f) (hu₁ : IntegrableOn u₁ (Icc 0 t))
    (hu : u₁ =ᵐ[volume.restrict (Icc 0 t)] u₂)
    (hγ₁ : IsControlledTrajectoryOn f u₁ x₀ t γ₁)
    (hγ₂ : IsControlledTrajectoryOn f u₂ x₀ t γ₂) : EqOn γ₁ γ₂ (Icc 0 t) := by
  let K : Set E := (γ₁ '' Icc 0 t) ∪ (γ₂ '' Icc 0 t)
  obtain ⟨L, hL⟩ := ((locallyLipschitzOn_univ.mpr hlip).mono K.subset_univ)
    |>.exists_lipschitzOnWith_of_compact ((isCompact_Icc.image_of_continuousOn
      hγ₁.continuousOn).union (isCompact_Icc.image_of_continuousOn hγ₂.continuousOn))
  have hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + u₁ τ) (Icc 0 t) :=
    (hlip.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add hu₁
  have hg₂ : IntegrableOn (fun τ ↦ f (γ₂ τ) + u₂ τ) (Icc 0 t) :=
    (hlip.continuous.comp_continuousOn hγ₂.continuousOn).integrableOn_Icc.add (hu₁.congr hu)
  have hdiff : ContinuousOn (fun s ↦ ‖γ₁ s - γ₂ s‖) (Icc 0 t) :=
    (hγ₁.continuousOn.sub hγ₂.continuousOn).norm
  have hgr : ∀ s ∈ Icc 0 t, ‖γ₁ s - γ₂ s‖ ≤ 0 + ∫ τ in 0..s, (L : ℝ) * ‖γ₁ τ - γ₂ τ‖ :=
    fun s hs ↦ by
    have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hg₁.mono_set hsub)
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr (hg₂.mono_set hsub)
    have hi_r : IntervalIntegrable (fun τ ↦ (L : ℝ) * ‖γ₁ τ - γ₂ τ‖) volume 0 s :=
      ContinuousOn.intervalIntegrable ((continuousOn_const.mul hdiff).mono (uIcc_of_le hs.1 ▸ hsub))
    have hpt : ∀ᵐ τ, τ ∈ Ioc 0 s →
        ‖(f (γ₁ τ) + u₁ τ) - (f (γ₂ τ) + u₂ τ)‖ ≤ (L : ℝ) * ‖γ₁ τ - γ₂ τ‖ := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu] with τ hτu hτs
      have hτt : τ ∈ Icc 0 t := ⟨hτs.1.le, hτs.2.trans hs.2⟩
      rw [hτu hτt, add_sub_add_right_eq_sub]
      simpa [dist_eq_norm] using hL.dist_le_mul (γ₁ τ) (Or.inl ⟨τ, hτt, rfl⟩)
        (γ₂ τ) (Or.inr ⟨τ, hτt, rfl⟩)
    rw [zero_add, hγ₁.eq_add_intervalIntegral hs, hγ₂.eq_add_intervalIntegral hs,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi₁ hi₂]
    exact intervalIntegral.norm_integral_le_of_norm_le hs.1 hpt hi_r
  intro s hs
  have hle := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1 hdiff
    (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
    (Eventually.of_forall fun _ ↦ L.coe_nonneg) hgr s hs
  rw [zero_mul] at hle; exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
end IsControlledTrajectoryOn

/-- Equivalence between `IsControlledTrajectoryOn` and absolute continuity with a.e. ODE. -/
theorem isControlledTrajectoryOn_iff_ac [CompleteSpace E] {f : E → E} {u : ℝ → E} {x₀ : E}
    {t : ℝ} {γ : ℝ → E} (hf : Continuous f) (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    IsControlledTrajectoryOn f u x₀ t γ ↔ γ 0 = x₀ ∧ AbsolutelyContinuousOnInterval γ 0 t ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 t), HasDerivAt γ (f (γ s) + u s) s := by
  constructor
  · intro hγ; have hg := (hf.comp_continuousOn hγ.continuousOn).integrableOn_Icc.add hu
    have hac := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := γ) ht hg).mpr fun s hs ↦ by rw [hγ.apply_zero]; exact hγ.eq_add_intervalIntegral hs
    exact ⟨hγ.apply_zero, hac.1, hac.2⟩
  · rintro ⟨h0, hac, hderiv⟩
    have hcont : ContinuousOn γ (Icc 0 t) := by simpa only [uIcc_of_le ht] using hac.continuousOn
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := γ) ht ((hf.comp_continuousOn hcont).integrableOn_Icc.add hu)).mp ⟨hac, hderiv⟩
    exact ⟨ht, hcont, fun s hs ↦ by rw [← h0]; exact heq s hs⟩

section CanonicalControlledSol
variable [CompleteSpace E] {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
  {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t))

/-- Canonical Carathéodory controlled trajectory of $\dot{x} = f(x) + u(\tau)$ on `[0, t]`. -/
def controlledTrajectory (x₀ : E) : ℝ → E :=
  (isCaratheodoryLipschitzOn_add_control hf ht hu).forwardSol x₀
@[simp, grind =] theorem controlledTrajectory_zero (x₀ : E) :
    controlledTrajectory hf ht hu x₀ 0 = x₀ :=
  (isCaratheodoryLipschitzOn_add_control hf ht hu).forwardSol_initial x₀
theorem isControlledTrajectoryOn_controlledTrajectory (x₀ : E) :
    IsControlledTrajectoryOn f u x₀ t (controlledTrajectory hf ht hu x₀) :=
  ⟨ht, (isCaratheodoryLipschitzOn_add_control hf ht hu).continuousOn_forwardSol x₀,
    (isCaratheodoryLipschitzOn_add_control hf ht hu).forwardSol_eq_add_intervalIntegral x₀⟩
theorem eq_controlledTrajectory_of_isControlledTrajectoryOn {x₀ : E} {γ : ℝ → E}
    (hγ : IsControlledTrajectoryOn f u x₀ t γ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    γ s = controlledTrajectory hf ht hu x₀ s :=
  (isCaratheodoryLipschitzOn_add_control hf ht hu).eqOn_forwardSol_of_eq_add_intervalIntegral
    hγ.continuousOn hγ.2.2 hs
end CanonicalControlledSol

/-- Exact-time reachable set $\mathcal{R}_r(S, t)$ from `S` under `admissibleControls r t`. -/
def exactReachableSet (f : E → E) (r : ℝ) (S : Set E) (t : ℝ) : Set E :=
  { y | ∃ x₀ ∈ S, ∃ u ∈ admissibleControls r t, ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y }
theorem exactReachableSet_def (f : E → E) (r : ℝ) (S : Set E) (t : ℝ) :
    exactReachableSet f r S t = { y | ∃ x₀ ∈ S, ∃ u ∈ admissibleControls r t,
      ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y } := rfl
@[simp, grind =] theorem mem_exactReachableSet_iff {f : E → E} {r : ℝ} {S : Set E} {t : ℝ}
    {y : E} : y ∈ exactReachableSet f r S t ↔ ∃ x₀ ∈ S, ∃ u ∈ admissibleControls r t,
      ∃ γ, IsControlledTrajectoryOn f u x₀ t γ ∧ γ t = y := Iff.rfl
theorem exactReachableSet_zero (f : E → E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    exactReachableSet f r S 0 = S := by
  ext y; refine ⟨fun ⟨x₀, hx₀, _, _, _, hγ, hy⟩ ↦ hy ▸ hγ.apply_zero ▸ hx₀, fun hy ↦ ?_⟩
  refine ⟨y, hy, 0, zero_mem_admissibleControls hr 0, fun _ ↦ y,
    ⟨le_rfl, continuousOn_const, fun s hs ↦ ?_⟩, rfl⟩
  obtain rfl : s = 0 := le_antisymm hs.2 hs.1; simp
theorem exactReachableSet_mono {f : E → E} {r₁ r₂ : ℝ} {S₁ S₂ : Set E} (hr : r₁ ≤ r₂)
    (hS : S₁ ⊆ S₂) (t : ℝ) : exactReachableSet f r₁ S₁ t ⊆ exactReachableSet f r₂ S₂ t :=
  fun _ ⟨x₀, hx₀, u, hu, γ, hγ, hy⟩ ↦
    ⟨x₀, hS hx₀, u, admissibleControls_mono hr t hu, γ, hγ, hy⟩

/-- Finite-time reachable tube $\mathcal{P}_r(S; T) = \bigcup_{0 \le t \le T} \mathcal{R}_r(S, t)$.
-/
def finiteReachableTube (f : E → E) (r : ℝ) (S : Set E) (T : ℝ) : Set E :=
  ⋃ t ∈ Icc 0 T, exactReachableSet f r S t
theorem finiteReachableTube_def (f : E → E) (r : ℝ) (S : Set E) (T : ℝ) :
    finiteReachableTube f r S T = ⋃ t ∈ Icc 0 T, exactReachableSet f r S t := rfl
@[simp, grind =] theorem mem_finiteReachableTube_iff {f : E → E} {r : ℝ} {S : Set E} {T : ℝ}
    {y : E} : y ∈ finiteReachableTube f r S T ↔ ∃ t ∈ Icc 0 T, y ∈ exactReachableSet f r S t := by
  simp [finiteReachableTube]

/-- Unrestricted reachable set $\mathcal{P}_r(S) = \bigcup_{t \ge 0} \mathcal{R}_r(S, t)$. -/
def reachableSet (f : E → E) (r : ℝ) (S : Set E) : Set E := ⋃ t ≥ 0, exactReachableSet f r S t
theorem reachableSet_def (f : E → E) (r : ℝ) (S : Set E) :
    reachableSet f r S = ⋃ t ≥ 0, exactReachableSet f r S t := rfl
@[simp, grind =] theorem mem_reachableSet_iff {f : E → E} {r : ℝ} {S : Set E} {y : E} :
    y ∈ reachableSet f r S ↔ ∃ t ≥ 0, y ∈ exactReachableSet f r S t := by simp [reachableSet]
theorem reachableSet_eq_iUnion_finiteReachableTube (f : E → E) (r : ℝ) (S : Set E) :
    (⋃ T > 0, finiteReachableTube f r S T) = reachableSet f r S := by
  ext y; simp only [mem_iUnion, mem_finiteReachableTube_iff, mem_reachableSet_iff]
  exact ⟨fun ⟨_, _, t, ht, hy⟩ ↦ ⟨t, ht.1, hy⟩,
    fun ⟨t, ht, hy⟩ ↦ ⟨t + 1, by linarith, t, ⟨ht, by linarith⟩, hy⟩⟩
theorem subset_reachableSet (f : E → E) {r : ℝ} (hr : 0 ≤ r) (S : Set E) :
    S ⊆ reachableSet f r S := fun _ hy ↦
  mem_reachableSet_iff.mpr ⟨0, le_rfl, (exactReachableSet_zero f hr S).symm ▸ hy⟩
theorem reachableSet_mono {f : E → E} {r₁ r₂ : ℝ} {S₁ S₂ : Set E} (hr : r₁ ≤ r₂)
    (hS : S₁ ⊆ S₂) : reachableSet f r₁ S₁ ⊆ reachableSet f r₂ S₂ :=
  iUnion₂_mono fun t _ ↦ exactReachableSet_mono hr hS t

/-- Extended-real **continuous-time intensity** $\mu(A) \in [0, \infty]$ of `A` under `f`. -/
def continuousIntensityENNReal (f : E → E) (A : Set E) : ℝ≥0∞ :=
  sSup { x : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r ∧
    ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K }
theorem continuousIntensityENNReal_def (f : E → E) (A : Set E) :
    continuousIntensityENNReal f A = sSup { x : ℝ≥0∞ | ∃ r : ℝ, 0 ≤ r ∧ x = ENNReal.ofReal r ∧
      ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K } := rfl

/-- Real-valued **continuous-time intensity** $\mu(A)$. -/
def continuousIntensity (f : E → E) (A : Set E) : ℝ := (continuousIntensityENNReal f A).toReal
theorem continuousIntensity_def (f : E → E) (A : Set E) :
    continuousIntensity f A = (continuousIntensityENNReal f A).toReal := rfl
theorem continuousIntensity_nonneg (f : E → E) (A : Set E) : 0 ≤ continuousIntensity f A :=
  ENNReal.toReal_nonneg

section ContinuousIntensityBounds
variable {f : E → E} {A : Set E}
theorem ofReal_le_continuousIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hadm : ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K) :
    ENNReal.ofReal r ≤ continuousIntensityENNReal f A := le_sSup ⟨r, hr, rfl, hadm⟩
theorem le_continuousIntensity_of_admissible {r : ℝ} (hr : 0 ≤ r)
    (hfin : continuousIntensityENNReal f A ≠ ⊤)
    (hadm : ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K) :
    r ≤ continuousIntensity f A :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_le_continuousIntensityENNReal hr hadm)
theorem admissible_of_lt_continuousIntensityENNReal {r : ℝ} (hr : 0 ≤ r)
    (hlt : ENNReal.ofReal r < continuousIntensityENNReal f A) :
    ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K := by
  obtain ⟨_, ⟨r', _, rfl, K, hK, hsub⟩, hrr'⟩ := lt_sSup_iff.mp hlt
  exact ⟨K, hK, (closure_mono (reachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr).mp hrr').le) Subset.rfl)).trans hsub⟩
theorem admissible_of_lt_continuousIntensity {r : ℝ} (hr : 0 ≤ r)
    (hlt : r < continuousIntensity f A) :
    ∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K := by
  have hne : continuousIntensityENNReal f A ≠ ⊤ := fun htop ↦ by
    rw [continuousIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  exact admissible_of_lt_continuousIntensityENNReal hr
    ((ENNReal.ofReal_lt_iff_lt_toReal hr hne).mpr hlt)
theorem continuousIntensity_le_of_forall {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ r : ℝ, 0 ≤ r →
      (∃ K : Set E, CompactlyContained K (basin f A) ∧ closure (reachableSet f r A) ⊆ K) → r ≤ B) :
    continuousIntensity f A ≤ B := by
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sSup_le ?_)).trans_eq
    (ENNReal.toReal_ofReal hB)
  rintro _ ⟨r, hr, rfl, hadm⟩; exact ENNReal.ofReal_le_ofReal (hub r hr hadm)
end ContinuousIntensityBounds
end ControlledTrajectories

/-! ## 4. Discrete-Time Attractors, Basins, Reachable Sets, Intensity & Sampling Step Functions -/

section DiscreteIntensity
variable {E : Type*} [NormedAddCommGroup E]

/-- The **discrete-time basin of attraction** $\mathcal{D}_F(A)$ under iteration of `F`. -/
def discreteBasin (F : E → E) (A : Set E) : Set E :=
  { x : E | Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0) }
theorem discreteBasin_def (F : E → E) (A : Set E) :
    discreteBasin F A = { x : E | Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0) } := rfl
@[simp, grind =] theorem mem_discreteBasin_iff {F : E → E} {A : Set E} {x : E} :
    x ∈ discreteBasin F A ↔ Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0) := Iff.rfl

/-- A set `A` is a **discrete-time attractor** of $x_{k + 1} = F(x_k)$. -/
def IsDiscreteAttractor (F : E → E) (A : Set E) : Prop :=
  A.Nonempty ∧ IsCompact A ∧ F '' A = A ∧
    ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧ ∀ x ∈ U, Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0)
theorem isDiscreteAttractor_def (F : E → E) (A : Set E) :
    IsDiscreteAttractor F A = (A.Nonempty ∧ IsCompact A ∧ F '' A = A ∧
      ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
        ∀ x ∈ U, Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0)) := rfl
@[grind =] theorem isDiscreteAttractor_iff {F : E → E} {A : Set E} :
    IsDiscreteAttractor F A ↔ A.Nonempty ∧ IsCompact A ∧ F '' A = A ∧
      ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
        ∀ x ∈ U, Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0) := Iff.rfl

namespace IsDiscreteAttractor
section Accessors
variable {F : E → E} {A : Set E}
theorem nonempty (hA : IsDiscreteAttractor F A) : A.Nonempty := hA.1
theorem isCompact (hA : IsDiscreteAttractor F A) : IsCompact A := hA.2.1
theorem image_eq (hA : IsDiscreteAttractor F A) : F '' A = A := hA.2.2.1
theorem mapsTo (hA : IsDiscreteAttractor F A) : MapsTo F A A :=
  mapsTo_iff_image_subset.mpr hA.image_eq.le
theorem exists_open_attracting (hA : IsDiscreteAttractor F A) : ∃ U : Set E, IsOpen U ∧ A ⊆ U ∧
    ∀ x ∈ U, Tendsto (fun k : ℕ ↦ infDist (F^[k] x) A) atTop (𝓝 0) := hA.2.2.2
theorem iterate_image_eq (hA : IsDiscreteAttractor F A) (k : ℕ) : F^[k] '' A = A := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ', image_comp, ih, hA.image_eq]
theorem subset_discreteBasin (hA : IsDiscreteAttractor F A) : A ⊆ discreteBasin F A :=
  let ⟨_, _, hAU, hattr⟩ := hA.exists_open_attracting; fun x hx ↦ hattr x (hAU hx)
end Accessors
end IsDiscreteAttractor

theorem iterate_mem_discreteBasin_iff (F : E → E) (A : Set E) (n : ℕ) (x : E) :
    F^[n] x ∈ discreteBasin F A ↔ x ∈ discreteBasin F A := by
  simp_rw [mem_discreteBasin_iff, ← Function.iterate_add_apply]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun k ↦ infDist (F^[k] x) A) n
theorem mapsTo_discreteBasin (F : E → E) (A : Set E) :
    MapsTo F (discreteBasin F A) (discreteBasin F A) := fun x hx ↦
  (iterate_mem_discreteBasin_iff F A 1 x).mpr hx

/-- For continuous `F`, the discrete basin of attraction of any discrete attractor is open. -/
theorem IsDiscreteAttractor.isOpen_discreteBasin {F : E → E} {A : Set E} (hF : Continuous F)
    (hA : IsDiscreteAttractor F A) : IsOpen (discreteBasin F A) := by
  obtain ⟨U, hU_open, hAU, hattr⟩ := hA.exists_open_attracting
  obtain ⟨δ, hδ, hthick⟩ := hA.isCompact.exists_thickening_subset_open hU_open hAU
  have hbasin_eq : discreteBasin F A = ⋃ k : ℕ, (F^[k]) ⁻¹' U := by
    ext x; simp only [mem_iUnion, mem_preimage]
    refine ⟨fun hx ↦ ?_, fun ⟨k, hxU⟩ ↦ (iterate_mem_discreteBasin_iff F A k x).mp (hattr _ hxU)⟩
    obtain ⟨k, hk⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds hδ))
    exact ⟨k, hthick ((mem_thickening_iff_infDist_lt hA.nonempty).mpr (hk k le_rfl))⟩
  rw [hbasin_eq]; exact isOpen_iUnion fun k ↦ hU_open.preimage (hF.iterate k)

/-- Recursive **discrete exact-step reachable set** $\mathcal{R}_\varepsilon^F(S, k)$. -/
def discreteExactReachable (F : E → E) (ε : ℝ) (S : Set E) : ℕ → Set E
  | 0 => S
  | k + 1 => if 0 < ε then ⋃ x ∈ discreteExactReachable F ε S k, ball (F x) ε
      else if ε = 0 then F '' discreteExactReachable F ε S k else ∅
@[simp, grind =] theorem discreteExactReachable_zero (F : E → E) (ε : ℝ) (S : Set E) :
    discreteExactReachable F ε S 0 = S := rfl
theorem discreteExactReachable_succ_of_pos (F : E → E) {ε : ℝ} (hε : 0 < ε) (S : Set E) (k : ℕ) :
    discreteExactReachable F ε S (k + 1) =
      ⋃ x ∈ discreteExactReachable F ε S k, ball (F x) ε := by simp [discreteExactReachable, hε]
@[simp, grind =] theorem discreteExactReachable_succ_zero (F : E → E) (S : Set E) (k : ℕ) :
    discreteExactReachable F 0 S (k + 1) = F '' discreteExactReachable F 0 S k := by
  simp [discreteExactReachable]
theorem discreteExactReachable_succ_of_neg (F : E → E) {ε : ℝ} (hε : ε < 0) (S : Set E) (k : ℕ) :
    discreteExactReachable F ε S (k + 1) = ∅ := by
  simp [discreteExactReachable, not_lt_of_gt hε, hε.ne]
theorem discreteExactReachable_zero_eps (F : E → E) (S : Set E) (k : ℕ) :
    discreteExactReachable F 0 S k = F^[k] '' S := by
  induction k with
  | zero => simp
  | succ k ih => rw [discreteExactReachable_succ_zero, ih, Function.iterate_succ', image_comp]
theorem discreteExactReachable_mono {F : E → E} {ε₁ ε₂ : ℝ} {S₁ S₂ : Set E} (hε : ε₁ ≤ ε₂)
    (hS : S₁ ⊆ S₂) (k : ℕ) :
    discreteExactReachable F ε₁ S₁ k ⊆ discreteExactReachable F ε₂ S₂ k := by
  induction k with
  | zero => exact hS
  | succ k ih =>
    rcases lt_trichotomy ε₁ 0 with hneg | rfl | hpos
    · rw [discreteExactReachable_succ_of_neg F hneg]; exact empty_subset _
    · rw [discreteExactReachable_succ_zero]
      rcases hε.eq_or_lt with h0 | hpos₂
      · subst h0; rw [discreteExactReachable_succ_zero]; exact image_mono ih
      · rw [discreteExactReachable_succ_of_pos F hpos₂]
        rintro _ ⟨x, hx, rfl⟩; exact mem_iUnion₂.mpr ⟨x, ih hx, mem_ball_self hpos₂⟩
    · rw [discreteExactReachable_succ_of_pos F hpos,
        discreteExactReachable_succ_of_pos F (hpos.trans_le hε)]
      exact fun _ hy ↦ let ⟨x, hx, hyx⟩ := mem_iUnion₂.mp hy
        mem_iUnion₂.mpr ⟨x, ih hx, ball_subset_ball hε hyx⟩

/-- Orbit characterization of `discreteExactReachable F ε S N` for `ε > 0`. -/
theorem mem_discreteExactReachable_iff_orbit {F : E → E} {ε : ℝ} (hε : 0 < ε) {S : Set E}
    {N : ℕ} {y : E} : y ∈ discreteExactReachable F ε S N ↔
      ∃ x : ℕ → E, x 0 ∈ S ∧ x N = y ∧ ∀ k < N, ‖x (k + 1) - F (x k)‖ < ε := by
  induction N generalizing y with
  | zero =>
    simp only [discreteExactReachable_zero, not_lt_zero, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun hy ↦ ⟨fun _ ↦ y, hy, rfl⟩, fun ⟨x, hx0, hxy⟩ ↦ hxy ▸ hx0⟩
  | succ N ih =>
    rw [discreteExactReachable_succ_of_pos F hε]; simp only [mem_iUnion₂, mem_ball, dist_eq_norm]
    refine ⟨fun ⟨z, hz, hyz⟩ ↦ ?_, fun ⟨x, hx0, hxN1, hstep⟩ ↦ ?_⟩
    · obtain ⟨x, hx0, hxN, hstep⟩ := ih.mp hz
      refine ⟨fun j ↦ if j ≤ N then x j else y, by simp [hx0], by simp, fun k hk ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · simp only [Nat.succ_le_of_lt hlt, ↓reduceIte, hlt.le]; exact hstep k hlt
      · simp only [Nat.not_succ_le_self, ↓reduceIte, le_rfl, hxN, hyz]
    · exact ⟨x N, ih.mpr ⟨x, hx0, rfl, fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)⟩,
        hxN1 ▸ hstep N (Nat.lt_succ_self N)⟩

/-- Finite-step discrete reachable set $\mathcal{P}_\varepsilon^F(S; N)$. -/
def discreteFiniteReachable (F : E → E) (ε : ℝ) (S : Set E) (N : ℕ) : Set E :=
  ⋃ k ≤ N, discreteExactReachable F ε S k
theorem discreteFiniteReachable_def (F : E → E) (ε : ℝ) (S : Set E) (N : ℕ) :
    discreteFiniteReachable F ε S N = ⋃ k ≤ N, discreteExactReachable F ε S k := rfl
@[simp, grind =] theorem mem_discreteFiniteReachable_iff {F : E → E} {ε : ℝ} {S : Set E} {N : ℕ}
    {y : E} : y ∈ discreteFiniteReachable F ε S N ↔
      ∃ k ≤ N, y ∈ discreteExactReachable F ε S k := by simp [discreteFiniteReachable]

/-- Unrestricted discrete reachable set $\mathcal{P}_\varepsilon^F(S)$. -/
def discreteReachableSet (F : E → E) (ε : ℝ) (S : Set E) : Set E :=
  ⋃ k : ℕ, discreteExactReachable F ε S k
theorem discreteReachableSet_def (F : E → E) (ε : ℝ) (S : Set E) :
    discreteReachableSet F ε S = ⋃ k : ℕ, discreteExactReachable F ε S k := rfl
@[simp, grind =] theorem mem_discreteReachableSet_iff {F : E → E} {ε : ℝ} {S : Set E} {y : E} :
    y ∈ discreteReachableSet F ε S ↔ ∃ k : ℕ, y ∈ discreteExactReachable F ε S k := mem_iUnion
theorem subset_discreteReachableSet (F : E → E) (ε : ℝ) (S : Set E) :
    S ⊆ discreteReachableSet F ε S := fun _ hy ↦ mem_iUnion.mpr ⟨0, hy⟩
theorem discreteReachableSet_mono {F : E → E} {ε₁ ε₂ : ℝ} {S₁ S₂ : Set E} (hε : ε₁ ≤ ε₂)
    (hS : S₁ ⊆ S₂) : discreteReachableSet F ε₁ S₁ ⊆ discreteReachableSet F ε₂ S₂ :=
  iUnion_mono fun k ↦ discreteExactReachable_mono hε hS k

/-- Extended-real **discrete-time intensity** $\mu_F(A) \in [0, \infty]$ of `A` under `F`. -/
def discreteIntensityENNReal (F : E → E) (A : Set E) : ℝ≥0∞ :=
  sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
    ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K }
theorem discreteIntensityENNReal_def (F : E → E) (A : Set E) :
    discreteIntensityENNReal F A = sSup { x : ℝ≥0∞ | ∃ ε : ℝ, 0 ≤ ε ∧ x = ENNReal.ofReal ε ∧
      ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
        closure (discreteReachableSet F ε A) ⊆ K } := rfl

/-- Real-valued **discrete-time intensity** $\mu_F(A)$. -/
def discreteIntensity (F : E → E) (A : Set E) : ℝ := (discreteIntensityENNReal F A).toReal
theorem discreteIntensity_def (F : E → E) (A : Set E) :
    discreteIntensity F A = (discreteIntensityENNReal F A).toReal := rfl
theorem discreteIntensity_nonneg (F : E → E) (A : Set E) : 0 ≤ discreteIntensity F A :=
  ENNReal.toReal_nonneg

section DiscreteIntensityBounds
variable {F : E → E} {A : Set E}
theorem ofReal_le_discreteIntensityENNReal {ε : ℝ} (hε : 0 ≤ ε)
    (hadm : ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K) :
    ENNReal.ofReal ε ≤ discreteIntensityENNReal F A := le_sSup ⟨ε, hε, rfl, hadm⟩
theorem le_discreteIntensity_of_admissible {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : discreteIntensityENNReal F A ≠ ⊤)
    (hadm : ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K) : ε ≤ discreteIntensity F A :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ofReal_le_discreteIntensityENNReal hε hadm)
theorem admissible_of_lt_discreteIntensityENNReal {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ENNReal.ofReal ε < discreteIntensityENNReal F A) :
    ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K := by
  obtain ⟨_, ⟨ε', _, rfl, K, hK, hsub⟩, hlt'⟩ := lt_sSup_iff.mp hlt
  exact ⟨K, hK, (closure_mono (discreteReachableSet_mono
    (((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε).mp hlt').le) Subset.rfl)).trans hsub⟩
theorem admissible_of_lt_discreteIntensity {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ε < discreteIntensity F A) :
    ∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K := by
  have hne : discreteIntensityENNReal F A ≠ ⊤ := fun htop ↦ by
    rw [discreteIntensity_def, htop, ENNReal.toReal_top] at hlt; linarith
  exact admissible_of_lt_discreteIntensityENNReal hε
    ((ENNReal.ofReal_lt_iff_lt_toReal hε hne).mpr hlt)
theorem discreteIntensity_le_of_forall {B : ℝ} (hB : 0 ≤ B)
    (hub : ∀ ε : ℝ, 0 ≤ ε → (∃ K : Set E, CompactlyContained K (discreteBasin F A) ∧
      closure (discreteReachableSet F ε A) ⊆ K) → ε ≤ B) : discreteIntensity F A ≤ B := by
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (sSup_le ?_)).trans_eq
    (ENNReal.toReal_ofReal hB)
  rintro _ ⟨ε, hε, rfl, hadm⟩; exact ENNReal.ofReal_le_ofReal (hub ε hε hadm)
end DiscreteIntensityBounds
end DiscreteIntensity

section SampledBasin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real **sampled discrete intensity** $\mu_h(A) := \mu_{\phi^h}(A)$. -/
def sampledIntensityENNReal (f : E → E) (h : ℝ) (A : Set E) : ℝ≥0∞ :=
  discreteIntensityENNReal (forwardFlow f h) A
theorem sampledIntensityENNReal_def (f : E → E) (h : ℝ) (A : Set E) :
    sampledIntensityENNReal f h A = discreteIntensityENNReal (forwardFlow f h) A := rfl
/-- Real-valued **sampled discrete intensity** $\mu_h(A) := \mu_{\phi^h}(A)$. -/
def sampledIntensity (f : E → E) (h : ℝ) (A : Set E) : ℝ := discreteIntensity (forwardFlow f h) A
theorem sampledIntensity_def (f : E → E) (h : ℝ) (A : Set E) :
    sampledIntensity f h A = discreteIntensity (forwardFlow f h) A := rfl

/-- **Attractor preservation under exact sampling**: if `A` is a continuous-time attractor of `f`
and `h > 0`, then `A` is a discrete-time attractor of `forwardFlow f h`. -/
theorem isDiscreteAttractor_forwardFlow {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A : Set E} (hA : IsAttractor f A) {h : ℝ} (hh : 0 < h) :
    IsDiscreteAttractor (forwardFlow f h) A := by
  obtain ⟨U, hU_open, hAU, hattr⟩ := hA.exists_open_attracting
  refine ⟨hA.nonempty, hA.isCompact, hA.image_eq hh.le, U, hU_open, hAU, fun x hx ↦ ?_⟩
  simp_rw [forwardFlow_iterate hlip hf hh.le _ x]
  exact (hattr x hx).comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)

/-- **Basin identity under exact sampling**: on a proper normed space, for `h > 0`, the discrete
basin of `forwardFlow f h` equals `basin f A`. -/
theorem discreteBasin_forwardFlow_eq_basin [ProperSpace E] {f : E → E}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {A : Set E} (hA : IsAttractor f A)
    {h : ℝ} (hh : 0 < h) : discreteBasin (forwardFlow f h) A = basin f A := by
  ext x; simp only [mem_discreteBasin_iff, mem_basin_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · simp_rw [forwardFlow_iterate hlip hf hh.le _ x] at hx; let N : Set E := cthickening 1 A
    have huc : UniformContinuousOn (fun p : ℝ × E ↦ forwardFlow f p.1 p.2) (Icc 0 h ×ˢ N) :=
      (isCompact_Icc.prod hA.isCompact.cthickening).uniformContinuousOn_of_continuous <|
        (continuousOn_forwardFlow hlip hf).mono (prod_mono Icc_subset_Ici_self (subset_univ N))
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hx.eventually (gt_mem_nhds (lt_min hδ zero_lt_one)))
    refine ⟨K * h, fun t ht ↦ ?_⟩
    have ht_nn : 0 ≤ t := (mul_nonneg K.cast_nonneg hh.le).trans ht
    let k : ℕ := ⌊t / h⌋₊; let s : ℝ := t - k * h
    have hs_mem : s ∈ Icc 0 h := ⟨by
      have := (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht_nn hh.le)); dsimp [s]; linarith,
      by have := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h)); dsimp [s]; linarith⟩
    let xk : E := forwardFlow f (k * h) x
    obtain ⟨ak, hak, hdist_ak⟩ := hA.isCompact.exists_infDist_eq_dist hA.nonempty xk
    have hlt_min : infDist xk A < min δ 1 := hK k (Nat.le_floor ((le_div_iff₀ hh).mpr ht))
    have hxk_N : xk ∈ N := mem_cthickening_of_dist_le xk ak 1 A hak
      (hdist_ak.symm ▸ (hlt_min.trans_le (min_le_right _ _)).le)
    have hflow_dist : dist (forwardFlow f s xk) (forwardFlow f s ak) < ε := by
      refine huc_δ (s, xk) ⟨hs_mem, hxk_N⟩ (s, ak) ⟨hs_mem, self_subset_cthickening _ hak⟩ ?_
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, ← hdist_ak]
      exact hlt_min.trans_le (min_le_left _ _)
    have hsplit : forwardFlow f t x = forwardFlow f s xk := by
      rw [show t = s + k * h by dsimp [s]; ring,
        forwardFlow_add hlip hf hs_mem.1 (mul_nonneg k.cast_nonneg hh.le)]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg infDist_nonneg, hsplit]
    exact (infDist_le_dist_of_mem (hA.mapsTo hs_mem.1 hak)).trans_lt hflow_dist
  · simp_rw [forwardFlow_iterate hlip hf hh.le _ x]
    exact hx.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hh)
end SampledBasin

section StepComparisonFunctions
/-- Exact one-step disturbance amplification $\alpha_h(r) = r (e^{L h} - 1) / L$ ($r h$ at
$L = 0$). -/
def alphaStep (L h r : ℝ) : ℝ := if L = 0 then r * h else r * (Real.exp (L * h) - 1) / L
theorem alphaStep_def (L h r : ℝ) :
    alphaStep L h r = if L = 0 then r * h else r * (Real.exp (L * h) - 1) / L := rfl
@[simp, grind =] theorem alphaStep_zero_left (h r : ℝ) : alphaStep 0 h r = r * h := by
  simp [alphaStep]
theorem alphaStep_of_ne_zero {L : ℝ} (hL : L ≠ 0) (h r : ℝ) :
    alphaStep L h r = r * (Real.exp (L * h) - 1) / L := by simp [alphaStep, hL]
@[simp, grind =] theorem alphaStep_zero_right (L h : ℝ) : alphaStep L h 0 = 0 := by
  by_cases hL : L = 0 <;> simp [alphaStep, hL]
@[simp, grind =] theorem alphaStep_zero_step (L r : ℝ) : alphaStep L 0 r = 0 := by
  by_cases hL : L = 0 <;> simp [alphaStep, hL]
theorem alphaStep_mul (L h c r : ℝ) : alphaStep L h (c * r) = c * alphaStep L h r := by
  by_cases hL : L = 0 <;> simp only [alphaStep, hL, ↓reduceIte] <;> ring
theorem alphaStep_pos {L h r : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hr : 0 < r) : 0 < alphaStep L h r := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp [mul_pos hr hh]
  · rw [alphaStep_of_ne_zero hL_pos.ne']
    have : 0 < Real.exp (L * h) - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hL_pos hh))
    positivity
theorem alphaStep_nonneg {L h r : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) (hr : 0 ≤ r) :
    0 ≤ alphaStep L h r := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp [mul_nonneg hr hh]
  · rw [alphaStep_of_ne_zero hL_pos.ne']
    have : 0 ≤ Real.exp (L * h) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hL_pos.le hh))
    positivity
theorem mul_le_alphaStep {L r : ℝ} (hL : 0 ≤ L) (h : ℝ) (hr : 0 ≤ r) : r * h ≤ alphaStep L h r := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · simp
  · rw [alphaStep_of_ne_zero hL_pos.ne', le_div_iff₀ hL_pos]
    have hexp : L * h ≤ Real.exp (L * h) - 1 := by linarith [Real.add_one_le_exp (L * h)]
    exact (by ring : r * h * L = r * (L * h)).trans_le (mul_le_mul_of_nonneg_left hexp hr)
theorem alphaStep_strictMono {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) : StrictMono (alphaStep L h) :=
  fun r₁ r₂ hlt ↦ by
    rw [show alphaStep L h r₁ = r₁ * alphaStep L h 1 by simpa using alphaStep_mul L h r₁ 1,
      show alphaStep L h r₂ = r₂ * alphaStep L h 1 by simpa using alphaStep_mul L h r₂ 1]
    exact mul_lt_mul_of_pos_right hlt (alphaStep_pos hL hh zero_lt_one)
theorem alphaStep_mono {L h : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h) : Monotone (alphaStep L h) :=
  fun r₁ r₂ hle ↦ by
    rw [show alphaStep L h r₁ = r₁ * alphaStep L h 1 by simpa using alphaStep_mul L h r₁ 1,
      show alphaStep L h r₂ = r₂ * alphaStep L h 1 by simpa using alphaStep_mul L h r₂ 1]
    exact mul_le_mul_of_nonneg_right hle (alphaStep_nonneg hL hh zero_le_one)
theorem alphaStep_div_one {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (ε : ℝ) :
    alphaStep L h (ε / alphaStep L h 1) = ε := by
  have h1 : 0 < alphaStep L h 1 := alphaStep_pos hL hh zero_lt_one
  rw [show ε / alphaStep L h 1 = (ε / alphaStep L h 1) * 1 by ring, alphaStep_mul,
    div_mul_cancel₀ _ h1.ne']

/-- Discrete-to-continuous interpolation rate $\beta_h(\varepsilon) = (1 / h + L) \varepsilon$. -/
def betaStep (L h ε : ℝ) : ℝ := (1 / h + L) * ε
theorem betaStep_def (L h ε : ℝ) : betaStep L h ε = (1 / h + L) * ε := rfl
@[simp, grind =] theorem betaStep_zero_right (L h : ℝ) : betaStep L h 0 = 0 := by simp [betaStep]
theorem betaStep_pos {L h ε : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hε : 0 < ε) : 0 < betaStep L h ε := by
  rw [betaStep_def]; positivity
theorem betaStep_nonneg {L h ε : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (hε : 0 ≤ ε) :
    0 ≤ betaStep L h ε := by rw [betaStep_def]; positivity
theorem betaStep_strictMono {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) : StrictMono (betaStep L h) :=
  fun _ _ hlt ↦ mul_lt_mul_of_pos_left hlt (by positivity)
theorem betaStep_mono {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) : Monotone (betaStep L h) :=
  (betaStep_strictMono hL hh).monotone
theorem betaStep_div_cancel {L h : ℝ} (hL : 0 ≤ L) (hh : 0 < h) (r : ℝ) :
    betaStep L h (r / (1 / h + L)) = r := by
  rw [betaStep_def]; exact mul_div_cancel₀ _ (by positivity : (0 : ℝ) < 1 / h + L).ne'
end StepComparisonFunctions

/-! ## 5. Nonautonomous Skew-Product Cocycle Trajectories -/

section NonautonomousCocycle
variable {Ω E : Type*} [TopologicalSpace Ω] [NormedAddCommGroup E]

/-- A jointly continuous fiberwise `L`-Lipschitz field driven by `θ` plus an $L^1$ control on
`[0, t]` is Carathéodory-Lipschitz. -/
theorem isCaratheodoryLipschitzOn_na_add_control (θ : Flow ℝ Ω) {f : Ω → E → E}
    (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))
    (ω : Ω) {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t)) :
    ODE.IsCaratheodoryLipschitzOn (fun τ x ↦ f (θ τ ω) x + u τ) 0 t (fun _ ↦ (L : ℝ)) := by
  have hf_c : ∀ x : E, Continuous (fun τ : ℝ ↦ f (θ τ ω) x) := fun x ↦
    hcont.comp ((θ.continuous continuous_id continuous_const).prodMk continuous_const)
  refine ⟨ht, integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne),
    Eventually.of_forall fun _ ↦ L.coe_nonneg,
    fun x ↦ (hf_c x).aestronglyMeasurable.add hu.aestronglyMeasurable,
    (hf_c 0).integrableOn_Icc.add hu, Eventually.of_forall fun τ x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub]; simpa [dist_eq_norm] using (hL (θ τ ω)).dist_le_mul x y

variable [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is a **nonautonomous controlled fiber trajectory** above `ω : Ω` for
$\dot{x} = f(\theta_\tau \omega, x) + u(\tau)$ on `[0, t]` starting at `x₀`. -/
def IsNAControlledTrajectoryOn (θ : Flow ℝ Ω) (f : Ω → E → E) (u : ℝ → E) (ω : Ω) (x₀ : E)
    (t : ℝ) (γ : ℝ → E) : Prop :=
  0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧
    ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (θ τ ω) (γ τ) + u τ)
theorem isNAControlledTrajectoryOn_def (θ : Flow ℝ Ω) (f : Ω → E → E) (u : ℝ → E) (ω : Ω)
    (x₀ : E) (t : ℝ) (γ : ℝ → E) :
    IsNAControlledTrajectoryOn θ f u ω x₀ t γ = (0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (θ τ ω) (γ τ) + u τ)) := rfl
@[grind =] theorem isNAControlledTrajectoryOn_iff {θ : Flow ℝ Ω} {f : Ω → E → E} {u : ℝ → E}
    {ω : Ω} {x₀ : E} {t : ℝ} {γ : ℝ → E} : IsNAControlledTrajectoryOn θ f u ω x₀ t γ ↔
      0 ≤ t ∧ ContinuousOn γ (Icc 0 t) ∧
        ∀ s ∈ Icc 0 t, γ s = x₀ + ∫ τ in 0..s, (f (θ τ ω) (γ τ) + u τ) := Iff.rfl

namespace IsNAControlledTrajectoryOn
section Accessors
variable {θ : Flow ℝ Ω} {f : Ω → E → E} {u : ℝ → E} {ω : Ω} {x₀ : E} {t : ℝ} {γ : ℝ → E}
theorem nonneg (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) : 0 ≤ t := hγ.1
theorem continuousOn (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) :
    ContinuousOn γ (Icc 0 t) := hγ.2.1
theorem eq_add_intervalIntegral (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) {s : ℝ}
    (hs : s ∈ Icc 0 t) : γ s = x₀ + ∫ τ in 0..s, (f (θ τ ω) (γ τ) + u τ) := hγ.2.2 s hs
theorem apply_zero (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) : γ 0 = x₀ := by
  simpa using hγ.eq_add_intervalIntegral ⟨le_rfl, hγ.nonneg⟩
theorem restrict (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) {s : ℝ} (hs0 : 0 ≤ s)
    (hst : s ≤ t) : IsNAControlledTrajectoryOn θ f u ω x₀ s γ :=
  ⟨hs0, hγ.continuousOn.mono (Icc_subset_Icc_right hst),
    fun _ hr ↦ hγ.eq_add_intervalIntegral ⟨hr.1, hr.2.trans hst⟩⟩
end Accessors
end IsNAControlledTrajectoryOn

section NAFlow
variable [CompleteSpace E] (θ : Flow ℝ Ω) (f : Ω → E → E)
  (hcont : Continuous (Function.uncurry f)) {L : ℝ≥0} (hL : ∀ ω, LipschitzWith L (f ω))

/-- Canonical Carathéodory controlled fiber trajectory on `[0, t]`. -/
def naControlledTrajectory {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t) (hu : IntegrableOn u (Icc 0 t))
    (ω : Ω) (x₀ : E) : ℝ → E :=
  (isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht hu).forwardSol x₀
@[simp, grind =] theorem naControlledTrajectory_zero {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntegrableOn u (Icc 0 t)) (ω : Ω) (x₀ : E) :
    naControlledTrajectory θ f hcont hL ht hu ω x₀ 0 = x₀ :=
  (isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht hu).forwardSol_initial x₀
theorem isNAControlledTrajectoryOn_naControlledTrajectory {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntegrableOn u (Icc 0 t)) (ω : Ω) (x₀ : E) :
    IsNAControlledTrajectoryOn θ f u ω x₀ t (naControlledTrajectory θ f hcont hL ht hu ω x₀) :=
  ⟨ht, (isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht hu).continuousOn_forwardSol x₀,
    (isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht
      hu).forwardSol_eq_add_intervalIntegral x₀⟩
theorem eq_naControlledTrajectory {u : ℝ → E} {t : ℝ} (ht : 0 ≤ t)
    (hu : IntegrableOn u (Icc 0 t)) {ω : Ω} {x₀ : E} {γ : ℝ → E}
    (hγ : IsNAControlledTrajectoryOn θ f u ω x₀ t γ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    γ s = naControlledTrajectory θ f hcont hL ht hu ω x₀ s :=
  (isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht
    hu).eqOn_forwardSol_of_eq_add_intervalIntegral hγ.continuousOn hγ.2.2 hs

/-- The **unperturbed nonautonomous cocycle** $\varphi(t, \omega, x)$ of
$\dot{x} = f(\theta_\tau \omega, x)$ on `[0, ∞)` (clamped to `x` for `t ≤ 0`). -/
def naFlow (t : ℝ) (ω : Ω) (x : E) : E :=
  naControlledTrajectory θ f hcont hL (le_max_right t 0)
    (integrableOn_zero (s := Icc 0 (max t 0))) ω x (max t 0)
theorem naFlow_of_nonpos {t : ℝ} (ht : t ≤ 0) (ω : Ω) (x : E) :
    naFlow θ f hcont hL t ω x = x := by
  dsimp only [naFlow]; simp_rw [max_eq_right ht]
  exact naControlledTrajectory_zero θ f hcont hL le_rfl integrableOn_zero ω x
@[simp, grind =] theorem naFlow_zero (ω : Ω) (x : E) : naFlow θ f hcont hL 0 ω x = x :=
  naFlow_of_nonpos θ f hcont hL le_rfl ω x
theorem naFlow_eq_naControlledTrajectory_zero {T : ℝ} (hT : 0 ≤ T) (ω : Ω) (x : E) {s : ℝ}
    (hs : s ∈ Icc 0 T) : naFlow θ f hcont hL s ω x =
      naControlledTrajectory θ f hcont hL hT integrableOn_zero ω x s := by
  dsimp only [naFlow]; simp_rw [max_eq_left hs.1]
  exact (eq_naControlledTrajectory θ f hcont hL hs.1 integrableOn_zero
    ((isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL hT
      integrableOn_zero ω x).restrict hs.1 hs.2) ⟨hs.1, le_rfl⟩).symm
theorem isNAControlledTrajectoryOn_zero_naFlow {T : ℝ} (hT : 0 ≤ T) (ω : Ω) (x : E) :
    IsNAControlledTrajectoryOn θ f 0 ω x T (fun s ↦ naFlow θ f hcont hL s ω x) := by
  have hγ := isNAControlledTrajectoryOn_naControlledTrajectory θ f hcont hL hT integrableOn_zero ω x
  have heq : EqOn (fun s ↦ naFlow θ f hcont hL s ω x)
      (naControlledTrajectory θ f hcont hL hT integrableOn_zero ω x) (Icc 0 T) :=
    fun _ hs ↦ naFlow_eq_naControlledTrajectory_zero θ f hcont hL hT ω x hs
  refine ⟨hT, hγ.continuousOn.congr heq, fun s hs ↦ ?_⟩
  rw [heq hs, hγ.eq_add_intervalIntegral hs]; congr 1
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
  rw [uIoc_of_le hs.1] at hτ; simp only [Pi.zero_apply, heq ⟨hτ.1.le, hτ.2.trans hs.2⟩]
theorem naFlow_eq_add_intervalIntegral {t : ℝ} (ht : 0 ≤ t) (ω : Ω) (x : E) :
    naFlow θ f hcont hL t ω x = x + ∫ τ in 0..t, f (θ τ ω) (naFlow θ f hcont hL τ ω x) := by
  simpa using (isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL ht ω x).eq_add_intervalIntegral
    ⟨ht, le_rfl⟩

/-- **Cocycle identity** $\varphi(t + s, \omega, x) = \varphi(t, \theta_s \omega,
\varphi(s, \omega, x))$ for `t, s ≥ 0`. -/
theorem naFlow_add {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) (ω : Ω) (x : E) :
    naFlow θ f hcont hL (t + s) ω x =
      naFlow θ f hcont hL t (θ s ω) (naFlow θ f hcont hL s ω x) := by
  let γ : ℝ → E := fun τ ↦ naFlow θ f hcont hL τ ω x
  have hγ_ts := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL (add_nonneg ht hs) ω x
  have hshift : IsNAControlledTrajectoryOn θ f 0 (θ s ω) (γ s) t (fun r ↦ γ (r + s)) := by
    have hmaps : MapsTo (fun r : ℝ ↦ r + s) (Icc 0 t) (Icc 0 (t + s)) :=
      fun _ hr ↦ ⟨add_nonneg hr.1 hs, add_le_add_left hr.2 s⟩
    have hfγ : ContinuousOn (fun τ ↦ f (θ τ ω) (γ τ)) (Icc 0 (t + s)) := hcont.comp_continuousOn
      ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ_ts.continuousOn)
    refine ⟨ht, hγ_ts.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
      fun r hr ↦ ?_⟩
    have hi₁ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ τ)) volume 0 s :=
      ContinuousOn.intervalIntegrable
        (hfγ.mono (uIcc_of_le hs ▸ Icc_subset_Icc_right (le_add_of_nonneg_left ht)))
    have hi₂ : IntervalIntegrable (fun τ ↦ f (θ τ ω) (γ τ)) volume s (r + s) :=
      ContinuousOn.intervalIntegrable (hfγ.mono (uIcc_of_le (le_add_of_nonneg_left hr.1) ▸
        fun _ hu ↦ ⟨hs.trans hu.1, hu.2.trans (add_le_add_left hr.2 s)⟩))
    dsimp only [γ]; simp only [Pi.zero_apply, add_zero]
    rw [naFlow_eq_add_intervalIntegral θ f hcont hL (add_nonneg hr.1 hs) ω x,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← add_assoc,
      ← naFlow_eq_add_intervalIntegral θ f hcont hL hs ω x]
    congr 1
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun τ ↦ f (θ τ ω) (γ τ)) s (a := 0) (b := r)
    rw [zero_add] at hcomp; rw [← hcomp]
    exact intervalIntegral.integral_congr fun τ _ ↦ by rw [Flow.map_add]
  exact (eq_naControlledTrajectory θ f hcont hL ht integrableOn_zero hshift ⟨ht, le_rfl⟩).trans
    (naFlow_eq_naControlledTrajectory_zero θ f hcont hL ht (θ s ω) (γ s) ⟨ht, le_rfl⟩).symm

/-- Continuity of `(ω, x) ↦ naFlow θ f hcont hL t ω x` for `t ≥ 0`. -/
theorem continuous_naFlow_apply {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun p : Ω × E ↦ naFlow θ f hcont hL t p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨ω₀, x₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let γ₀ : ℝ → E := fun τ ↦ naFlow θ f hcont hL τ ω₀ x₀
  have hγ₀_sol := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL ht ω₀ x₀
  let Φ : Icc (0 : ℝ) t × Ω → ℝ := fun q ↦ ‖f (θ q.1.1 q.2) (γ₀ q.1.1) - f (θ q.1.1 ω₀) (γ₀ q.1.1)‖
  have hγ₀_sub : Continuous (fun q : Icc (0 : ℝ) t × Ω ↦ γ₀ q.1.1) :=
    hγ₀_sol.continuousOn.comp_continuous continuous_fst.subtype_val fun q ↦ q.1.2
  have hΦ_cont : Continuous Φ :=
    ((hcont.comp ((θ.continuous continuous_fst.subtype_val continuous_snd).prodMk hγ₀_sub)).sub
      (hcont.comp ((θ.continuous continuous_fst.subtype_val continuous_const).prodMk hγ₀_sub))).norm
  let δ_f : ℝ := (ε / 2) / ((t + 1) * Real.exp (L * t))
  have hδ_f : 0 < δ_f := by positivity
  obtain ⟨U_t, V_ω, -, hV_open, hUt, hω₀V, htube⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := ω₀)) (isOpen_Iio.preimage hΦ_cont) fun q hq ↦ by
      rcases hq with ⟨-, hq2⟩; rw [mem_singleton_iff] at hq2; change Φ q < δ_f; simp [Φ, hq2, hδ_f]
  let δ_x : ℝ := (ε / 2) / Real.exp (L * t)
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod (hV_open.mem_nhds (hω₀V rfl))
    (ball_mem_nhds x₀ (by positivity : 0 < δ_x))] with p hp
  rcases p with ⟨ω, x⟩; rcases hp with ⟨hωV, hx_ball⟩
  have hγ_sol := isNAControlledTrajectoryOn_zero_naFlow θ f hcont hL ht ω x
  have hcara : ODE.IsCaratheodoryLipschitzOn (fun τ z ↦ f (θ τ ω) z) 0 t (fun _ ↦ (L : ℝ)) := by
    simpa only [add_zero] using
      isCaratheodoryLipschitzOn_na_add_control θ hcont hL ω ht integrableOn_zero
  have hf₂_c : ContinuousOn (fun τ ↦ f (θ τ ω₀) (γ₀ τ)) (Icc 0 t) := hcont.comp_continuousOn
    ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ₀_sol.continuousOn)
  have hf₁_c : ContinuousOn (fun τ ↦ f (θ τ ω) (γ₀ τ)) (Icc 0 t) := hcont.comp_continuousOn
    ((θ.continuous continuous_id continuous_const).continuousOn.prodMk hγ₀_sol.continuousOn)
  have hpert := ODE.norm_sub_le_of_eq_add_intervalIntegral hcara hγ_sol.continuousOn
    hγ₀_sol.continuousOn hf₂_c.integrableOn_Icc
    (fun r hr ↦ by rw [hγ_sol.apply_zero]; simpa using hγ_sol.eq_add_intervalIntegral hr)
    (fun r hr ↦ by rw [hγ₀_sol.apply_zero]; simpa using hγ₀_sol.eq_add_intervalIntegral hr)
    t ⟨ht, le_rfl⟩
  have hdiff_i : IntervalIntegrable
      (fun τ ↦ ‖f (θ τ ω) (γ₀ τ) - f (θ τ ω₀) (γ₀ τ)‖) volume 0 t :=
    ContinuousOn.intervalIntegrable ((hf₁_c.sub hf₂_c).norm.mono (uIcc_of_le ht ▸ Subset.rfl))
  have hint_le : (∫ τ in 0..t, ‖f (θ τ ω) (γ₀ τ) - f (θ τ ω₀) (γ₀ τ)‖) ≤ (t + 1) * δ_f :=
    (intervalIntegral.integral_mono_on ht hdiff_i intervalIntegrable_const fun τ hτ ↦
      (htube (mk_mem_prod (hUt (mem_univ ⟨τ, hτ⟩)) hωV)).le).trans
      (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by linarith) hδ_f.le)
  have hexp_eq : Real.exp (∫ _ in 0..t, (L : ℝ)) = Real.exp (L * t) := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [dist_eq_norm]; have hx_lt : ‖x - x₀‖ < δ_x := by simpa [dist_eq_norm] using hx_ball
  rw [show ‖naFlow θ f hcont hL 0 ω x - γ₀ 0‖ = ‖x - x₀‖ by simp [γ₀], hexp_eq] at hpert
  calc ‖naFlow θ f hcont hL t ω x - naFlow θ f hcont hL t ω₀ x₀‖
    _ ≤ (‖x - x₀‖ + (t + 1) * δ_f) * Real.exp (L * t) :=
        hpert.trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl hint_le) (Real.exp_pos _).le)
    _ < (δ_x + (t + 1) * δ_f) * Real.exp (L * t) :=
        mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)
    _ = ε := by
        dsimp only [δ_x, δ_f]
        field_simp [(by linarith : (0 : ℝ) < t + 1).ne', (Real.exp_pos _).ne']; ring
end NAFlow
end NonautonomousCocycle

end Papers.arxiv_2608_02933
