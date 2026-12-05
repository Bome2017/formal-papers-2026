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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exact Sampling Laws for Attractor Intensity

Quantitative comparison between the continuous-time attractor intensity $\mu(A)$ of an autonomous
semiflow $\dot{x} = f(x)$ and the discrete-time intensity $\mu_h(A)$ of its exact time-$h$ map
$F_h = \phi^h$, proved under standard Lean axioms:

1. **One-step linear endpoint-error interpolation and discrete-to-continuous reachability**:
   `stepInterpolation`, `stepInterpolationControl`, Carathéodory/AC trajectory properties, refined
   pointwise control bounds, and $\mathcal{P}_\varepsilon^{F_h}(S) \subseteq
   \mathcal{P}_{\beta_h(\varepsilon)}(S)$.
2. **One-step Grönwall control error, grid alignment, and continuous-to-discrete reachability**:
   strict error bound $\|x_u(h; x) - \phi^h(x)\| < \alpha_h(r)$, exact invariant-attractor
   grid alignment on $[0, N h]$ preserving the $L^\infty$ control norm, and
   $\mathcal{P}_r(A) \subseteq \mathcal{P}_{\alpha_h(r)}^{F_h}(A)$.
3. **Exact sampling theorem, zero/infinite intensity regimes, and localized hypotheses**:
   two-sided bounds $\frac{h \mu(A)}{1 + L h} \le \mu_h(A) \le \alpha_h(\mu(A))$, convergence
   $\lim_{h \downarrow 0} \mu_h(A) / h = \mu(A)$, zero/infinite intensity equivalences, and
   localized bounds on a common compactly contained trapping neighborhood $K \Subset U$.

## Main declarations

* `Papers.«arxiv-2608.02933».stepInterpolation`, `stepInterpolationControl`,
  `isControlledTrajectoryOn_stepInterpolation`, `norm_stepInterpolationControl_le_refined`,
  `discreteReachableSet_forwardFlow_subset_reachableSet`
* `Papers.«arxiv-2608.02933».norm_sub_forwardFlow_lt_alphaStep`,
  `exists_aligned_controlledTrajectory`, `reachableSet_subset_discreteReachableSet_forwardFlow`
* `Papers.«arxiv-2608.02933».sampledIntensity_bounds`, `tendsto_sampledIntensity_div`,
  `sampledIntensityENNReal_eq_top_iff`, `sampledIntensity_eq_zero_of_continuousIntensity_eq_zero`,
  `sampledIntensity_bounds_of_lipschitzOnWith`,
  `sampledIntensity_bounds_of_compactlyContained`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{thm:sampling}`, `\label{eq:sampling-main-bounds}`, `\label{eq:sampling-main-limit}`,
  `\label{rem:zero-infinite-intensity}`, `\label{rem:localized-sampling}`,
  `\label{eq:linear-step-interpolation}`, `\label{lem:discrete-step-interpolation}`,
  `\label{eq:interpolation-control}`, `\label{eq:interpolation-control-bound-refined}`,
  `\label{prop:discrete-to-continuous}`, `\label{lem:one-step-control-error}`,
  `\label{lem:sampling-time-alignment}`, `\label{prop:continuous-to-discrete}`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Trajectory & Control Gluing, Shifting, and Grönwall Helpers -/

section TrajectoryGluingAndShifting

private lemma measurePreserving_sub_right_restrict_Icc (T₁ T₂ : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s - T₁)
      (volume.restrict (Icc T₁ (T₁ + T₂))) (volume.restrict (Icc 0 T₂)) := by
  have hpre : (fun s : ℝ ↦ s - T₁) ⁻¹' Icc 0 T₂ = Icc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (measurePreserving_sub_right (volume : Measure ℝ) T₁).restrict_preimage
    (s := Icc 0 T₂) measurableSet_Icc
  rwa [hpre] at hmp

private lemma measurePreserving_add_right_restrict_Icc (a d : ℝ) :
    MeasurePreserving (fun s : ℝ ↦ s + a)
      (volume.restrict (Icc 0 d)) (volume.restrict (Icc a (d + a))) := by
  have hpre : (fun s : ℝ ↦ s + a) ⁻¹' Icc a (d + a) = Icc 0 d := by
    ext s; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hmp := (measurePreserving_add_right (volume : Measure ℝ) a).restrict_preimage
    (s := Icc a (d + a)) measurableSet_Icc
  rwa [hpre] at hmp

private lemma restrict_Icc_inter_Iic {T₁ T₂ : ℝ} (hT₂ : 0 ≤ T₂) :
    (volume.restrict (Icc 0 (T₁ + T₂))).restrict (Iic T₁) = volume.restrict (Icc 0 T₁) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1; ext s; simp only [mem_inter_iff, mem_Iic, mem_Icc]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans (by linarith)⟩⟩

private lemma restrict_Icc_inter_compl_Iic {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) :
    (volume.restrict (Icc 0 (T₁ + T₂))).restrict (Iic T₁)ᶜ =
      volume.restrict (Icc T₁ (T₁ + T₂)) := by
  rw [compl_Iic, Measure.restrict_restrict measurableSet_Ioi]
  have hinter : Ioi T₁ ∩ Icc 0 (T₁ + T₂) = Ioc T₁ (T₁ + T₂) := by
    ext s; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hT₁.trans h1.le, h2⟩⟩
  rw [hinter]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private lemma glueForward_eq_piecewise {α : Type*} (T₁ : ℝ) (u₁ u₂ : ℝ → α) :
    ODE.glueForward T₁ u₁ u₂ = (Iic T₁).piecewise u₁ (fun s ↦ u₂ (s - T₁)) := by
  ext s; simp [ODE.glueForward_def, Set.piecewise, mem_Iic]

private lemma aestronglyMeasurable_glueForward {F : Type*} [NormedAddCommGroup F]
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → F}
    (hu₁ : AEStronglyMeasurable u₁ (volume.restrict (Icc 0 T₁)))
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T₂))) :
    AEStronglyMeasurable (ODE.glueForward T₁ u₁ u₂) (volume.restrict (Icc 0 (T₁ + T₂))) := by
  rw [glueForward_eq_piecewise]
  refine AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet ?_ ?_
  · rwa [restrict_Icc_inter_Iic hT₂]
  · rw [restrict_Icc_inter_compl_Iic hT₁]
    exact hu₂.comp_quasiMeasurePreserving
      (measurePreserving_sub_right_restrict_Icc T₁ T₂).quasiMeasurePreserving

private lemma eLpNorm_top_glueForward {F : Type*} [NormedAddCommGroup F]
    {T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → F}
    (hu₂ : AEStronglyMeasurable u₂ (volume.restrict (Icc 0 T₂))) :
    eLpNorm (ODE.glueForward T₁ u₁ u₂) ⊤ (volume.restrict (Icc 0 (T₁ + T₂))) =
      max (eLpNorm u₁ ⊤ (volume.restrict (Icc 0 T₁)))
        (eLpNorm u₂ ⊤ (volume.restrict (Icc 0 T₂))) := by
  rw [glueForward_eq_piecewise,
    eLpNorm_top_piecewise u₁ (fun s ↦ u₂ (s - T₁)) measurableSet_Iic.nullMeasurableSet,
    restrict_Icc_inter_Iic hT₂, restrict_Icc_inter_compl_Iic hT₁]
  congr 1
  exact eLpNorm_comp_measurePreserving hu₂ (measurePreserving_sub_right_restrict_Icc T₁ T₂)

private lemma glueForward_mem_admissibleControls {E : Type*} [NormedAddCommGroup E]
    {r T₁ T₂ : ℝ} (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) {u₁ u₂ : ℝ → E}
    (hu₁ : u₁ ∈ admissibleControls r T₁) (hu₂ : u₂ ∈ admissibleControls r T₂) :
    ODE.glueForward T₁ u₁ u₂ ∈ admissibleControls r (T₁ + T₂) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu₁; exact hu₁.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu₁ hu₂ ⊢
    subst hu₁ hu₂; ext s; simp [ODE.glueForward_def]
  · rw [mem_admissibleControls_of_pos hpos] at hu₁ hu₂ ⊢
    refine ⟨aestronglyMeasurable_glueForward hT₁ hT₂ hu₁.1 hu₂.1, ?_⟩
    rw [eLpNorm_top_glueForward hT₁ hT₂ hu₂.1]
    exact max_lt hu₁.2 hu₂.2

private lemma shift_mem_admissibleControls {E : Type*} [NormedAddCommGroup E]
    {r T a d : ℝ} (ha : 0 ≤ a) (had : a + d ≤ T) {u : ℝ → E}
    (hu : u ∈ admissibleControls r T) :
    (fun s ↦ u (s + a)) ∈ admissibleControls r d := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu; exact hu.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu ⊢; subst hu; rfl
  · rw [mem_admissibleControls_of_pos hpos] at hu ⊢
    have hsub : Icc a (d + a) ⊆ Icc 0 T := fun _ hs ↦ ⟨ha.trans hs.1, hs.2.trans (by linarith)⟩
    have hmp := measurePreserving_add_right_restrict_Icc a d
    have hu_sub : AEStronglyMeasurable u (volume.restrict (Icc a (d + a))) :=
      hu.1.mono_measure (Measure.restrict_mono hsub le_rfl)
    refine ⟨hu_sub.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving, ?_⟩
    have heq : eLpNorm (fun s ↦ u (s + a)) ⊤ (volume.restrict (Icc 0 d)) =
        eLpNorm u ⊤ (volume.restrict (Icc a (d + a))) :=
      eLpNorm_comp_measurePreserving hu_sub hmp
    rw [heq]
    exact (eLpNorm_mono_measure u (Measure.restrict_mono hsub le_rfl)).trans_lt hu.2

section ControlledSolOps
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Concatenating adjacent controlled trajectories `γ₁` on `[0, T₁]` and `γ₂` on `[0, T₂]` with
matching junction `γ₂ 0 = γ₁ T₁` yields a controlled trajectory on `[0, T₁ + T₂]`. -/
theorem IsControlledTrajectoryOn.glue {f : E → E} {u₁ u₂ : ℝ → E} {x₀ : E} {T₁ T₂ : ℝ}
    {γ₁ γ₂ : ℝ → E} (hγ₁ : IsControlledTrajectoryOn f u₁ x₀ T₁ γ₁)
    (hγ₂ : IsControlledTrajectoryOn f u₂ (γ₁ T₁) T₂ γ₂)
    (hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + u₁ τ) (Icc 0 T₁))
    (hg₂ : IntegrableOn (fun τ ↦ f (γ₂ τ) + u₂ τ) (Icc 0 T₂)) :
    IsControlledTrajectoryOn f (ODE.glueForward T₁ u₁ u₂) x₀ (T₁ + T₂)
      (ODE.glueForward T₁ γ₁ γ₂) := by
  let γ := ODE.glueForward T₁ γ₁ γ₂
  let u := ODE.glueForward T₁ u₁ u₂
  have hT₁ := hγ₁.nonneg; have hT₂ := hγ₂.nonneg
  have hmatch : γ₂ 0 = γ₁ T₁ := hγ₂.apply_zero
  have hγ_left : EqOn γ γ₁ (Icc 0 T₁) := fun _ hs ↦ ODE.glueForward_of_le γ₁ γ₂ hs.2
  have hγ_right : EqOn γ (fun s ↦ γ₂ (s - T₁)) (Icc T₁ (T₁ + T₂)) :=
    fun _ hs ↦ ODE.glueForward_eq_right hmatch hs.1
  have hmaps₂ : MapsTo (fun s : ℝ ↦ s - T₁) (Icc T₁ (T₁ + T₂)) (Icc 0 T₂) :=
    fun _ hs ↦ ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  have hcont : ContinuousOn γ (Icc 0 (T₁ + T₂)) := by
    have hc₁ : ContinuousOn γ (Icc 0 T₁) := hγ₁.continuousOn.congr hγ_left
    have hc₂ : ContinuousOn γ (Icc T₁ (T₁ + T₂)) :=
      (hγ₂.continuousOn.comp (by fun_prop) hmaps₂).congr hγ_right
    intro t ht
    rcases lt_trichotomy t T₁ with hlt | rfl | hgt
    · exact (hc₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun _ hs ↦ ⟨hs.1.1, hs.2.le⟩)
    · rw [← Icc_union_Icc_eq_Icc hT₁ (le_add_of_nonneg_right hT₂)]
      exact continuousWithinAt_union.mpr
        ⟨hc₁ t ⟨hT₁, le_rfl⟩, hc₂ t ⟨le_rfl, le_add_of_nonneg_right hT₂⟩⟩
    · exact (hc₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin
        (mem_of_superset (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)) fun _ hs ↦ ⟨hs.2.le, hs.1.2⟩)
  refine ⟨add_nonneg hT₁ hT₂, hcont, fun s hs ↦ ?_⟩
  by_cases hsT₁ : s ≤ T₁
  · rw [ODE.glueForward_of_le γ₁ γ₂ hsT₁, hγ₁.eq_add_intervalIntegral ⟨hs.1, hsT₁⟩]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ ?_)
    rw [uIoc_of_le hs.1] at hτ
    have hτle : τ ≤ T₁ := hτ.2.trans hsT₁
    rw [ODE.glueForward_of_le _ _ hτle, ODE.glueForward_of_le _ _ hτle]
  · have hs_gt : T₁ < s := not_le.mp hsT₁
    have hs_sub : s - T₁ ∈ Icc 0 T₂ := ⟨sub_nonneg.mpr hs_gt.le, by linarith [hs.2]⟩
    have hi₁_base : IntervalIntegrable (fun τ ↦ f (γ₁ τ) + u₁ τ) volume 0 T₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT₁).mpr hg₁
    have heq₁ : EqOn (fun τ ↦ f (γ τ) + u τ) (fun τ ↦ f (γ₁ τ) + u₁ τ) (uIoc 0 T₁) := by
      rw [uIoc_of_le hT₁]; intro τ hτ
      dsimp only [γ, u]
      rw [ODE.glueForward_of_le _ _ hτ.2, ODE.glueForward_of_le _ _ hτ.2]
    have hi₁ : IntervalIntegrable (fun τ ↦ f (γ τ) + u τ) volume 0 T₁ :=
      hi₁_base.congr heq₁.symm
    have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - T₁)
        (volume.restrict (Icc T₁ s)) (volume.restrict (Icc 0 (s - T₁))) := by
      simpa only [add_sub_cancel] using measurePreserving_sub_right_restrict_Icc T₁ (s - T₁)
    have hg₂_shift : IntegrableOn (fun τ ↦ f (γ₂ (τ - T₁)) + u₂ (τ - T₁)) (Icc T₁ s) :=
      hmp.integrable_comp_of_integrable (hg₂.mono_set (Icc_subset_Icc_right hs_sub.2))
    have hi₂_base : IntervalIntegrable (fun τ ↦ f (γ₂ (τ - T₁)) + u₂ (τ - T₁)) volume T₁ s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs_gt.le).mpr hg₂_shift
    have heq₂ : EqOn (fun τ ↦ f (γ τ) + u τ)
        (fun τ ↦ f (γ₂ (τ - T₁)) + u₂ (τ - T₁)) (uIoc T₁ s) := by
      rw [uIoc_of_le hs_gt.le]; intro τ hτ
      dsimp only [γ, u]
      rw [ODE.glueForward_of_gt _ _ hτ.1, ODE.glueForward_of_gt _ _ hτ.1]
    have hi₂ : IntervalIntegrable (fun τ ↦ f (γ τ) + u τ) volume T₁ s :=
      hi₂_base.congr heq₂.symm
    rw [ODE.glueForward_of_gt γ₁ γ₂ hs_gt, hγ₂.eq_add_intervalIntegral hs_sub,
      hγ₁.eq_add_intervalIntegral ⟨hT₁, le_rfl⟩,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, add_assoc]
    congr 2
    · exact (intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ heq₁ hτ)).symm
    · rw [intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ ↦ heq₂ hτ)]
      simpa only [sub_self] using
        (intervalIntegral.integral_comp_sub_right (fun τ ↦ f (γ₂ τ) + u₂ τ) T₁ (a := T₁) (b := s))
          |>.symm

/-- Time-shifting a controlled trajectory `γ` on `[0, T]` to `[a, a + d] ⊆ [0, T]` gives a
controlled trajectory on `[0, d]` starting at `γ a`. -/
theorem IsControlledTrajectoryOn.shift {f : E → E} {u : ℝ → E} {x₀ : E} {T a d : ℝ} {γ : ℝ → E}
    (hγ : IsControlledTrajectoryOn f u x₀ T γ) (ha : 0 ≤ a) (hd : 0 ≤ d) (had : a + d ≤ T)
    (hg : IntegrableOn (fun τ ↦ f (γ τ) + u τ) (Icc 0 T)) :
    IsControlledTrajectoryOn f (fun s ↦ u (s + a)) (γ a) d (fun s ↦ γ (s + a)) := by
  have hmaps : MapsTo (fun s : ℝ ↦ s + a) (Icc 0 d) (Icc 0 T) :=
    fun _ hs ↦ ⟨add_nonneg hs.1 ha, by linarith [hs.2]⟩
  refine ⟨hd, hγ.continuousOn.comp (by fun_prop) hmaps, fun s hs ↦ ?_⟩
  have hi₁ : IntervalIntegrable (fun τ ↦ f (γ τ) + u τ) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr
      (hg.mono_set (Icc_subset_Icc_right (by linarith)))
  have hi₂ : IntervalIntegrable (fun τ ↦ f (γ τ) + u τ) volume a (s + a) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hs.1])).mpr
      (hg.mono_set fun _ hτ ↦ ⟨ha.trans hτ.1, hτ.2.trans (by linarith [hs.2])⟩)
  dsimp only
  rw [hγ.eq_add_intervalIntegral (hmaps hs), hγ.eq_add_intervalIntegral ⟨ha, by linarith⟩,
    ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, add_assoc]
  congr 2
  simpa only [zero_add] using
    (intervalIntegral.integral_comp_add_right (fun τ ↦ f (γ τ) + u τ) a (a := 0) (b := s)).symm

/-- On a Banach space, `s ↦ forwardFlow f s x` is a zero-control trajectory on `[0, t]`. -/
theorem isControlledTrajectoryOn_zero_forwardFlow [CompleteSpace E] {f : E → E}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) (x : E) {t : ℝ} (ht : 0 ≤ t) :
    IsControlledTrajectoryOn f 0 x t (fun s ↦ forwardFlow f s x) :=
  ⟨ht, (continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self, fun s hs ↦ by
    simpa using forwardFlow_eq_add_intervalIntegral hlip hf hs.1 x⟩

end ControlledSolOps

private lemma gronwallBound_zero_eq_alphaStep (L r' t : ℝ) :
    gronwallBound 0 L r' t = alphaStep L t r' := by
  rw [alphaStep_def]; unfold gronwallBound; split_ifs <;> ring

private lemma alphaStep_mono_step {L r' : ℝ} (hL : 0 ≤ L) (hr' : 0 ≤ r') :
    Monotone (fun t ↦ alphaStep L t r') := fun t₁ t₂ ht ↦ by
  dsimp only
  rw [← gronwallBound_zero_eq_alphaStep, ← gronwallBound_zero_eq_alphaStep]
  exact gronwallBound_mono le_rfl hr' hL ht

private lemma le_alphaStep_of_le_mul_integral_add {w : ℝ → ℝ} {L r' h : ℝ}
    (hL : 0 ≤ L) (hr' : 0 ≤ r') (hh : 0 ≤ h) (hw_cont : ContinuousOn w (Icc 0 h))
    (hw_nn : ∀ t ∈ Icc 0 h, 0 ≤ w t)
    (hw_le : ∀ t ∈ Icc 0 h, w t ≤ L * (∫ s in 0..t, w s) + r' * t) :
    w h ≤ alphaStep L h r' := by
  let g₀ : Icc 0 h → ℝ := (Icc 0 h).domRestrict w
  have hg₀_cont : Continuous g₀ := continuousOn_iff_continuous_domRestrict.mp hw_cont
  let g : ℝ → ℝ := IccExtend hh g₀
  have hg_cont : Continuous g := Continuous.Icc_extend' hg₀_cont
  have hg_eq : EqOn g w (Icc 0 h) := fun t ht ↦ IccExtend_of_mem hh g₀ ht
  let Φ : ℝ → ℝ := fun t ↦ L * (∫ s in 0..t, g s) + r' * t
  have hΦ_cont : Continuous Φ :=
    (continuous_const.mul (intervalIntegral.continuous_primitive
      (fun a b ↦ hg_cont.intervalIntegrable a b) 0)).add (continuous_const.mul continuous_id)
  have hΦ_deriv : ∀ t ∈ Ico 0 h, HasDerivWithinAt Φ (L * g t + r') (Ici t) t := fun t _ ↦
    (((hg_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_mul L).add
      ((hasDerivAt_id t).const_mul r' |>.congr_deriv (mul_one r'))).hasDerivWithinAt
  have hΦ_eq : ∀ t ∈ Icc 0 h, Φ t = L * (∫ s in 0..t, w s) + r' * t := fun t ht ↦ by
    dsimp only [Φ]; congr 2
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le ht.1] at hs; exact hg_eq ⟨hs.1.le, hs.2.trans ht.2⟩
  have hΦ_nn : ∀ t ∈ Icc 0 h, 0 ≤ Φ t := fun t ht ↦
    (hw_nn t ht).trans ((hw_le t ht).trans_eq (hΦ_eq t ht).symm)
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le hΦ_cont.continuousOn hΦ_deriv
    (δ := 0) (K := L) (ε := r') (by simp [Φ])
    (fun t ht ↦ by
      have ht_icc : t ∈ Icc 0 h := Ico_subset_Icc_self ht
      have hg_nn : 0 ≤ L * g t + r' := by
        rw [hg_eq ht_icc]; exact add_nonneg (mul_nonneg hL (hw_nn t ht_icc)) hr'
      rw [Real.norm_of_nonneg hg_nn, Real.norm_of_nonneg (hΦ_nn t ht_icc), hg_eq ht_icc]
      exact add_le_add_left (mul_le_mul_of_nonneg_left
        ((hw_le t ht_icc).trans_eq (hΦ_eq t ht_icc).symm) hL) r')
    h ⟨hh, le_rfl⟩
  rw [Real.norm_of_nonneg (hΦ_nn h ⟨hh, le_rfl⟩), sub_zero,
    gronwallBound_zero_eq_alphaStep] at hgron
  exact (hw_le h ⟨hh, le_rfl⟩).trans ((hΦ_eq h ⟨hh, le_rfl⟩).symm.le.trans hgron)

/-- Small-step limit `alphaStep L h r / h → r` as `h → 0⁺`. -/
theorem tendsto_alphaStep_div_nhdsGT_zero (L r : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun h ↦ alphaStep L h r / h) (𝓝[>] 0) (𝓝 r) := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [alphaStep_zero_left, mul_div_cancel_right₀ r hh.ne']
  · have hslope : Tendsto (fun x : ℝ ↦ (Real.exp x - 1) / x) (𝓝[>] 0) (𝓝 1) := by
      have hsub : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp (Real.hasDerivAt_exp 0)).mono_left
        (nhdsWithin_mono 0 hsub)
      simpa only [zero_add, Real.exp_zero, smul_eq_mul, inv_mul_eq_div] using hd
    have hcont0 : ContinuousAt (fun h : ℝ ↦ L * h) 0 :=
      continuousAt_const.mul continuousAt_id
    have hlim0 : Tendsto (fun h : ℝ ↦ L * h) (𝓝 0) (𝓝 0) := by
      simpa only [mul_zero] using hcont0.tendsto
    have hmap : Tendsto (fun h : ℝ ↦ L * h) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hlim0.mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with h hh using mul_pos hL_pos hh)
    have hprod := (tendsto_const_nhds (x := r)).mul (hslope.comp hmap)
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [Function.comp_apply, alphaStep_of_ne_zero hL_pos.ne']; ring

/-- First-order rate `alphaStep L h r / h - r = O(h)` as `h → 0⁺`. -/
theorem alphaStep_div_sub_isBigO_id {L r : ℝ} (hL : 0 ≤ L) (hr : 0 ≤ r) :
    (fun h : ℝ ↦ alphaStep L h r / h - r) =O[𝓝[>] 0] id := by
  rcases hL.eq_or_lt with rfl | hL_pos
  · refine IsBigO.of_bound 0 ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    rw [alphaStep_zero_left, mul_div_cancel_right₀ r hh.ne', sub_self, norm_zero, zero_mul]
  · refine IsBigO.of_bound (r * L) ?_
    filter_upwards [Ioo_mem_nhdsGT (div_pos zero_lt_one hL_pos)] with h hh
    let x : ℝ := L * h
    have hx0 : 0 < x := mul_pos hL_pos hh.1
    have hx1 : |x| ≤ 1 := by
      rw [abs_of_pos hx0]; exact ((lt_div_iff₀' hL_pos).mp hh.2).le
    have hexp := Real.abs_exp_sub_one_sub_id_le hx1
    have hid : alphaStep L h r / h - r = r * ((Real.exp x - 1 - x) / x) := by
      rw [alphaStep_of_ne_zero hL_pos.ne']; dsimp only [x]; field_simp [hL_pos.ne', hh.1.ne']
    rw [hid, Real.norm_eq_abs, id_eq, Real.norm_eq_abs, abs_of_pos hh.1, abs_mul, abs_of_nonneg hr,
      abs_div, abs_of_pos hx0]
    calc r * (|Real.exp x - 1 - x| / x) ≤ r * (x ^ 2 / x) := by gcongr
      _ = r * L * h := by rw [sq, mul_div_cancel_left₀ x hx0.ne']; dsimp only [x]; ring

end TrajectoryGluingAndShifting

/-! ## 2. One-Step Interpolation and Discrete-to-Continuous Reachability -/

section StepInterpolation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Linear endpoint-error interpolation $\widetilde{x}(s) = \phi^s(x) + (s / h) e$ of one perturbed
discrete step on `[0, h]`. -/
def stepInterpolation (f : E → E) (h : ℝ) (x e : E) (s : ℝ) : E :=
  forwardFlow f s x + (s / h) • e

/-- Defining equality for `stepInterpolation`. -/
theorem stepInterpolation_def (f : E → E) (h : ℝ) (x e : E) (s : ℝ) :
    stepInterpolation f h x e s = forwardFlow f s x + (s / h) • e := rfl

/-- Initial endpoint identity `stepInterpolation f h x e 0 = x`. -/
@[simp, grind =]
theorem stepInterpolation_zero (f : E → E) (h : ℝ) (x e : E) :
    stepInterpolation f h x e 0 = x := by simp [stepInterpolation]

/-- Terminal endpoint identity `stepInterpolation f h x e h = forwardFlow f h x + e` (`h ≠ 0`). -/
@[simp, grind =]
theorem stepInterpolation_step (f : E → E) {h : ℝ} (hh : h ≠ 0) (x e : E) :
    stepInterpolation f h x e h = forwardFlow f h x + e := by
  simp [stepInterpolation, div_self hh]

/-- Displacement of `stepInterpolation` from the unperturbed trajectory `forwardFlow`. -/
theorem stepInterpolation_sub_forwardFlow (f : E → E) (h : ℝ) (x e : E) (s : ℝ) :
    stepInterpolation f h x e s - forwardFlow f s x = (s / h) • e :=
  add_sub_cancel_left _ _

/-- Continuous control $u(s) = f(\phi^s(x)) - f(\widetilde{x}(s)) + h^{-1} e$ driving
`stepInterpolation f h x e` on `[0, h]`. -/
def stepInterpolationControl (f : E → E) (h : ℝ) (x e : E) (s : ℝ) : E :=
  f (forwardFlow f s x) - f (stepInterpolation f h x e s) + h⁻¹ • e

/-- Defining equality for `stepInterpolationControl`. -/
theorem stepInterpolationControl_def (f : E → E) (h : ℝ) (x e : E) (s : ℝ) :
    stepInterpolationControl f h x e s =
      f (forwardFlow f s x) - f (stepInterpolation f h x e s) + h⁻¹ • e := rfl

private lemma continuousOn_stepInterpolation {f : E → E} (hf : IsForwardComplete f) (h : ℝ)
    (x e : E) : ContinuousOn (stepInterpolation f h x e) (Icc 0 h) :=
  ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self).add
    ((continuous_id.div_const h).smul continuous_const).continuousOn

private lemma isControlledTrajectoryOn_stepInterpolation_of_locallyLipschitz [CompleteSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {h : ℝ} (hh : 0 < h)
    (x e : E) :
    IsControlledTrajectoryOn f (stepInterpolationControl f h x e) x h
      (stepInterpolation f h x e) := by
  refine ⟨hh.le, continuousOn_stepInterpolation hf h x e, fun s hs ↦ ?_⟩
  have hsum : ∀ τ, f (stepInterpolation f h x e τ) + stepInterpolationControl f h x e τ =
      f (forwardFlow f τ x) + h⁻¹ • e := fun τ ↦ by dsimp only [stepInterpolationControl]; abel
  have hi_f : IntervalIntegrable (fun τ ↦ f (forwardFlow f τ x)) volume 0 s :=
    (hlip.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf x).mono
      (uIcc_of_le hs.1 ▸ Icc_subset_Ici_self))).intervalIntegrable
  simp_rw [hsum]
  rw [intervalIntegral.integral_add hi_f intervalIntegrable_const, ← add_assoc,
    ← forwardFlow_eq_add_intervalIntegral hlip hf hs.1 x, intervalIntegral.integral_const,
    sub_zero, smul_smul, ← div_eq_mul_inv]
  rfl

/-- Under global Lipschitz continuity on a Banach space, `stepInterpolation f h x e` solves the
controlled integral equation with `stepInterpolationControl f h x e` on `[0, h]`. -/
theorem isControlledTrajectoryOn_stepInterpolation [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {h : ℝ} (hh : 0 < h) (x e : E) :
    IsControlledTrajectoryOn f (stepInterpolationControl f h x e) x h
      (stepInterpolation f h x e) :=
  isControlledTrajectoryOn_stepInterpolation_of_locallyLipschitz hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf) hh x e

/-- Absolute continuity and almost-everywhere differential equation of `stepInterpolation`. -/
theorem absolutelyContinuousOnInterval_and_ae_hasDerivAt_stepInterpolation [CompleteSpace E]
    {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {h : ℝ} (hh : 0 < h) (x e : E) :
    AbsolutelyContinuousOnInterval (stepInterpolation f h x e) 0 h ∧
      ∀ᵐ s ∂volume.restrict (Icc 0 h), HasDerivAt (stepInterpolation f h x e)
        (f (stepInterpolation f h x e s) + stepInterpolationControl f h x e s) s := by
  have hf_fc := isForwardComplete_of_lipschitzWith hf
  have hu_cont : ContinuousOn (stepInterpolationControl f h x e) (Icc 0 h) :=
    ((hf.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf_fc x).mono
      Icc_subset_Ici_self)).sub
      (hf.continuous.comp_continuousOn (continuousOn_stepInterpolation hf_fc h x e))).add
      continuousOn_const
  have hac := (isControlledTrajectoryOn_iff_ac hf.continuous hh.le hu_cont.integrableOn_Icc).mp
    (isControlledTrajectoryOn_stepInterpolation hf hh x e)
  exact ⟨hac.2.1, hac.2.2⟩

/-- Refined norm bound `‖stepInterpolationControl f h x e s‖ ≤ (1 / h + L * s / h) * ‖e‖` on
`[0, h]`. -/
theorem norm_stepInterpolationControl_le_refined {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {h : ℝ} (hh : 0 < h) (x e : E) {s : ℝ} (hs : s ∈ Icc 0 h) :
    ‖stepInterpolationControl f h x e s‖ ≤ (1 / h + (L : ℝ) * s / h) * ‖e‖ := by
  have hdiff : forwardFlow f s x - stepInterpolation f h x e s = -(s / h) • e := by
    simp [stepInterpolation]
  have hlip_s : ‖f (forwardFlow f s x) - f (stepInterpolation f h x e s)‖ ≤
      (L : ℝ) * (s / h * ‖e‖) := by
    calc ‖f (forwardFlow f s x) - f (stepInterpolation f h x e s)‖
      _ ≤ (L : ℝ) * ‖forwardFlow f s x - stepInterpolation f h x e s‖ := by
          simpa [dist_eq_norm] using
            hf.dist_le_mul (forwardFlow f s x) (stepInterpolation f h x e s)
      _ = (L : ℝ) * (s / h * ‖e‖) := by
          rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg (div_nonneg hs.1 hh.le)]
  calc ‖stepInterpolationControl f h x e s‖
    _ ≤ ‖f (forwardFlow f s x) - f (stepInterpolation f h x e s)‖ + ‖h⁻¹ • e‖ :=
        norm_add_le _ _
    _ ≤ (L : ℝ) * (s / h * ‖e‖) + h⁻¹ * ‖e‖ := by
        gcongr; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
    _ = (1 / h + (L : ℝ) * s / h) * ‖e‖ := by ring

/-- Uniform norm bound `‖stepInterpolationControl f h x e s‖ ≤ betaStep L h ‖e‖` on `[0, h]`. -/
theorem norm_stepInterpolationControl_le_betaStep {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {h : ℝ} (hh : 0 < h) (x e : E) {s : ℝ} (hs : s ∈ Icc 0 h) :
    ‖stepInterpolationControl f h x e s‖ ≤ betaStep L h ‖e‖ := by
  refine (norm_stepInterpolationControl_le_refined hf hh x e hs).trans ?_
  rw [betaStep_def]
  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (norm_nonneg e)
  exact (div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)

/-- If `‖e‖ < ε` (`ε > 0`, `h > 0`), `stepInterpolationControl f h x e` belongs to
`admissibleControls (betaStep L h ε) h`. -/
theorem stepInterpolationControl_mem_admissibleControls [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (x : E) {e : E}
    (he : ‖e‖ < ε) :
    stepInterpolationControl f h x e ∈ admissibleControls (betaStep L h ε) h := by
  have hbeta_pos : 0 < betaStep L h ε := betaStep_pos L.coe_nonneg hh hε
  have hf_fc := isForwardComplete_of_lipschitzWith hf
  have hu_cont : ContinuousOn (stepInterpolationControl f h x e) (Icc 0 h) :=
    ((hf.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf_fc x).mono
      Icc_subset_Ici_self)).sub
      (hf.continuous.comp_continuousOn (continuousOn_stepInterpolation hf_fc h x e))).add
      continuousOn_const
  have hu_m : AEStronglyMeasurable (stepInterpolationControl f h x e)
      (volume.restrict (Icc 0 h)) := hu_cont.aestronglyMeasurable measurableSet_Icc
  rw [mem_admissibleControls_of_pos hbeta_pos]
  refine ⟨hu_m, ?_⟩
  rw [eLpNorm_exponent_top hu_m]
  have hae : ∀ᵐ s ∂volume.restrict (Icc 0 h),
      ‖stepInterpolationControl f h x e s‖ ≤ betaStep L h ‖e‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact norm_stepInterpolationControl_le_betaStep hf hh x e hs
  exact (eLpNormEssSup_le_of_ae_bound hae).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff hbeta_pos).mpr (betaStep_strictMono L.coe_nonneg hh he))

/-- Exact-step discrete-to-continuous reachability inclusion at horizon `k * h`. -/
theorem discreteExactReachable_forwardFlow_subset_exactReachableSet [CompleteSpace E] {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (S : Set E) (k : ℕ) :
    discreteExactReachable (forwardFlow f h) ε S k ⊆
      exactReachableSet f (betaStep L h ε) S (k * h) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, zero_mul, discreteExactReachable_zero,
      exactReachableSet_zero f (betaStep_nonneg L.coe_nonneg hh hε.le) S]
  | succ k ih =>
    rw [discreteExactReachable_succ_of_pos _ hε]
    intro y hy
    obtain ⟨xk, hxk, hy_ball⟩ := mem_iUnion₂.mp hy
    obtain ⟨x₀, hx₀, u₁, hu₁, γ₁, hγ₁, rfl⟩ := ih hxk
    let e : E := y - forwardFlow f h (γ₁ (k * h))
    have he_lt : ‖e‖ < ε := by simpa [e, mem_ball, dist_eq_norm] using hy_ball
    have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
    have hu₂ := stepInterpolationControl_mem_admissibleControls hf hh hε (γ₁ (k * h)) he_lt
    have hγ₂ := isControlledTrajectoryOn_stepInterpolation hf hh (γ₁ (k * h)) e
    have hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + u₁ τ) (Icc 0 (k * h)) :=
      (hf.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add
        (integrableOn_of_mem_admissibleControls hu₁)
    have hg₂ : IntegrableOn (fun τ ↦ f (stepInterpolation f h (γ₁ (k * h)) e τ) +
        stepInterpolationControl f h (γ₁ (k * h)) e τ) (Icc 0 h) :=
      (hf.continuous.comp_continuousOn hγ₂.continuousOn).integrableOn_Icc.add
        (integrableOn_of_mem_admissibleControls hu₂)
    have htime : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
    rw [htime]
    refine ⟨x₀, hx₀, ODE.glueForward (k * h) u₁ (stepInterpolationControl f h (γ₁ (k * h)) e),
      glueForward_mem_admissibleControls hkh hh.le hu₁ hu₂,
      ODE.glueForward (k * h) γ₁ (stepInterpolation f h (γ₁ (k * h)) e),
      hγ₁.glue hγ₂ hg₁ hg₂, ?_⟩
    rw [ODE.glueForward_of_gt _ _ (lt_add_of_pos_right _ hh), add_sub_cancel_left,
      stepInterpolation_step f hh.ne']
    simp [e]

/-- **Discrete-to-continuous reachability**: every $\varepsilon$-perturbed discrete reachable point
of `forwardFlow f h` from `S` is continuously reachable at control bound `betaStep L h ε`. -/
theorem discreteReachableSet_forwardFlow_subset_reachableSet [CompleteSpace E] {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (S : Set E) :
    discreteReachableSet (forwardFlow f h) ε S ⊆ reachableSet f (betaStep L h ε) S := by
  rintro y hy
  obtain ⟨k, hyk⟩ := mem_discreteReachableSet_iff.mp hy
  exact mem_reachableSet_iff.mpr ⟨k * h, mul_nonneg k.cast_nonneg hh.le,
    discreteExactReachable_forwardFlow_subset_exactReachableSet hf hh hε S k hyk⟩

/-- Expanded form $\mathcal{P}_\varepsilon^{F_h}(A) \subseteq \mathcal{P}_{\varepsilon / h + L
\varepsilon}(A)$ of discrete-to-continuous reachability. -/
theorem discreteReachableSet_forwardFlow_subset_reachableSet_add [CompleteSpace E] {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) (A : Set E) :
    discreteReachableSet (forwardFlow f h) ε A ⊆ reachableSet f (ε / h + (L : ℝ) * ε) A := by
  simpa only [betaStep_def, add_mul, one_div_mul_eq_div] using
    discreteReachableSet_forwardFlow_subset_reachableSet hf hh hε A

end StepInterpolation

/-! ## 3. One-Step Control Error, Grid Alignment & Continuous-to-Discrete Reachability -/

section ContinuousToDiscrete
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma norm_sub_forwardFlow_le_alphaStep_on_domain [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    {U : Set E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    (hfU : LipschitzOnWith L f U) {h r' : ℝ} (hh : 0 ≤ h) (hr' : 0 ≤ r') {u γ : ℝ → E} {x : E}
    (hu_int : IntegrableOn u (Icc 0 h))
    (hu_ae : ∀ᵐ s ∂volume.restrict (Icc 0 h), ‖u s‖ ≤ r')
    (hγ : IsControlledTrajectoryOn f u x h γ)
    (hγU : ∀ s ∈ Icc 0 h, γ s ∈ U) (hflowU : ∀ s ∈ Icc 0 h, forwardFlow f s x ∈ U) :
    ‖γ h - forwardFlow f h x‖ ≤ alphaStep L h r' := by
  let z : ℝ → E := fun t ↦ γ t - forwardFlow f t x
  have hz_cont : ContinuousOn (fun t ↦ ‖z t‖) (Icc 0 h) :=
    (hγ.continuousOn.sub ((continuousOn_forwardFlow_time hf x).mono Icc_subset_Ici_self)).norm
  refine le_alphaStep_of_le_mul_integral_add L.coe_nonneg hr' hh hz_cont
    (fun _ _ ↦ norm_nonneg _) fun t ht ↦ ?_
  have hsub : Icc 0 t ⊆ Icc 0 h := Icc_subset_Icc_right ht.2
  have hi_fγ : IntervalIntegrable (fun s ↦ f (γ s)) volume 0 t :=
    (hlip.continuous.comp_continuousOn (hγ.continuousOn.mono
      (uIcc_of_le ht.1 ▸ hsub))).intervalIntegrable
  have hi_u : IntervalIntegrable u volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr (hu_int.mono_set hsub)
  have hi_fl : IntervalIntegrable (fun s ↦ f (forwardFlow f s x)) volume 0 t :=
    (hlip.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf x).mono
      (uIcc_of_le ht.1 ▸ Icc_subset_Ici_self))).intervalIntegrable
  have hi_Lz : IntervalIntegrable (fun s ↦ (L : ℝ) * ‖z s‖) volume 0 t :=
    (continuousOn_const.mul (hz_cont.mono (uIcc_of_le ht.1 ▸ hsub))).intervalIntegrable
  have hz_eq : z t = (∫ s in 0..t, (f (γ s) - f (forwardFlow f s x))) + ∫ s in 0..t, u s := by
    have hsub_f := intervalIntegral.integral_sub hi_fγ hi_fl
    dsimp only [z]
    rw [hγ.eq_add_intervalIntegral ht, forwardFlow_eq_add_intervalIntegral hlip hf ht.1 x,
      intervalIntegral.integral_add hi_fγ hi_u, hsub_f]
    abel
  have h1 : ‖∫ s in 0..t, (f (γ s) - f (forwardFlow f s x))‖ ≤
      (L : ℝ) * ∫ s in 0..t, ‖z s‖ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1
      (Eventually.of_forall fun s hs ↦ ?_) hi_Lz
    have hsh : s ∈ Icc 0 h := ⟨hs.1.le, hs.2.trans ht.2⟩
    simpa [z, dist_eq_norm] using hfU.dist_le_mul (γ s) (hγU s hsh)
      (forwardFlow f s x) (hflowU s hsh)
  have h2 : ‖∫ s in 0..t, u s‖ ≤ r' * t := by
    have hae_t : ∀ᵐ s, s ∈ Ioc 0 t → ‖u s‖ ≤ r' := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_ae] with s hs hst
      exact hs ⟨hst.1.le, hst.2.trans ht.2⟩
    refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 hae_t
      intervalIntegrable_const).trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rw [hz_eq]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- **One-step control error**: if `γ` solves $\dot{x} = f(x) + u(t)$ on `[0, h]` starting at `x`
with `u ∈ admissibleControls r h` (`h > 0`, `r > 0`), then
`‖γ h - forwardFlow f h x‖ < alphaStep L h r`. -/
theorem norm_sub_forwardFlow_lt_alphaStep [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {u γ : ℝ → E} {x : E}
    (hu : u ∈ admissibleControls r h) (hγ : IsControlledTrajectoryOn f u x h γ) :
    ‖γ h - forwardFlow f h x‖ < alphaStep L h r := by
  obtain ⟨r', hr', hu_ae⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hr hu
  have hle := norm_sub_forwardFlow_le_alphaStep_on_domain hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf) (lipschitzOnWith_univ.mpr hf) hh.le hr'.1
    (integrableOn_of_mem_admissibleControls hu) hu_ae hγ (fun _ _ ↦ trivial) (fun _ _ ↦ trivial)
  exact hle.trans_lt (alphaStep_strictMono L.coe_nonneg hh hr'.2)

/-- Specialization of the one-step control error to `controlledTrajectory`. -/
theorem norm_controlledTrajectory_sub_forwardFlow_lt_alphaStep [CompleteSpace E] {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) {h r : ℝ} (hh : 0 < h) (hr : 0 < r) {u : ℝ → E}
    (hu : u ∈ admissibleControls r h) (x : E) :
    ‖controlledTrajectory hf hh.le (integrableOn_of_mem_admissibleControls hu) x h -
      forwardFlow f h x‖ < alphaStep L h r :=
  norm_sub_forwardFlow_lt_alphaStep hf hh hr hu
    (isControlledTrajectoryOn_controlledTrajectory hf hh.le
      (integrableOn_of_mem_admissibleControls hu) x)

/-- **Alignment with the sampling grid**: given an invariant set `A` (`forwardFlow f t '' A = A`
for `t ≥ 0`), `a ∈ A`, `T ≥ 0`, `u ∈ admissibleControls r T`, and `h > 0`, prepending an
uncontrolled segment of length $\delta = \lceil T / h \rceil h - T$ produces `N : ℕ`,
`a_minus ∈ A`, and `u_hat ∈ admissibleControls r (N * h)` matching both endpoint and $L^\infty$
norm. -/
theorem exists_aligned_controlledTrajectory [CompleteSpace E] {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {A : Set E} (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    {a : E} (ha : a ∈ A) {T r h : ℝ} {u : ℝ → E} (hT : 0 ≤ T)
    (hu : u ∈ admissibleControls r T) (hh : 0 < h) :
    ∃ (N : ℕ) (a_minus : E) (u_hat : ℝ → E),
      a_minus ∈ A ∧
      ∃ hu_hat : u_hat ∈ admissibleControls r (N * h),
        controlledTrajectory hf (mul_nonneg N.cast_nonneg hh.le)
            (integrableOn_of_mem_admissibleControls hu_hat) a_minus (N * h) =
          controlledTrajectory hf hT (integrableOn_of_mem_admissibleControls hu) a T ∧
        eLpNorm u_hat ⊤ (volume.restrict (Icc 0 (N * h))) =
          eLpNorm u ⊤ (volume.restrict (Icc 0 T)) := by
  have hr_nn : 0 ≤ r := by
    by_contra! hneg; rw [admissibleControls_of_neg hneg] at hu; exact hu.elim
  let N : ℕ := ⌈T / h⌉₊
  let δ : ℝ := (N : ℝ) * h - T
  have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ((div_le_iff₀ hh).mp (Nat.le_ceil (T / h)))
  have hNh_eq : (N : ℝ) * h = δ + T := by dsimp only [δ]; ring
  obtain ⟨a_minus, ha_minus, hflow_a⟩ : ∃ a_minus ∈ A, forwardFlow f δ a_minus = a := by
    simpa only [mem_image] using (hA_inv δ hδ_nn).symm.subset ha
  let u_hat : ℝ → E := ODE.glueForward δ 0 u
  have hu_hat : u_hat ∈ admissibleControls r (N * h) := by
    rw [hNh_eq]
    exact glueForward_mem_admissibleControls hδ_nn hT (zero_mem_admissibleControls hr_nn δ) hu
  let γ₁ : ℝ → E := fun s ↦ forwardFlow f s a_minus
  let γ₂ : ℝ → E := controlledTrajectory hf hT (integrableOn_of_mem_admissibleControls hu) a
  have hγ₁ : IsControlledTrajectoryOn f 0 a_minus δ γ₁ :=
    isControlledTrajectoryOn_zero_forwardFlow hf.locallyLipschitz
      (isForwardComplete_of_lipschitzWith hf) a_minus hδ_nn
  have hγ₂ : IsControlledTrajectoryOn f u (γ₁ δ) T γ₂ := by
    dsimp only [γ₁]; rw [hflow_a]
    exact isControlledTrajectoryOn_controlledTrajectory hf hT
      (integrableOn_of_mem_admissibleControls hu) a
  have hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + (0 : ℝ → E) τ) (Icc 0 δ) :=
    (hf.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add integrableOn_zero
  have hg₂ : IntegrableOn (fun τ ↦ f (γ₂ τ) + u τ) (Icc 0 T) :=
    (hf.continuous.comp_continuousOn hγ₂.continuousOn).integrableOn_Icc.add
      (integrableOn_of_mem_admissibleControls hu)
  have hglued : IsControlledTrajectoryOn f u_hat a_minus (N * h) (ODE.glueForward δ γ₁ γ₂) := by
    rw [hNh_eq]; exact hγ₁.glue hγ₂ hg₁ hg₂
  have hend : controlledTrajectory hf (mul_nonneg N.cast_nonneg hh.le)
      (integrableOn_of_mem_admissibleControls hu_hat) a_minus (N * h) = γ₂ T := by
    rw [← eq_controlledTrajectory_of_isControlledTrajectoryOn hf
      (mul_nonneg N.cast_nonneg hh.le) (integrableOn_of_mem_admissibleControls hu_hat) hglued
      ⟨mul_nonneg N.cast_nonneg hh.le, le_rfl⟩, hNh_eq,
      ODE.glueForward_eq_right hγ₂.apply_zero (le_add_of_nonneg_right hT), add_sub_cancel_left]
  have hu_m : AEStronglyMeasurable u (volume.restrict (Icc 0 T)) :=
    (integrableOn_of_mem_admissibleControls hu).aestronglyMeasurable
  have hnorm : eLpNorm u_hat ⊤ (volume.restrict (Icc 0 (N * h))) =
      eLpNorm u ⊤ (volume.restrict (Icc 0 T)) := by
    rw [hNh_eq, eLpNorm_top_glueForward hδ_nn hT hu_m, eLpNorm_zero, zero_max]
  exact ⟨N, a_minus, u_hat, ha_minus, hu_hat, hend, hnorm⟩

/-- **Continuous-to-discrete reachability**: for an invariant set `A`, every state reachable from
`A` at continuous control bound `r > 0` lies in the $\alpha_h(r)$-perturbed discrete reachable set
of `forwardFlow f h`. -/
theorem reachableSet_subset_discreteReachableSet_forwardFlow [CompleteSpace E] {f : E → E}
    {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E} (hA_inv : ∀ t ≥ 0, forwardFlow f t '' A = A)
    {r h : ℝ} (hr : 0 < r) (hh : 0 < h) :
    reachableSet f r A ⊆ discreteReachableSet (forwardFlow f h) (alphaStep L h r) A := by
  rintro y hy
  obtain ⟨T, hT, a, ha, u, hu, γ, hγ, rfl⟩ := mem_reachableSet_iff.mp hy
  have hγ_eq := eq_controlledTrajectory_of_isControlledTrajectoryOn hf hT
    (integrableOn_of_mem_admissibleControls hu) hγ ⟨hT, le_rfl⟩
  obtain ⟨N, a_minus, u_hat, ha_minus, hu_hat, hend, -⟩ :=
    exists_aligned_controlledTrajectory hf hA_inv ha hT hu hh
  let γ_hat := controlledTrajectory hf (mul_nonneg N.cast_nonneg hh.le)
    (integrableOn_of_mem_admissibleControls hu_hat) a_minus
  have hγ_hat : IsControlledTrajectoryOn f u_hat a_minus (N * h) γ_hat :=
    isControlledTrajectoryOn_controlledTrajectory hf (mul_nonneg N.cast_nonneg hh.le)
      (integrableOn_of_mem_admissibleControls hu_hat) a_minus
  have hg_hat : IntegrableOn (fun τ ↦ f (γ_hat τ) + u_hat τ) (Icc 0 (N * h)) :=
    (hf.continuous.comp_continuousOn hγ_hat.continuousOn).integrableOn_Icc.add
      (integrableOn_of_mem_admissibleControls hu_hat)
  refine mem_discreteReachableSet_iff.mpr ⟨N,
    (mem_discreteExactReachable_iff_orbit (alphaStep_pos L.coe_nonneg hh hr)).mpr
      ⟨fun k ↦ γ_hat (k * h), ?_, ?_, fun k hk ↦ ?_⟩⟩
  · simpa [γ_hat] using ha_minus
  · exact hend.trans hγ_eq.symm
  · have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
    have hk1_le : (k : ℝ) * h + h ≤ (N : ℝ) * h := by
      have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.succ_le_of_lt hk)
      calc (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
        _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hkN hh.le
    have huk := shift_mem_admissibleControls hkh_nn hk1_le hu_hat
    have hγk := hγ_hat.shift hkh_nn hh.le hk1_le hg_hat
    have hstep := norm_sub_forwardFlow_lt_alphaStep hf hh hr huk hγk
    have hk_eq : h + (k : ℝ) * h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
    simpa only [hk_eq] using hstep

end ContinuousToDiscrete

/-! ## 4. Exact Sampling Theorem, Zero/Infinite Regimes, and Localized Hypotheses -/

section ExactSamplingTheorem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- Extended-real upper bound `sampledIntensityENNReal f h A ≤ ofReal (alphaStep L h μ(A))` when
`continuousIntensityENNReal f A ≠ ⊤`. -/
theorem sampledIntensityENNReal_le_ofReal_alphaStep {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ}
    (hh : 0 < h) :
    sampledIntensityENNReal f h A ≤ ENNReal.ofReal (alphaStep L h (continuousIntensity f A)) := by
  have hbasin := discreteBasin_forwardFlow_eq_basin hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf) hA hh
  refine sSup_le ?_
  rintro _ ⟨ε, hε, rfl, K, hK, hsubK⟩
  rw [hbasin] at hK
  rcases hε.eq_or_lt with rfl | hε_pos
  · simp
  · let r : ℝ := ε / alphaStep L h 1
    have h1_pos : 0 < alphaStep L h 1 := alphaStep_pos L.coe_nonneg hh zero_lt_one
    have hr_pos : 0 < r := div_pos hε_pos h1_pos
    have halpha_r : alphaStep L h r = ε := alphaStep_div_one L.coe_nonneg hh ε
    have hinc := reachableSet_subset_discreteReachableSet_forwardFlow hf
      (fun _ ht ↦ hA.image_eq ht) hr_pos hh
    rw [halpha_r] at hinc
    have hr_le : r ≤ continuousIntensity f A :=
      le_continuousIntensity_of_admissible hr_pos.le hfin ⟨K, hK, (closure_mono hinc).trans hsubK⟩
    exact ENNReal.ofReal_le_ofReal
      (halpha_r ▸ alphaStep_mono L.coe_nonneg hh.le hr_le)

/-- Finiteness of `sampledIntensityENNReal f h A` whenever `continuousIntensityENNReal f A ≠ ⊤`. -/
theorem sampledIntensityENNReal_ne_top {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    sampledIntensityENNReal f h A ≠ ⊤ :=
  ((sampledIntensityENNReal_le_ofReal_alphaStep hf hA hfin hh).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Infinite-intensity invariance under sampling**: `sampledIntensityENNReal f h A = ⊤` iff
`continuousIntensityENNReal f A = ⊤`. -/
theorem sampledIntensityENNReal_eq_top_iff {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) {h : ℝ} (hh : 0 < h) :
    sampledIntensityENNReal f h A = ⊤ ↔ continuousIntensityENNReal f A = ⊤ := by
  refine ⟨fun hs_top ↦ by_contra fun hc_fin ↦ sampledIntensityENNReal_ne_top hf hA hc_fin hh hs_top,
    fun hc_top ↦ ?_⟩
  have hbasin := discreteBasin_forwardFlow_eq_basin hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf) hA hh
  by_contra hs_ne
  let b := sampledIntensityENNReal f h A
  have hb_lt : b < ⊤ := lt_top_iff_ne_top.mpr hs_ne
  let ε : ℝ := b.toReal + 1
  have hε_pos : 0 < ε := by positivity
  have hlt : ENNReal.ofReal (betaStep L h ε) < continuousIntensityENNReal f A := by
    rw [hc_top]; exact ENNReal.ofReal_lt_top
  obtain ⟨K, hK, hsubK⟩ :=
    admissible_of_lt_continuousIntensityENNReal (betaStep_nonneg L.coe_nonneg hh hε_pos.le) hlt
  rw [← hbasin] at hK
  have hadm_le := ofReal_le_discreteIntensityENNReal hε_pos.le ⟨K, hK,
    (closure_mono (discreteReachableSet_forwardFlow_subset_reachableSet hf hh hε_pos A)).trans
      hsubK⟩
  have hb_lt_ε : b < ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_toReal hb_lt.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr (lt_add_one _)
  exact lt_irrefl b (hb_lt_ε.trans_le hadm_le)

/-- **Zero-intensity preservation in `ℝ≥0∞`**: `continuousIntensityENNReal f A = 0` implies
`sampledIntensityENNReal f h A = 0`. -/
theorem sampledIntensityENNReal_eq_zero_of_eq_zero {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    {A : Set E} (hA : IsAttractor f A) {h : ℝ} (hh : 0 < h)
    (h0 : continuousIntensityENNReal f A = 0) :
    sampledIntensityENNReal f h A = 0 := by
  have hle := sampledIntensityENNReal_le_ofReal_alphaStep hf hA (by simp [h0]) hh
  simpa [continuousIntensity_def, h0] using hle

/-- **Zero-intensity preservation in `ℝ`**: `continuousIntensity f A = 0` implies
`sampledIntensity f h A = 0` for every `h > 0`. -/
theorem sampledIntensity_eq_zero_of_continuousIntensity_eq_zero {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) {A : Set E} (hA : IsAttractor f A) {h : ℝ} (hh : 0 < h)
    (h0 : continuousIntensity f A = 0) :
    sampledIntensity f h A = 0 := by
  by_cases htop : continuousIntensityENNReal f A = ⊤
  · have hstop := (sampledIntensityENNReal_eq_top_iff hf hA hh).mpr htop
    rw [sampledIntensity_def, discreteIntensity_def]
    rw [sampledIntensityENNReal_def] at hstop
    rw [hstop, ENNReal.toReal_top]
  · have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
      (sampledIntensityENNReal_le_ofReal_alphaStep hf hA htop hh)
    rw [h0, alphaStep_zero_right, ENNReal.ofReal_zero, ENNReal.toReal_zero] at hle
    exact le_antisymm hle (discreteIntensity_nonneg _ A)

/-- Lower sampling bound `h * continuousIntensity f A / (1 + L * h) ≤ sampledIntensity f h A`. -/
theorem le_sampledIntensity {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A := by
  rcases (continuousIntensity_nonneg f A).eq_or_lt with h0 | hμ_pos
  · rw [← h0, mul_zero, zero_div]; exact discreteIntensity_nonneg _ A
  have hden : 0 < 1 + (L : ℝ) * h := by positivity
  let B : ℝ := h * continuousIntensity f A / (1 + (L : ℝ) * h)
  have hB_pos : 0 < B := div_pos (mul_pos hh hμ_pos) hden
  have hs_fin := sampledIntensityENNReal_ne_top hf hA hfin hh
  have hbasin := discreteBasin_forwardFlow_eq_basin hf.locallyLipschitz
    (isForwardComplete_of_lipschitzWith hf) hA hh
  refine le_of_forall_lt_imp_le_of_dense fun ε hεB ↦ ?_
  rcases le_or_gt ε 0 with hε_np | hε_pos
  · exact hε_np.trans (discreteIntensity_nonneg _ A)
  have hbeta_lt : betaStep L h ε < continuousIntensity f A := by
    have hfac : 1 / h + (L : ℝ) = (1 + (L : ℝ) * h) / h := by field_simp [hh.ne']
    calc betaStep L h ε = ((1 + (L : ℝ) * h) / h) * ε := by rw [betaStep_def, hfac]
      _ < ((1 + (L : ℝ) * h) / h) * B := mul_lt_mul_of_pos_left hεB (div_pos hden hh)
      _ = continuousIntensity f A := by dsimp only [B]; field_simp [hh.ne', hden.ne']
  obtain ⟨K, hK, hsubK⟩ :=
    admissible_of_lt_continuousIntensity (betaStep_nonneg L.coe_nonneg hh hε_pos.le) hbeta_lt
  rw [← hbasin] at hK
  exact le_discreteIntensity_of_admissible hε_pos.le hs_fin ⟨K, hK,
    (closure_mono (discreteReachableSet_forwardFlow_subset_reachableSet hf hh hε_pos A)).trans
      hsubK⟩

/-- Upper sampling bound `sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A)`. -/
theorem sampledIntensity_le_alphaStep {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A) := by
  have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (sampledIntensityENNReal_le_ofReal_alphaStep hf hA hfin hh)
  rwa [ENNReal.toReal_ofReal
    (alphaStep_nonneg L.coe_nonneg hh.le (continuousIntensity_nonneg f A))] at hle

/-- **Intensity under exact sampling**: two-sided bounds bracketing `sampledIntensity f h A`
between `h * continuousIntensity f A / (1 + L * h)` and `alphaStep L h (continuousIntensity f A)`.
-/
theorem sampledIntensity_bounds {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A ∧
      sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A) :=
  ⟨le_sampledIntensity hf hA hfin hh, sampledIntensity_le_alphaStep hf hA hfin hh⟩

/-- Per-unit-time sampling bounds when `0 < (L : ℝ)`:
`μ(A) / (1 + L h) ≤ μ_h(A) / h ≤ μ(A) * ((exp (L h) - 1) / (L h))`. -/
theorem sampledIntensity_div_bounds_of_pos {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hL : 0 < (L : ℝ)) {A : Set E} (hA : IsAttractor f A)
    (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A / h ∧
      sampledIntensity f h A / h ≤
        continuousIntensity f A * ((Real.exp ((L : ℝ) * h) - 1) / ((L : ℝ) * h)) := by
  obtain ⟨hlow, hupp⟩ := sampledIntensity_bounds hf hA hfin hh
  constructor
  · exact (le_div_iff₀' hh).mpr
      ((by ring : h * (continuousIntensity f A / (1 + (L : ℝ) * h)) =
        h * continuousIntensity f A / (1 + (L : ℝ) * h)).trans_le hlow)
  · refine (div_le_iff₀ hh).mpr (hupp.trans_eq ?_)
    rw [alphaStep_of_ne_zero hL.ne']; field_simp [hL.ne', hh.ne']

/-- Exact linear scaling `sampledIntensity f h A = h * continuousIntensity f A` when `L = 0`. -/
theorem sampledIntensity_eq_mul_of_lipschitz_zero {f : E → E} (hf : LipschitzWith 0 f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) {h : ℝ} (hh : 0 < h) :
    sampledIntensity f h A = h * continuousIntensity f A := by
  obtain ⟨hlow, hupp⟩ := sampledIntensity_bounds hf hA hfin hh
  simp only [NNReal.coe_zero, zero_mul, add_zero, div_one, alphaStep_zero_left] at hlow hupp
  linarith

/-- **Exact sampling limit**: the normalized discrete intensity `sampledIntensity f h A / h`
converges to `continuousIntensity f A` as `h → 0⁺`. -/
theorem tendsto_sampledIntensity_div {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f) {A : Set E}
    (hA : IsAttractor f A) (hfin : continuousIntensityENNReal f A ≠ ⊤) :
    Tendsto (fun h ↦ sampledIntensity f h A / h) (𝓝[>] 0) (𝓝 (continuousIntensity f A)) := by
  have hlow_lim : Tendsto (fun h : ℝ ↦ continuousIntensity f A / (1 + (L : ℝ) * h))
      (𝓝[>] 0) (𝓝 (continuousIntensity f A)) := by
    have hcont : ContinuousAt (fun h : ℝ ↦ continuousIntensity f A / (1 + (L : ℝ) * h)) 0 :=
      continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by simp)
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hupp_lim := tendsto_alphaStep_div_nhdsGT_zero (L : ℝ) (continuousIntensity f A) L.coe_nonneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact (le_div_iff₀' hh).mpr
      ((by ring : h * (continuousIntensity f A / (1 + (L : ℝ) * h)) =
        h * continuousIntensity f A / (1 + (L : ℝ) * h)).trans_le
        (le_sampledIntensity hf hA hfin hh))
  · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    exact div_le_div_of_nonneg_right (sampledIntensity_le_alphaStep hf hA hfin hh) hh.le

/-- **Localized sampling bounds**: when `f` is locally Lipschitz and forward complete on `E`, is
`L`-Lipschitz on a domain `U`, all subcritical continuous and discrete reachable sets lie in `K`,
and all relevant one-step interpolation segments remain in `U`, the exact two-sided sampling bounds
hold with the local Lipschitz constant `L`. -/
theorem sampledIntensity_bounds_of_lipschitzOnWith {f : E → E} {L : ℝ≥0} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A U K : Set E} (hA : IsAttractor f A)
    (hfin : continuousIntensityENNReal f A ≠ ⊤)
    (hfU : LipschitzOnWith L f U) {h : ℝ} (hh : 0 < h)
    (hcont_K : ∀ r, 0 < r → r < continuousIntensity f A → reachableSet f r A ⊆ K)
    (hdisc_K : ∀ ε, 0 < ε → ENNReal.ofReal ε < sampledIntensityENNReal f h A →
      discreteReachableSet (forwardFlow f h) ε A ⊆ K)
    (hseg : ∀ x ∈ K, ∀ e : E,
      (‖e‖ < h * continuousIntensity f A / (1 + (L : ℝ) * h) ∨
        ENNReal.ofReal ‖e‖ < sampledIntensityENNReal f h A) →
      ∀ s ∈ Icc 0 h, ∀ θ ∈ Icc (0 : ℝ) 1, forwardFlow f s x + θ • e ∈ U) :
    sampledIntensityENNReal f h A ≠ ⊤ ∧
      h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A ∧
      sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A) := by
  have hbasin := discreteBasin_forwardFlow_eq_basin hlip hf hA hh
  have hs_le : sampledIntensityENNReal f h A ≤
      ENNReal.ofReal (alphaStep L h (continuousIntensity f A)) := by
    refine sSup_le ?_
    rintro _ ⟨ε₀, hε₀, rfl, K₀, hK₀, hsubK₀⟩
    rcases hε₀.eq_or_lt with rfl | hε₀_pos; · simp
    have hε₀_le : ε₀ ≤ alphaStep L h (continuousIntensity f A) := by
      refine le_of_forall_lt_imp_le_of_dense fun ε hε_lt₀ ↦ ?_
      rcases le_or_gt ε 0 with hε_np | hε_pos
      · exact hε_np.trans (alphaStep_nonneg L.coe_nonneg hh.le (continuousIntensity_nonneg f A))
      have hlt_s : ENNReal.ofReal ε < sampledIntensityENNReal f h A :=
        ((ENNReal.ofReal_lt_ofReal_iff hε₀_pos).mpr hε_lt₀).trans_le
          (ofReal_le_discreteIntensityENNReal hε₀_pos.le ⟨K₀, hK₀, hsubK₀⟩)
      have hdK : discreteReachableSet (forwardFlow f h) ε A ⊆ K := hdisc_K ε hε_pos hlt_s
      let r : ℝ := ε / alphaStep L h 1
      have hr_pos : 0 < r := div_pos hε_pos (alphaStep_pos L.coe_nonneg hh zero_lt_one)
      have halpha_r : alphaStep L h r = ε := alphaStep_div_one L.coe_nonneg hh ε
      have hinc : reachableSet f r A ⊆ discreteReachableSet (forwardFlow f h) ε A := by
        rintro y hy
        obtain ⟨T, hT, a, ha, u, hu, γ, hγ, rfl⟩ := mem_reachableSet_iff.mp hy
        let N : ℕ := ⌈T / h⌉₊; let δ : ℝ := (N : ℝ) * h - T
        have hδ_nn : 0 ≤ δ := sub_nonneg.mpr ((div_le_iff₀ hh).mp (Nat.le_ceil (T / h)))
        have hNh_eq : (N : ℝ) * h = δ + T := by dsimp only [δ]; ring
        obtain ⟨a_minus, ha_minus, hflow_a⟩ : ∃ a_minus ∈ A, forwardFlow f δ a_minus = a := by
          simpa only [mem_image] using (hA.image_eq hδ_nn).symm.subset ha
        let u_hat : ℝ → E := ODE.glueForward δ 0 u
        have hu_hat : u_hat ∈ admissibleControls r (N * h) := by
          rw [hNh_eq]
          exact glueForward_mem_admissibleControls hδ_nn hT
            (zero_mem_admissibleControls hr_pos.le δ) hu
        let γ₁ : ℝ → E := fun s ↦ forwardFlow f s a_minus
        have hγ₁ := isControlledTrajectoryOn_zero_forwardFlow hlip hf a_minus hδ_nn
        have hγ₂ : IsControlledTrajectoryOn f u (γ₁ δ) T γ := by dsimp only [γ₁]; rwa [hflow_a]
        have hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + (0 : ℝ → E) τ) (Icc 0 δ) :=
          (hlip.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add
            integrableOn_zero
        have hg₂ : IntegrableOn (fun τ ↦ f (γ τ) + u τ) (Icc 0 T) :=
          (hlip.continuous.comp_continuousOn hγ.continuousOn).integrableOn_Icc.add
            (integrableOn_of_mem_admissibleControls hu)
        let γ_hat := ODE.glueForward δ γ₁ γ
        have hγ_hat : IsControlledTrajectoryOn f u_hat a_minus (N * h) γ_hat := by
          rw [hNh_eq]; exact hγ₁.glue hγ₂ hg₁ hg₂
        have hg_hat : IntegrableOn (fun τ ↦ f (γ_hat τ) + u_hat τ) (Icc 0 (N * h)) :=
          (hlip.continuous.comp_continuousOn hγ_hat.continuousOn).integrableOn_Icc.add
            (integrableOn_of_mem_admissibleControls hu_hat)
        have hstep_ind : ∀ k ≤ N, γ_hat (k * h) ∈
            discreteExactReachable (forwardFlow f h) ε A k := by
          intro k; induction k with
          | zero =>
            intro _; simpa [γ_hat, γ₁, ODE.glueForward_of_le _ _ hδ_nn] using ha_minus
          | succ k ih =>
            intro hk1
            have hyk_R := ih (Nat.le_of_succ_le hk1)
            have hyk_K : γ_hat (k * h) ∈ K := hdK (mem_discreteReachableSet_iff.mpr ⟨k, hyk_R⟩)
            have hkh_nn : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
            have hk1_le : (k : ℝ) * h + h ≤ (N : ℝ) * h := by
              have hkN : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hk1
              calc (k : ℝ) * h + h = ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
                _ ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hkN hh.le
            let uk : ℝ → E := fun s ↦ u_hat (s + k * h)
            let γk : ℝ → E := fun s ↦ γ_hat (s + k * h)
            have huk : uk ∈ admissibleControls r h :=
              shift_mem_admissibleControls hkh_nn hk1_le hu_hat
            have hγk : IsControlledTrajectoryOn f uk (γ_hat (k * h)) h γk :=
              hγ_hat.shift hkh_nn hh.le hk1_le hg_hat
            obtain ⟨r', hr', huk_ae⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hr_pos huk
            have hr'_lt_ε : alphaStep L h r' < ε :=
              halpha_r ▸ alphaStep_strictMono L.coe_nonneg hh hr'.2
            let ε' : ℝ := (alphaStep L h r' + ε) / 2
            have hε'_pos : 0 < ε' := by
              dsimp only [ε']
              linarith [alphaStep_nonneg L.coe_nonneg hh.le hr'.1]
            have hε'_lt : ε' < ε := by dsimp only [ε']; linarith
            have hstay : ∀ s ∈ Icc 0 h, ‖γk s - forwardFlow f s (γ_hat (k * h))‖ ≤ ε' := by
              by_contra! hbad
              obtain ⟨s_bad, hs_bad, hgt⟩ := hbad
              let yk := γ_hat (k * h)
              let d_fn : ℝ → ℝ := fun s ↦ ‖γk s - forwardFlow f s yk‖
              have hd_cont : ContinuousOn d_fn (Icc 0 h) :=
                (hγk.continuousOn.sub
                  ((continuousOn_forwardFlow_time hf yk).mono Icc_subset_Ici_self)).norm
              let B_ex : Set ℝ := Icc 0 h ∩ d_fn ⁻¹' Ici ε'
              have hB_cl : IsClosed B_ex :=
                hd_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
              have hB_bdd : BddBelow B_ex := bddBelow_Icc.mono inter_subset_left
              let s₁ : ℝ := sInf B_ex
              have hs₁ : s₁ ∈ B_ex := hB_cl.csInf_mem ⟨s_bad, hs_bad, hgt.le⟩ hB_bdd
              have hs₁_pos : 0 < s₁ := hs₁.1.1.lt_of_ne' fun h0 ↦ by
                have hd0 : d_fn 0 = 0 := by simp [d_fn, yk, hγk.apply_zero]
                have hge0 : ε' ≤ d_fn 0 := h0 ▸ hs₁.2
                linarith
              have hd_eq : d_fn s₁ = ε' := le_antisymm (by
                by_contra! hgt₁
                obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
                  (hd_cont s₁ hs₁.1) (d_fn s₁ - ε') (sub_pos.mpr hgt₁)
                let τ : ℝ := max 0 (s₁ - δ₁ / 2)
                have hτ_lt : τ < s₁ := max_lt hs₁_pos (by linarith)
                have hτ_icc : τ ∈ Icc 0 h := ⟨le_max_left _ _, hτ_lt.le.trans hs₁.1.2⟩
                have hdist_τ : dist τ s₁ < δ₁ := by
                  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
                  linarith [le_max_right 0 (s₁ - δ₁ / 2)]
                have hclose := hδ₁ hτ_icc hdist_τ
                rw [Real.dist_eq] at hclose
                have hge_τ : ε' ≤ d_fn τ := by linarith [(abs_lt.mp hclose).1]
                exact not_lt_of_ge (csInf_le hB_bdd ⟨hτ_icc, hge_τ⟩) hτ_lt) hs₁.2
              have hle_on : ∀ τ ∈ Icc 0 s₁, d_fn τ ≤ ε' := fun τ hτ ↦ by
                rcases hτ.2.eq_or_lt with rfl | hlt_τ
                · exact hd_eq.le
                · exact le_of_not_ge fun hge ↦ not_lt_of_ge
                    (csInf_le hB_bdd ⟨⟨hτ.1, hlt_τ.le.trans hs₁.1.2⟩, hge⟩) hlt_τ
              have hsub₁ : Icc 0 s₁ ⊆ Icc 0 h := Icc_subset_Icc_right hs₁.1.2
              have hmemU : ∀ τ ∈ Icc 0 s₁, γk τ ∈ U ∧ forwardFlow f τ yk ∈ U := fun τ hτ ↦ by
                let e_τ := γk τ - forwardFlow f τ yk
                have he_lt : ENNReal.ofReal ‖e_τ‖ < sampledIntensityENNReal f h A :=
                  ((ENNReal.ofReal_le_ofReal (hle_on τ hτ)).trans_lt
                    ((ENNReal.ofReal_lt_ofReal_iff hε_pos).mpr hε'_lt)).trans hlt_s
                have hseg_τ := hseg yk hyk_K e_τ (Or.inr he_lt) τ (hsub₁ hτ)
                refine ⟨?_, by simpa using hseg_τ 0 ⟨le_rfl, zero_le_one⟩⟩
                simpa [e_τ] using hseg_τ 1 ⟨zero_le_one, le_rfl⟩
              have hbd₁ := norm_sub_forwardFlow_le_alphaStep_on_domain hlip hf hfU hs₁.1.1 hr'.1
                ((integrableOn_of_mem_admissibleControls huk).mono_set hsub₁)
                (ae_restrict_of_ae_restrict_of_subset hsub₁ huk_ae)
                (hγk.restrict hs₁.1.1 hs₁.1.2)
                (fun τ hτ ↦ (hmemU τ hτ).1) (fun τ hτ ↦ (hmemU τ hτ).2)
              have hmono := alphaStep_mono_step L.coe_nonneg hr'.1 hs₁.1.2
              have hge₁ : ε' ≤ d_fn s₁ := hs₁.2
              have hε'_def : ε' = (alphaStep L h r' + ε) / 2 := rfl
              dsimp only [d_fn, yk] at hge₁
              linarith
            have hstep_k : ‖γ_hat (((k + 1 : ℕ) : ℝ) * h) -
                forwardFlow f h (γ_hat (k * h))‖ < ε := by
              have hk_eq : ((k + 1 : ℕ) : ℝ) * h = h + (k : ℝ) * h := by push_cast; ring
              rw [hk_eq]
              exact (hstay h ⟨hh.le, le_rfl⟩).trans_lt hε'_lt
            rw [discreteExactReachable_succ_of_pos _ hε_pos]
            exact mem_iUnion₂.mpr
              ⟨γ_hat (k * h), hyk_R, by simpa [mem_ball, dist_eq_norm] using hstep_k⟩
        have hy_eq : γ_hat (N * h) = γ T := by
          dsimp only [γ_hat]
          rw [hNh_eq, ODE.glueForward_eq_right hγ₂.apply_zero (le_add_of_nonneg_right hT),
            add_sub_cancel_left]
        exact mem_discreteReachableSet_iff.mpr ⟨N, hy_eq ▸ hstep_ind N le_rfl⟩
      obtain ⟨K', hK', hsubK'⟩ := admissible_of_lt_discreteIntensityENNReal hε_pos.le hlt_s
      rw [hbasin] at hK'
      have hr_le : r ≤ continuousIntensity f A :=
        le_continuousIntensity_of_admissible hr_pos.le hfin
          ⟨K', hK', (closure_mono hinc).trans hsubK'⟩
      exact halpha_r ▸ alphaStep_mono L.coe_nonneg hh.le hr_le
    exact ENNReal.ofReal_le_ofReal hε₀_le
  have hs_fin : sampledIntensityENNReal f h A ≠ ⊤ :=
    (hs_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hupp : sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A) := by
    have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hs_le
    rwa [ENNReal.toReal_ofReal
      (alphaStep_nonneg L.coe_nonneg hh.le (continuousIntensity_nonneg f A))] at hle
  have hlow : h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A := by
    rcases (continuousIntensity_nonneg f A).eq_or_lt with h0 | hμ_pos
    · rw [← h0, mul_zero, zero_div]; exact discreteIntensity_nonneg _ A
    have hden : 0 < 1 + (L : ℝ) * h := by positivity
    let B : ℝ := h * continuousIntensity f A / (1 + (L : ℝ) * h)
    refine le_of_forall_lt_imp_le_of_dense fun ε hεB ↦ ?_
    rcases le_or_gt ε 0 with hε_np | hε_pos
    · exact hε_np.trans (discreteIntensity_nonneg _ A)
    have hbeta_pos : 0 < betaStep L h ε := betaStep_pos L.coe_nonneg hh hε_pos
    have hbeta_lt : betaStep L h ε < continuousIntensity f A := by
      have hfac : 1 / h + (L : ℝ) = (1 + (L : ℝ) * h) / h := by field_simp [hh.ne']
      calc betaStep L h ε = ((1 + (L : ℝ) * h) / h) * ε := by rw [betaStep_def, hfac]
        _ < ((1 + (L : ℝ) * h) / h) * B := mul_lt_mul_of_pos_left hεB (div_pos hden hh)
        _ = continuousIntensity f A := by dsimp only [B]; field_simp [hh.ne', hden.ne']
    have hcK : reachableSet f (betaStep L h ε) A ⊆ K := hcont_K _ hbeta_pos hbeta_lt
    have hd_sub_c : ∀ k, discreteExactReachable (forwardFlow f h) ε A k ⊆
        exactReachableSet f (betaStep L h ε) A (k * h) := by
      intro k; induction k with
      | zero =>
        rw [Nat.cast_zero, zero_mul, discreteExactReachable_zero,
          exactReachableSet_zero f hbeta_pos.le A]
      | succ k ih =>
        rw [discreteExactReachable_succ_of_pos _ hε_pos]
        intro y hy
        obtain ⟨xk, hxk, hy_ball⟩ := mem_iUnion₂.mp hy
        obtain ⟨x₀, hx₀, u₁, hu₁, γ₁, hγ₁, rfl⟩ := ih hxk
        have hkh : 0 ≤ (k : ℝ) * h := mul_nonneg k.cast_nonneg hh.le
        have hxk_K : γ₁ (k * h) ∈ K :=
          hcK (mem_reachableSet_iff.mpr ⟨k * h, hkh, ih hxk⟩)
        let e : E := y - forwardFlow f h (γ₁ (k * h))
        have he_lt : ‖e‖ < ε := by simpa [e, mem_ball, dist_eq_norm] using hy_ball
        have he_B : ‖e‖ < B := he_lt.trans hεB
        have hseg_e := hseg (γ₁ (k * h)) hxk_K e (Or.inl he_B)
        have hu_cont : ContinuousOn (stepInterpolationControl f h (γ₁ (k * h)) e) (Icc 0 h) :=
          ((hlip.continuous.comp_continuousOn ((continuousOn_forwardFlow_time hf _).mono
            Icc_subset_Ici_self)).sub
            (hlip.continuous.comp_continuousOn
              (continuousOn_stepInterpolation hf h (γ₁ (k * h)) e))).add continuousOn_const
        have hu_m : AEStronglyMeasurable (stepInterpolationControl f h (γ₁ (k * h)) e)
            (volume.restrict (Icc 0 h)) := hu_cont.aestronglyMeasurable measurableSet_Icc
        have hu₂ : stepInterpolationControl f h (γ₁ (k * h)) e ∈
            admissibleControls (betaStep L h ε) h := by
          rw [mem_admissibleControls_of_pos hbeta_pos]
          refine ⟨hu_m, ?_⟩
          rw [eLpNorm_exponent_top hu_m]
          have hae : ∀ᵐ s ∂volume.restrict (Icc 0 h),
              ‖stepInterpolationControl f h (γ₁ (k * h)) e s‖ ≤ betaStep L h ‖e‖ := by
            filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have h0U : forwardFlow f s (γ₁ (k * h)) ∈ U := by
              simpa using hseg_e s hs 0 ⟨le_rfl, zero_le_one⟩
            have hθ : s / h ∈ Icc (0 : ℝ) 1 :=
              ⟨div_nonneg hs.1 hh.le, (div_le_one hh).mpr hs.2⟩
            have hsU : stepInterpolation f h (γ₁ (k * h)) e s ∈ U := by
              simpa [stepInterpolation] using hseg_e s hs (s / h) hθ
            have hdiff : forwardFlow f s (γ₁ (k * h)) -
                stepInterpolation f h (γ₁ (k * h)) e s = -(s / h) • e := by
              simp [stepInterpolation]
            have hlip_s : ‖f (forwardFlow f s (γ₁ (k * h))) -
                f (stepInterpolation f h (γ₁ (k * h)) e s)‖ ≤ (L : ℝ) * (s / h * ‖e‖) := by
              calc ‖f (forwardFlow f s (γ₁ (k * h))) -
                  f (stepInterpolation f h (γ₁ (k * h)) e s)‖
                _ ≤ (L : ℝ) * ‖forwardFlow f s (γ₁ (k * h)) -
                    stepInterpolation f h (γ₁ (k * h)) e s‖ := by
                    simpa [dist_eq_norm] using hfU.dist_le_mul _ h0U _ hsU
                _ = (L : ℝ) * (s / h * ‖e‖) := by
                    rw [hdiff, norm_smul, norm_neg, Real.norm_of_nonneg hθ.1]
            calc ‖stepInterpolationControl f h (γ₁ (k * h)) e s‖
              _ ≤ ‖f (forwardFlow f s (γ₁ (k * h))) -
                  f (stepInterpolation f h (γ₁ (k * h)) e s)‖ + ‖h⁻¹ • e‖ := norm_add_le _ _
              _ ≤ (L : ℝ) * (s / h * ‖e‖) + h⁻¹ * ‖e‖ := by
                  gcongr; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
              _ = (1 / h + (L : ℝ) * s / h) * ‖e‖ := by ring
              _ ≤ betaStep L h ‖e‖ := by
                  rw [betaStep_def]
                  refine mul_le_mul_of_nonneg_right (add_le_add_right ?_ _) (norm_nonneg e)
                  exact (div_le_iff₀ hh).mpr (mul_le_mul_of_nonneg_left hs.2 L.coe_nonneg)
          exact (eLpNormEssSup_le_of_ae_bound hae).trans_lt
            ((ENNReal.ofReal_lt_ofReal_iff hbeta_pos).mpr
              (betaStep_strictMono L.coe_nonneg hh he_lt))
        have hγ₂ := isControlledTrajectoryOn_stepInterpolation_of_locallyLipschitz hlip hf hh
          (γ₁ (k * h)) e
        have hg₁ : IntegrableOn (fun τ ↦ f (γ₁ τ) + u₁ τ) (Icc 0 (k * h)) :=
          (hlip.continuous.comp_continuousOn hγ₁.continuousOn).integrableOn_Icc.add
            (integrableOn_of_mem_admissibleControls hu₁)
        have hg₂ : IntegrableOn (fun τ ↦ f (stepInterpolation f h (γ₁ (k * h)) e τ) +
            stepInterpolationControl f h (γ₁ (k * h)) e τ) (Icc 0 h) :=
          (hlip.continuous.comp_continuousOn hγ₂.continuousOn).integrableOn_Icc.add
            (integrableOn_of_mem_admissibleControls hu₂)
        have htime : ((k + 1 : ℕ) : ℝ) * h = (k : ℝ) * h + h := by push_cast; ring
        rw [htime]
        refine ⟨x₀, hx₀, ODE.glueForward (k * h) u₁
          (stepInterpolationControl f h (γ₁ (k * h)) e),
          glueForward_mem_admissibleControls hkh hh.le hu₁ hu₂,
          ODE.glueForward (k * h) γ₁ (stepInterpolation f h (γ₁ (k * h)) e),
          hγ₁.glue hγ₂ hg₁ hg₂, ?_⟩
        rw [ODE.glueForward_of_gt _ _ (lt_add_of_pos_right _ hh), add_sub_cancel_left,
          stepInterpolation_step f hh.ne']
        simp [e]
    have hd_inc : discreteReachableSet (forwardFlow f h) ε A ⊆
        reachableSet f (betaStep L h ε) A := by
      rintro y hy
      obtain ⟨k, hyk⟩ := mem_discreteReachableSet_iff.mp hy
      exact mem_reachableSet_iff.mpr ⟨k * h, mul_nonneg k.cast_nonneg hh.le, hd_sub_c k hyk⟩
    obtain ⟨K', hK', hsubK'⟩ := admissible_of_lt_continuousIntensity hbeta_pos.le hbeta_lt
    rw [← hbasin] at hK'
    exact le_discreteIntensity_of_admissible hε_pos.le hs_fin
      ⟨K', hK', (closure_mono hd_inc).trans hsubK'⟩
  exact ⟨hs_fin, hlow, hupp⟩

end ExactSamplingTheorem

section BallMargin
variable {E : Type*} [MetricSpace E]

/-- Every compactly contained subset `K ⋐ U` of an open set `U` admits a uniform positive ball
margin `δ > 0` inside `U`. -/
theorem exists_pos_ball_subset_of_compactlyContained {U K : Set E} (hU : IsOpen U)
    (hKU : CompactlyContained K U) : ∃ δ > (0 : ℝ), ∀ x ∈ K, ball x δ ⊆ U := by
  classical
  by_cases hne : K.Nonempty
  · by_cases hcompl : Uᶜ.Nonempty
    · have hcont : ContinuousOn (fun x : E ↦ infDist x Uᶜ) K :=
        (continuous_infDist_pt Uᶜ).continuousOn
      obtain ⟨x₀, hx₀, hmin⟩ := hKU.isCompact.exists_isMinOn hne hcont
      have hx₀U : x₀ ∈ U := hKU.subset hx₀
      have hpos : 0 < infDist x₀ Uᶜ :=
        (hU.isClosed_compl.notMem_iff_infDist_pos hcompl).mp (not_not_intro hx₀U)
      refine ⟨infDist x₀ Uᶜ, hpos, fun x hx z hz ↦ by_contra fun hzU ↦ ?_⟩
      have hle1 : infDist x₀ Uᶜ ≤ infDist x Uᶜ := hmin hx
      have hle2 : infDist x Uᶜ ≤ dist x z := infDist_le_dist_of_mem hzU
      rw [mem_ball, dist_comm] at hz
      linarith
    · rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hcompl
      exact ⟨1, zero_lt_one, fun _ _ _ _ ↦ hcompl ▸ trivial⟩
  · rw [not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ hx ↦ by simp [hne] at hx⟩

end BallMargin

section ExactSamplingBallMargin
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

/-- **Localized sampling bounds on a uniform ball margin**: when `K` is forward-invariant under
`[0, h]`, `ball x δ ⊆ U` for every `x ∈ K`, `f` is `L`-Lipschitz on `U`, and admissible one-step
perturbations are bounded by `δ`, the exact sampling bounds hold with local Lipschitz constant `L`.
-/
theorem sampledIntensity_bounds_of_compactlyContained {f : E → E} {L : ℝ≥0}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {A U K : Set E} (hA : IsAttractor f A)
    (hfin : continuousIntensityENNReal f A ≠ ⊤)
    (hfU : LipschitzOnWith L f U) {h δ : ℝ} (hh : 0 < h) (hδ_sub : ∀ x ∈ K, ball x δ ⊆ U)
    (hK_inv : ∀ x ∈ K, ∀ s ∈ Icc 0 h, forwardFlow f s x ∈ K)
    (hcont_K : ∀ r, 0 < r → r < continuousIntensity f A → reachableSet f r A ⊆ K)
    (hdisc_K : ∀ ε, 0 < ε → ENNReal.ofReal ε < sampledIntensityENNReal f h A →
      discreteReachableSet (forwardFlow f h) ε A ⊆ K)
    (hamp_low : h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ δ)
    (hamp_upp : sampledIntensityENNReal f h A ≤ ENNReal.ofReal δ) :
    sampledIntensityENNReal f h A ≠ ⊤ ∧
      h * continuousIntensity f A / (1 + (L : ℝ) * h) ≤ sampledIntensity f h A ∧
      sampledIntensity f h A ≤ alphaStep L h (continuousIntensity f A) := by
  refine sampledIntensity_bounds_of_lipschitzOnWith hlip hf hA hfin hfU hh hcont_K hdisc_K ?_
  intro x hx e he s hs θ hθ
  have hfs_K : forwardFlow f s x ∈ K := hK_inv x hx s hs
  have he_lt_δ : ‖e‖ < δ := by
    rcases he with h1 | h2
    · exact h1.trans_le hamp_low
    · have hlt := h2.trans_le hamp_upp
      have hδ_pos : 0 < δ := by_contra fun hnp ↦ by
        rw [ENNReal.ofReal_of_nonpos (not_lt.mp hnp)] at hlt
        exact not_lt_zero hlt
      exact (ENNReal.ofReal_lt_ofReal_iff hδ_pos).mp hlt
  have hdist : dist (forwardFlow f s x + θ • e) (forwardFlow f s x) < δ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    exact (mul_le_of_le_one_left (norm_nonneg e) hθ.2).trans_lt he_lt_δ
  exact hδ_sub (forwardFlow f s x) hfs_K hdist

end ExactSamplingBallMargin
end Papers.arxiv_2608_02933
