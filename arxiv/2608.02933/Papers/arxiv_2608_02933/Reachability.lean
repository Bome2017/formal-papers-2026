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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2608_02933.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Reachability Algebra, Trapping Regions, Boundary Contact, and Time Rescaling

Operational reachability algebra, smooth and discrete trapping criteria, boundary-contact and
discrete-exit characterizations of attractor intensity, escape-to-infinity sharpness, and
time-rescaling covariance for `arXiv:2608.02933` (*From Flows to Maps: Sampling Laws for Attractor
Intensity and Bounded-Noise Escape*).

## Main declarations

* `Papers.«arxiv-2608.02933».exactReachableSet_concat`,
  `Papers.«arxiv-2608.02933».IsControlledForwardInvariant`,
  `Papers.«arxiv-2608.02933».reachableSet_idem`, `Papers.«arxiv-2608.02933».reachableSet_minimal`,
  `Papers.«arxiv-2608.02933».image_forwardFlow_reachableSet_subset`
* `Papers.«arxiv-2608.02933».discreteExactReachable_concat`,
  `Papers.«arxiv-2608.02933».IsDiscretePerturbedInvariant`,
  `Papers.«arxiv-2608.02933».discreteReachableSet_idem`,
  `Papers.«arxiv-2608.02933».discreteReachableSet_minimal`,
  `Papers.«arxiv-2608.02933».image_discreteReachableSet_subset`
* `Papers.«arxiv-2608.02933».HasC1Boundary`, `Papers.«arxiv-2608.02933».outwardUnitNormal`,
  `Papers.«arxiv-2608.02933».eq_of_forall_inner_nonpos_imp`,
  `Papers.«arxiv-2608.02933».outwardUnitNormal_eq_of_defining`,
  `Papers.«arxiv-2608.02933».hasC1Boundary_closedBall`,
  `Papers.«arxiv-2608.02933».outwardUnitNormal_closedBall`,
  `Papers.«arxiv-2608.02933».IsRobustTrappingRegion`,
  `Papers.«arxiv-2608.02933».isRobustTrappingRegion_of_inward`,
  `Papers.«arxiv-2608.02933».inward_trapping`,
  `Papers.«arxiv-2608.02933».ofReal_le_discreteIntensityENNReal_of_trapping`
* `Papers.«arxiv-2608.02933».boundaryContactThresholdENNReal`,
  `Papers.«arxiv-2608.02933».boundaryContactThreshold`,
  `Papers.«arxiv-2608.02933».continuousIntensityENNReal_eq_boundaryContactThresholdENNReal`,
  `Papers.«arxiv-2608.02933».continuousIntensity_eq_boundaryContactThreshold`,
  `Papers.«arxiv-2608.02933».escapeInfinityField`,
  `Papers.«arxiv-2608.02933».escapeInfinityField_counterexample`
* `Papers.«arxiv-2608.02933».discreteExitThresholdENNReal`,
  `Papers.«arxiv-2608.02933».discreteExitThreshold`,
  `Papers.«arxiv-2608.02933».discreteExitThresholdENNReal_eq_sInf_orbit`,
  `Papers.«arxiv-2608.02933».discreteIntensityENNReal_eq_discreteExitThresholdENNReal`,
  `Papers.«arxiv-2608.02933».discreteIntensity_eq_discreteExitThreshold`
* `Papers.«arxiv-2608.02933».forwardFlow_smul`, `Papers.«arxiv-2608.02933».isAttractor_smul_iff`,
  `Papers.«arxiv-2608.02933».basin_smul`, `Papers.«arxiv-2608.02933».reachableSet_smul`,
  `Papers.«arxiv-2608.02933».continuousIntensityENNReal_smul`,
  `Papers.«arxiv-2608.02933».continuousIntensity_smul`

## Source correspondence

* `1arxiv.tex` (`arXiv:2608.02933`):
  `\label{lem:reachability-algebra}`, `\label{eq:continuous-concatenation}`,
  `\label{eq:reachable-idempotent}`, `\label{eq:flow-forward-invariance}`,
  `\label{eq:discrete-concatenation}`, `\label{def:robust-trapping-region}`,
  `\label{prop:inward-trapping}`, `\label{eq:inward-condition-ball}`,
  `\label{prop:discrete-trapping}`, `\label{eq:discrete-trapping-condition}`,
  `\label{prop:first-contact}`, `\label{eq:intensity-first-contact}`,
  `\label{rem:escape-infinity}`, `\label{prop:discrete-first-contact}`,
  `\label{eq:discrete-exit-threshold}`, `\label{eq:discrete-first-contact-identity}`,
  `\label{prop:time-rescaling}`, `\label{eq:intensity-vector-field-scaling}`,
  `\label{eq:reachable-time-scaling}`.
-/

@[expose] public section
noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2608_02933

/-! ## 1. Reachability Algebra (Continuous and Discrete) -/

section ContinuousReachabilityAlgebra
variable {E : Type*} [NormedAddCommGroup E]

private lemma mem_admissibleControls_of_ae_lt {r t c : ℝ} {u : ℝ → E} (hr : 0 < r) (hc : c < r)
    (hm : AEStronglyMeasurable u (volume.restrict (Icc 0 t)))
    (hbd : ∀ᵐ s ∂volume.restrict (Icc 0 t), ‖u s‖ ≤ c) : u ∈ admissibleControls r t := by
  rw [mem_admissibleControls_of_pos hr]; refine ⟨hm, ?_⟩
  rw [eLpNorm_exponent_top hm]
  exact (eLpNormEssSup_le_of_ae_bound hbd).trans_lt (ENNReal.ofReal_lt_ofReal_iff hr |>.mpr hc)

private lemma mem_admissibleControls_restrict {r t s : ℝ} {u : ℝ → E}
    (hst : s ≤ t) (hu : u ∈ admissibleControls r t) : u ∈ admissibleControls r s := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu ⊢; exact hu
  · rw [admissibleControls_zero] at hu ⊢; exact hu
  · rw [mem_admissibleControls_of_pos hpos] at hu ⊢
    have hsub : Icc 0 s ⊆ Icc 0 t := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hst⟩
    exact ⟨hu.1.mono_set hsub,
      (eLpNorm_mono_measure u (Measure.restrict_mono hsub le_rfl)).trans_lt hu.2⟩

private lemma measurePreserving_add_Icc (t a b : ℝ) :
    MeasurePreserving (fun σ : ℝ ↦ σ + t)
      (volume.restrict (Icc a b)) (volume.restrict (Icc (a + t) (b + t))) := by
  have hpre : (fun σ : ℝ ↦ σ + t) ⁻¹' Icc (a + t) (b + t) = Icc a b := by
    ext σ; simp only [mem_preimage, mem_Icc]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have h := (measurePreserving_add_right (volume : Measure ℝ) t).restrict_preimage
    (s := Icc (a + t) (b + t)) measurableSet_Icc
  rw [hpre] at h; exact h

private lemma mem_admissibleControls_shift {r t s : ℝ} {u : ℝ → E}
    (ht : 0 ≤ t) (hu : u ∈ admissibleControls r (t + s)) :
    (fun σ ↦ u (σ + t)) ∈ admissibleControls r s := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu; exact hu.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu ⊢; subst hu; rfl
  · obtain ⟨c, hc, hbd⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hpos hu
    have hu_pos := (mem_admissibleControls_of_pos hpos).mp hu
    have hmp : MeasurePreserving (fun σ : ℝ ↦ σ + t)
        (volume.restrict (Icc 0 s)) (volume.restrict (Icc t (t + s))) := by
      simpa only [zero_add, add_comm s t] using measurePreserving_add_Icc t 0 s
    have hsub : Icc t (t + s) ⊆ Icc 0 (t + s) := fun _ hτ ↦ ⟨ht.trans hτ.1, hτ.2⟩
    exact mem_admissibleControls_of_ae_lt hpos hc.2
      ((hu_pos.1.mono_set hsub).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
      (hmp.quasiMeasurePreserving.ae (p := fun τ ↦ ‖u τ‖ ≤ c)
        (ae_restrict_of_ae_restrict_of_subset hsub hbd))

private lemma mem_admissibleControls_piecewise {r t s : ℝ} {u₁ u₂ : ℝ → E}
    (hu₁ : u₁ ∈ admissibleControls r t) (hu₂ : u₂ ∈ admissibleControls r s) :
    (fun τ ↦ if τ ≤ t then u₁ τ else u₂ (τ - t)) ∈ admissibleControls r (t + s) := by
  rcases lt_trichotomy r 0 with hneg | rfl | hpos
  · rw [admissibleControls_of_neg hneg] at hu₁; exact hu₁.elim
  · rw [admissibleControls_zero, mem_singleton_iff] at hu₁ hu₂ ⊢; subst hu₁ hu₂; ext τ; simp
  · obtain ⟨c₁, hc₁, hbd₁⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hpos hu₁
    obtain ⟨c₂, hc₂, hbd₂⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hpos hu₂
    have hm_u₁ := ((mem_admissibleControls_of_pos hpos).mp hu₁).1
    have hm_u₂ := ((mem_admissibleControls_of_pos hpos).mp hu₂).1
    let u : ℝ → E := Set.piecewise (Iic t) u₁ (fun τ ↦ u₂ (τ - t))
    have hmp : MeasurePreserving (fun τ : ℝ ↦ τ - t)
        (volume.restrict (Icc t (t + s))) (volume.restrict (Icc 0 s)) := by
      simpa only [sub_eq_add_neg, add_neg_cancel, add_neg_cancel_comm] using
        measurePreserving_add_Icc (-t) t (t + s)
    have hsub₁ : Icc 0 (t + s) ∩ Iic t ⊆ Icc 0 t := fun _ h ↦ ⟨h.1.1, h.2⟩
    have hsub₂ : Icc 0 (t + s) ∩ (Iic t)ᶜ ⊆ Icc t (t + s) := fun _ h ↦ ⟨le_of_not_ge h.2, h.1.2⟩
    have hm₁ : AEStronglyMeasurable u₁ ((volume.restrict (Icc 0 (t + s))).restrict (Iic t)) := by
      rw [Measure.restrict_restrict measurableSet_Iic, inter_comm]; exact hm_u₁.mono_set hsub₁
    have hm₂ : AEStronglyMeasurable (fun τ ↦ u₂ (τ - t))
        ((volume.restrict (Icc 0 (t + s))).restrict (Iic t)ᶜ) := by
      rw [Measure.restrict_restrict measurableSet_Iic.compl, inter_comm]
      exact (hm_u₂.comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).mono_set hsub₂
    have hae : ∀ᵐ τ ∂volume.restrict (Icc 0 (t + s)), ‖u τ‖ ≤ max c₁ c₂ := by
      have hb₁ := (ae_restrict_iff' measurableSet_Icc).mp hbd₁
      have hb₂ := (ae_restrict_iff' measurableSet_Icc).mp
        (hmp.quasiMeasurePreserving.ae (p := fun σ ↦ ‖u₂ σ‖ ≤ c₂) hbd₂)
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hb₁, hb₂] with τ h₁ h₂ hτ
      dsimp only [u, Set.piecewise]; split_ifs with hle
      · exact (h₁ ⟨hτ.1, hle⟩).trans (le_max_left c₁ c₂)
      · exact (h₂ ⟨le_of_not_ge hle, hτ.2⟩).trans (le_max_right c₁ c₂)
    exact mem_admissibleControls_of_ae_lt hpos (max_lt hc₁.2 hc₂.2)
      (hm₁.piecewise measurableSet_Iic.nullMeasurableSet hm₂) hae

variable [NormedSpace ℝ E]

/-- Monotonicity of finite-time reachable tubes with respect to amplitude and initial set. -/
theorem finiteReachableTube_mono {f : E → E} {r₁ r₂ : ℝ} {S₁ S₂ : Set E}
    (hr : r₁ ≤ r₂) (hS : S₁ ⊆ S₂) (T : ℝ) :
    finiteReachableTube f r₁ S₁ T ⊆ finiteReachableTube f r₂ S₂ T :=
  iUnion₂_mono fun t _ ↦ exactReachableSet_mono hr hS t

/-- **Exact-time continuous concatenation**. -/
theorem exactReachableSet_concat {f : E → E} (hf : Continuous f) (r : ℝ) (S : Set E)
    {t s : ℝ} (ht : 0 ≤ t) (hs : 0 ≤ s) :
    exactReachableSet f r (exactReachableSet f r S t) s = exactReachableSet f r S (t + s) := by
  ext z; constructor
  · rintro ⟨y, ⟨x₀, hx₀, u₁, hu₁, γ₁, hγ₁, rfl⟩, u₂, hu₂, γ₂, hγ₂, rfl⟩
    let u : ℝ → E := fun τ ↦ if τ ≤ t then u₁ τ else u₂ (τ - t)
    let γ : ℝ → E := fun τ ↦ if τ ≤ t then γ₁ τ else γ₂ (τ - t)
    have hu : u ∈ admissibleControls r (t + s) := mem_admissibleControls_piecewise hu₁ hu₂
    have hγ_cont : ContinuousOn γ (Icc 0 (t + s)) := by
      rw [(Icc_union_Icc_eq_Icc ht (by linarith : t ≤ t + s)).symm]
      have hc₁ : ContinuousOn γ (Icc 0 t) := hγ₁.continuousOn.congr fun τ hτ ↦ by simp [γ, hτ.2]
      have hc₂ : ContinuousOn γ (Icc t (t + s)) := by
        refine (hγ₂.continuousOn.comp (continuous_sub_right t).continuousOn
          fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).congr fun τ hτ ↦ ?_
        dsimp only [γ, Function.comp_apply]; split_ifs with hle
        · have heq : τ = t := le_antisymm hle hτ.1
          rw [heq, sub_self, hγ₂.apply_zero]
        · rfl
      intro τ hτ; rcases lt_trichotomy τ t with hlt | rfl | hgt
      · rcases hτ with hτ₁ | hτ₂
        · exact (hc₁ τ hτ₁).mono_of_mem_nhdsWithin <| mem_of_superset
            (inter_mem_nhdsWithin _ (Iio_mem_nhds hlt)) fun σ hσ ↦
              hσ.1.elim id fun h ↦ absurd (h.1.trans_lt (mem_Iio.mp hσ.2)) (lt_irrefl t)
        · linarith [hτ₂.1]
      · exact ContinuousWithinAt.union (hc₁ τ ⟨ht, le_rfl⟩) (hc₂ τ ⟨le_rfl, by linarith⟩)
      · rcases hτ with hτ₁ | hτ₂
        · linarith [hτ₁.2]
        · exact (hc₂ τ hτ₂).mono_of_mem_nhdsWithin <| mem_of_superset
            (inter_mem_nhdsWithin _ (Ioi_mem_nhds hgt)) fun σ hσ ↦
              hσ.1.elim (fun h ↦ absurd ((mem_Ioi.mp hσ.2).trans_le h.2) (lt_irrefl t)) id
    have hγ_end : γ (t + s) = γ₂ s := by
      dsimp only [γ]; split_ifs with hle
      · obtain rfl : s = 0 := le_antisymm (by linarith) hs; rw [add_zero, hγ₂.apply_zero]
      · rw [add_sub_cancel_left]
    refine ⟨x₀, hx₀, u, hu, γ, ⟨add_nonneg ht hs, hγ_cont, fun τ hτ ↦ ?_⟩, hγ_end⟩
    have hg_i : IntegrableOn (fun θ ↦ f (γ θ) + u θ) (Icc 0 (t + s)) :=
      (hf.comp_continuousOn hγ_cont).integrableOn_Icc.add
        (integrableOn_of_mem_admissibleControls hu)
    rcases le_or_gt τ t with hle | hgt
    · rw [show γ τ = γ₁ τ by simp [γ, hle], hγ₁.eq_add_intervalIntegral ⟨hτ.1, hle⟩]; congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
      rw [uIoc_of_le hτ.1] at hθ; simp [γ, u, hθ.2.trans hle]
    · have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
        (hg_i.mono_set fun _ h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
      have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
        (hg_i.mono_set fun _ h ↦ ⟨ht.trans h.1, h.2.trans hτ.2⟩)
      have hint₁ : (∫ θ in 0..t, (f (γ θ) + u θ)) = ∫ θ in 0..t, (f (γ₁ θ) + u₁ θ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ by
          rw [uIoc_of_le ht] at hθ; simp [γ, u, hθ.2])
      have hint₂ : (∫ θ in t..τ, (f (γ θ) + u θ)) = ∫ σ in 0..(τ - t), (f (γ₂ σ) + u₂ σ) := by
        have hcongr : (∫ θ in t..τ, (f (γ θ) + u θ)) =
            ∫ θ in t..τ, (f (γ₂ (θ - t)) + u₂ (θ - t)) :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ by
            rw [uIoc_of_le hgt.le] at hθ; simp [γ, u, hθ.1.not_ge])
        rw [hcongr]
        simpa only [sub_self] using
          intervalIntegral.integral_comp_sub_right (fun σ ↦ f (γ₂ σ) + u₂ σ) t (a := t) (b := τ)
      rw [show γ τ = γ₂ (τ - t) by simp [γ, hgt.not_ge],
        ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← add_assoc, hint₁,
        ← hγ₁.eq_add_intervalIntegral ⟨ht, le_rfl⟩, hint₂,
        ← hγ₂.eq_add_intervalIntegral ⟨by linarith, by linarith [hτ.2]⟩]
  · rintro ⟨x₀, hx₀, u, hu, γ, hγ, rfl⟩
    refine ⟨γ t, ⟨x₀, hx₀, u, mem_admissibleControls_restrict (by linarith) hu, γ,
      hγ.restrict ht (by linarith), rfl⟩, fun σ ↦ u (σ + t), mem_admissibleControls_shift ht hu,
      fun σ ↦ γ (σ + t), ?_, by rw [add_comm]⟩
    have hmaps : MapsTo (fun σ : ℝ ↦ σ + t) (Icc 0 s) (Icc 0 (t + s)) :=
      fun _ hσ ↦ ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hg_i : IntegrableOn (fun θ ↦ f (γ θ) + u θ) (Icc 0 (t + s)) :=
      (hf.comp_continuousOn hγ.continuousOn).integrableOn_Icc.add
        (integrableOn_of_mem_admissibleControls hu)
    refine ⟨hs, hγ.continuousOn.comp (continuous_id.add continuous_const).continuousOn hmaps,
      fun σ hσ ↦ ?_⟩
    have hσt : t ≤ σ + t := by linarith [hσ.1]
    have hi₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mpr
      (hg_i.mono_set fun _ h ↦ ⟨h.1, h.2.trans (by linarith)⟩)
    have hi₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hσt).mpr
      (hg_i.mono_set fun _ h ↦ ⟨ht.trans h.1, h.2.trans (by linarith [hσ.2])⟩)
    dsimp only; rw [hγ.eq_add_intervalIntegral (hmaps hσ),
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, ← add_assoc,
      ← hγ.eq_add_intervalIntegral ⟨ht, by linarith⟩]; congr 1
    simpa only [zero_add] using
      (intervalIntegral.integral_comp_add_right (fun θ ↦ f (γ θ) + u θ) t (a := 0) (b := σ)).symm

/-- A set `M` is **controlled forward invariant** at amplitude `r` if `reachableSet f r M ⊆ M`. -/
def IsControlledForwardInvariant (f : E → E) (r : ℝ) (M : Set E) : Prop := reachableSet f r M ⊆ M
theorem isControlledForwardInvariant_def (f : E → E) (r : ℝ) (M : Set E) :
    IsControlledForwardInvariant f r M = (reachableSet f r M ⊆ M) := rfl
@[simp, grind =] theorem isControlledForwardInvariant_iff {f : E → E} {r : ℝ} {M : Set E} :
    IsControlledForwardInvariant f r M ↔ reachableSet f r M ⊆ M := Iff.rfl

/-- **Idempotence of `reachableSet`**. -/
theorem reachableSet_idem {f : E → E} (hf : Continuous f) (r : ℝ) (S : Set E) :
    reachableSet f r (reachableSet f r S) = reachableSet f r S := by
  rcases lt_or_ge r 0 with hneg | hr
  · have hemp : ∀ T : Set E, reachableSet f r T = ∅ := fun T ↦ by
      ext y; simp [admissibleControls_of_neg hneg]
    rw [hemp, hemp]
  · refine Subset.antisymm (fun z hz ↦ ?_) (subset_reachableSet f hr _)
    obtain ⟨s, hs, y, hy, u, hu, γ, hγ, rfl⟩ := mem_reachableSet_iff.mp hz
    obtain ⟨t, ht, hyt⟩ := mem_reachableSet_iff.mp hy
    have hmem : γ s ∈ exactReachableSet f r (exactReachableSet f r S t) s :=
      ⟨y, hyt, u, hu, γ, hγ, rfl⟩
    rw [exactReachableSet_concat hf r S ht hs] at hmem
    exact mem_reachableSet_iff.mpr ⟨t + s, add_nonneg ht hs, hmem⟩

/-- `reachableSet f r S` is controlled forward invariant. -/
theorem isControlledForwardInvariant_reachableSet {f : E → E} (hf : Continuous f) (r : ℝ)
    (S : Set E) : IsControlledForwardInvariant f r (reachableSet f r S) :=
  (reachableSet_idem hf r S).le

/-- **Minimality of `reachableSet f r S`** among controlled forward invariant supersets of `S`. -/
theorem reachableSet_minimal {f : E → E} {r : ℝ} {S M : Set E} (hSM : S ⊆ M)
    (hM : IsControlledForwardInvariant f r M) : reachableSet f r S ⊆ M :=
  (reachableSet_mono le_rfl hSM).trans hM

/-- **Flow forward invariance of reachable sets**. -/
theorem image_forwardFlow_reachableSet_subset [CompleteSpace E] {f : E → E}
    (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ)
    (S : Set E) : forwardFlow f τ '' reachableSet f r S ⊆ reachableSet f r S := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨t, ht, hyt⟩ := mem_reachableSet_iff.mp hy
  have hmem : forwardFlow f τ y ∈ exactReachableSet f r (exactReachableSet f r S t) τ :=
    ⟨y, hyt, 0, zero_mem_admissibleControls hr τ, fun s ↦ forwardFlow f s y,
      ⟨hτ, (continuousOn_forwardFlow_time hf y).mono Icc_subset_Ici_self, fun s hs ↦ by
        simpa only [Pi.zero_apply, add_zero] using
          forwardFlow_eq_add_intervalIntegral hlip hf hs.1 y⟩, rfl⟩
  rw [exactReachableSet_concat hlip.continuous r S ht hτ] at hmem
  exact mem_reachableSet_iff.mpr ⟨t + τ, add_nonneg ht hτ, hmem⟩

end ContinuousReachabilityAlgebra

section DiscreteReachabilityAlgebra
variable {E : Type*} [NormedAddCommGroup E]

/-- **Discrete exact-step concatenation**. -/
theorem discreteExactReachable_concat (F : E → E) (ε : ℝ) (S : Set E) (k m : ℕ) :
    discreteExactReachable F ε (discreteExactReachable F ε S k) m =
      discreteExactReachable F ε S (k + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rcases lt_trichotomy ε 0 with hneg | rfl | hpos
    · rw [discreteExactReachable_succ_of_neg F hneg, Nat.add_succ,
        discreteExactReachable_succ_of_neg F hneg]
    · rw [discreteExactReachable_succ_zero, ih, Nat.add_succ, discreteExactReachable_succ_zero]
    · rw [discreteExactReachable_succ_of_pos F hpos, ih, Nat.add_succ,
        discreteExactReachable_succ_of_pos F hpos]

/-- A set `M` is **discrete perturbed invariant** at amplitude `ε` if
`discreteReachableSet F ε M ⊆ M`. -/
def IsDiscretePerturbedInvariant (F : E → E) (ε : ℝ) (M : Set E) : Prop :=
  discreteReachableSet F ε M ⊆ M
theorem isDiscretePerturbedInvariant_def (F : E → E) (ε : ℝ) (M : Set E) :
    IsDiscretePerturbedInvariant F ε M = (discreteReachableSet F ε M ⊆ M) := rfl
@[simp, grind =] theorem isDiscretePerturbedInvariant_iff {F : E → E} {ε : ℝ} {M : Set E} :
    IsDiscretePerturbedInvariant F ε M ↔ discreteReachableSet F ε M ⊆ M := Iff.rfl

/-- **Idempotence of `discreteReachableSet`**. -/
theorem discreteReachableSet_idem (F : E → E) (ε : ℝ) (S : Set E) :
    discreteReachableSet F ε (discreteReachableSet F ε S) = discreteReachableSet F ε S := by
  refine Subset.antisymm (iUnion_subset fun m ↦ ?_) (subset_discreteReachableSet F ε _)
  induction m with
  | zero => exact Subset.rfl
  | succ m ih =>
    rcases lt_trichotomy ε 0 with hneg | rfl | hpos
    · rw [discreteExactReachable_succ_of_neg F hneg]; exact empty_subset _
    · rw [discreteExactReachable_succ_zero]; rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hxk⟩ := mem_discreteReachableSet_iff.mp (ih hx)
      exact mem_discreteReachableSet_iff.mpr ⟨k + 1, by
        rw [discreteExactReachable_succ_zero]; exact ⟨x, hxk, rfl⟩⟩
    · rw [discreteExactReachable_succ_of_pos F hpos]; intro z hz
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
      obtain ⟨k, hxk⟩ := mem_discreteReachableSet_iff.mp (ih hx)
      exact mem_discreteReachableSet_iff.mpr ⟨k + 1, by
        rw [discreteExactReachable_succ_of_pos F hpos]; exact mem_iUnion₂.mpr ⟨x, hxk, hzx⟩⟩

/-- `discreteReachableSet F ε S` is discrete perturbed forward invariant. -/
theorem isDiscretePerturbedInvariant_discreteReachableSet (F : E → E) (ε : ℝ) (S : Set E) :
    IsDiscretePerturbedInvariant F ε (discreteReachableSet F ε S) :=
  (discreteReachableSet_idem F ε S).le

/-- **Minimality of `discreteReachableSet F ε S`** among discrete perturbed invariant supersets. -/
theorem discreteReachableSet_minimal {F : E → E} {ε : ℝ} {S M : Set E} (hSM : S ⊆ M)
    (hM : IsDiscretePerturbedInvariant F ε M) : discreteReachableSet F ε S ⊆ M :=
  (discreteReachableSet_mono le_rfl hSM).trans hM

/-- **Map forward invariance of `discreteReachableSet`** for `ε ≥ 0`. -/
theorem image_discreteReachableSet_subset (F : E → E) {ε : ℝ} (hε : 0 ≤ ε) (S : Set E) :
    F '' discreteReachableSet F ε S ⊆ discreteReachableSet F ε S := by
  rw [show F '' discreteReachableSet F ε S =
    discreteExactReachable F 0 (discreteReachableSet F ε S) 1 by simp]
  exact (discreteExactReachable_mono hε Subset.rfl 1).trans <|
    (subset_iUnion (discreteExactReachable F ε (discreteReachableSet F ε S)) 1).trans
      (discreteReachableSet_idem F ε S).le

end DiscreteReachabilityAlgebra

/-! ## 2. $C^1$ Boundaries, Outward Unit Normals, and Trapping Regions -/

section C1BoundaryAndNormals

/-- A subset `B` of a real normed space has **$C^1$ boundary** if `B` is closed, regular closed
(`B = closure (interior B)`), and locally cut out around each `x ∈ frontier B` by `{g ≤ 0}` for a
$C^1$ defining function `g` with `fderiv ℝ g x ≠ 0`. -/
def HasC1Boundary {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Set E) : Prop :=
  IsClosed B ∧ B = closure (interior B) ∧
    ∀ x ∈ frontier B, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
      ∃ g : E → ℝ, ContDiffOn ℝ 1 g U ∧ U ∩ B = { y ∈ U | g y ≤ 0 } ∧ fderiv ℝ g x ≠ 0
theorem hasC1Boundary_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (B : Set E) :
    HasC1Boundary B = (IsClosed B ∧ B = closure (interior B) ∧
      ∀ x ∈ frontier B, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ g : E → ℝ, ContDiffOn ℝ 1 g U ∧ U ∩ B = { y ∈ U | g y ≤ 0 } ∧ fderiv ℝ g x ≠ 0) := rfl
@[grind =] theorem hasC1Boundary_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} : HasC1Boundary B ↔ IsClosed B ∧ B = closure (interior B) ∧
      ∀ x ∈ frontier B, ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ g : E → ℝ, ContDiffOn ℝ 1 g U ∧ U ∩ B = { y ∈ U | g y ≤ 0 } ∧ fderiv ℝ g x ≠ 0 := Iff.rfl

private lemma defining_eval_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B U : Set E} {g : E → ℝ} {x : E} (hU : IsOpen U) (hxU : x ∈ U) (hxf : x ∈ frontier B)
    (hg : ContDiffOn ℝ 1 g U) (hUB : U ∩ B = { y ∈ U | g y ≤ 0 }) : g x = 0 := by
  have hg_cont : ContinuousAt g x := (hg.contDiffAt (hU.mem_nhds hxU)).continuousAt
  refine le_antisymm (by_contra fun h ↦ ?_) (by_contra fun h ↦ ?_)
  · obtain ⟨y, ⟨hyU, hy_pos⟩, hyB⟩ := mem_closure_iff_nhds.mp hxf.1 _ <|
      Filter.inter_mem (hU.mem_nhds hxU) (hg_cont.preimage_mem_nhds (Ioi_mem_nhds (lt_of_not_ge h)))
    linarith [((Set.ext_iff.mp hUB y).mp ⟨hyU, hyB⟩).2, mem_Ioi.mp hy_pos]
  · exact hxf.2 <| mem_interior.mpr ⟨U ∩ g ⁻¹' Iio 0,
      fun y ⟨hyU, hy_lt⟩ ↦ ((Set.ext_iff.mp hUB y).mpr ⟨hyU, (mem_Iio.mp hy_lt).le⟩).2,
      hg.continuousOn.isOpen_inter_preimage hU isOpen_Iio, hxU, lt_of_not_ge h⟩

/-- **Half-space equality for unit vectors**: unit vectors `u₁, u₂` with
`∀ v, ⟪u₁, v⟫ ≤ 0 → ⟪u₂, v⟫ ≤ 0` are equal. -/
theorem eq_of_forall_inner_nonpos_imp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₁ u₂ : E} (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1)
    (himp : ∀ v : E, ⟪u₁, v⟫ ≤ 0 → ⟪u₂, v⟫ ≤ 0) : u₁ = u₂ := by
  have horth : ∀ z : E, ⟪u₁, z⟫ = 0 → ⟪u₂, z⟫ = 0 := fun z hz ↦
    le_antisymm (himp z hz.le)
      (neg_nonpos.mp (by rw [← inner_neg_right]; exact himp (-z) (by simp [hz])))
  have hu₁_sq : ⟪u₁, u₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
  have hu₂_sq : ⟪u₂, u₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu₂, one_pow]
  have h0 := horth (u₂ - ⟪u₁, u₂⟫ • u₁) (by
    rw [inner_sub_right, inner_smul_right, hu₁_sq, mul_one, sub_self])
  rw [inner_sub_right, inner_smul_right, real_inner_comm u₁ u₂, hu₂_sq] at h0
  have hnonneg : 0 ≤ ⟪u₁, u₂⟫ := by
    have h := himp (-u₁) (by rw [inner_neg_right, hu₁_sq]; norm_num)
    rw [inner_neg_right, real_inner_comm u₁ u₂, neg_nonpos] at h; exact h
  have h1 : ⟪u₁, u₂⟫ = 1 := by nlinarith
  have hnorm : ‖u₁ - u₂‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm u₁ u₂, hu₁_sq, hu₂_sq, h1]; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Nonzero vectors whose closed nonpositive half-spaces satisfy inclusion have equal unit
normalizations. -/
theorem inv_norm_smul_eq_of_forall_inner_nonpos_imp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w₁ w₂ : E} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0)
    (himp : ∀ v : E, ⟪w₁, v⟫ ≤ 0 → ⟪w₂, v⟫ ≤ 0) : ‖w₁‖⁻¹ • w₁ = ‖w₂‖⁻¹ • w₂ := by
  have hn₁ : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁
  have hn₂ : 0 < ‖w₂‖ := norm_pos_iff.mpr hw₂
  refine eq_of_forall_inner_nonpos_imp
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₁.le), inv_mul_cancel₀ hn₁.ne'])
    (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn₂.le), inv_mul_cancel₀ hn₂.ne'])
    fun v hv ↦ ?_
  rw [real_inner_smul_left] at hv ⊢
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn₂.le)
    (himp v (by nlinarith [inv_pos.mpr hn₁]))

section HilbertBoundary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The **outward unit normal** `n_B(x)` of `B` at `x`, normalized from the Riesz dual of a local
$C^1$ defining function (`0` when none exists). -/
def outwardUnitNormal (B : Set E) (x : E) : E := by
  classical exact
    if h : ∃ U : Set E, IsOpen U ∧ x ∈ U ∧
        ∃ g : E → ℝ, ContDiffOn ℝ 1 g U ∧ U ∩ B = { y ∈ U | g y ≤ 0 } ∧ fderiv ℝ g x ≠ 0 then
      let w : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ h.choose_spec.2.2.choose x)
      ‖w‖⁻¹ • w
    else 0

private lemma inner_defining_nonpos_imp {B U₁ U₂ : Set E} {g₁ g₂ : E → ℝ} {x : E}
    (hU₁ : IsOpen U₁) (hxU₁ : x ∈ U₁) (hg₁ : ContDiffOn ℝ 1 g₁ U₁)
    (hUB₁ : U₁ ∩ B = { y ∈ U₁ | g₁ y ≤ 0 }) (hdf₁ : fderiv ℝ g₁ x ≠ 0)
    (hU₂ : IsOpen U₂) (hxU₂ : x ∈ U₂) (hg₂ : ContDiffOn ℝ 1 g₂ U₂)
    (hUB₂ : U₂ ∩ B = { y ∈ U₂ | g₂ y ≤ 0 }) (hxf : x ∈ frontier B) (v : E) :
    ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g₁ x), v⟫ ≤ 0 →
      ⟪(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g₂ x), v⟫ ≤ 0 := by
  let w₁ : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g₁ x)
  let w₂ : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g₂ x)
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦
    hdf₁ (by simpa [w₁] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  have hg₁0 : g₁ x = 0 := defining_eval_eq_zero hU₁ hxU₁ hxf hg₁ hUB₁
  have hg₂0 : g₂ x = 0 := defining_eval_eq_zero hU₂ hxU₂ hxf hg₂ hUB₂
  have hf₁ := ((hg₁.contDiffAt (hU₁.mem_nhds hxU₁)).differentiableAt one_ne_zero).hasFDerivAt
  have hf₂ := ((hg₂.contDiffAt (hU₂.mem_nhds hxU₂)).differentiableAt one_ne_zero).hasFDerivAt
  have hstrict : ∀ z : E, ⟪w₁, z⟫ < 0 → ⟪w₂, z⟫ ≤ 0 := fun z hlt ↦ by
    have hray : Continuous (fun t : ℝ ↦ x + t • z) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hd_ray : HasDerivAt (fun t : ℝ ↦ x + t • z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const z).const_add x
    have hf₁_0 : HasFDerivAt g₁ (fderiv ℝ g₁ x) (x + (0 : ℝ) • z) := by simpa using hf₁
    have hf₂_0 : HasFDerivAt g₂ (fderiv ℝ g₂ x) (x + (0 : ℝ) • z) := by simpa using hf₂
    have hd₁ : HasDerivAt (fun t : ℝ ↦ g₁ (x + t • z)) (fderiv ℝ g₁ x z) 0 :=
      hf₁_0.comp_hasDerivAt 0 hd_ray
    have hd₂ : HasDerivAt (fun t : ℝ ↦ g₂ (x + t • z)) (fderiv ℝ g₂ x z) 0 :=
      hf₂_0.comp_hasDerivAt 0 hd_ray
    have hf₁_lt : fderiv ℝ g₁ x z < 0 := by
      simpa [w₁, InnerProductSpace.toDual_symm_apply] using hlt
    have hx0 : x + (0 : ℝ) • z = x := by simp
    have hev_lt := hd₁.tendsto_slope_zero_right.eventually (Iio_mem_nhds hf₁_lt)
    have hev_U₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • z ∈ U₁ := nhdsWithin_le_nhds
      ((hray.continuousAt (x := 0)).preimage_mem_nhds (hx0.symm ▸ hU₁.mem_nhds hxU₁))
    have hev_U₂ : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • z ∈ U₂ := nhdsWithin_le_nhds
      ((hray.continuousAt (x := 0)).preimage_mem_nhds (hx0.symm ▸ hU₂.mem_nhds hxU₂))
    have hev_le₂ : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        t⁻¹ • (g₂ (x + (0 + t) • z) - g₂ (x + (0 : ℝ) • z)) ≤ 0 := by
      filter_upwards [self_mem_nhdsWithin, hev_lt, hev_U₁, hev_U₂] with t ht h₁ ht₁ ht₂
      rw [zero_add, zero_smul, add_zero, hg₁0, sub_zero, smul_eq_mul] at h₁
      have hg₁_neg : g₁ (x + t • z) < 0 := by
        by_contra! hge; linarith [mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le) hge]
      have hB : x + t • z ∈ B := ((Set.ext_iff.mp hUB₁ _).mpr ⟨ht₁, hg₁_neg.le⟩).2
      have hg₂_le : g₂ (x + t • z) ≤ 0 := ((Set.ext_iff.mp hUB₂ _).mp ⟨ht₂, hB⟩).2
      rw [zero_add, zero_smul, add_zero, hg₂0, sub_zero, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mem_Ioi.mp ht).le) hg₂_le
    simpa [w₂, InnerProductSpace.toDual_symm_apply] using
      le_of_tendsto hd₂.tendsto_slope_zero_right hev_le₂
  intro hv; by_contra! hgt
  let δ : ℝ := ⟪w₂, v⟫ / (2 * (|⟪w₂, w₁⟫| + 1))
  have hδ : 0 < δ := div_pos hgt (by positivity)
  have hle₂ := hstrict (v - δ • w₁)
    (by rw [inner_sub_right, inner_smul_right]; nlinarith [real_inner_self_pos.mpr hw₁_ne])
  rw [inner_sub_right, inner_smul_right] at hle₂
  have hbd : δ * ⟪w₂, w₁⟫ ≤ ⟪w₂, v⟫ / 2 := by
    calc δ * ⟪w₂, w₁⟫ ≤ δ * (|⟪w₂, w₁⟫| + 1) :=
          mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) hδ.le
      _ = ⟪w₂, v⟫ / 2 := by
          dsimp only [δ]; field_simp [(by positivity : (0 : ℝ) < |⟪w₂, w₁⟫| + 1).ne']
  linarith

/-- **Independence of `outwardUnitNormal` from the local defining function**. -/
theorem outwardUnitNormal_eq_of_defining {B U : Set E} {g : E → ℝ} {x : E}
    (hU : IsOpen U) (hxU : x ∈ U) (hxf : x ∈ frontier B) (hg : ContDiffOn ℝ 1 g U)
    (hUB : U ∩ B = { y ∈ U | g y ≤ 0 }) (hdf : fderiv ℝ g x ≠ 0) :
    outwardUnitNormal B x =
      let w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x); ‖w‖⁻¹ • w := by
  classical
  dsimp only [outwardUnitNormal]; split_ifs with hex
  · obtain ⟨hU', hxU', hspec⟩ := hex.choose_spec
    obtain ⟨hg', hUB', hdf'⟩ := hspec.choose_spec
    exact inv_norm_smul_eq_of_forall_inner_nonpos_imp
      (fun h0 ↦ hdf' (by simpa using congrArg (InnerProductSpace.toDual ℝ E) h0))
      (fun h0 ↦ hdf (by simpa using congrArg (InnerProductSpace.toDual ℝ E) h0))
      (inner_defining_nonpos_imp hU' hxU' hg' hUB' hdf' hU hxU hg hUB hxf)
  · exact absurd ⟨U, hU, hxU, g, hg, hUB, hdf⟩ hex

/-- At every boundary point of a set with $C^1$ boundary, `‖outwardUnitNormal B x‖ = 1`. -/
theorem norm_outwardUnitNormal {B : Set E} (hB : HasC1Boundary B) {x : E} (hx : x ∈ frontier B) :
    ‖outwardUnitNormal B x‖ = 1 := by
  obtain ⟨U, hU, hxU, g, hg, hUB, hdf⟩ := hB.2.2 x hx
  rw [outwardUnitNormal_eq_of_defining hU hxU hx hg hUB hdf]
  set w := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g x)
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦
    hdf (by simpa [w] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne']

/-- At every boundary point of a set with $C^1$ boundary, `outwardUnitNormal B x` lies in the unit
sphere. -/
theorem outwardUnitNormal_mem_sphere {B : Set E} (hB : HasC1Boundary B) {x : E}
    (hx : x ∈ frontier B) : outwardUnitNormal B x ∈ sphere (0 : E) 1 := by
  simp [norm_outwardUnitNormal hB hx]

private lemma hasFDerivAt_norm_sub_sq_sub (c x : E) (ρ : ℝ) :
    HasFDerivAt (fun y : E ↦ ‖y - c‖ ^ 2 - ρ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E (x - c)) x := by
  have hid : HasFDerivAt (fun y : E ↦ y - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  refine (((hid.inner ℝ hid).sub_const (ρ ^ 2)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · dsimp only; rw [real_inner_self_eq_norm_sq]
  · ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, FunLike.coe_smul,
      Pi.smul_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm v (x - c), smul_eq_mul]
    ring

/-- Every positive-radius closed ball in a real Hilbert space has $C^1$ boundary. -/
theorem hasC1Boundary_closedBall (c : E) {ρ : ℝ} (hρ : 0 < ρ) :
    HasC1Boundary (closedBall c ρ) := by
  refine ⟨isClosed_closedBall, by rw [interior_closedBall c hρ.ne', closure_ball c hρ.ne'],
    fun x hx ↦ ?_⟩
  rw [frontier_closedBall c hρ.ne', mem_sphere, dist_eq_norm] at hx
  let g : E → ℝ := fun y ↦ ‖y - c‖ ^ 2 - ρ ^ 2
  refine ⟨univ, isOpen_univ, mem_univ x, g,
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn, ?_, ?_⟩
  · ext y; simp only [g, mem_inter_iff, mem_univ, true_and, mem_closedBall, dist_eq_norm,
      Set.mem_ofPred_eq, sub_nonpos]
    exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero hρ.le h⟩
  · rw [(hasFDerivAt_norm_sub_sq_sub c x ρ).fderiv]; intro h0
    have hxc : x - c = 0 := by simpa using congrArg (InnerProductSpace.toDual ℝ E).symm h0
    rw [hxc, norm_zero] at hx; linarith

/-- The outward unit normal of `closedBall c ρ` (`ρ > 0`) at `x ∈ sphere c ρ` is `ρ⁻¹ • (x - c)`. -/
theorem outwardUnitNormal_closedBall (c : E) {ρ : ℝ} (hρ : 0 < ρ) {x : E}
    (hx : x ∈ sphere c ρ) : outwardUnitNormal (closedBall c ρ) x = ρ⁻¹ • (x - c) := by
  have hxf : x ∈ frontier (closedBall c ρ) := by rw [frontier_closedBall c hρ.ne']; exact hx
  have hnorm : ‖x - c‖ = ρ := by simpa [dist_eq_norm] using mem_sphere.mp hx
  let g : E → ℝ := fun y ↦ ‖y - c‖ ^ 2 - ρ ^ 2
  have hf : HasFDerivAt g ((2 : ℝ) • InnerProductSpace.toDual ℝ E (x - c)) x :=
    hasFDerivAt_norm_sub_sq_sub c x ρ
  have hdf : fderiv ℝ g x ≠ 0 := by
    rw [hf.fderiv]; intro h0
    have hxc : x - c = 0 := by simpa using congrArg (InnerProductSpace.toDual ℝ E).symm h0
    rw [hxc, norm_zero] at hnorm; linarith
  have hUB : univ ∩ closedBall c ρ = { y ∈ univ | g y ≤ 0 } := by
    ext y; simp only [g, mem_inter_iff, mem_univ, true_and, mem_closedBall, dist_eq_norm,
      Set.mem_ofPred_eq, sub_nonpos]
    exact ⟨fun h ↦ pow_le_pow_left₀ (norm_nonneg _) h 2,
      fun h ↦ le_of_pow_le_pow_left₀ two_ne_zero hρ.le h⟩
  have hg_cd : ContDiffOn ℝ 1 g univ :=
    (((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).contDiffOn
  rw [outwardUnitNormal_eq_of_defining isOpen_univ (mem_univ x) hxf hg_cd hUB hdf]
  dsimp only; rw [hf.fderiv, map_smul, LinearIsometryEquiv.symm_apply_apply, norm_smul, hnorm,
    Real.norm_of_nonneg zero_le_two, smul_smul]
  congr 1; field_simp [hρ.ne']

end HilbertBoundary
end C1BoundaryAndNormals

section RobustTrapping
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `B` is an **`r`-robust trapping region** for `A` under `f` if `B` is compact, regular
closed, satisfies `A ⊆ interior B` and `B ⊆ basin f A`, and traps all `r`-admissible controlled
trajectories starting in `B`. -/
def IsRobustTrappingRegion (f : E → E) (A : Set E) (r : ℝ) (B : Set E) : Prop :=
  IsCompact B ∧ B = closure (interior B) ∧ A ⊆ interior B ∧ B ⊆ basin f A ∧
    ∀ x₀ ∈ B, ∀ t ≥ 0, ∀ u ∈ admissibleControls r t, ∀ γ,
      IsControlledTrajectoryOn f u x₀ t γ → ∀ s ∈ Icc 0 t, γ s ∈ B
theorem isRobustTrappingRegion_def (f : E → E) (A : Set E) (r : ℝ) (B : Set E) :
    IsRobustTrappingRegion f A r B = (IsCompact B ∧ B = closure (interior B) ∧ A ⊆ interior B ∧
      B ⊆ basin f A ∧ ∀ x₀ ∈ B, ∀ t ≥ 0, ∀ u ∈ admissibleControls r t, ∀ γ,
        IsControlledTrajectoryOn f u x₀ t γ → ∀ s ∈ Icc 0 t, γ s ∈ B) := rfl
@[grind =] theorem isRobustTrappingRegion_iff {f : E → E} {A : Set E} {r : ℝ} {B : Set E} :
    IsRobustTrappingRegion f A r B ↔ IsCompact B ∧ B = closure (interior B) ∧ A ⊆ interior B ∧
      B ⊆ basin f A ∧ ∀ x₀ ∈ B, ∀ t ≥ 0, ∀ u ∈ admissibleControls r t, ∀ γ,
        IsControlledTrajectoryOn f u x₀ t γ → ∀ s ∈ Icc 0 t, γ s ∈ B := Iff.rfl

namespace IsRobustTrappingRegion
section Accessors
variable {f : E → E} {A : Set E} {r : ℝ} {B : Set E}

theorem isCompact (hB : IsRobustTrappingRegion f A r B) : IsCompact B := hB.1
theorem eq_closure_interior (hB : IsRobustTrappingRegion f A r B) : B = closure (interior B) :=
  hB.2.1
theorem subset_interior (hB : IsRobustTrappingRegion f A r B) : A ⊆ interior B := hB.2.2.1
theorem subset_basin (hB : IsRobustTrappingRegion f A r B) : B ⊆ basin f A := hB.2.2.2.1
theorem mem_of_isControlledTrajectoryOn (hB : IsRobustTrappingRegion f A r B) {x₀ : E}
    (hx₀ : x₀ ∈ B) {t : ℝ} (ht : 0 ≤ t) {u : ℝ → E} (hu : u ∈ admissibleControls r t) {γ : ℝ → E}
    (hγ : IsControlledTrajectoryOn f u x₀ t γ) {s : ℝ} (hs : s ∈ Icc 0 t) : γ s ∈ B :=
  hB.2.2.2.2 x₀ hx₀ t ht u hu γ hγ s hs

/-- An `r`-robust trapping region contains `closure (reachableSet f r A)`. -/
theorem closure_reachableSet_subset (hB : IsRobustTrappingRegion f A r B) :
    closure (reachableSet f r A) ⊆ B :=
  hB.isCompact.isClosed.closure_subset_iff.mpr fun _ hz ↦
    let ⟨_, ht, _, hx₀, _, hu, _, hγ, hy⟩ := mem_reachableSet_iff.mp hz
    hy ▸ hB.mem_of_isControlledTrajectoryOn (interior_subset (hB.subset_interior hx₀)) ht hu hγ
      ⟨ht, le_rfl⟩

/-- On a proper normed space, any robust trapping region is compactly contained in `basin f A`. -/
theorem compactlyContained [ProperSpace E] (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    (hA : IsAttractor f A) (hB : IsRobustTrappingRegion f A r B) :
    CompactlyContained B (basin f A) :=
  (compactlyContained_of_isOpen (hA.isOpen_basin hlip hf)).mpr ⟨hB.isCompact, hB.subset_basin⟩

/-- Lower bound `ENNReal.ofReal r ≤ continuousIntensityENNReal f A` from a robust trapping region.
-/
theorem ofReal_le_continuousIntensityENNReal [ProperSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) (hA : IsAttractor f A) (hr : 0 ≤ r)
    (hB : IsRobustTrappingRegion f A r B) :
    ENNReal.ofReal r ≤ continuousIntensityENNReal f A :=
  Papers.arxiv_2608_02933.ofReal_le_continuousIntensityENNReal hr
    ⟨B, hB.compactlyContained hlip hf hA, hB.closure_reachableSet_subset⟩

/-- Real lower bound `r ≤ continuousIntensity f A` from a robust trapping region when finite. -/
theorem le_continuousIntensity [ProperSpace E] (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) (hA : IsAttractor f A) (hr : 0 ≤ r)
    (hfin : continuousIntensityENNReal f A ≠ ⊤) (hB : IsRobustTrappingRegion f A r B) :
    r ≤ continuousIntensity f A :=
  le_continuousIntensity_of_admissible hr hfin
    ⟨B, hB.compactlyContained hlip hf hA, hB.closure_reachableSet_subset⟩

end Accessors
end IsRobustTrappingRegion
end RobustTrapping

section InwardPointingCriterion
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Inward-pointing trapping criterion**. -/
theorem isRobustTrappingRegion_of_inward {f : E → E} (hf_cont : Continuous f) {A B : Set E}
    {r γ : ℝ} (hB_comp : IsCompact B) (hB_c1 : HasC1Boundary B) (hAB : A ⊆ interior B)
    (hB_bas : B ⊆ basin f A) (hr : 0 < r) (hγ : 0 < γ)
    (hinw : ∀ x ∈ frontier B, ⟪outwardUnitNormal B x, f x⟫ + r ≤ -γ) :
    IsRobustTrappingRegion f A r B := by
  refine ⟨hB_comp, hB_c1.2.1, hAB, hB_bas, fun x₀ hx₀ t ht u hu σ hσ t₁ ht₁ ↦ ?_⟩
  by_contra hnot
  let S_stay : Set ℝ := { s ∈ Icc 0 t₁ | ∀ θ ∈ Icc 0 s, σ θ ∈ B }
  have h0_mem : (0 : ℝ) ∈ S_stay := ⟨⟨le_rfl, ht₁.1⟩, fun θ hθ ↦ by
    obtain rfl : θ = 0 := le_antisymm hθ.2 hθ.1; simpa [hσ.apply_zero] using hx₀⟩
  have hS_bdd : BddAbove S_stay := ⟨t₁, fun _ hs ↦ hs.1.2⟩
  let τ : ℝ := sSup S_stay
  have hτ0 : 0 ≤ τ := le_csSup hS_bdd h0_mem
  have hτ_le : τ ≤ t₁ := csSup_le ⟨0, h0_mem⟩ fun _ hs ↦ hs.1.2
  have hσ_cont : ContinuousOn σ (Icc 0 t₁) := hσ.continuousOn.mono (Icc_subset_Icc_right ht₁.2)
  have hstay_lt : ∀ θ ∈ Ico 0 τ, σ θ ∈ B := fun θ hθ ↦
    let ⟨_, hs, hθs⟩ := (lt_csSup_iff hS_bdd ⟨0, h0_mem⟩).mp hθ.2; hs.2 θ ⟨hθ.1, hθs.le⟩
  have hστ_B : σ τ ∈ B := by
    rcases hτ0.eq_or_lt with hτ_eq | hτ_pos
    · rw [← hτ_eq, hσ.apply_zero]; exact hx₀
    · have hcl : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico hτ_pos.ne]; exact ⟨hτ0, le_rfl⟩
      have hsub_Ico : Ico 0 τ ⊆ Icc 0 t₁ := fun _ h ↦ ⟨h.1, h.2.le.trans hτ_le⟩
      exact hB_c1.1.closure_subset <|
        ((hσ_cont τ ⟨hτ0, hτ_le⟩).mono hsub_Ico).mem_closure hcl hstay_lt
  have hτ_mem : τ ∈ S_stay := ⟨⟨hτ0, hτ_le⟩, fun θ hθ ↦
    hθ.2.eq_or_lt.elim (fun heq ↦ heq ▸ hστ_B) (fun hlt ↦ hstay_lt θ ⟨hθ.1, hlt⟩)⟩
  have hτ_lt : τ < t₁ := hτ_le.lt_of_ne fun heq ↦ hnot (heq ▸ hστ_B)
  have hz_front : σ τ ∈ frontier B := ⟨subset_closure hστ_B, fun hint ↦ by
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hσ_cont τ ⟨hτ0, hτ_le⟩).preimage_mem_nhdsWithin (isOpen_interior.mem_nhds hint))
    let s₁ : ℝ := min t₁ (τ + δ₁ / 2)
    have hs₁_gt : τ < s₁ := lt_min hτ_lt (by linarith)
    refine (le_csSup hS_bdd ⟨⟨hτ0.trans hs₁_gt.le, min_le_left _ _⟩, fun θ hθ ↦ ?_⟩).not_gt hs₁_gt
    rcases le_or_gt θ τ with hle | hgt
    · exact hτ_mem.2 θ ⟨hθ.1, hle⟩
    · refine interior_subset (hball ⟨?_, ⟨hθ.1, hθ.2.trans (min_le_left _ _)⟩⟩)
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hgt)]
      linarith [hθ.2.trans (min_le_right _ _)]⟩
  obtain ⟨U, hU_open, hzU, g, hg_cd, hUB, hdf_ne⟩ := hB_c1.2.2 (σ τ) hz_front
  let w₀ : E := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ g (σ τ))
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr fun h0 ↦
    hdf_ne (by simpa [w₀] using congrArg (InnerProductSpace.toDual ℝ E) h0)
  have hinw_z := hinw (σ τ) hz_front
  rw [outwardUnitNormal_eq_of_defining hU_open hzU hz_front hg_cd hUB hdf_ne] at hinw_z
  have hΨ_neg : (fderiv ℝ g (σ τ)) (f (σ τ)) + ‖fderiv ℝ g (σ τ)‖ * r < 0 := by
    have h1 : ⟪‖w₀‖⁻¹ • w₀, f (σ τ)⟫ = ‖w₀‖⁻¹ * (fderiv ℝ g (σ τ)) (f (σ τ)) := by
      simp [w₀, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
    have h2 : ‖w₀‖ = ‖fderiv ℝ g (σ τ)‖ := LinearIsometryEquiv.norm_map _ _
    dsimp only at hinw_z; rw [h1] at hinw_z
    have hmul := mul_le_mul_of_nonneg_left hinw_z hw₀_pos.le
    rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hw₀_pos.ne', one_mul, h2] at hmul
    linarith [mul_pos (h2 ▸ hw₀_pos) hγ]
  let Ψ : E → ℝ := fun y ↦ (fderiv ℝ g y) (f y) + ‖fderiv ℝ g y‖ * r
  have hfd_c : ContinuousOn (fderiv ℝ g) U := hg_cd.continuousOn_fderiv_of_isOpen hU_open le_rfl
  have hΨ_cont : ContinuousOn Ψ U := (isBoundedBilinearMap_apply.continuous.comp_continuousOn
    (hfd_c.prodMk hf_cont.continuousOn)).add
    ((continuous_norm.comp_continuousOn hfd_c).mul continuousOn_const)
  obtain ⟨δ₂, hδ₂, hσ_nhds⟩ := Metric.mem_nhdsWithin_iff.mp <|
    (hσ_cont τ ⟨hτ0, hτ_le⟩).preimage_mem_nhdsWithin <| Filter.inter_mem (hU_open.mem_nhds hzU)
      ((hΨ_cont.continuousAt (hU_open.mem_nhds hzU)).preimage_mem_nhds (Iio_mem_nhds hΨ_neg))
  let s₂ : ℝ := min t₁ (τ + δ₂ / 2)
  have hs₂_gt : τ < s₂ := lt_min hτ_lt (by linarith)
  have hex_out : ∃ sStar ∈ Icc τ s₂, σ sStar ∉ B := by
    by_contra! hall
    exact (le_csSup hS_bdd ⟨⟨hτ0.trans hs₂_gt.le, min_le_left _ _⟩, fun θ hθ ↦
      (le_or_gt θ τ).elim (fun hle ↦ hτ_mem.2 θ ⟨hθ.1, hle⟩)
        (fun hgt ↦ hall θ ⟨hgt.le, hθ.2⟩)⟩).not_gt hs₂_gt
  obtain ⟨sStar, hsStar, hnot_B⟩ := hex_out
  have hsStar_gt : τ < sStar := hsStar.1.lt_of_ne fun heq ↦ hnot_B (heq ▸ hστ_B)
  have hsub_V : ∀ θ ∈ Icc τ sStar, σ θ ∈ U ∧ Ψ (σ θ) < 0 := fun θ hθ ↦
    hσ_nhds ⟨by rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hθ.1)]
                linarith [hθ.2.trans (hsStar.2.trans (min_le_right _ _))],
      ⟨hτ0.trans hθ.1, (hθ.2.trans hsStar.2).trans (min_le_left _ _)⟩⟩
  have hg_pos : 0 < g (σ sStar) := by
    by_contra! hle
    exact hnot_B (((Set.ext_iff.mp hUB _).mpr ⟨(hsub_V sStar ⟨hsStar.1, le_rfl⟩).1, hle⟩).2)
  have hg_zero : g (σ τ) = 0 := defining_eval_eq_zero hU_open hzU hz_front hg_cd hUB
  obtain ⟨-, hσ_ac0, hσ_der0⟩ :=
    (isControlledTrajectoryOn_iff_ac hf_cont ht (integrableOn_of_mem_admissibleControls hu)).mp hσ
  have hsub_t : Icc τ sStar ⊆ Icc 0 t :=
    fun _ hθ ↦ ⟨hτ0.trans hθ.1, (hθ.2.trans hsStar.2).trans ((min_le_left _ _).trans ht₁.2)⟩
  have hgσ_ac : AbsolutelyContinuousOnInterval (g ∘ σ) τ sStar :=
    (hσ_ac0.mono (by rw [uIcc_of_le hsStar_gt.le, uIcc_of_le ht]; exact hsub_t)).comp_of_contDiffAt
      fun _ ⟨θ, hθ, hθy⟩ ↦ by
        rw [uIcc_of_le hsStar_gt.le] at hθ
        exact hθy ▸ hg_cd.contDiffAt (hU_open.mem_nhds (hsub_V θ hθ).1)
  have hd_nonpos : ∀ᵐ θ ∂volume.restrict (Icc τ sStar), deriv (g ∘ σ) θ ≤ 0 := by
    have hu_bd := ae_restrict_of_ae_restrict_of_subset hsub_t
      (ae_norm_le_of_mem_admissibleControls hr.le hu)
    have hder := ae_restrict_of_ae_restrict_of_subset hsub_t hσ_der0
    rw [ae_restrict_iff' measurableSet_Icc] at hu_bd hder ⊢
    filter_upwards [hu_bd, hder] with θ hθu hθd hθ
    have hfg := ((hg_cd.contDiffAt (hU_open.mem_nhds (hsub_V θ hθ).1)).differentiableAt
      one_ne_zero).hasFDerivAt
    rw [(hfg.comp_hasDerivAt θ (hθd hθ)).deriv, map_add]
    have h1 : (fderiv ℝ g (σ θ)) (u θ) ≤ ‖fderiv ℝ g (σ θ)‖ * r :=
      (le_abs_self _).trans <| (ContinuousLinearMap.le_opNorm (fderiv ℝ g (σ θ)) (u θ)).trans
        (mul_le_mul_of_nonneg_left (hθu hθ) (norm_nonneg _))
    linarith [(hsub_V θ hθ).2]
  have hint_le : (g ∘ σ) sStar - (g ∘ σ) τ ≤ 0 := by
    rw [← hgσ_ac.integral_deriv_eq_sub, ← intervalIntegral.integral_zero (a := τ) (b := sStar)]
    exact intervalIntegral.integral_mono_ae_restrict hsStar_gt.le hgσ_ac.intervalIntegrable_deriv
      intervalIntegrable_const hd_nonpos
  simp only [Function.comp_apply, hg_zero, sub_zero] at hint_le; linarith

/-- **Inward-pointing intensity lower bound**. -/
theorem inward_trapping [ProperSpace E] {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {A B : Set E} (hA : IsAttractor f A) {r γ : ℝ}
    (hB_comp : IsCompact B) (hB_c1 : HasC1Boundary B) (hAB : A ⊆ interior B)
    (hB_bas : B ⊆ basin f A) (hr : 0 < r) (hγ : 0 < γ)
    (hinw : ∀ x ∈ frontier B, ⟪outwardUnitNormal B x, f x⟫ + r ≤ -γ) :
    IsRobustTrappingRegion f A r B ∧ closure (reachableSet f r A) ⊆ B ∧
      CompactlyContained B (basin f A) ∧ ENNReal.ofReal r ≤ continuousIntensityENNReal f A := by
  have htrap := isRobustTrappingRegion_of_inward hlip.continuous hB_comp hB_c1 hAB hB_bas hr hγ hinw
  exact ⟨htrap, htrap.closure_reachableSet_subset, htrap.compactlyContained hlip hf hA,
    htrap.ofReal_le_continuousIntensityENNReal hlip hf hA hr.le⟩

end InwardPointingCriterion

section DiscreteTrappingCriterion
variable {E : Type*} [NormedAddCommGroup E]

/-- If `A ⊆ interior B`, `B` is closed, `0 ≤ ε`, and `closedBall (F x) ε ⊆ interior B` for all
`x ∈ B`, then `closure (discreteReachableSet F ε A) ⊆ B`. -/
theorem closure_discreteReachableSet_subset_of_trapping {F : E → E} {A B : Set E} {ε : ℝ}
    (hB_cl : IsClosed B) (hAB : A ⊆ interior B) (hε : 0 ≤ ε)
    (htrap : ∀ x ∈ B, closedBall (F x) ε ⊆ interior B) :
    closure (discreteReachableSet F ε A) ⊆ B := by
  refine hB_cl.closure_subset_iff.mpr (iUnion_subset fun k ↦ ?_)
  induction k with
  | zero => exact hAB.trans interior_subset
  | succ k ih =>
    rcases hε.eq_or_lt with rfl | hpos
    · rw [discreteExactReachable_succ_zero]
      rintro _ ⟨x, hx, rfl⟩; exact interior_subset (htrap x (ih hx) (mem_closedBall_self le_rfl))
    · rw [discreteExactReachable_succ_of_pos F hpos]
      exact iUnion₂_subset fun x hx ↦
        ball_subset_closedBall.trans ((htrap x (ih hx)).trans interior_subset)

/-- **Discrete trapping criterion**. -/
theorem ofReal_le_discreteIntensityENNReal_of_trapping {F : E → E} {A B : Set E}
    (hF : Continuous F) (hA : IsDiscreteAttractor F A) (hB : IsCompact B)
    (hAB : A ⊆ interior B) (hB_bas : B ⊆ discreteBasin F A) {ε : ℝ} (hε : 0 ≤ ε)
    (htrap : ∀ x ∈ B, closedBall (F x) ε ⊆ interior B) :
    closure (discreteReachableSet F ε A) ⊆ B ∧
      ENNReal.ofReal ε ≤ discreteIntensityENNReal F A := by
  have hcl := closure_discreteReachableSet_subset_of_trapping hB.isClosed hAB hε htrap
  exact ⟨hcl, ofReal_le_discreteIntensityENNReal hε
    ⟨B, (compactlyContained_of_isOpen (hA.isOpen_discreteBasin hF)).mpr ⟨hB, hB_bas⟩, hcl⟩⟩

/-- Real-valued discrete trapping lower bound `ε ≤ discreteIntensity F A` when finite. -/
theorem le_discreteIntensity_of_trapping {F : E → E} {A B : Set E}
    (hF : Continuous F) (hA : IsDiscreteAttractor F A) (hB : IsCompact B)
    (hAB : A ⊆ interior B) (hB_bas : B ⊆ discreteBasin F A) {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : discreteIntensityENNReal F A ≠ ⊤)
    (htrap : ∀ x ∈ B, closedBall (F x) ε ⊆ interior B) : ε ≤ discreteIntensity F A :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (ofReal_le_discreteIntensityENNReal_of_trapping hF hA hB hAB hB_bas hε htrap).2

end DiscreteTrappingCriterion

/-! ## 3. Boundary-Contact Characterization and Escape-to-Infinity Sharpness -/

section BoundaryContact
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real **boundary-contact threshold** $\mu_\partial(A) \in [0, \infty]$. -/
def boundaryContactThresholdENNReal (f : E → E) (A : Set E) : ℝ≥0∞ :=
  sInf { x : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ x = ENNReal.ofReal r ∧
    (closure (reachableSet f r A) ∩ frontier (basin f A)).Nonempty }
theorem boundaryContactThresholdENNReal_def (f : E → E) (A : Set E) :
    boundaryContactThresholdENNReal f A = sInf { x : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧
      x = ENNReal.ofReal r ∧ (closure (reachableSet f r A) ∩ frontier (basin f A)).Nonempty } := rfl

/-- Real-valued **boundary-contact threshold** $\mu_\partial(A)$. -/
def boundaryContactThreshold (f : E → E) (A : Set E) : ℝ :=
  (boundaryContactThresholdENNReal f A).toReal
theorem boundaryContactThreshold_def (f : E → E) (A : Set E) :
    boundaryContactThreshold f A = (boundaryContactThresholdENNReal f A).toReal := rfl

/-- Nonnegativity of the real-valued boundary-contact threshold. -/
theorem boundaryContactThreshold_nonneg (f : E → E) (A : Set E) :
    0 ≤ boundaryContactThreshold f A := ENNReal.toReal_nonneg

/-- Unconditional bound `continuousIntensityENNReal f A ≤ boundaryContactThresholdENNReal f A`. -/
theorem continuousIntensityENNReal_le_boundaryContactThresholdENNReal (f : E → E) (A : Set E) :
    continuousIntensityENNReal f A ≤ boundaryContactThresholdENNReal f A := by
  refine sSup_le fun _ ⟨r, _, hxr, K, hK, hsub⟩ ↦ le_sInf fun _ ⟨r', _, hxr', z, hz_cl, hz_fr⟩ ↦ ?_
  rw [hxr, hxr']; refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦ ?_)
  exact hz_fr.2
    (hK.subset_interior (hsub (closure_mono (reachableSet_mono hlt.le Subset.rfl) hz_cl)))

private lemma closure_reachableSet_subset_basin_of_disjoint_frontier [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {A : Set E}
    (hA : IsAttractor f A) {r : ℝ}
    (hdisj : closure (reachableSet f r A) ∩ frontier (basin f A) = ∅) :
    closure (reachableSet f r A) ⊆ basin f A := by
  have hopen : IsOpen (basin f A) := hA.isOpen_basin hlip hf
  have hreach_sub : reachableSet f r A ⊆ basin f A := fun y hy ↦ by
    obtain ⟨t, ht, x₀, hx₀, u, hu, γ, hγ, rfl⟩ := mem_reachableSet_iff.mp hy
    by_contra hnot
    let B_out : Set ℝ := Icc 0 t ∩ γ ⁻¹' (basin f A)ᶜ
    have hs_mem : sInf B_out ∈ B_out :=
      (hγ.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc hopen.isClosed_compl).csInf_mem
        ⟨t, ⟨ht, le_rfl⟩, hnot⟩ (bddBelow_Icc.mono inter_subset_left)
    let sStar : ℝ := sInf B_out
    have hs_pos : 0 < sStar := hs_mem.1.1.lt_of_ne' fun h0 ↦
      hs_mem.2 (h0 ▸ hγ.apply_zero ▸ hA.subset_basin hx₀)
    have hstay : ∀ θ ∈ Ico 0 sStar, γ θ ∈ basin f A := fun θ hθ ↦ by
      by_contra hθ_out
      exact notMem_of_lt_csInf hθ.2 (bddBelow_Icc.mono inter_subset_left)
        ⟨⟨hθ.1, hθ.2.le.trans hs_mem.1.2⟩, hθ_out⟩
    have hcl_bas : γ sStar ∈ closure (basin f A) := by
      have hcl_Ico : sStar ∈ closure (Ico 0 sStar) := by
        rw [closure_Ico hs_pos.ne]; exact ⟨hs_pos.le, le_rfl⟩
      have hsub_Ico : Ico 0 sStar ⊆ Icc 0 t := fun _ h ↦ ⟨h.1, h.2.le.trans hs_mem.1.2⟩
      exact ((hγ.continuousOn sStar hs_mem.1).mono hsub_Ico).mem_closure hcl_Ico hstay
    have hfr : γ sStar ∈ frontier (basin f A) := by
      rw [frontier, hopen.interior_eq]; exact ⟨hcl_bas, hs_mem.2⟩
    have hreach : γ sStar ∈ reachableSet f r A := mem_reachableSet_iff.mpr
      ⟨sStar, hs_pos.le, x₀, hx₀, u, mem_admissibleControls_restrict hs_mem.1.2 hu, γ,
        hγ.restrict hs_pos.le hs_mem.1.2, rfl⟩
    exact Set.eq_empty_iff_forall_notMem.mp hdisj (γ sStar) ⟨subset_closure hreach, hfr⟩
  intro z hz; by_contra hz_not
  exact Set.eq_empty_iff_forall_notMem.mp hdisj z
    ⟨hz, by rw [frontier, hopen.interior_eq]; exact ⟨closure_mono hreach_sub hz, hz_not⟩⟩

/-- **First-contact characterization of continuous intensity**. -/
theorem continuousIntensityENNReal_eq_boundaryContactThresholdENNReal [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {A : Set E}
    (hA : IsAttractor f A)
    (hno_esc : Bornology.IsBounded (basin f A) ∨
      ∃ Q : Set E, IsCompact Q ∧ ∀ r : ℝ, 0 ≤ r →
        ENNReal.ofReal r < boundaryContactThresholdENNReal f A →
          closure (reachableSet f r A) ⊆ Q) :
    continuousIntensityENNReal f A = boundaryContactThresholdENNReal f A := by
  refine le_antisymm (continuousIntensityENNReal_le_boundaryContactThresholdENNReal f A) ?_
  by_contra! hlt
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hlt
  have hy_top : y ≠ ⊤ := (hy_lt.trans_le le_top).ne
  set r : ℝ := y.toReal
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hy_top] at hy_gt hy_lt
  change continuousIntensityENNReal f A < ENNReal.ofReal r at hy_gt
  change ENNReal.ofReal r < boundaryContactThresholdENNReal f A at hy_lt
  have hdisj : closure (reachableSet f r A) ∩ frontier (basin f A) = ∅ := by
    rcases hr_nn.eq_or_lt with hr0 | hr_pos
    · obtain ⟨y', hy'_gt, hy'_lt⟩ := exists_between hy_lt
      have hy'_top : y' ≠ ⊤ := (hy'_lt.trans_le le_top).ne
      let r' : ℝ := y'.toReal
      have hr'_pos : 0 < r' := by
        rw [← hr0, ENNReal.ofReal_zero] at hy'_gt; exact ENNReal.toReal_pos hy'_gt.ne' hy'_top
      have hr'_lt : ENNReal.ofReal r' < boundaryContactThresholdENNReal f A := by
        rw [ENNReal.ofReal_toReal hy'_top]; exact hy'_lt
      have hd' : closure (reachableSet f r' A) ∩ frontier (basin f A) = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
          hr'_lt.not_ge (sInf_le ⟨r', hr'_pos, rfl, z, hz⟩)
      exact eq_empty_of_subset (inter_subset_inter_left _
        (closure_mono (reachableSet_mono (hr0 ▸ hr'_pos.le) Subset.rfl))) hd'
    · exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        hy_lt.not_ge (sInf_le ⟨r, hr_pos, rfl, z, hz⟩)
  have hsub_bas := closure_reachableSet_subset_basin_of_disjoint_frontier hlip hf hA hdisj
  have hcomp : IsCompact (closure (reachableSet f r A)) :=
    hno_esc.elim (fun hbdd ↦ Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (hbdd.subset hsub_bas)) fun ⟨Q, hQ, hQ_sub⟩ ↦
      hQ.of_isClosed_subset isClosed_closure (hQ_sub r hr_nn hy_lt)
  exact hy_gt.not_ge <| ofReal_le_continuousIntensityENNReal hr_nn
    ⟨_, (compactlyContained_of_isOpen (hA.isOpen_basin hlip hf)).mpr ⟨hcomp, hsub_bas⟩, Subset.rfl⟩

/-- Real-valued **first-contact characterization**. -/
theorem continuousIntensity_eq_boundaryContactThreshold [ProperSpace E]
    {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {A : Set E}
    (hA : IsAttractor f A)
    (hno_esc : Bornology.IsBounded (basin f A) ∨
      ∃ Q : Set E, IsCompact Q ∧ ∀ r : ℝ, 0 ≤ r →
        ENNReal.ofReal r < boundaryContactThresholdENNReal f A →
          closure (reachableSet f r A) ⊆ Q) :
    continuousIntensity f A = boundaryContactThreshold f A :=
  congrArg ENNReal.toReal
    (continuousIntensityENNReal_eq_boundaryContactThresholdENNReal hlip hf hA hno_esc)

end BoundaryContact

section EscapeToInfinityWitness

/-- Scalar vector field $f(x) = -x / (1 + |x|)$ exhibiting escape to infinity inside a global
basin. -/
def escapeInfinityField (x : ℝ) : ℝ := -x / (1 + |x|)
theorem escapeInfinityField_def (x : ℝ) : escapeInfinityField x = -x / (1 + |x|) := rfl
@[simp, grind =] theorem escapeInfinityField_zero : escapeInfinityField 0 = 0 := by
  simp [escapeInfinityField]

/-- `escapeInfinityField` is globally `1`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_escapeInfinityField : LipschitzWith 1 escapeInfinityField := by
  have hg : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → |a / (1 + a) - b / (1 + b)| ≤ |a - b| :=
    fun {a b} ha hb ↦ by
      have h1 : a / (1 + a) - b / (1 + b) = (a - b) / ((1 + a) * (1 + b)) := by
        field_simp [(by positivity : 0 < 1 + a).ne', (by positivity : 0 < 1 + b).ne']; ring
      have hpos_den : 0 < (1 + a) * (1 + b) := by positivity
      rw [h1, abs_div, abs_of_pos hpos_den]; exact div_le_self (abs_nonneg _) (by nlinarith)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq, escapeInfinityField_def,
    escapeInfinityField_def, neg_div, neg_div, neg_sub_neg, abs_sub_comm]
  have hopp : ∀ {a b : ℝ}, 0 ≤ a → b ≤ 0 → |a / (1 + |a|) - b / (1 + |b|)| ≤ a - b :=
    fun {a b} ha hb ↦ by
      have hd1 : 1 ≤ 1 + |a| := le_add_of_nonneg_right (abs_nonneg a)
      have hd2 : 1 ≤ 1 + |b| := le_add_of_nonneg_right (abs_nonneg b)
      have hsub : 0 ≤ a / (1 + |a|) - b / (1 + |b|) := sub_nonneg.mpr <|
        (div_nonpos_of_nonpos_of_nonneg hb (by linarith)).trans (div_nonneg ha (by linarith))
      rw [abs_of_nonneg hsub]
      linarith [div_le_self ha hd1, div_le_self (neg_nonneg.mpr hb) hd2,
        show (-b) / (1 + |b|) = -(b / (1 + |b|)) by ring]
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · simpa [abs_of_nonneg hx, abs_of_nonneg hy] using hg hx hy
  · rw [abs_of_nonneg (by linarith : 0 ≤ x - y)]; exact hopp hx hy
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg (by linarith : 0 ≤ y - x)]; exact hopp hy hx
  · have h := hg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
    rw [show (-x) / (1 + -x) = -(x / (1 + |x|)) by rw [abs_of_nonpos hx]; ring,
      show (-y) / (1 + -y) = -(y / (1 + |y|)) by rw [abs_of_nonpos hy]; ring,
      neg_sub_neg, abs_sub_comm, show -x - -y = -(x - y) by ring, abs_neg] at h
    exact h

/-- `{0}` is a global attractor of `escapeInfinityField` with full basin `Set.univ`. -/
theorem isAttractor_and_basin_escapeInfinityField :
    IsAttractor escapeInfinityField {0} ∧ basin escapeInfinityField {0} = univ := by
  have hlip := lipschitzWith_escapeInfinityField
  have hf := isForwardComplete_of_lipschitzWith hlip
  have h0_sol : ODE.IsGlobalForwardODESol escapeInfinityField univ 0 (fun _ : ℝ ↦ (0 : ℝ)) :=
    ⟨rfl, fun _ _ ↦ trivial, fun s _ ↦ by
      simpa [escapeInfinityField_zero] using (hasDerivAt_const s (0 : ℝ)).hasDerivWithinAt⟩
  have h0_flow : ∀ t ≥ 0, forwardFlow escapeInfinityField t 0 = 0 := fun t ht ↦
    (eq_forwardFlow_of_isGlobalForwardODESol hlip.locallyLipschitz h0_sol ht).symm
  have hattr : ∀ x : ℝ, Tendsto (fun t ↦ infDist (forwardFlow escapeInfinityField t x) {0})
      atTop (𝓝 0) := fun x ↦ by
    let γ : ℝ → ℝ := fun t ↦ forwardFlow escapeInfinityField t x
    have hsol := isGlobalForwardODESol_forwardFlow hf x
    have hsq_anti : AntitoneOn (fun t ↦ (γ t) ^ 2) (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) (hsol.continuousOn.pow 2) ?_ fun t ht ↦ ?_
      · rw [interior_Ici]
        exact fun t ht ↦ ((hsol.hasDerivAt ht).pow 2).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have hd : HasDerivAt (fun s ↦ (γ s) ^ 2)
            ((2 : ℕ) * γ t ^ (2 - 1) * escapeInfinityField (γ t)) t := (hsol.hasDerivAt ht).pow 2
        rw [hd.deriv]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, escapeInfinityField_def]
        rw [show 2 * γ t * (-γ t / (1 + |γ t|)) = -(2 * (γ t) ^ 2) / (1 + |γ t|) by ring]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)
    have hnorm_le : ∀ t ≥ 0, |γ t| ≤ |x| := fun t ht ↦ by
      have hle : (γ t) ^ 2 ≤ (γ 0) ^ 2 := hsq_anti self_mem_Ici ht ht
      rw [show γ 0 = x from hsol.apply_zero, ← sq_abs (γ t), ← sq_abs x] at hle
      exact le_of_pow_le_pow_left₀ two_ne_zero (abs_nonneg x) hle
    let c : ℝ := 2 / (1 + |x|)
    have hc_pos : 0 < c := by positivity
    let φ : ℝ → ℝ := fun t ↦ (γ t) ^ 2 * Real.exp (c * t)
    have hφ_anti : AntitoneOn φ (Ici 0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ((hsol.continuousOn.pow 2).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn) ?_
        fun t ht ↦ ?_
      · rw [interior_Ici]; exact fun t ht ↦ (((hsol.hasDerivAt ht).pow 2).mul
          (((hasDerivAt_id t).const_mul c).exp)).differentiableAt.differentiableWithinAt
      · rw [interior_Ici] at ht
        have hd : HasDerivAt φ (((2 : ℕ) * γ t ^ (2 - 1) * escapeInfinityField (γ t)) *
            Real.exp (c * t) + γ t ^ 2 * (Real.exp (c * t) * (c * 1))) t :=
          ((hsol.hasDerivAt ht).pow 2).mul (((hasDerivAt_id t).const_mul c).exp)
        rw [hd.deriv]
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, escapeInfinityField_def, mul_one]
        have hpos₁ : 0 < 1 + |γ t| := by positivity
        have hpos₂ : 0 < 1 + |x| := by positivity
        have hcoef : -2 / (1 + |γ t|) + c ≤ 0 := by
          dsimp only [c]; rw [div_add_div _ _ hpos₁.ne' hpos₂.ne']
          exact div_nonpos_of_nonpos_of_nonneg (by linarith [hnorm_le t ht.le])
            (mul_pos hpos₁ hpos₂).le
        rw [show 2 * γ t * (-γ t / (1 + |γ t|)) * Real.exp (c * t) +
          (γ t) ^ 2 * (Real.exp (c * t) * c) =
          (γ t) ^ 2 * Real.exp (c * t) * (-2 / (1 + |γ t|) + c) by ring]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hcoef
    have hdecay : ∀ t ≥ 0, |γ t| ≤ |x| * Real.exp (-(c / 2) * t) := fun t ht ↦ by
      have hle : φ t ≤ φ 0 := hφ_anti self_mem_Ici ht ht
      dsimp only [φ] at hle
      rw [show γ 0 = x from hsol.apply_zero, mul_zero, Real.exp_zero, mul_one] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(c * t)))
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, ← sq_abs (γ t),
        ← show (|x| * Real.exp (-(c / 2) * t)) ^ 2 = x ^ 2 * Real.exp (-(c * t)) by
          rw [mul_pow, sq_abs, ← Real.exp_nat_mul]; congr 2; push_cast; ring] at hmul
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hmul
    have htend : Tendsto (fun t ↦ |x| * Real.exp (-(c / 2) * t)) atTop (𝓝 0) :=
      ((tendsto_const_nhds (x := |x|)).mul (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (by linarith : -(c / 2) < 0)))).congr
          (fun _ ↦ rfl) |>.trans (by simp)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ infDist_nonneg) ?_ htend
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa [γ, infDist_singleton, Real.dist_eq] using hdecay t ht
  exact ⟨⟨singleton_nonempty 0, isCompact_singleton, fun t ht ↦ by simp [h0_flow t ht],
    univ, isOpen_univ, subset_univ _, fun x _ ↦ hattr x⟩,
    Set.ext fun x ↦ by simp only [mem_basin_iff, mem_univ, iff_true]; exact hattr x⟩

/-- For `escapeInfinityField`, `boundaryContactThresholdENNReal` is `⊤` while
`continuousIntensityENNReal` and `continuousIntensity` equal `1`. -/
theorem escapeInfinityField_counterexample :
    boundaryContactThresholdENNReal escapeInfinityField {0} = ⊤ ∧
      continuousIntensityENNReal escapeInfinityField {0} = 1 ∧
      continuousIntensity escapeInfinityField {0} = 1 := by
  obtain ⟨hA, hbas⟩ := isAttractor_and_basin_escapeInfinityField
  have hlip := lipschitzWith_escapeInfinityField
  have hf := isForwardComplete_of_lipschitzWith hlip
  have hbct : boundaryContactThresholdENNReal escapeInfinityField {0} = ⊤ := by
    rw [boundaryContactThresholdENNReal_def, hbas, frontier_univ]; simp
  have hge : (1 : ℝ≥0∞) ≤ continuousIntensityENNReal escapeInfinityField {0} := by
    refine le_of_forall_lt_imp_le_of_dense fun w hw ↦ ?_
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exact zero_le
    · have hw_top : w ≠ ⊤ := (hw.trans_le le_top).ne
      let r : ℝ := w.toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hw_ne hw_top
      have hr_lt : r < 1 := by
        simpa [r] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hw
      let R : ℝ := (1 + r) / (1 - r)
      have hR_pos : 0 < R := div_pos (by linarith) (by linarith)
      have hinw : ∀ x ∈ frontier (closedBall (0 : ℝ) R),
          ⟪outwardUnitNormal (closedBall (0 : ℝ) R) x, escapeInfinityField x⟫ + r ≤
            -((1 - r) / 2) := fun x hx ↦ by
        have hxs : x ∈ sphere (0 : ℝ) R := by
          rw [← frontier_closedBall (0 : ℝ) hR_pos.ne']; exact hx
        rw [outwardUnitNormal_closedBall (0 : ℝ) hR_pos hxs]
        have hx_abs : |x| = R := by simpa [Real.dist_eq] using mem_sphere.mp hxs
        have hx_sq : x ^ 2 = R ^ 2 := by rw [← sq_abs, hx_abs]
        simp only [sub_zero, RCLike.inner_apply, conj_trivial, smul_eq_mul, escapeInfinityField_def,
          hx_abs]
        have hcalc : -x / (1 + R) * (R⁻¹ * x) = -(R / (1 + R)) := by
          field_simp [hR_pos.ne', (by positivity : (0 : ℝ) < 1 + R).ne']; linarith [hx_sq]
        have hR_val : R / (1 + R) = (1 + r) / 2 := by
          dsimp only [R]; field_simp [(by linarith : 1 - r ≠ 0)]; ring
        linarith
      have htr := inward_trapping hlip.locallyLipschitz hf hA (isCompact_closedBall (0 : ℝ) R)
        (hasC1Boundary_closedBall (0 : ℝ) hR_pos)
        (by rw [interior_closedBall (0 : ℝ) hR_pos.ne']; simp [hR_pos])
        (by rw [hbas]; exact subset_univ _) hr_pos (by linarith : 0 < (1 - r) / 2) hinw
      simpa [r, ENNReal.ofReal_toReal hw_top] using htr.2.2.2
  have hle : continuousIntensityENNReal escapeInfinityField {0} ≤ 1 := by
    refine sSup_le fun _ ⟨r, _, hxr, K, hK, hsub⟩ ↦ ?_
    rw [hxr]; refine ENNReal.ofReal_le_one.mpr (le_of_not_gt fun hgt ↦ ?_)
    let c : ℝ := (1 + r) / 2
    have hc_gt : 1 < c := by dsimp only [c]; linarith
    have hc_lt : c < r := by dsimp only [c]; linarith
    obtain ⟨M, hM⟩ := hK.isCompact.isBounded.subset_closedBall (0 : ℝ)
    let T : ℝ := (max M 0 + 1) / (c - 1)
    have hT_pos : 0 < T := div_pos (by positivity) (by linarith)
    have hu_adm : (fun _ : ℝ ↦ c) ∈ admissibleControls r T :=
      mem_admissibleControls_of_ae_lt (by linarith) hc_lt aestronglyMeasurable_const
        (Eventually.of_forall fun _ ↦ by rw [Real.norm_of_nonneg (by linarith)])
    let γ := controlledTrajectory hlip hT_pos.le (integrableOn_of_mem_admissibleControls hu_adm) 0
    have hγ := isControlledTrajectoryOn_controlledTrajectory hlip hT_pos.le
      (integrableOn_of_mem_admissibleControls hu_adm) 0
    have hγT_mem : γ T ∈ K := hsub (subset_closure (mem_reachableSet_iff.mpr
      ⟨T, hT_pos.le, 0, mem_singleton 0, fun _ ↦ c, hu_adm, γ, hγ, rfl⟩))
    have heq := hγ.eq_add_intervalIntegral ⟨hT_pos.le, le_rfl⟩
    rw [zero_add] at heq
    have hint_fg : IntervalIntegrable (fun τ ↦ escapeInfinityField (γ τ) + c) volume 0 T :=
      ((hlip.continuous.comp_continuousOn hγ.continuousOn).add continuousOn_const)
        |>.intervalIntegrable_of_Icc hT_pos.le
    have hge_c : ∀ τ : ℝ, c - 1 ≤ escapeInfinityField (γ τ) + c := fun τ ↦ by
      rw [escapeInfinityField_def]
      have h2 : -1 ≤ -γ τ / (1 + |γ τ|) := by
        rw [le_div_iff₀ (by positivity)]; linarith [le_abs_self (γ τ)]
      linarith
    have hint_mono := intervalIntegral.integral_mono_on hT_pos.le intervalIntegrable_const
      hint_fg fun τ _ ↦ hge_c τ
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← heq,
      div_mul_cancel₀ _ (by linarith : c - 1 ≠ 0)] at hint_mono
    have hnorm_le : |γ T| ≤ M := by
      simpa [Real.dist_eq] using mem_closedBall.mp (hM hγT_mem)
    linarith [le_abs_self (γ T), le_max_left M 0]
  have heq : continuousIntensityENNReal escapeInfinityField {0} = 1 := le_antisymm hle hge
  exact ⟨hbct, heq, by simp [continuousIntensity_def, heq]⟩

end EscapeToInfinityWitness

/-! ## 4. Discrete First-Contact Characterization -/

section DiscreteFirstContact
variable {E : Type*} [NormedAddCommGroup E]

/-- Extended-real **discrete exit threshold** $\varepsilon_{\mathrm{exit}}(A) \in [0, \infty]$. -/
def discreteExitThresholdENNReal (F : E → E) (A : Set E) : ℝ≥0∞ :=
  sInf { x : ℝ≥0∞ | ∃ ε : ℝ, 0 < ε ∧ x = ENNReal.ofReal ε ∧
    (discreteReachableSet F ε A \ discreteBasin F A).Nonempty }
theorem discreteExitThresholdENNReal_def (F : E → E) (A : Set E) :
    discreteExitThresholdENNReal F A = sInf { x : ℝ≥0∞ | ∃ ε : ℝ, 0 < ε ∧ x = ENNReal.ofReal ε ∧
      (discreteReachableSet F ε A \ discreteBasin F A).Nonempty } := rfl

/-- Real-valued **discrete exit threshold** $\varepsilon_{\mathrm{exit}}(A)$. -/
def discreteExitThreshold (F : E → E) (A : Set E) : ℝ :=
  (discreteExitThresholdENNReal F A).toReal
theorem discreteExitThreshold_def (F : E → E) (A : Set E) :
    discreteExitThreshold F A = (discreteExitThresholdENNReal F A).toReal := rfl

/-- Nonnegativity of the real-valued discrete exit threshold. -/
theorem discreteExitThreshold_nonneg (F : E → E) (A : Set E) :
    0 ≤ discreteExitThreshold F A := ENNReal.toReal_nonneg

/-- Equivalence between nonemptiness of `discreteReachableSet F ε A \ discreteBasin F A` (`ε > 0`)
and existence of a finite `ε`-perturbed orbit from `A` exiting `discreteBasin F A`. -/
theorem discreteReachableSet_diff_discreteBasin_nonempty_iff {F : E → E} {A : Set E} {ε : ℝ}
    (hε : 0 < ε) :
    (discreteReachableSet F ε A \ discreteBasin F A).Nonempty ↔
      ∃ N : ℕ, ∃ x : ℕ → E, x 0 ∈ A ∧ (∀ k < N, ‖x (k + 1) - F (x k)‖ < ε) ∧
        x N ∉ discreteBasin F A :=
  ⟨fun ⟨_, hy_r, hy_n⟩ ↦ let ⟨N, hyN⟩ := mem_discreteReachableSet_iff.mp hy_r
    let ⟨x, hx0, hxN, hs⟩ := (mem_discreteExactReachable_iff_orbit hε).mp hyN
    ⟨N, x, hx0, hs, hxN.symm ▸ hy_n⟩,
  fun ⟨N, x, hx0, hs, hxN⟩ ↦ ⟨x N, mem_discreteReachableSet_iff.mpr
    ⟨N, (mem_discreteExactReachable_iff_orbit hε).mpr ⟨x, hx0, rfl, hs⟩⟩, hxN⟩⟩

/-- Orbit-form characterization of `discreteExitThresholdENNReal`. -/
theorem discreteExitThresholdENNReal_eq_sInf_orbit (F : E → E) (A : Set E) :
    discreteExitThresholdENNReal F A =
      sInf { w : ℝ≥0∞ | ∃ ε : ℝ, 0 < ε ∧ w = ENNReal.ofReal ε ∧
        ∃ N : ℕ, ∃ x : ℕ → E, x 0 ∈ A ∧ (∀ k < N, ‖x (k + 1) - F (x k)‖ < ε) ∧
          x N ∉ discreteBasin F A } := by
  rw [discreteExitThresholdENNReal_def]; congr 1; ext w
  exact exists_congr fun ε ↦ and_congr_right fun hε ↦ and_congr_right fun _ ↦
    discreteReachableSet_diff_discreteBasin_nonempty_iff hε

/-- Unconditional upper bound `discreteIntensityENNReal F A ≤ discreteExitThresholdENNReal F A`. -/
theorem discreteIntensityENNReal_le_discreteExitThresholdENNReal (F : E → E) (A : Set E) :
    discreteIntensityENNReal F A ≤ discreteExitThresholdENNReal F A := by
  refine sSup_le fun _ ⟨ε, _, hxε, K, hK, hsub⟩ ↦
    le_sInf fun _ ⟨ε', _, hxε', z, hz_reach, hz_not⟩ ↦ ?_
  rw [hxε, hxε']; refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt ↦ ?_)
  exact hz_not (hK.subset (hsub (subset_closure
    (discreteReachableSet_mono hlt.le Subset.rfl hz_reach))))

/-- Below `discreteExitThresholdENNReal F A`, `closure (discreteReachableSet F ε A)` stays inside
`discreteBasin F A`. -/
theorem closure_discreteReachableSet_subset_discreteBasin_of_lt {F : E → E} {A : Set E}
    (hA : IsDiscreteAttractor F A) {ε : ℝ} (hε : 0 ≤ ε)
    (hlt : ENNReal.ofReal ε < discreteExitThresholdENNReal F A) :
    closure (discreteReachableSet F ε A) ⊆ discreteBasin F A := by
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hlt
  have hy_top : y ≠ ⊤ := (hy_lt.trans_le le_top).ne
  let ε' : ℝ := y.toReal
  have hε'_gt : ε < ε' := (ENNReal.ofReal_lt_iff_lt_toReal hε hy_top).mp hy_gt
  have hε'_pos : 0 < ε' := hε.trans_lt hε'_gt
  have hε'_lt : ENNReal.ofReal ε' < discreteExitThresholdENNReal F A := by
    rw [ENNReal.ofReal_toReal hy_top]; exact hy_lt
  have hreach_sub : discreteReachableSet F ε' A ⊆ discreteBasin F A := fun z hz ↦ by
    by_contra hnot; exact hε'_lt.not_ge (sInf_le ⟨ε', hε'_pos, rfl, z, hz, hnot⟩)
  intro z hz; by_cases hzA : z ∈ A
  · exact hA.subset_discreteBasin hzA
  · obtain ⟨δ, hδ, hdisjA⟩ := Metric.isOpen_iff.mp hA.isCompact.isClosed.isOpen_compl z hzA
    obtain ⟨w, hw_reach, hzw⟩ := Metric.mem_closure_iff.mp hz (min δ (ε' - ε))
      (lt_min hδ (sub_pos.mpr hε'_gt))
    obtain ⟨N, hwN⟩ := mem_discreteReachableSet_iff.mp hw_reach
    cases N with
    | zero =>
      exact absurd hwN (hdisjA (by rw [mem_ball, dist_comm]; exact hzw.trans_le (min_le_left _ _)))
    | succ m =>
      refine hreach_sub (mem_discreteReachableSet_iff.mpr ⟨m + 1, ?_⟩)
      rw [discreteExactReachable_succ_of_pos F hε'_pos]
      rcases hε.eq_or_lt with rfl | hε_pos
      · rw [discreteExactReachable_succ_zero] at hwN; obtain ⟨x, hx, rfl⟩ := hwN
        exact mem_iUnion₂.mpr ⟨x, discreteExactReachable_mono hε'_pos.le Subset.rfl m hx, by
          simpa using hzw.trans_le (min_le_right _ _)⟩
      · rw [discreteExactReachable_succ_of_pos F hε_pos] at hwN
        obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.mp hwN
        refine mem_iUnion₂.mpr ⟨x, discreteExactReachable_mono hε'_gt.le Subset.rfl m hx, ?_⟩
        rw [mem_ball] at hwx ⊢; linarith [dist_triangle z w (F x), hzw.trans_le (min_le_right _ _)]

/-- **Discrete first-contact characterization**. -/
theorem discreteIntensityENNReal_eq_discreteExitThresholdENNReal {F : E → E} {A : Set E}
    (hF : Continuous F) (hA : IsDiscreteAttractor F A)
    (hQ : ∃ Q : Set E, IsCompact Q ∧ ∀ ε : ℝ, 0 ≤ ε →
      ENNReal.ofReal ε < discreteExitThresholdENNReal F A →
        closure (discreteReachableSet F ε A) ⊆ Q) :
    discreteIntensityENNReal F A = discreteExitThresholdENNReal F A ∧
      ∀ ε : ℝ, 0 ≤ ε → ENNReal.ofReal ε < discreteExitThresholdENNReal F A →
        closure (discreteReachableSet F ε A) ⊆ discreteBasin F A := by
  have hsub_fn := fun ε (hε : 0 ≤ ε) hlt ↦
    closure_discreteReachableSet_subset_discreteBasin_of_lt hA hε hlt
  refine ⟨le_antisymm (discreteIntensityENNReal_le_discreteExitThresholdENNReal F A) ?_, hsub_fn⟩
  obtain ⟨Q, hQ_comp, hQ_sub⟩ := hQ
  by_contra! hlt
  obtain ⟨y, hy_gt, hy_lt⟩ := exists_between hlt
  have hy_top : y ≠ ⊤ := (hy_lt.trans_le le_top).ne
  let ε : ℝ := y.toReal
  have hε_nn : 0 ≤ ε := ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal hy_top] at hy_gt hy_lt
  have hsub_bas := hsub_fn ε hε_nn hy_lt
  exact hy_gt.not_ge <| ofReal_le_discreteIntensityENNReal hε_nn
    ⟨_, (compactlyContained_of_isOpen (hA.isOpen_discreteBasin hF)).mpr
      ⟨hQ_comp.of_isClosed_subset isClosed_closure (hQ_sub ε hε_nn hy_lt), hsub_bas⟩, Subset.rfl⟩

/-- Real-valued **discrete first-contact identity**. -/
theorem discreteIntensity_eq_discreteExitThreshold {F : E → E} {A : Set E}
    (hF : Continuous F) (hA : IsDiscreteAttractor F A)
    (hQ : ∃ Q : Set E, IsCompact Q ∧ ∀ ε : ℝ, 0 ≤ ε →
      ENNReal.ofReal ε < discreteExitThresholdENNReal F A →
        closure (discreteReachableSet F ε A) ⊆ Q) :
    discreteIntensity F A = discreteExitThreshold F A :=
  congrArg ENNReal.toReal (discreteIntensityENNReal_eq_discreteExitThresholdENNReal hF hA hQ).1

end DiscreteFirstContact

/-! ## 5. Covariance Under Time Rescaling -/

section TimeRescaling
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma locallyLipschitz_smul {f : E → E} (hlip : LocallyLipschitz f) (lam : ℝ) :
    LocallyLipschitz (lam • f) := fun x ↦ by
  obtain ⟨L, s, hs, hL⟩ := hlip x
  refine ⟨‖lam‖₊ * L, s, hs, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩
  simpa only [Pi.smul_apply, dist_smul₀, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
    mul_le_mul_of_nonneg_left (hL.dist_le_mul a ha b hb) (norm_nonneg lam)

private lemma isGlobalForwardODESol_smul {f : E → E} (hf : IsForwardComplete f) {lam : ℝ}
    (hlam : 0 ≤ lam) (x : E) :
    ODE.IsGlobalForwardODESol (lam • f) univ x (fun t ↦ forwardFlow f (lam * t) x) := by
  have hsol := isGlobalForwardODESol_forwardFlow hf x
  refine ⟨by simp, fun _ _ ↦ trivial, fun t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s : ℝ ↦ lam * s) (Ici 0) (Ici 0) := fun _ hs ↦ mul_nonneg hlam hs
  have hd_lin : HasDerivWithinAt (fun s : ℝ ↦ lam * s) lam (Ici 0) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul lam).hasDerivWithinAt
  simpa only [Function.comp_def, Pi.smul_apply] using
    (hsol.hasDerivWithinAt (mul_nonneg hlam ht)).scomp t hd_lin hmaps

/-- Nonnegative scalar rescaling preserves forward completeness. -/
theorem isForwardComplete_smul {f : E → E} (hf : IsForwardComplete f) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsForwardComplete (lam • f) :=
  fun x ↦ ⟨fun t ↦ forwardFlow f (lam * t) x, isGlobalForwardODESol_smul hf hlam x⟩

/-- **Time-rescaling of `forwardFlow`**: for `lam ≥ 0` and `t ≥ 0`,
`forwardFlow (lam • f) t x = forwardFlow f (lam * t) x`. -/
theorem forwardFlow_smul {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 ≤ t) (x : E) :
    forwardFlow (lam • f) t x = forwardFlow f (lam * t) x :=
  (eq_forwardFlow_of_isGlobalForwardODESol (locallyLipschitz_smul hlip lam)
    (isGlobalForwardODESol_smul hf hlam x) ht).symm

/-- **Basin invariance under positive vector-field scaling**: `basin (lam • f) A = basin f A`. -/
theorem basin_smul {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f) {lam : ℝ}
    (hlam : 0 < lam) (A : Set E) : basin (lam • f) A = basin f A := by
  ext x; simp only [mem_basin_iff]
  have heq : (fun t ↦ infDist (forwardFlow (lam • f) t x) A) =ᶠ[atTop]
      fun t ↦ infDist (forwardFlow f (lam * t) x) A := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [forwardFlow_smul hlip hf hlam.le ht x]
  rw [tendsto_congr' heq]
  exact ⟨fun h ↦ (h.comp (tendsto_id.const_mul_atTop' (inv_pos.mpr hlam))).congr fun t ↦ by
    simp [← mul_assoc, mul_inv_cancel₀ hlam.ne'],
    fun h ↦ h.comp (tendsto_id.const_mul_atTop' hlam)⟩

/-- **Attractor equivalence under positive vector-field scaling**. -/
theorem isAttractor_smul_iff {f : E → E} (hlip : LocallyLipschitz f) (hf : IsForwardComplete f)
    {lam : ℝ} (hlam : 0 < lam) {A : Set E} : IsAttractor (lam • f) A ↔ IsAttractor f A := by
  have himp : ∀ {g : E → E} {c : ℝ}, LocallyLipschitz g → IsForwardComplete g → 0 < c →
      IsAttractor g A → IsAttractor (c • g) A := fun {g c} hg_lip hg_fc hc hA ↦ by
    obtain ⟨U, hU_open, hAU, hattr⟩ := hA.exists_open_attracting
    refine ⟨hA.nonempty, hA.isCompact, fun t ht ↦ ?_, U, hU_open, hAU, fun x hx ↦ ?_⟩
    · rw [image_congr fun y _ ↦ forwardFlow_smul hg_lip hg_fc hc.le ht y,
        hA.image_eq (mul_nonneg hc.le ht)]
    · change x ∈ basin (c • g) A; rw [basin_smul hg_lip hg_fc hc A]; exact hattr x hx
  refine ⟨fun h ↦ ?_, himp hlip hf hlam⟩
  have hinv := himp (locallyLipschitz_smul hlip lam) (isForwardComplete_smul hf hlam.le)
    (inv_pos.mpr hlam) h
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hinv; exact hinv

private lemma exactReachableSet_smul_subset {f : E → E} {lam : ℝ} (hlam : 0 < lam) (r : ℝ)
    (S : Set E) {t : ℝ} (ht : 0 ≤ t) :
    exactReachableSet (lam • f) r S t ⊆ exactReachableSet f (r / lam) S (lam * t) := by
  rintro _ ⟨x₀, hx₀, u, hu, γ, hγ, rfl⟩
  let v : ℝ → E := fun s ↦ lam⁻¹ • u (s / lam)
  let η : ℝ → E := fun s ↦ γ (s / lam)
  have hmaps : MapsTo (fun s : ℝ ↦ s / lam) (Icc 0 (lam * t)) (Icc 0 t) := fun s hs ↦
    ⟨div_nonneg hs.1 hlam.le, (div_le_iff₀ hlam).mpr (by linarith [hs.2])⟩
  have hv_adm : v ∈ admissibleControls (r / lam) (lam * t) := by
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · rw [admissibleControls_of_neg hneg] at hu; exact hu.elim
    · rw [admissibleControls_zero, mem_singleton_iff] at hu; subst hu
      rw [zero_div, admissibleControls_zero, mem_singleton_iff]; ext s; simp [v]
    · obtain ⟨r', hr', hbd⟩ := exists_lt_ae_norm_le_of_mem_admissibleControls hpos hu
      have hu_pos := (mem_admissibleControls_of_pos hpos).mp hu
      have hqmp : QuasiMeasurePreserving (fun s : ℝ ↦ s / lam)
          (volume.restrict (Icc 0 (lam * t))) (volume.restrict (Icc 0 t)) := by
        have hm_div : Measurable (fun s : ℝ ↦ s / lam) := measurable_id.div_const lam
        refine ⟨hm_div.aemeasurable, Measure.AbsolutelyContinuous.mk fun B hB hB0 ↦ ?_⟩
        rw [Measure.restrict_apply hB] at hB0
        rw [Measure.map_apply hm_div hB, Measure.restrict_apply (hm_div hB)]
        have hsub : (fun s : ℝ ↦ s / lam) ⁻¹' B ∩ Icc 0 (lam * t) ⊆
            (· * lam⁻¹) ⁻¹' (B ∩ Icc 0 t) := fun s ⟨hsB, hsI⟩ ↦
          ⟨by simpa only [mem_preimage, div_eq_mul_inv] using hsB,
            by simpa only [div_eq_mul_inv] using hmaps hsI⟩
        refine measure_mono_null hsub ?_
        rw [Real.volume_preimage_mul_right (inv_ne_zero hlam.ne'), hB0, mul_zero]
      exact mem_admissibleControls_of_ae_lt (div_pos hpos hlam)
        (div_lt_div_of_pos_right hr'.2 hlam)
        ((hu_pos.1.comp_quasiMeasurePreserving hqmp).const_smul lam⁻¹)
        (by filter_upwards [hqmp.ae (p := fun τ ↦ ‖u τ‖ ≤ r') hbd] with s hs
            dsimp only [v]
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), div_eq_inv_mul r' lam]
            exact mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hlam.le))
  refine ⟨x₀, hx₀, v, hv_adm, η, ⟨mul_nonneg hlam.le ht,
    hγ.continuousOn.comp (continuous_id.div_const lam).continuousOn hmaps, fun s hs ↦ ?_⟩,
    by dsimp [η]; rw [mul_div_cancel_left₀ t hlam.ne']⟩
  have heq_int : (∫ σ in 0..s, (f (η σ) + v σ)) =
      ∫ τ in 0..(s / lam), ((lam • f) (γ τ) + u τ) := by
    have hpt : ∀ σ : ℝ, f (η σ) + v σ = lam⁻¹ • ((lam • f) (γ (σ / lam)) + u (σ / lam)) :=
      fun σ ↦ by simp [η, v, smul_add, smul_smul, inv_mul_cancel₀ hlam.ne']
    simp_rw [hpt, intervalIntegral.integral_smul]
    simpa only [zero_div] using intervalIntegral.inv_smul_integral_comp_div
      (fun τ ↦ (lam • f) (γ τ) + u τ) lam (a := 0) (b := s)
  dsimp only [η]; rw [heq_int, ← hγ.eq_add_intervalIntegral (hmaps hs)]

/-- **Exact-time reachable set scaling**: for `lam > 0` and `t ≥ 0`,
`exactReachableSet (lam • f) r S t = exactReachableSet f (r / lam) S (lam * t)`. -/
theorem exactReachableSet_smul {f : E → E} {lam : ℝ} (hlam : 0 < lam) (r : ℝ) (S : Set E)
    {t : ℝ} (ht : 0 ≤ t) :
    exactReachableSet (lam • f) r S t = exactReachableSet f (r / lam) S (lam * t) := by
  refine Subset.antisymm (exactReachableSet_smul_subset hlam r S ht) ?_
  have hinv := exactReachableSet_smul_subset (f := lam • f) (inv_pos.mpr hlam) (r / lam) S
    (mul_nonneg hlam.le ht)
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, div_inv_eq_mul, div_mul_cancel₀ _ hlam.ne',
    ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at hinv; exact hinv

/-- **Reachable set covariance under time rescaling**. -/
theorem reachableSet_smul {f : E → E} {lam : ℝ} (hlam : 0 < lam) (r : ℝ) (S : Set E) :
    reachableSet (lam • f) r S = reachableSet f (r / lam) S := by
  have hsub : ∀ {g : E → E} {c : ℝ}, 0 < c → ∀ q : ℝ,
      reachableSet (c • g) q S ⊆ reachableSet g (q / c) S := fun {g c} hc q z hz ↦
    let ⟨t, ht, hzt⟩ := mem_reachableSet_iff.mp hz
    mem_reachableSet_iff.mpr
      ⟨c * t, mul_nonneg hc.le ht, exactReachableSet_smul_subset hc q S ht hzt⟩
  refine Subset.antisymm (hsub hlam r) ?_
  have hinv := hsub (g := lam • f) (inv_pos.mpr hlam) (r / lam)
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul, div_inv_eq_mul,
    div_mul_cancel₀ _ hlam.ne'] at hinv; exact hinv

/-- **Extended-real intensity covariance under time rescaling**. -/
theorem continuousIntensityENNReal_smul {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {lam : ℝ} (hlam : 0 < lam) (A : Set E) :
    continuousIntensityENNReal (lam • f) A =
      ENNReal.ofReal lam * continuousIntensityENNReal f A := by
  have hle_gen : ∀ {g : E → E} {c : ℝ}, LocallyLipschitz g → IsForwardComplete g → 0 < c →
      continuousIntensityENNReal (c • g) A ≤
        ENNReal.ofReal c * continuousIntensityENNReal g A := fun {g c} hg_lip hg_fc hc ↦ by
    refine sSup_le fun _ ⟨r, hr, hxr, K, hK, hsub⟩ ↦ ?_
    rw [basin_smul hg_lip hg_fc hc A] at hK; rw [reachableSet_smul hc r A] at hsub
    have hadm := ofReal_le_continuousIntensityENNReal (div_nonneg hr hc.le) ⟨K, hK, hsub⟩
    rw [hxr, show r = c * (r / c) by rw [mul_div_cancel₀ _ hc.ne'], ENNReal.ofReal_mul hc.le]
    exact mul_le_mul_right hadm (ENNReal.ofReal c)
  refine le_antisymm (hle_gen hlip hf hlam) ?_
  have hinv := hle_gen (locallyLipschitz_smul hlip lam) (isForwardComplete_smul hf hlam.le)
    (inv_pos.mpr hlam)
  rw [smul_smul, inv_mul_cancel₀ hlam.ne', one_smul] at hinv
  have hmul := mul_le_mul_right hinv (ENNReal.ofReal lam)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hlam.le, mul_inv_cancel₀ hlam.ne',
    ENNReal.ofReal_one, one_mul] at hmul
  exact hmul

/-- **Real-valued intensity covariance under time rescaling**. -/
theorem continuousIntensity_smul {f : E → E} (hlip : LocallyLipschitz f)
    (hf : IsForwardComplete f) {lam : ℝ} (hlam : 0 < lam) (A : Set E) :
    continuousIntensity (lam • f) A = lam * continuousIntensity f A := by
  rw [continuousIntensity_def, continuousIntensityENNReal_smul hlip hf hlam A, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hlam.le, ← continuousIntensity_def]

end TimeRescaling

end Papers.arxiv_2608_02933
