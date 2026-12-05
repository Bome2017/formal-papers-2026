module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Boarotto, "Strong Legendre
   regularity and short-time analysis of abnormal curves", arXiv:2610.10813,
   https://arxiv.org/abs/2610.10813. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10813.Defs
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Geometry.Manifold.PartitionOfUnity.Compact

/-!
# Constant-Speed Reparametrization for Boarotto's Strong Legendre Analysis (`arXiv:2610.10813`)

Formalization of the arclength time reparametrization `\varphi`, its generalized inverse
`\varphi^{\#}`, and the constant-speed reparametrization result for
controlled curves, using standard Lean axioms.

## Main declarations

* `timeReparam`, `timeReparamInv`, `reparamControl`.
* `constant_speed_reparametrization`.
* `timeReparam_eq_id_of_const_speed`.

## Source correspondence

* `Legendre_paper.tex`: `\label{eq:timepar}`,
  `\label{lem:reparam}`.
-/

noncomputable section

namespace Papers.arxiv_2610_10813

open Filter Function MeasureTheory Set
open scoped ContDiff Interval Manifold Topology

public section

/-! ### Arclength reparametrization `φ` and generalized inverse `φ^#` -/

section TimeReparam

/-- Clamped arclength time reparametrization
`φ(τ) = (t / L(u)) * ∫₀^{proj_{[0,t]}(τ)} |u(θ)| dθ` when `0 < t` and `0 < L(u)`,
and `τ` otherwise. -/
def timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) : ℝ :=
  if h : 0 < t ∧ 0 < controlLength t u then
    (t / controlLength t u) * ∫ θ in (0 : ℝ)..(Set.projIcc 0 t h.1.le τ : ℝ), ‖u θ‖
  else τ

lemma timeReparam_def {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) (τ : ℝ) :
    timeReparam t u τ =
      if h : 0 < t ∧ 0 < controlLength t u then
        (t / controlLength t u) * ∫ θ in (0 : ℝ)..(Set.projIcc 0 t h.1.le τ : ℝ), ‖u θ‖
      else τ := by rfl

lemma timeReparam_of_not {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ¬ (0 < t ∧ 0 < controlLength t u)) (τ : ℝ) : timeReparam t u τ = τ := by
  rw [timeReparam]; split_ifs; rfl

lemma timeReparam_apply_of_mem {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    timeReparam t u τ = (t / controlLength t u) * ∫ θ in (0 : ℝ)..τ, ‖u θ‖ := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩; rw [timeReparam]; split_ifs
  rw [Set.projIcc_of_mem ht.le hτ]

@[simp]
lemma timeReparam_zero {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    timeReparam t u 0 = 0 := by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · rw [timeReparam_apply_of_mem h.1 h.2 (left_mem_Icc.mpr h.1.le),
      intervalIntegral.integral_same, mul_zero]
  · exact timeReparam_of_not h 0

lemma timeReparam_self {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    timeReparam t u t = t := by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · rw [timeReparam_apply_of_mem h.1 h.2 (right_mem_Icc.mpr h.1.le), ← controlLength_apply,
      div_mul_cancel₀ _ h.2.ne']
  · exact timeReparam_of_not h t

lemma timeReparam_of_le_zero {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) {τ : ℝ} (hτ : τ ≤ 0) :
    timeReparam t u τ = 0 := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩; rw [timeReparam]; split_ifs
  rw [Set.projIcc_of_le_left ht.le hτ, intervalIntegral.integral_same, mul_zero]

lemma timeReparam_of_ge {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) {τ : ℝ} (hτ : t ≤ τ) :
    timeReparam t u τ = t := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩; rw [timeReparam]; split_ifs
  rw [Set.projIcc_of_right_le ht.le hτ, ← controlLength_apply, div_mul_cancel₀ _ hL.ne']

private lemma intervalIntegrable_norm_of_pos_length {d : ℕ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hL : 0 < controlLength t u) :
    IntervalIntegrable (fun θ ↦ ‖u θ‖) volume 0 t :=
  intervalIntegral.intervalIntegrable_of_integral_ne_zero
    (by rw [← controlLength_apply]; exact hL.ne')

lemma monotone_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    Monotone (timeReparam t u) := by
  intro τ₁ τ₂ hτ
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · rw [timeReparam, timeReparam]; split_ifs
    have hint := intervalIntegrable_norm_of_pos_length h.2
    let p₁ : ℝ := Set.projIcc 0 t h.1.le τ₁; let p₂ : ℝ := Set.projIcc 0 t h.1.le τ₂
    have hp₁ : p₁ ∈ Icc 0 t := Subtype.coe_prop _; have hp₂ : p₂ ∈ Icc 0 t := Subtype.coe_prop _
    have hsub : ∀ {x : ℝ}, x ∈ Icc 0 t → uIcc 0 x ⊆ uIcc 0 t := fun {x} hx ↦ by
      rw [uIcc_of_le hx.1, uIcc_of_le h.1.le]; exact Icc_subset_Icc_right hx.2
    have hdiff := intervalIntegral.integral_interval_sub_left
      (hint.mono_set (hsub hp₂)) (hint.mono_set (hsub hp₁))
    have hnn : 0 ≤ ∫ θ in p₁..p₂, ‖u θ‖ :=
      intervalIntegral.integral_nonneg (Set.monotone_projIcc h.1.le hτ) fun _ _ ↦ norm_nonneg _
    exact mul_le_mul_of_nonneg_left (by linarith) (div_nonneg h.1.le h.2.le)
  · simpa [timeReparam_of_not h] using hτ

lemma monotoneOn_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    MonotoneOn (timeReparam t u) (Icc 0 t) :=
  (monotone_timeReparam t u).monotoneOn (Icc 0 t)

lemma absolutelyContinuousOnInterval_timeReparam {d : ℕ} (t : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    AbsolutelyContinuousOnInterval (timeReparam t u) 0 t := by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · have hint := intervalIntegrable_norm_of_pos_length h.2
    exact ((hint.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).const_mul
      (t / controlLength t u)).congr fun τ hτ ↦
      (timeReparam_apply_of_mem h.1 h.2 (uIcc_of_le h.1.le ▸ hτ)).symm
  · exact (contDiffOn_id.absolutelyContinuousOnInterval).congr
      fun τ _ ↦ (timeReparam_of_not h τ).symm

lemma continuousOn_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    ContinuousOn (timeReparam t u) (Icc 0 t) := by
  by_cases ht : 0 ≤ t
  · simpa [uIcc_of_le ht] using (absolutelyContinuousOnInterval_timeReparam t u).continuousOn
  · rw [Icc_eq_empty ht]; exact continuousOn_empty _

lemma continuous_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    Continuous (timeReparam t u) := by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · have hcomp : timeReparam t u =
        (fun p : Icc (0 : ℝ) t ↦ timeReparam t u p.1) ∘ Set.projIcc 0 t h.1.le := by
      ext τ; simp only [comp_apply]; rw [timeReparam]; split_ifs
      rw [timeReparam_apply_of_mem h.1 h.2 (Subtype.coe_prop _)]
    rw [hcomp]
    exact (continuousOn_iff_continuous_domRestrict.mp (continuousOn_timeReparam t u)).comp
      continuous_projIcc
  · rw [show timeReparam t u = id from funext (timeReparam_of_not h)]; exact continuous_id

lemma image_Icc_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    timeReparam t u '' Icc 0 t = Icc 0 t := by
  by_cases ht : 0 ≤ t
  · rw [(continuousOn_timeReparam t u).image_Icc_of_monotoneOn ht (monotoneOn_timeReparam t u),
      timeReparam_zero, timeReparam_self]
  · rw [Icc_eq_empty ht, image_empty]

lemma mapsTo_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    MapsTo (timeReparam t u) (Icc 0 t) (Icc 0 t) := fun _ hτ ↦
  (image_Icc_timeReparam t u) ▸ mem_image_of_mem _ hτ

lemma surjOn_timeReparam {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    SurjOn (timeReparam t u) (Icc 0 t) (Icc 0 t) := fun _ hs ↦ by rwa [image_Icc_timeReparam]

/-- Generalized inverse `φ^#(s) = inf {τ ∈ [0, t] | φ(τ) = proj_{[0, t]}(s)}` when `0 < t`
and `0 < L(u)`, and `s` otherwise. -/
def timeReparamInv {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) : ℝ :=
  if h : 0 < t ∧ 0 < controlLength t u then
    sInf {τ ∈ Icc 0 t | timeReparam t u τ = (Set.projIcc 0 t h.1.le s : ℝ)}
  else s

lemma timeReparamInv_def {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    timeReparamInv t u s =
      if h : 0 < t ∧ 0 < controlLength t u then
        sInf {τ ∈ Icc 0 t | timeReparam t u τ = (Set.projIcc 0 t h.1.le s : ℝ)}
      else s := by rfl

lemma timeReparamInv_of_not {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : ¬ (0 < t ∧ 0 < controlLength t u)) (s : ℝ) : timeReparamInv t u s = s := by
  rw [timeReparamInv]; split_ifs; rfl

private lemma timeReparamInv_fiber_mem {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) (s : ℝ) :
    timeReparamInv t u s ∈
      {τ ∈ Icc 0 t | timeReparam t u τ = (Set.projIcc 0 t ht.le s : ℝ)} := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩; rw [timeReparamInv]; split_ifs
  exact (isClosed_Icc.inter (isClosed_singleton.preimage
    (continuous_timeReparam t u))).csInf_mem (surjOn_timeReparam t u (Subtype.coe_prop _))
    ⟨0, fun _ hτ ↦ hτ.1.1⟩

lemma timeReparamInv_mem_Icc {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) (s : ℝ) :
    timeReparamInv t u s ∈ Icc 0 t := (timeReparamInv_fiber_mem ht hL s).1

lemma mapsTo_timeReparamInv {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    MapsTo (timeReparamInv t u) (Icc 0 t) (Icc 0 t) := fun s hs ↦ by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · exact timeReparamInv_mem_Icc h.1 h.2 s
  · rwa [timeReparamInv_of_not h]

lemma timeReparam_timeReparamInv {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) {s : ℝ} (hs : s ∈ Icc 0 t) :
    timeReparam t u (timeReparamInv t u s) = s := by
  simpa only [Set.projIcc_of_mem ht.le hs] using (timeReparamInv_fiber_mem ht hL s).2

lemma timeReparamInv_timeReparam_le {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) {τ : ℝ} (hτ : τ ∈ Icc 0 t) :
    timeReparamInv t u (timeReparam t u τ) ≤ τ := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩; rw [timeReparamInv]; split_ifs
  refine csInf_le ⟨0, fun _ hx ↦ hx.1.1⟩ ⟨hτ, ?_⟩
  rw [Set.projIcc_of_mem ht.le (mapsTo_timeReparam t u hτ)]

@[simp]
lemma timeReparamInv_zero {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    timeReparamInv t u 0 = 0 := by
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · refine le_antisymm ?_ (timeReparamInv_mem_Icc h.1 h.2 0).1
    simpa only [timeReparam_zero] using
      timeReparamInv_timeReparam_le h.1 h.2 (left_mem_Icc.mpr h.1.le)
  · exact timeReparamInv_of_not h 0

lemma monotone_timeReparamInv {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    Monotone (timeReparamInv t u) := by
  intro s₁ s₂ hs
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · by_contra hlt; push Not at hlt
    have hf₁ := timeReparamInv_fiber_mem h.1 h.2 s₁
    have hf₂ := timeReparamInv_fiber_mem h.1 h.2 s₂
    have hpeq : (Set.projIcc 0 t h.1.le s₂ : ℝ) = Set.projIcc 0 t h.1.le s₁ := le_antisymm
      (by rw [← hf₁.2, ← hf₂.2]; exact monotone_timeReparam t u hlt.le)
      (Set.monotone_projIcc h.1.le hs)
    exact hlt.not_ge <| by
      rw [timeReparamInv]; split_ifs
      exact csInf_le ⟨0, fun _ hτ ↦ hτ.1.1⟩ ⟨hf₂.1, hf₂.2.trans hpeq⟩
  · simpa [timeReparamInv_of_not h] using hs

lemma strictMonoOn_timeReparamInv {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    StrictMonoOn (timeReparamInv t u) (Icc 0 t) := by
  intro s₁ hs₁ s₂ hs₂ hs
  by_cases h : 0 < t ∧ 0 < controlLength t u
  · refine lt_of_le_of_ne (monotone_timeReparamInv t u hs.le) fun heq ↦ ?_
    have h1 := timeReparam_timeReparamInv h.1 h.2 hs₁
    rw [heq, timeReparam_timeReparamInv h.1 h.2 hs₂] at h1
    exact hs.ne h1.symm
  · simpa [timeReparamInv_of_not h] using hs

lemma measurable_timeReparamInv {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d)) :
    Measurable (timeReparamInv t u) := (monotone_timeReparamInv t u).measurable

end TimeReparam

/-! ### Constant-speed control `u_φ` and constant-speed reparametrization -/

section ReparamControl

/-- Constant-speed control `u_φ` on `ℝ`, built from a globally Borel-measurable representative of
`u` on `[0, t]` composed with `timeReparamInv t u`, normalized to speed `L(u) / t`. -/
def reparamControl {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) (s : ℝ) : EuclideanSpace ℝ (Fin d) :=
  if 0 < t ∧ 0 < controlLength t u then
    if ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) (timeReparamInv t u s)‖ = 0 then
      (controlLength t u / t) • e1Vec d
    else
      (controlLength t u / (t * ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
        (timeReparamInv t u s)‖)) •
        (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) (timeReparamInv t u s)
  else u s

lemma reparamControl_def {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) (s : ℝ) :
    reparamControl t u hu s =
      if 0 < t ∧ 0 < controlLength t u then
        if ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) (timeReparamInv t u s)‖ = 0 then
          (controlLength t u / t) • e1Vec d
        else
          (controlLength t u / (t * ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
            (timeReparamInv t u s)‖)) •
            (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) (timeReparamInv t u s)
      else u s := by rfl

lemma reparamControl_of_not {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 (volume.restrict (Icc 0 t)))
    (h : ¬ (0 < t ∧ 0 < controlLength t u)) (s : ℝ) :
    reparamControl t u hu s = u s := by rw [reparamControl]; split_ifs; rfl

private lemma measurableRep_ae_eq {d : ℕ} (t : ℝ) (u : ℝ → EuclideanSpace ℝ (Fin d))
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) =ᵐ[volume.restrict (Icc 0 t)] u := by
  have hind : (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) =ᵐ[volume.restrict (Icc 0 t)]
      hu.aestronglyMeasurable.mk u :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hτ ↦ Set.indicator_of_mem hτ _
  exact hind.trans hu.aestronglyMeasurable.ae_eq_mk.symm

lemma norm_reparamControl {d : ℕ} (hd : 0 < d) {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) (s : ℝ) :
    ‖reparamControl t u hu s‖ = controlLength t u / t := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩
  rw [reparamControl]; split_ifs with h0
  · rw [norm_smul, Real.norm_of_nonneg (div_nonneg hL.le ht.le), norm_e1Vec hd, mul_one]
  · have hpos : 0 < ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
        (timeReparamInv t u s)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hL.le (mul_nonneg ht.le hpos.le))]
    field_simp [ht.ne', h0]

lemma stronglyMeasurable_reparamControl {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    StronglyMeasurable (reparamControl t u hu) := by
  have h : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩
  let u₀ := (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
  rw [show reparamControl t u hu = fun s ↦
      if ‖u₀ (timeReparamInv t u s)‖ = 0 then (controlLength t u / t) • e1Vec d
      else (controlLength t u / (t * ‖u₀ (timeReparamInv t u s)‖)) • u₀ (timeReparamInv t u s)
    from funext fun s ↦ by rw [reparamControl]; split_ifs <;> rfl]
  have hcomp : Measurable (fun s ↦ u₀ (timeReparamInv t u s)) :=
    (hu.aestronglyMeasurable.stronglyMeasurable_mk.indicator
      measurableSet_Icc).measurable.comp (measurable_timeReparamInv t u)
  exact (Measurable.ite (hcomp.norm (measurableSet_singleton 0)) measurable_const
    ((measurable_const.div (measurable_const.mul hcomp.norm)).smul hcomp)).stronglyMeasurable

lemma memLp_reparamControl {d : ℕ} (hd : 0 < d) {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    MemLp (reparamControl t u hu) 2 (volume.restrict (Icc 0 t)) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  refine MemLp.of_bound (stronglyMeasurable_reparamControl ht hL hu).aestronglyMeasurable
    (controlLength t u / t) ?_
  filter_upwards with s; rw [norm_reparamControl hd ht hL hu s]

lemma controlLength_reparamControl {d : ℕ} (hd : 0 < d) {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    controlLength t (reparamControl t u hu) = controlLength t u := by
  rw [controlLength_apply, intervalIntegral.integral_of_le ht.le]
  rw [setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ norm_reparamControl hd ht hL hu s,
    setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.le, sub_zero]
  exact mul_div_cancel₀ _ ht.ne'

private lemma ae_eq_set_of_subset_null {s t : Set ℝ} (hst : s ⊆ t)
    (hnull : volume (t \ s) = 0) : s =ᵐ[volume] t := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with x hx
  exact ⟨fun h1 ↦ hst h1, fun h1 ↦ by_contra fun h2 ↦ hx ⟨h1, h2⟩⟩

private lemma eq_of_forall_contMDiff_eq
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {x y : M} (h : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → f x = f y) : x = y := by
  by_contra hxy
  obtain ⟨σ, hσ, h1, _, hsupp, _⟩ :=
    isCompact_singleton.exists_contMDiff_one_nhds_tsupport_subset I
      isClosed_singleton.isOpen_compl (Set.singleton_subset_iff.mpr hxy)
  have hx : σ x = 1 := h1.self_of_nhdsSet x rfl
  have hy : σ y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hsupp hmem rfl
  linarith [h σ hσ]

private lemma controlledCurve_const_on_zero_interval
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (hγ : IsControlledCurve X q₀ u 0 t γ)
    {a τ : ℝ} (ha0 : 0 ≤ a) (haτ : a ≤ τ) (hτt : τ ≤ t)
    (hzero : u =ᵐ[volume.restrict (Ioc a τ)] 0) : γ τ = γ a := by
  have hγprop := (isControlledCurve_iff X q₀ u 0 t γ).mp hγ
  refine eq_of_forall_contMDiff_eq (I := I) fun f hf ↦ ?_
  let G : ℝ → ℝ := fun θ ↦ mvfderiv I f (γ θ) (controlField X (u θ) (γ θ))
  have hGzero : G =ᵐ[volume.restrict (Ioc a τ)] 0 :=
    hzero.mono fun θ hθ ↦ by simp only [G, hθ, Pi.zero_apply, controlField_zero, map_zero]
  have hint_eq : ∫ θ in (0 : ℝ)..τ, G θ = ∫ θ in (0 : ℝ)..a, G θ := by
    rw [intervalIntegral.integral_of_le (ha0.trans haτ), intervalIntegral.integral_of_le ha0]
    by_cases h0a : IntegrableOn G (Ioc 0 a)
    · have hint_uni := setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        (h1.2.trans_lt h2.1).false) measurableSet_Ioc h0a
        ((integrableOn_zero (μ := volume) (s := Ioc a τ)).congr_fun_ae hGzero.symm)
      rw [Ioc_union_Ioc_eq_Ioc ha0 haτ, MeasureTheory.integral_congr_ae hGzero] at hint_uni
      simpa only [Pi.zero_apply, integral_zero, add_zero] using hint_uni
    · have hnot : ¬ IntegrableOn G (Ioc 0 τ) :=
        fun h0τ ↦ h0a (h0τ.mono_set (Ioc_subset_Ioc_right haτ))
      rw [integral_undef h0a, integral_undef hnot]
  rw [hγprop.2.2.2.2 f hf τ ⟨ha0.trans haτ, hτt⟩,
    hγprop.2.2.2.2 f hf a ⟨ha0, haτ.trans hτt⟩]
  exact congrArg (f q₀ + ·) hint_eq

private lemma measurableRep_ae_eq_Ioc {d : ℕ} {t a : ℝ} (hat : a ≤ t)
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) =ᵐ[volume.restrict (Ioc 0 a)] u :=
  ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hat))
    (measurableRep_ae_eq t u hu)

private lemma intervalIntegrable_norm_measurableRep {d : ℕ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t))) :
    IntervalIntegrable
      (fun θ ↦ ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) θ‖) volume 0 t := by
  refine (intervalIntegrable_norm_of_pos_length hL).congr_ae ?_
  rw [uIoc_of_le ht.le]
  exact (measurableRep_ae_eq_Ioc le_rfl hu).symm.mono fun _ hθ ↦ congrArg norm hθ

private lemma timeReparam_ae_hasDerivAt {d : ℕ} {t : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d)}
    (ht : 0 < t) (hL : 0 < controlLength t u) (hu : MemLp u 2 (volume.restrict (Icc 0 t)))
    {a : ℝ} (ha : a ∈ Icc 0 t) :
    ∀ᵐ τ, τ ∈ Ioo 0 a →
      HasDerivAt (timeReparam t u)
        ((t / controlLength t u) *
          ‖(Icc 0 t).indicator (hu.aestronglyMeasurable.mk u) τ‖) τ := by
  let u₀ := (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
  have hint_φ' : IntervalIntegrable (fun τ ↦ (t / controlLength t u) * ‖u₀ τ‖) volume 0 a :=
    ((intervalIntegrable_norm_measurableRep ht hL hu).const_mul (t / controlLength t u)).mono_set
      (by rw [uIcc_of_le ha.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right ha.2)
  filter_upwards [hint_φ'.ae_hasDerivAt_integral] with τ hτ hτmem
  refine (hτ (Ioo_subset_Icc_self.trans Icc_subset_uIcc hτmem) 0
    left_mem_uIcc).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hτmem] with x hx
  have hx_mem : x ∈ Icc 0 t := ⟨hx.1.le, hx.2.le.trans ha.2⟩
  rw [timeReparam_apply_of_mem ht hL hx_mem]
  have hae_x : (fun θ ↦ ‖u θ‖) =ᵐ[volume.restrict (Ι 0 x)] (fun θ ↦ ‖u₀ θ‖) := by
    rw [uIoc_of_le hx_mem.1]
    exact (measurableRep_ae_eq_Ioc hx_mem.2 hu).symm.mono fun _ hθ ↦ congrArg norm hθ
  rw [intervalIntegral.integral_congr_ae_restrict hae_x, intervalIntegral.integral_const_mul]

private lemma reparam_integral_eq_orig {d : ℕ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t)))
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (X : Fin d → (x : M) → TangentSpace I x) (γ : ℝ → M)
    (f : M → ℝ) {s : ℝ} (hs : s ∈ Icc 0 t) :
    ∫ σ in (0 : ℝ)..s,
      mvfderiv I f (γ (timeReparamInv t u σ))
        (controlField X (reparamControl t u hu σ) (γ (timeReparamInv t u σ))) =
    ∫ τ in (0 : ℝ)..(timeReparamInv t u s),
      mvfderiv I f (γ τ) (controlField X (u τ) (γ τ)) := by
  have hcond : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩
  let φ := timeReparam t u; let φ_inv := timeReparamInv t u
  let η := γ ∘ φ_inv; let u_φ := reparamControl t u hu
  let u₀ := (Icc 0 t).indicator (hu.aestronglyMeasurable.mk u)
  let φ' : ℝ → ℝ := fun τ ↦ (t / controlLength t u) * ‖u₀ τ‖
  let a := φ_inv s
  have ha : a ∈ Icc 0 t := timeReparamInv_mem_Icc ht hL s
  have hφa : φ a = s := timeReparam_timeReparamInv ht hL hs
  rcases eq_or_lt_of_le ha.1 with ha0 | ha_pos
  · have hs0 : s = 0 := by rw [← hφa, ← ha0]; exact timeReparam_zero t u
    rw [hs0, timeReparamInv_zero, intervalIntegral.integral_same, intervalIntegral.integral_same]
  · have hae_d := timeReparam_ae_hasDerivAt ht hL hu ha
    set N : Set ℝ := {τ ∈ Ioo 0 a | ¬ HasDerivAt φ (φ' τ) τ}
    have hN_null : volume N = 0 := by
      refine measure_mono_null ?_ (ae_iff.mp hae_d)
      rintro τ ⟨h1, h2⟩ h; exact h2 (h h1)
    obtain ⟨N', hNN', hN'_meas, hN'_null⟩ := exists_measurable_superset_of_null hN_null
    set D₀ : Set ℝ := Ioo 0 a \ N'
    have hD₀_sub : D₀ ⊆ Ioo 0 a := Set.sdiff_subset
    have hD₀_meas : MeasurableSet D₀ := measurableSet_Ioo.diff hN'_meas
    have hD₀_deriv : ∀ τ ∈ D₀, HasDerivAt φ (φ' τ) τ :=
      fun _ hτ ↦ by_contra fun hnot ↦ hτ.2 (hNN' ⟨hτ.1, hnot⟩)
    have hD₀_ae_Ioc : D₀ =ᵐ[volume] Ioc 0 a := by
      refine ae_eq_set_of_subset_null (hD₀_sub.trans Ioo_subset_Ioc_self)
        (measure_mono_null (fun τ ⟨h1, h2⟩ ↦ by_cases (fun h : τ ∈ N' ↦ Or.inr h) fun h ↦
          Or.inl (le_antisymm h1.2 (le_of_not_gt fun hlt ↦ h2 ⟨⟨h1.1, hlt⟩, h⟩)))
          (measure_union_null (measure_singleton a) hN'_null))
    have hφD₀_sub : φ '' D₀ ⊆ Icc 0 s := by
      rintro σ ⟨τ, hτ, rfl⟩
      have hτm : τ ∈ Icc 0 a := Ioo_subset_Icc_self (hD₀_sub hτ)
      exact ⟨(timeReparam_zero t u).symm ▸ monotone_timeReparam t u hτm.1,
        hφa ▸ monotone_timeReparam t u hτm.2⟩
    have hφD₀_meas : MeasurableSet (φ '' D₀) :=
      hD₀_meas.image_of_monotoneOn ((monotone_timeReparam t u).monotoneOn D₀)
    have hint_φ' : IntegrableOn φ' (Ioc 0 a) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha.1).mp
        (((intervalIntegrable_norm_measurableRep ht hL hu).const_mul
          (t / controlLength t u)).mono_set
          (by rw [uIcc_of_le ha.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right ha.2))
    have hvol_φD₀ : volume (φ '' D₀) = ENNReal.ofReal s := by
      rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hD₀_meas
        (fun τ hτ ↦ (hD₀_deriv τ hτ).hasDerivWithinAt) ((monotone_timeReparam t u).monotoneOn D₀),
        Measure.restrict_congr_set hD₀_ae_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint_φ'
        (Eventually.of_forall fun _ ↦ mul_nonneg (div_nonneg ht.le hL.le) (norm_nonneg _)),
        ← intervalIntegral.integral_of_le ha.1]
      have hae_a : (fun θ ↦ ‖u₀ θ‖) =ᵐ[volume.restrict (Ι 0 a)] (fun θ ↦ ‖u θ‖) := by
        rw [uIoc_of_le ha.1]
        exact (measurableRep_ae_eq_Ioc ha.2 hu).mono fun _ hθ ↦ congrArg norm hθ
      change ENNReal.ofReal (∫ τ in (0 : ℝ)..a, (t / controlLength t u) * ‖u₀ τ‖) = _
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_congr_ae_restrict hae_a,
        ← timeReparam_apply_of_mem ht hL ha]
      change ENNReal.ofReal (φ a) = _; rw [hφa]
    have hφD₀_ae_Icc : Icc 0 s =ᵐ[volume] φ '' D₀ := by
      refine (ae_eq_set_of_subset_null hφD₀_sub ?_).symm
      have hadd := measure_inter_add_sdiff₀ (μ := volume) (Icc 0 s) hφD₀_meas.nullMeasurableSet
      rw [inter_eq_right.mpr hφD₀_sub, Real.volume_Icc, sub_zero, hvol_φD₀] at hadd
      exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).mp (hadd.trans (add_zero _).symm)
    let g : ℝ → ℝ := fun σ ↦ mvfderiv I f (η σ) (controlField X (u_φ σ) (η σ))
    have hstep1 : ∫ σ in (0 : ℝ)..s, g σ = ∫ σ in φ '' D₀, g σ := by
      rw [intervalIntegral.integral_of_le hs.1, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_set hφD₀_ae_Icc
    have hstep2 : ∫ σ in φ '' D₀, g σ = ∫ τ in D₀, φ' τ • g (φ τ) :=
      integral_image_eq_integral_deriv_smul_of_monotoneOn hD₀_meas
        (fun τ hτ ↦ (hD₀_deriv τ hτ).hasDerivWithinAt)
        ((monotone_timeReparam t u).monotoneOn D₀) g
    have hstep3 : ∫ τ in D₀, φ' τ • g (φ τ) =
        ∫ τ in D₀, mvfderiv I f (γ τ) (controlField X (u₀ τ) (γ τ)) := by
      refine setIntegral_congr_fun hD₀_meas fun τ hτ ↦ ?_
      have hτ_icc : τ ∈ Icc 0 t := ⟨(hD₀_sub hτ).1.le, (hD₀_sub hτ).2.le.trans ha.2⟩
      by_cases h0 : ‖u₀ τ‖ = 0
      · have hφ'0 : φ' τ = 0 := by simp [φ', h0]
        rw [hφ'0, zero_smul, norm_eq_zero.mp h0, controlField_zero, map_zero]
      · have hφ'_pos : 0 < φ' τ :=
          mul_pos (div_pos ht hL) (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
        have hinv_eq : φ_inv (φ τ) = τ := by
          refine le_antisymm (timeReparamInv_timeReparam_le ht hL hτ_icc) ?_
          by_contra hlt; push Not at hlt
          have hconst_seg : ∀ x ∈ Icc (φ_inv (φ τ)) τ, φ x = φ τ := fun x hx ↦ by
            have h1 := monotone_timeReparam t u hx.1
            change timeReparam t u (timeReparamInv t u (timeReparam t u τ)) ≤ φ x at h1
            rw [timeReparam_timeReparamInv ht hL (mapsTo_timeReparam t u hτ_icc)] at h1
            exact le_antisymm (monotone_timeReparam t u hx.2) h1
          have hd0 : HasDerivWithinAt φ 0 (Icc (φ_inv (φ τ)) τ) τ :=
            (hasDerivWithinAt_const τ (Icc (φ_inv (φ τ)) τ) (φ τ)).congr
              hconst_seg (hconst_seg τ ⟨hlt.le, le_rfl⟩)
          have heq0 : φ' τ = 0 := UniqueDiffWithinAt.eq_deriv _
            (uniqueDiffOn_Icc hlt τ ⟨hlt.le, le_rfl⟩) (hD₀_deriv τ hτ).hasDerivWithinAt hd0
          linarith
        have huφ_eq : u_φ (φ τ) = (controlLength t u / (t * ‖u₀ τ‖)) • u₀ τ := by
          dsimp only [u_φ]; rw [reparamControl]; split_ifs with hzero
          · exact absurd (by rwa [show timeReparamInv t u (φ τ) = τ from hinv_eq] at hzero) h0
          · rw [show timeReparamInv t u (φ τ) = τ from hinv_eq]
        change φ' τ * mvfderiv I f (γ (φ_inv (φ τ))) (controlField X (u_φ (φ τ))
          (γ (φ_inv (φ τ)))) = mvfderiv I f (γ τ) (controlField X (u₀ τ) (γ τ))
        rw [hinv_eq, huφ_eq, controlField_smul, ContinuousLinearMap.map_smul, smul_eq_mul,
          ← mul_assoc, show φ' τ * (controlLength t u / (t * ‖u₀ τ‖)) = 1 by
            simp only [φ']; field_simp [ht.ne', hL.ne', h0], one_mul]
    have hstep4 : ∫ τ in D₀, mvfderiv I f (γ τ) (controlField X (u₀ τ) (γ τ)) =
        ∫ τ in (0 : ℝ)..a, mvfderiv I f (γ τ) (controlField X (u τ) (γ τ)) := by
      rw [setIntegral_congr_set hD₀_ae_Ioc, intervalIntegral.integral_of_le ha.1]
      refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      exact (measurableRep_ae_eq_Ioc ha.2 hu).mono fun τ hτ ↦
        congrArg (fun w ↦ mvfderiv I f (γ τ) (controlField X w (γ τ))) hτ
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- **Constant-speed reparametrization**. Given a controlled curve `γ` on `[0, t]` with
`0 < controlLength t u` and `0 < d`, `η := γ ∘ timeReparamInv t u` is a controlled curve driven
by `u_φ := reparamControl t u hu` with the same endpoints, satisfying
`γ τ = η (timeReparam t u τ)` for all `τ ∈ [0, t]`, `‖u_φ s‖ = controlLength t u / t` everywhere,
and `controlLength t u_φ = controlLength t u`. -/
theorem constant_speed_reparametrization
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
    {d : ℕ} (hd : 0 < d) {X : Fin d → (x : M) → TangentSpace I x} {q₀ : M}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {γ : ℝ → M}
    (ht : 0 < t) (hγ : IsControlledCurve X q₀ u 0 t γ) (hL : 0 < controlLength t u) :
    let φ := timeReparam t u
    let φ_inv := timeReparamInv t u
    let η := γ ∘ φ_inv
    let u_φ := reparamControl t u ((isControlledCurve_iff X q₀ u 0 t γ).mp hγ).2.1
    (∀ τ ∈ Icc 0 t, γ τ = η (φ τ)) ∧
      η 0 = q₀ ∧ η t = γ t ∧
      IsControlledCurve X q₀ u_φ 0 t η ∧
      (∀ s : ℝ, ‖u_φ s‖ = controlLength t u / t) ∧
      controlLength t u_φ = controlLength t u := by
  intro φ φ_inv η u_φ
  have hγprop := (isControlledCurve_iff X q₀ u 0 t γ).mp hγ
  have hu : MemLp u 2 (volume.restrict (Icc 0 t)) := hγprop.2.1
  have hint_u := intervalIntegrable_norm_of_pos_length hL
  have hconst : ∀ τ ∈ Icc 0 t, γ τ = η (φ τ) := by
    intro τ hτ
    have ha_mem := timeReparamInv_mem_Icc ht hL (φ τ)
    have ha_le := timeReparamInv_timeReparam_le ht hL hτ
    have hφa := timeReparam_timeReparamInv ht hL (mapsTo_timeReparam t u hτ)
    have hsub : ∀ {x : ℝ}, x ∈ Icc 0 t → uIcc 0 x ⊆ uIcc 0 t := fun {x} hx ↦ by
      rw [uIcc_of_le hx.1, uIcc_of_le ht.le]; exact Icc_subset_Icc_right hx.2
    have hint_zero : ∫ θ in (φ_inv (φ τ))..τ, ‖u θ‖ = 0 := by
      rw [← intervalIntegral.integral_interval_sub_left
        (hint_u.mono_set (hsub hτ)) (hint_u.mono_set (hsub ha_mem))]
      rw [timeReparam_apply_of_mem ht hL ha_mem, timeReparam_apply_of_mem ht hL hτ] at hφa
      linarith [mul_left_cancel₀ (div_pos ht hL).ne' hφa]
    have hint_aτ := hint_u.mono_set
      (by rw [uIcc_of_le ha_le, uIcc_of_le ht.le]; exact Icc_subset_Icc ha_mem.1 hτ.2)
    have hzero_norm : (fun θ ↦ ‖u θ‖) =ᵐ[volume.restrict (Ioc (φ_inv (φ τ)) τ)] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae ha_le
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hint_aτ).mp hint_zero
    exact controlledCurve_const_on_zero_interval hγ ha_mem.1 ha_le hτ.2
      (hzero_norm.mono fun θ hθ ↦ norm_eq_zero.mp hθ)
  have hη0 : η 0 = q₀ := by
    simp only [η, comp_apply, φ_inv, timeReparamInv_zero]; exact hγprop.2.2.1
  have hηt : η t = γ t := by
    simpa only [η, comp_apply, φ, timeReparam_self] using
      (hconst t (right_mem_Icc.mpr ht.le)).symm
  have hcont : ContinuousOn η (Icc 0 t) := by
    rw [continuousOn_iff_isClosed]; intro C hC
    have hpre : Icc 0 t ∩ η ⁻¹' C = φ '' (Icc 0 t ∩ γ ⁻¹' C) := by
      ext s; refine ⟨fun ⟨hs, hηs⟩ ↦ ⟨φ_inv s, ⟨timeReparamInv_mem_Icc ht hL s, hηs⟩,
        timeReparam_timeReparamInv ht hL hs⟩, ?_⟩
      rintro ⟨τ, ⟨hτ, hγτ⟩, rfl⟩
      refine ⟨mapsTo_timeReparam t u hτ, ?_⟩
      change η (φ τ) ∈ C; rwa [← hconst τ hτ]
    obtain ⟨U, hU_closed, hU_eq⟩ := continuousOn_iff_isClosed.mp hγprop.2.2.2.1 C hC
    have hclosed_dom : IsClosed (Icc 0 t ∩ γ ⁻¹' C) := by
      rw [inter_comm, hU_eq]; exact hU_closed.inter isClosed_Icc
    have hcomp_im : IsCompact (φ '' (Icc 0 t ∩ γ ⁻¹' C)) :=
      (isCompact_Icc.of_isClosed_subset hclosed_dom inter_subset_left).image_of_continuousOn
        ((continuousOn_timeReparam t u).mono inter_subset_left)
    exact ⟨Icc 0 t ∩ η ⁻¹' C, hpre ▸ hcomp_im.isClosed, by ext x; simp [and_comm]⟩
  have hctrl : IsControlledCurve X q₀ u_φ 0 t η := by
    rw [isControlledCurve_iff]
    refine ⟨ht.le, memLp_reparamControl hd ht hL hu, hη0, hcont, fun f hf s hs ↦ ?_⟩
    have hγa := hγprop.2.2.2.2 f hf (φ_inv s) (timeReparamInv_mem_Icc ht hL s)
    change f (γ (φ_inv s)) = f q₀ + ∫ σ in (0 : ℝ)..s,
      mvfderiv I f (γ (φ_inv σ)) (controlField X (u_φ σ) (γ (φ_inv σ)))
    rw [reparam_integral_eq_orig ht hL hu X γ f hs]; exact hγa
  exact ⟨hconst, hη0, hηt, hctrl, norm_reparamControl hd ht hL hu,
    controlLength_reparamControl hd ht hL hu⟩

end ReparamControl

/-! ### Constant-speed uniqueness helper -/

section ConstSpeedUniqueness

lemma norm_ae_eq_controlLength_div_of_const_speed {d : ℕ} {t c_spd : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 < t)
    (hc : ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u τ‖ = c_spd) :
    c_spd = controlLength t u / t := by
  rw [controlLength_apply, intervalIntegral.integral_of_le ht.le, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_ae measurableSet_Icc ((ae_restrict_iff' measurableSet_Icc).mp hc),
    setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le ht.le, sub_zero,
    mul_div_cancel_left₀ _ ht.ne']

/-- If `u` has constant speed a.e. on `[0, t]` with `0 < t` and `0 < controlLength t u`, then
`timeReparam t u` and `timeReparamInv t u` equal `id` on `[0, t]`, and
`reparamControl t u hu = u` a.e. on `[0, t]`. -/
theorem timeReparam_eq_id_of_const_speed {d : ℕ} {t : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d)} (ht : 0 < t) (hL : 0 < controlLength t u)
    (hu : MemLp u 2 (volume.restrict (Icc 0 t)))
    (hc : ∃ c_spd : ℝ, ∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u τ‖ = c_spd) :
    (∀ᵐ τ ∂volume.restrict (Icc 0 t), ‖u τ‖ = controlLength t u / t) ∧
      (∀ τ ∈ Icc 0 t, timeReparam t u τ = τ) ∧
      (∀ s ∈ Icc 0 t, timeReparamInv t u s = s) ∧
      reparamControl t u hu =ᵐ[volume.restrict (Icc 0 t)] u := by
  have hcond : 0 < t ∧ 0 < controlLength t u := ⟨ht, hL⟩
  obtain ⟨c_spd, hc_ae⟩ := hc
  rw [norm_ae_eq_controlLength_div_of_const_speed ht hc_ae] at hc_ae
  have hφ_id : ∀ τ ∈ Icc 0 t, timeReparam t u τ = τ := by
    intro τ hτ
    rw [timeReparam_apply_of_mem ht hL hτ, intervalIntegral.integral_of_le hτ.1,
      ← integral_Icc_eq_integral_Ioc]
    have hae_τ := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hτ.2) hc_ae
    rw [setIntegral_congr_ae measurableSet_Icc ((ae_restrict_iff' measurableSet_Icc).mp hae_τ),
      setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hτ.1, sub_zero]
    field_simp [ht.ne', hL.ne']
  have hinv_id : ∀ s ∈ Icc 0 t, timeReparamInv t u s = s := by
    intro s hs
    have hset : {τ ∈ Icc 0 t | timeReparam t u τ = (Set.projIcc 0 t ht.le s : ℝ)} = {s} := by
      ext τ; simp only [mem_sep_iff, mem_singleton_iff, Set.projIcc_of_mem ht.le hs]
      exact ⟨fun ⟨hτ, hφτ⟩ ↦ by rwa [hφ_id τ hτ] at hφτ,
        fun h ↦ by rw [h]; exact ⟨hs, hφ_id s hs⟩⟩
    rw [timeReparamInv]; split_ifs; rw [hset, csInf_singleton]
  have huφ_ae : reparamControl t u hu =ᵐ[volume.restrict (Icc 0 t)] u := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hc_ae,
      measurableRep_ae_eq t u hu] with s hs hnorm hu₀_eq
    rw [reparamControl]; split_ifs with h0
    · rw [hinv_id s hs, hu₀_eq, hnorm] at h0; exact absurd h0 (div_pos hL ht).ne'
    · rw [hinv_id s hs, hu₀_eq, hnorm, show controlLength t u / (t * (controlLength t u / t)) = 1
        by field_simp [ht.ne', hL.ne'], one_smul]
  exact ⟨hc_ae, hφ_id, hinv_id, huφ_ae⟩

end ConstSpeedUniqueness

end

end Papers.arxiv_2610_10813
