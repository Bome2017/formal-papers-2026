module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Ichida, "Minimal speed of unbounded
   traveling wave solutions for a 1D reaction-diffusion equation and their relationship with the
   dynamics at infinity", arXiv:2605.07198v1, https://arxiv.org/abs/2605.07198v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_07198/README.md.
-/

public import Papers.arxiv_2605_07198.PlanarODE
public import Papers.arxiv_2605_07198.PoincareChartU1

import PaperLib.Analysis.ODE.DampedOscillation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Push
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2605_07198.EnergyConvergence

/-!
# Positive Unbounded Traveling Waves and Minimal Speed (`arXiv:2605.07198v1`)

Formalizes Definition `\label{def:UBTW1}`, Theorem `\label{thm:UBTW1}` and its proof in
Subsection `\label{sub:UBTW-pro1}`, and the global non-existence of nontrivial bounded traveling
waves from Yu Ichida's preprint `arXiv:2605.07198v1` under standard Lean
axioms.

## Main declarations

* `IsPositiveUnboundedTravelingWave`, `minimalSpeed`: monotone decreasing positive profile
  solutions connecting `∞` at `-∞` to `0` at `+∞` and the minimal speed `c_* = 2 / √s`.
* `not_exists_pos_isProfileSolution_of_lt_minimalSpeed`, `no_nontrivial_bounded_traveling_wave`,
  `no_positive_unbounded_waves_of_lt_minimalSpeed`: underdamped oscillation and bounded vanishing.
* `positiveFastWedge`, `positiveSlowWedge`, `isPositiveUnboundedTravelingWave_boundaryOrbit`,
  `boundaryOrbit_not_translate`, `isPositiveUnboundedTravelingWave_slope_mem`: invariant cones,
  continuum of `E_1`-type (and `E_3` at `c = c_*`) waves, and Riccati slope exhaustiveness.
* `exists_unique_mod_translate_type2_of_gt_minimalSpeed`, `minimal_speed_positive_unbounded_waves`:
  uniqueness modulo translation of the `E_2 → E_0` wave for `c > c_*` and `\label{thm:UBTW1}`.

## Source correspondence

Corresponds to `arXiv-ichidayu.tex`, Definition `\label{def:UBTW1}`,
Theorem `\label{thm:UBTW1}`, Subsection 4.1, and `\label{sec:UBTW-di}`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2605_07198

private lemma hasDerivAt_fst_of {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun x ↦ (f x).1) v.1 t :=
  (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := f t)).comp_hasDerivAt t h

private lemma hasDerivAt_snd_of {f : ℝ → ℝ × ℝ} {v : ℝ × ℝ} {t : ℝ} (h : HasDerivAt f v t) :
    HasDerivAt (fun x ↦ (f x).2) v.2 t :=
  (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := f t)).comp_hasDerivAt t h

private lemma shifted_deriv_at_zero {φ φ' : ℝ → ℝ} (hφ : ∀ x, HasDerivAt φ (φ' x) x) (τ : ℝ) :
    deriv (fun ξ ↦ φ (ξ + τ)) 0 = φ' τ := by
  have h0 : HasDerivAt φ (φ' τ) (0 + τ) := by simpa only [zero_add] using hφ τ
  simpa [Function.comp_def] using (h0.scomp 0 ((hasDerivAt_id 0).add_const τ)).deriv

private lemma barrier_lt_right_of_le {w w' : ℝ → ℝ} {r a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn w (Icc a b)) (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (ha : w a ≤ r) (hbar : ∀ t ∈ Icc a b, w t = r → w' t < 0) : ∀ t ∈ Ioc a b, w t < r := by
  intro t ht; by_contra hnot; rw [not_lt] at hnot
  obtain ⟨c, hc_mem, hc_lt⟩ : ∃ c ∈ Ico a t, w c < r := by
    rcases eq_or_lt_of_le ha with rfl | hlt
    · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
        ((hasDerivAt_iff_tendsto_slope.mp (hw a (left_mem_Icc.mpr hab))).eventually
          (Iio_mem_nhds (hbar a (left_mem_Icc.mpr hab) rfl))))
      let c := min ((a + t) / 2) (a + δ / 2)
      have hc_gt : a < c := lt_min (by linarith [ht.1]) (by linarith)
      have hsl := hball (show dist c a < δ by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc_gt)]
        linarith [min_le_right ((a + t) / 2) (a + δ / 2)])
        hc_gt.ne'
      rw [slope_def_field] at hsl
      have hnum := ((div_neg_iff.mp hsl).resolve_left fun h ↦ h.2.not_gt (sub_pos.mpr hc_gt)).1
      exact ⟨c, ⟨hc_gt.le, (min_le_left _ _).trans_lt (by linarith [ht.1])⟩, by linarith⟩
    · exact ⟨a, ⟨le_rfl, ht.1⟩, hlt⟩
  have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc hc_mem.1 ht.2
  obtain ⟨m, hm_mem, hm_least⟩ := (isCompact_Icc.of_isClosed_subset
    ((hcont.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    inter_subset_left).exists_isLeast ⟨t, ⟨hc_mem.2.le, le_rfl⟩, hnot⟩
  have hm_gt : c < m := lt_of_le_of_ne hm_mem.1.1 fun heq ↦ hc_lt.not_ge (heq ▸ hm_mem.2)
  have hm_eq : w m = r := le_antisymm (not_lt.mp fun hgt ↦ by
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
      ((hw m (hsub hm_mem.1)).continuousAt.tendsto.eventually (Ioi_mem_nhds hgt))
    let x := max c (m - ε / 2); have hx_lt : x < m := max_lt hm_gt (by linarith)
    exact hx_lt.not_ge (hm_least ⟨⟨le_max_left _ _, hx_lt.le.trans hm_mem.1.2⟩, (hball
      (show dist x m < ε by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
        linarith [le_max_right c (m - ε / 2)])).le⟩))
    hm_mem.2
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp (hw m (hsub hm_mem.1))).eventually
      (Iio_mem_nhds (hbar m (hsub hm_mem.1) hm_eq))))
  let x := max c (m - δ / 2); have hx_lt : x < m := max_lt hm_gt (by linarith)
  have hsl := hball (show dist x m < δ by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]; linarith [le_max_right c (m - δ / 2)])
    hx_lt.ne
  rw [slope_def_field, hm_eq] at hsl
  have hwx := ((div_neg_iff.mp hsl).resolve_right fun h ↦ h.2.not_gt (sub_neg.mpr hx_lt)).1
  exact hx_lt.not_ge
    (hm_least ⟨⟨le_max_left _ _, hx_lt.le.trans hm_mem.1.2⟩, show r ≤ w x by linarith⟩)

private lemma barrier_lt_left_of_le {w w' : ℝ → ℝ} {r a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn w (Icc a b)) (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t)
    (hb : w b ≤ r) (hbar : ∀ t ∈ Icc a b, w t = r → 0 < w' t) : ∀ t ∈ Ico a b, w t < r := by
  have h := barrier_lt_right_of_le (w := fun u ↦ w (-u)) (w' := fun u ↦ -w' (-u)) (r := r)
    (neg_le_neg hab)
    (hcont.comp continuous_neg.continuousOn fun u hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    (fun u hu ↦ ((hw (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).scomp u
      (hasDerivAt_neg u)).congr_deriv (by simp)) (by simpa using hb)
    (fun u hu heq ↦ neg_lt_zero.mpr (hbar (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩ heq))
  intro t ht; simpa using h (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-! ### 1. Positive Unbounded Traveling Waves and Minimal Speed -/

section Definitions

/-- Positive, monotonically decreasing traveling-wave profile `φ` connecting `+∞` as `ξ → -∞` to
`0` as `ξ → +∞`. -/
def IsPositiveUnboundedTravelingWave (s c : ℝ) (φ : ℝ → ℝ) : Prop :=
  IsProfileSolution s c φ ∧ (∀ ξ : ℝ, 0 < φ ξ) ∧ Antitone φ ∧
    Tendsto φ atBot atTop ∧ Tendsto φ atTop (𝓝 0)

/-- Explicit defining equation for `IsPositiveUnboundedTravelingWave`. -/
theorem isPositiveUnboundedTravelingWave_def (s c : ℝ) (φ : ℝ → ℝ) :
    IsPositiveUnboundedTravelingWave s c φ =
      (IsProfileSolution s c φ ∧ (∀ ξ : ℝ, 0 < φ ξ) ∧ Antitone φ ∧
        Tendsto φ atBot atTop ∧ Tendsto φ atTop (𝓝 0)) := (rfl)

/-- Equivalence characterization for `IsPositiveUnboundedTravelingWave`. -/
@[simp, grind =] theorem isPositiveUnboundedTravelingWave_iff {s c : ℝ} {φ : ℝ → ℝ} :
    IsPositiveUnboundedTravelingWave s c φ ↔
      IsProfileSolution s c φ ∧ (∀ ξ : ℝ, 0 < φ ξ) ∧ Antitone φ ∧
        Tendsto φ atBot atTop ∧ Tendsto φ atTop (𝓝 0) := Iff.rfl

/-- Underlying traveling-wave profile equation for `IsPositiveUnboundedTravelingWave`. -/
theorem IsPositiveUnboundedTravelingWave.isProfileSolution {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) : IsProfileSolution s c φ := h.1

/-- Strict positivity of a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.pos {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) (ξ : ℝ) : 0 < φ ξ := h.2.1 ξ

/-- Monotone decrease of a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.antitone {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) : Antitone φ := h.2.2.1

/-- Divergence to `+∞` at `ξ → -∞` for a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.tendsto_atBot {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) : Tendsto φ atBot atTop := h.2.2.2.1

/-- Convergence to `0` at `ξ → +∞` for a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.tendsto_atTop {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) : Tendsto φ atTop (𝓝 0) := h.2.2.2.2

/-- Nonpositivity of `deriv φ` everywhere for a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.deriv_nonpos {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) (ξ : ℝ) : deriv φ ξ ≤ 0 :=
  h.antitone.deriv_nonpos

private lemma deriv_pos_left_and_neg_right_of_eq_zero {s c : ℝ} (hs : 0 ≤ s) {φ : ℝ → ℝ}
    (hφ : IsProfileSolution s c φ) {ξ₀ : ℝ} (hpos : 0 < φ ξ₀) (hd0 : deriv φ ξ₀ = 0) :
    (∃ ξ₁ < ξ₀, 0 < deriv φ ξ₁) ∧ (∃ δ > 0, ∀ ξ ∈ Ioo ξ₀ (ξ₀ + δ), deriv φ ξ < 0) := by
  have hdd : HasDerivAt (deriv φ) (-reaction s (φ ξ₀)) ξ₀ := by
    simpa [hd0] using hφ.hasDerivAt_deriv ξ₀
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    ((hasDerivAt_iff_tendsto_slope.mp hdd).eventually
      (Iio_mem_nhds (neg_lt_zero.mpr (reaction_pos hs hpos)))))
  refine ⟨⟨ξ₀ - δ / 2, by linarith, ?_⟩, ⟨δ, hδ, fun ξ hξ ↦ ?_⟩⟩
  · have hlt := hball (y := ξ₀ - δ / 2)
      (show dist (ξ₀ - δ / 2) ξ₀ < δ by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
      (by simp [hδ.ne'])
    rw [slope_def_field, hd0, sub_zero] at hlt
    exact ((div_neg_iff.mp hlt).resolve_right fun h ↦ h.2.not_gt (by linarith)).1
  · have hlt := hball (y := ξ)
      (show dist ξ ξ₀ < δ by rw [Real.dist_eq, abs_of_pos (by linarith [hξ.1])]; linarith [hξ.2])
      hξ.1.ne'
    rw [slope_def_field, hd0, sub_zero] at hlt
    exact ((div_neg_iff.mp hlt).resolve_left fun h ↦ h.2.not_gt (sub_pos.mpr hξ.1)).1

/-- Strict negativity of `deriv φ` everywhere for a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.deriv_neg {s c : ℝ} (hs : 0 ≤ s) {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) (ξ : ℝ) : deriv φ ξ < 0 := by
  refine lt_of_le_of_ne (h.deriv_nonpos ξ) fun hd0 ↦ ?_
  obtain ⟨⟨ξ₁, _, hpos⟩, _⟩ :=
    deriv_pos_left_and_neg_right_of_eq_zero hs h.isProfileSolution (h.pos ξ) hd0
  linarith [h.deriv_nonpos ξ₁]

/-- Strict monotonicity (decreasing) of a positive unbounded traveling wave. -/
theorem IsPositiveUnboundedTravelingWave.strictAnti {s c : ℝ} (hs : 0 ≤ s) {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) : StrictAnti φ :=
  strictAnti_of_deriv_neg (h.deriv_neg hs)

/-- Translation invariance of `IsPositiveUnboundedTravelingWave`. -/
theorem IsPositiveUnboundedTravelingWave.translate {s c : ℝ} {φ : ℝ → ℝ}
    (h : IsPositiveUnboundedTravelingWave s c φ) (τ : ℝ) :
    IsPositiveUnboundedTravelingWave s c (fun ξ ↦ φ (ξ + τ)) :=
  ⟨h.isProfileSolution.translate τ, fun ξ ↦ h.pos (ξ + τ),
    fun _ _ hle ↦ h.antitone (add_le_add hle le_rfl),
    h.tendsto_atBot.comp (Filter.tendsto_atBot_atBot.mpr fun b ↦ ⟨b - τ, fun _ hξ ↦ by linarith⟩),
    h.tendsto_atTop.comp (tendsto_atTop_add_const_right atTop τ tendsto_id)⟩

/-- Minimal speed `c_* = 2 / √s` for positive unbounded traveling waves. -/
noncomputable def minimalSpeed (s : ℝ) : ℝ := criticalSpeed s

/-- Explicit formula `minimalSpeed s = 2 / √s`. -/
theorem minimalSpeed_def (s : ℝ) : minimalSpeed s = 2 / Real.sqrt s := criticalSpeed_def s

/-- Exact definitional identification `minimalSpeed s = criticalSpeed s`. -/
theorem minimalSpeed_eq_criticalSpeed (s : ℝ) : minimalSpeed s = criticalSpeed s := (rfl)

/-- Positivity `0 < minimalSpeed s` for `0 < s`. -/
theorem minimalSpeed_pos {s : ℝ} (hs : 0 < s) : 0 < minimalSpeed s := criticalSpeed_pos hs

end Definitions

/-! ### 2. Non-Existence in the Subcritical Regime and Absence of Bounded Waves -/

section SubcriticalAndBounded

/-- Every everywhere-positive `IsProfileSolution` for `c > 0`, `s > 0` is automatically a
positive unbounded traveling wave (`Antitone`, `StrictAnti`, `→ ∞` at `-∞`, `→ 0` at `+∞`). -/
theorem isPositiveUnboundedTravelingWave_of_isProfileSolution_pos {c s : ℝ} (hc : 0 < c)
    (hs : 0 < s) {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) (hpos : ∀ ξ : ℝ, 0 < φ ξ) :
    IsPositiveUnboundedTravelingWave s c φ := by
  have hderiv_nonpos : ∀ ξ : ℝ, deriv φ ξ ≤ 0 := fun ξ₀ ↦ by
    by_contra hnot; rw [not_le] at hnot
    obtain ⟨ξ₁, hξ₁_lt, hξ₁_le⟩ : ∃ ξ₁ < ξ₀, deriv φ ξ₁ ≤ 0 := by
      by_contra hall; push Not at hall
      have hmono : MonotoneOn φ (Iic ξ₀) :=
        monotoneOn_of_deriv_nonneg (convex_Iic ξ₀) hφ.contDiff.continuous.continuousOn
          (hφ.contDiff.differentiable (by norm_num)).differentiableOn
          fun x hx ↦ by rw [interior_Iic] at hx; exact (hall x hx).le
      obtain ⟨M₀, hM₀⟩ := (no_finite_blowup_isProfileSolution hφ).1 (min ξ₀ 0) 0
      have hbd : ∀ ξ ≤ 0, |φ ξ| ≤ max M₀ (φ ξ₀) := fun ξ hξ ↦ by
        rw [abs_of_pos (hpos ξ)]
        rcases le_total ξ (min ξ₀ 0) with hle | hge
        · exact le_max_of_le_right
            (hmono (hle.trans (min_le_left _ _)) le_rfl (hle.trans (min_le_left _ _)))
        · exact le_max_of_le_left ((le_abs_self _).trans (hM₀ ξ ⟨hge, hξ⟩))
      exact (hpos 0).ne' (bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨_, hbd⟩ 0)
    have hcont_d : Continuous (deriv φ) := hφ.contDiff.continuous_deriv (by norm_num)
    obtain ⟨ξ₂, hξ₂_mem, hξ₂_max⟩ :=
      (isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter (isClosed_Iic.preimage hcont_d))
        inter_subset_left).exists_isGreatest ⟨ξ₁, ⟨le_rfl, hξ₁_lt.le⟩, hξ₁_le⟩
    have hξ₂_lt : ξ₂ < ξ₀ := lt_of_le_of_ne hξ₂_mem.1.2 fun heq ↦ by
      have : ξ₀ ∈ Icc ξ₁ ξ₀ ∩ (deriv φ) ⁻¹' Iic 0 := heq ▸ hξ₂_mem
      linarith [show deriv φ ξ₀ ≤ 0 from this.2]
    have hdξ₂ : deriv φ ξ₂ = 0 := le_antisymm hξ₂_mem.2 (not_lt.mp fun hlt ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (hcont_d.continuousAt.tendsto.eventually (Iio_mem_nhds hlt))
      let ξ' := min (ξ₂ + ε / 2) ξ₀; have hξ'_gt : ξ₂ < ξ' := lt_min (by linarith) hξ₂_lt
      exact hξ'_gt.not_ge (hξ₂_max ⟨⟨hξ₂_mem.1.1.trans hξ'_gt.le, min_le_right _ _⟩,
        (hball (y := ξ') (show dist ξ' ξ₂ < ε by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ'_gt)]
          linarith [min_le_left (ξ₂ + ε / 2) ξ₀])).le⟩))
    obtain ⟨_, ⟨δ, hδ, hneg⟩⟩ :=
      deriv_pos_left_and_neg_right_of_eq_zero hs.le hφ (hpos ξ₂) hdξ₂
    let ξ' := ξ₂ + min (δ / 2) ((ξ₀ - ξ₂) / 2)
    have hξ'_mem : ξ' ∈ Ioo ξ₂ (ξ₂ + δ) :=
      ⟨by dsimp [ξ']; linarith [lt_min (by positivity : 0 < δ / 2)
            (by linarith : 0 < (ξ₀ - ξ₂) / 2)],
       by dsimp [ξ']; linarith [min_le_left (δ / 2) ((ξ₀ - ξ₂) / 2)]⟩
    have hξ'_pos : 0 < deriv φ ξ' := by
      by_contra hle; rw [not_lt] at hle
      exact hξ'_mem.1.not_ge (hξ₂_max ⟨⟨by linarith [hξ₂_mem.1.1, hξ'_mem.1],
        by dsimp [ξ']; linarith [min_le_right (δ / 2) ((ξ₀ - ξ₂) / 2)]⟩, hle⟩)
    exact absurd (hneg ξ' hξ'_mem) hξ'_pos.not_gt
  have hanti : Antitone φ :=
    antitone_of_deriv_nonpos (hφ.contDiff.differentiable (by norm_num)) hderiv_nonpos
  refine ⟨hφ, hpos, hanti, tendsto_atBot_atTop.mpr fun M ↦ ?_,
    (isProfileSolution_tendsto_zero_atTop hc hs hφ).1⟩
  obtain ⟨ξ₀, hξ₀, hgt⟩ :=
    unbounded_atBot_of_isProfileSolution_ne_zero hc hs hφ ⟨0, (hpos 0).ne'⟩ M
  rw [abs_of_pos (hpos ξ₀)] at hgt; exact ⟨ξ₀, fun ξ hξ ↦ hgt.le.trans (hanti hξ)⟩

/-- In the underdamped regime `0 < c < minimalSpeed s`, no everywhere-positive global `C²`
profile solution exists. -/
theorem not_exists_pos_isProfileSolution_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) :
    ¬ ∃ φ : ℝ → ℝ, IsProfileSolution s c φ ∧ ∀ ξ : ℝ, 0 < φ ξ := by
  rintro ⟨φ, hφ, hpos⟩
  have hwave := isPositiveUnboundedTravelingWave_of_isProfileSolution_pos hc hs hφ hpos
  have hc_lt : c < criticalSpeed s := by rwa [← minimalSpeed_eq_criticalSpeed]
  have hsq_lt : c ^ 2 < 4 * (1 / s) := by
    rw [← criticalSpeed_sq hs]; exact sq_lt_sq' (by linarith [criticalSpeed_pos hs]) hc_lt
  let m : ℝ := (c ^ 2 / 4 + 1 / s) / 2
  have hm_gt : c ^ 2 < 4 * m := by dsimp [m]; linarith
  have hm_lt : m < 1 / s := by dsimp [m]; linarith
  obtain ⟨ξ₀, hξ₀⟩ := eventually_atBot.mp
    (((tendsto_reaction_div_atTop hs).comp hwave.tendsto_atBot).eventually (Ioi_mem_nhds hm_lt))
  let L : ℝ := Real.pi / (Real.sqrt (4 * m - c ^ 2) / 2)
  obtain ⟨t, _, ht0⟩ := ODE.exists_zero_of_underdamped_dampedSecondOrder_deriv (c := c) (m := m)
    (a := ξ₀ - (L + 1)) (b := ξ₀) (q := fun ξ ↦ reaction s (φ ξ) / φ ξ) (u := φ) hm_gt
    (by dsimp [L]; linarith) (fun t ht ↦ (hξ₀ t ht.2).le)
    (fun t _ ↦ (hφ.hasDerivAt t).hasDerivWithinAt)
    (fun t _ ↦ (hφ.contDiff.differentiable_deriv_two t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ by rw [div_mul_cancel₀ _ (hpos t).ne']; linarith [hφ.eq t])
  exact (hpos t).ne' ht0

/-- In the underdamped regime `0 < c < minimalSpeed s`, there are no positive unbounded traveling
wave solutions. -/
theorem no_positive_unbounded_waves_of_lt_minimalSpeed {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hlt : c < minimalSpeed s) : ¬ ∃ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ :=
  fun ⟨φ, hφ⟩ ↦ not_exists_pos_isProfileSolution_of_lt_minimalSpeed hc hs hlt
    ⟨φ, hφ.isProfileSolution, hφ.pos⟩

/-- For `c > 0` and `s > 0`, any globally bounded traveling-wave profile is identically zero. -/
theorem no_nontrivial_bounded_traveling_wave {c s : ℝ} (hc : 0 < c) (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsProfileSolution s c φ) (hbd : ∃ M : ℝ, ∀ ξ : ℝ, |φ ξ| ≤ M) :
    ∀ ξ : ℝ, φ ξ = 0 :=
  let ⟨M, hM⟩ := hbd; bounded_atBot_eq_zero_of_isProfileSolution hc hs hφ ⟨M, fun ξ _ ↦ hM ξ⟩

end SubcriticalAndBounded

/-! ### 3. Invariant Wedges, Connecting Boundary Orbits, and Riccati Slope Classification -/

section WedgesAndRiccati

/-- Fast-decay invariant cone `{ (φ, ψ) | 0 < φ ∧ ψ < M_+ φ }` in the fourth quadrant. -/
def positiveFastWedge (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.2 < asympSlopePlus c s * p.1}

/-- Explicit defining formula for `positiveFastWedge`. -/
theorem positiveFastWedge_def (c s : ℝ) :
    positiveFastWedge c s = {p | 0 < p.1 ∧ p.2 < asympSlopePlus c s * p.1} := (rfl)

/-- Membership equivalence for `positiveFastWedge`. -/
@[simp, grind =] theorem mem_positiveFastWedge_iff {c s : ℝ} {p : ℝ × ℝ} :
    p ∈ positiveFastWedge c s ↔ 0 < p.1 ∧ p.2 < asympSlopePlus c s * p.1 := Iff.rfl

/-- Slow-decay invariant wedge `{ (φ, ψ) | 0 < φ ∧ M_+ φ < ψ ∧ ψ < 0 }` in the fourth quadrant. -/
def positiveSlowWedge (c s : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ asympSlopePlus c s * p.1 < p.2 ∧ p.2 < 0}

/-- Explicit defining formula for `positiveSlowWedge`. -/
theorem positiveSlowWedge_def (c s : ℝ) :
    positiveSlowWedge c s = {p | 0 < p.1 ∧ asympSlopePlus c s * p.1 < p.2 ∧ p.2 < 0} := (rfl)

/-- Membership equivalence for `positiveSlowWedge`. -/
@[simp, grind =] theorem mem_positiveSlowWedge_iff {c s : ℝ} {p : ℝ × ℝ} :
    p ∈ positiveSlowWedge c s ↔ 0 < p.1 ∧ asympSlopePlus c s * p.1 < p.2 ∧ p.2 < 0 := Iff.rfl

private lemma asympSlopePlus_char_eq {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c) :
    asympSlopePlus c s ^ 2 + c * asympSlopePlus c s + 1 / s = 0 := by
  have hq := asympSlopePlus_sq_eq hs hc; field_simp [hs.ne']; linear_combination hq

private lemma hasDerivAt_cone_exp {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    (p₀ : ℝ × ℝ) (ξ : ℝ) :
    let γ := planarSol c s hs p₀; let M := asympSlopePlus c s
    HasDerivAt (fun t ↦ Real.exp ((c + M) * t) * ((γ t).2 - M * (γ t).1))
      (Real.exp ((c + M) * ξ) * ((γ ξ).1 / (s * (1 + s * (γ ξ).1 ^ 2)))) ξ := by
  intro γ M
  have hexp : HasDerivAt (fun t ↦ Real.exp ((c + M) * t)) ((c + M) * Real.exp ((c + M) * ξ)) ξ :=
    (((hasDerivAt_id' ξ).const_mul (c + M)).exp).congr_deriv (by ring)
  have hdiff : HasDerivAt (fun t ↦ (γ t).2 - M * (γ t).1)
      ((-c * (γ ξ).2 - reaction s (γ ξ).1) - M * (γ ξ).2) ξ :=
    (hasDerivAt_planarSol_snd c hs p₀ ξ).sub ((hasDerivAt_planarSol_fst c hs p₀ ξ).const_mul M)
  refine (hexp.mul hdiff).congr_deriv ?_
  linear_combination Real.exp ((c + M) * ξ) * reaction_sub_div hs (γ ξ).1 -
    Real.exp ((c + M) * ξ) * (γ ξ).1 * asympSlopePlus_char_eq hs hc

private lemma planarSol_forward_in_slowWedge_of_le {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {p₀ : ℝ × ℝ} (h1 : 0 < p₀.1)
    (h2 : asympSlopePlus c s * p₀.1 ≤ p₀.2) (h3 : p₀.2 < 0) :
    (∀ ξ ≥ 0, 0 < (planarSol c s hs p₀ ξ).1 ∧
      asympSlopePlus c s * (planarSol c s hs p₀ ξ).1 ≤ (planarSol c s hs p₀ ξ).2 ∧
      (planarSol c s hs p₀ ξ).2 < 0) ∧
    (∀ ξ > 0, planarSol c s hs p₀ ξ ∈ positiveSlowWedge c s) := by
  let γ := planarSol c s hs p₀; let M := asympSlopePlus c s
  have hbar := ODE.pos_of_overdamped_barrier_Ici (c := c) (m := 1 / s) (r := M) (t₀ := 0)
    (z := fun t ↦ (γ t).1) (z' := fun t ↦ (γ t).2)
    (z'' := fun t ↦ -c * (γ t).2 - reaction s (γ t).1) (asympSlopePlus_char_eq hs hc)
    (fun t _ ↦ (hasDerivAt_planarSol_fst c hs p₀ t).hasDerivWithinAt)
    (fun t _ ↦ (hasDerivAt_planarSol_snd c hs p₀ t).hasDerivWithinAt)
    (by simpa [γ] using h1) (by simpa [γ] using h2) (fun t _ hp ↦ by
      have hsub := reaction_sub_div hs (γ t).1
      have h1s : 1 / s * (γ t).1 = (γ t).1 / s := by ring
      have hden : 0 < s * (1 + s * (γ t).1 ^ 2) := by positivity
      linarith [div_pos hp hden])
  have hpos_all : ∀ ξ ≥ 0, 0 < (γ ξ).1 := fun ξ hξ ↦
    lt_of_lt_of_le (mul_pos h1 (Real.exp_pos _)) (by simpa [γ] using (hbar ξ hξ).1)
  have hψ_neg : ∀ ξ ≥ 0, (γ ξ).2 < 0 := fun ξ hξ ↦ by
    rcases eq_or_lt_of_le hξ with rfl | hgt
    · simpa [γ, planarSol_zero] using h3
    · exact barrier_lt_right_of_le hξ (continuous_planarSol_apply c hs p₀).snd.continuousOn
        (fun t _ ↦ hasDerivAt_planarSol_snd c hs p₀ t) (by simpa [γ, planarSol_zero] using h3.le)
        (fun t ht heq ↦ by
          rw [show -c * (γ t).2 - reaction s (γ t).1 = -reaction s (γ t).1 by rw [heq]; ring]
          exact neg_lt_zero.mpr (reaction_pos hs.le (hpos_all t ht.1))) ξ ⟨hgt, le_rfl⟩
  have hstrict : ∀ ξ > 0, M * (γ ξ).1 < (γ ξ).2 := fun ξ hξ ↦ by
    let h : ℝ → ℝ := fun t ↦ Real.exp ((c + M) * t) * ((γ t).2 - M * (γ t).1)
    have hh_strict : StrictMonoOn h (Ici 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
      (fun t _ ↦ (hasDerivAt_cone_exp hs hc p₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_cone_exp hs hc p₀ t).hasDerivWithinAt)
      fun t ht ↦
        mul_pos (Real.exp_pos _) (div_pos (hpos_all t (interior_subset ht)) (by positivity))
    have h0_le : 0 ≤ h 0 := by
      dsimp [h]; rw [mul_zero, Real.exp_zero, one_mul]; simp only [γ, planarSol_zero]; linarith
    have hpos_h : 0 < h ξ := h0_le.trans_lt (hh_strict self_mem_Ici hξ.le hξ)
    nlinarith [Real.exp_pos ((c + M) * ξ)]
  exact ⟨fun ξ hξ ↦ ⟨hpos_all ξ hξ, (hbar ξ hξ).2, hψ_neg ξ hξ⟩,
    fun ξ hξ ↦ ⟨hpos_all ξ hξ.le, hstrict ξ hξ, hψ_neg ξ hξ.le⟩⟩

/-- Forward invariance of `positiveSlowWedge c s` and convergence to `(0, 0)` as `ξ → +∞`. -/
theorem planarSol_mem_positiveSlowWedge_of_mem {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ positiveSlowWedge c s) :
    (∀ ξ ≥ 0, planarSol c s hs p₀ ξ ∈ positiveSlowWedge c s) ∧
    Tendsto (planarSol c s hs p₀) atTop (𝓝 (0, 0)) := by
  rw [mem_positiveSlowWedge_iff] at hp₀
  have hfwd := planarSol_forward_in_slowWedge_of_le hs hc hp₀.1 hp₀.2.1.le hp₀.2.2
  refine ⟨fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim
    (fun e ↦ by subst e; simpa [planarSol_zero] using hp₀) (hfwd.2 ξ),
    tendsto_planarSol_zero_atTop ((minimalSpeed_pos hs).trans_le hc) hs p₀⟩

/-- Backward invariance of `{0 < φ ∧ ψ ≤ M_+ φ}` and `positiveFastWedge c s` on `(-∞, 0]`,
together with backward unboundedness `φ(ξ) → +∞` as `ξ → -∞`. -/
theorem planarSol_mem_positiveFastWedge_of_le {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {p₀ : ℝ × ℝ} (h1 : 0 < p₀.1) (h2 : p₀.2 ≤ asympSlopePlus c s * p₀.1) :
    (∀ ξ ≤ 0, 0 < (planarSol c s hs p₀ ξ).1 ∧
      (planarSol c s hs p₀ ξ).2 ≤ asympSlopePlus c s * (planarSol c s hs p₀ ξ).1 ∧
      (planarSol c s hs p₀ ξ).2 < 0) ∧
    (∀ ξ < 0, planarSol c s hs p₀ ξ ∈ positiveFastWedge c s) ∧
    (p₀.2 < asympSlopePlus c s * p₀.1 → ∀ ξ ≤ 0, planarSol c s hs p₀ ξ ∈ positiveFastWedge c s) ∧
    Tendsto (fun ξ ↦ (planarSol c s hs p₀ ξ).1) atBot atTop := by
  let γ := planarSol c s hs p₀; let M := asympSlopePlus c s
  let h : ℝ → ℝ := fun t ↦ Real.exp ((c + M) * t) * ((γ t).2 - M * (γ t).1)
  have hh_deriv := hasDerivAt_cone_exp hs hc p₀
  have h0_le : h 0 ≤ 0 := by
    dsimp [h]; rw [mul_zero, Real.exp_zero, one_mul]; simp only [γ, planarSol_zero]; linarith
  have hpos_all : ∀ ξ ≤ 0, 0 < (γ ξ).1 := fun ξ hξ ↦ by
    by_contra hnot; rw [not_lt] at hnot
    have hcont : Continuous fun t ↦ (γ t).1 := (continuous_planarSol_apply c hs p₀).fst
    obtain ⟨a, ha_mem, ha_max⟩ := (isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (isClosed_Iic.preimage hcont)) inter_subset_left).exists_isGreatest
      ⟨ξ, ⟨le_rfl, hξ⟩, hnot⟩
    have ha_lt : a < 0 := lt_of_le_of_ne ha_mem.1.2 fun heq ↦ by
      have : (0 : ℝ) ∈ (fun t ↦ (γ t).1) ⁻¹' Iic 0 := heq ▸ ha_mem.2
      change (planarSol c s hs p₀ 0).1 ≤ 0 at this; rw [planarSol_zero] at this; linarith
    have ha_zero : (γ a).1 = 0 := le_antisymm ha_mem.2 (not_lt.mp fun hlt ↦ by
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
        (hcont.continuousAt.tendsto.eventually (Iio_mem_nhds hlt))
      let t' := min (a + ε / 2) 0; have ht'_gt : a < t' := lt_min (by linarith) ha_lt
      exact ht'_gt.not_ge (ha_max ⟨⟨ha_mem.1.1.trans ht'_gt.le, min_le_right _ _⟩,
        (hball (show dist t' a < ε by
          rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht'_gt)]
          linarith [min_le_left (a + ε / 2) 0])).le⟩))
    have hnonneg_on : ∀ t ∈ Icc a 0, 0 ≤ (γ t).1 := fun t ht ↦
      (eq_or_lt_of_le ht.1).elim (fun e ↦ e ▸ ha_zero.ge) fun hgt ↦ not_lt.mp fun hlt ↦
        hgt.not_ge (ha_max ⟨⟨ha_mem.1.1.trans ht.1, ht.2⟩, hlt.le⟩)
    have hh_mono : MonotoneOn h (Icc a 0) := monotoneOn_of_deriv_nonneg (convex_Icc a 0)
      (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hh_deriv t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
        rw [(hh_deriv t).deriv]
        exact mul_nonneg (Real.exp_pos _).le
          (div_nonneg (hnonneg_on t (interior_subset ht)) (by positivity))
    have hφ_anti : AntitoneOn (fun t ↦ (γ t).1) (Icc a 0) := antitoneOn_of_deriv_nonpos
      (convex_Icc a 0)
      (fun t _ ↦ (hasDerivAt_planarSol_fst c hs p₀ t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hasDerivAt_planarSol_fst c hs p₀ t).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hh_le :=
          hh_mono (interior_subset ht) (right_mem_Icc.mpr ha_lt.le) (interior_subset ht).2
        have hsub_le : (γ t).2 - M * (γ t).1 ≤ 0 := by nlinarith [Real.exp_pos ((c + M) * t)]
        rw [(hasDerivAt_planarSol_fst c hs p₀ t).deriv]
        nlinarith [hnonneg_on t (interior_subset ht), asympSlopePlus_neg hs hc]
    have hle0 := hφ_anti (left_mem_Icc.mpr ha_lt.le) (right_mem_Icc.mpr ha_lt.le) ha_lt.le
    simp only [γ, planarSol_zero] at hle0; linarith
  have hh_strict : StrictMonoOn h (Iic 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0)
    (fun t _ ↦ (hh_deriv t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hh_deriv t).hasDerivWithinAt) fun t ht ↦ by
      rw [interior_Iic] at ht
      exact mul_pos (Real.exp_pos _) (div_pos (hpos_all t ht.le) (by positivity))
  have hcone_all : ∀ ξ ≤ 0, (γ ξ).2 ≤ M * (γ ξ).1 := fun ξ hξ ↦ by
    have hh_le : h ξ ≤ h 0 := hh_strict.monotoneOn hξ self_mem_Iic hξ
    nlinarith [Real.exp_pos ((c + M) * ξ)]
  have hlt_all : ∀ ξ < 0, (γ ξ).2 < M * (γ ξ).1 := fun ξ hξ ↦ by
    have hh_lt : h ξ < h 0 := hh_strict hξ.le self_mem_Iic hξ
    nlinarith [Real.exp_pos ((c + M) * ξ)]
  have hψ_neg : ∀ ξ ≤ 0, (γ ξ).2 < 0 := fun ξ hξ ↦
    (hcone_all ξ hξ).trans_lt (mul_neg_of_neg_of_pos (asympSlopePlus_neg hs hc) (hpos_all ξ hξ))
  have hlim : Tendsto (fun ξ ↦ (γ ξ).1) atBot atTop := by
    have hprof := isProfileSolution_fst_planarSol c hs p₀
    have hanti : AntitoneOn (fun ξ ↦ (γ ξ).1) (Iic 0) := antitoneOn_of_deriv_nonpos (convex_Iic 0)
      (continuous_planarSol_apply c hs p₀).fst.continuousOn
      (hprof.contDiff.differentiable (by norm_num)).differentiableOn fun ξ hξ ↦ by
        rw [interior_Iic] at hξ; rw [(hasDerivAt_planarSol_fst c hs p₀ ξ).deriv]
        exact (hψ_neg ξ hξ.le).le
    rw [tendsto_atBot_atTop]; intro K
    obtain ⟨ξ₀, hξ₀, hgt⟩ := unbounded_atBot_of_isProfileSolution_ne_zero
      ((minimalSpeed_pos hs).trans_le hc) hs hprof
      ⟨0, by simpa [γ, planarSol_zero] using h1.ne'⟩ K
    rw [abs_of_pos (hpos_all ξ₀ hξ₀)] at hgt
    exact ⟨ξ₀, fun ξ hξ ↦ hgt.le.trans (hanti (hξ.trans hξ₀) hξ₀ hξ)⟩
  exact ⟨fun ξ hξ ↦ ⟨hpos_all ξ hξ, hcone_all ξ hξ, hψ_neg ξ hξ⟩,
    fun ξ hξ ↦ ⟨hpos_all ξ hξ.le, hlt_all ξ hξ⟩,
    fun hlt0 ξ hξ ↦ ⟨hpos_all ξ hξ, (eq_or_lt_of_le hξ).elim
      (fun e ↦ by subst e; simpa [γ, planarSol_zero] using hlt0) (hlt_all ξ)⟩, hlim⟩

/-- Every initial point `(φ₀, M_+ * φ₀)` (`φ₀ > 0`) generates a positive unbounded traveling
wave when `minimalSpeed s ≤ c`. -/
theorem isPositiveUnboundedTravelingWave_boundaryOrbit {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {φ₀ : ℝ} (hφ₀ : 0 < φ₀) :
    IsPositiveUnboundedTravelingWave s c
      (fun ξ ↦ (planarSol c s hs (φ₀, asympSlopePlus c s * φ₀) ξ).1) := by
  let p₀ : ℝ × ℝ := (φ₀, asympSlopePlus c s * φ₀)
  have hfwd := planarSol_forward_in_slowWedge_of_le hs hc (p₀ := p₀) hφ₀ le_rfl
    (mul_neg_of_neg_of_pos (asympSlopePlus_neg hs hc) hφ₀)
  have hbwd := planarSol_mem_positiveFastWedge_of_le hs hc (p₀ := p₀) hφ₀ le_rfl
  exact isPositiveUnboundedTravelingWave_of_isProfileSolution_pos
    ((minimalSpeed_pos hs).trans_le hc) hs (isProfileSolution_fst_planarSol c hs p₀) fun ξ ↦
      (le_total 0 ξ).elim (fun h ↦ (hfwd.1 ξ h).1) (fun h ↦ (hbwd.1 ξ h).1)

/-- Distinct boundary initial values `φ₁ ≠ φ₂` generate non-translate positive unbounded
traveling waves because any trajectory crosses `{ψ = M_+ φ}` at most once. -/
theorem boundaryOrbit_not_translate {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {φ₁ φ₂ : ℝ} (hφ₁ : 0 < φ₁) (hne : φ₁ ≠ φ₂) (τ : ℝ) :
    ∃ ξ : ℝ, (planarSol c s hs (φ₂, asympSlopePlus c s * φ₂) ξ).1 ≠
      (planarSol c s hs (φ₁, asympSlopePlus c s * φ₁) (ξ + τ)).1 := by
  by_contra hcon; push Not at hcon
  let p₁ : ℝ × ℝ := (φ₁, asympSlopePlus c s * φ₁); let p₂ : ℝ × ℝ := (φ₂, asympSlopePlus c s * φ₂)
  have hd_eq : deriv (fun ξ ↦ (planarSol c s hs p₂ ξ).1) 0 =
      deriv (fun ξ ↦ (planarSol c s hs p₁ (ξ + τ)).1) 0 := by rw [funext hcon]
  rw [(hasDerivAt_planarSol_fst c hs p₂ 0).deriv,
    shifted_deriv_at_zero (hasDerivAt_planarSol_fst c hs p₁) τ, planarSol_zero] at hd_eq
  have hpt1 := hcon 0; rw [zero_add, planarSol_zero] at hpt1
  have hrel : (planarSol c s hs p₁ τ).2 = asympSlopePlus c s * (planarSol c s hs p₁ τ).1 := by
    rw [← Prod.ext hpt1 hd_eq]
  rcases lt_trichotomy τ 0 with hlt | rfl | hgt
  · have hbwd := (planarSol_mem_positiveFastWedge_of_le hs hc (p₀ := p₁) hφ₁ le_rfl).2.1 τ hlt
    rw [mem_positiveFastWedge_iff] at hbwd; linarith [hbwd.2]
  · rw [planarSol_zero] at hpt1; exact hne hpt1.symm
  · have hfwd := (planarSol_forward_in_slowWedge_of_le hs hc (p₀ := p₁) hφ₁ le_rfl
      (mul_neg_of_neg_of_pos (asympSlopePlus_neg hs hc) hφ₁)).2 τ hgt
    rw [mem_positiveSlowWedge_iff] at hfwd; linarith [hfwd.2.1]

/-- Riccati differential equation satisfied by `w(ξ) = deriv φ ξ / φ ξ` for any positive unbounded
traveling wave `φ` with `minimalSpeed s ≤ c`. -/
theorem hasDerivAt_div_of_isPositiveUnboundedTravelingWave {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {φ : ℝ → ℝ} (hφ : IsPositiveUnboundedTravelingWave s c φ) (ξ : ℝ) :
    HasDerivAt (fun t ↦ deriv φ t / φ t)
      (-(deriv φ ξ / φ ξ - asympSlopeMinus c s) * (deriv φ ξ / φ ξ - asympSlopePlus c s) +
        1 / (s * (1 + s * φ ξ ^ 2))) ξ := by
  have hprof := hφ.isProfileSolution; have hpos := hφ.pos ξ
  refine ((hprof.hasDerivAt_deriv ξ).div (hprof.hasDerivAt ξ) hpos.ne').congr_deriv ?_
  have hfac := u1InfEq_factor hs hc (deriv φ ξ / φ ξ)
  have hre : reaction s (φ ξ) = φ ξ / s - φ ξ / (s * (1 + s * φ ξ ^ 2)) := by
    linarith [reaction_sub_div hs (φ ξ)]
  have hden : 1 + s * φ ξ ^ 2 ≠ 0 := by positivity
  rw [hre]
  have halg : ((-c * deriv φ ξ - (φ ξ / s - φ ξ / (s * (1 + s * φ ξ ^ 2)))) * φ ξ -
      deriv φ ξ * deriv φ ξ) / φ ξ ^ 2 =
      -((-s * (deriv φ ξ / φ ξ) ^ 2 - c * s * (deriv φ ξ / φ ξ) - 1) / (-s)) +
        1 / (s * (1 + s * φ ξ ^ 2)) := by field_simp [hpos.ne', hs.ne', hden]; ring
  rw [halg, hfac]; field_simp [hs.ne']

private lemma not_all_le_of_deriv_le_neg_const {w w' : ℝ → ℝ} {T η U : ℝ} (hη : 0 < η)
    (hw : ∀ t, HasDerivAt w (w' t) t) (hbd : ∀ ξ ≤ T, w ξ ≤ U) (hder : ∀ ξ ≤ T, w' ξ ≤ -η) :
    False := by
  let ξ := T - 2 * (U - w T + 1) / η
  have hξ_lt : ξ < T := by
    have := hbd T le_rfl; dsimp [ξ]; linarith [show 0 < 2 * (U - w T + 1) / η by positivity]
  obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope w w' hξ_lt
    (continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt).continuousOn (fun t _ ↦ hw t)
  have hle := hder θ hθ.2.le; rw [hslope, div_le_iff₀ (sub_pos.mpr hξ_lt)] at hle
  have hlen : -η * (T - ξ) = -2 * (U - w T + 1) := by dsimp [ξ]; field_simp [hη.ne']; ring
  linarith [hbd ξ hξ_lt.le, hbd T le_rfl]

/-- Every positive unbounded traveling wave with `minimalSpeed s ≤ c` has a well-defined
asymptotic logarithmic derivative `deriv φ ξ / φ ξ` as `ξ → -∞` equal to either
`asympSlopeMinus c s` (`E_1`) or `asympSlopePlus c s` (`E_2`). -/
theorem isPositiveUnboundedTravelingWave_slope_mem {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s ≤ c) {φ : ℝ → ℝ} (hφ : IsPositiveUnboundedTravelingWave s c φ) :
    Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopeMinus c s)) ∨
      Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopePlus c s)) := by
  let w : ℝ → ℝ := fun ξ ↦ deriv φ ξ / φ ξ
  let ε : ℝ → ℝ := fun ξ ↦ 1 / (s * (1 + s * φ ξ ^ 2))
  let w' : ℝ → ℝ := fun ξ ↦ -(w ξ - asympSlopeMinus c s) * (w ξ - asympSlopePlus c s) + ε ξ
  have hw := hasDerivAt_div_of_isPositiveUnboundedTravelingWave hs hc hφ
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun ξ ↦ (hw ξ).continuousAt
  have hw_neg : ∀ ξ, w ξ < 0 := fun ξ ↦ div_neg_of_neg_of_pos (hφ.deriv_neg hs.le ξ) (hφ.pos ξ)
  have hε_pos : ∀ ξ, 0 < ε ξ := fun ξ ↦ by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atBot (𝓝 0) := tendsto_const_nhds.div_atTop
    ((tendsto_atTop_add_const_left atBot 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
      hφ.tendsto_atBot |>.const_mul_atTop hs)).const_mul_atTop hs)
  have hM_le : asympSlopeMinus c s ≤ asympSlopePlus c s := (eq_or_lt_of_le hc).elim
    (fun e ↦ by subst e; rw [minimalSpeed_eq_criticalSpeed, asympSlopeMinus_eq_at_critical hs,
      asympSlopePlus_eq_at_critical hs]) (fun hlt ↦ (asympSlopeMinus_lt_asympSlopePlus hs hlt).le)
  have hlower : ∀ δ > 0, ∀ᶠ ξ in atBot, asympSlopeMinus c s - δ < w ξ := fun δ hδ ↦ by
    obtain ⟨T, hT⟩ :=
      eventually_atBot.mp (hε_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ ^ 2 / 2)))
    have hder : ∀ ξ ≤ T, w ξ ≤ asympSlopeMinus c s - δ → w' ξ ≤ -(δ ^ 2 / 2) := fun ξ hξ hle ↦ by
      have hsq : δ ^ 2 ≤ (w ξ - asympSlopeMinus c s) * (w ξ - asympSlopePlus c s) := by
        nlinarith [hM_le]
      linarith [hT ξ hξ]
    obtain ⟨ξ₁, hξ₁_le, hξ₁_gt⟩ : ∃ ξ₁ ≤ T, asympSlopeMinus c s - δ < w ξ₁ := by
      by_contra hall; push Not at hall
      exact not_all_le_of_deriv_le_neg_const (by positivity : 0 < δ ^ 2 / 2) hw hall
        fun ξ hξ ↦ hder ξ hξ (hall ξ hξ)
    refine eventually_atBot.mpr
      ⟨ξ₁, fun ξ hξ ↦ (eq_or_lt_of_le hξ).elim (· ▸ hξ₁_gt) fun hlt ↦ ?_⟩
    have hneg := barrier_lt_left_of_le (w := fun t ↦ -w t) (w' := fun t ↦ -w' t)
      (r := -(asympSlopeMinus c s - δ)) hlt.le hw_cont.neg.continuousOn (fun t _ ↦ (hw t).neg)
      (by linarith) (fun t ht heq ↦ by
        linarith [hder t (ht.2.trans hξ₁_le) (by linarith), sq_pos_of_pos hδ]) ξ ⟨le_rfl, hlt⟩
    linarith
  have hupper : ∀ δ > 0, ∀ᶠ ξ in atBot, w ξ < asympSlopePlus c s + δ := fun δ hδ ↦ by
    obtain ⟨T, hT⟩ :=
      eventually_atBot.mp (hε_lim.eventually (Iio_mem_nhds (by positivity : 0 < δ ^ 2 / 2)))
    have hder : ∀ ξ ≤ T, asympSlopePlus c s + δ ≤ w ξ → w' ξ ≤ -(δ ^ 2 / 2) := fun ξ hξ hge ↦ by
      have hsq : δ ^ 2 ≤ (w ξ - asympSlopeMinus c s) * (w ξ - asympSlopePlus c s) := by
        nlinarith [hM_le]
      linarith [hT ξ hξ]
    refine eventually_atBot.mpr ⟨T, fun ξ₁ hξ₁ ↦ not_le.mp fun hnot ↦ ?_⟩
    have hge_all : ∀ ξ ≤ ξ₁, asympSlopePlus c s + δ ≤ w ξ := fun ξ₀ hξ₀ ↦
      (eq_or_lt_of_le hξ₀).elim (· ▸ hnot) fun hlt0 ↦ by
        have hneg := barrier_lt_left_of_le (w := fun t ↦ -w t) (w' := fun t ↦ -w' t)
          (r := -(asympSlopePlus c s + δ)) hlt0.le hw_cont.neg.continuousOn (fun t _ ↦ (hw t).neg)
          (by linarith) (fun t ht heq ↦ by
            linarith [hder t (ht.2.trans hξ₁) (by linarith), sq_pos_of_pos hδ]) ξ₀ ⟨le_rfl, hlt0⟩
        linarith
    exact not_all_le_of_deriv_le_neg_const (by positivity : 0 < δ ^ 2 / 2) hw
      (fun ξ _ ↦ (hw_neg ξ).le) fun ξ hξ ↦ hder ξ (hξ.trans hξ₁) (hge_all ξ hξ)
  rcases eq_or_lt_of_le hc with rfl | hgt
  · right; rw [Metric.tendsto_nhds]; intro δ hδ
    have hM_eq : asympSlopeMinus (minimalSpeed s) s = asympSlopePlus (minimalSpeed s) s := by
      rw [minimalSpeed_eq_criticalSpeed, asympSlopeMinus_eq_at_critical hs,
        asympSlopePlus_eq_at_critical hs]
    obtain ⟨T₁, hT₁⟩ := eventually_atBot.mp (hlower δ hδ)
    obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp (hupper δ hδ)
    refine eventually_atBot.mpr ⟨min T₁ T₂, fun ξ hξ ↦ ?_⟩
    have h1 := hT₁ ξ (hξ.trans (min_le_left _ _)); rw [hM_eq] at h1
    have h2 := hT₂ ξ (hξ.trans (min_le_right _ _))
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  · by_cases hall_gt : ∀ ξ : ℝ, asympSlopePlus c s < w ξ
    · right; rw [Metric.tendsto_nhds]; intro δ hδ
      obtain ⟨T, hT⟩ := eventually_atBot.mp (hupper δ hδ)
      exact eventually_atBot.mpr ⟨T, fun ξ hξ ↦ by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hall_gt ξ], by linarith [hT ξ hξ]⟩⟩
    · left; push Not at hall_gt; obtain ⟨ξ₁, hξ₁⟩ := hall_gt
      have hbelow_plus : ∀ ξ < ξ₁, w ξ < asympSlopePlus c s := fun ξ hξ ↦
        barrier_lt_left_of_le hξ.le hw_cont.continuousOn (fun t _ ↦ hw t) hξ₁
          (fun t _ ht ↦ by change deriv φ t / φ t = _ at ht; rw [ht]; linarith [hε_pos t])
          ξ ⟨le_rfl, hξ⟩
      by_cases hex_minus : ∃ ξ₂ < ξ₁, w ξ₂ ≤ asympSlopeMinus c s
      · obtain ⟨ξ₂, _, hξ₂⟩ := hex_minus
        have hbelow_minus : ∀ ξ < ξ₂, w ξ < asympSlopeMinus c s := fun ξ hξ ↦
          barrier_lt_left_of_le hξ.le hw_cont.continuousOn (fun t _ ↦ hw t) hξ₂
            (fun t _ ht ↦ by change deriv φ t / φ t = _ at ht; rw [ht]; linarith [hε_pos t])
            ξ ⟨le_rfl, hξ⟩
        rw [Metric.tendsto_nhds]; intro δ hδ
        obtain ⟨T, hT⟩ := eventually_atBot.mp (hlower δ hδ)
        refine eventually_atBot.mpr ⟨min T (ξ₂ - 1), fun ξ hξ ↦ ?_⟩
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hT ξ (hξ.trans (min_le_left _ _))],
          by linarith [hbelow_minus ξ ((hξ.trans (min_le_right _ _)).trans_lt (sub_one_lt ξ₂))]⟩
      · push Not at hex_minus
        have hmid : ∀ ξ < ξ₁, asympSlopeMinus c s < w ξ ∧ w ξ < asympSlopePlus c s :=
          fun ξ hξ ↦ ⟨hex_minus ξ hξ, hbelow_plus ξ hξ⟩
        have hmono : MonotoneOn w (Iio ξ₁) := monotoneOn_of_deriv_nonneg (convex_Iio ξ₁)
          hw_cont.continuousOn (fun t _ ↦ (hw t).differentiableAt.differentiableWithinAt)
          fun t ht ↦ by
            rw [interior_Iio] at ht; have hm := hmid t ht; rw [(hw t).deriv]; nlinarith [hε_pos t]
        let L : ℝ := sInf (w '' Iio ξ₁)
        have hbdd : BddBelow (w '' Iio ξ₁) :=
          ⟨asympSlopeMinus c s, fun y ⟨x, hx, heq⟩ ↦ heq ▸ (hmid x hx).1.le⟩
        have hne_set : (w '' Iio ξ₁).Nonempty := ⟨w (ξ₁ - 1), ξ₁ - 1, sub_one_lt ξ₁, rfl⟩
        have hL_lim : Tendsto w atBot (𝓝 L) := by
          rw [Metric.tendsto_nhds]; intro δ hδ
          obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := Real.lt_sInf_add_pos hne_set hδ
          refine eventually_atBot.mpr ⟨x₀, fun ξ hξ ↦ ?_⟩
          have hL_le : L ≤ w ξ := csInf_le hbdd ⟨ξ, hξ.trans_lt hx₀, rfl⟩
          have hw_le : w ξ ≤ w x₀ := hmono (hξ.trans_lt hx₀) hx₀ hξ
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
        have hL_ge : asympSlopeMinus c s ≤ L :=
          le_csInf hne_set fun y ⟨x, hx, heq⟩ ↦ heq ▸ (hmid x hx).1.le
        have hL_lt : L < asympSlopePlus c s :=
          (csInf_le hbdd ⟨ξ₁ - 1, sub_one_lt ξ₁, rfl⟩).trans_lt (hmid (ξ₁ - 1) (sub_one_lt ξ₁)).2
        have hL_eq : L = asympSlopeMinus c s := le_antisymm (not_lt.mp fun hgt_L ↦ by
          let η₀ : ℝ := -(L - asympSlopeMinus c s) * (L - asympSlopePlus c s)
          have hη₀ : 0 < η₀ := by dsimp [η₀]; nlinarith
          have hw'_lim : Tendsto w' atBot (𝓝 η₀) := by
            simpa only [add_zero] using ((hL_lim.sub_const (asympSlopeMinus c s)).neg.mul
              (hL_lim.sub_const (asympSlopePlus c s))).add hε_lim
          obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
            (hw'_lim.eventually (Ioi_mem_nhds (by linarith : η₀ / 2 < η₀)))
          let b₀ := min T₀ (ξ₁ - 1)
          have hb₀_lt : b₀ < ξ₁ := (min_le_right _ _).trans_lt (sub_one_lt ξ₁)
          exact not_all_le_of_deriv_le_neg_const (w := fun t ↦ -w t) (w' := fun t ↦ -w' t)
            (T := b₀) (η := η₀ / 2) (U := -asympSlopeMinus c s) (by linarith)
            (fun t ↦ (hw t).neg) (fun ξ hξ ↦ by linarith [(hmid ξ (hξ.trans_lt hb₀_lt)).1])
            fun ξ hξ ↦ by linarith [hT₀ ξ (hξ.trans (min_le_left _ _))]) hL_ge
        rwa [hL_eq] at hL_lim

/-- At the critical speed `c = minimalSpeed s`, every positive unbounded traveling wave has
asymptotic slope `-1 / √s` (`E_3 → E_0`). -/
theorem isPositiveUnboundedTravelingWave_slope_at_critical {s : ℝ} (hs : 0 < s)
    {φ : ℝ → ℝ} (hφ : IsPositiveUnboundedTravelingWave s (minimalSpeed s) φ) :
    Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (-1 / Real.sqrt s)) := by
  rcases isPositiveUnboundedTravelingWave_slope_mem hs le_rfl hφ with h | h
  · rwa [minimalSpeed_eq_criticalSpeed, asympSlopeMinus_eq_at_critical hs] at h
  · rwa [minimalSpeed_eq_criticalSpeed, asympSlopePlus_eq_at_critical hs] at h

/-- Every boundary orbit `(φ₀, M_+ * φ₀)` (`φ₀ > 0`) for `minimalSpeed s ≤ c` has asymptotic
slope `asympSlopeMinus c s` (`E_1`, or `E_3` when `c = minimalSpeed s`) as `ξ → -∞`. -/
theorem boundaryOrbit_tendsto_asympSlopeMinus {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s ≤ c)
    {φ₀ : ℝ} (hφ₀ : 0 < φ₀) :
    Tendsto (fun ξ ↦
      deriv (fun t ↦ (planarSol c s hs (φ₀, asympSlopePlus c s * φ₀) t).1) ξ /
        (planarSol c s hs (φ₀, asympSlopePlus c s * φ₀) ξ).1)
      atBot (𝓝 (asympSlopeMinus c s)) := by
  let p₀ : ℝ × ℝ := (φ₀, asympSlopePlus c s * φ₀)
  let φ : ℝ → ℝ := fun t ↦ (planarSol c s hs p₀ t).1
  have hwave := isPositiveUnboundedTravelingWave_boundaryOrbit hs hc hφ₀
  rcases eq_or_lt_of_le hc with rfl | hgt
  · simpa only [minimalSpeed_eq_criticalSpeed, asympSlopeMinus_eq_at_critical hs] using
      isPositiveUnboundedTravelingWave_slope_at_critical hs hwave
  · rcases isPositiveUnboundedTravelingWave_slope_mem hs hc hwave with h | h
    · exact h
    · exfalso
      have hw_lt : ∀ ξ < 0, deriv φ ξ / φ ξ < asympSlopePlus c s := fun ξ hξ ↦ by
        have hbwd := (planarSol_mem_positiveFastWedge_of_le hs hc (p₀ := p₀) hφ₀ le_rfl).2.1 ξ hξ
        rw [mem_positiveFastWedge_iff] at hbwd
        rw [(hasDerivAt_planarSol_fst c hs p₀ ξ).deriv]; exact (div_lt_iff₀ hbwd.1).mpr hbwd.2
      let w : ℝ → ℝ := fun ξ ↦ deriv φ ξ / φ ξ
      have hw := hasDerivAt_div_of_isPositiveUnboundedTravelingWave hs hc hwave
      obtain ⟨T, hT⟩ := eventually_atBot.mp
        (h.eventually (Ioi_mem_nhds (asympSlopeMinus_lt_asympSlopePlus hs hgt)))
      let ξ₁ := min T (-1); have hξ₁_neg : ξ₁ < 0 := (min_le_right T (-1)).trans_lt (by norm_num)
      have hmono : MonotoneOn w (Iic ξ₁) := monotoneOn_of_deriv_nonneg (convex_Iic ξ₁)
        (continuous_iff_continuousAt.mpr fun t ↦ (hw t).continuousAt).continuousOn
        (fun t _ ↦ (hw t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
          rw [interior_Iic] at ht
          have h1 : asympSlopeMinus c s < w t := hT t (ht.le.trans (min_le_left T (-1)))
          have h2 : w t < asympSlopePlus c s := hw_lt t (ht.trans hξ₁_neg)
          rw [(hw t).deriv]
          have hε : 0 < 1 / (s * (1 + s * φ t ^ 2)) := by positivity
          nlinarith
      exact (hw_lt ξ₁ hξ₁_neg).not_ge
        (le_of_tendsto h (eventually_atBot.mpr ⟨ξ₁, fun ξ hξ ↦ hmono hξ self_mem_Iic hξ⟩))

end WedgesAndRiccati

/-! ### 4. Existence and Uniqueness Modulo Translation of Type 2 (`E_2 → E_0`) Waves -/

section Type2UniquenessAndExistence

private lemma bernoulli_explicit_curve {s k ε : ℝ} (hs : 0 < s) (hk : 0 < k) (hε : 0 < ε) :
    ∃ u : ℝ → ℝ, u 0 = ε ∧ (∀ t ≥ 0, 0 < u t ∧ u t ≤ ε) ∧
      ∀ t ≥ 0, HasDerivAt u (-k * u t - s * u t ^ 2) t := by
  let u : ℝ → ℝ := fun t ↦ (k * ε) / ((k + s * ε) * Real.exp (k * t) - s * ε)
  have hden_ge : ∀ t ≥ 0, k ≤ (k + s * ε) * Real.exp (k * t) - s * ε := fun t ht ↦ by
    have hexp : 1 ≤ Real.exp (k * t) := Real.one_le_exp (mul_nonneg hk.le ht)
    nlinarith [mul_pos hs hε]
  refine ⟨u, by simp [u, hk.ne'], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hdpos : 0 < (k + s * ε) * Real.exp (k * t) - s * ε := hk.trans_le (hden_ge t ht)
    exact ⟨div_pos (mul_pos hk hε) hdpos, (div_le_iff₀ hdpos).mpr (by nlinarith [hden_ge t ht])⟩
  · have hdpos : 0 < (k + s * ε) * Real.exp (k * t) - s * ε := hk.trans_le (hden_ge t ht)
    have hden_d : HasDerivAt (fun r ↦ (k + s * ε) * Real.exp (k * r) - s * ε)
        ((k + s * ε) * (k * Real.exp (k * t))) t :=
      ((((hasDerivAt_id' t).const_mul k).exp).const_mul (k + s * ε)).sub_const
        (s * ε) |>.congr_deriv (by ring)
    refine ((hasDerivAt_const t (k * ε)).div hden_d hdpos.ne').congr_deriv ?_
    dsimp [u]; field_simp [hdpos.ne']; ring

private lemma u1Equilibrium2_proj_eq {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s < c)
    {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {r ρ : ℝ} {g : (ℝ × ℝ) → (ℝ × ℝ)} (hP : IsIdempotentElem P)
    (hAP : Commute (((-s * asympSlopePlus c s) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((-Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) P)
    (hP_ne : P ≠ 0) (hQ_ne : ContinuousLinearMap.id ℝ (ℝ × ℝ) - P ≠ 0)
    (hr : 0 < r) (hρ : 0 < ρ) (hg0 : g 0 = 0) (hPg : ∀ z, P (g z) = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Ici 0) ∧
      y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} =
        (fun z ↦ z + g z) '' (Set.range P ∩ closedBall 0 ρ)) :
    ∀ x y : ℝ, P (x, y) = (0, y) := by
  let a : ℝ := -s * asympSlopePlus c s; let k : ℝ := Real.sqrt (c ^ 2 * s ^ 2 - 4 * s)
  let A := (a • ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((-k) • ContinuousLinearMap.snd ℝ ℝ ℝ)
  have ha_pos : 0 < a := (u1Equilibrium2_saddle_det_neg hs hc).1
  have hk_pos : 0 < k := Real.sqrt_pos.mpr
    ((discriminant_pos_iff ((criticalSpeed_pos hs).trans hc) hs).mpr hc)
  have hP10_snd : (P (1, 0)).2 = 0 := by
    have heq' := DFunLike.congr_fun hAP.eq (1, 0)
    have hA10 : A (1, 0) = a • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [A]
    change A (P (1, 0)) = P (A (1, 0)) at heq'; rw [hA10, map_smul] at heq'
    have h2 := congrArg Prod.snd heq'
    simp only [A, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_snd',
      Prod.smul_snd, smul_eq_mul] at h2
    exact (mul_eq_zero.mp (by linarith : (a + k) * (P (1, 0)).2 = 0)).resolve_left (by linarith)
  have hP01_fst : (P (0, 1)).1 = 0 := by
    have heq' := DFunLike.congr_fun hAP.eq (0, 1)
    have hA01 : A (0, 1) = (-k) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [A]
    change A (P (0, 1)) = P (A (0, 1)) at heq'; rw [hA01, map_smul] at heq'
    have h1 := congrArg Prod.fst heq'
    simp only [A, ContinuousLinearMap.prod_apply, smul_apply, ContinuousLinearMap.coe_fst',
      Prod.smul_fst, smul_eq_mul] at h1
    exact (mul_eq_zero.mp (by linarith : (a + k) * (P (0, 1)).1 = 0)).resolve_left (by linarith)
  let p1 : ℝ := (P (1, 0)).1; let p2 : ℝ := (P (0, 1)).2
  have hP_diag : ∀ x y : ℝ, P (x, y) = (p1 * x, p2 * y) := fun x y ↦ by
    have hdec : (x, y) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hdec, map_add, map_smul, map_smul]; ext <;> simp [p1, p2, hP10_snd, hP01_fst, mul_comm]
  have hp1_id : p1 = 0 ∨ p1 = 1 := by
    have h := congrArg Prod.fst (DFunLike.congr_fun hP.eq (1, 0))
    change (P (P (1, 0))).1 = (P (1, 0)).1 at h; rw [hP_diag, hP_diag] at h
    exact (mul_eq_zero.mp (by linear_combination h : p1 * (p1 - 1) = 0)).imp id sub_eq_zero.mp
  have hp2_id : p2 = 0 ∨ p2 = 1 := by
    have h := congrArg Prod.snd (DFunLike.congr_fun hP.eq (0, 1))
    change (P (P (0, 1))).2 = (P (0, 1)).2 at h; rw [hP_diag, hP_diag] at h
    exact (mul_eq_zero.mp (by linear_combination h : p2 * (p2 - 1) = 0)).imp id sub_eq_zero.mp
  have hp2_eq_one : p2 = 1 := hp2_id.resolve_left fun hp2_0 ↦ by
    rcases hp1_id with hp1_0 | hp1_1
    · exact hP_ne (ContinuousLinearMap.ext fun z ↦ by
        rw [hP_diag]; ext <;> simp [hp1_0, hp2_0])
    · let ε : ℝ := min r ρ / 2; have hε : 0 < ε := by dsimp [ε]; positivity
      obtain ⟨u, hu0, hubd, huderiv⟩ := bernoulli_explicit_curve hs hk_pos hε
      let γ : ℝ → ℝ × ℝ := fun t ↦ (0, u t)
      have hγ_curve : IsIntegralCurveOn γ
          (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Ici 0) := fun t ht ↦ by
        have hcomp : (poincareU1Field c s (u1Equilibrium2 c s + γ t)).2 =
            -k * u t - s * u t ^ 2 := by
          rw [u1Equilibrium2_def]
          change (poincareU1Field c s ((0, asympSlopePlus c s) + (0, u t))).2 = _
          rw [Prod.mk_add_mk, zero_add, poincareU1Field_snd_at_inf, u1CenterReducedField_def]
          have hsq := asympSlopePlus_sq_eq hs hc.le
          have heig : -c * s - 2 * s * asympSlopePlus c s = -k :=
            u1InfJacobian_snd_at_M_plus hs hc.le
          linear_combination -hsq + u t * heig
        have h0 : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ))
            (poincareU1Field c s (u1Equilibrium2 c s + γ t)).1 (Ici 0) t := by
          rw [u1Equilibrium2_def]
          change HasDerivWithinAt _
            (poincareU1Field c s ((0, asympSlopePlus c s) + (0, u t))).1 _ _
          rw [Prod.mk_add_mk, zero_add, poincareU1Field_fst_eq_zero_at_inf]
          exact hasDerivWithinAt_const t (Ici 0) (0 : ℝ)
        exact h0.prodMk ((huderiv t ht).congr_deriv hcomp.symm |>.hasDerivWithinAt)
      have hγ_maps : MapsTo γ (Ici 0) (closedBall 0 r) := fun t ht ↦ by
        rw [mem_closedBall, dist_zero_right, Prod.norm_def]
        dsimp [γ]; rw [abs_zero, abs_of_pos (hubd t ht).1]
        exact max_le hr.le ((hubd t ht).2.trans (by dsimp [ε]; linarith [min_le_left r ρ]))
      have hPγ0 : P (γ 0) = (0, 0) := by dsimp [γ]; rw [hu0, hP_diag, hp1_1, hp2_0]; simp
      have hmem : γ 0 ∈ {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
          IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Ici 0) ∧
          y 0 = z ∧ MapsTo y (Ici 0) (closedBall 0 r)) ∧ ‖P z‖ ≤ ρ} :=
        ⟨⟨γ, hγ_curve, rfl, hγ_maps⟩, by rw [hPγ0]; simpa using hρ.le⟩
      rw [hset] at hmem; obtain ⟨w, ⟨⟨v, hv⟩, _⟩, hw_eq⟩ := hmem
      have hPw : P w = w := by rw [← hv]; change (P * P) v = P v; rw [hP.eq]
      have hw0 : w = 0 := by
        have := congrArg P hw_eq; rwa [map_add, hPw, hPg, add_zero, hPγ0] at this
      rw [hw0] at hw_eq; dsimp only [γ] at hw_eq; rw [hg0, add_zero] at hw_eq
      have hε0 := congrArg Prod.snd hw_eq; dsimp [γ] at hε0; rw [hu0] at hε0; linarith
  have hp1_eq_zero : p1 = 0 := hp1_id.resolve_right fun hp1_1 ↦
    hQ_ne (ContinuousLinearMap.ext fun z ↦ by
      rw [sub_apply, ContinuousLinearMap.id_apply, zero_apply]
      ext <;> simp [hP_diag z.1 z.2, hp1_1, hp2_eq_one])
  intro x y; rw [hP_diag, hp1_eq_zero, hp2_eq_one]; simp

private lemma u1_fst_abs_le {c s B : ℝ} {p : ℝ × ℝ} (hp : ‖p‖ ≤ B) :
    ‖(poincareU1Field c s p).1‖ ≤ ((B ^ 2 + |s|) * B) * ‖p.1‖ := by
  rw [Prod.norm_def] at hp
  have h1 : |p.1| ≤ B := (le_max_left _ _).trans hp
  have h2 : |p.2| ≤ B := (le_max_right _ _).trans hp
  rw [poincareU1Field_fst, show -p.1 ^ 3 * p.2 - s * p.1 * p.2 =
    -((p.1 ^ 2 + s) * p.2) * p.1 by ring, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_mul, abs_neg, abs_mul]
  refine mul_le_mul_of_nonneg_right
    (mul_le_mul ?_ h2 (abs_nonneg _) (by positivity)) (abs_nonneg _)
  exact (abs_add_le _ _).trans
    (add_le_add (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2) le_rfl)

private lemma u1_gronwall_fst_zero {c s : ℝ} {lam : ℝ → ℝ × ℝ} {a b : ℝ}
    (hcurve : IsIntegralCurveOn lam (fun _ w ↦ poincareU1Field c s w) (Iic b))
    (ha_zero : (lam a).1 = 0) : ∀ t ∈ Icc a b, (lam t).1 = 0 := by
  have hcont : ContinuousOn lam (Icc a b) := hcurve.continuousOn.mono Icc_subset_Iic_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (fun t ht ↦ (hcont t ht).fst)
    (fun t ht ↦ (hasDerivAt_fst_of ((hcurve t ht.2.le).hasDerivAt
      (Iic_mem_nhds ht.2))).hasDerivWithinAt)
    ha_zero fun t ht ↦ u1_fst_abs_le (hB t (Ico_subset_Icc_self ht))

private lemma u1_backward_gronwall_fst_zero {c s : ℝ} {lam : ℝ → ℝ × ℝ} {b : ℝ}
    (hcurve : IsIntegralCurveOn lam (fun _ w ↦ poincareU1Field c s w) (Iic 0))
    (h0_zero : (lam 0).1 = 0) : ∀ t ∈ Icc b 0, (lam t).1 = 0 := by
  have hcont : ContinuousOn lam (Icc b 0) := hcurve.continuousOn.mono Icc_subset_Iic_self
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hf_eq := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (f := fun u ↦ (lam (-u)).1) (f' := fun u ↦ -(poincareU1Field c s (lam (-u))).1)
    (K := (B ^ 2 + |s|) * B) (a := 0) (b := -b)
    (fun u hu ↦ ((hcont (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).fst).comp
      continuous_neg.continuousWithinAt fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩)
    (fun u hu ↦ by
      have hmaps : MapsTo (fun x : ℝ ↦ -x) (Ici u) (Iic 0) := fun x hx ↦ by
        simp only [mem_Ici] at hx; simp only [mem_Iic]; linarith [hu.1]
      have hd :=
        ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := lam (-u))).comp_hasDerivWithinAt
          (-u) (hcurve (-u) (neg_nonpos.mpr hu.1))).scomp
          u (hasDerivAt_neg u).hasDerivWithinAt hmaps
      exact hd.congr_deriv (by simp only [ContinuousLinearMap.coe_fst', smul_eq_mul]; ring))
    (by simpa using h0_zero) fun u hu ↦ by
      simpa only [Real.norm_eq_abs, abs_neg] using
        u1_fst_abs_le (c := c) (s := s) (hB (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
  intro t ht; simpa using hf_eq (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma u1_backward_orbit_type2 {c s : ℝ} (hs : 0 < s) (hc : minimalSpeed s < c) :
    ∃ lam : ℝ → ℝ × ℝ,
      (∀ t < (1 : ℝ), HasDerivAt lam (poincareU1Field c s (lam t)) t) ∧
      (∀ t ≤ 0, 0 < (lam t).1 ∧ asympSlopePlus c s < (lam t).2 ∧ (lam t).2 < 0) ∧
      Tendsto lam atBot (𝓝 (u1Equilibrium2 c s)) := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨y₀, hy₀_curve, hy₀_ne, hy₀_lim⟩⟩ :=
    u1Equilibrium2_localManifolds hs hc (by norm_num : 1 ≤ 1)
  have hy₀_fst_ne : (y₀ 0).1 ≠ 0 := fun h0 ↦ by
    have hfst_all : ∀ t ≤ 0, (y₀ t).1 = 0 := fun t ht ↦
      u1_backward_gronwall_fst_zero hy₀_curve h0 t ⟨le_rfl, ht⟩
    let M := asympSlopePlus c s; let z : ℝ → ℝ := fun t ↦ (y₀ t).2 - M
    have hz_lim : Tendsto z atBot (𝓝 0) := by
      have h2 := (continuous_snd.tendsto (u1Equilibrium2 c s)).comp hy₀_lim
      rw [u1Equilibrium2_def] at h2; simpa [z, M] using h2.sub_const M
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
      (((continuous_snd.tendsto (u1Equilibrium2 c s)).comp hy₀_lim).eventually
        (Ioi_mem_nhds
          (by simpa [u1Equilibrium2_def] using asympSlopeMinus_lt_asympSlopePlus hs hc)))
    let T := max (-T₀) 0
    have hz_deriv : ∀ t ≤ 0, HasDerivWithinAt z (-s * ((y₀ t).2 - asympSlopeMinus c s) * z t)
        (Iic 0) t := fun t ht ↦ by
      have heq : (poincareU1Field c s (y₀ t)).2 =
          -s * ((y₀ t).2 - asympSlopeMinus c s) * z t := by
        rw [show y₀ t = (0, (y₀ t).2) from Prod.ext (hfst_all t ht) rfl,
          poincareU1Field_snd_at_inf, u1CenterReducedField_def, u1InfEq_factor hs hc.le]
      exact ((hasFDerivAt_snd.comp_hasDerivWithinAt t (hy₀_curve t ht)).sub_const M).congr_deriv
        heq
    have hz2_anti : AntitoneOn (fun t ↦ z t ^ 2) (Iic (-T)) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic (-T))
        ((hy₀_curve.continuousOn.snd.sub continuousOn_const).pow 2 |>.mono
          (Iic_subset_Iic.mpr (by linarith [le_max_right (-T₀) 0])))
        (fun t ht ↦ by
          rw [interior_Iic] at ht
          have ht0 : t < 0 := ht.trans_le (by linarith [le_max_right (-T₀) 0])
          exact (((hz_deriv t ht0.le).hasDerivAt (Iic_mem_nhds ht0)).pow 2).hasDerivWithinAt)
        fun t ht ↦ by
          rw [interior_Iic, mem_Iio] at ht
          have hgt : asympSlopeMinus c s < (y₀ t).2 :=
            hT₀ t (by dsimp [T] at ht; linarith [le_max_left (-T₀) 0])
          have hnn := mul_nonneg (mul_pos hs (sub_pos.mpr hgt)).le (sq_nonneg (z t))
          norm_num; linarith [show 2 * z t * (-s * ((y₀ t).2 - asympSlopeMinus c s) * z t) =
            -2 * (s * ((y₀ t).2 - asympSlopeMinus c s) * z t ^ 2) by ring]
    have hzT_zero : z (-T) = 0 := sq_eq_zero_iff.mp (le_antisymm (ge_of_tendsto
      (by simpa using hz_lim.pow 2)
      (eventually_atBot.mpr ⟨-T, fun t ht ↦ hz2_anti ht self_mem_Iic ht⟩)) (sq_nonneg _))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hy₀_curve.continuousOn.snd.mono Icc_subset_Iic_self)
    have hz0 := (eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      ((hy₀_curve.continuousOn.snd.sub continuousOn_const).mono Icc_subset_Iic_self)
      (fun t ht ↦ ((hz_deriv t ht.2.le).hasDerivAt (Iic_mem_nhds ht.2)).hasDerivWithinAt)
      hzT_zero fun t ht ↦ by
        have hbt := hB t (Ico_subset_Icc_self ht)
        rw [Real.norm_eq_abs] at hbt ⊢; rw [abs_mul, abs_mul, abs_neg, abs_of_pos hs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hbt le_rfl)) hs.le)
          (abs_nonneg _)) 0 ⟨by linarith [le_max_right (-T₀) 0], le_rfl⟩
    rw [u1Equilibrium2_def] at hy₀_ne
    exact hy₀_ne (Prod.ext h0 (by dsimp [z, M] at hz0; linarith))
  have hy₀_sign : (∀ t ≤ 0, 0 < (y₀ t).1) ∨ (∀ t ≤ 0, (y₀ t).1 < 0) :=
    isPreconnected_Iic.mapsTo_Ioi_or_Iio hy₀_curve.continuousOn.fst fun t ht h0 ↦
      hy₀_fst_ne (u1_gronwall_fst_zero hy₀_curve h0 0 ⟨ht, le_rfl⟩)
  obtain ⟨y₁, hy₁_curve, hy₁_lim, hy₁_pos⟩ :
      ∃ y₁ : ℝ → ℝ × ℝ, IsIntegralCurveOn y₁ (fun _ w ↦ poincareU1Field c s w) (Iic 0) ∧
        Tendsto y₁ atBot (𝓝 (u1Equilibrium2 c s)) ∧ ∀ t ≤ 0, 0 < (y₁ t).1 := by
    rcases hy₀_sign with hpos | hneg
    · exact ⟨y₀, hy₀_curve, hy₀_lim, hpos⟩
    · refine ⟨fun t ↦ (-(y₀ t).1, (y₀ t).2), fun t ht ↦ ?_, ?_,
        fun t ht ↦ neg_pos.mpr (hneg t ht)⟩
      · have hsymm : poincareU1Field c s (-(y₀ t).1, (y₀ t).2) =
            (-(poincareU1Field c s (y₀ t)).1, (poincareU1Field c s (y₀ t)).2) := by
          ext <;> simp only [poincareU1Field_fst, poincareU1Field_snd] <;> ring
        dsimp only; rw [hsymm]
        exact (hasFDerivAt_fst.comp_hasDerivWithinAt t (hy₀_curve t ht)).neg.prodMk
          (hasFDerivAt_snd.comp_hasDerivWithinAt t (hy₀_curve t ht))
      · have h1 := ((continuous_fst.tendsto (u1Equilibrium2 c s)).comp hy₀_lim).neg
        have h2 := (continuous_snd.tendsto (u1Equilibrium2 c s)).comp hy₀_lim
        rw [u1Equilibrium2_def] at h1 h2 ⊢; simpa using h1.prodMk_nhds h2
  let ys : ℝ → ℝ × ℝ := fun t ↦ y₁ (t - 1)
  have hys_deriv : ∀ t < (1 : ℝ), HasDerivAt ys (poincareU1Field c s (ys t)) t := fun t ht ↦ by
    have hd := (hy₁_curve (t - 1) (sub_lt_zero.mpr ht).le).hasDerivAt
      (Iic_mem_nhds (sub_lt_zero.mpr ht))
    simpa [ys, Function.comp_def] using hd.scomp t ((hasDerivAt_id t).sub_const 1)
  have hys_lim : Tendsto ys atBot (𝓝 (u1Equilibrium2 c s)) := hy₁_lim.comp
    (tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + 1, fun t ht ↦ by linarith⟩)
  have hys_pos : ∀ t < (1 : ℝ), 0 < (ys t).1 := fun t ht ↦ hy₁_pos (t - 1) (by linarith)
  have hys_gt : ∀ t ≤ 0, asympSlopePlus c s < (ys t).2 := fun t ht ↦ by
    by_contra hle; rw [not_lt] at hle
    have hw_cont : ContinuousOn (fun u ↦ (ys u).2) (Iic 0) := fun u (hu : u ≤ 0) ↦
      (hasDerivAt_snd_of (hys_deriv u (by linarith))).continuousAt.continuousWithinAt
    have hbelow : ∀ u < t, (ys u).2 < asympSlopePlus c s := fun u hu ↦
      barrier_lt_left_of_le hu.le
        (hw_cont.mono (Icc_subset_Iic_self.trans (Iic_subset_Iic.mpr ht)))
        (fun x hx ↦ hasDerivAt_snd_of (hys_deriv x (by linarith [hx.2]))) hle
        (fun x hx heq ↦ by
          rw [poincareU1Field_snd, heq]
          have hsq := asympSlopePlus_sq_eq hs hc.le
          have hfac : -c * (ys x).1 ^ 2 * asympSlopePlus c s - c * s * asympSlopePlus c s - 1 -
              (ys x).1 ^ 2 * asympSlopePlus c s ^ 2 - s * asympSlopePlus c s ^ 2 =
              (ys x).1 ^ 2 / s := by
            field_simp [hs.ne']; linear_combination -(s + (ys x).1 ^ 2) * hsq
          rw [hfac]; exact div_pos (sq_pos_iff.mpr (hys_pos x (by linarith [hx.2])).ne') hs)
        u ⟨le_rfl, hu⟩
    obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
      (((continuous_snd.tendsto (u1Equilibrium2 c s)).comp hys_lim).eventually
        (Ioi_mem_nhds
          (by simpa [u1Equilibrium2_def] using asympSlopeMinus_lt_asympSlopePlus hs hc)))
    let T₁ := min T₀ (t - 1); have hT₁_lt : T₁ < t := (min_le_right _ _).trans_lt (by linarith)
    have hmono : MonotoneOn (fun u ↦ (ys u).2) (Iic T₁) :=
      monotoneOn_of_deriv_nonneg (convex_Iic T₁)
        (hw_cont.mono (Iic_subset_Iic.mpr (hT₁_lt.le.trans ht)))
        (fun u hu ↦ by
          rw [interior_Iic] at hu; have huT : u < T₁ := hu
          exact (hasDerivAt_snd_of (hys_deriv u (by linarith))).differentiableAt
            |>.differentiableWithinAt)
        fun u hu ↦ by
          rw [interior_Iic] at hu; have huT : u < T₁ := hu
          rw [(hasDerivAt_snd_of (hys_deriv u (by linarith))).deriv, poincareU1Field_snd]
          have h1 : asympSlopeMinus c s < (ys u).2 := hT₀ u (huT.le.trans (min_le_left _ _))
          have h2 := hbelow u (huT.trans hT₁_lt)
          have hsum := asympSlopePlus_add_asympSlopeMinus (c := c) hs
          have ht1 : 0 ≤ -s * ((ys u).2 - asympSlopeMinus c s) *
              ((ys u).2 - asympSlopePlus c s) :=
            mul_nonneg_of_nonpos_of_nonpos
              (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs.le) (sub_nonneg.mpr h1.le))
              (sub_nonpos.mpr h2.le)
          have ht2 : 0 ≤ (ys u).1 ^ 2 * (-(ys u).2 * ((ys u).2 + c)) :=
            mul_nonneg (sq_nonneg _) (by nlinarith [asympSlopePlus_neg hs hc.le, h1, hsum])
          have hid : -c * (ys u).1 ^ 2 * (ys u).2 - c * s * (ys u).2 - 1 -
              (ys u).1 ^ 2 * (ys u).2 ^ 2 - s * (ys u).2 ^ 2 =
              (-s * (ys u).2 ^ 2 - c * s * (ys u).2 - 1) +
                (ys u).1 ^ 2 * (-(ys u).2 * ((ys u).2 + c)) := by ring
          rw [hid, u1InfEq_factor hs hc.le (ys u).2]; exact add_nonneg ht1 ht2
    have hlim_le := le_of_tendsto ((continuous_snd.tendsto (u1Equilibrium2 c s)).comp hys_lim)
      (eventually_atBot.mpr ⟨T₁, fun u hu ↦ hmono hu self_mem_Iic hu⟩)
    rw [u1Equilibrium2_def] at hlim_le; exact (hbelow T₁ hT₁_lt).not_ge hlim_le
  obtain ⟨T₂, hT₂⟩ := eventually_atBot.mp
    (((continuous_snd.tendsto (u1Equilibrium2 c s)).comp hys_lim).eventually
      (Iio_mem_nhds (by simpa [u1Equilibrium2_def] using asympSlopePlus_neg hs hc.le)))
  let T := max (-T₂) 0
  refine ⟨fun t ↦ ys (t - T), fun t ht ↦ ?_, fun t ht ↦ ?_, hys_lim.comp
    (tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + T, fun t ht ↦ by linarith⟩)⟩
  · simpa [Function.comp_def] using (hys_deriv (t - T) (by linarith [le_max_right (-T₂) 0])).scomp
      t ((hasDerivAt_id t).sub_const T)
  · exact ⟨hys_pos (t - T) (by linarith [le_max_right (-T₂) 0]),
      hys_gt (t - T) (by linarith [le_max_right (-T₂) 0]),
      hT₂ (t - T) (by linarith [le_max_left (-T₂) 0])⟩

/-- Existence of a Type 2 (`E_2 → E_0`) positive unbounded traveling wave with asymptotic slope
`asympSlopePlus c s` for every `c > minimalSpeed s`. -/
theorem exists_type2_positive_unbounded_wave_of_gt_minimalSpeed {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s < c) :
    ∃ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ ∧
      Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopePlus c s)) := by
  have hc_pos : 0 < c := (minimalSpeed_pos hs).trans hc
  obtain ⟨lam, hlam_deriv, hlam_cone, hlam_lim⟩ := u1_backward_orbit_type2 hs hc
  let p₀ : ℝ × ℝ := (1 / (lam 0).1, (lam 0).2 / (lam 0).1)
  have hp₀_mem : p₀ ∈ positiveSlowWedge c s := by
    obtain ⟨h1, h2, h3⟩ := hlam_cone 0 le_rfl; rw [mem_positiveSlowWedge_iff]
    refine ⟨div_pos one_pos h1, ?_, div_neg_of_neg_of_pos h3 h1⟩
    rw [show asympSlopePlus c s * (1 / (lam 0).1) = asympSlopePlus c s / (lam 0).1 by ring]
    exact div_lt_div_of_pos_right h2 h1
  let γ := planarSol c s hs p₀; let φ : ℝ → ℝ := fun x ↦ (γ x).1
  have hfwd := planarSol_mem_positiveSlowWedge_of_mem hs hc.le hp₀_mem
  let fξ : ℝ → ℝ := fun u ↦ (lam u).1 ^ 2 + s
  have hfξ_cont : ContinuousOn fξ (Iio 1) := fun t ht ↦
    (((hasDerivAt_fst_of (hlam_deriv t ht)).continuousAt.pow 2).add
      continuousAt_const).continuousWithinAt
  let ξ : ℝ → ℝ := fun τ ↦ ∫ u in (0 : ℝ)..τ, fξ u
  have hξ_deriv : ∀ τ ≤ 0, HasDerivAt ξ (fξ τ) τ := fun τ hτ ↦
    intervalIntegral.integral_hasDerivAt_right
      ((hfξ_cont.mono fun u hu ↦ by
        rw [uIcc_of_ge hτ] at hu; exact hu.2.trans_lt zero_lt_one).intervalIntegrable)
      (hfξ_cont.stronglyMeasurableAtFilter (x := τ) (μ := volume) isOpen_Iio
        (by rw [mem_Iio]; linarith))
      (hfξ_cont.continuousAt (Iio_mem_nhds (by linarith : τ < 1)))
  have hξ_cont : ContinuousOn ξ (Iic 0) :=
    fun t ht ↦ (hξ_deriv t ht).continuousAt.continuousWithinAt
  have hξ_surj : ∀ x ≤ 0, ∃ τ ≤ 0, ξ τ = x := fun x hx ↦ by
    have hle : ξ (x / s - 1) ≤ x := by
      have hnonpos : x / s - 1 ≤ 0 := by have := div_nonpos_of_nonpos_of_nonneg hx hs.le; linarith
      have hint := intervalIntegral.integral_mono_on hnonpos
        (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ s) volume (x / s - 1) 0)
        ((hfξ_cont.mono fun u hu ↦ by
          rw [uIcc_of_le hnonpos] at hu; exact hu.2.trans_lt zero_lt_one).intervalIntegrable)
        fun u _ ↦ le_add_of_nonneg_left (sq_nonneg (lam u).1)
      rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub,
        intervalIntegral.integral_symm 0 (x / s - 1)] at hint
      have : s * (x / s - 1) = x - s := by field_simp [hs.ne']
      linarith
    obtain ⟨τ, hτ_mem, hτ_eq⟩ := intermediate_value_Icc
      (show x / s - 1 ≤ 0 by have := div_nonpos_of_nonpos_of_nonneg hx hs.le; linarith)
      (hξ_cont.mono fun t ht ↦ ht.2) ⟨hle, by simpa [ξ] using hx⟩
    exact ⟨τ, hτ_mem.2, hτ_eq⟩
  have htrans : ∀ τ ≤ 0, γ (ξ τ) = (1 / (lam τ).1, (lam τ).2 / (lam τ).1) := fun τ hτ ↦ by
    let g : ℝ → ℝ × ℝ := fun u ↦ (1 / (lam u).1, (lam u).2 / (lam u).1)
    have hg_deriv : ∀ u ≤ 0, HasDerivAt g (fξ u • planarField c s (g u)) u := fun u hu ↦ by
      have h1_ne : (lam u).1 ≠ 0 := (hlam_cone u hu).1.ne'
      refine (hasDerivAt_desing_of_u1Chart (hasDerivAt_fst_of (hlam_deriv u (by linarith)))
        (hasDerivAt_snd_of (hlam_deriv u (by linarith))) h1_ne).congr_deriv ?_
      rw [desingField_eq_smul_planarField hs.le, smul_smul]; congr 1
      dsimp [fξ, g]; field_simp [h1_ne]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hfξ_cont.mono (show Icc τ 0 ⊆ Iio 1 from fun _ hu ↦ hu.2.trans_lt zero_lt_one))
    obtain ⟨K₀, hK₀⟩ := exists_lipschitzWith_planarField c hs
    let v : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun t p ↦
      (if t ∈ Icc 0 (-τ) then -fξ (-t) else 0) • planarField c s p
    have hdist := dist_le_of_trajectories_ODE (v := v) (δ := 0) (K := Real.toNNReal (max B 0) * K₀)
      (fun t ↦ LipschitzWith.of_dist_le_mul fun p q ↦ by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_max_right _ _)]
        dsimp [v]; rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← dist_eq_norm]
        have hc_le : |if t ∈ Icc 0 (-τ) then -fξ (-t) else 0| ≤ max B 0 := by
          split_ifs with ht
          · rw [abs_neg]; exact (hB (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).trans
              (le_max_left _ _)
          · rw [abs_zero]; exact le_max_right _ _
        exact (mul_le_mul hc_le (hK₀.dist_le_mul p q) dist_nonneg (le_max_right _ _)).trans_eq
          (by ring))
      ((continuous_planarSol_apply c hs p₀).continuousOn.comp
        (hξ_cont.comp continuous_neg.continuousOn fun _ ht ↦ neg_nonpos.mpr ht.1)
        (mapsTo_univ _ _))
      (fun t ht ↦ by
        have hmem : t ∈ Icc 0 (-τ) := ⟨ht.1, ht.2.le⟩
        dsimp [v]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, neg_smul]
        exact (((hasDerivAt_planarSol c hs p₀ (ξ (-t))).scomp t
          ((hξ_deriv (-t) (by linarith [ht.1])).scomp t (hasDerivAt_neg t))).congr_deriv (by
            rw [smul_eq_mul, neg_mul, one_mul, neg_smul])).hasDerivWithinAt)
      (fun t ht ↦ ((hg_deriv (-t) (by linarith [ht.1])).continuousAt.comp
        continuous_neg.continuousAt).continuousWithinAt)
      (fun t ht ↦ by
        have hmem : t ∈ Icc 0 (-τ) := ⟨ht.1, ht.2.le⟩
        dsimp [v]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hmem hnot, neg_smul]
        exact (((hg_deriv (-t) (by linarith [ht.1])).scomp t (hasDerivAt_neg t)).congr_deriv (by
          rw [smul_smul, neg_one_mul, neg_smul])).hasDerivWithinAt)
      (by simp [ξ, g, p₀, planarSol_zero]) (-τ) ⟨by linarith, le_rfl⟩
    rw [zero_mul, dist_le_zero] at hdist
    simpa only [Function.comp_apply, neg_neg, γ, g] using hdist
  refine ⟨φ, isPositiveUnboundedTravelingWave_of_isProfileSolution_pos hc_pos hs
    (isProfileSolution_fst_planarSol c hs p₀) (fun x ↦ (le_total 0 x).elim
      (fun hx ↦ (hfwd.1 x hx).1) fun hx ↦ by
        obtain ⟨τ, hτ, rfl⟩ := hξ_surj x hx; dsimp [φ]; rw [htrans τ hτ]
        exact div_pos one_pos (hlam_cone τ hτ).1), ?_⟩
  have hlim2 : Tendsto (fun t ↦ (lam t).2) atBot (𝓝 (asympSlopePlus c s)) := by
    simpa only [u1Equilibrium2_def, Function.comp_def] using
      (continuous_snd.tendsto (u1Equilibrium2 c s)).comp hlam_lim
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨T, hT⟩ := eventually_atBot.mp
    (hlim2.eventually (Metric.ball_mem_nhds (asympSlopePlus c s) hε))
  let T₀ := min T 0
  have hξ_mono : StrictMonoOn ξ (Iic 0) := strictMonoOn_of_hasDerivWithinAt_pos (convex_Iic 0)
    hξ_cont (fun t ht ↦ (hξ_deriv t (interior_subset ht)).hasDerivWithinAt)
    fun t _ ↦ by dsimp [fξ]; positivity
  refine eventually_atBot.mpr ⟨ξ T₀, fun x hx ↦ ?_⟩
  have hx0 : x ≤ 0 := hx.trans (by
    rw [← show ξ 0 = 0 by simp [ξ]]
    exact hξ_mono.monotoneOn (min_le_right _ _) self_mem_Iic (min_le_right _ _))
  obtain ⟨τ, hτ, rfl⟩ := hξ_surj x hx0
  have hτ_le : τ ≤ T₀ := not_lt.mp fun hlt ↦ (hξ_mono (min_le_right _ _) hτ hlt).not_ge hx
  have hslope_eq : deriv φ (ξ τ) / φ (ξ τ) = (lam τ).2 := by
    have hd : deriv φ (ξ τ) = (γ (ξ τ)).2 := (hasDerivAt_planarSol_fst c hs p₀ (ξ τ)).deriv
    dsimp [φ] at hd ⊢; rw [hd, htrans τ hτ]
    have h1_ne : (lam τ).1 ≠ 0 := (hlam_cone τ hτ).1.ne'; field_simp [h1_ne]
  rw [hslope_eq]; exact hT τ (hτ_le.trans (min_le_left _ _))

private lemma type2_wave_hits_unstable_graph {c s : ℝ} (hs : 0 < s)
    {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) {P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)} {g : (ℝ × ℝ) → (ℝ × ℝ)}
    (hP_eq : ∀ x y : ℝ, P (x, y) = (0, y))
    (hQg : ∀ z, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) (g z) = 0)
    (hset : {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Iic 0) ∧
      y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} =
        (fun z ↦ z + g z) '' (Set.range (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) ∩ closedBall 0 ρ))
    {φ : ℝ → ℝ} (hφ : IsPositiveUnboundedTravelingWave s c φ)
    (hslope : Tendsto (fun x ↦ deriv φ x / φ x) atBot (𝓝 (asympSlopePlus c s))) :
    ∃ (ξ : ℝ → ℝ) (lam : ℝ → ℝ × ℝ) (T : ℝ),
      T ≤ 0 ∧ (∀ t ≤ 0, ξ t ≤ 0 ∧ 0 < (lam t).1 ∧
        lam t = (1 / φ (ξ t), deriv φ (ξ t) / φ (ξ t))) ∧
      ContinuousOn (fun t ↦ (lam t).1) (Iic T) ∧
      Tendsto (fun t ↦ (lam t).1) atBot (𝓝 0) ∧
      ∀ t ≤ T, (lam t).2 = asympSlopePlus c s + (g ((lam t).1, 0)).2 := by
  let fτ : ℝ → ℝ := fun x ↦ φ x ^ 2 / (1 + s * φ x ^ 2)
  have hfτ_cont : Continuous fτ :=
    (hφ.isProfileSolution.contDiff.continuous.pow 2).div
      (continuous_const.add
        (continuous_const.mul (hφ.isProfileSolution.contDiff.continuous.pow 2)))
      fun x ↦ by positivity
  have hfτ_pos : ∀ x : ℝ, 0 < fτ x := fun x ↦
    div_pos (sq_pos_iff.mpr (hφ.pos x).ne') (by positivity)
  let τ : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, fτ u
  have hτ_deriv : ∀ x : ℝ, HasDerivAt τ (fτ x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right (hfτ_cont.intervalIntegrable 0 x)
      (hfτ_cont.stronglyMeasurableAtFilter _ _) hfτ_cont.continuousAt
  have hτ_strict : StrictMono τ := strictMono_of_deriv_pos fun x ↦ (hτ_deriv x).deriv ▸ hfτ_pos x
  have hτ_cont : Continuous τ :=
    intervalIntegral.continuous_primitive (fun a b ↦ hfτ_cont.intervalIntegrable a b) 0
  have hτ_bot : Tendsto τ atBot atBot := by
    let δ₀ : ℝ := φ 0 ^ 2 / (1 + s * φ 0 ^ 2); have hδ₀ : 0 < δ₀ := hfτ_pos 0
    rw [tendsto_atBot_atBot]; intro M
    refine ⟨min (M / δ₀) 0, fun x hx ↦ ?_⟩
    have hx0 : x ≤ 0 := hx.trans (min_le_right _ _)
    have hm := intervalIntegral.integral_mono_on hx0
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ δ₀) volume x 0)
      (hfτ_cont.intervalIntegrable x 0) fun u hu ↦ by
        have hsq : φ 0 ^ 2 ≤ φ u ^ 2 := by nlinarith [hφ.pos 0, hφ.antitone hu.2]
        dsimp [fτ, δ₀]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [hsq, show s * φ 0 ^ 2 * φ u ^ 2 = s * φ u ^ 2 * φ 0 ^ 2 by ring]
    rw [intervalIntegral.integral_const, smul_eq_mul, zero_sub,
      intervalIntegral.integral_symm 0 x] at hm
    dsimp [τ] at hm ⊢
    exact (by linarith : ∫ u in (0 : ℝ)..x, fτ u ≤ δ₀ * x).trans
      (((mul_le_mul_of_nonneg_left (hx.trans (min_le_left _ _)) hδ₀.le)).trans_eq
        (mul_div_cancel₀ _ hδ₀.ne'))
  have hrange_open : IsOpen (Set.range τ) := isOpen_iff_mem_nhds.mpr <| by
    rintro t ⟨x, rfl⟩
    refine mem_nhds_iff.mpr ⟨Ioo (τ (x - 1)) (τ (x + 1)), fun u hu ↦ ?_, isOpen_Ioo,
      ⟨hτ_strict (by linarith), hτ_strict (by linarith)⟩⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (show x - 1 ≤ x + 1 by linarith)
      hτ_cont.continuousOn ⟨hu.1.le, hu.2.le⟩
    exact Set.mem_range.mpr ⟨y, hy⟩
  let ξ : ℝ → ℝ := Function.invFun τ
  have hξ_left : ∀ x : ℝ, ξ (τ x) = x := Function.leftInverse_invFun hτ_strict.injective
  have hξ_right : ∀ t ∈ Set.range τ, τ (ξ t) = t := fun _ ht ↦ Function.invFun_eq ht
  have hIic_sub : Iic (0 : ℝ) ⊆ Set.range τ := fun t ht ↦ by
    obtain ⟨x, hx⟩ := eventually_atBot.mp (tendsto_atBot.mp hτ_bot t)
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc (min_le_right x 0) hτ_cont.continuousOn
      ⟨hx (min x 0) (min_le_left _ _), by simpa [τ] using ht⟩
    exact ⟨y, hy⟩
  have hξ_cont : ContinuousOn ξ (Set.range τ) := by
    rw [continuousOn_iff_continuous_domRestrict, Metric.continuous_iff]
    rintro ⟨t, x, rfl⟩ ε hε
    refine ⟨min (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x), lt_min
      (sub_pos.mpr (hτ_strict (by linarith))) (sub_pos.mpr (hτ_strict (by linarith))),
      fun ⟨u, y, hy⟩ hu ↦ ?_⟩
    subst hy; rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hu; dsimp only at hu
    have hy1 := hτ_strict.lt_iff_lt.mp (show τ (x - ε / 2) < τ y by
      linarith [min_le_left (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x)])
    have hy2 := hτ_strict.lt_iff_lt.mp (show τ y < τ (x + ε / 2) by
      linarith [min_le_right (τ x - τ (x - ε / 2)) (τ (x + ε / 2) - τ x)])
    change dist (ξ (τ y)) (ξ (τ x)) < ε; rw [hξ_left y, hξ_left x, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hξ_deriv : ∀ t ∈ Set.range τ, HasDerivAt ξ ((fτ (ξ t))⁻¹) t := fun t ht ↦
    (hτ_deriv (ξ t)).of_local_left_inverse (hξ_cont.continuousAt (hrange_open.mem_nhds ht))
      (hfτ_pos (ξ t)).ne' (eventually_of_mem (hrange_open.mem_nhds ht) hξ_right)
  have hξ_bot : Tendsto ξ atBot atBot := tendsto_atBot_atBot.mpr fun M ↦
    ⟨min (τ M) 0, fun t ht ↦ hτ_strict.le_iff_le.mp
      ((hξ_right t (hIic_sub (ht.trans (min_le_right _ _)))).symm ▸ ht.trans (min_le_left _ _))⟩
  let lam : ℝ → ℝ × ℝ := fun t ↦ (1 / φ (ξ t), deriv φ (ξ t) / φ (ξ t))
  have hlam_deriv : ∀ t ≤ 0, HasDerivAt lam (poincareU1Field c s (lam t)) t := fun t ht ↦ by
    have hξ_t := hξ_deriv t (hIic_sub ht)
    have hφ_t := (hφ.isProfileSolution.hasDerivAt (ξ t)).comp t hξ_t
    have hdφ_t := (hφ.isProfileSolution.hasDerivAt_deriv (ξ t)).comp t hξ_t
    have hne : φ (ξ t) ≠ 0 := (hφ.pos (ξ t)).ne'
    have hden : 1 + s * φ (ξ t) ^ 2 ≠ 0 := by positivity
    exact (((hasDerivAt_const t 1).div hφ_t hne).congr_deriv (by
        simp only [Function.comp_def, poincareU1Field_fst, lam, fτ]
        field_simp [hne]; ring)).prodMk
      ((hdφ_t.div hφ_t hne).congr_deriv (by
        simp only [Function.comp_def, poincareU1Field_snd, lam, fτ, reaction_apply]
        field_simp [hne, hden]; ring))
  have hlam1_lim : Tendsto (fun t ↦ (lam t).1) atBot (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hφ.tendsto_atBot.comp hξ_bot)
  have hlam_lim : Tendsto lam atBot (𝓝 (u1Equilibrium2 c s)) := by
    rw [u1Equilibrium2_def]; exact hlam1_lim.prodMk_nhds (hslope.comp hξ_bot)
  obtain ⟨T₀, hT₀⟩ := eventually_atBot.mp
    (Metric.tendsto_nhds.mp hlam_lim (min r ρ) (lt_min hr hρ))
  let T := min T₀ 0; have hT_le : T ≤ 0 := min_le_right _ _
  refine ⟨ξ, lam, T, hT_le, fun t ht ↦ ⟨hτ_strict.le_iff_le.mp
      (by rw [hξ_right t (hIic_sub ht)]; simpa [τ] using ht),
      div_pos one_pos (hφ.pos (ξ t)), rfl⟩,
    fun t ht ↦
      (hasDerivAt_fst_of (hlam_deriv t (ht.trans hT_le))).continuousAt.continuousWithinAt,
    hlam1_lim, fun t₀ ht₀ ↦ ?_⟩
  let y₀ : ℝ → ℝ × ℝ := fun u ↦ lam (t₀ + u) - u1Equilibrium2 c s
  have hy₀_mem : y₀ 0 ∈ {z : ℝ × ℝ | (∃ y : ℝ → ℝ × ℝ,
      IsIntegralCurveOn y (fun _ w ↦ poincareU1Field c s (u1Equilibrium2 c s + w)) (Iic 0) ∧
      y 0 = z ∧ MapsTo y (Iic 0) (closedBall 0 r)) ∧ ‖z - P z‖ ≤ ρ} := by
    refine ⟨⟨y₀, fun u hu ↦ ?_, rfl, fun u hu ↦ ?_⟩, ?_⟩
    · have hadd : HasDerivAt (fun x ↦ t₀ + x) 1 u :=
        ((hasDerivAt_const u t₀).add (hasDerivAt_id u)).congr_deriv (zero_add 1)
      have hd := ((hlam_deriv (t₀ + u) (by linarith [show u ≤ 0 from hu, ht₀, hT_le])).scomp u
        hadd).sub_const (u1Equilibrium2 c s)
      simpa [y₀, Function.comp_def, add_sub_cancel] using hd.hasDerivWithinAt
    · rw [mem_closedBall, dist_zero_right]
      exact (hT₀ (t₀ + u) (by linarith [show u ≤ 0 from hu, ht₀, min_le_left T₀ 0])).le.trans
        (min_le_left r ρ)
    · have hball : ‖y₀ 0‖ < min r ρ := by
        simpa [y₀, dist_eq_norm] using hT₀ t₀ (ht₀.trans (min_le_left _ _))
      have hsub : y₀ 0 - P (y₀ 0) = ((y₀ 0).1, 0) := by
        rw [show P (y₀ 0) = P ((y₀ 0).1, (y₀ 0).2) from rfl, hP_eq]; ext <;> simp
      rw [hsub, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      have hfst : ‖(y₀ 0).1‖ ≤ ‖y₀ 0‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      exact (hfst.trans hball.le).trans (min_le_right r ρ)
  rw [hset] at hy₀_mem; obtain ⟨w, ⟨⟨v, hv⟩, _⟩, hw_eq⟩ := hy₀_mem
  have hQ_coord : ∀ z : ℝ × ℝ, (ContinuousLinearMap.id ℝ (ℝ × ℝ) - P) z = (z.1, 0) := fun z ↦ by
    simp only [sub_apply, ContinuousLinearMap.id_apply]
    rw [show P z = P (z.1, z.2) from rfl, hP_eq]; ext <;> simp
  have hw_coord : w = (v.1, 0) := by rw [← hv, hQ_coord]
  have hg_fst : (g w).1 = 0 := by
    have := congrArg Prod.fst (hQg w); rwa [hQ_coord, Prod.fst_zero] at this
  have hw1 : w.1 = (lam t₀).1 := by
    have h1 := congrArg Prod.fst hw_eq; dsimp only [y₀] at h1
    rwa [Prod.fst_add, Prod.fst_sub, u1Equilibrium2_def,
      add_zero, sub_zero, hg_fst, add_zero] at h1
  have hw_eq1 : w = ((lam t₀).1, 0) := Prod.ext hw1 (by rw [hw_coord])
  have h2 := congrArg Prod.snd hw_eq; dsimp only [y₀] at h2
  rw [Prod.snd_add, Prod.snd_sub, u1Equilibrium2_def, hw_eq1, add_zero] at h2
  dsimp only at h2; linarith

/-- Uniqueness modulo translation of Type 2 (`E_2 → E_0`) positive unbounded traveling waves for
`minimalSpeed s < c`. -/
theorem unique_mod_translate_type2_of_gt_minimalSpeed {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s < c) {φ₁ φ₂ : ℝ → ℝ}
    (hφ₁ : IsPositiveUnboundedTravelingWave s c φ₁)
    (hφ₂ : IsPositiveUnboundedTravelingWave s c φ₂)
    (hs₁ : Tendsto (fun ξ ↦ deriv φ₁ ξ / φ₁ ξ) atBot (𝓝 (asympSlopePlus c s)))
    (hs₂ : Tendsto (fun ξ ↦ deriv φ₂ ξ / φ₂ ξ) atBot (𝓝 (asympSlopePlus c s))) :
    ∃ τ : ℝ, ∀ ξ : ℝ, φ₂ ξ = φ₁ (ξ + τ) := by
  obtain ⟨P, hP, hAP, hP_ne, hQ_ne, ⟨rₛ, hrₛ, ρₛ, hρₛ, gₛ, _, _, hgₛ0, _, _, hPgₛ, _, hsetₛ⟩, _,
      ⟨rᵤ, hrᵤ, ρᵤ, hρᵤ, gᵤ, _, _, _, _, _, hQgᵤ, _, hsetᵤ⟩, _⟩ :=
    u1Equilibrium2_localManifolds hs hc (by norm_num : 1 ≤ 1)
  have hP_eq := u1Equilibrium2_proj_eq hs hc hP hAP hP_ne hQ_ne hrₛ hρₛ hgₛ0 hPgₛ hsetₛ
  obtain ⟨ξ₁, lam₁, T₁, hT₁_le, hlam₁_prop, hlam₁_cont, hlam₁_lim, hlam₁_graph⟩ :=
    type2_wave_hits_unstable_graph hs hrᵤ hρᵤ hP_eq hQgᵤ hsetᵤ hφ₁ hs₁
  obtain ⟨ξ₂, lam₂, T₂, hT₂_le, hlam₂_prop, hlam₂_cont, hlam₂_lim, hlam₂_graph⟩ :=
    type2_wave_hits_unstable_graph hs hrᵤ hρᵤ hP_eq hQgᵤ hsetᵤ hφ₂ hs₂
  let c₁ : ℝ := min (lam₁ T₁).1 (lam₂ T₂).1 / 2
  have hc₁_pos : 0 < c₁ := by
    have h1 := (hlam₁_prop T₁ hT₁_le).2.1; have h2 := (hlam₂_prop T₂ hT₂_le).2.1
    dsimp [c₁]; positivity
  obtain ⟨t₁', ht₁'⟩ := eventually_atBot.mp (hlam₁_lim.eventually (Iio_mem_nhds hc₁_pos))
  obtain ⟨t₂', ht₂'⟩ := eventually_atBot.mp (hlam₂_lim.eventually (Iio_mem_nhds hc₁_pos))
  let a₁ := min t₁' (T₁ - 1); let a₂ := min t₂' (T₂ - 1)
  obtain ⟨t₁, ht₁_mem, ht₁_eq⟩ := intermediate_value_Icc
    (show a₁ ≤ T₁ by linarith [min_le_right t₁' (T₁ - 1)]) (hlam₁_cont.mono Icc_subset_Iic_self)
    ⟨(ht₁' a₁ (min_le_left _ _)).le,
      by dsimp [c₁]; linarith [min_le_left (lam₁ T₁).1 (lam₂ T₂).1, (hlam₁_prop T₁ hT₁_le).2.1]⟩
  obtain ⟨t₂, ht₂_mem, ht₂_eq⟩ := intermediate_value_Icc
    (show a₂ ≤ T₂ by linarith [min_le_right t₂' (T₂ - 1)]) (hlam₂_cont.mono Icc_subset_Iic_self)
    ⟨(ht₂' a₂ (min_le_left _ _)).le,
      by dsimp [c₁]; linarith [min_le_right (lam₁ T₁).1 (lam₂ T₂).1, (hlam₂_prop T₂ hT₂_le).2.1]⟩
  dsimp only at ht₁_eq ht₂_eq
  have hlam_eq : lam₁ t₁ = lam₂ t₂ := by
    ext
    · exact ht₁_eq.trans ht₂_eq.symm
    · rw [hlam₁_graph t₁ ht₁_mem.2, hlam₂_graph t₂ ht₂_mem.2, ht₁_eq, ht₂_eq]
  rw [(hlam₁_prop t₁ (ht₁_mem.2.trans hT₁_le)).2.2,
    (hlam₂_prop t₂ (ht₂_mem.2.trans hT₂_le)).2.2] at hlam_eq
  have hφ_eq : φ₁ (ξ₁ t₁) = φ₂ (ξ₂ t₂) :=
    inv_injective (by simpa [one_div] using congrArg Prod.fst hlam_eq)
  have hd_eq : deriv φ₁ (ξ₁ t₁) = deriv φ₂ (ξ₂ t₂) := by
    have h2 := congrArg Prod.snd hlam_eq; dsimp only at h2; rw [hφ_eq] at h2
    exact (div_left_inj₀ (hφ₂.pos (ξ₂ t₂)).ne').mp h2
  let x₁ := ξ₁ t₁; let x₂ := ξ₂ t₂
  refine ⟨x₁ - x₂, fun ξ ↦ ?_⟩
  let u₁ : ℝ → ℝ := fun t ↦ φ₁ (t + x₁); let u₂ : ℝ → ℝ := fun t ↦ φ₂ (t + x₂)
  have hinit : (u₁ 0, deriv u₁ 0) = (u₂ 0, deriv u₂ 0) :=
    Prod.ext (by simp only [u₁, u₂, zero_add]; exact hφ_eq)
      (by rw [shifted_deriv_at_zero hφ₁.isProfileSolution.hasDerivAt x₁,
        shifted_deriv_at_zero hφ₂.isProfileSolution.hasDerivAt x₂, hd_eq])
  have hp₁ := congrArg Prod.fst
    (eq_planarSol_of_isProfileSolution hs (hφ₁.isProfileSolution.translate x₁) (ξ - x₂))
  have hp₂ := congrArg Prod.fst
    (eq_planarSol_of_isProfileSolution hs (hφ₂.isProfileSolution.translate x₂) (ξ - x₂))
  change u₁ (ξ - x₂) = (planarSol c s hs (u₁ 0, deriv u₁ 0) (ξ - x₂)).1 at hp₁
  change u₂ (ξ - x₂) = (planarSol c s hs (u₂ 0, deriv u₂ 0) (ξ - x₂)).1 at hp₂
  rw [hinit] at hp₁
  have heq : u₁ (ξ - x₂) = u₂ (ξ - x₂) := hp₁.trans hp₂.symm
  dsimp only [u₁, u₂] at heq
  rw [sub_add_cancel, show ξ - x₂ + x₁ = ξ + (x₁ - x₂) by ring] at heq
  exact heq.symm

/-- Existence and uniqueness modulo translation of the Type 2 (`E_2 → E_0`) positive unbounded
traveling wave for `minimalSpeed s < c`. -/
theorem exists_unique_mod_translate_type2_of_gt_minimalSpeed {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s < c) :
    ∃ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ ∧
      Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopePlus c s)) ∧
      ∀ ψ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c ψ →
        Tendsto (fun ξ ↦ deriv ψ ξ / ψ ξ) atBot (𝓝 (asympSlopePlus c s)) →
        ∃ τ : ℝ, ∀ ξ : ℝ, ψ ξ = φ (ξ + τ) := by
  obtain ⟨φ, hφ, hsφ⟩ := exists_type2_positive_unbounded_wave_of_gt_minimalSpeed hs hc
  exact ⟨φ, hφ, hsφ,
    fun _ hψ hsψ ↦ unique_mod_translate_type2_of_gt_minimalSpeed hs hc hφ hψ hsφ hsψ⟩

end Type2UniquenessAndExistence

/-! ### 5. Main Theorem -/

section MainTheorem

/-- At the critical speed `c = minimalSpeed s`, there exists a continuum family of pairwise
non-translate positive unbounded traveling waves (`E_3 → E_0`), and every positive unbounded wave
at speed `minimalSpeed s` has asymptotic slope `-1 / √s`. -/
theorem exists_continuum_positive_unbounded_waves_at_critical {s : ℝ} (hs : 0 < s) :
    (∃ Φ : ℝ → ℝ → ℝ,
      (∀ φ₀ > 0, IsPositiveUnboundedTravelingWave s (minimalSpeed s) (Φ φ₀) ∧
        Tendsto (fun ξ ↦ deriv (Φ φ₀) ξ / Φ φ₀ ξ) atBot (𝓝 (-1 / Real.sqrt s))) ∧
      (∀ φ₁ > 0, ∀ φ₂ > 0, φ₁ ≠ φ₂ → ∀ τ : ℝ, ∃ ξ : ℝ, Φ φ₂ ξ ≠ Φ φ₁ (ξ + τ))) ∧
    ∀ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s (minimalSpeed s) φ →
      Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (-1 / Real.sqrt s)) :=
  ⟨⟨fun φ₀ ξ ↦ (planarSol (minimalSpeed s) s hs
      (φ₀, asympSlopePlus (minimalSpeed s) s * φ₀) ξ).1,
    fun _ hφ₀ ↦ ⟨isPositiveUnboundedTravelingWave_boundaryOrbit hs le_rfl hφ₀,
      isPositiveUnboundedTravelingWave_slope_at_critical hs
        (isPositiveUnboundedTravelingWave_boundaryOrbit hs le_rfl hφ₀)⟩,
    fun _ hφ₁ _ _ hne τ ↦ boundaryOrbit_not_translate hs le_rfl hφ₁ hne τ⟩,
    fun _ hφ ↦ isPositiveUnboundedTravelingWave_slope_at_critical hs hφ⟩

/-- For every supercritical speed `minimalSpeed s < c`, there exists a continuum family of
pairwise non-translate `E_1`-type positive unbounded traveling waves with asymptotic slope
`asympSlopeMinus c s`. -/
theorem exists_continuum_type1_waves_of_gt_minimalSpeed {c s : ℝ} (hs : 0 < s)
    (hc : minimalSpeed s < c) :
    ∃ Φ : ℝ → ℝ → ℝ,
      (∀ φ₀ > 0, IsPositiveUnboundedTravelingWave s c (Φ φ₀) ∧
        Tendsto (fun ξ ↦ deriv (Φ φ₀) ξ / Φ φ₀ ξ) atBot (𝓝 (asympSlopeMinus c s))) ∧
      (∀ φ₁ > 0, ∀ φ₂ > 0, φ₁ ≠ φ₂ → ∀ τ : ℝ, ∃ ξ : ℝ, Φ φ₂ ξ ≠ Φ φ₁ (ξ + τ)) :=
  ⟨fun φ₀ ξ ↦ (planarSol c s hs (φ₀, asympSlopePlus c s * φ₀) ξ).1,
    fun _ hφ₀ ↦ ⟨isPositiveUnboundedTravelingWave_boundaryOrbit hs hc.le hφ₀,
      boundaryOrbit_tendsto_asympSlopeMinus hs hc.le hφ₀⟩,
    fun _ hφ₁ _ _ hne τ ↦ boundaryOrbit_not_translate hs hc.le hφ₁ hne τ⟩

/-- **Minimal speed and classification of positive unbounded waves**:
for `s > 0`, `minimalSpeed s = 2 / √s > 0` separates:
(i) `0 < c < c_*`: no positive unbounded traveling waves exist;
(ii) `c = c_*`: a continuum of pairwise non-translate positive unbounded waves exists, all sharing
the single asymptotic type `E_3 → E_0` (`slope → -1 / √s`);
(iii) `c > c_*`: every positive unbounded wave has asymptotic slope `M_-` (`E_1`) or `M_+`
(`E_2`), there is a continuum of pairwise non-translate `E_1 → E_0` waves, and a unique
`E_2 → E_0` wave modulo translation. -/
theorem minimal_speed_positive_unbounded_waves {s : ℝ} (hs : 0 < s) :
    0 < minimalSpeed s ∧ minimalSpeed s = 2 / Real.sqrt s ∧
    (∀ c ∈ Ioo 0 (minimalSpeed s), ¬ ∃ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ) ∧
    ((∃ Φ : ℝ → ℝ → ℝ,
        (∀ φ₀ > 0, IsPositiveUnboundedTravelingWave s (minimalSpeed s) (Φ φ₀) ∧
          Tendsto (fun ξ ↦ deriv (Φ φ₀) ξ / Φ φ₀ ξ) atBot (𝓝 (-1 / Real.sqrt s))) ∧
        (∀ φ₁ > 0, ∀ φ₂ > 0, φ₁ ≠ φ₂ → ∀ τ : ℝ, ∃ ξ : ℝ, Φ φ₂ ξ ≠ Φ φ₁ (ξ + τ))) ∧
      ∀ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s (minimalSpeed s) φ →
        Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (-1 / Real.sqrt s))) ∧
    (∀ c : ℝ, minimalSpeed s < c →
      (∀ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ →
        Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopeMinus c s)) ∨
        Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopePlus c s))) ∧
      (∃ Φ : ℝ → ℝ → ℝ,
        (∀ φ₀ > 0, IsPositiveUnboundedTravelingWave s c (Φ φ₀) ∧
          Tendsto (fun ξ ↦ deriv (Φ φ₀) ξ / Φ φ₀ ξ) atBot (𝓝 (asympSlopeMinus c s))) ∧
        (∀ φ₁ > 0, ∀ φ₂ > 0, φ₁ ≠ φ₂ → ∀ τ : ℝ, ∃ ξ : ℝ, Φ φ₂ ξ ≠ Φ φ₁ (ξ + τ))) ∧
      (∃ φ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c φ ∧
        Tendsto (fun ξ ↦ deriv φ ξ / φ ξ) atBot (𝓝 (asympSlopePlus c s)) ∧
        ∀ ψ : ℝ → ℝ, IsPositiveUnboundedTravelingWave s c ψ →
          Tendsto (fun ξ ↦ deriv ψ ξ / ψ ξ) atBot (𝓝 (asympSlopePlus c s)) →
          ∃ τ : ℝ, ∀ ξ : ℝ, ψ ξ = φ (ξ + τ))) :=
  ⟨minimalSpeed_pos hs, minimalSpeed_def s,
    fun _ hc ↦ no_positive_unbounded_waves_of_lt_minimalSpeed hc.1 hs hc.2,
    exists_continuum_positive_unbounded_waves_at_critical hs,
    fun _ hc ↦ ⟨fun _ hφ ↦ isPositiveUnboundedTravelingWave_slope_mem hs hc.le hφ,
      exists_continuum_type1_waves_of_gt_minimalSpeed hs hc,
      exists_unique_mod_translate_type2_of_gt_minimalSpeed hs hc⟩⟩

end MainTheorem

end Papers.arxiv_2605_07198
