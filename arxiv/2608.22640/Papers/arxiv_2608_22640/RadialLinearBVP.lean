module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Li, Mykhailo Potomkin, "Kinetics of an
   Expanding Bacterial Colony: Continuum Modeling and Analysis", arXiv:2608.22640 (v1),
   https://arxiv.org/abs/2608.22640. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22640.RadialFluxBounds

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.ProjIcc

/-!
# Auxiliary Linear Radial Boundary-Value Problem and Boundary Flux Regularity

Well-posedness and uniform `C¹([0, 1])` a priori estimates for the linear radial boundary-value
problem `(r u'(r))' = r (a(r) u(r) + F(r))` on `(0, 1)` with `u'(0) = 0` and `u(1) = 0`, together
with `C¹` differentiability of the rescaled radial boundary flux `R ↦ ĉ_R'(1)` on `(0, ∞)`
(`arXiv:2608.22640v1`).

## Main declarations

* `IsRadialLinearBVPSol`, `radialLinearBoundConst`, `radialLinearBVPSol`: solution predicate,
  uniform `C¹` stability constant, and canonical solution operator for the linear radial BVP on
  `[0, 1]`.
* `abs_le_of_isRadialLinearBVPSol`, `abs_derivWithin_le_of_isRadialLinearBVPSol`,
  `c1_bound_of_isRadialLinearBVPSol`, `isRadialLinearBVPSol_unique`: maximum principle, `C¹`
  estimate, and `[0, 1]`-uniqueness.
* `isRadialLinearBVPSol_radialLinearBVPSol`, `existsUnique_isRadialLinearBVPSol_of_continuousOn`,
  `existsUnique_isRadialLinearBVPSol`: existence, uniqueness, and uniform `C¹` estimate under
  `ContinuousOn` and `ContDiffOn ℝ 1` hypotheses.
* `monodRateDeriv`, `radialUnitSensitivity`, `hasDerivAt_radialUnitSol_radius`,
  `hasDerivAt_derivWithin_radialUnitSol_one`, `contDiffOn_derivWithin_radialUnitSol_one`:
  radius-sensitivity BVP `v_R = ∂_R ĉ_R` and `C¹((0, ∞))` regularity of `R ↦ ĉ_R'(1)`.

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  - Section 4.4 (`\label{lemma:aux-existence}`, lines 4236–4291): `IsRadialLinearBVPSol`,
    `radialLinearBoundConst`, `radialLinearBVPSol`, `c1_bound_of_isRadialLinearBVPSol`,
    `existsUnique_isRadialLinearBVPSol`.
  - Section 4.4 (`\label{s4:problem-for-c_hat}`, lines 4350–4447): `monodRateDeriv`,
    `radialUnitSensitivity`, `radialUnitSol_c1_lipschitz`,
    `hasDerivAt_radialUnitSol_radius`, `hasDerivAt_derivWithin_radialUnitSol_one`,
    `contDiffOn_derivWithin_radialUnitSol_one`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff NNReal

namespace Papers.arxiv_2608_22640

/-! ### Supremum helpers on `[0, 1]` and linear radial BVP specification -/

private lemma bddAbove_abs_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    BddAbove ((fun r ↦ |g r|) '' Icc 0 1) :=
  (isCompact_Icc.image_of_continuousOn hg.norm).bddAbove

private lemma le_sSup_abs_image_Icc {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc 0 1) : |g s| ≤ sSup ((fun r ↦ |g r|) '' Icc 0 1) :=
  le_csSup (bddAbove_abs_image_Icc hg) ⟨s, hs, rfl⟩

private lemma sSup_abs_image_Icc_nonneg {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    0 ≤ sSup ((fun r ↦ |g r|) '' Icc 0 1) :=
  (abs_nonneg (g 0)).trans (le_sSup_abs_image_Icc hg ⟨le_rfl, zero_le_one⟩)

private lemma sSup_abs_image_Icc_le {g : ℝ → ℝ} {M : ℝ} (h : ∀ s ∈ Icc 0 1, |g s| ≤ M) :
    sSup ((fun r ↦ |g r|) '' Icc 0 1) ≤ M :=
  csSup_le ⟨|g 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨s, hs, hval⟩ ↦ hval ▸ h s hs

/-- Solution predicate for the linear radial boundary-value problem
`(r u'(r))' = r (a(r) u(r) + F(r))` on `(0, 1)` with `u ∈ C²([0, 1])`, `u'(0) = 0`, and
`u(1) = 0`. -/
def IsRadialLinearBVPSol (a F u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (Icc 0 1) ∧
    (∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin u (Icc 0 1) r) s = s * (a s * u s + F s)) ∧
    derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0

/-- Unfolds `IsRadialLinearBVPSol`. -/
theorem isRadialLinearBVPSol_def (a F u : ℝ → ℝ) :
    IsRadialLinearBVPSol a F u = (ContDiffOn ℝ 2 u (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin u (Icc 0 1) r) s = s * (a s * u s + F s)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0) := by rfl

/-- Equivalence form of `IsRadialLinearBVPSol`. -/
theorem isRadialLinearBVPSol_iff {a F u : ℝ → ℝ} :
    IsRadialLinearBVPSol a F u ↔ ContDiffOn ℝ 2 u (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin u (Icc 0 1) r) s = s * (a s * u s + F s)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0 := by rfl

private lemma deriv_mul_derivWithin_eq_deriv_mul_deriv {u : ℝ → ℝ} {s : ℝ} (hs : s ∈ Ioo 0 1) :
    deriv (fun r ↦ r * derivWithin u (Icc 0 1) r) s = deriv (fun r ↦ r * deriv u r) s :=
  Filter.EventuallyEq.deriv_eq <| eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]

/-- Characterization of `IsRadialLinearBVPSol` using `deriv u` on `(0, 1)`. -/
theorem isRadialLinearBVPSol_iff_deriv {a F u : ℝ → ℝ} :
    IsRadialLinearBVPSol a F u ↔ ContDiffOn ℝ 2 u (Icc 0 1) ∧
      (∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * deriv u r) s = s * (a s * u s + F s)) ∧
      derivWithin u (Icc 0 1) 0 = 0 ∧ u 1 = 0 := by
  rw [isRadialLinearBVPSol_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ forall₂_congr fun s hs ↦ ?_
  rw [deriv_mul_derivWithin_eq_deriv_mul_deriv hs]

private lemma hasDerivAt_mul_derivWithin_of_contDiffOn_two {u : ℝ → ℝ}
    (hu₂ : ContDiffOn ℝ 2 u (Icc 0 1)) {s : ℝ} (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun r ↦ r * derivWithin u (Icc 0 1) r)
      (deriv (fun r ↦ r * derivWithin u (Icc 0 1) r) s) s := by
  have hu_open : ContDiffOn ℝ 2 u (Ioo 0 1) := hu₂.mono Ioo_subset_Icc_self
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo] at hu_open
  have hd_u : DifferentiableAt ℝ (deriv u) s :=
    (hu_open.2.2.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioo.mem_nhds hs)
  have hev : (fun r ↦ r * derivWithin u (Icc 0 1) r) =ᶠ[𝓝 s] fun r ↦ r * deriv u r :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]
  rw [deriv_mul_derivWithin_eq_deriv_mul_deriv hs]
  exact ((hasDerivAt_id' s).mul hd_u.hasDerivAt).differentiableAt.hasDerivAt.congr_of_eventuallyEq
    hev

private lemma derivWithin_linear_comb {u₁ u₂ : ℝ → ℝ} (hu₁ : ContDiffOn ℝ 2 u₁ (Icc 0 1))
    (hu₂ : ContDiffOn ℝ 2 u₂ (Icc 0 1)) (c₁ c₂ : ℝ) {r : ℝ} (hr : r ∈ Icc 0 1) :
    derivWithin (fun x ↦ c₁ * u₁ x + c₂ * u₂ x) (Icc 0 1) r =
      c₁ * derivWithin u₁ (Icc 0 1) r + c₂ * derivWithin u₂ (Icc 0 1) r := by
  have hd₁ := ((hu₁.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt
  have hd₂ := ((hu₂.of_le one_le_two).differentiableOn one_ne_zero r hr).hasDerivWithinAt
  exact ((hd₁.const_mul c₁).add (hd₂.const_mul c₂)).derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)

private lemma isRadialLinearBVPSol_linear_comb {a G₁ G₂ F u₁ u₂ : ℝ → ℝ} (c₁ c₂ : ℝ)
    (hu₁ : ContDiffOn ℝ 2 u₁ (Icc 0 1)) (hu₂ : ContDiffOn ℝ 2 u₂ (Icc 0 1))
    (hode₁ : ∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin u₁ (Icc 0 1) r) s = s * G₁ s)
    (hode₂ : ∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin u₂ (Icc 0 1) r) s = s * G₂ s)
    (h0₁ : derivWithin u₁ (Icc 0 1) 0 = 0) (h0₂ : derivWithin u₂ (Icc 0 1) 0 = 0)
    (h1 : c₁ * u₁ 1 + c₂ * u₂ 1 = 0)
    (hF : ∀ s ∈ Ioo 0 1, c₁ * G₁ s + c₂ * G₂ s = a s * (c₁ * u₁ s + c₂ * u₂ s) + F s) :
    IsRadialLinearBVPSol a F (fun x ↦ c₁ * u₁ x + c₂ * u₂ x) := by
  refine ⟨(hu₁.const_smul c₁).add (hu₂.const_smul c₂), fun s hs ↦ ?_, ?_, h1⟩
  · have hd₁ := hasDerivAt_mul_derivWithin_of_contDiffOn_two hu₁ hs
    have hd₂ := hasDerivAt_mul_derivWithin_of_contDiffOn_two hu₂ hs
    have hev : (fun r ↦ r * derivWithin (fun x ↦ c₁ * u₁ x + c₂ * u₂ x) (Icc 0 1) r) =ᶠ[𝓝 s]
        fun r ↦ c₁ * (r * derivWithin u₁ (Icc 0 1) r) + c₂ * (r * derivWithin u₂ (Icc 0 1) r) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
        rw [derivWithin_linear_comb hu₁ hu₂ c₁ c₂ (Ioo_subset_Icc_self hr)]; ring
    rw [(((hd₁.const_mul c₁).add (hd₂.const_mul c₂)).congr_of_eventuallyEq hev).deriv,
      hode₁ s hs, hode₂ s hs, ← mul_assoc, ← mul_assoc]
    have hFs := hF s hs; linear_combination s * hFs
  · rw [derivWithin_linear_comb hu₁ hu₂ c₁ c₂ ⟨le_rfl, zero_le_one⟩, h0₁, h0₂]; ring

/-! ### Maximum principle, `C¹([0, 1])` Schauder-type bound, and uniqueness -/

private lemma nonneg_of_subsol_Icc_unit {v : ℝ → ℝ} (hv₂ : ContDiffOn ℝ 2 v (Icc 0 1))
    (hv1 : 0 ≤ v 1)
    (hneg : ∀ s ∈ Ioo 0 1, v s < 0 → deriv (fun r ↦ r * derivWithin v (Icc 0 1) r) s < 0) :
    ∀ s ∈ Icc 0 1, 0 ≤ v s := by
  have hv_cont : ContinuousOn v (Icc 0 1) := hv₂.continuousOn
  obtain ⟨r₀, hr₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, zero_le_one⟩ hv_cont
  suffices h0 : 0 ≤ v r₀ from fun s hs ↦ h0.trans (isMinOn_iff.mp hmin s hs)
  by_contra! hlt
  have hr₀_lt : r₀ < 1 := lt_of_le_of_ne hr₀.2 (by rintro rfl; linarith)
  let m : ℝ → ℝ := fun s ↦ s * derivWithin v (Icc 0 1) s
  have hm_cont : ContinuousOn m (Icc 0 1) := continuousOn_id.mul
    ((hv₂.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)
  have hm₀ : m r₀ = 0 := by
    rcases eq_or_lt_of_le hr₀.1 with rfl | hr₀_pos; · simp [m]
    have hd0 : deriv v r₀ = 0 := (hmin.isLocalMin (Icc_mem_nhds hr₀_pos hr₀_lt)).deriv_eq_zero
    simp [m, derivWithin_of_mem_nhds (Icc_mem_nhds hr₀_pos hr₀_lt), hd0]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hv_cont r₀ hr₀).eventually (gt_mem_nhds hlt))
  let δ : ℝ := r₀ + min (1 - r₀) ε / 2
  have hδ_gt : r₀ < δ := by dsimp [δ]; linarith [lt_min (sub_pos.mpr hr₀_lt) hε]
  have hδ_lt : δ < 1 := by dsimp [δ]; linarith [min_le_left (1 - r₀) ε]
  have hsub : Icc r₀ δ ⊆ Icc 0 1 := Icc_subset_Icc hr₀.1 hδ_lt.le
  have hv_neg : ∀ s ∈ Icc r₀ δ, v s < 0 := fun s hs ↦ hball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
    dsimp [δ] at hs; linarith [hs.2, min_le_right (1 - r₀) ε], hsub hs⟩
  have hm_anti : StrictAntiOn m (Icc r₀ δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₀ δ) (hm_cont.mono hsub) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    exact hneg s ⟨lt_of_le_of_lt hr₀.1 hs.1, lt_trans hs.2 hδ_lt⟩
      (hv_neg s (Ioo_subset_Icc_self hs))
  have hv_anti : StrictAntiOn v (Icc r₀ δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc r₀ δ) (hv_cont.mono hsub) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    have hs_Ioo : s ∈ Ioo 0 1 := ⟨lt_of_le_of_lt hr₀.1 hs.1, lt_trans hs.2 hδ_lt⟩
    have hms : m s < 0 := hm₀ ▸ hm_anti ⟨le_rfl, hδ_gt.le⟩ (Ioo_subset_Icc_self hs) hs.1
    dsimp [m] at hms; rw [derivWithin_of_mem_nhds (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)] at hms
    nlinarith [hs_Ioo.1]
  exact not_lt_of_ge (isMinOn_iff.mp hmin δ (hsub ⟨hδ_gt.le, le_rfl⟩))
    (hv_anti ⟨le_rfl, hδ_gt.le⟩ ⟨hδ_gt.le, le_rfl⟩ hδ_gt)

/-- Explicit uniform `C¹` stability constant `a₀⁻¹ + ‖a‖_{C([0, 1])} a₀⁻¹ + 1` for the linear
radial BVP on `[0, 1]`. -/
def radialLinearBoundConst (a : ℝ → ℝ) (a₀ : ℝ) : ℝ :=
  a₀⁻¹ + sSup ((fun r ↦ |a r|) '' Icc 0 1) * a₀⁻¹ + 1

/-- Unfolds `radialLinearBoundConst`. -/
theorem radialLinearBoundConst_def (a : ℝ → ℝ) (a₀ : ℝ) :
    radialLinearBoundConst a a₀ = a₀⁻¹ + sSup ((fun r ↦ |a r|) '' Icc 0 1) * a₀⁻¹ + 1 := by rfl

/-- Positivity `0 < radialLinearBoundConst a a₀` for `0 < a₀` and `ContinuousOn a (Icc 0 1)`. -/
theorem radialLinearBoundConst_pos {a : ℝ → ℝ} {a₀ : ℝ} (ha : ContinuousOn a (Icc 0 1))
    (ha₀ : 0 < a₀) : 0 < radialLinearBoundConst a a₀ := by
  rw [radialLinearBoundConst_def]
  have := sSup_abs_image_Icc_nonneg ha
  positivity

private lemma le_div_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hF : ContinuousOn F (Icc 0 1)) (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s)
    (hu : IsRadialLinearBVPSol a F u) :
    ∀ s ∈ Icc 0 1, u s ≤ a₀⁻¹ * sSup ((fun r ↦ |F r|) '' Icc 0 1) := by
  let K : ℝ := a₀⁻¹ * sSup ((fun r ↦ |F r|) '' Icc 0 1)
  have hK : 0 ≤ K := mul_nonneg (inv_nonneg.mpr ha₀.le) (sSup_abs_image_Icc_nonneg hF)
  let v : ℝ → ℝ := fun r ↦ 1 * K + (-1) * u r
  have hv : ∀ s ∈ Icc 0 1, 0 ≤ v s := by
    refine nonneg_of_subsol_Icc_unit ((contDiffOn_const.const_smul (1 : ℝ)).add
      (hu.1.const_smul (-1 : ℝ))) (by simp [v, hu.2.2.2, hK]) fun s hs hvs ↦ ?_
    have hev : (fun r ↦ r * derivWithin v (Icc 0 1) r) =ᶠ[𝓝 s]
        fun r ↦ -(r * derivWithin u (Icc 0 1) r) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr ↦ by
        have hdv := derivWithin_linear_comb (u₁ := fun _ ↦ K) contDiffOn_const hu.1 1 (-1)
          (Ioo_subset_Icc_self hr)
        have hdc : derivWithin (fun _ : ℝ ↦ K) (Icc 0 1) r = 0 :=
          (hasDerivWithinAt_const r (Icc 0 1) K).derivWithin
            (uniqueDiffOn_Icc zero_lt_one r (Ioo_subset_Icc_self hr))
        dsimp [v]; rw [hdv, hdc]; ring
    have hd_u := hasDerivAt_mul_derivWithin_of_contDiffOn_two hu.1 hs
    rw [((hd_u.neg).congr_of_eventuallyEq hev).deriv, hu.2.1 s hs]
    have hus : K < u s := by dsimp [v] at hvs; linarith
    have has : a₀ ≤ a s := ha_ge s (Ioo_subset_Icc_self hs)
    have hFs : -sSup ((fun r ↦ |F r|) '' Icc 0 1) ≤ F s :=
      neg_le_of_abs_le (le_sSup_abs_image_Icc hF (Ioo_subset_Icc_self hs))
    have haK : a₀ * K = sSup ((fun r ↦ |F r|) '' Icc 0 1) := mul_inv_cancel_left₀ ha₀.ne' _
    have hpos : 0 < a s * u s + F s := by
      have h1 : a₀ * K < a₀ * u s := mul_lt_mul_of_pos_left hus ha₀
      have h2 : a₀ * u s ≤ a s * u s := mul_le_mul_of_nonneg_right has (hK.trans hus.le)
      linarith
    nlinarith [hs.1]
  intro s hs; have := hv s hs; dsimp [v, K] at this; linarith

/-- Uniform `C⁰` maximum-principle bound `|u(s)| ≤ a₀⁻¹ * sup_{[0, 1]} |F|` for any solution of
`IsRadialLinearBVPSol a F u`. -/
theorem abs_le_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hF : ContinuousOn F (Icc 0 1)) (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s)
    (hu : IsRadialLinearBVPSol a F u) {s : ℝ} (hs : s ∈ Icc 0 1) :
    |u s| ≤ a₀⁻¹ * sSup ((fun r ↦ |F r|) '' Icc 0 1) := by
  have hneg_sol : IsRadialLinearBVPSol a (fun r ↦ -F r) (fun r ↦ -u r) := by
    simpa using isRadialLinearBVPSol_linear_comb (G₂ := fun _ ↦ 0) (u₂ := fun _ ↦ 0) (-1) 0
      hu.1 contDiffOn_const hu.2.1 (fun r _ ↦ by simp) hu.2.2.1 (by simp) (by simp [hu.2.2.2])
      (fun r _ ↦ by ring)
  have heq_sup : sSup ((fun r ↦ |-F r|) '' Icc 0 1) = sSup ((fun r ↦ |F r|) '' Icc 0 1) := by
    congr 1; ext y; simp [abs_neg]
  have h1 := le_div_of_isRadialLinearBVPSol ha₀ hF ha_ge hu s hs
  have h2 := le_div_of_isRadialLinearBVPSol (F := fun r ↦ -F r) ha₀ hF.neg ha_ge hneg_sol s hs
  rw [heq_sup] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma mul_derivWithin_eq_integral_of_isRadialLinearBVPSol {a F u : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    (hu : IsRadialLinearBVPSol a F u) {s : ℝ} (hs : s ∈ Icc 0 1) :
    s * derivWithin u (Icc 0 1) s = ∫ r in (0 : ℝ)..s, r * (a r * u r + F r) := by
  let m : ℝ → ℝ := fun r ↦ r * derivWithin u (Icc 0 1) r
  have hm_cont : ContinuousOn m (Icc 0 s) := (continuousOn_id.mul
    ((hu.1.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl)).mono
    (Icc_subset_Icc_right hs.2)
  have hf_cont : ContinuousOn (fun r ↦ r * (a r * u r + F r)) (Icc 0 s) :=
    (continuousOn_id.mul ((ha.mul hu.1.continuousOn).add hF)).mono (Icc_subset_Icc_right hs.2)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hm_cont
    (fun r hr ↦ by
      have hr1 : r ∈ Ioo 0 1 := ⟨hr.1, hr.2.trans_le hs.2⟩
      exact (hu.2.1 r hr1) ▸ hasDerivAt_mul_derivWithin_of_contDiffOn_two hu.1 hr1)
    (hf_cont.intervalIntegrable_of_Icc (μ := volume) hs.1)
  dsimp [m] at hftc; linarith

/-- Uniform derivative bound `|u'(s)| ≤ (sup_{[0, 1]} |a| * a₀⁻¹ + 1) * sup_{[0, 1]} |F|` on
`[0, 1]` for any solution of `IsRadialLinearBVPSol a F u`. -/
theorem abs_derivWithin_le_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContinuousOn a (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) (hu : IsRadialLinearBVPSol a F u) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    |derivWithin u (Icc 0 1) s| ≤
      (sSup ((fun r ↦ |a r|) '' Icc 0 1) * a₀⁻¹ + 1) * sSup ((fun r ↦ |F r|) '' Icc 0 1) := by
  let Ma := sSup ((fun r ↦ |a r|) '' Icc 0 1)
  let MF := sSup ((fun r ↦ |F r|) '' Icc 0 1)
  have hMa : 0 ≤ Ma := sSup_abs_image_Icc_nonneg ha
  have hMF : 0 ≤ MF := sSup_abs_image_Icc_nonneg hF
  rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
  · rw [hu.2.2.1, abs_zero]; positivity
  · have hint := mul_derivWithin_eq_integral_of_isRadialLinearBVPSol ha hF hu hs
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := s)
      (f := fun r ↦ r * (a r * u r + F r)) (C := s * ((Ma * a₀⁻¹ + 1) * MF)) fun r hr ↦ by
        rw [uIoc_of_le hs.1] at hr
        have hr_Icc : r ∈ Icc 0 1 := ⟨hr.1.le, hr.2.trans hs.2⟩
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
        have hau : |a r * u r + F r| ≤ (Ma * a₀⁻¹ + 1) * MF := by
          calc |a r * u r + F r| ≤ |a r| * |u r| + |F r| := by
                simpa [abs_mul] using abs_add_le (a r * u r) (F r)
            _ ≤ Ma * (a₀⁻¹ * MF) + MF := add_le_add
                (mul_le_mul (le_sSup_abs_image_Icc ha hr_Icc)
                  (abs_le_of_isRadialLinearBVPSol ha₀ hF ha_ge hu hr_Icc) (abs_nonneg _) hMa)
                (le_sSup_abs_image_Icc hF hr_Icc)
            _ = (Ma * a₀⁻¹ + 1) * MF := by ring
        exact mul_le_mul hr.2 hau (abs_nonneg _) hs_pos.le
    rw [Real.norm_eq_abs, ← hint, abs_mul, sub_zero, abs_of_pos hs_pos] at hnorm
    have hle1 : s * ((Ma * a₀⁻¹ + 1) * MF) * s ≤ s * ((Ma * a₀⁻¹ + 1) * MF) := by
      have : s * ((Ma * a₀⁻¹ + 1) * MF) * s = (s * ((Ma * a₀⁻¹ + 1) * MF)) * s := by ring
      rw [this]; exact mul_le_of_le_one_right (by positivity) hs.2
    nlinarith [hnorm.trans hle1]

/-- Supremum `C⁰([0, 1])` bound `sup_{[0, 1]} |u| ≤ a₀⁻¹ * sup_{[0, 1]} |F|` for any solution of
`IsRadialLinearBVPSol a F u`. -/
theorem sSup_abs_le_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hF : ContinuousOn F (Icc 0 1)) (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s)
    (hu : IsRadialLinearBVPSol a F u) :
    sSup ((fun r ↦ |u r|) '' Icc 0 1) ≤ a₀⁻¹ * sSup ((fun r ↦ |F r|) '' Icc 0 1) :=
  sSup_abs_image_Icc_le fun _ hs ↦ abs_le_of_isRadialLinearBVPSol ha₀ hF ha_ge hu hs

/-- Supremum derivative bound `sup_{[0, 1]} |u'| ≤ (sup_{[0, 1]} |a| * a₀⁻¹ + 1) * sup_{[0, 1]} |F|`
for any solution of `IsRadialLinearBVPSol a F u`. -/
theorem sSup_abs_derivWithin_le_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContinuousOn a (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) (hu : IsRadialLinearBVPSol a F u) :
    sSup ((fun r ↦ |derivWithin u (Icc 0 1) r|) '' Icc 0 1) ≤
      (sSup ((fun r ↦ |a r|) '' Icc 0 1) * a₀⁻¹ + 1) * sSup ((fun r ↦ |F r|) '' Icc 0 1) :=
  sSup_abs_image_Icc_le fun _ hs ↦ abs_derivWithin_le_of_isRadialLinearBVPSol ha₀ ha hF ha_ge hu hs

/-- Uniform `C¹([0, 1])` estimate `|u(s)| + |u'(s)| ≤ C(a, a₀) * sup_{[0, 1]} |F|` for any
solution of `IsRadialLinearBVPSol a F u`. -/
theorem c1_bound_of_isRadialLinearBVPSol {a F u : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContinuousOn a (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) (hu : IsRadialLinearBVPSol a F u) {s : ℝ}
    (hs : s ∈ Icc 0 1) :
    |u s| + |derivWithin u (Icc 0 1) s| ≤
      radialLinearBoundConst a a₀ * sSup ((fun r ↦ |F r|) '' Icc 0 1) := by
  have h0 := abs_le_of_isRadialLinearBVPSol ha₀ hF ha_ge hu hs
  have h1 := abs_derivWithin_le_of_isRadialLinearBVPSol ha₀ ha hF ha_ge hu hs
  rw [radialLinearBoundConst_def]; linarith

/-- Any two solutions of `IsRadialLinearBVPSol a F` coincide on `[0, 1]`. -/
theorem isRadialLinearBVPSol_unique {a F u₁ u₂ : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) (hu₁ : IsRadialLinearBVPSol a F u₁)
    (hu₂ : IsRadialLinearBVPSol a F u₂) : EqOn u₁ u₂ (Icc 0 1) := fun s hs ↦ by
  have hdiff : IsRadialLinearBVPSol a (fun _ ↦ 0) (fun r ↦ u₁ r - u₂ r) := by
    simpa [sub_eq_add_neg] using isRadialLinearBVPSol_linear_comb 1 (-1) hu₁.1 hu₂.1 hu₁.2.1
      hu₂.2.1 hu₁.2.2.1 hu₂.2.2.1 (by simp [hu₁.2.2.2, hu₂.2.2.2]) (fun r _ ↦ by ring)
  have h0 := abs_le_of_isRadialLinearBVPSol ha₀ continuousOn_const ha_ge hdiff hs
  have hsup0 : sSup ((fun r : ℝ ↦ |(0 : ℝ)|) '' Icc 0 1) ≤ 0 :=
    sSup_abs_image_Icc_le fun _ _ ↦ by simp
  have : |u₁ s - u₂ s| ≤ 0 := h0.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hsup0)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-! ### Bielecki contraction construction of `radialLinearBVPSol` -/

private abbrev linBox : Set ℝ := Icc (-2) 2
private lemma linBox_le : (-2 : ℝ) ≤ 2 := by norm_num

private def linUnweight (M : ℝ) (w : C(linBox, ℝ)) (x : ℝ) : ℝ :=
  Real.exp (M * x ^ 2) * IccExtend linBox_le w x
private lemma continuous_linUnweight (M : ℝ) (w : C(linBox, ℝ)) : Continuous (linUnweight M w) :=
  (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2))).mul
    (continuous_IccExtend_iff.mpr w.continuous)
private def linQ (M : ℝ) (A G : ℝ → ℝ) (w : C(linBox, ℝ)) (ρ : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..1, τ * (A (ρ * τ) * linUnweight M w (ρ * τ) + G (ρ * τ))
private lemma continuous_linQ (M : ℝ) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G)
    (w : C(linBox, ℝ)) : Continuous (linQ M A G w) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_snd.mul (((hA.comp (continuous_fst.mul continuous_snd)).mul
      ((continuous_linUnweight M w).comp (continuous_fst.mul continuous_snd))).add
        (hG.comp (continuous_fst.mul continuous_snd)))) 0 1
private def linSlope (M : ℝ) (A G : ℝ → ℝ) (w : C(linBox, ℝ)) (ρ : ℝ) : ℝ :=
  ρ * linQ M A G w ρ
private lemma continuous_linSlope (M : ℝ) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G)
    (w : C(linBox, ℝ)) : Continuous (linSlope M A G w) :=
  continuous_id.mul (continuous_linQ M hA hG w)
private def linRaw (M : ℝ) (A G : ℝ → ℝ) (b : ℝ) (w : C(linBox, ℝ)) (r : ℝ) : ℝ :=
  b + ∫ ρ in (0 : ℝ)..r, linSlope M A G w ρ
private lemma hasDerivAt_linRaw (M : ℝ) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G)
    (b : ℝ) (w : C(linBox, ℝ)) (r : ℝ) : HasDerivAt (linRaw M A G b w) (linSlope M A G w r) r :=
  (intervalIntegral.integral_hasDerivAt_right ((continuous_linSlope M hA hG w).intervalIntegrable
    0 r) ((continuous_linSlope M hA hG w).stronglyMeasurableAtFilter volume (𝓝 r))
    (continuous_linSlope M hA hG w).continuousAt).const_add b
private lemma continuous_linRaw (M : ℝ) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G)
    (b : ℝ) (w : C(linBox, ℝ)) : Continuous (linRaw M A G b w) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_linRaw M hA hG b w r).continuousAt
private def linOp (M : ℝ) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G) (b : ℝ)
    (w : C(linBox, ℝ)) : C(linBox, ℝ) :=
  ⟨fun r ↦ Real.exp (-(M * (r : ℝ) ^ 2)) * linRaw M A G b w r,
    (Real.continuous_exp.comp (continuous_const.mul (continuous_subtype_val.pow 2)).neg).mul
      ((continuous_linRaw M hA hG b w).comp continuous_subtype_val)⟩

private lemma integral_mul_exp_const_sq (M a b : ℝ) :
    (∫ ρ in a..b, M * ρ * Real.exp (M * ρ ^ 2)) =
      Real.exp (M * b ^ 2) / 2 - Real.exp (M * a ^ 2) / 2 := by
  have hd : ∀ ρ : ℝ, HasDerivAt (fun s ↦ Real.exp (M * s ^ 2) / 2)
      (M * ρ * Real.exp (M * ρ ^ 2)) ρ := fun ρ ↦
    (((hasDerivAt_id' ρ).pow 2 |>.const_mul M).exp.div_const 2).congr_deriv (by dsimp; ring)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ρ _ ↦ hd ρ)
    (((continuous_const.mul continuous_id).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2)))).intervalIntegrable a b)

private lemma contractingWith_linOp {M : ℝ} (hM : 0 < M) {A G : ℝ → ℝ} (hA : Continuous A)
    (hG : Continuous G) (hA_le : ∀ x, |A x| ≤ M) (b : ℝ) :
    ContractingWith (1 / 2 : ℝ≥0) (linOp M hA hG b) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
  simp only [dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun ⟨r, hr⟩ ↦ ?_
  simp only [ContinuousMap.sub_apply, linOp, ContinuousMap.coe_mk, Real.norm_eq_abs, ← mul_sub,
    linRaw, add_sub_add_left_eq_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  rw [← intervalIntegral.integral_sub ((continuous_linSlope M hA hG w₁).intervalIntegrable 0 r)
    ((continuous_linSlope M hA hG w₂).intervalIntegrable 0 r)]
  have hslope_le : ∀ ρ ∈ linBox, |linSlope M A G w₁ ρ - linSlope M A G w₂ ρ| ≤
      (M * |ρ| * Real.exp (M * ρ ^ 2)) * ‖w₁ - w₂‖ := fun ρ hρ ↦ by
    have hc (w : C(linBox, ℝ)) :
        Continuous fun τ : ℝ ↦ τ * (A (ρ * τ) * linUnweight M w (ρ * τ) + G (ρ * τ)) :=
      continuous_id.mul (((hA.comp (continuous_const.mul continuous_id)).mul
        ((continuous_linUnweight M w).comp (continuous_const.mul continuous_id))).add
          (hG.comp (continuous_const.mul continuous_id)))
    dsimp [linSlope, linQ]
    rw [← mul_sub, abs_mul, ← intervalIntegral.integral_sub ((hc w₁).intervalIntegrable 0 1)
      ((hc w₂).intervalIntegrable 0 1), show M * |ρ| * Real.exp (M * ρ ^ 2) * ‖w₁ - w₂‖ =
        |ρ| * (M * Real.exp (M * ρ ^ 2) * ‖w₁ - w₂‖) by ring]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ρ)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M * Real.exp (M * ρ ^ 2) * ‖w₁ - w₂‖)
      (f := fun τ ↦ τ * (A (ρ * τ) * linUnweight M w₁ (ρ * τ) + G (ρ * τ)) -
        τ * (A (ρ * τ) * linUnweight M w₂ (ρ * τ) + G (ρ * τ))) fun τ hτ ↦ by
        rw [uIoc_of_le zero_le_one] at hτ
        have hmem : ρ * τ ∈ linBox :=
          ⟨by nlinarith [hρ.1, hρ.2, hτ.1, hτ.2], by nlinarith [hρ.1, hρ.2, hτ.1, hτ.2]⟩
        have hrew : τ * (A (ρ * τ) * linUnweight M w₁ (ρ * τ) + G (ρ * τ)) -
            τ * (A (ρ * τ) * linUnweight M w₂ (ρ * τ) + G (ρ * τ)) =
            τ * A (ρ * τ) * Real.exp (M * (ρ * τ) ^ 2) * (w₁ ⟨ρ * τ, hmem⟩ - w₂ ⟨ρ * τ, hmem⟩) := by
          dsimp [linUnweight]
          rw [IccExtend_of_mem linBox_le w₁ hmem, IccExtend_of_mem linBox_le w₂ hmem]; ring
        rw [Real.norm_eq_abs, hrew, abs_mul, abs_mul, abs_mul, abs_of_pos hτ.1,
          abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (M * (ρ * τ) ^ 2) ≤ Real.exp (M * ρ ^ 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            (mul_pow ρ τ 2 ▸ mul_le_of_le_one_right (sq_nonneg ρ) (by nlinarith [hτ.1, hτ.2]))
            hM.le)
        have hτA : τ * |A (ρ * τ)| ≤ M := (mul_le_of_le_one_left (abs_nonneg _) hτ.2).trans
          (hA_le _)
        exact mul_le_mul (mul_le_mul hτA hexp (Real.exp_pos _).le hM.le)
          (ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨ρ * τ, hmem⟩) (abs_nonneg _) (by positivity)
    simpa [Real.norm_eq_abs] using hint
  have hg_cont : Continuous fun ρ : ℝ ↦ (M * |ρ| * Real.exp (M * ρ ^ 2)) * ‖w₁ - w₂‖ :=
    (((continuous_const.mul continuous_abs).mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2)))).mul continuous_const)
  have hint_bound : |∫ ρ in (0 : ℝ)..r, (linSlope M A G w₁ ρ - linSlope M A G w₂ ρ)| ≤
      (Real.exp (M * r ^ 2) / 2) * ‖w₁ - w₂‖ := by
    rcases le_or_gt 0 r with hr0 | hr0
    · have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr0
        (Eventually.of_forall fun ρ hρ ↦ Real.norm_eq_abs _ ▸
          hslope_le ρ ⟨by linarith [hr.1, hρ.1], by linarith [hr.2, hρ.2]⟩)
        (hg_cont.intervalIntegrable 0 r)
      have hcongr : (∫ ρ in (0 : ℝ)..r, (M * |ρ| * Real.exp (M * ρ ^ 2)) * ‖w₁ - w₂‖) =
          (∫ ρ in (0 : ℝ)..r, M * ρ * Real.exp (M * ρ ^ 2)) * ‖w₁ - w₂‖ := by
        rw [← intervalIntegral.integral_mul_const]; exact intervalIntegral.integral_congr fun ρ hρ ↦
          by rw [uIcc_of_le hr0] at hρ; rw [abs_of_nonneg hρ.1]
      rw [Real.norm_eq_abs, hcongr, integral_mul_exp_const_sq, zero_pow two_ne_zero, mul_zero,
        Real.exp_zero] at hle
      linarith [norm_nonneg (w₁ - w₂)]
    · rw [intervalIntegral.integral_symm, abs_neg]
      have hle := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hr0.le
        (Eventually.of_forall fun ρ hρ ↦ Real.norm_eq_abs _ ▸
          hslope_le ρ ⟨by linarith [hr.1, hρ.1], by linarith [hr.2, hρ.2]⟩)
        (hg_cont.intervalIntegrable r 0)
      have hcongr : (∫ ρ in r..0, (M * |ρ| * Real.exp (M * ρ ^ 2)) * ‖w₁ - w₂‖) =
          (-(∫ ρ in r..0, M * ρ * Real.exp (M * ρ ^ 2))) * ‖w₁ - w₂‖ := by
        rw [← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
        exact intervalIntegral.integral_congr fun ρ hρ ↦ by
          rw [uIcc_of_le hr0.le] at hρ; rw [abs_of_nonpos hρ.2]; ring
      rw [Real.norm_eq_abs, hcongr, integral_mul_exp_const_sq, zero_pow two_ne_zero, mul_zero,
        Real.exp_zero] at hle
      linarith [norm_nonneg (w₁ - w₂)]
  calc Real.exp (-(M * r ^ 2)) * |∫ ρ in (0 : ℝ)..r, (linSlope M A G w₁ ρ - linSlope M A G w₂ ρ)|
      ≤ Real.exp (-(M * r ^ 2)) * ((Real.exp (M * r ^ 2) / 2) * ‖w₁ - w₂‖) :=
        mul_le_mul_of_nonneg_left hint_bound (Real.exp_pos _).le
    _ = (1 / 2) * ‖w₁ - w₂‖ := by
        rw [← mul_assoc, show Real.exp (-(M * r ^ 2)) * (Real.exp (M * r ^ 2) / 2) =
          (Real.exp (-(M * r ^ 2)) * Real.exp (M * r ^ 2)) / 2 by ring, ← Real.exp_add,
          neg_add_cancel, Real.exp_zero]

private def linIVPSol {M : ℝ} (hM : 0 < M) {A G : ℝ → ℝ} (hA : Continuous A) (hG : Continuous G)
    (hA_le : ∀ x, |A x| ≤ M) (b : ℝ) : ℝ → ℝ :=
  linRaw M A G b (ContractingWith.fixedPoint (linOp M hA hG b)
    (contractingWith_linOp hM hA hG hA_le b))

private lemma linIVPSol_props {M : ℝ} (hM : 0 < M) {A G : ℝ → ℝ} (hA : Continuous A)
    (hG : Continuous G) (hA_le : ∀ x, |A x| ≤ M) (b : ℝ) :
    let y := linIVPSol hM hA hG hA_le b
    ContDiffOn ℝ 2 y (Icc 0 1) ∧ y 0 = b ∧ derivWithin y (Icc 0 1) 0 = 0 ∧
      ∀ s ∈ Ioo 0 1, deriv (fun r ↦ r * derivWithin y (Icc 0 1) r) s =
        s * (A s * y s + G s) := by
  let w := ContractingWith.fixedPoint (linOp M hA hG b) (contractingWith_linOp hM hA hG hA_le b)
  let y := linIVPSol hM hA hG hA_le b
  have hy_def : y = linRaw M A G b w := rfl
  have hfp : linOp M hA hG b w = w :=
    ContractingWith.fixedPoint_isFixedPt (contractingWith_linOp hM hA hG hA_le b)
  have hunw : ∀ r ∈ linBox, linUnweight M w r = y r := fun r hr ↦ by
    have hpt := congr_arg (fun g : C(linBox, ℝ) ↦ g ⟨r, hr⟩) hfp
    simp only [linOp, ContinuousMap.coe_mk] at hpt; dsimp [linUnweight, y, linIVPSol]
    rw [IccExtend_of_mem linBox_le w hr, ← hpt, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_mul]
  have hy_cont : Continuous y := continuous_linRaw M hA hG b w
  have hy_deriv : ∀ r, HasDerivAt y (linSlope M A G w r) r := hasDerivAt_linRaw M hA hG b w
  have hy0 : y 0 = b := by simp [hy_def, linRaw]
  let q := linQ M A G w
  have hq_cont : Continuous q := continuous_linQ M hA hG w
  have hq_eq : ∀ r ∈ linBox, q r = ∫ τ in (0 : ℝ)..1, τ * (A (r * τ) * y (r * τ) + G (r * τ)) :=
    fun r hr ↦ intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le zero_le_one] at hτ
      rw [hunw (r * τ) ⟨by nlinarith [hr.1, hr.2, hτ.1, hτ.2],
        by nlinarith [hr.1, hr.2, hτ.1, hτ.2]⟩]
  have hmul_int : ∀ r ∈ linBox, r * deriv y r = ∫ s in (0 : ℝ)..r, s * (A s * y s + G s) :=
    fun r hr ↦ by
      rw [(hy_deriv r).deriv]; dsimp [linSlope]
      change r * (r * q r) = _
      rw [hq_eq r hr, ← intervalIntegral.integral_const_mul]
      simpa [mul_assoc] using intervalIntegral.mul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
        (c := r) (f := fun s ↦ s * (A s * y s + G s))
  have hd_mul : ∀ r ∈ Ioo (-2) 2,
      HasDerivAt (fun s ↦ s * deriv y s) (r * (A r * y r + G r)) r := fun r hr ↦ by
    have hcont : Continuous fun s : ℝ ↦ s * (A s * y s + G s) :=
      continuous_id.mul ((hA.mul hy_cont).add hG)
    exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 r)) hcont.continuousAt).congr_of_eventuallyEq
      (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ hmul_int s (Ioo_subset_Icc_self hs))
  have hq0 : q 0 = (A 0 * b + G 0) / 2 := by
    have hcongr : (∫ τ in (0 : ℝ)..1, τ * (A (0 * τ) * y (0 * τ) + G (0 * τ))) =
        (∫ τ in (0 : ℝ)..1, τ) * (A 0 * b + G 0) := by
      rw [← intervalIntegral.integral_mul_const]
      exact intervalIntegral.integral_congr fun τ _ ↦ by rw [zero_mul, hy0]
    have hd_tau : ∀ τ : ℝ, HasDerivAt (fun s ↦ s ^ 2 / 2) τ τ := fun τ ↦
      (((hasDerivAt_id' τ).pow 2).div_const 2).congr_deriv (by dsimp; ring)
    rw [hq_eq 0 ⟨by norm_num, by norm_num⟩, hcongr,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ ↦ hd_tau τ)
        (continuous_id.intervalIntegrable 0 1)]; ring
  have hd2 : ∀ r ∈ Ioo (-2) 2, HasDerivAt (deriv y) (A r * y r + G r - q r) r := fun r hr ↦ by
    have hdy_eq : ∀ s, deriv y s = s * q s := fun s ↦ (hy_deriv s).deriv
    rcases eq_or_ne r 0 with rfl | hr0
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto q (𝓝[≠] 0) (𝓝 (A 0 * y 0 + G 0 - q 0)) := by
        rw [show A 0 * y 0 + G 0 - q 0 = q 0 by rw [hy0, hq0]; ring]
        exact hq_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun t ht0 ↦ ?_)
      simp only [zero_add, hdy_eq 0, zero_mul, sub_zero, smul_eq_mul, hdy_eq t]
      exact (inv_mul_cancel_left₀ ht0 (q t)).symm
    · have hquot := (hd_mul r hr).div (hasDerivAt_id' r) hr0
      have hev : deriv y =ᶠ[𝓝 r] fun s ↦ (s * deriv y s) / s :=
        eventually_ne_nhds hr0 |>.mono fun s hs ↦ (mul_div_cancel_left₀ _ hs).symm
      exact (hquot.congr_of_eventuallyEq hev).congr_deriv (by rw [hdy_eq r]; field_simp [hr0])
  have hc2_open : ContDiffOn ℝ 2 y (Ioo (-2) 2) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun r _ ↦ (hy_deriv r).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ (hd2 r hr).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((((hA.mul hy_cont).add hG).sub hq_cont).continuousOn.congr
        fun r hr ↦ (hd2 r hr).deriv)⟩
  refine ⟨hc2_open.mono fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩, hy0, ?_, fun s hs ↦ ?_⟩
  · rw [(hy_deriv 0).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
    simp [linSlope]
  · rw [deriv_mul_derivWithin_eq_deriv_mul_deriv hs]
    exact (hd_mul s ⟨by linarith [hs.1], by linarith [hs.2]⟩).deriv

/-- Canonical solution operator `radialLinearBVPSol a F` for the linear radial BVP on `[0, 1]`. -/
def radialLinearBVPSol (a F : ℝ → ℝ) : ℝ → ℝ := by
  classical
  exact if h : ContinuousOn a (Icc 0 1) ∧ ContinuousOn F (Icc 0 1) then
    let M : ℝ := max 1 (sSup ((fun r ↦ |a r|) '' Icc 0 1))
    let A : ℝ → ℝ := IccExtend zero_le_one ((Icc 0 1).domRestrict a)
    let G : ℝ → ℝ := IccExtend zero_le_one ((Icc 0 1).domRestrict F)
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hA : Continuous A :=
      continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp h.1)
    have hG : Continuous G :=
      continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp h.2)
    have hA_le : ∀ x, |A x| ≤ M := fun x ↦ by
      have hmem : A x ∈ Set.range ((Icc 0 1).domRestrict a) :=
        IccExtend_range zero_le_one ((Icc 0 1).domRestrict a) ▸ Set.mem_range_self x
      obtain ⟨y, hy⟩ := hmem; rw [← hy]
      exact (le_sSup_abs_image_Icc h.1 y.2).trans (le_max_right _ _)
    let φ := linIVPSol hM hA continuous_const hA_le 1 (G := fun _ ↦ 0)
    let ψ := linIVPSol hM hA hG hA_le 0
    fun s ↦ ψ s - (ψ 1 / φ 1) * φ s
  else fun _ ↦ 0

/-- For `ContinuousOn a (Icc 0 1)`, `ContinuousOn F (Icc 0 1)`, and `a ≥ a₀ > 0` on `[0, 1]`,
`radialLinearBVPSol a F` solves `IsRadialLinearBVPSol a F`. -/
theorem isRadialLinearBVPSol_radialLinearBVPSol {a F : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContinuousOn a (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) :
    IsRadialLinearBVPSol a F (radialLinearBVPSol a F) := by
  have hcond : ContinuousOn a (Icc 0 1) ∧ ContinuousOn F (Icc 0 1) := ⟨ha, hF⟩
  let M : ℝ := max 1 (sSup ((fun r ↦ |a r|) '' Icc 0 1))
  let A : ℝ → ℝ := IccExtend zero_le_one ((Icc 0 1).domRestrict a)
  let G : ℝ → ℝ := IccExtend zero_le_one ((Icc 0 1).domRestrict F)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hA : Continuous A :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp ha)
  have hG : Continuous G :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hF)
  have hA_le : ∀ x, |A x| ≤ M := fun x ↦ by
    have hmem : A x ∈ Set.range ((Icc 0 1).domRestrict a) :=
      IccExtend_range zero_le_one ((Icc 0 1).domRestrict a) ▸ Set.mem_range_self x
    obtain ⟨y, hy⟩ := hmem; rw [← hy]
    exact (le_sSup_abs_image_Icc ha y.2).trans (le_max_right _ _)
  have hA_eq : ∀ s ∈ Icc 0 1, A s = a s := fun s hs ↦ IccExtend_of_mem zero_le_one _ hs
  have hG_eq : ∀ s ∈ Icc 0 1, G s = F s := fun s hs ↦ IccExtend_of_mem zero_le_one _ hs
  let φ := linIVPSol hM hA continuous_const hA_le 1 (G := fun _ ↦ 0)
  let ψ := linIVPSol hM hA hG hA_le 0
  obtain ⟨hφ2, hφ0, hdφ0, hφ_ode⟩ :=
    linIVPSol_props hM hA continuous_const hA_le 1 (G := fun _ ↦ 0)
  obtain ⟨hψ2, _, hdψ0, hψ_ode⟩ := linIVPSol_props hM hA hG hA_le 0
  have hφ1_ne : φ 1 ≠ 0 := fun hφ1 ↦ by
    have hsol0 : IsRadialLinearBVPSol a (fun _ ↦ 0) φ := ⟨hφ2, fun s hs ↦ by
      rw [hφ_ode s hs, hA_eq s (Ioo_subset_Icc_self hs)], hdφ0, hφ1⟩
    have heq := isRadialLinearBVPSol_unique ha₀ ha_ge hsol0
      ⟨contDiffOn_const, fun s _ ↦ by simp, by simp, rfl⟩ ⟨le_rfl, zero_le_one⟩
    linarith [hφ0, show (fun _ : ℝ ↦ (0 : ℝ)) 0 = 0 from rfl]
  have hdef : radialLinearBVPSol a F = fun x ↦ 1 * ψ x + (-(ψ 1 / φ 1)) * φ x := by
    ext x; simp [radialLinearBVPSol, hcond, M, A, G, φ, ψ, sub_eq_add_neg]
  rw [hdef]
  refine isRadialLinearBVPSol_linear_comb 1 (-(ψ 1 / φ 1)) hψ2 hφ2 hψ_ode hφ_ode hdψ0 hdφ0
    (by field_simp [hφ1_ne]; ring) fun s hs ↦ ?_
  rw [hA_eq s (Ioo_subset_Icc_self hs), hG_eq s (Ioo_subset_Icc_self hs)]; ring

/-- Existence, `[0, 1]`-uniqueness, and uniform `C¹([0, 1])` estimate for the linear radial BVP
under `ContinuousOn` hypotheses on `a` and `F`. -/
theorem existsUnique_isRadialLinearBVPSol_of_continuousOn {a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContinuousOn a (Icc 0 1)) (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) :
    ∃ C > 0, ∀ F : ℝ → ℝ, ContinuousOn F (Icc 0 1) →
      (∃ u : ℝ → ℝ, IsRadialLinearBVPSol a F u ∧ ∀ s ∈ Icc 0 1,
        |u s| + |derivWithin u (Icc 0 1) s| ≤ C * sSup ((fun r ↦ |F r|) '' Icc 0 1)) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsRadialLinearBVPSol a F u₁ → IsRadialLinearBVPSol a F u₂ →
        EqOn u₁ u₂ (Icc 0 1) :=
  ⟨radialLinearBoundConst a a₀, radialLinearBoundConst_pos ha ha₀, fun F hF ↦
    ⟨⟨radialLinearBVPSol a F, isRadialLinearBVPSol_radialLinearBVPSol ha₀ ha hF ha_ge,
      fun _ hs ↦ c1_bound_of_isRadialLinearBVPSol ha₀ ha hF ha_ge
        (isRadialLinearBVPSol_radialLinearBVPSol ha₀ ha hF ha_ge) hs⟩,
      fun _ _ h₁ h₂ ↦ isRadialLinearBVPSol_unique ha₀ ha_ge h₁ h₂⟩⟩

/-- Existence, `[0, 1]`-uniqueness, and uniform `C¹([0, 1])` estimate for the linear radial BVP
for `a, F ∈ C¹([0, 1])` with `a ≥ a₀ > 0` on `[0, 1]`. -/
theorem existsUnique_isRadialLinearBVPSol {a : ℝ → ℝ} {a₀ : ℝ} (ha₀ : 0 < a₀)
    (ha : ContDiffOn ℝ 1 a (Icc 0 1)) (ha_ge : ∀ s ∈ Icc 0 1, a₀ ≤ a s) :
    ∃ C > 0, ∀ F : ℝ → ℝ, ContDiffOn ℝ 1 F (Icc 0 1) →
      (∃ u : ℝ → ℝ, IsRadialLinearBVPSol a F u ∧ ∀ s ∈ Icc 0 1,
        |u s| + |derivWithin u (Icc 0 1) s| ≤ C * sSup ((fun r ↦ |F r|) '' Icc 0 1)) ∧
      ∀ u₁ u₂ : ℝ → ℝ, IsRadialLinearBVPSol a F u₁ → IsRadialLinearBVPSol a F u₂ →
        EqOn u₁ u₂ (Icc 0 1) := by
  obtain ⟨C, hC, hmain⟩ :=
    existsUnique_isRadialLinearBVPSol_of_continuousOn ha₀ ha.continuousOn ha_ge
  exact ⟨C, hC, fun F hF ↦ hmain F hF.continuousOn⟩

/-! ### Radius-sensitivity BVP `v_R` and `C¹` regularity of `R ↦ ĉ_R'(1)` -/

/-- Derivative `λ'(u) = 1 / (1 + u)²` of the dimensionless Monod uptake rate `monodRate`. -/
def monodRateDeriv (u : ℝ) : ℝ := 1 / (1 + u) ^ 2

/-- Unfolds `monodRateDeriv`. -/
theorem monodRateDeriv_def (u : ℝ) : monodRateDeriv u = 1 / (1 + u) ^ 2 := by rfl

private lemma abs_monodRateDeriv_sub_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |monodRateDeriv u - monodRateDeriv v| ≤ 2 * |u - v| := by
  rw [monodRateDeriv_def, monodRateDeriv_def]
  have hden : 1 + u + (1 + v) ≤ 2 * ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    nlinarith [sq_nonneg u, sq_nonneg v]
  have hid : 1 / (1 + u) ^ 2 - 1 / (1 + v) ^ 2 =
      (v - u) * (1 + u + (1 + v)) / ((1 + u) ^ 2 * (1 + v) ^ 2) := by
    field_simp [(by positivity : (1 + u) ^ 2 ≠ 0), (by positivity : (1 + v) ^ 2 ≠ 0)]; ring
  rw [hid, abs_div, abs_mul, abs_sub_comm v u, abs_of_pos (by positivity : 0 < 1 + u + (1 + v)),
    abs_of_pos (by positivity : 0 < (1 + u) ^ 2 * (1 + v) ^ 2), div_le_iff₀ (by positivity)]
  calc |u - v| * (1 + u + (1 + v))
      ≤ |u - v| * (2 * ((1 + u) ^ 2 * (1 + v) ^ 2)) :=
        mul_le_mul_of_nonneg_left hden (abs_nonneg _)
    _ = 2 * |u - v| * ((1 + u) ^ 2 * (1 + v) ^ 2) := by ring

private lemma abs_monodRate_sub_linear_le {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |monodRate u - monodRate v - monodRateDeriv v * (u - v)| ≤ (u - v) ^ 2 := by
  rw [monodRate_sub_monodRate (by linarith) (by linarith), monodRateDeriv_def]
  have hid : (u - v) / ((1 + u) * (1 + v)) - 1 / (1 + v) ^ 2 * (u - v) =
      -((u - v) ^ 2 / ((1 + u) * (1 + v) ^ 2)) := by
    field_simp [(by positivity : 1 + u ≠ 0), (by positivity : 1 + v ≠ 0)]; ring
  rw [hid, abs_neg, abs_div, abs_sq, abs_of_pos (by positivity)]
  exact div_le_self (sq_nonneg _) (by nlinarith [sq_nonneg v])

private lemma deriv_mul_derivWithin_radialUnitSol {R c₀ s : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀)
    (hs : s ∈ Ioo 0 1) :
    deriv (fun r ↦ r * derivWithin (radialUnitSol R c₀) (Icc 0 1) r) s =
      s * (R ^ 2 * monodRate (radialUnitSol R c₀ s)) := by
  rw [deriv_mul_derivWithin_eq_deriv_mul_deriv hs, deriv_mul_deriv_radialUnitSol hR hc₀ hs]; ring

private lemma continuousOn_monodRate_radialUnitSol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun s ↦ monodRate (radialUnitSol R c₀ s)) (Icc 0 1) :=
  contDiffOn_monodRate.continuousOn.comp (contDiffOn_radialUnitSol hR hc₀).continuousOn
    fun s _ ↦ mem_Ioi.mpr (by linarith [radialUnitSol_pos (s := s) hR hc₀])

private lemma continuousOn_monodRateDeriv_radialUnitSol {R c₀ : ℝ} (hR : 0 < R) (hc₀ : 0 < c₀) :
    ContinuousOn (fun s ↦ monodRateDeriv (radialUnitSol R c₀ s)) (Icc 0 1) := by
  refine continuousOn_const.div ((continuousOn_const.add
    (contDiffOn_radialUnitSol hR hc₀).continuousOn).pow 2) fun s _ ↦ ?_
  exact pow_ne_zero 2 (by linarith [radialUnitSol_pos (s := s) hR hc₀])

/-- Radius-sensitivity profile `v_R` solving
`(s v_R'(s))' = s (R² λ'(ĉ_R(s)) v_R(s) + 2 R λ(ĉ_R(s)))` on `(0, 1)` with `v_R'(0) = 0` and
`v_R(1) = 0`. -/
def radialUnitSensitivity (c₀ R : ℝ) : ℝ → ℝ :=
  radialLinearBVPSol (fun s ↦ R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s))
    (fun s ↦ 2 * R * monodRate (radialUnitSol R c₀ s))

/-- Unfolds `radialUnitSensitivity`. -/
theorem radialUnitSensitivity_def (c₀ R : ℝ) :
    radialUnitSensitivity c₀ R =
      radialLinearBVPSol (fun s ↦ R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s))
        (fun s ↦ 2 * R * monodRate (radialUnitSol R c₀ s)) := by rfl

/-- For `0 < c₀` and `0 < R`, `radialUnitSensitivity c₀ R` solves the linearized radial
sensitivity boundary-value problem on `[0, 1]`. -/
theorem isRadialLinearBVPSol_radialUnitSensitivity {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    IsRadialLinearBVPSol (fun s ↦ R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s))
      (fun s ↦ 2 * R * monodRate (radialUnitSol R c₀ s)) (radialUnitSensitivity c₀ R) := by
  refine isRadialLinearBVPSol_radialLinearBVPSol (a₀ := R ^ 2 / (1 + c₀) ^ 2) (by positivity)
    (continuousOn_const.mul (continuousOn_monodRateDeriv_radialUnitSol hR hc₀))
    (continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hR hc₀)) fun s hs ↦ ?_
  have h1 : 0 < 1 + radialUnitSol R c₀ s := by linarith [radialUnitSol_pos (s := s) hR hc₀]
  rw [monodRateDeriv_def, mul_one_div]
  refine div_le_div_of_nonneg_left (sq_nonneg R) (sq_pos_of_pos h1) ?_
  exact sq_le_sq.mpr (by
    rw [abs_of_pos h1, abs_of_pos (by positivity)]
    linarith [radialUnitSol_le_c₀ hR hc₀ hs])

/-- Local `C¹([0, 1])` Lipschitz dependence of `radialUnitSol R c₀` on `R > 0`. -/
theorem radialUnitSol_c1_lipschitz {c₀ R₀ : ℝ} (hc₀ : 0 < c₀) (hR₀ : 0 < R₀) :
    ∃ C > 0, ∀ R₁ ∈ Ioo (R₀ / 2) (2 * R₀), ∀ R₂ ∈ Ioo (R₀ / 2) (2 * R₀), ∀ s ∈ Icc 0 1,
      |radialUnitSol R₁ c₀ s - radialUnitSol R₂ c₀ s| +
        |derivWithin (radialUnitSol R₁ c₀) (Icc 0 1) s -
          derivWithin (radialUnitSol R₂ c₀) (Icc 0 1) s| ≤ C * |R₁ - R₂| := by
  let a₀ : ℝ := (R₀ / 2) ^ 2 / (1 + c₀) ^ 2
  have ha₀ : 0 < a₀ := by positivity
  let C₀ : ℝ := a₀⁻¹ + (2 * R₀) ^ 2 * a₀⁻¹ + 1
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨4 * R₀ * C₀, by positivity, fun R₁ hR₁ R₂ hR₂ s hs ↦ ?_⟩
  have hR₁_pos : 0 < R₁ := (half_pos hR₀).trans hR₁.1
  have hR₂_pos : 0 < R₂ := (half_pos hR₀).trans hR₂.1
  let u₁ := radialUnitSol R₁ c₀; let u₂ := radialUnitSol R₂ c₀
  let a₁ : ℝ → ℝ := fun r ↦ R₁ ^ 2 / ((1 + u₁ r) * (1 + u₂ r))
  let F₁ : ℝ → ℝ := fun r ↦ (R₁ ^ 2 - R₂ ^ 2) * monodRate (u₂ r)
  have ha₁_cont : ContinuousOn a₁ (Icc 0 1) := continuousOn_const.div
    ((continuousOn_const.add (contDiffOn_radialUnitSol hR₁_pos hc₀).continuousOn).mul
      (continuousOn_const.add (contDiffOn_radialUnitSol hR₂_pos hc₀).continuousOn))
    fun r _ ↦ mul_ne_zero (by linarith [radialUnitSol_pos (s := r) hR₁_pos hc₀])
      (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])
  have hF₁_cont : ContinuousOn F₁ (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hR₂_pos hc₀)
  have ha₁_ge : ∀ r ∈ Icc 0 1, a₀ ≤ a₁ r := fun r hr ↦ by
    dsimp [a₀, a₁]
    have hnum : (R₀ / 2) ^ 2 ≤ R₁ ^ 2 := sq_le_sq.mpr
      (by rw [abs_of_pos (half_pos hR₀), abs_of_pos hR₁_pos]; exact hR₁.1.le)
    have hden : (1 + u₁ r) * (1 + u₂ r) ≤ (1 + c₀) ^ 2 := by
      have := radialUnitSol_le_c₀ hR₁_pos hc₀ hr; have := radialUnitSol_le_c₀ hR₂_pos hc₀ hr
      have := radialUnitSol_pos (s := r) hR₁_pos hc₀; nlinarith
    exact div_le_div₀ (sq_nonneg R₁) hnum
      (mul_pos (by linarith [radialUnitSol_pos (s := r) hR₁_pos hc₀])
        (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])) hden
  have hw_sol : IsRadialLinearBVPSol a₁ F₁ (fun r ↦ u₁ r - u₂ r) := by
    simpa [sub_eq_add_neg] using isRadialLinearBVPSol_linear_comb 1 (-1)
      (contDiffOn_radialUnitSol hR₁_pos hc₀) (contDiffOn_radialUnitSol hR₂_pos hc₀)
      (fun r hr ↦ deriv_mul_derivWithin_radialUnitSol hR₁_pos hc₀ hr)
      (fun r hr ↦ deriv_mul_derivWithin_radialUnitSol hR₂_pos hc₀ hr)
      (derivWithin_radialUnitSol_zero hR₁_pos hc₀) (derivWithin_radialUnitSol_zero hR₂_pos hc₀)
      (by simp [radialUnitSol_one hR₁_pos hc₀, radialUnitSol_one hR₂_pos hc₀])
      fun r _ ↦ by
        dsimp [a₁, F₁, u₁, u₂]
        have hm := monodRate_sub_monodRate (u := radialUnitSol R₁ c₀ r)
          (v := radialUnitSol R₂ c₀ r)
          (by linarith [radialUnitSol_pos (s := r) hR₁_pos hc₀])
          (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])
        have hid : 1 * (R₁ ^ 2 * monodRate (radialUnitSol R₁ c₀ r)) +
            (-1) * (R₂ ^ 2 * monodRate (radialUnitSol R₂ c₀ r)) =
            R₁ ^ 2 * (monodRate (radialUnitSol R₁ c₀ r) - monodRate (radialUnitSol R₂ c₀ r)) +
              (R₁ ^ 2 - R₂ ^ 2) * monodRate (radialUnitSol R₂ c₀ r) := by ring
        rw [hid, hm]; ring
  have hc1 := c1_bound_of_isRadialLinearBVPSol ha₀ ha₁_cont hF₁_cont ha₁_ge hw_sol hs
  have hd_sub : derivWithin (fun r ↦ u₁ r - u₂ r) (Icc 0 1) s =
      derivWithin u₁ (Icc 0 1) s - derivWithin u₂ (Icc 0 1) s := by
    simpa [sub_eq_add_neg] using derivWithin_linear_comb
      (contDiffOn_radialUnitSol hR₁_pos hc₀) (contDiffOn_radialUnitSol hR₂_pos hc₀) 1 (-1) hs
  rw [hd_sub] at hc1
  have ha₁_sup : sSup ((fun r ↦ |a₁ r|) '' Icc 0 1) ≤ (2 * R₀) ^ 2 :=
    sSup_abs_image_Icc_le fun r _ ↦ by
      dsimp [a₁]; rw [abs_of_nonneg (div_nonneg (sq_nonneg _)
        (mul_nonneg (by linarith [radialUnitSol_pos (s := r) hR₁_pos hc₀])
          (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])))]
      refine (div_le_self (sq_nonneg R₁) ?_).trans (sq_le_sq.mpr ?_)
      · nlinarith [radialUnitSol_pos (s := r) hR₁_pos hc₀, radialUnitSol_pos (s := r) hR₂_pos hc₀]
      · rw [abs_of_pos hR₁_pos, abs_of_pos (by positivity)]; exact hR₁.2.le
  have hC_le : radialLinearBoundConst a₁ a₀ ≤ C₀ := by
    rw [radialLinearBoundConst_def]; dsimp [C₀]
    nlinarith [mul_le_mul_of_nonneg_right ha₁_sup (inv_nonneg.mpr ha₀.le)]
  have hF₁_sup : sSup ((fun r ↦ |F₁ r|) '' Icc 0 1) ≤ 4 * R₀ * |R₁ - R₂| :=
    sSup_abs_image_Icc_le fun r _ ↦ by
      dsimp [F₁]; rw [abs_mul, show R₁ ^ 2 - R₂ ^ 2 = (R₁ + R₂) * (R₁ - R₂) by ring, abs_mul,
        abs_of_pos (by linarith)]
      have hm_le : |monodRate (u₂ r)| ≤ 1 := by
        rw [abs_of_pos (monodRate_pos (radialUnitSol_pos hR₂_pos hc₀)), monodRate_def]
        exact div_le_one_of_le₀ (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])
          (by linarith [radialUnitSol_pos (s := r) hR₂_pos hc₀])
      calc (R₁ + R₂) * |R₁ - R₂| * |monodRate (u₂ r)|
          ≤ (4 * R₀) * |R₁ - R₂| * 1 := mul_le_mul
            (mul_le_mul_of_nonneg_right (by linarith [hR₁.2, hR₂.2]) (abs_nonneg _))
            hm_le (abs_nonneg _) (by positivity)
        _ = 4 * R₀ * |R₁ - R₂| := mul_one _
  calc |u₁ s - u₂ s| + |derivWithin u₁ (Icc 0 1) s - derivWithin u₂ (Icc 0 1) s|
      ≤ radialLinearBoundConst a₁ a₀ * sSup ((fun r ↦ |F₁ r|) '' Icc 0 1) := hc1
    _ ≤ C₀ * (4 * R₀ * |R₁ - R₂|) :=
        mul_le_mul hC_le hF₁_sup (sSup_abs_image_Icc_nonneg hF₁_cont) hC₀.le
    _ = 4 * R₀ * C₀ * |R₁ - R₂| := by ring

private lemma continuousOn_derivWithin_radialUnitSensitivity_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContinuousOn (fun R ↦ derivWithin (radialUnitSensitivity c₀ R) (Icc 0 1) 1) (Ioi 0) := by
  intro R₀ hR₀; rw [mem_Ioi] at hR₀
  obtain ⟨Cw, hCw, hlip_w⟩ := radialUnitSol_c1_lipschitz hc₀ hR₀
  let aR₀ : ℝ → ℝ := fun s ↦ R₀ ^ 2 * monodRateDeriv (radialUnitSol R₀ c₀ s)
  have haR₀_cont : ContinuousOn aR₀ (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_monodRateDeriv_radialUnitSol hR₀ hc₀)
  let a₀ : ℝ := R₀ ^ 2 / (1 + c₀) ^ 2
  have ha₀ : 0 < a₀ := by positivity
  have haR₀_ge : ∀ s ∈ Icc 0 1, a₀ ≤ aR₀ s := fun s hs ↦ by
    have h1 : 0 < 1 + radialUnitSol R₀ c₀ s := by linarith [radialUnitSol_pos (s := s) hR₀ hc₀]
    dsimp [a₀, aR₀]; rw [monodRateDeriv_def, mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg R₀) (sq_pos_of_pos h1)
      (sq_le_sq.mpr (by
        rw [abs_of_pos h1, abs_of_pos (by positivity)]
        linarith [radialUnitSol_le_c₀ hR₀ hc₀ hs]))
  let Cv_max : ℝ := ((R₀ / 2) ^ 2 / (1 + c₀) ^ 2)⁻¹ * (4 * R₀)
  have hCv_pos : 0 < Cv_max := by dsimp [Cv_max]; positivity
  let C_total : ℝ := radialLinearBoundConst aR₀ a₀ *
    (((4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * Cv_max) + (2 + 4 * R₀ * Cw))
  have hC_pos : 0 < C_total := by
    have := radialLinearBoundConst_pos haR₀_cont ha₀
    dsimp [C_total]; positivity
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  refine ⟨min (R₀ / 2) (ε / C_total), lt_min (half_pos hR₀) (div_pos hε hC_pos), fun R hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hR_mem : R ∈ Ioo (R₀ / 2) (2 * R₀) :=
    ⟨by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).1],
      by linarith [(abs_lt.mp (hdist.trans_le (min_le_left _ _))).2]⟩
  have hR_pos : 0 < R := (half_pos hR₀).trans hR_mem.1
  let vR := radialUnitSensitivity c₀ R; let vR₀ := radialUnitSensitivity c₀ R₀
  have hvR := isRadialLinearBVPSol_radialUnitSensitivity hc₀ hR_pos
  have hvR₀ := isRadialLinearBVPSol_radialUnitSensitivity hc₀ hR₀
  have hvR_le : ∀ s ∈ Icc 0 1, |vR s| ≤ Cv_max := fun s hs ↦ by
    have haR_ge : ∀ r ∈ Icc 0 1, (R₀ / 2) ^ 2 / (1 + c₀) ^ 2 ≤
        R ^ 2 * monodRateDeriv (radialUnitSol R c₀ r) := fun r hr ↦ by
      have h1 : 0 < 1 + radialUnitSol R c₀ r := by linarith [radialUnitSol_pos (s := r) hR_pos hc₀]
      rw [monodRateDeriv_def, mul_one_div]
      refine div_le_div₀ (sq_nonneg R) (sq_le_sq.mpr ?_) (sq_pos_of_pos h1) (sq_le_sq.mpr ?_)
      · rw [abs_of_pos (half_pos hR₀), abs_of_pos hR_pos]; exact hR_mem.1.le
      · rw [abs_of_pos h1, abs_of_pos (by positivity)]; linarith [radialUnitSol_le_c₀ hR_pos hc₀ hr]
    have h0 := abs_le_of_isRadialLinearBVPSol (by positivity)
      (continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hR_pos hc₀)) haR_ge hvR hs
    have hF_le : sSup ((fun r ↦ |2 * R * monodRate (radialUnitSol R c₀ r)|) '' Icc 0 1) ≤
        4 * R₀ := sSup_abs_image_Icc_le fun r _ ↦ by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hR_pos,
        abs_of_pos (monodRate_pos (radialUnitSol_pos hR_pos hc₀)), monodRate_def]
      have hm1 : radialUnitSol R c₀ r / (1 + radialUnitSol R c₀ r) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [radialUnitSol_pos (s := r) hR_pos hc₀])
          (by linarith [radialUnitSol_pos (s := r) hR_pos hc₀])
      nlinarith [hR_mem.2]
    exact h0.trans (mul_le_mul_of_nonneg_left hF_le (by positivity))
  let Gv : ℝ → ℝ := fun s ↦
    (R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) - aR₀ s) * vR s +
      (2 * R * monodRate (radialUnitSol R c₀ s) - 2 * R₀ * monodRate (radialUnitSol R₀ c₀ s))
  have hGv_cont : ContinuousOn Gv (Icc 0 1) :=
    (((continuousOn_const.mul (continuousOn_monodRateDeriv_radialUnitSol hR_pos hc₀)).sub
      haR₀_cont).mul hvR.1.continuousOn).add
      ((continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hR_pos hc₀)).sub
        (continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hR₀ hc₀)))
  have hdiff_sol : IsRadialLinearBVPSol aR₀ Gv (fun s ↦ vR s - vR₀ s) := by
    simpa [sub_eq_add_neg] using isRadialLinearBVPSol_linear_comb 1 (-1) hvR.1 hvR₀.1 hvR.2.1
      hvR₀.2.1 hvR.2.2.1 hvR₀.2.2.1 (by simp [hvR.2.2.2, hvR₀.2.2.2]) fun s _ ↦ by
        dsimp [Gv, aR₀]; ring
  have hc1 := c1_bound_of_isRadialLinearBVPSol ha₀ haR₀_cont hGv_cont haR₀_ge hdiff_sol
    ⟨zero_le_one, le_rfl⟩
  have hd1 : derivWithin (fun s ↦ vR s - vR₀ s) (Icc 0 1) 1 =
      derivWithin vR (Icc 0 1) 1 - derivWithin vR₀ (Icc 0 1) 1 := by
    simpa [sub_eq_add_neg] using derivWithin_linear_comb hvR.1 hvR₀.1 1 (-1) ⟨zero_le_one, le_rfl⟩
  rw [hd1] at hc1
  have hGv_sup : sSup ((fun s ↦ |Gv s|) '' Icc 0 1) ≤
      (((4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * Cv_max) + (2 + 4 * R₀ * Cw)) * |R - R₀| :=
    sSup_abs_image_Icc_le fun s hs ↦ by
      have hw_s : |radialUnitSol R c₀ s - radialUnitSol R₀ c₀ s| ≤ Cw * |R - R₀| := by
        have h := hlip_w R hR_mem R₀ ⟨half_lt_self hR₀, by linarith⟩ s hs
        linarith [abs_nonneg (derivWithin (radialUnitSol R c₀) (Icc 0 1) s -
          derivWithin (radialUnitSol R₀ c₀) (Icc 0 1) s)]
      have ha_diff : |R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) - aR₀ s| ≤
          (4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * |R - R₀| := by
        dsimp [aR₀]
        have hsplit : R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) -
            R₀ ^ 2 * monodRateDeriv (radialUnitSol R₀ c₀ s) =
            (R + R₀) * (R - R₀) * monodRateDeriv (radialUnitSol R₀ c₀ s) +
              R ^ 2 * (monodRateDeriv (radialUnitSol R c₀ s) -
                monodRateDeriv (radialUnitSol R₀ c₀ s)) := by ring
        have h1 : 0 < 1 + radialUnitSol R₀ c₀ s := by
          linarith [radialUnitSol_pos (s := s) hR₀ hc₀]
        have hmd_le : |monodRateDeriv (radialUnitSol R₀ c₀ s)| ≤ 1 := by
          rw [monodRateDeriv_def, abs_of_pos (div_pos one_pos (sq_pos_of_pos h1))]
          exact div_le_one_of_le₀ (by nlinarith [radialUnitSol_pos (s := s) hR₀ hc₀])
            (sq_pos_of_pos h1).le
        have hmd_lip := abs_monodRateDeriv_sub_le (radialUnitSol_pos (s := s) hR_pos hc₀).le
          (radialUnitSol_pos (s := s) hR₀ hc₀).le
        have hR2 : R ^ 2 ≤ (2 * R₀) ^ 2 := sq_le_sq.mpr
          (by rw [abs_of_pos hR_pos, abs_of_pos (by positivity)]; exact hR_mem.2.le)
        calc |R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) -
              R₀ ^ 2 * monodRateDeriv (radialUnitSol R₀ c₀ s)|
            ≤ |(R + R₀) * (R - R₀) * monodRateDeriv (radialUnitSol R₀ c₀ s)| +
                |R ^ 2 * (monodRateDeriv (radialUnitSol R c₀ s) -
                  monodRateDeriv (radialUnitSol R₀ c₀ s))| := hsplit ▸ abs_add_le _ _
          _ ≤ 4 * R₀ * |R - R₀| * 1 + (2 * R₀) ^ 2 * (2 * (Cw * |R - R₀|)) := by
              rw [abs_mul, abs_mul, abs_of_pos (by linarith), abs_mul, abs_of_nonneg (sq_nonneg R)]
              refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hR_mem.2])
                (abs_nonneg _)) hmd_le (abs_nonneg _) (by positivity))
                (mul_le_mul hR2 (hmd_lip.trans (by linarith)) (abs_nonneg _) (by positivity))
          _ = (4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * |R - R₀| := by ring
      have hF_diff : |2 * R * monodRate (radialUnitSol R c₀ s) -
          2 * R₀ * monodRate (radialUnitSol R₀ c₀ s)| ≤ (2 + 4 * R₀ * Cw) * |R - R₀| := by
        have hsplit : 2 * R * monodRate (radialUnitSol R c₀ s) -
            2 * R₀ * monodRate (radialUnitSol R₀ c₀ s) =
            2 * (R - R₀) * monodRate (radialUnitSol R₀ c₀ s) +
              2 * R * (monodRate (radialUnitSol R c₀ s) - monodRate (radialUnitSol R₀ c₀ s)) := by
          ring
        have hm_le : |monodRate (radialUnitSol R₀ c₀ s)| ≤ 1 := by
          rw [abs_of_pos (monodRate_pos (radialUnitSol_pos hR₀ hc₀)), monodRate_def]
          exact div_le_one_of_le₀ (by linarith [radialUnitSol_pos (s := s) hR₀ hc₀])
            (by linarith [radialUnitSol_pos (s := s) hR₀ hc₀])
        have hm_lip := (abs_monodRate_sub_le (radialUnitSol_pos (s := s) hR_pos hc₀).le
          (radialUnitSol_pos (s := s) hR₀ hc₀).le).trans hw_s
        calc |2 * R * monodRate (radialUnitSol R c₀ s) -
              2 * R₀ * monodRate (radialUnitSol R₀ c₀ s)|
            ≤ |2 * (R - R₀) * monodRate (radialUnitSol R₀ c₀ s)| +
                |2 * R * (monodRate (radialUnitSol R c₀ s) -
                  monodRate (radialUnitSol R₀ c₀ s))| := hsplit ▸ abs_add_le _ _
          _ ≤ 2 * |R - R₀| * 1 + 4 * R₀ * (Cw * |R - R₀|) := by
              rw [abs_mul, abs_mul 2 (R - R₀), abs_mul (2 * R), abs_mul 2 R, abs_of_pos hR_pos,
                show |(2 : ℝ)| = 2 by norm_num]
              exact add_le_add (mul_le_mul_of_nonneg_left hm_le (by positivity))
                (mul_le_mul (by linarith [hR_mem.2]) hm_lip (abs_nonneg _) (by positivity))
          _ = (2 + 4 * R₀ * Cw) * |R - R₀| := by ring
      dsimp [Gv]
      calc |(R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) - aR₀ s) * vR s +
            (2 * R * monodRate (radialUnitSol R c₀ s) -
              2 * R₀ * monodRate (radialUnitSol R₀ c₀ s))|
          ≤ |R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s) - aR₀ s| * |vR s| +
              |2 * R * monodRate (radialUnitSol R c₀ s) -
                2 * R₀ * monodRate (radialUnitSol R₀ c₀ s)| :=
              (abs_add_le _ _).trans (by rw [abs_mul])
        _ ≤ ((4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * |R - R₀|) * Cv_max +
              (2 + 4 * R₀ * Cw) * |R - R₀| :=
            add_le_add (mul_le_mul ha_diff (hvR_le s hs) (abs_nonneg _) (by positivity)) hF_diff
        _ = (((4 * R₀ + 2 * (2 * R₀) ^ 2 * Cw) * Cv_max) + (2 + 4 * R₀ * Cw)) * |R - R₀| := by
            ring
  have hle_tot : |derivWithin vR (Icc 0 1) 1 - derivWithin vR₀ (Icc 0 1) 1| ≤
      C_total * |R - R₀| := by
    have := mul_le_mul_of_nonneg_left hGv_sup (radialLinearBoundConst_pos haR₀_cont ha₀).le
    dsimp [C_total]; linarith [abs_nonneg (vR 1 - vR₀ 1), hc1]
  exact hle_tot.trans_lt ((mul_lt_mul_of_pos_left (hdist.trans_le (min_le_right _ _))
    hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne'))

private lemma radialUnitSol_diff_quotient_bound {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    ∃ K > 0, ∀ h : ℝ, h ≠ 0 → |h| < R / 2 → ∀ s ∈ Icc 0 1,
      |h⁻¹ * (radialUnitSol (R + h) c₀ s - radialUnitSol R c₀ s) -
          radialUnitSensitivity c₀ R s| +
        |h⁻¹ * (derivWithin (radialUnitSol (R + h) c₀) (Icc 0 1) s -
            derivWithin (radialUnitSol R c₀) (Icc 0 1) s) -
          derivWithin (radialUnitSensitivity c₀ R) (Icc 0 1) s| ≤ K * |h| := by
  obtain ⟨Cw, hCw, hlip_w⟩ := radialUnitSol_c1_lipschitz hc₀ hR
  let aR : ℝ → ℝ := fun s ↦ R ^ 2 * monodRateDeriv (radialUnitSol R c₀ s)
  have haR_cont : ContinuousOn aR (Icc 0 1) :=
    continuousOn_const.mul (continuousOn_monodRateDeriv_radialUnitSol hR hc₀)
  let a₀ : ℝ := R ^ 2 / (1 + c₀) ^ 2
  have ha₀ : 0 < a₀ := by positivity
  have haR_ge : ∀ s ∈ Icc 0 1, a₀ ≤ aR s := fun s hs ↦ by
    have h1 : 0 < 1 + radialUnitSol R c₀ s := by linarith [radialUnitSol_pos (s := s) hR hc₀]
    dsimp [a₀, aR]; rw [monodRateDeriv_def, mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg R) (sq_pos_of_pos h1)
      (sq_le_sq.mpr (by
        rw [abs_of_pos h1, abs_of_pos (by positivity)]
        linarith [radialUnitSol_le_c₀ hR hc₀ hs]))
  let K : ℝ := radialLinearBoundConst aR a₀ * (R ^ 2 * Cw ^ 2 + 2 * R * Cw + 1)
  have hK_pos : 0 < K := by
    have := radialLinearBoundConst_pos haR_cont ha₀; dsimp [K]; positivity
  refine ⟨K, hK_pos, fun h hh h_lt s hs ↦ ?_⟩
  have hRh_mem : R + h ∈ Ioo (R / 2) (2 * R) :=
    ⟨by linarith [(abs_lt.mp h_lt).1], by linarith [(abs_lt.mp h_lt).2]⟩
  have hRh_pos : 0 < R + h := (half_pos hR).trans hRh_mem.1
  let uRh := radialUnitSol (R + h) c₀; let uR := radialUnitSol R c₀
  let vR := radialUnitSensitivity c₀ R
  have hvR := isRadialLinearBVPSol_radialUnitSensitivity hc₀ hR
  let wh : ℝ → ℝ := fun r ↦ 1 * uRh r + (-1) * uR r
  have hwh_c2 : ContDiffOn ℝ 2 wh (Icc 0 1) :=
    ((contDiffOn_radialUnitSol hRh_pos hc₀).const_smul (1 : ℝ)).add
      ((contDiffOn_radialUnitSol hR hc₀).const_smul (-1 : ℝ))
  have hwh_ode : ∀ r ∈ Ioo 0 1, deriv (fun x ↦ x * derivWithin wh (Icc 0 1) x) r =
      r * ((R + h) ^ 2 * monodRate (uRh r) - R ^ 2 * monodRate (uR r)) := fun r hr ↦ by
    have hsol := isRadialLinearBVPSol_linear_comb (a := fun _ ↦ 0)
      (F := fun x ↦ (R + h) ^ 2 * monodRate (uRh x) - R ^ 2 * monodRate (uR x)) 1 (-1)
      (contDiffOn_radialUnitSol hRh_pos hc₀) (contDiffOn_radialUnitSol hR hc₀)
      (fun x hx ↦ deriv_mul_derivWithin_radialUnitSol hRh_pos hc₀ hx)
      (fun x hx ↦ deriv_mul_derivWithin_radialUnitSol hR hc₀ hx)
      (derivWithin_radialUnitSol_zero hRh_pos hc₀) (derivWithin_radialUnitSol_zero hR hc₀)
      (by simp [radialUnitSol_one hRh_pos hc₀, radialUnitSol_one hR hc₀])
      (fun x _ ↦ by ring)
    simpa [wh] using hsol.2.1 r hr
  have hwh_0 : derivWithin wh (Icc 0 1) 0 = 0 := by
    rw [derivWithin_linear_comb (contDiffOn_radialUnitSol hRh_pos hc₀)
      (contDiffOn_radialUnitSol hR hc₀) 1 (-1) ⟨le_rfl, zero_le_one⟩,
      derivWithin_radialUnitSol_zero hRh_pos hc₀, derivWithin_radialUnitSol_zero hR hc₀]; ring
  let G₂ : ℝ → ℝ := fun r ↦
    R ^ 2 * h⁻¹ * (monodRate (uRh r) - monodRate (uR r) -
      monodRateDeriv (uR r) * (uRh r - uR r)) +
      2 * R * (monodRate (uRh r) - monodRate (uR r)) + h * monodRate (uRh r)
  have hG₂_cont : ContinuousOn G₂ (Icc 0 1) :=
    (((continuousOn_const.mul ((((continuousOn_monodRate_radialUnitSol hRh_pos hc₀).sub
      (continuousOn_monodRate_radialUnitSol hR hc₀)).sub
      ((continuousOn_monodRateDeriv_radialUnitSol hR hc₀).mul
        ((contDiffOn_radialUnitSol hRh_pos hc₀).continuousOn.sub
          (contDiffOn_radialUnitSol hR hc₀).continuousOn))))).add
      (continuousOn_const.mul ((continuousOn_monodRate_radialUnitSol hRh_pos hc₀).sub
        (continuousOn_monodRate_radialUnitSol hR hc₀)))).add
      (continuousOn_const.mul (continuousOn_monodRate_radialUnitSol hRh_pos hc₀)))
  have huh_sol : IsRadialLinearBVPSol aR G₂ (fun r ↦ h⁻¹ * wh r + (-1) * vR r) :=
    isRadialLinearBVPSol_linear_comb h⁻¹ (-1) hwh_c2 hvR.1 hwh_ode hvR.2.1 hwh_0 hvR.2.2.1
      (by dsimp [wh, uRh, uR, vR]; simp [radialUnitSol_one hRh_pos hc₀,
        radialUnitSol_one hR hc₀, hvR.2.2.2])
      fun r _ ↦ by dsimp [aR, G₂, wh]; field_simp [hh]; ring
  have hc1 := c1_bound_of_isRadialLinearBVPSol ha₀ haR_cont hG₂_cont haR_ge huh_sol hs
  have hd_uh : derivWithin (fun r ↦ h⁻¹ * wh r + (-1) * vR r) (Icc 0 1) s =
      h⁻¹ * (derivWithin uRh (Icc 0 1) s - derivWithin uR (Icc 0 1) s) -
        derivWithin vR (Icc 0 1) s := by
    rw [derivWithin_linear_comb hwh_c2 hvR.1 h⁻¹ (-1) hs,
      derivWithin_linear_comb (contDiffOn_radialUnitSol hRh_pos hc₀)
        (contDiffOn_radialUnitSol hR hc₀) 1 (-1) hs]; ring
  have hval_uh : h⁻¹ * wh s + (-1) * vR s = h⁻¹ * (uRh s - uR s) - vR s := by dsimp [wh]; ring
  rw [hval_uh, hd_uh] at hc1
  have hG₂_sup : sSup ((fun r ↦ |G₂ r|) '' Icc 0 1) ≤
      (R ^ 2 * Cw ^ 2 + 2 * R * Cw + 1) * |h| :=
    sSup_abs_image_Icc_le fun r hr ↦ by
      have hw_r : |uRh r - uR r| ≤ Cw * |h| := by
        have h1 := hlip_w (R + h) hRh_mem R ⟨half_lt_self hR, by linarith⟩ r hr
        rw [add_sub_cancel_left] at h1
        linarith [abs_nonneg (derivWithin uRh (Icc 0 1) r - derivWithin uR (Icc 0 1) r)]
      have hquad := abs_monodRate_sub_linear_le (radialUnitSol_pos (s := r) hRh_pos hc₀).le
        (radialUnitSol_pos (s := r) hR hc₀).le
      have hsq_le : (uRh r - uR r) ^ 2 ≤ Cw ^ 2 * |h| ^ 2 :=
        calc (uRh r - uR r) ^ 2 = |uRh r - uR r| ^ 2 := (sq_abs _).symm
          _ ≤ (Cw * |h|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hw_r 2
          _ = Cw ^ 2 * |h| ^ 2 := by ring
      have hm_lip := (abs_monodRate_sub_le (radialUnitSol_pos (s := r) hRh_pos hc₀).le
        (radialUnitSol_pos (s := r) hR hc₀).le).trans hw_r
      have hm_le : |monodRate (uRh r)| ≤ 1 := by
        rw [abs_of_pos (monodRate_pos (radialUnitSol_pos hRh_pos hc₀)), monodRate_def]
        exact div_le_one_of_le₀ (by linarith [radialUnitSol_pos (s := r) hRh_pos hc₀])
          (by linarith [radialUnitSol_pos (s := r) hRh_pos hc₀])
      have ht1 : |R ^ 2 * h⁻¹ * (monodRate (uRh r) - monodRate (uR r) -
          monodRateDeriv (uR r) * (uRh r - uR r))| ≤ R ^ 2 * Cw ^ 2 * |h| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg R), abs_inv]
        calc R ^ 2 * |h|⁻¹ * |monodRate (uRh r) - monodRate (uR r) -
              monodRateDeriv (uR r) * (uRh r - uR r)|
            ≤ R ^ 2 * |h|⁻¹ * (Cw ^ 2 * |h| ^ 2) :=
              mul_le_mul_of_nonneg_left (hquad.trans hsq_le) (by positivity)
          _ = R ^ 2 * Cw ^ 2 * |h| := by field_simp [abs_ne_zero.mpr hh]
      have ht2 : |2 * R * (monodRate (uRh r) - monodRate (uR r))| ≤ 2 * R * Cw * |h| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hR]
        linarith [mul_le_mul_of_nonneg_left hm_lip (show 0 ≤ 2 * R by positivity)]
      have ht3 : |h * monodRate (uRh r)| ≤ |h| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg h) hm_le
      dsimp [G₂]
      calc |R ^ 2 * h⁻¹ * (monodRate (uRh r) - monodRate (uR r) -
              monodRateDeriv (uR r) * (uRh r - uR r)) +
            2 * R * (monodRate (uRh r) - monodRate (uR r)) + h * monodRate (uRh r)|
          ≤ |R ^ 2 * h⁻¹ * (monodRate (uRh r) - monodRate (uR r) -
              monodRateDeriv (uR r) * (uRh r - uR r))| +
            |2 * R * (monodRate (uRh r) - monodRate (uR r))| + |h * monodRate (uRh r)| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ R ^ 2 * Cw ^ 2 * |h| + 2 * R * Cw * |h| + |h| := add_le_add (add_le_add ht1 ht2) ht3
        _ = (R ^ 2 * Cw ^ 2 + 2 * R * Cw + 1) * |h| := by ring
  exact hc1.trans ((mul_le_mul_of_nonneg_left hG₂_sup
    (radialLinearBoundConst_pos haR_cont ha₀).le).trans_eq (by dsimp [K]; ring))

/-- Differentiability of `R ↦ radialUnitSol R c₀ s` on `(0, ∞)` with derivative
`radialUnitSensitivity c₀ R s`. -/
theorem hasDerivAt_radialUnitSol_radius {c₀ R s : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R)
    (hs : s ∈ Icc 0 1) :
    HasDerivAt (fun ρ ↦ radialUnitSol ρ c₀ s) (radialUnitSensitivity c₀ R s) R := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨K, hK, hbd⟩ := radialUnitSol_diff_quotient_bound hc₀ hR
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hball : {h : ℝ | |h| < min (R / 2) (ε / K)} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using
      Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos hR) (div_pos hε hK))
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hh hne
  simp only [smul_eq_mul, Real.dist_eq]
  have h1 := hbd h hne (lt_of_lt_of_le hh (min_le_left _ _)) s hs
  have hnn := abs_nonneg (h⁻¹ * (derivWithin (radialUnitSol (R + h) c₀) (Icc 0 1) s -
    derivWithin (radialUnitSol R c₀) (Icc 0 1) s) -
    derivWithin (radialUnitSensitivity c₀ R) (Icc 0 1) s)
  have hle : |h⁻¹ * (radialUnitSol (R + h) c₀ s - radialUnitSol R c₀ s) -
      radialUnitSensitivity c₀ R s| ≤ K * |h| := by linarith
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hh (min_le_right _ _)) hK).trans_eq
    (mul_div_cancel₀ ε hK.ne'))

/-- Differentiability of the rescaled outer boundary flux `R ↦ ĉ_R'(1)` on `(0, ∞)`. -/
theorem hasDerivAt_derivWithin_radialUnitSol_one {c₀ R : ℝ} (hc₀ : 0 < c₀) (hR : 0 < R) :
    HasDerivAt (fun ρ ↦ derivWithin (radialUnitSol ρ c₀) (Icc 0 1) 1)
      (derivWithin (radialUnitSensitivity c₀ R) (Icc 0 1) 1) R := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨K, hK, hbd⟩ := radialUnitSol_diff_quotient_bound hc₀ hR
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hball : {h : ℝ | |h| < min (R / 2) (ε / K)} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using
      Metric.ball_mem_nhds (0 : ℝ) (lt_min (half_pos hR) (div_pos hε hK))
  filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with h hh hne
  simp only [smul_eq_mul, Real.dist_eq]
  have h1 := hbd h hne (lt_of_lt_of_le hh (min_le_left _ _)) 1 ⟨zero_le_one, le_rfl⟩
  have hnn := abs_nonneg (h⁻¹ * (radialUnitSol (R + h) c₀ 1 - radialUnitSol R c₀ 1) -
    radialUnitSensitivity c₀ R 1)
  have hle : |h⁻¹ * (derivWithin (radialUnitSol (R + h) c₀) (Icc 0 1) 1 -
      derivWithin (radialUnitSol R c₀) (Icc 0 1) 1) -
      derivWithin (radialUnitSensitivity c₀ R) (Icc 0 1) 1| ≤ K * |h| := by linarith
  exact hle.trans_lt ((mul_lt_mul_of_pos_left (lt_of_lt_of_le hh (min_le_right _ _)) hK).trans_eq
    (mul_div_cancel₀ ε hK.ne'))

/-- `C¹` regularity of the rescaled outer boundary flux `R ↦ ĉ_R'(1)` on `(0, ∞)`. -/
theorem contDiffOn_derivWithin_radialUnitSol_one {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ContDiffOn ℝ 1 (fun R ↦ derivWithin (radialUnitSol R c₀) (Icc 0 1) 1) (Ioi 0) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun R hR ↦ (hasDerivAt_derivWithin_radialUnitSol_one hc₀ hR).differentiableAt
    |>.differentiableWithinAt, by simp, contDiffOn_zero.mpr ?_⟩
  exact (continuousOn_derivWithin_radialUnitSensitivity_one hc₀).congr fun R hR ↦
    (hasDerivAt_derivWithin_radialUnitSol_one hc₀ hR).deriv

end Papers.arxiv_2608_22640

end
