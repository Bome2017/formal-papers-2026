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

public import Papers.arxiv_2608_22640.VerticalDepletion

import PaperLib.Analysis.ODE.GlobalRay
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.Order.Compact

/-!
# Vertical Moving-Boundary Dynamics, Well-Posedness, and Long-Time Asymptotics

Global well-posedness, equivalence of the pressure-coupled, expanded agar-colony, and colony-only
moving-boundary formulations, smooth height sensitivity of the steady nutrient profile, strict
upward acceleration, asymptotic interface and speed limits, and exponential convergence of the
moving Monod threshold height for 1D vertical bacterial colony expansion (`arXiv:2608.22640v1`).

## Source correspondence

* `li2026bacterial.tex` (`arXiv:2608.22640v1`):
  Section 3.1 (`\label{1dmodel-intermediate-nondim}`, lines 1300–1369) & Section 3.4
  (`\label{t:verticalmoving}`, and the concluding Section 3.4 remark, lines 2950–3314).
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff NNReal Topology

namespace Papers.arxiv_2608_22640

/-! ### Part 1: Vertical expansion speed `G(h)` and unit-rescaled steady profile `ĉ_h` -/

section SpeedAndUnitProfile

variable {a d₀ c₀ h : ℝ}
private lemma monodRate_lt_one_of_nonneg {u : ℝ} (hu : 0 ≤ u) : monodRate u < 1 :=
  monodRate_lt_one (by linarith)
private lemma c2_colony_deriv_props {h : ℝ} (hh : 0 < h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc 0 h)) :
    (∀ z ∈ Icc 0 h, HasDerivWithinAt f (derivWithin f (Icc 0 h) z) (Icc 0 h) z) ∧
      ContinuousOn (derivWithin f (Icc 0 h)) (Icc 0 h) ∧
      ∀ z ∈ Ioo 0 h, HasDerivAt (derivWithin f (Icc 0 h)) (deriv (deriv f) z) z := by
  have hdf1 := hf.derivWithin (uniqueDiffOn_Icc hh) (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  have hhdw : ∀ z ∈ Icc 0 h, HasDerivWithinAt f (derivWithin f (Icc 0 h) z) (Icc 0 h) z :=
    fun z hz ↦ (((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hh)).mp
      (show ContDiffOn ℝ (1 + 1) f (Icc 0 h) from hf)).1 z hz).hasDerivWithinAt
  refine ⟨hhdw, hdf1.continuousOn, fun z hz ↦ ?_⟩
  have hd := (((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hh)).mp hdf1).1 z
    (Ioo_subset_Icc_self hz)).differentiableAt (Icc_mem_nhds hz.1 hz.2) |>.hasDerivAt
  rwa [Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦
    ((hhdw w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)).deriv.symm)] at hd
/-- Vertical speed `G(h) = (d₀ / a) * (c₀ - c_h(0))` for `h > 0`, extended by `0` on `(-∞, 0]`. -/
def verticalSpeed (a d₀ c₀ h : ℝ) : ℝ :=
  if 0 < h then (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) else 0
/-- Formula for `verticalSpeed` when `0 < h`. -/
theorem verticalSpeed_of_pos (hh : 0 < h) :
    verticalSpeed a d₀ c₀ h = (d₀ / a) * (c₀ - verticalSteadySol a d₀ c₀ h 0) := by
  simp [verticalSpeed, hh]
/-- Formula `verticalSpeed a d₀ c₀ h = 0` for `h ≤ 0`. -/
theorem verticalSpeed_of_nonpos (hh : h ≤ 0) : verticalSpeed a d₀ c₀ h = 0 := by
  simp [verticalSpeed, not_lt.mpr hh]
/-- Interface-flux representation `G(h) = -c_h'(0^+)` for `0 < h`. -/
theorem verticalSpeed_eq_neg_derivWithin (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    verticalSpeed a d₀ c₀ h = -derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) 0 := by
  rw [verticalSpeed_of_pos hh, derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh]; ring
/-- Integral growth-rate representation `G(h) = ∫_0^h λ(c_h(z)) dz` for `0 < h`. -/
theorem verticalSpeed_eq_integral (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    verticalSpeed a d₀ c₀ h = ∫ z in (0 : ℝ)..h, monodRate (verticalSteadySol a d₀ c₀ h z) := by
  rw [verticalSpeed_of_pos hh, (integral_monodRate_verticalSteadySol ha hd₀ hc₀ hh).2]
/-- Strict positivity `0 < verticalSpeed a d₀ c₀ h` for `0 < h`. -/
theorem verticalSpeed_pos (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    0 < verticalSpeed a d₀ c₀ h := (verticalSpeed_of_pos hh).symm ▸
  mul_pos (div_pos hd₀ ha) (sub_pos.mpr (verticalSteadySol_bounds ha hd₀ hc₀ hh).2.2)
/-- Global nonnegativity `0 ≤ verticalSpeed a d₀ c₀ h` for all `h : ℝ`. -/
theorem verticalSpeed_nonneg (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (h : ℝ) :
    0 ≤ verticalSpeed a d₀ c₀ h := (lt_or_ge 0 h).elim
  (fun hh ↦ (verticalSpeed_pos ha hd₀ hc₀ hh).le) fun hh ↦ (verticalSpeed_of_nonpos hh).ge
private lemma monodRate_comp_steady_continuousOn (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContinuousOn (fun z ↦ monodRate (verticalSteadySol a d₀ c₀ h z)) (Icc 0 h) :=
  contDiffOn_monodRate.continuousOn.comp
    (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony.continuousOn fun _ hz ↦
      mem_Ioi.mpr (by linarith [verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hz.1], hz.2⟩])
/-- Linear upper bound `verticalSpeed a d₀ c₀ h < h` for `0 < h` (since `λ(c) ≤ λ(c₀) < 1`). -/
theorem verticalSpeed_lt_height (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    verticalSpeed a d₀ c₀ h < h := by
  rw [verticalSpeed_eq_integral ha hd₀ hc₀ hh]
  have hle := intervalIntegral.integral_mono_on hh.le
    (((monodRate_comp_steady_continuousOn ha hd₀ hc₀ hh).mono
      (by rw [uIcc_of_le hh.le])).intervalIntegrable (μ := MeasureTheory.volume))
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := monodRate c₀))
    fun _ hz ↦ monotoneOn_monodRate
      (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hz.1], hz.2⟩).le)
      (mem_Ici.mpr hc₀.le) (verticalSteadySol_le_c₀ ha hd₀ hc₀ hh ⟨by linarith [hz.1], hz.2⟩)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
  nlinarith [monodRate_lt_one_of_nonneg hc₀.le]
/-- Flux-cap upper bound `verticalSpeed a d₀ c₀ h < (d₀ / a) * c₀` for `0 < h`. -/
theorem verticalSpeed_lt_flux_cap (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    verticalSpeed a d₀ c₀ h < (d₀ / a) * c₀ :=
  (verticalSpeed_of_pos hh).symm ▸ by
    nlinarith [verticalSteadySol_pos ha hd₀ hc₀ hh ⟨(neg_lt_zero.mpr ha).le, hh.le⟩, div_pos hd₀ ha]
/-- Strict monotonicity of `verticalSpeed a d₀ c₀` on `[0, ∞)`. -/
theorem strictMonoOn_verticalSpeed (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    StrictMonoOn (verticalSpeed a d₀ c₀) (Ici 0) := fun h₁ hh₁ _ _ hlt ↦ by
  rcases hh₁.out.eq_or_lt with rfl | hh₁_p
  · rw [verticalSpeed_of_nonpos le_rfl]; exact verticalSpeed_pos ha hd₀ hc₀ hlt
  · rw [verticalSpeed_of_pos hh₁_p, verticalSpeed_of_pos (hh₁_p.trans hlt)]
    nlinarith [verticalSteadySol_strictAnti_height ha hd₀ hc₀ hh₁_p hlt
      ⟨neg_lt_zero.mpr ha, hh₁_p.le⟩, div_pos hd₀ ha]
/-- Global `1`-Lipschitz estimate `|G(h₂) - G(h₁)| ≤ |h₂ - h₁|` across all `h₁, h₂ : ℝ`. -/
theorem abs_verticalSpeed_sub_le (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (h₁ h₂ : ℝ) :
    |verticalSpeed a d₀ c₀ h₂ - verticalSpeed a d₀ c₀ h₁| ≤ |h₂ - h₁| := by
  suffices hmono : ∀ u v : ℝ, u ≤ v → |verticalSpeed a d₀ c₀ v - verticalSpeed a d₀ c₀ u| ≤ |v - u|
    from (le_total h₁ h₂).elim (hmono h₁ h₂) fun h ↦ by
      rw [abs_sub_comm, abs_sub_comm h₂ h₁]; exact hmono h₂ h₁ h
  intro u v huv; rcases le_or_gt v 0 with hv0 | hv_p
  · rw [verticalSpeed_of_nonpos hv0, verticalSpeed_of_nonpos (huv.trans hv0), sub_self, abs_zero]
    exact abs_nonneg _
  · rcases le_or_gt u 0 with hu0 | hu_p
    · rw [verticalSpeed_of_nonpos hu0, sub_zero, abs_of_pos (verticalSpeed_pos ha hd₀ hc₀ hv_p),
        abs_of_nonneg (sub_nonneg.mpr huv)]; linarith [verticalSpeed_lt_height ha hd₀ hc₀ hv_p]
    · rcases huv.eq_or_lt with rfl | hlt; · simp
      rw [abs_of_pos (sub_pos.mpr (strictMonoOn_verticalSpeed ha hd₀ hc₀ hu_p.le hv_p.le hlt)),
        abs_of_pos (sub_pos.mpr hlt), verticalSpeed_eq_integral ha hd₀ hc₀ hv_p,
        verticalSpeed_eq_integral ha hd₀ hc₀ hu_p]
      have hc₂ := monodRate_comp_steady_continuousOn ha hd₀ hc₀ hv_p
      have hi₂₁ := (hc₂.mono (uIcc_of_le hu_p.le ▸ Icc_subset_Icc_right hlt.le)).intervalIntegrable
        (μ := MeasureTheory.volume)
      have hi₂₂ := (hc₂.mono (uIcc_of_le hlt.le ▸ Icc_subset_Icc_left hu_p.le)).intervalIntegrable
        (μ := MeasureTheory.volume)
      have hi₁ := ((monodRate_comp_steady_continuousOn ha hd₀ hc₀ hu_p).mono
        (uIcc_of_le hu_p.le).le).intervalIntegrable (μ := MeasureTheory.volume)
      rw [← intervalIntegral.integral_add_adjacent_intervals hi₂₁ hi₂₂]
      have hpv : ∀ {z}, 0 ≤ z → z ≤ v → 0 ≤ verticalSteadySol a d₀ c₀ v z := fun hz₀ hzv ↦
        (verticalSteadySol_pos ha hd₀ hc₀ hv_p ⟨by linarith, hzv⟩).le
      have hle₁ := intervalIntegral.integral_mono_on hu_p.le hi₂₁ hi₁ fun _ hz ↦
        monotoneOn_monodRate (mem_Ici.mpr (hpv hz.1 (hz.2.trans hlt.le)))
          (mem_Ici.mpr (verticalSteadySol_pos ha hd₀ hc₀ hu_p ⟨by linarith [hz.1], hz.2⟩).le)
          (verticalSteadySol_strictAnti_height ha hd₀ hc₀ hu_p hlt ⟨by linarith [hz.1], hz.2⟩).le
      have hle₂ := intervalIntegral.integral_mono_on hlt.le hi₂₂
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        fun _ hz ↦ (monodRate_lt_one_of_nonneg (hpv (hu_p.le.trans hz.1) hz.2)).le
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hle₂; linarith
/-- Global `LipschitzWith 1` property of `verticalSpeed a d₀ c₀`. -/
theorem lipschitzWith_verticalSpeed (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    LipschitzWith 1 (verticalSpeed a d₀ c₀) := LipschitzWith.of_dist_le_mul fun h₁ h₂ ↦ by
  simpa [Real.dist_eq, abs_sub_comm] using abs_verticalSpeed_sub_le ha hd₀ hc₀ h₂ h₁
/-- Global continuity of `verticalSpeed a d₀ c₀` on `ℝ`. -/
theorem continuous_verticalSpeed (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    Continuous (verticalSpeed a d₀ c₀) := (lipschitzWith_verticalSpeed ha hd₀ hc₀).continuous
/-- Unit-interval rescaled steady concentration `ĉ_h(s) = c_h(h * s)` for `s ∈ [0, 1]`. -/
def verticalUnitSol (a d₀ c₀ h s : ℝ) : ℝ := verticalSteadySol a d₀ c₀ h (h * s)
private lemma mul_mem_Icc_of_unit (hh : 0 < h) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    h * s ∈ Icc 0 h := ⟨mul_nonneg hh.le hs.1, by nlinarith [hs.2]⟩
private lemma mul_mem_Ioo_of_unit (hh : 0 < h) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    h * s ∈ Ioo 0 h := ⟨mul_pos hh hs.1, by nlinarith [hs.2]⟩
/-- Smoothness `ContDiffOn ℝ ∞ (verticalUnitSol a d₀ c₀ h) (Icc 0 1)` for `0 < h`. -/
theorem contDiffOn_verticalUnitSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    ContDiffOn ℝ ∞ (verticalUnitSol a d₀ c₀ h) (Icc 0 1) :=
  (contDiffOn_verticalSteadySol_colony ha hd₀ hc₀ hh).comp (contDiffOn_const.mul contDiffOn_id)
    fun _ hs ↦ mul_mem_Icc_of_unit hh hs
/-- Pointwise bounds `0 < ĉ_h(s) < c₀` on `[0, 1]` for `0 < h`. -/
theorem verticalUnitSol_bounds (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 < verticalUnitSol a d₀ c₀ h s ∧ verticalUnitSol a d₀ c₀ h s < c₀ :=
  have hm := mul_mem_Icc_of_unit hh hs
  ⟨verticalSteadySol_pos ha hd₀ hc₀ hh ⟨by linarith [hm.1], hm.2⟩,
    verticalSteadySol_lt_c₀ ha hd₀ hc₀ hh ⟨by linarith [hm.1], hm.2⟩⟩
/-- Interior derivative of `verticalUnitSol a d₀ c₀ h` on `(0, 1)`. -/
theorem hasDerivAt_verticalUnitSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : HasDerivAt (verticalUnitSol a d₀ c₀ h)
      (h * derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) (h * s)) s :=
  ((hasDerivAt_verticalSteadySol_colony ha hd₀ hc₀ hh (mul_mem_Ioo_of_unit hh hs)).comp s
    (by simpa using (hasDerivAt_id' s).const_mul h)).congr_deriv (mul_comm _ h)
/-- Derivative within `[0, 1]` of `verticalUnitSol a d₀ c₀ h` for all `s ∈ [0, 1]`. -/
theorem derivWithin_verticalUnitSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) s =
      h * derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) (h * s) :=
  (((hasDerivWithinAt_verticalSteadySol_colony ha hd₀ hc₀ hh (mul_mem_Icc_of_unit hh hs)).comp s
    (by simpa using ((hasDerivAt_id' s).const_mul h).hasDerivWithinAt)
    fun _ hτ ↦ mul_mem_Icc_of_unit hh hτ).congr_deriv (mul_comm _ h)).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)
/-- Rescaled ODE `ĉ_h''(s) = h^2 * monodRate (ĉ_h(s))` on `(0, 1)`. -/
theorem deriv2_verticalUnitSol (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : deriv (deriv (verticalUnitSol a d₀ c₀ h)) s =
      h ^ 2 * monodRate (verticalUnitSol a d₀ c₀ h s) := by
  have hm := mul_mem_Ioo_of_unit hh hs; have hd_dc := (c2_colony_deriv_props hh
    (verticalSteadySol_spec ha hd₀ hc₀ hh).contDiffOn_colony).2.2 (h * s) hm
  rw [deriv2_verticalSteadySol_colony ha hd₀ hc₀ hh hm] at hd_dc
  have hcomp := (hd_dc.comp s (by simpa using (hasDerivAt_id' s).const_mul h)).const_mul h
  have hev : deriv (verticalUnitSol a d₀ c₀ h) =ᶠ[𝓝 s]
      fun y ↦ h * (derivWithin (verticalSteadySol a d₀ c₀ h) (Icc 0 h) ∘ HMul.hMul h) y :=
    eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hs) fun _ hτ ↦
      (hasDerivAt_verticalUnitSol ha hd₀ hc₀ hh hτ).deriv
  rw [Filter.EventuallyEq.deriv_eq hev, hcomp.deriv]; dsimp [verticalUnitSol]; ring
/-- Rescaled Robin boundary condition `ĉ_h'(0) = h * (d₀ / a) * (ĉ_h(0) - c₀)`. -/
theorem derivWithin_verticalUnitSol_zero (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) 0 =
      h * (d₀ / a) * (verticalUnitSol a d₀ c₀ h 0 - c₀) := by
  rw [derivWithin_verticalUnitSol ha hd₀ hc₀ hh ⟨le_rfl, zero_le_one⟩, mul_zero,
    derivWithin_verticalSteadySol_colony_zero ha hd₀ hc₀ hh, verticalUnitSol, mul_zero]; ring
/-- Rescaled Neumann boundary condition `ĉ_h'(1) = 0`. -/
theorem derivWithin_verticalUnitSol_one (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh : 0 < h) :
    derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) 1 = 0 := by
  rw [derivWithin_verticalUnitSol ha hd₀ hc₀ hh ⟨zero_le_one, le_rfl⟩, mul_one,
    derivWithin_verticalSteadySol_at_height ha hd₀ hc₀ hh, mul_zero]

end SpeedAndUnitProfile

/-! ### Part 2: Linear Robin–Neumann BVP, smooth height sensitivity, and `G'(h) > 0` -/

section HeightSensitivity
private structure LinearBVP (γ β : ℝ) (q F u du : ℝ → ℝ) : Prop where
  cont_u : ContinuousOn u (Icc 0 1)
  cont_du : ContinuousOn du (Icc 0 1)
  hd_u : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (du s) s
  hd_du : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt du (q s * u s + F s) s
  bc0 : du 0 - γ * u 0 = β
  bc1 : du 1 = 0
private lemma LinearBVP.neg {γ β : ℝ} {q F u du : ℝ → ℝ} (h : LinearBVP γ β q F u du) :
    LinearBVP γ (-β) q (fun s ↦ -F s) (fun s ↦ -u s) (fun s ↦ -du s) :=
  ⟨h.cont_u.neg, h.cont_du.neg, fun s hs ↦ (h.hd_u s hs).neg,
    fun s hs ↦ (h.hd_du s hs).neg.congr_deriv (by ring), by linarith [h.bc0],
    by rw [h.bc1, neg_zero]⟩
private lemma strictMonoOn_Icc_of_pos {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hp : ∀ s ∈ Ioo a b, 0 < f' s) :
    StrictMonoOn f (Icc a b) := strictMonoOn_of_deriv_pos (convex_Icc a b) hc fun s hs ↦ by
  rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hp s hs
private lemma strictAntiOn_Icc_of_neg {f f' : ℝ → ℝ} {a b : ℝ} (hc : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt f (f' s) s) (hn : ∀ s ∈ Ioo a b, f' s < 0) :
    StrictAntiOn f (Icc a b) := strictAntiOn_of_deriv_neg (convex_Icc a b) hc fun s hs ↦ by
  rw [interior_Icc] at hs; rw [(hd s hs).deriv]; exact hn s hs
private lemma pos_nhds_right {f : ℝ → ℝ} {s₀ : ℝ} (hc : ContinuousOn f (Icc 0 1))
    (hs₀ : s₀ ∈ Ico (0 : ℝ) 1) (hp : 0 < f s₀) :
    ∃ r, s₀ < r ∧ r < 1 ∧ ∀ τ ∈ Ioo s₀ r, 0 < f τ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.mp hc s₀ (Ico_subset_Icc_self hs₀) (f s₀) hp
  refine ⟨min ((s₀ + 1) / 2) (s₀ + δ / 2), lt_min (by linarith [hs₀.2]) (by linarith),
    (min_le_left _ _).trans_lt (by linarith [hs₀.2]), fun τ hτ ↦ ?_⟩
  have hd := h τ ⟨hs₀.1.trans hτ.1.le,
    hτ.2.le.trans ((min_le_left _ _).trans (by linarith [hs₀.2]))⟩
    (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hτ.1)]
        linarith [hτ.2, min_le_right ((s₀ + 1) / 2) (s₀ + δ / 2)])
  rw [Real.dist_eq] at hd; linarith [abs_lt.mp hd]
private lemma pos_nhds_left {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hp : 0 < f 1) :
    ∃ r, 0 < r ∧ r < 1 ∧ ∀ τ ∈ Ioo r 1, 0 < f τ := by
  obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.mp hc 1 ⟨zero_le_one, le_rfl⟩ (f 1) hp
  refine ⟨max (1 / 2 : ℝ) (1 - δ / 2), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), fun τ hτ ↦ ?_⟩
  have hd := h τ ⟨(lt_of_lt_of_le (by norm_num) (le_max_left _ _)).le.trans hτ.1.le, hτ.2.le⟩
    (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ.2)]
        linarith [hτ.1, le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
  rw [Real.dist_eq] at hd; linarith [abs_lt.mp hd]
private lemma max_on_Icc_conditions {u du R : ℝ → ℝ} {s₀ : ℝ} (hu : ContinuousOn u (Icc 0 1))
    (hdu : ContinuousOn du (Icc 0 1)) (hR : ContinuousOn R (Icc 0 1))
    (hhd_u : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (du s) s)
    (hhd_du : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt du (R s) s) (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (hmax : IsMaxOn u (Icc 0 1) s₀) : (s₀ = 0 → du 0 ≤ 0) ∧ (s₀ = 1 → 0 ≤ du 1) ∧
      (s₀ = 1 → du 1 = 0 → R 1 ≤ 0) ∧ (s₀ ∈ Ioo (0 : ℝ) 1 → du s₀ = 0 ∧ R s₀ ≤ 0) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun h1 hdu1 ↦ ?_, fun hoo ↦ ?_⟩
  · subst h0; by_contra hgt; push Not at hgt
    obtain ⟨r, hr0, hr1, hr⟩ := pos_nhds_right hdu ⟨le_rfl, zero_lt_one⟩ hgt
    exact absurd (hmax ⟨hr0.le, hr1.le⟩) (not_le_of_gt (strictMonoOn_Icc_of_pos
      (hu.mono (Icc_subset_Icc_right hr1.le)) (fun τ hτ ↦ hhd_u τ ⟨hτ.1, hτ.2.trans hr1⟩) hr
      ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0))
  · subst h1; by_contra hlt0; push Not at hlt0
    obtain ⟨r, hr0, hr1, hr⟩ := pos_nhds_left hdu.neg (neg_pos.mpr hlt0)
    exact absurd (hmax ⟨hr0.le, hr1.le⟩) (not_le_of_gt (strictAntiOn_Icc_of_neg
      (hu.mono (Icc_subset_Icc_left hr0.le)) (fun τ hτ ↦ hhd_u τ ⟨hr0.trans hτ.1, hτ.2⟩)
      (fun τ hτ ↦ neg_pos.mp (hr τ hτ)) ⟨le_rfl, hr1.le⟩ ⟨hr1.le, le_rfl⟩ hr1))
  · subst h1; by_contra hgt; push Not at hgt
    obtain ⟨r, hr0, hr1, hr⟩ := pos_nhds_left hR hgt
    have hdu_m := strictMonoOn_Icc_of_pos (hdu.mono (Icc_subset_Icc_left hr0.le))
      (fun τ hτ ↦ hhd_du τ ⟨hr0.trans hτ.1, hτ.2⟩) hr
    exact absurd (hmax ⟨hr0.le, hr1.le⟩) (not_le_of_gt (strictAntiOn_Icc_of_neg
      (hu.mono (Icc_subset_Icc_left hr0.le)) (fun τ hτ ↦ hhd_u τ ⟨hr0.trans hτ.1, hτ.2⟩)
      (fun τ hτ ↦ hdu1 ▸ hdu_m ⟨hτ.1.le, hτ.2.le⟩ ⟨hr1.le, le_rfl⟩ hτ.2)
      ⟨le_rfl, hr1.le⟩ ⟨hr1.le, le_rfl⟩ hr1))
  · have hdu0 := (hmax.isLocalMax (Icc_mem_nhds hoo.1 hoo.2)).hasDerivAt_eq_zero (hhd_u s₀ hoo)
    refine ⟨hdu0, ?_⟩; by_contra hgt; push Not at hgt
    obtain ⟨r, hr0, hr1, hr⟩ := pos_nhds_right hR ⟨hoo.1.le, hoo.2⟩ hgt
    have hsub : Icc s₀ r ⊆ Icc 0 1 := fun _ hτ ↦ ⟨hoo.1.le.trans hτ.1, hτ.2.trans hr1.le⟩
    have hdu_m := strictMonoOn_Icc_of_pos (hdu.mono hsub)
      (fun τ hτ ↦ hhd_du τ ⟨hoo.1.trans hτ.1, hτ.2.trans hr1⟩) hr
    exact absurd (hmax (hsub ⟨hr0.le, le_rfl⟩)) (not_le_of_gt (strictMonoOn_Icc_of_pos
      (hu.mono hsub) (fun τ hτ ↦ hhd_u τ ⟨hoo.1.trans hτ.1, hτ.2.trans hr1⟩)
      (fun τ hτ ↦ hdu0 ▸ hdu_m ⟨le_rfl, hr0.le⟩ (Ioo_subset_Icc_self hτ) hτ.1)
      ⟨le_rfl, hr0.le⟩ ⟨hr0.le, le_rfl⟩ hr0))
private lemma linearBVP_upper_bound {γ β q₀ MF : ℝ} {q F u du : ℝ → ℝ} (hγ : 0 < γ) (hq₀ : 0 < q₀)
    (hMF : 0 ≤ MF) (hq_cont : ContinuousOn q (Icc 0 1)) (hF_cont : ContinuousOn F (Icc 0 1))
    (hq_ge : ∀ s ∈ Icc (0 : ℝ) 1, q₀ ≤ q s) (hF_le : ∀ s ∈ Icc (0 : ℝ) 1, |F s| ≤ MF)
    (hu : LinearBVP γ β q F u du) : ∀ s ∈ Icc (0 : ℝ) 1, u s ≤ |β| / γ + MF / q₀ := by
  obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hu.cont_u
  have hcond := max_on_Icc_conditions (R := fun s ↦ q s * u s + F s) hu.cont_u hu.cont_du
    ((hq_cont.mul hu.cont_u).add hF_cont) hu.hd_u hu.hd_du hs₀ hmax
  suffices hs₀_le : u s₀ ≤ |β| / γ + MF / q₀ from fun _ hs ↦ (hmax hs).trans hs₀_le
  rcases le_or_gt (u s₀) 0 with hnp | hpos
  · exact hnp.trans (add_nonneg (div_nonneg (abs_nonneg _) hγ.le) (div_nonneg hMF hq₀.le))
  · rcases hs₀.1.eq_or_lt with rfl | hs₀_gt0
    · exact ((le_div_iff₀ hγ).mpr (by linarith [hcond.1 rfl, hu.bc0, neg_le_abs β])).trans
        (le_add_of_nonneg_right (div_nonneg hMF hq₀.le))
    · have hR : q s₀ * u s₀ + F s₀ ≤ 0 := hs₀.2.eq_or_lt.elim
        (fun h1 ↦ h1 ▸ hcond.2.2.1 h1 hu.bc1) fun hlt ↦ (hcond.2.2.2 ⟨hs₀_gt0, hlt⟩).2
      exact ((le_div_iff₀ hq₀).mpr (by nlinarith [hq_ge s₀ hs₀, neg_le_abs (F s₀), hF_le s₀ hs₀]))
        |>.trans (le_add_of_nonneg_left (div_nonneg (abs_nonneg _) hγ.le))
private lemma linearBVP_kappa_bound {h κ x q₀ MF : ℝ} {q F u du : ℝ → ℝ} (hh : 0 < h) (hκ : 0 < κ)
    (hq₀ : 0 < q₀) (hMF : 0 ≤ MF) (hq_cont : ContinuousOn q (Icc 0 1))
    (hF_cont : ContinuousOn F (Icc 0 1)) (hq_ge : ∀ s ∈ Icc (0 : ℝ) 1, q₀ ≤ q s)
    (hF_le : ∀ s ∈ Icc (0 : ℝ) 1, |F s| ≤ MF) (hu : LinearBVP (h * κ) (κ * x) q F u du) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : |u s| ≤ |x| / h + MF / q₀ := by
  have hub := linearBVP_upper_bound (mul_pos hh hκ) hq₀ hMF hq_cont hF_cont hq_ge hF_le hu s hs
  have hlb := linearBVP_upper_bound (mul_pos hh hκ) hq₀ hMF hq_cont hF_cont.neg hq_ge
    (fun τ hτ ↦ by simpa using hF_le τ hτ) hu.neg s hs
  rw [abs_neg] at hlb
  have hb : |u s| ≤ |κ * x| / (h * κ) + MF / q₀ := abs_le.mpr ⟨by linarith, hub⟩
  rwa [abs_mul, abs_of_pos hκ, mul_comm h κ, mul_div_mul_left _ _ hκ.ne'] at hb
private lemma exists_linear_ivp {q F : ℝ → ℝ} (hq : ContinuousOn q (Icc 0 1))
    (hF : ContinuousOn F (Icc 0 1)) (y₀ y₁ : ℝ) :
    ∃ y dy : ℝ → ℝ, ContinuousOn y (Icc 0 1) ∧ ContinuousOn dy (Icc 0 1) ∧ y 0 = y₀ ∧ dy 0 = y₁ ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt y (dy s) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt dy (q s * y s + F s) s) := by
  let p01 : ℝ → ℝ := fun t ↦ (projIcc 0 1 zero_le_one t : ℝ)
  have hp01 : Continuous p01 := continuous_subtype_val.comp continuous_projIcc
  let q_ext : ℝ → ℝ := fun t ↦ q (p01 t); let F_ext : ℝ → ℝ := fun t ↦ F (p01 t)
  have hq_ext : Continuous q_ext := hq.comp_continuous hp01 fun x ↦ (projIcc 0 1 zero_le_one x).2
  have hF_ext : Continuous F_ext := hF.comp_continuous hp01 fun x ↦ (projIcc 0 1 zero_le_one x).2
  obtain ⟨X, hX⟩ := ODE.exists_isGlobalODESolutionIci
    (f := fun t (p : ℝ × ℝ) ↦ (p.2, q_ext t * p.1 + F_ext t)) (L := fun t ↦ 1 + |q_ext t|)
    (continuous_const.add hq_ext.abs).continuousOn
    (fun p ↦ (continuous_const.prodMk ((hq_ext.mul continuous_const).add hF_ext)).continuousOn)
    (fun t _ p₁ p₂ ↦ by
      rw [Prod.norm_def]; refine max_le ((norm_snd_le (p₁ - p₂)).trans
        (le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_nonneg (q_ext t)]))) ?_
      change ‖q_ext t * p₁.1 + F_ext t - (q_ext t * p₂.1 + F_ext t)‖ ≤ _
      rw [show q_ext t * p₁.1 + F_ext t - (q_ext t * p₂.1 + F_ext t) = q_ext t * (p₁.1 - p₂.1)
        by ring, norm_mul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left (norm_fst_le (p₁ - p₂)) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (y₀, y₁)
  exact ⟨fun t ↦ (X t).1, fun t ↦ (X t).2, continuous_fst.comp_continuousOn (hX.continuousOn_Icc 1),
    continuous_snd.comp_continuousOn (hX.continuousOn_Icc 1), congrArg Prod.fst hX.apply_zero,
    congrArg Prod.snd hX.apply_zero,
    fun s hs ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hX.hasDerivAt hs.1),
    fun s hs ↦ ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      (hX.hasDerivAt hs.1)).congr_deriv
        (by simp [q_ext, F_ext, p01, Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)])⟩
private lemma exists_linearBVP {γ β q₀ : ℝ} {q F : ℝ → ℝ} (hγ : 0 < γ) (hq₀ : 0 < q₀)
    (hq_cont : ContinuousOn q (Icc 0 1)) (hF_cont : ContinuousOn F (Icc 0 1))
    (hq_ge : ∀ s ∈ Icc (0 : ℝ) 1, q₀ ≤ q s) : ∃ u du : ℝ → ℝ, LinearBVP γ β q F u du := by
  obtain ⟨φ, dφ, hφ_c, hdφ_c, hφ0, hdφ0, hφ_hd, hdφ_hd⟩ :=
    exists_linear_ivp hq_cont (continuousOn_const (c := (0 : ℝ))) 1 γ
  have hφ_pos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < φ s := by
    by_contra hnot; push Not at hnot; obtain ⟨s₁, hs₁, hφ_le0⟩ := hnot
    let Z := {s ∈ Icc (0 : ℝ) 1 | φ s ≤ 0}; let s₀ := sInf Z
    have hZ_ne : Z.Nonempty := ⟨s₁, hs₁, hφ_le0⟩; have hZ_bdd : BddBelow Z := ⟨0, fun _ h ↦ h.1.1⟩
    have hs₀_m : s₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_csInf hZ_ne fun _ h ↦ h.1.1, (csInf_le hZ_bdd ⟨hs₁, hφ_le0⟩).trans hs₁.2⟩
    have hφ_s₀ : φ s₀ ≤ 0 := by
      by_contra hgt; push Not at hgt
      obtain ⟨δ, hδ, h⟩ := Metric.continuousOn_iff.mp hφ_c s₀ hs₀_m (φ s₀) hgt
      obtain ⟨z, hzZ, hlt⟩ := (csInf_lt_iff hZ_bdd hZ_ne).mp (lt_add_of_pos_right s₀ hδ)
      have hd := h z hzZ.1 (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hZ_bdd hzZ))]; linarith)
      rw [Real.dist_eq] at hd; linarith [abs_lt.mp hd, hzZ.2]
    have hs₀_pos : 0 < s₀ := lt_of_le_of_ne hs₀_m.1 fun h ↦ by rw [← h, hφ0] at hφ_s₀; linarith
    have hdφ_m := strictMonoOn_Icc_of_pos (hdφ_c.mono (Icc_subset_Icc_right hs₀_m.2))
      (fun τ hτ ↦ hdφ_hd τ ⟨hτ.1, hτ.2.trans_le hs₀_m.2⟩) fun τ hτ ↦ by
        have hτm : τ ∈ Icc (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2.le.trans hs₀_m.2⟩
        rw [add_zero]; exact mul_pos (hq₀.trans_le (hq_ge τ hτm))
          (lt_of_not_ge fun hle ↦ not_le_of_gt hτ.2 (csInf_le hZ_bdd ⟨hτm, hle⟩))
    have hφ_m := strictMonoOn_Icc_of_pos (hφ_c.mono (Icc_subset_Icc_right hs₀_m.2))
      (fun τ hτ ↦ hφ_hd τ ⟨hτ.1, hτ.2.trans_le hs₀_m.2⟩)
      (fun τ hτ ↦ hγ.trans (hdφ0 ▸ hdφ_m ⟨le_rfl, hs₀_pos.le⟩ (Ioo_subset_Icc_self hτ) hτ.1))
      ⟨le_rfl, hs₀_pos.le⟩ ⟨hs₀_pos.le, le_rfl⟩ hs₀_pos
    linarith [hφ0, hφ_s₀]
  have hdφ1_pos : 0 < dφ 1 := hγ.trans (hdφ0 ▸ strictMonoOn_Icc_of_pos hdφ_c hdφ_hd (fun τ hτ ↦ by
    rw [add_zero]; exact mul_pos (hq₀.trans_le (hq_ge τ (Ioo_subset_Icc_self hτ)))
      (hφ_pos τ (Ioo_subset_Icc_self hτ))) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_lt_one)
  obtain ⟨ψ, dψ, hψ_c, hdψ_c, hψ0, hdψ0, hψ_hd, hdψ_hd⟩ := exists_linear_ivp hq_cont hF_cont 0 β
  let α := dψ 1 / dφ 1
  exact ⟨fun s ↦ ψ s - α * φ s, fun s ↦ dψ s - α * dφ s, hψ_c.sub (hφ_c.const_mul α),
    hdψ_c.sub (hdφ_c.const_mul α), fun s hs ↦ (hψ_hd s hs).sub ((hφ_hd s hs).const_mul α),
    fun s hs ↦ ((hdψ_hd s hs).sub ((hdφ_hd s hs).const_mul α)).congr_deriv (by ring),
    by rw [hdψ0, hdφ0, hψ0, hφ0]; ring, by dsimp [α]; rw [div_mul_cancel₀ _ hdφ1_pos.ne', sub_self]⟩
private lemma unitSol_linear_props {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : let u := verticalUnitSol a d₀ c₀ h; let du := derivWithin u (Icc 0 1)
    ContinuousOn u (Icc 0 1) ∧ ContinuousOn du (Icc 0 1) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt u (du s) s) ∧
      (∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt du (h ^ 2 * monodRate (u s)) s) := by
  have hc2 := (contDiffOn_verticalUnitSol ha hd₀ hc₀ hh).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)
  obtain ⟨hhdw, hdu_c, hd2⟩ := c2_colony_deriv_props zero_lt_one hc2
  exact ⟨hc2.continuousOn, hdu_c,
    fun s hs ↦ (hhdw s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2),
    fun s hs ↦ (hd2 s hs).congr_deriv (deriv2_verticalUnitSol ha hd₀ hc₀ hh hs)⟩
private lemma monodRate_unit_cont {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContinuousOn (fun s ↦ monodRate (verticalUnitSol a d₀ c₀ h s)) (Icc 0 1) :=
  contDiffOn_monodRate.continuousOn.comp (contDiffOn_verticalUnitSol ha hd₀ hc₀ hh).continuousOn
    fun _ hs ↦ mem_Ioi.mpr (by linarith [(verticalUnitSol_bounds ha hd₀ hc₀ hh hs).1])
private lemma monodRate_taylor_eq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    monodRate x - monodRate y = (x - y) / (1 + y) ^ 2 - (x - y) ^ 2 / ((1 + x) * (1 + y) ^ 2) := by
  rw [monodRate_sub_monodRate (by linarith) (by linarith)]
  field_simp [(by linarith : x + 1 ≠ 0), (by linarith : y + 1 ≠ 0),
    (by linarith : 1 + x ≠ 0), (by linarith : 1 + y ≠ 0)]; ring
private lemma abs_mul_monodRate_sub_le {c₁ c₂ u₁ u₂ : ℝ} (hc₂ : 0 ≤ c₂) (hu₁ : 0 ≤ u₁)
    (hu₂ : 0 ≤ u₂) : |c₁ * monodRate u₁ - c₂ * monodRate u₂| ≤ |c₁ - c₂| + c₂ * |u₁ - u₂| :=
  (show c₁ * monodRate u₁ - c₂ * monodRate u₂ =
    (c₁ - c₂) * monodRate u₁ + c₂ * (monodRate u₁ - monodRate u₂) by ring) ▸
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul, abs_of_nonneg (monodRate_nonneg hu₁), abs_of_nonneg hc₂]
      linarith [mul_le_mul_of_nonneg_left (monodRate_lt_one_of_nonneg hu₁).le
        (abs_nonneg (c₁ - c₂)), mul_le_mul_of_nonneg_left (abs_monodRate_sub_le hu₁ hu₂) hc₂])
private lemma one_add_unit_cont {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContinuousOn (fun s ↦ 1 + verticalUnitSol a d₀ c₀ h s) (Icc 0 1) :=
  continuousOn_const.add (contDiffOn_verticalUnitSol ha hd₀ hc₀ hh).continuousOn
private def unitSensCoeff (a d₀ c₀ h s : ℝ) : ℝ := h ^ 2 / (1 + verticalUnitSol a d₀ c₀ h s) ^ 2
private lemma unitSensCoeff_props {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ContinuousOn (unitSensCoeff a d₀ c₀ h) (Icc 0 1) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, h ^ 2 / (1 + c₀) ^ 2 ≤ unitSensCoeff a d₀ c₀ h s) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, unitSensCoeff a d₀ c₀ h s ≤ h ^ 2) :=
  ⟨continuousOn_const.div ((one_add_unit_cont ha hd₀ hc₀ hh).pow 2)
      fun _ hs ↦ pow_ne_zero 2 (by linarith [(verticalUnitSol_bounds ha hd₀ hc₀ hh hs).1]),
    fun _ hs ↦ have hb := verticalUnitSol_bounds ha hd₀ hc₀ hh hs
      div_le_div_of_nonneg_left (sq_nonneg h) (pow_pos (by linarith [hb.1]) 2)
        (pow_le_pow_left₀ (by linarith [hb.1]) (by linarith [hb.2]) 2),
    fun _ hs ↦ div_le_self (sq_nonneg h)
      (by nlinarith [(verticalUnitSol_bounds ha hd₀ hc₀ hh hs).1])⟩
private lemma exists_unitSensitivity_pair {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    ∃ v dv : ℝ → ℝ, LinearBVP (h * (d₀ / a)) ((d₀ / a) * (verticalUnitSol a d₀ c₀ h 0 - c₀))
      (unitSensCoeff a d₀ c₀ h) (fun s ↦ 2 * h * monodRate (verticalUnitSol a d₀ c₀ h s)) v dv :=
  have hq := unitSensCoeff_props ha hd₀ hc₀ hh
  exists_linearBVP (mul_pos hh (div_pos hd₀ ha))
    (div_pos (sq_pos_of_pos hh) (pow_pos (by linarith) 2)) hq.1
    ((monodRate_unit_cont ha hd₀ hc₀ hh).const_mul (2 * h)) hq.2.1
/-- Height sensitivity `v_h = ∂_h ĉ_h` solving the linearized Robin–Neumann BVP on `[0, 1]`. -/
def verticalUnitSensitivity (a d₀ c₀ h : ℝ) : ℝ → ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h then
    (exists_unitSensitivity_pair hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose else fun _ ↦ 0
private def verticalUnitSensitivityDeriv (a d₀ c₀ h : ℝ) : ℝ → ℝ :=
  if hcond : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ ∧ 0 < h then
    (exists_unitSensitivity_pair hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2).choose_spec.choose
  else fun _ ↦ 0
private lemma verticalUnitSensitivity_spec {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    LinearBVP (h * (d₀ / a)) ((d₀ / a) * (verticalUnitSol a d₀ c₀ h 0 - c₀))
      (unitSensCoeff a d₀ c₀ h) (fun s ↦ 2 * h * monodRate (verticalUnitSol a d₀ c₀ h s))
      (verticalUnitSensitivity a d₀ c₀ h) (verticalUnitSensitivityDeriv a d₀ c₀ h) := by
  simp only [verticalUnitSensitivity, verticalUnitSensitivityDeriv, ha, hd₀, hc₀, hh, and_self,
    ↓reduceDIte]
  exact (exists_unitSensitivity_pair ha hd₀ hc₀ hh).choose_spec.choose_spec
private lemma local_lipschitz_verticalUnitSol {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    ∃ L > 0, ∀ h₁ ∈ Icc (h / 2) (3 * h / 2), ∀ h₂ ∈ Icc (h / 2) (3 * h / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      |verticalUnitSol a d₀ c₀ h₁ s - verticalUnitSol a d₀ c₀ h₂ s| ≤ L * |h₁ - h₂| := by
  let q₀ := (h / 2) ^ 2 / (1 + c₀) ^ 2
  let bnd {ρ} (hρ : 0 < ρ) {τ} (hτ : τ ∈ Icc (0 : ℝ) 1) := verticalUnitSol_bounds ha hd₀ hc₀ hρ hτ
  have hq₀ : 0 < q₀ := div_pos (sq_pos_of_pos (half_pos hh)) (pow_pos (by linarith) 2)
  refine ⟨2 * c₀ / h + 3 * h / q₀ + 1, by positivity, fun h₁ hh₁ h₂ hh₂ s hs ↦ ?_⟩
  have hh₁_p := (half_pos hh).trans_le hh₁.1; have hh₂_p := (half_pos hh).trans_le hh₂.1
  obtain ⟨hu₁_c, hdu₁_c, hhd_u₁, hhd_du₁⟩ := unitSol_linear_props ha hd₀ hc₀ hh₁_p
  obtain ⟨hu₂_c, hdu₂_c, hhd_u₂, hhd_du₂⟩ := unitSol_linear_props ha hd₀ hc₀ hh₂_p
  let u₁ := verticalUnitSol a d₀ c₀ h₁; let u₂ := verticalUnitSol a d₀ c₀ h₂
  have hsol : LinearBVP (h₁ * (d₀ / a)) ((d₀ / a) * ((h₁ - h₂) * (u₂ 0 - c₀)))
      (fun τ ↦ h₁ ^ 2 / ((1 + u₁ τ) * (1 + u₂ τ))) (fun τ ↦ (h₁ ^ 2 - h₂ ^ 2) * monodRate (u₂ τ))
      (fun τ ↦ u₁ τ - u₂ τ) (fun τ ↦ derivWithin u₁ (Icc 0 1) τ - derivWithin u₂ (Icc 0 1) τ) :=
    ⟨hu₁_c.sub hu₂_c, hdu₁_c.sub hdu₂_c, fun τ hτ ↦ (hhd_u₁ τ hτ).sub (hhd_u₂ τ hτ),
      fun τ hτ ↦ ((hhd_du₁ τ hτ).sub (hhd_du₂ τ hτ)).congr_deriv (by
        have h1 := (bnd hh₁_p (Ioo_subset_Icc_self hτ)).1
        have h2 := (bnd hh₂_p (Ioo_subset_Icc_self hτ)).1
        rw [show h₁ ^ 2 * monodRate (u₁ τ) - h₂ ^ 2 * monodRate (u₂ τ) = h₁ ^ 2 *
          (monodRate (u₁ τ) - monodRate (u₂ τ)) + (h₁ ^ 2 - h₂ ^ 2) * monodRate (u₂ τ) by ring,
          monodRate_sub_monodRate (by linarith) (by linarith)]; ring),
      by rw [derivWithin_verticalUnitSol_zero ha hd₀ hc₀ hh₁_p,
             derivWithin_verticalUnitSol_zero ha hd₀ hc₀ hh₂_p]; ring,
      by rw [derivWithin_verticalUnitSol_one ha hd₀ hc₀ hh₁_p,
             derivWithin_verticalUnitSol_one ha hd₀ hc₀ hh₂_p, sub_self]⟩
  have hb := linearBVP_kappa_bound hh₁_p (div_pos hd₀ ha) hq₀ (MF := 3 * h * |h₁ - h₂|)
    (by positivity) (continuousOn_const.div ((one_add_unit_cont ha hd₀ hc₀ hh₁_p).mul
      (one_add_unit_cont ha hd₀ hc₀ hh₂_p)) fun _ hτ ↦
        mul_ne_zero (by linarith [(bnd hh₁_p hτ).1]) (by linarith [(bnd hh₂_p hτ).1]))
    ((monodRate_unit_cont ha hd₀ hc₀ hh₂_p).const_mul (h₁ ^ 2 - h₂ ^ 2)) (fun τ hτ ↦ by
      have b₁ := bnd hh₁_p hτ; have b₂ := bnd hh₂_p hτ
      change q₀ ≤ h₁ ^ 2 / ((1 + u₁ τ) * (1 + u₂ τ))
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (half_pos hh).le hh₁.1 2)
        (pow_pos (by linarith) 2).le).trans (div_le_div_of_nonneg_left (sq_nonneg h₁)
          (mul_pos (by linarith [b₁.1]) (by linarith [b₂.1]))
          (by nlinarith [b₁.1, b₁.2, b₂.1, b₂.2])))
    (fun τ hτ ↦ by
      have b₂ := bnd hh₂_p hτ; change |(h₁ ^ 2 - h₂ ^ 2) * monodRate (u₂ τ)| ≤ _
      rw [show h₁ ^ 2 - h₂ ^ 2 = (h₁ + h₂) * (h₁ - h₂) by ring, abs_mul, abs_mul,
        abs_of_pos (monodRate_pos b₂.1)]
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul (abs_le.mpr ⟨by linarith [hh₁.1, hh₂.1],
        by linarith [hh₁.2, hh₂.2]⟩ : |h₁ + h₂| ≤ 3 * h) (monodRate_lt_one_of_nonneg b₂.1.le).le
        (monodRate_pos b₂.1).le (by linarith)) (abs_nonneg (h₁ - h₂))]) hsol hs
  have b₂0 := bnd hh₂_p ⟨le_rfl, zero_le_one⟩
  have h1 : |(h₁ - h₂) * (u₂ 0 - c₀)| / h₁ ≤ (2 * c₀ / h) * |h₁ - h₂| := by
    refine (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hh) hh₁.1).trans ?_
    rw [abs_mul, abs_of_neg (sub_neg.mpr b₂0.2), show |h₁ - h₂| * -(u₂ 0 - c₀) / (h / 2) =
      (2 * (c₀ - u₂ 0) / h) * |h₁ - h₂| by ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith [b₂0.1]) hh.le)
      (abs_nonneg _)
  have := abs_nonneg (h₁ - h₂)
  linarith [show 3 * h * |h₁ - h₂| / q₀ = (3 * h / q₀) * |h₁ - h₂| by ring,
    show (2 * c₀ / h + 3 * h / q₀ + 1) * |h₁ - h₂| =
      (2 * c₀ / h) * |h₁ - h₂| + (3 * h / q₀) * |h₁ - h₂| + |h₁ - h₂| by ring]
private lemma uniform_diff_quotient_unitSol {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) :
    ∃ K > 0, ∀ ρ ∈ Icc (h / 2) (3 * h / 2), ρ ≠ h → ∀ s ∈ Icc (0 : ℝ) 1,
      |(verticalUnitSol a d₀ c₀ ρ s - verticalUnitSol a d₀ c₀ h s) / (ρ - h) -
        verticalUnitSensitivity a d₀ c₀ h s| ≤ K * |ρ - h| := by
  obtain ⟨L, hL_pos, hL⟩ := local_lipschitz_verticalUnitSol ha hd₀ hc₀ hh
  let bnd {ν} (hν : 0 < ν) {τ} (hτ : τ ∈ Icc (0 : ℝ) 1) := verticalUnitSol_bounds ha hd₀ hc₀ hν hτ
  have hq := unitSensCoeff_props ha hd₀ hc₀ hh
  let q₀ := h ^ 2 / (1 + c₀) ^ 2; let CF := 1 + 2 * h * L + h ^ 2 * L ^ 2
  have hq₀ : 0 < q₀ := div_pos (sq_pos_of_pos hh) (pow_pos (by linarith) 2)
  refine ⟨L / h + CF / q₀ + 1, by positivity, fun ρ hρ hne s hs ↦ ?_⟩
  have hρ_p : 0 < ρ := (half_pos hh).trans_le hρ.1; have hδ_ne : ρ - h ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨huρ_c, hduρ_c, hhd_uρ, hhd_duρ⟩ := unitSol_linear_props ha hd₀ hc₀ hρ_p
  obtain ⟨huh_c, hduh_c, hhd_uh, hhd_duh⟩ := unitSol_linear_props ha hd₀ hc₀ hh
  have hvh := verticalUnitSensitivity_spec ha hd₀ hc₀ hh
  let uρ := verticalUnitSol a d₀ c₀ ρ; let uh := verticalUnitSol a d₀ c₀ h
  let FR : ℝ → ℝ := fun τ ↦ ((ρ + h) * monodRate (uρ τ) - 2 * h * monodRate (uh τ)) -
    h ^ 2 * ((uρ τ - uh τ) ^ 2 / (ρ - h)) / ((1 + uρ τ) * (1 + uh τ) ^ 2)
  have hR_sol : LinearBVP (h * (d₀ / a)) ((d₀ / a) * (uρ 0 - uh 0)) (unitSensCoeff a d₀ c₀ h) FR
      (fun τ ↦ (uρ τ - uh τ) / (ρ - h) - verticalUnitSensitivity a d₀ c₀ h τ)
      (fun τ ↦ (derivWithin uρ (Icc 0 1) τ - derivWithin uh (Icc 0 1) τ) / (ρ - h) -
        verticalUnitSensitivityDeriv a d₀ c₀ h τ) :=
    ⟨((huρ_c.sub huh_c).div_const (ρ - h)).sub hvh.cont_u,
      ((hduρ_c.sub hduh_c).div_const (ρ - h)).sub hvh.cont_du,
      fun τ hτ ↦ (((hhd_uρ τ hτ).sub (hhd_uh τ hτ)).div_const (ρ - h)).sub (hvh.hd_u τ hτ),
      fun τ hτ ↦ ((((hhd_duρ τ hτ).sub (hhd_duh τ hτ)).div_const (ρ - h)).sub
        (hvh.hd_du τ hτ)).congr_deriv (by
          have bρ := (bnd hρ_p (Ioo_subset_Icc_self hτ)).1.le
          have bh := (bnd hh (Ioo_subset_Icc_self hτ)).1.le
          rw [show (ρ ^ 2 * monodRate (uρ τ) - h ^ 2 * monodRate (uh τ)) / (ρ - h) =
              (ρ + h) * monodRate (uρ τ) + h ^ 2 * ((monodRate (uρ τ) - monodRate (uh τ)) / (ρ - h))
              by field_simp [hδ_ne]; ring, monodRate_taylor_eq bρ bh]
          dsimp [FR, unitSensCoeff, uρ, uh]
          field_simp [hδ_ne, (by linarith : 1 + verticalUnitSol a d₀ c₀ h τ ≠ 0),
            (by linarith : 1 + verticalUnitSol a d₀ c₀ ρ τ ≠ 0)]; ring),
      by rw [derivWithin_verticalUnitSol_zero ha hd₀ hc₀ hρ_p,
           derivWithin_verticalUnitSol_zero ha hd₀ hc₀ hh,
           show (ρ * (d₀ / a) * (uρ 0 - c₀) - h * (d₀ / a) * (uh 0 - c₀)) / (ρ - h) = h * (d₀ / a) *
             ((uρ 0 - uh 0) / (ρ - h)) + (d₀ / a) * (uρ 0 - c₀) by field_simp [hδ_ne]; ring]
         linarith [hvh.bc0],
      by rw [derivWithin_verticalUnitSol_one ha hd₀ hc₀ hρ_p,
             derivWithin_verticalUnitSol_one ha hd₀ hc₀ hh, sub_self, zero_div, hvh.bc1, sub_self]⟩
  have hh_m : h ∈ Icc (h / 2) (3 * h / 2) := ⟨by linarith, by linarith⟩
  have hb := linearBVP_kappa_bound hh (div_pos hd₀ ha) hq₀ (MF := CF * |ρ - h|) (by positivity) hq.1
    ((((monodRate_unit_cont ha hd₀ hc₀ hρ_p).const_mul (ρ + h)).sub
        ((monodRate_unit_cont ha hd₀ hc₀ hh).const_mul (2 * h))).sub
      (((((huρ_c.sub huh_c).pow 2).div_const (ρ - h)).const_mul (h ^ 2)).div
        ((one_add_unit_cont ha hd₀ hc₀ hρ_p).mul ((one_add_unit_cont ha hd₀ hc₀ hh).pow 2))
        fun _ hτ ↦ mul_ne_zero (by linarith [(bnd hρ_p hτ).1])
          (pow_ne_zero 2 (by linarith [(bnd hh hτ).1])))) hq.2.1 (fun τ hτ ↦ by
      have bρ := bnd hρ_p hτ; have bh := bnd hh hτ; have hd_le := hL ρ hρ h hh_m τ hτ
      have ht1 : |(ρ + h) * monodRate (uρ τ) - 2 * h * monodRate (uh τ)| ≤
          (1 + 2 * h * L) * |ρ - h| := by
        have hm := abs_mul_monodRate_sub_le (c₁ := ρ + h) (c₂ := 2 * h) (by positivity)
          bρ.1.le bh.1.le
        rw [show ρ + h - 2 * h = ρ - h by ring] at hm
        nlinarith [mul_le_mul_of_nonneg_left hd_le (by positivity : 0 ≤ 2 * h)]
      have ht2 : |h ^ 2 * ((uρ τ - uh τ) ^ 2 / (ρ - h)) / ((1 + uρ τ) * (1 + uh τ) ^ 2)| ≤
          h ^ 2 * L ^ 2 * |ρ - h| := by
        rw [abs_div, abs_mul, abs_div, abs_of_nonneg (sq_nonneg h), abs_pow, abs_of_pos
          (mul_pos (by linarith [bρ.1] : 0 < 1 + uρ τ)
            (pow_pos (by linarith [bh.1] : 0 < 1 + uh τ) 2))]
        refine (div_le_self (by positivity) (by nlinarith [bρ.1, bh.1])).trans ?_
        rw [mul_div_assoc', div_le_iff₀ (abs_pos.mpr hδ_ne)]
        nlinarith [mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hd_le 2) (sq_nonneg h)]
      exact (abs_sub _ _).trans (by dsimp [CF]; nlinarith)) hR_sol hs
  have hβ : |uρ 0 - uh 0| / h ≤ (L / h) * |ρ - h| := (div_mul_eq_mul_div L h _).symm ▸
      div_le_div_of_nonneg_right (hL ρ hρ h hh_m 0 ⟨le_rfl, zero_le_one⟩) hh.le
  have := abs_nonneg (ρ - h)
  linarith [show CF * |ρ - h| / q₀ = (CF / q₀) * |ρ - h| by ring, show (L / h + CF / q₀ + 1) *
    |ρ - h| = (L / h) * |ρ - h| + (CF / q₀) * |ρ - h| + |ρ - h| by ring]
/-- Height differentiability of `ρ ↦ verticalUnitSol a d₀ c₀ ρ s` at `h > 0` on `[0, 1]`. -/
theorem hasDerivAt_verticalUnitSol_height {a d₀ c₀ h s : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun ρ ↦ verticalUnitSol a d₀ c₀ ρ s) (verticalUnitSensitivity a d₀ c₀ h s) h := by
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  obtain ⟨K, hK_pos, hK⟩ := uniform_diff_quotient_unitSol ha hd₀ hc₀ hh; intro ε hε
  filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem (Ioo_mem_nhds (by linarith : h / 2 < h)
    (by linarith : h < 3 * h / 2)) (ball_mem_nhds h (div_pos hε hK_pos))),
    self_mem_nhdsWithin] with ρ hρ_m hρ_ne
  rw [mem_compl_singleton_iff] at hρ_ne; rw [slope_def_field, Real.dist_eq]
  exact lt_of_le_of_lt (hK ρ (Ioo_subset_Icc_self hρ_m.1) hρ_ne s hs)
    ((lt_div_iff₀' hK_pos).mp (by simpa [Real.dist_eq] using hρ_m.2))
/-- Height derivative of the expansion speed `G(h)` at `h > 0`:
`HasDerivAt (verticalSpeed a d₀ c₀) (-(d₀ / a) * verticalUnitSensitivity a d₀ c₀ h 0) h`. -/
theorem hasDerivAt_verticalSpeed {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) :
    HasDerivAt (verticalSpeed a d₀ c₀) (-(d₀ / a) * verticalUnitSensitivity a d₀ c₀ h 0) h :=
  ((((hasDerivAt_const h c₀).sub (hasDerivAt_verticalUnitSol_height ha hd₀ hc₀ hh
    ⟨le_rfl, zero_le_one⟩)).const_mul (d₀ / a)).congr_deriv (by ring)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (Ioi_mem_nhds hh) fun ρ hρ ↦ by
        dsimp [verticalUnitSol]; rw [verticalSpeed_of_pos hρ, mul_zero])
private lemma continuousOn_unitSensitivity_zero {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) : ContinuousOn (fun ρ ↦ verticalUnitSensitivity a d₀ c₀ ρ 0) (Ioi 0) := by
  intro h hh_mem; have hh : 0 < h := hh_mem; refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨L, hL_pos, hL⟩ := local_lipschitz_verticalUnitSol ha hd₀ hc₀ hh
  let bnd {ν} (hν : 0 < ν) {τ} (hτ : τ ∈ Icc (0 : ℝ) 1) := verticalUnitSol_bounds ha hd₀ hc₀ hν hτ
  have hκ : 0 < d₀ / a := div_pos hd₀ ha; have hq := unitSensCoeff_props ha hd₀ hc₀ hh
  let q₀ := h ^ 2 / (1 + c₀) ^ 2
  have hq₀ : 0 < q₀ := div_pos (sq_pos_of_pos hh) (pow_pos (by linarith) 2)
  let Mv := 2 * c₀ / h + 3 * h / ((h / 2) ^ 2 / (1 + c₀) ^ 2)
  have hv_bdd : ∀ ρ ∈ Icc (h / 2) (3 * h / 2), ∀ s ∈ Icc (0 : ℝ) 1,
      |verticalUnitSensitivity a d₀ c₀ ρ s| ≤ Mv := fun ρ hρ s hs ↦ by
    have hρ_p := (half_pos hh).trans_le hρ.1; have hqρ := unitSensCoeff_props ha hd₀ hc₀ hρ_p
    have hb := linearBVP_kappa_bound hρ_p hκ
      (div_pos (sq_pos_of_pos hρ_p) (pow_pos (by linarith) 2)) (MF := 3 * h) (by linarith)
      hqρ.1 ((monodRate_unit_cont ha hd₀ hc₀ hρ_p).const_mul (2 * ρ)) hqρ.2.1 (fun τ hτ ↦ by
        have bρ := bnd hρ_p hτ; change |2 * ρ * monodRate (verticalUnitSol a d₀ c₀ ρ τ)| ≤ 3 * h
        rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * ρ), abs_of_pos (monodRate_pos bρ.1)]
        nlinarith [hρ.2, monodRate_lt_one_of_nonneg bρ.1.le])
      (verticalUnitSensitivity_spec ha hd₀ hc₀ hρ_p) hs
    have b0 := bnd hρ_p ⟨le_rfl, zero_le_one⟩
    have hβ0 : |verticalUnitSol a d₀ c₀ ρ 0 - c₀| / ρ ≤ 2 * c₀ / h := by
      refine (div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hh) hρ.1).trans ?_
      rw [abs_of_neg (sub_neg.mpr b0.2), show -(verticalUnitSol a d₀ c₀ ρ 0 - c₀) / (h / 2) =
        2 * (c₀ - verticalUnitSol a d₀ c₀ ρ 0) / h by ring]
      exact div_le_div_of_nonneg_right (by linarith [b0.1]) hh.le
    have hF_div : 3 * h / (ρ ^ 2 / (1 + c₀) ^ 2) ≤ 3 * h / ((h / 2) ^ 2 / (1 + c₀) ^ 2) :=
      div_le_div_of_nonneg_left (by linarith)
        (div_pos (sq_pos_of_pos (half_pos hh)) (pow_pos (by linarith) 2))
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (half_pos hh).le hρ.1 2)
          (pow_pos (by linarith) 2).le)
    dsimp [Mv]; linarith
  let CF := (3 * h + 2 * h ^ 2 * L) * Mv + 2 + 2 * h * L
  let Ctot := (Mv + L) / h + CF / q₀ + 1; have hCtot_pos : 0 < Ctot := by positivity
  rw [Metric.continuousAt_iff]; intro ε hε
  refine ⟨min (h / 2) (ε / Ctot), lt_min (half_pos hh) (div_pos hε hCtot_pos), fun ρ hρ_d ↦ ?_⟩
  rw [Real.dist_eq] at hρ_d ⊢
  have hρ_m : ρ ∈ Icc (h / 2) (3 * h / 2) :=
    have h1 := abs_lt.mp (hρ_d.trans_le (min_le_left _ _)); ⟨by linarith, by linarith⟩
  have hh_m : h ∈ Icc (h / 2) (3 * h / 2) := ⟨by linarith, by linarith⟩
  have hρ_p : 0 < ρ := (half_pos hh).trans_le hρ_m.1
  have hvρ := verticalUnitSensitivity_spec ha hd₀ hc₀ hρ_p
  have hvh := verticalUnitSensitivity_spec ha hd₀ hc₀ hh
  let uρ := verticalUnitSol a d₀ c₀ ρ; let uh := verticalUnitSol a d₀ c₀ h
  let vρ := verticalUnitSensitivity a d₀ c₀ ρ; let vh := verticalUnitSensitivity a d₀ c₀ h
  let FΔ : ℝ → ℝ := fun τ ↦ (unitSensCoeff a d₀ c₀ ρ τ - unitSensCoeff a d₀ c₀ h τ) * vρ τ +
    (2 * ρ * monodRate (uρ τ) - 2 * h * monodRate (uh τ))
  have hsol : LinearBVP (h * (d₀ / a)) ((d₀ / a) * ((ρ - h) * vρ 0 + (uρ 0 - uh 0)))
      (unitSensCoeff a d₀ c₀ h) FΔ (fun τ ↦ vρ τ - vh τ)
      (fun τ ↦ verticalUnitSensitivityDeriv a d₀ c₀ ρ τ -
        verticalUnitSensitivityDeriv a d₀ c₀ h τ) :=
    ⟨hvρ.cont_u.sub hvh.cont_u, hvρ.cont_du.sub hvh.cont_du,
      fun τ hτ ↦ (hvρ.hd_u τ hτ).sub (hvh.hd_u τ hτ),
      fun τ hτ ↦ ((hvρ.hd_du τ hτ).sub (hvh.hd_du τ hτ)).congr_deriv (by dsimp [FΔ]; ring),
      by dsimp [vρ, vh, uρ, uh]; linarith [hvρ.bc0, hvh.bc0], by rw [hvρ.bc1, hvh.bc1, sub_self]⟩
  have hb := linearBVP_kappa_bound hh hκ hq₀ (MF := CF * |ρ - h|) (by positivity) hq.1
    ((((unitSensCoeff_props ha hd₀ hc₀ hρ_p).1.sub hq.1).mul hvρ.cont_u).add
      (((monodRate_unit_cont ha hd₀ hc₀ hρ_p).const_mul (2 * ρ)).sub
        ((monodRate_unit_cont ha hd₀ hc₀ hh).const_mul (2 * h)))) hq.2.1 (fun τ hτ ↦ by
      have bρ := bnd hρ_p hτ; have bh := bnd hh hτ; have hu_d := hL ρ hρ_m h hh_m τ hτ
      have hq_d : |unitSensCoeff a d₀ c₀ ρ τ - unitSensCoeff a d₀ c₀ h τ| ≤
          (3 * h + 2 * h ^ 2 * L) * |ρ - h| := by
        dsimp [unitSensCoeff]; have hdρ : 0 < 1 + uρ τ := by linarith [bρ.1]
        change |ρ ^ 2 / (1 + uρ τ) ^ 2 - h ^ 2 / (1 + uh τ) ^ 2| ≤ _
        rw [show ρ ^ 2 / (1 + uρ τ) ^ 2 - h ^ 2 / (1 + uh τ) ^ 2 = (ρ + h) * (ρ - h) /
          (1 + uρ τ) ^ 2 + h ^ 2 * (1 / (1 + uρ τ) ^ 2 - 1 / (1 + uh τ) ^ 2) by ring]
        refine (abs_add_le _ _).trans ?_
        have hd1 : |(ρ + h) * (ρ - h) / (1 + uρ τ) ^ 2| ≤ 3 * h * |ρ - h| := by
          rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hdρ),
            abs_of_pos (by linarith : 0 < ρ + h)]
          exact (div_le_self (by positivity) (by nlinarith [bρ.1])).trans
            (mul_le_mul_of_nonneg_right (by linarith [hρ_m.2]) (abs_nonneg _))
        rw [abs_mul, abs_of_nonneg (sq_nonneg h)]
        have hd2 := abs_deriv_monodRate_sub_le bρ.1.le bh.1.le
        nlinarith [mul_le_mul_of_nonneg_left (hd2.trans (by linarith : 2 * _ ≤ 2 * (L * |ρ - h|)))
          (sq_nonneg h)]
      have hm_d : |2 * ρ * monodRate (uρ τ) - 2 * h * monodRate (uh τ)| ≤
          (2 + 2 * h * L) * |ρ - h| := by
        have hm := abs_mul_monodRate_sub_le (c₁ := 2 * ρ) (c₂ := 2 * h) (by positivity)
          bρ.1.le bh.1.le
        rw [show 2 * ρ - 2 * h = 2 * (ρ - h) by ring, abs_mul,
          abs_of_pos (zero_lt_two (α := ℝ))] at hm
        nlinarith [mul_le_mul_of_nonneg_left hu_d (by positivity : 0 ≤ 2 * h)]
      change |FΔ τ| ≤ _; dsimp [FΔ]; refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      have hp := mul_le_mul hq_d (hv_bdd ρ hρ_m τ hτ) (abs_nonneg _) (by positivity)
      dsimp [CF]; nlinarith) hsol ⟨le_rfl, zero_le_one⟩
  have hβ : |(ρ - h) * vρ 0 + (uρ 0 - uh 0)| / h ≤ ((Mv + L) / h) * |ρ - h| := by
    rw [div_mul_eq_mul_div]; refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) hh.le
    rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left (hv_bdd ρ hρ_m 0 ⟨le_rfl, zero_le_one⟩)
      (abs_nonneg (ρ - h)), hL ρ hρ_m h hh_m 0 ⟨le_rfl, zero_le_one⟩]
  have htot : |vρ 0 - vh 0| ≤ Ctot * |ρ - h| := by
    dsimp [Ctot]; have := abs_nonneg (ρ - h)
    linarith [show CF * |ρ - h| / q₀ = (CF / q₀) * |ρ - h| by ring,
      show ((Mv + L) / h + CF / q₀ + 1) * |ρ - h| =
        ((Mv + L) / h) * |ρ - h| + (CF / q₀) * |ρ - h| + |ρ - h| by ring]
  exact lt_of_le_of_lt htot ((lt_div_iff₀' hCtot_pos).mp (hρ_d.trans_le (min_le_right _ _)))
/-- `C^1` regularity `ContDiffOn ℝ 1 (verticalSpeed a d₀ c₀) (Ioi 0)` of `G` on `(0, ∞)`. -/
theorem contDiffOn_verticalSpeed {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) :
    ContDiffOn ℝ 1 (verticalSpeed a d₀ c₀) (Ioi 0) :=
  (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) isOpen_Ioi.uniqueDiffOn).mpr
    ⟨fun h hh ↦ (hasDerivAt_verticalSpeed ha hd₀ hc₀ hh).differentiableAt.differentiableWithinAt,
      by simp, contDiffOn_zero.mpr (((continuousOn_unitSensitivity_zero ha hd₀ hc₀).const_mul
        (-(d₀ / a))).congr fun h hh ↦ by
          rw [derivWithin_of_isOpen isOpen_Ioi hh, (hasDerivAt_verticalSpeed ha hd₀ hc₀ hh).deriv])⟩
private lemma unscaled_sensitivity_neg {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : ∀ s ∈ Icc (0 : ℝ) 1, verticalUnitSensitivity a d₀ c₀ h s -
      (s / h) * derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) s < 0 := by
  have hκ : 0 < d₀ / a := div_pos hd₀ ha; have hvh := verticalUnitSensitivity_spec ha hd₀ hc₀ hh
  obtain ⟨_, hduh_c, hhd_uh, hhd_duh⟩ := unitSol_linear_props ha hd₀ hc₀ hh
  let duh := derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1)
  let w : ℝ → ℝ := fun s ↦ verticalUnitSensitivity a d₀ c₀ h s - (s / h) * duh s
  let dw : ℝ → ℝ := fun s ↦ verticalUnitSensitivityDeriv a d₀ c₀ h s - (1 / h) * duh s -
    s * h * monodRate (verticalUnitSol a d₀ c₀ h s)
  have hw_c : ContinuousOn w (Icc 0 1) := hvh.cont_u.sub ((continuousOn_id.div_const h).mul hduh_c)
  have hdw_c : ContinuousOn dw (Icc 0 1) := (hvh.cont_du.sub (hduh_c.const_mul (1 / h))).sub
    ((continuousOn_id.mul_const h).mul (monodRate_unit_cont ha hd₀ hc₀ hh))
  have hhd_w : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt w (dw s) s := fun s hs ↦
    ((hvh.hd_u s hs).sub (((hasDerivAt_id' s).div_const h).mul (hhd_duh s hs))).congr_deriv
      (by dsimp [dw, duh]; field_simp [hh.ne']; ring)
  have hhd_dw : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt dw (unitSensCoeff a d₀ c₀ h s * w s) s :=
    fun s hs ↦ by
      have hb := verticalUnitSol_bounds ha hd₀ hc₀ hh (Ioo_subset_Icc_self hs)
      have hm_hd : HasDerivAt (fun τ ↦ monodRate (verticalUnitSol a d₀ c₀ h τ))
          (1 / (1 + verticalUnitSol a d₀ c₀ h s) ^ 2 * duh s) s :=
        ((hasDerivAt_monodRate (u := verticalUnitSol a d₀ c₀ h s)
          (by linarith [hb.1])).comp s (hhd_uh s hs)).congr_deriv (by rw [add_comm])
      have hs_hd := ((hasDerivAt_id' s).mul_const h |>.congr_deriv (one_mul h)).mul hm_hd
      exact (((hvh.hd_du s hs).sub ((hhd_duh s hs).const_mul (1 / h))).sub hs_hd).congr_deriv (by
        dsimp [unitSensCoeff, w, duh]
        field_simp [hh.ne', (by linarith : 1 + verticalUnitSol a d₀ c₀ h s ≠ 0)]; ring)
  have hdw0 : dw 0 = h * (d₀ / a) * w 0 := by
    have hv0 := hvh.bc0; dsimp [dw, w, duh]; rw [derivWithin_verticalUnitSol_zero ha hd₀ hc₀ hh]
    have h1 : 1 / h * (h * (d₀ / a) * (verticalUnitSol a d₀ c₀ h 0 - c₀)) =
      (d₀ / a) * (verticalUnitSol a d₀ c₀ h 0 - c₀) := by field_simp [hh.ne']
    simp only [zero_mul, zero_div, sub_zero] at *; linarith
  have hdw1_neg : dw 1 < 0 := by
    dsimp [dw, duh]; rw [hvh.bc1, derivWithin_verticalUnitSol_one ha hd₀ hc₀ hh, mul_zero,
      sub_self, one_mul, zero_sub, neg_lt_zero]
    exact mul_pos hh (monodRate_pos (verticalUnitSol_bounds ha hd₀ hc₀ hh ⟨zero_le_one, le_rfl⟩).1)
  have hq := unitSensCoeff_props ha hd₀ hc₀ hh; have hR_c := hq.1.mul hw_c
  have hw_np : ∀ s ∈ Icc (0 : ℝ) 1, w s ≤ 0 := by
    obtain ⟨s₀, hs₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hw_c
    have hcond := max_on_Icc_conditions (R := fun s ↦ unitSensCoeff a d₀ c₀ h s * w s)
      hw_c hdw_c hR_c hhd_w hhd_dw hs₀ hmax
    suffices hnp : w s₀ ≤ 0 from fun _ hs ↦ (hmax hs).trans hnp
    by_contra hpos; push Not at hpos; rcases hs₀.1.eq_or_lt with rfl | hs₀_gt0
    · linarith [hcond.1 rfl, hdw0, mul_pos (mul_pos hh hκ) hpos]
    · exact hs₀.2.eq_or_lt.elim (fun h1 ↦ by linarith [hcond.2.1 h1]) fun hs₀_lt1 ↦ by
        linarith [mul_pos ((div_pos (sq_pos_of_pos hh) (pow_pos (by linarith) 2)).trans_le
          (hq.2.1 s₀ hs₀)) hpos, (hcond.2.2.2 ⟨hs₀_gt0, hs₀_lt1⟩).2]
  intro s₁ hs₁; refine lt_of_le_of_ne (hw_np s₁ hs₁) fun hw_s₁ ↦ ?_
  have hw_s₁' : w s₁ = 0 := hw_s₁
  have hcond₁ := max_on_Icc_conditions (R := fun s ↦ unitSensCoeff a d₀ c₀ h s * w s)
    hw_c hdw_c hR_c hhd_w hhd_dw hs₁ fun τ hτ ↦ (hw_np τ hτ).trans_eq hw_s₁'.symm
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_ne hs₁.2 fun h1 ↦ by linarith [hcond₁.2.1 h1, h1 ▸ hdw1_neg]
  have hdw_s₁ : dw s₁ = 0 := hs₁.1.eq_or_lt.elim
    (fun h0 ↦ by subst h0; rw [hdw0, hw_s₁', mul_zero]) fun hgt ↦ (hcond₁.2.2.2 ⟨hgt, hs₁_lt1⟩).1
  let K := h ^ 2 + 1; let E : ℝ → ℝ := fun τ ↦ ((w τ) ^ 2 + (dw τ) ^ 2) * Real.exp (-K * τ)
  have hhd_E : ∀ τ ∈ Ioo s₁ 1, HasDerivAt E
      ((2 * (1 + unitSensCoeff a d₀ c₀ h τ) * (w τ * dw τ) - K * ((w τ) ^ 2 + (dw τ) ^ 2)) *
        Real.exp (-K * τ)) τ := fun τ hτ ↦ by
    have ho : τ ∈ Ioo (0 : ℝ) 1 := ⟨hs₁.1.trans_lt hτ.1, hτ.2⟩
    have hd1 : HasDerivAt (fun x ↦ (w x) ^ 2 + (dw x) ^ 2)
        (2 * (1 + unitSensCoeff a d₀ c₀ h τ) * (w τ * dw τ)) τ :=
      (((hhd_w τ ho).pow 2).add ((hhd_dw τ ho).pow 2)).congr_deriv (by
        change (2 : ℕ) * w τ ^ (2 - 1) * dw τ +
          (2 : ℕ) * dw τ ^ (2 - 1) * (unitSensCoeff a d₀ c₀ h τ * w τ) = _; push_cast; ring)
    have hexp : HasDerivAt (fun x ↦ Real.exp (-K * x)) (-K * Real.exp (-K * τ)) τ :=
      ((hasDerivAt_id' τ).const_mul (-K)).exp.congr_deriv (by ring)
    exact (hd1.mul hexp).congr_deriv (by ring)
  have hE_c : ContinuousOn E (Icc s₁ 1) :=
    (((hw_c.pow 2).add (hdw_c.pow 2)).mono (Icc_subset_Icc_left hs₁.1)).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hE_le := antitoneOn_of_deriv_nonpos (convex_Icc s₁ 1) hE_c
    (by rw [interior_Icc]; exact fun τ hτ ↦ (hhd_E τ hτ).differentiableAt.differentiableWithinAt)
    (by rw [interior_Icc]; intro τ hτ; rw [(hhd_E τ hτ).deriv]
        have hq_nn : 0 ≤ unitSensCoeff a d₀ c₀ h τ := div_nonneg (sq_nonneg h) (sq_nonneg _)
        have hq_le : 1 + unitSensCoeff a d₀ c₀ h τ ≤ K := by
          dsimp [K]; linarith [hq.2.2 τ ⟨hs₁.1.trans hτ.1.le, hτ.2.le⟩]
        have hcs : 2 * |w τ * dw τ| ≤ (w τ) ^ 2 + (dw τ) ^ 2 := by
          nlinarith [sq_nonneg (|w τ| - |dw τ|), sq_abs (w τ), sq_abs (dw τ), abs_mul (w τ) (dw τ)]
        exact mul_nonpos_of_nonpos_of_nonneg
          (by nlinarith [le_abs_self (w τ * dw τ), abs_nonneg (w τ * dw τ)]) (Real.exp_pos _).le)
    ⟨le_rfl, hs₁_lt1.le⟩ ⟨hs₁_lt1.le, le_rfl⟩ hs₁_lt1.le
  dsimp [E] at hE_le; rw [hw_s₁', hdw_s₁] at hE_le
  have h1p : 0 < ((w 1) ^ 2 + (dw 1) ^ 2) * Real.exp (-K * 1) := mul_pos
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hdw1_neg.ne)) (Real.exp_pos _)
  linarith [show ((0 : ℝ) ^ 2 + 0 ^ 2) * Real.exp (-K * s₁) = 0 by ring]
/-- Strict negativity `verticalUnitSensitivity a d₀ c₀ h 0 < 0` for `0 < h`. -/
theorem verticalUnitSensitivity_zero_neg {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) : verticalUnitSensitivity a d₀ c₀ h 0 < 0 := by
  simpa [zero_div, zero_mul, sub_zero] using
    unscaled_sensitivity_neg ha hd₀ hc₀ hh 0 ⟨le_rfl, zero_le_one⟩
/-- Strict positivity `0 < deriv (verticalSpeed a d₀ c₀) h` for all `h > 0`. -/
theorem deriv_verticalSpeed_pos {a d₀ c₀ h : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh : 0 < h) : 0 < deriv (verticalSpeed a d₀ c₀) h := by
  rw [(hasDerivAt_verticalSpeed ha hd₀ hc₀ hh).deriv]
  nlinarith [verticalUnitSensitivity_zero_neg ha hd₀ hc₀ hh, div_pos hd₀ ha]
/-- Height differentiability and `∂_h c_h(z) < 0` for fixed `z ∈ (-a, h)` and `h > 0`. -/
theorem deriv_verticalSteadySol_height_neg {a d₀ c₀ h z : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh : 0 < h) (hz : z ∈ Ioo (-a) h) :
    DifferentiableAt ℝ (fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z) h ∧
      deriv (fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z) h < 0 := by
  rcases le_or_gt z 0 with hz0 | hz_pos
  · have hd0 := hasDerivAt_verticalUnitSol_height ha hd₀ hc₀ hh ⟨le_rfl, zero_le_one⟩
    have hhd : HasDerivAt (fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z)
        ((1 + z / a) * verticalUnitSensitivity a d₀ c₀ h 0) h :=
      (((((hd0.sub_const c₀).div_const a).mul_const z).add hd0).congr_deriv
        (by field_simp [ha.ne']; ring)).congr_of_eventuallyEq
          (eventuallyEq_of_mem (Ioi_mem_nhds hh) fun ρ hρ ↦ by
            dsimp [verticalUnitSol]; rw [verticalSteadySol_agar_eq ha hd₀ hc₀ hρ hz0, mul_zero])
    exact ⟨hhd.differentiableAt, by
      rw [hhd.deriv, show 1 + z / a = (a + z) / a by field_simp [ha.ne']]
      exact mul_neg_of_pos_of_neg (div_pos (by linarith [hz.1]) ha)
        (verticalUnitSensitivity_zero_neg ha hd₀ hc₀ hh)⟩
  · let s₀ := z / h; have hs₀ : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hz_pos hh, (div_lt_one hh).mpr hz.2⟩
    let Lval := verticalUnitSensitivity a d₀ c₀ h s₀ -
      (s₀ / h) * derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) s₀
    have hL_neg : Lval < 0 := unscaled_sensitivity_neg ha hd₀ hc₀ hh s₀ (Ioo_subset_Icc_self hs₀)
    suffices hhd : HasDerivAt (fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z) Lval h from
      ⟨hhd.differentiableAt, by rwa [hhd.deriv]⟩
    rw [hasDerivAt_iff_tendsto_slope]
    obtain ⟨K, hK_pos, hK⟩ := uniform_diff_quotient_unitSol ha hd₀ hc₀ hh
    have hquot : HasDerivAt (fun ρ ↦ verticalUnitSol a d₀ c₀ h (z / ρ))
        (-(s₀ / h) * derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) s₀) h :=
      (HasDerivAt.comp h (hasDerivAt_verticalUnitSol ha hd₀ hc₀ hh hs₀)
        ((hasDerivAt_const h z).div (hasDerivAt_id h) hh.ne')).congr_deriv (by
          rw [derivWithin_verticalUnitSol ha hd₀ hc₀ hh (Ioo_subset_Icc_self hs₀)]
          dsimp [s₀]; field_simp [hh.ne']; ring)
    have hdiff0 : Tendsto (fun ρ ↦ (verticalUnitSol a d₀ c₀ ρ (z / ρ) -
        verticalUnitSol a d₀ c₀ h (z / ρ)) / (ρ - h) -
        verticalUnitSensitivity a d₀ c₀ h (z / ρ)) (𝓝[≠] h) (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem
        (Ioo_mem_nhds (max_lt (by linarith : h / 2 < h) hz.2) (by linarith : h < 3 * h / 2))
        (ball_mem_nhds h (div_pos hε hK_pos))), self_mem_nhdsWithin] with ρ hρ hne
      rw [mem_compl_singleton_iff] at hne; rw [Real.dist_eq, sub_zero]
      have hρ_p : 0 < ρ := hz_pos.trans (lt_of_le_of_lt (le_max_right _ _) hρ.1.1)
      exact lt_of_le_of_lt (hK ρ ⟨(le_max_left _ _).trans hρ.1.1.le, hρ.1.2.le⟩ hne (z / ρ)
        ⟨(div_pos hz_pos hρ_p).le, (div_le_one hρ_p).mpr ((le_max_right _ _).trans hρ.1.1.le)⟩)
        ((lt_div_iff₀' hK_pos).mp (by simpa [Real.dist_eq] using hρ.2))
    have h1 : Tendsto (fun ρ ↦ (verticalUnitSol a d₀ c₀ ρ (z / ρ) -
        verticalUnitSol a d₀ c₀ h (z / ρ)) / (ρ - h)) (𝓝[≠] h)
        (𝓝 (verticalUnitSensitivity a d₀ c₀ h s₀)) := by
      simpa using hdiff0.add (((verticalUnitSensitivity_spec ha hd₀ hc₀ hh).cont_u.continuousAt
        (Icc_mem_nhds hs₀.1 hs₀.2)).tendsto.comp
        ((continuousAt_const.div continuousAt_id hh.ne').tendsto.mono_left nhdsWithin_le_nhds))
    rw [show Lval = verticalUnitSensitivity a d₀ c₀ h s₀ +
      (-(s₀ / h) * derivWithin (verticalUnitSol a d₀ c₀ h) (Icc 0 1) s₀) by dsimp [Lval]; ring]
    refine (h1.add (hasDerivAt_iff_tendsto_slope.mp hquot)).congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hh), self_mem_nhdsWithin] with
      ρ (hρ : 0 < ρ) _
    simp only [slope_def_field, verticalUnitSol, mul_div_cancel₀ z hρ.ne',
      mul_div_cancel₀ z hh.ne']; ring

end HeightSensitivity

/-! ### Part 3: Moving-boundary equivalences and global well-posedness -/

section MovingBoundaryWellPosedness
private lemma exists_movingHeight_ray {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (h₀ : ℝ) : ∃ H : ℝ → ℝ, ODE.IsGlobalODESolutionIci (fun _ x ↦ verticalSpeed a d₀ c₀ x) h₀ H :=
  ODE.exists_isGlobalODESolutionIci (f := fun _ x ↦ verticalSpeed a d₀ c₀ x) (L := fun _ ↦ (1 : ℝ))
    continuousOn_const (fun _ ↦ continuousOn_const) (fun _ _ u v ↦ by
      simpa [Real.norm_eq_abs, one_mul] using abs_verticalSpeed_sub_le ha hd₀ hc₀ v u) h₀
/-- Height `h(t)` solving `h'(t) = G(h(t))` on `[0, ∞)`, `h(0) = h₀`, linear on `(-∞, 0)`. -/
def verticalMovingHeight (a d₀ c₀ h₀ t : ℝ) : ℝ :=
  if h : 0 < a ∧ 0 < d₀ ∧ 0 < c₀ then
    if 0 ≤ t then (exists_movingHeight_ray h.1 h.2.1 h.2.2 h₀).choose t
    else h₀ + t * verticalSpeed a d₀ c₀ h₀
  else h₀
/-- Nutrient concentration field `c(z, t) = c_{h(t)}(z)` of the vertical moving-boundary system. -/
def verticalMovingConc (a d₀ c₀ h₀ z t : ℝ) : ℝ :=
  verticalSteadySol a d₀ c₀ (verticalMovingHeight a d₀ c₀ h₀ t) z
/-- Colony pressure field `p(z, t)` of the pressure-coupled vertical moving-boundary system. -/
def verticalMovingPressure (a d₀ c₀ h₀ z t : ℝ) : ℝ :=
  let ht := verticalMovingHeight a d₀ c₀ h₀ t
  verticalMovingConc a d₀ c₀ h₀ ht t - verticalMovingConc a d₀ c₀ h₀ z t +
    (d₀ / a) * (verticalMovingConc a d₀ c₀ h₀ 0 t - c₀) * (z - ht)
private lemma deriv2_congr_open {f g : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hfg : EqOn f g U)
    {z : ℝ} (hz : z ∈ U) : deriv (deriv f) z = deriv (deriv g) z :=
  Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (hU.mem_nhds hz) fun _ hw ↦
    Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (hU.mem_nhds hw) hfg))
private lemma verticalMovingHeight_isGlobalSol {a d₀ c₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (h₀ : ℝ) : ODE.IsGlobalODESolutionIci (fun _ x ↦ verticalSpeed a d₀ c₀ x) h₀
      (verticalMovingHeight a d₀ c₀ h₀) := by
  have hH := (exists_movingHeight_ray ha hd₀ hc₀ h₀).choose_spec
  have heq : EqOn (verticalMovingHeight a d₀ c₀ h₀)
      (exists_movingHeight_ray ha hd₀ hc₀ h₀).choose (Ici 0) :=
    fun t ht ↦ by simp [verticalMovingHeight, ha, hd₀, hc₀, ht.out]
  exact ⟨hH.continuousOn.congr heq, (heq le_rfl).trans hH.apply_zero,
    fun t ht ↦ heq ht ▸ (hH.hasDerivWithinAt ht).congr heq (heq ht)⟩
/-- Initial condition `verticalMovingHeight a d₀ c₀ h₀ 0 = h₀`. -/
theorem verticalMovingHeight_zero (a d₀ c₀ h₀ : ℝ) : verticalMovingHeight a d₀ c₀ h₀ 0 = h₀ := by
  by_cases h : 0 < a ∧ 0 < d₀ ∧ 0 < c₀
  · exact (verticalMovingHeight_isGlobalSol h.1 h.2.1 h.2.2 h₀).apply_zero
  · simp [verticalMovingHeight, h]
/-- Two-sided derivative `h'(t) = verticalSpeed a d₀ c₀ (h(t))` for all `t ≥ 0`. -/
theorem hasDerivAt_verticalMovingHeight {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (ht : 0 ≤ t) : HasDerivAt (verticalMovingHeight a d₀ c₀ h₀)
      (verticalSpeed a d₀ c₀ (verticalMovingHeight a d₀ c₀ h₀ t)) t := by
  have hsol := verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀
  rcases ht.eq_or_lt with rfl | ht_pos
  · have hd_r := hsol.hasDerivWithinAt le_rfl; rw [verticalMovingHeight_zero] at hd_r ⊢
    let g : ℝ → ℝ := fun τ ↦ h₀ + τ * verticalSpeed a d₀ c₀ h₀
    have hg : HasDerivAt g (verticalSpeed a d₀ c₀ h₀) 0 :=
      (((hasDerivAt_id' (0 : ℝ)).mul_const _).const_add h₀).congr_deriv (by ring)
    have heq_l : EqOn (verticalMovingHeight a d₀ c₀ h₀) g (Iic 0) := fun τ hτ ↦
      hτ.out.eq_or_lt.elim (fun h0 ↦ by simp [h0, verticalMovingHeight_zero, g]) fun hlt ↦ by
        simp [verticalMovingHeight, ha, hd₀, hc₀, not_le.mpr hlt, g]
    exact hasDerivWithinAt_univ.mp ((ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
      (le_total 0 x).imp id id⟩ : Ici (0 : ℝ) ∪ Iic 0 = univ) ▸
        hd_r.union (hg.hasDerivWithinAt.congr heq_l (heq_l le_rfl)))
  · exact hsol.hasDerivAt ht_pos
/-- Lower bound `h₀ ≤ verticalMovingHeight a d₀ c₀ h₀ t` for all `t ≥ 0`. -/
theorem le_verticalMovingHeight {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (ht : 0 ≤ t) : h₀ ≤ verticalMovingHeight a d₀ c₀ h₀ t := by
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀).continuousOn
    (fun τ hτ ↦ (hasDerivAt_verticalMovingHeight ha hd₀ hc₀
      (interior_subset hτ)).differentiableAt.differentiableWithinAt) fun τ hτ ↦ by
      rw [(hasDerivAt_verticalMovingHeight ha hd₀ hc₀ (interior_subset hτ)).deriv]
      exact verticalSpeed_nonneg ha hd₀ hc₀ _
  simpa [verticalMovingHeight_zero] using hmono le_rfl ht ht
/-- Strict positivity `0 < verticalMovingHeight a d₀ c₀ h₀ t` for `0 < h₀` and `t ≥ 0`. -/
theorem verticalMovingHeight_pos {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh₀ : 0 < h₀) (ht : 0 ≤ t) : 0 < verticalMovingHeight a d₀ c₀ h₀ t :=
  hh₀.trans_le (le_verticalMovingHeight ha hd₀ hc₀ ht)
/-- Strict monotonicity of `verticalMovingHeight a d₀ c₀ h₀` on `[0, ∞)` when `0 < h₀`. -/
theorem strictMonoOn_verticalMovingHeight {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) : StrictMonoOn (verticalMovingHeight a d₀ c₀ h₀) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀).continuousOn fun τ hτ ↦ by
      rw [(hasDerivAt_verticalMovingHeight ha hd₀ hc₀ (interior_subset hτ)).deriv]
      exact verticalSpeed_pos ha hd₀ hc₀
        (verticalMovingHeight_pos ha hd₀ hc₀ hh₀ (interior_subset hτ))
/-- `C^2([0, ∞))` regularity of the colony height trajectory `verticalMovingHeight a d₀ c₀ h₀`. -/
theorem contDiffOn_verticalMovingHeight {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) : ContDiffOn ℝ 2 (verticalMovingHeight a d₀ c₀ h₀) (Ici 0) := by
  let h := verticalMovingHeight a d₀ c₀ h₀
  have hdw : ∀ t ∈ Ici (0 : ℝ), derivWithin h (Ici 0) t = verticalSpeed a d₀ c₀ (h t) :=
    fun t ht ↦ (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Ici 0 t ht)
  have hdiff : DifferentiableOn ℝ h (Ici 0) := fun t ht ↦
    (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht).differentiableAt.differentiableWithinAt
  have hc1 : ContDiffOn ℝ 1 h (Ici 0) :=
    (contDiffOn_succ_iff_derivWithin (n := (0 : ℕ)) (uniqueDiffOn_Ici 0)).mpr ⟨hdiff, by simp,
      contDiffOn_zero.mpr (((continuous_verticalSpeed ha hd₀ hc₀).comp_continuousOn
        (verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀).continuousOn).congr hdw)⟩
  exact (contDiffOn_succ_iff_derivWithin (n := (1 : ℕ)) (uniqueDiffOn_Ici 0)).mpr ⟨hdiff, by simp,
    ((contDiffOn_verticalSpeed ha hd₀ hc₀).comp hc1 fun t ht ↦
      verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht).congr hdw⟩
/-- Classical solution predicate for the expanded agar-colony vertical moving-boundary system. -/
structure IsVerticalMovingSol (a d₀ c₀ h₀ : ℝ) (c : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop where
  cont_h : ContinuousOn h (Ici 0)
  at_zero : h 0 = h₀
  height_pos : ∀ t > 0, 0 < h t
  steady : ∀ t > 0, IsVerticalSteadySol a d₀ c₀ (h t) (fun z ↦ c z t)
  height_ode : ∀ t > 0, HasDerivAt h (-(d₀ / a) * (c 0 t - c₀)) t
/-- Classical solution predicate for the compact colony-only `[0, h(t)]` moving-boundary system. -/
structure IsVerticalCompactMovingSol (a d₀ c₀ h₀ : ℝ) (c : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop where
  cont_h : ContinuousOn h (Ici 0)
  at_zero : h 0 = h₀
  height_pos : ∀ t > 0, 0 < h t
  nonneg : ∀ t > 0, ∀ z ∈ Icc 0 (h t), 0 ≤ c z t
  contDiffOn_colony : ∀ t > 0, ContDiffOn ℝ 2 (fun z ↦ c z t) (Icc 0 (h t))
  deriv2_colony : ∀ t > 0, ∀ z ∈ Ioo 0 (h t), deriv (deriv (fun w ↦ c w t)) z = monodRate (c z t)
  robin_zero : ∀ t > 0, derivWithin (fun z ↦ c z t) (Icc 0 (h t)) 0 = (d₀ / a) * (c 0 t - c₀)
  neumann_height : ∀ t > 0, derivWithin (fun z ↦ c z t) (Icc 0 (h t)) (h t) = 0
  height_ode : ∀ t > 0, HasDerivAt h (-(d₀ / a) * (c 0 t - c₀)) t
/-- Affine extension of a colony nutrient profile across the agar layer `[-a, 0]`. -/
def verticalAgarExtend (a c₀ : ℝ) (c : ℝ → ℝ → ℝ) (z t : ℝ) : ℝ :=
  if z < 0 then ((c 0 t - c₀) / a) * z + c 0 t else c z t
/-- Equivalence of the expanded agar-colony and compact colony-only `[0, h(t)]` systems. -/
theorem isVerticalMovingSol_iff_compact {a d₀ c₀ h₀ : ℝ} {c : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hc₀ : 0 ≤ c₀) :
    IsVerticalMovingSol a d₀ c₀ h₀ c h ↔ IsVerticalCompactMovingSol a d₀ c₀ h₀ c h ∧
      ∀ t > 0, EqOn (fun z ↦ c z t) (fun z ↦ verticalAgarExtend a c₀ c z t) (Icc (-a) (h t)) := by
  constructor
  · exact fun hm ↦ ⟨⟨hm.cont_h, hm.at_zero, hm.height_pos,
      fun t ht z hz ↦ (hm.steady t ht).nonneg ⟨by linarith [hz.1], hz.2⟩,
      fun t ht ↦ (hm.steady t ht).contDiffOn_colony,
        fun t ht z hz ↦ (hm.steady t ht).deriv2_colony hz,
      fun t ht ↦ (hm.steady t ht).derivWithin_colony_zero ha,
      fun t ht ↦ (hm.steady t ht).derivWithin_at_height, hm.height_ode⟩, fun t ht z hz ↦
        (lt_or_ge z 0).elim (fun hlt ↦ by simp [verticalAgarExtend, hlt,
          (hm.steady t ht).agar_eq ha ⟨hz.1, hlt.le⟩])
          fun hge ↦ by simp [verticalAgarExtend, not_lt.mpr hge]⟩
  · rintro ⟨hc, heq⟩; refine ⟨hc.cont_h, hc.at_zero, hc.height_pos, fun t ht ↦ ?_, hc.height_ode⟩
    have hh := hc.height_pos t ht; let g : ℝ → ℝ := fun z ↦ ((c 0 t - c₀) / a) * z + c 0 t
    have hg_hd : ∀ z : ℝ, HasDerivAt g ((c 0 t - c₀) / a) z := fun z ↦ by
      simpa [g] using ((hasDerivAt_id' z).const_mul ((c 0 t - c₀) / a)).add_const (c 0 t)
    have hg_c2 : ContDiffOn ℝ 2 g (Icc (-a) 0) :=
      (contDiffOn_const.mul contDiffOn_id).add contDiffOn_const
    have hA : ∀ z ∈ Icc (-a) 0, verticalAgarExtend a c₀ c z t = g z := fun z hz ↦ by
      rcases hz.2.eq_or_lt with rfl | hlt <;> simp [verticalAgarExtend, g, *]
    have hC : ∀ z ∈ Icc 0 (h t), verticalAgarExtend a c₀ c z t = c z t :=
      fun z hz ↦ by simp [verticalAgarExtend, not_lt.mpr hz.1]
    have hA' : EqOn (fun z ↦ verticalAgarExtend a c₀ c z t) g (Icc (-a) 0) := hA
    have hC' : EqOn (fun z ↦ verticalAgarExtend a c₀ c z t) (fun z ↦ c z t) (Icc 0 (h t)) := hC
    have hsteady_ext : IsVerticalSteadySol a d₀ c₀ (h t)
        (fun z ↦ verticalAgarExtend a c₀ c z t) := by
      rw [isVerticalSteadySol_def]
      refine ⟨by rw [← Icc_union_Icc_eq_Icc (by linarith) hh.le]
                 exact (hg_c2.continuousOn.congr hA').union_of_isClosed
                   ((hc.contDiffOn_colony t ht).continuousOn.congr hC') isClosed_Icc isClosed_Icc,
        fun z hz ↦ (lt_or_ge z 0).elim (fun hlt ↦ by
          rw [hA z ⟨hz.1, hlt.le⟩, show g z = ((-z) / a) * c₀ + ((a + z) / a) * c 0 t by
            dsimp [g]; field_simp [ha.ne']; ring]
          exact add_nonneg (mul_nonneg (div_nonneg (by linarith) ha.le) hc₀)
            (mul_nonneg (div_nonneg (by linarith [hz.1]) ha.le) (hc.nonneg t ht 0 ⟨le_rfl, hh.le⟩)))
          fun hge ↦ (hC z ⟨hge, hz.2⟩).symm ▸ hc.nonneg t ht z ⟨hge, hz.2⟩,
        hg_c2.congr hA', fun z hz ↦ by
          rw [deriv2_congr_open isOpen_Ioo (hA'.mono Ioo_subset_Icc_self) hz,
            show deriv g = fun _ ↦ (c 0 t - c₀) / a from funext fun w ↦ (hg_hd w).deriv,
            deriv_const],
        (hc.contDiffOn_colony t ht).congr hC', fun z hz ↦ by
          rw [deriv2_congr_open isOpen_Ioo (hC'.mono Ioo_subset_Icc_self) hz,
            hc.deriv2_colony t ht z hz, hC z (Ioo_subset_Icc_self hz)],
        by rw [derivWithin_congr hC' (hC 0 ⟨le_rfl, hh.le⟩),
             derivWithin_congr hA' (hA 0 ⟨by linarith, le_rfl⟩),
             (hg_hd 0).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc (neg_lt_zero.mpr ha) 0
               ⟨by linarith, le_rfl⟩), hc.robin_zero t ht]; ring,
        by rw [hA (-a) ⟨le_rfl, by linarith⟩]; dsimp [g]; field_simp [ha.ne']; ring,
        by rw [derivWithin_congr hC' (hC (h t) ⟨hh.le, le_rfl⟩), hc.neumann_height t ht]⟩
    exact hsteady_ext.congr ha.le hh.le (heq t ht).symm
/-- Classical solution predicate for the pressure-coupled vertical moving-boundary system. -/
structure IsVerticalPressureMovingSol (a d₀ c₀ h₀ : ℝ) (c p : ℝ → ℝ → ℝ) (h : ℝ → ℝ) : Prop where
  cont_h : ContinuousOn h (Ici 0)
  at_zero : h 0 = h₀
  height_pos : ∀ t > 0, 0 < h t
  steady : ∀ t > 0, IsVerticalSteadySol a d₀ c₀ (h t) (fun z ↦ c z t)
  contDiffOn_p : ∀ t > 0, ContDiffOn ℝ 2 (fun z ↦ p z t) (Icc 0 (h t))
  deriv2_p : ∀ t > 0, ∀ z ∈ Ioo 0 (h t), deriv (deriv (fun w ↦ p w t)) z = -monodRate (c z t)
  neumann_p_zero : ∀ t > 0, derivWithin (fun z ↦ p z t) (Icc 0 (h t)) 0 = 0
  dirichlet_p_height : ∀ t > 0, p (h t) t = 0
  height_ode : ∀ t > 0, HasDerivAt h (-derivWithin (fun z ↦ p z t) (Icc 0 (h t)) (h t)) t
private lemma eq_const_on_Icc_of_deriv_zero {α β : ℝ} {f : ℝ → ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn f (Icc α β)) (hd : ∀ z ∈ Ioo α β, HasDerivAt f 0 z) :
    ∀ z ∈ Icc α β, f z = f α ∧ f z = f β := fun z hz ↦ by
  have hdiff : DifferentiableOn ℝ f (interior (Icc α β)) := by
    rw [interior_Icc]; exact fun w hw ↦ (hd w hw).differentiableAt.differentiableWithinAt
  have hm := monotoneOn_of_deriv_nonneg (convex_Icc α β) hc hdiff
    (by rw [interior_Icc]; intro w hw; rw [(hd w hw).deriv])
  have ha := antitoneOn_of_deriv_nonpos (convex_Icc α β) hc hdiff
    (by rw [interior_Icc]; intro w hw; rw [(hd w hw).deriv])
  exact ⟨le_antisymm (ha ⟨le_rfl, hαβ⟩ hz hz.1) (hm ⟨le_rfl, hαβ⟩ hz hz.1),
    le_antisymm (hm hz ⟨hαβ, le_rfl⟩ hz.2) (ha hz ⟨hαβ, le_rfl⟩ hz.2)⟩
private lemma steadyPressure_props {a d₀ c₀ h : ℝ} {c : ℝ → ℝ} (ha : 0 < a) (hh : 0 < h)
    (hc : IsVerticalSteadySol a d₀ c₀ h c) :
    let p : ℝ → ℝ := fun z ↦ c h - c z + (d₀ / a) * (c 0 - c₀) * (z - h)
    ContDiffOn ℝ 2 p (Icc 0 h) ∧ (∀ z ∈ Ioo 0 h, deriv (deriv p) z = -monodRate (c z)) ∧
      derivWithin p (Icc 0 h) 0 = 0 ∧ p h = 0 ∧
      -derivWithin p (Icc 0 h) h = -(d₀ / a) * (c 0 - c₀) := by
  intro p
  have hp_c2 : ContDiffOn ℝ 2 p (Icc 0 h) := (contDiffOn_const.sub hc.contDiffOn_colony).add
    (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const))
  obtain ⟨hc_hdw, _, _⟩ := c2_colony_deriv_props hh hc.contDiffOn_colony
  have hp_hdw : ∀ z ∈ Icc 0 h,
      HasDerivWithinAt p (-derivWithin c (Icc 0 h) z + (d₀ / a) * (c 0 - c₀)) (Icc 0 h) z :=
    fun z hz ↦ (((hasDerivWithinAt_const z (Icc 0 h) (c h)).sub (hc_hdw z hz)).add
      (((hasDerivWithinAt_id z (Icc 0 h)).sub_const h).const_mul
        ((d₀ / a) * (c 0 - c₀)))).congr_deriv (by ring)
  have hp_ode : ∀ z ∈ Ioo 0 h, deriv (deriv p) z = -monodRate (c z) := fun z hz ↦ by
    have hev : deriv p =ᶠ[𝓝 z] fun w ↦ (-deriv c) w + (d₀ / a) * (c 0 - c₀) :=
      eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun w hw ↦ by
        dsimp; rw [((hp_hdw w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)).deriv,
          ((hc_hdw w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)).deriv]
    rw [Filter.EventuallyEq.deriv_eq hev, deriv_add_const, deriv.neg, hc.deriv2_colony hz]
  have hp0 : derivWithin p (Icc 0 h) 0 = 0 := by
    rw [(hp_hdw 0 ⟨le_rfl, hh.le⟩).derivWithin (uniqueDiffOn_Icc hh 0 ⟨le_rfl, hh.le⟩),
      hc.derivWithin_colony_zero ha]; ring
  exact ⟨hp_c2, hp_ode, hp0, by dsimp [p]; ring,
    by linarith [(hc.pressure_elim ha hh hp_c2 hp_ode hp0).2.2]⟩
/-- Pressure elimination (`IsVerticalPressureMovingSol`) and uniqueness on `[0, h(t)]`. -/
theorem IsVerticalPressureMovingSol.to_isVerticalMovingSol {a d₀ c₀ h₀ : ℝ} {c p : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ} (ha : 0 < a) (hp : IsVerticalPressureMovingSol a d₀ c₀ h₀ c p h) :
    IsVerticalMovingSol a d₀ c₀ h₀ c h ∧ ∀ t > 0, ∀ z ∈ Icc 0 (h t),
      p z t = c (h t) t - c z t + (d₀ / a) * (c 0 t - c₀) * (z - h t) := by
  refine ⟨⟨hp.cont_h, hp.at_zero, hp.height_pos, hp.steady, fun t ht ↦
    (hp.height_ode t ht).congr_deriv (by linarith [((hp.steady t ht).pressure_elim ha
      (hp.height_pos t ht) (hp.contDiffOn_p t ht) (hp.deriv2_p t ht)
      (hp.neumann_p_zero t ht)).2.2])⟩, fun t ht z hz ↦ ?_⟩
  have hh := hp.height_pos t ht
  obtain ⟨hp_hdw, hdp_c, hp_d2⟩ := c2_colony_deriv_props hh (hp.contDiffOn_p t ht)
  obtain ⟨hc_hdw, hdc_c, hc_d2⟩ := c2_colony_deriv_props hh (hp.steady t ht).contDiffOn_colony
  let κ0 := (d₀ / a) * (c 0 t - c₀); let dw : ℝ → ℝ := fun s ↦
    derivWithin (fun w ↦ p w t) (Icc 0 (h t)) s + derivWithin (fun w ↦ c w t) (Icc 0 (h t)) s - κ0
  have hdw_eq := eq_const_on_Icc_of_deriv_zero hh.le ((hdp_c.add hdc_c).sub continuousOn_const)
    fun s hs ↦ (((hp_d2 s hs).add (hc_d2 s hs)).sub_const κ0).congr_deriv
      (by rw [hp.deriv2_p t ht s hs, (hp.steady t ht).deriv2_colony hs]; ring)
  have hdw0 : dw 0 = 0 := by
    dsimp [dw, κ0]; rw [hp.neumann_p_zero t ht, (hp.steady t ht).derivWithin_colony_zero ha]; ring
  let w : ℝ → ℝ := fun s ↦ p s t + c s t - κ0 * (s - h t) - c (h t) t
  have hw_c : ContinuousOn w (Icc 0 (h t)) :=
    (((hp.contDiffOn_p t ht).continuousOn.add (hp.steady t ht).contDiffOn_colony.continuousOn).sub
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))).sub continuousOn_const
  have hw_eq := eq_const_on_Icc_of_deriv_zero hh.le hw_c fun s hs ↦ by
    have hs_cc := Ioo_subset_Icc_self hs
    exact (((((hp_hdw s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).add
      ((hc_hdw s hs_cc).hasDerivAt (Icc_mem_nhds hs.1 hs.2))).sub
      (((hasDerivAt_id' s).sub_const (h t)).const_mul κ0)).sub_const (c (h t) t)).congr_deriv
        (by simpa [dw] using (hdw_eq s hs_cc).1.trans hdw0)
  have hwz : w z = 0 := (hw_eq z hz).2.trans (by dsimp [w]; rw [hp.dirichlet_p_height t ht]; ring)
  dsimp [w, κ0] at hwz; linarith
/-- Reconstruction of the pressure-coupled moving-boundary solution from `IsVerticalMovingSol`. -/
theorem IsVerticalMovingSol.to_isVerticalPressureMovingSol {a d₀ c₀ h₀ : ℝ} {c : ℝ → ℝ → ℝ}
    {h : ℝ → ℝ} (ha : 0 < a) (hm : IsVerticalMovingSol a d₀ c₀ h₀ c h) :
    IsVerticalPressureMovingSol a d₀ c₀ h₀ c
      (fun z t ↦ c (h t) t - c z t + (d₀ / a) * (c 0 t - c₀) * (z - h t)) h :=
  have hp := fun {t} (ht : t > 0) ↦ steadyPressure_props ha (hm.height_pos t ht) (hm.steady t ht)
  ⟨hm.cont_h, hm.at_zero, hm.height_pos, hm.steady, fun _ ht ↦ (hp ht).1, fun _ ht ↦ (hp ht).2.1,
    fun _ ht ↦ (hp ht).2.2.1, fun _ ht ↦ (hp ht).2.2.2.1,
    fun t ht ↦ (hp ht).2.2.2.2.symm ▸ hm.height_ode t ht⟩
/-- Global existence for the expanded agar-colony moving-boundary problem. -/
theorem verticalMovingSol_spec {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀)
    (hh₀ : 0 < h₀) : IsVerticalMovingSol a d₀ c₀ h₀ (verticalMovingConc a d₀ c₀ h₀)
      (verticalMovingHeight a d₀ c₀ h₀) :=
  have hp : ∀ {t}, 0 < t → 0 < verticalMovingHeight a d₀ c₀ h₀ t :=
    fun ht ↦ verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht.le
  ⟨(verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀).continuousOn,
    verticalMovingHeight_zero a d₀ c₀ h₀, fun _ ht ↦ hp ht,
    fun _ ht ↦ verticalSteadySol_spec ha hd₀ hc₀ (hp ht), fun _ ht ↦
      (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht.le).congr_deriv
        (by rw [verticalSpeed_of_pos (hp ht), verticalMovingConc]; ring)⟩
/-- Global existence for the pressure-coupled moving-boundary formulation. -/
theorem verticalPressureMovingSol_spec {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) : IsVerticalPressureMovingSol a d₀ c₀ h₀
      (verticalMovingConc a d₀ c₀ h₀) (verticalMovingPressure a d₀ c₀ h₀)
      (verticalMovingHeight a d₀ c₀ h₀) :=
  (verticalMovingSol_spec ha hd₀ hc₀ hh₀).to_isVerticalPressureMovingSol ha
/-- Global uniqueness of solutions to the expanded agar-colony vertical moving-boundary system. -/
theorem isVerticalMovingSol_unique {a d₀ c₀ h₀ : ℝ} {c : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) {hh : IsVerticalMovingSol a d₀ c₀ h₀ c h} :
    EqOn h (verticalMovingHeight a d₀ c₀ h₀) (Ici 0) ∧
      ∀ t > 0, EqOn (fun z ↦ c z t) (fun z ↦ verticalMovingConc a d₀ c₀ h₀ z t)
        (Icc (-a) (h t)) := by
  have hc_eq : ∀ t > 0, ∀ z ∈ Icc (-a) (h t), c z t = verticalSteadySol a d₀ c₀ (h t) z :=
    fun t ht ↦ verticalSteadySol_eq ha hd₀ hc₀ (hh.height_pos t ht) (hh.steady t ht)
  have hode : ∀ t > 0, HasDerivAt h (verticalSpeed a d₀ c₀ (h t)) t := fun t ht ↦
    (hh.height_ode t ht).congr_deriv (by rw [verticalSpeed_of_pos (hh.height_pos t ht),
      ← hc_eq t ht 0 ⟨(neg_lt_zero.mpr ha).le, (hh.height_pos t ht).le⟩]; ring)
  have hfx : ContinuousOn (fun t ↦ verticalSpeed a d₀ c₀ (h t)) (Ici 0) :=
    (continuous_verticalSpeed ha hd₀ hc₀).comp_continuousOn hh.cont_h
  have hh_eq := ODE.eqOn_of_isGlobalODESolutionIci (f := fun _ x ↦ verticalSpeed a d₀ c₀ x)
    (L := fun _ ↦ (1 : ℝ)) continuousOn_const (fun _ _ u v ↦ by
      simpa [Real.norm_eq_abs, one_mul] using abs_verticalSpeed_sub_le ha hd₀ hc₀ v u)
    (ODE.isGlobalODESolutionIci_of_eq_add_intervalIntegral hh.cont_h hfx fun t ht ↦ by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (uIcc_of_le ht ▸ hh.cont_h.mono Icc_subset_Ici_self)
        (fun s hs ↦ by rw [min_eq_left ht] at hs; exact (hode s hs.1).hasDerivWithinAt)
        ((hfx.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
          (μ := MeasureTheory.volume))
      linarith [hh.at_zero]) (verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀)
  exact ⟨hh_eq, fun t ht z hz ↦ (hc_eq t ht z hz).trans
    (congrArg (fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z) (hh_eq ht.le))⟩
/-- Qualitative properties of the vertical moving-boundary solution: `C^2` height, strict growth,
affine agar and `C^∞` colony profiles, bounds, spatial decrease, and `∂_t c(z, t) < 0`. -/
theorem verticalMovingSol_properties {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) :
    let c := verticalMovingConc a d₀ c₀ h₀; let h := verticalMovingHeight a d₀ c₀ h₀
    ContDiffOn ℝ 2 h (Ici 0) ∧ (∀ t > 0, h₀ < h t) ∧
      (∀ t ≥ 0, ∀ z ∈ Icc (-a) 0, c z t = ((c 0 t - c₀) / a) * z + c 0 t) ∧
      (∀ t ≥ 0, ContDiffOn ℝ ∞ (fun z ↦ c z t) (Icc 0 (h t))) ∧
      (∀ t ≥ 0, ∀ z ∈ Ioc (-a) (h t), 0 < c z t ∧ c z t < c₀) ∧
      (∀ t ≥ 0, StrictAntiOn (fun z ↦ c z t) (Icc (-a) (h t))) ∧ (∀ t ≥ 0, ∀ z ∈ Ioo (-a) (h t),
        DifferentiableAt ℝ (fun τ ↦ c z τ) t ∧ deriv (fun τ ↦ c z τ) t < 0) := by
  have hhp : ∀ {t : ℝ}, 0 ≤ t → 0 < verticalMovingHeight a d₀ c₀ h₀ t :=
    fun ht ↦ verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht
  refine ⟨contDiffOn_verticalMovingHeight ha hd₀ hc₀ hh₀, fun t ht ↦ by
    simpa [verticalMovingHeight_zero] using
      strictMonoOn_verticalMovingHeight ha hd₀ hc₀ hh₀ le_rfl ht.le ht,
    fun _ ht _ hz ↦ verticalSteadySol_agar_eq ha hd₀ hc₀ (hhp ht) hz.2,
    fun _ ht ↦ contDiffOn_verticalSteadySol_colony ha hd₀ hc₀ (hhp ht),
    fun _ ht _ hz ↦ ⟨verticalSteadySol_pos ha hd₀ hc₀ (hhp ht) ⟨hz.1.le, hz.2⟩,
      verticalSteadySol_lt_c₀ ha hd₀ hc₀ (hhp ht) hz⟩,
    fun _ ht ↦ strictAntiOn_verticalSteadySol ha hd₀ hc₀ (hhp ht), fun t ht z hz ↦ ?_⟩
  obtain ⟨hdiff_ρ, hneg_ρ⟩ := deriv_verticalSteadySol_height_neg ha hd₀ hc₀ (hhp ht) hz
  have hcomp := hdiff_ρ.hasDerivAt.comp t (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht)
  exact ⟨hcomp.differentiableAt, (hcomp.deriv : deriv ((fun ρ ↦ verticalSteadySol a d₀ c₀ ρ z) ∘
    verticalMovingHeight a d₀ c₀ h₀) t = _) ▸
      mul_neg_of_neg_of_pos hneg_ρ (verticalSpeed_pos ha hd₀ hc₀ (hhp ht))⟩

end MovingBoundaryWellPosedness

/-! ### Part 4: Upward acceleration, asymptotic speed, and moving Monod threshold -/

section LongTimeDynamics
/-- Strict positivity `0 < h'(t)` of the vertical expansion velocity for all `t ≥ 0`. -/
theorem deriv_verticalMovingHeight_pos {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) (ht : 0 ≤ t) : 0 < deriv (verticalMovingHeight a d₀ c₀ h₀) t :=
  (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht).deriv ▸
    verticalSpeed_pos ha hd₀ hc₀ (verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht)
/-- Strict upward acceleration `0 < h''(t)` of the vertical colony height for all `t > 0`. -/
theorem deriv2_verticalMovingHeight_pos {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) (ht : 0 < t) :
    0 < deriv (deriv (verticalMovingHeight a d₀ c₀ h₀)) t := by
  let h := verticalMovingHeight a d₀ c₀ h₀
  have hh_pos := verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht.le
  have hev : deriv h =ᶠ[𝓝 t] verticalSpeed a d₀ c₀ ∘ h := eventuallyEq_of_mem (Ioi_mem_nhds ht)
    fun τ hτ ↦ (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ hτ.le).deriv
  rw [Filter.EventuallyEq.deriv_eq hev, (((hasDerivAt_verticalSpeed ha hd₀ hc₀
    hh_pos).differentiableAt.hasDerivAt).comp t
      (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht.le)).deriv]
  exact mul_pos (deriv_verticalSpeed_pos ha hd₀ hc₀ hh_pos) (verticalSpeed_pos ha hd₀ hc₀ hh_pos)
/-- Strict monotonicity of the vertical velocity `h'(t)` on `[0, ∞)`. -/
theorem strictMonoOn_deriv_verticalMovingHeight {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) :
    StrictMonoOn (deriv (verticalMovingHeight a d₀ c₀ h₀)) (Ici 0) := fun t₁ ht₁ t₂ ht₂ hlt ↦ by
  rw [(hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht₁).deriv,
    (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht₂).deriv]
  exact strictMonoOn_verticalSpeed ha hd₀ hc₀ (verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht₁).le
    (verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht₂).le
    (strictMonoOn_verticalMovingHeight ha hd₀ hc₀ hh₀ ht₁ ht₂ hlt)
/-- Strict tangent-line lower bound `h'(t₀) * (t - t₀) + h(t₀) < h(t)` for `0 ≤ t₀ < t`. -/
theorem verticalMovingHeight_gt_linear {a d₀ c₀ h₀ t₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) (ht₀ : 0 ≤ t₀) (hlt : t₀ < t) :
    deriv (verticalMovingHeight a d₀ c₀ h₀) t₀ * (t - t₀) +
      verticalMovingHeight a d₀ c₀ h₀ t₀ < verticalMovingHeight a d₀ c₀ h₀ t := by
  let h := verticalMovingHeight a d₀ c₀ h₀
  have hd : ∀ τ ∈ Ioo t₀ t, HasDerivAt h (deriv h τ) τ := fun τ hτ ↦
    (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ (ht₀.trans hτ.1.le)).deriv ▸
      hasDerivAt_verticalMovingHeight ha hd₀ hc₀ (ht₀.trans hτ.1.le)
  have hφ_lt := strictMonoOn_Icc_of_pos (f := fun τ ↦ h τ - (deriv h t₀ * (τ - t₀) + h t₀))
    (((verticalMovingHeight_isGlobalSol ha hd₀ hc₀ h₀).continuousOn.mono
      fun _ (hτ : _ ∈ Icc t₀ t) ↦ ht₀.trans hτ.1).sub
      ((continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).add continuousOn_const))
    (fun τ hτ ↦ (hd τ hτ).sub ((((hasDerivAt_id' τ).sub_const t₀).const_mul (deriv h t₀)).add_const
      (h t₀) |>.congr_deriv (by ring))) (fun τ hτ ↦ sub_pos.mpr
      (strictMonoOn_deriv_verticalMovingHeight ha hd₀ hc₀ hh₀ ht₀ (ht₀.trans hτ.1.le) hτ.1))
    ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  dsimp only at hφ_lt; linarith
/-- Unbounded colony expansion `verticalMovingHeight a d₀ c₀ h₀ t → ∞` as `t → ∞`. -/
theorem tendsto_verticalMovingHeight_atTop {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) : Tendsto (verticalMovingHeight a d₀ c₀ h₀) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ ((tendsto_id.const_mul_atTop
    (deriv_verticalMovingHeight_pos ha hd₀ hc₀ hh₀ le_rfl)).atTop_add
      (tendsto_const_nhds (x := h₀)))
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  simpa [verticalMovingHeight_zero] using
    (verticalMovingHeight_gt_linear (h₀ := h₀) ha hd₀ hc₀ hh₀ le_rfl ht).le
/-- Asymptotic convergence `c(0, t) → c_{a, ∞}(0)` at the agar-colony interface as `t → ∞`. -/
theorem tendsto_verticalMovingConc_zero_atTop {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) :
    Tendsto (fun t ↦ verticalMovingConc a d₀ c₀ h₀ 0 t) atTop (𝓝 (verticalInfSol a d₀ c₀ 0)) := by
  rw [verticalInfSol_at_zero ha hd₀ hc₀]
  exact (tendsto_verticalSteadySol_zero_height_atTop ha hd₀ hc₀).comp
    (tendsto_verticalMovingHeight_atTop ha hd₀ hc₀ hh₀)
/-- Asymptotic terminal expansion speed `h'(t) → (d₀ / a) * (c₀ - c_{a, ∞}(0))` as `t → ∞`. -/
theorem tendsto_deriv_verticalMovingHeight_atTop {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 0 < c₀) (hh₀ : 0 < h₀) : Tendsto (deriv (verticalMovingHeight a d₀ c₀ h₀)) atTop
      (𝓝 ((d₀ / a) * (c₀ - verticalInfSol a d₀ c₀ 0))) := by
  have hcont : Continuous (fun u : ℝ ↦ (d₀ / a) * (c₀ - u)) :=
    continuous_const.mul (continuous_const.sub continuous_id)
  refine (hcont.continuousAt.tendsto.comp
    (tendsto_verticalMovingConc_zero_atTop ha hd₀ hc₀ hh₀)).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Function.comp_apply, (hasDerivAt_verticalMovingHeight ha hd₀ hc₀ ht).deriv,
    verticalSpeed_of_pos (verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht), verticalMovingConc]
/-- Time-dependent Monod threshold height `z_*(t)` at which `c(z_*(t), t) = 1`. -/
def verticalMovingMonodLevel (a d₀ c₀ h₀ t : ℝ) : ℝ :=
  verticalSteadyLevel a d₀ c₀ (verticalMovingHeight a d₀ c₀ h₀ t) 1
/-- Existence, location in `(-a, h(t))`, uniqueness on `[-a, h(t)]`, and strict comparison
`z_*^∞ < z_*(t)` whenever `1 < c₀` and `verticalLevelThreshold a d₀ c₀ 1 < h(t)`. -/
theorem verticalMovingMonodLevel_spec {a d₀ c₀ h₀ t : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 1 < c₀)
    (hthresh : verticalLevelThreshold a d₀ c₀ 1 < verticalMovingHeight a d₀ c₀ h₀ t) :
    let zt := verticalMovingMonodLevel a d₀ c₀ h₀ t; let ht := verticalMovingHeight a d₀ c₀ h₀ t
    zt ∈ Ioo (-a) ht ∧ verticalMovingConc a d₀ c₀ h₀ zt t = 1 ∧
      (∀ z ∈ Icc (-a) ht, verticalMovingConc a d₀ c₀ h₀ z t = 1 → z = zt) ∧
      verticalInfLevel a d₀ c₀ 1 < zt :=
  have hc₀_p : 0 < c₀ := zero_lt_one.trans hc₀
  ⟨verticalSteadyLevel_mem_Ioo ha hd₀ hc₀_p ⟨zero_lt_one, hc₀⟩ hthresh,
    verticalSteadySol_verticalSteadyLevel ha hd₀ hc₀_p ⟨zero_lt_one, hc₀⟩ hthresh,
    fun _ hz hcz ↦ verticalSteadyLevel_eq ha hd₀ hc₀_p ⟨zero_lt_one, hc₀⟩ hthresh hz hcz,
    verticalInfLevel_lt_verticalSteadyLevel ha hd₀ hc₀_p ⟨zero_lt_one, hc₀⟩ hthresh⟩
/-- Sharp explicit-threshold exponential convergence of `verticalMovingMonodLevel` for every
`t₀ ≥ 0` with `verticalLevelThreshold a d₀ c₀ 1 < h(t₀)` and all `t ≥ t₀`. -/
theorem abs_verticalMovingMonodLevel_sub_le_repaired {a d₀ c₀ h₀ t₀ t : ℝ} (ha : 0 < a)
    (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) (hh₀ : 0 < h₀) (ht₀ : 0 ≤ t₀)
    (hthresh : verticalLevelThreshold a d₀ c₀ 1 < verticalMovingHeight a d₀ c₀ h₀ t₀)
    (ht : t₀ ≤ t) : |verticalMovingMonodLevel a d₀ c₀ h₀ t - verticalInfLevel a d₀ c₀ 1| ≤
      (verticalDecayConst c₀ / verticalLevelSlopeRepaired a d₀ c₀ 1) *
        Real.exp (-verticalDecayRate c₀ * verticalMovingHeight a d₀ c₀ h₀ t₀ / 2) *
        Real.exp (-(verticalDecayRate c₀ *
          deriv (verticalMovingHeight a d₀ c₀ h₀) t₀ / 2) * (t - t₀)) := by
  have hc₀_p : 0 < c₀ := zero_lt_one.trans hc₀; have hht_ge :=
    (strictMonoOn_verticalMovingHeight ha hd₀ hc₀_p hh₀).monotoneOn ht₀ (ht₀.trans ht) ht
  have hlin_ge : deriv (verticalMovingHeight a d₀ c₀ h₀) t₀ * (t - t₀) +
      verticalMovingHeight a d₀ c₀ h₀ t₀ ≤ verticalMovingHeight a d₀ c₀ h₀ t :=
    ht.eq_or_lt.elim (fun h ↦ by simp [h]) fun hlt ↦
      (verticalMovingHeight_gt_linear ha hd₀ hc₀_p hh₀ ht₀ hlt).le
  refine (abs_verticalSteadyLevel_sub_verticalInfLevel_le_repaired ha hd₀ hc₀_p ⟨zero_lt_one, hc₀⟩
    (hthresh.trans_le hht_ge)).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [verticalDecayRate_pos hc₀_p]))
    (div_pos (verticalDecayConst_pos hc₀_p) (verticalLevelSlopeRepaired_pos ha hd₀ hc₀_p)).le
private lemma exists_verticalMovingMonodLevel_exp_bound_pos {a d₀ c₀ h₀ : ℝ} (ha : 0 < a)
    (hd₀ : 0 < d₀) (hc₀ : 1 < c₀) (hh₀ : 0 < h₀) :
    ∃ t₀ > 0, (∀ t ≥ t₀, verticalMovingMonodLevel a d₀ c₀ h₀ t ∈
        Ioo (-a) (verticalMovingHeight a d₀ c₀ h₀ t) ∧
        verticalMovingConc a d₀ c₀ h₀ (verticalMovingMonodLevel a d₀ c₀ h₀ t) t = 1) ∧
      ∀ t > t₀, |verticalMovingMonodLevel a d₀ c₀ h₀ t - verticalInfLevel a d₀ c₀ 1| ≤
        ((verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ 1) *
          Real.exp (verticalDecayRate c₀ * verticalMovingHeight a d₀ c₀ h₀ t₀ / 2)) *
        Real.exp (-(verticalDecayRate c₀ *
          deriv (verticalMovingHeight a d₀ c₀ h₀) t₀ / 2) * (t - t₀)) := by
  have hc₀_p : 0 < c₀ := zero_lt_one.trans hc₀; let γ := verticalDecayRate c₀
  have hγ : 0 < γ := verticalDecayRate_pos hc₀_p
  let m_col := verticalLevelSlope a d₀ c₀ 1; let m_rep := verticalLevelSlopeRepaired a d₀ c₀ 1
  have hm_col : 0 < m_col := verticalLevelSlope_pos ha hd₀ hc₀_p
  have hm_rep : 0 < m_rep := verticalLevelSlopeRepaired_pos ha hd₀ hc₀_p
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((tendsto_verticalMovingHeight_atTop (h₀ := h₀) ha
    hd₀ hc₀_p hh₀).eventually (Filter.eventually_gt_atTop
      (max (verticalLevelThreshold a d₀ c₀ 1) (Real.log (m_col / m_rep) / γ))))
  let t₀ := max T 1; have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hthresh := (le_max_left _ _).trans_lt (hT t₀ (le_max_left _ _))
  have hlog := (div_lt_iff₀ hγ).mp ((le_max_right _ _).trans_lt (hT t₀ (le_max_left _ _)))
  refine ⟨t₀, ht₀_pos, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hht := hthresh.trans_le ((strictMonoOn_verticalMovingHeight ha hd₀ hc₀_p hh₀).monotoneOn
      ht₀_pos.le (ht₀_pos.le.trans ht) ht)
    exact ⟨(verticalMovingMonodLevel_spec ha hd₀ hc₀ hht).1,
      (verticalMovingMonodLevel_spec ha hd₀ hc₀ hht).2.1⟩
  · refine (abs_verticalMovingMonodLevel_sub_le_repaired ha hd₀ hc₀ hh₀ ht₀_pos.le
      hthresh ht.le).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    set H₀ := verticalMovingHeight a d₀ c₀ h₀ t₀
    have hpre : 0 ≤ verticalDecayConst c₀ / m_col * Real.exp (-γ * H₀ / 2) :=
      mul_nonneg (div_nonneg (verticalDecayConst_pos hc₀_p).le hm_col.le) (Real.exp_pos _).le
    calc verticalDecayConst c₀ / m_rep * Real.exp (-γ * H₀ / 2)
        = (verticalDecayConst c₀ / m_col * Real.exp (-γ * H₀ / 2)) * (m_col / m_rep) := by
          field_simp [hm_col.ne', hm_rep.ne']
      _ ≤ (verticalDecayConst c₀ / m_col * Real.exp (-γ * H₀ / 2)) * Real.exp (γ * H₀) :=
          mul_le_mul_of_nonneg_left ((Real.exp_log (div_pos hm_col hm_rep)).symm ▸
            Real.exp_le_exp.mpr (by rw [mul_comm]; exact hlog.le)) hpre
      _ = verticalDecayConst c₀ / m_col * Real.exp (γ * H₀ / 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
/-- Exponential convergence of `z_*(t)` for `1 < c₀` with exact constants
`C₃ = (C₁ / |c'_∞(h_1)|) * exp(γ * h(t₀) / 2)` and `γ₁ = γ * h'(t₀) / 2`. -/
theorem exists_verticalMovingMonodLevel_exp_bound {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 1 < c₀) (hh₀ : 0 < h₀) : ∃ t₀ ≥ 0, (∀ t ≥ t₀, verticalMovingMonodLevel a d₀ c₀ h₀ t ∈
        Ioo (-a) (verticalMovingHeight a d₀ c₀ h₀ t) ∧
        verticalMovingConc a d₀ c₀ h₀ (verticalMovingMonodLevel a d₀ c₀ h₀ t) t = 1) ∧
      ∀ t > t₀, |verticalMovingMonodLevel a d₀ c₀ h₀ t - verticalInfLevel a d₀ c₀ 1| ≤
        ((verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ 1) *
          Real.exp (verticalDecayRate c₀ * verticalMovingHeight a d₀ c₀ h₀ t₀ / 2)) *
        Real.exp (-(verticalDecayRate c₀ *
          deriv (verticalMovingHeight a d₀ c₀ h₀) t₀ / 2) * (t - t₀)) :=
  let ⟨t₀, ht₀, h⟩ := exists_verticalMovingMonodLevel_exp_bound_pos ha hd₀ hc₀ hh₀
  ⟨t₀, ht₀.le, h⟩
/-- Long-time dynamics (`\label{t:1Ddynamics}` (i)–(ii)) for `IsVerticalMovingSol a d₀ c₀ h₀ c h`
with `0 < a, d₀, c₀, h₀`: (i) `h'(t), h''(t) > 0` for `t > 0`, `c(0, t) → c_{a, ∞}(0)`, and
`h'(t) → (d₀ / a) * (c₀ - c_{a, ∞}(0))`; (ii) for `1 < c₀`, there exist `t₀ > 0` and a moving
Monod threshold `z_*(t) ∈ (-a, h(t))` with `c(z_*(t), t) = 1` (`t ≥ t₀`) converging
exponentially to `z_*^∞` with rate `γ₁ = γ * h'(t₀) / 2` and prefactor `C₃`. -/
theorem isVerticalMovingSol_dynamics {a d₀ c₀ h₀ : ℝ} {c : ℝ → ℝ → ℝ} {h : ℝ → ℝ}
    (ha : 0 < a) (hd₀ : 0 < d₀) (hc₀ : 0 < c₀) (hh₀ : 0 < h₀)
    (hm : IsVerticalMovingSol a d₀ c₀ h₀ c h) :
    ((∀ t > 0, 0 < deriv h t ∧ 0 < deriv (deriv h) t) ∧
      Tendsto (fun t ↦ c 0 t) atTop (𝓝 (verticalInfSol a d₀ c₀ 0)) ∧
      Tendsto (deriv h) atTop (𝓝 ((d₀ / a) * (c₀ - verticalInfSol a d₀ c₀ 0)))) ∧
    (1 < c₀ → ∃ t₀ > 0, ∃ zStar : ℝ → ℝ,
      (∀ t ≥ t₀, zStar t ∈ Ioo (-a) (h t) ∧ c (zStar t) t = 1) ∧
      ∀ t > t₀, |zStar t - verticalInfLevel a d₀ c₀ 1| ≤
        ((verticalDecayConst c₀ / verticalLevelSlope a d₀ c₀ 1) *
          Real.exp (verticalDecayRate c₀ * h t₀ / 2)) *
        Real.exp (-(verticalDecayRate c₀ * deriv h t₀ / 2) * (t - t₀))) := by
  obtain ⟨hh_eq, hc_eq⟩ := isVerticalMovingSol_unique ha hd₀ hc₀ (hh := hm)
  have hd1 : ∀ t > 0, deriv h t = deriv (verticalMovingHeight a d₀ c₀ h₀) t := fun t ht ↦
    Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioi_mem_nhds ht) fun _ hτ ↦ hh_eq hτ.le)
  have hd2 : ∀ t > 0, deriv (deriv h) t = deriv (deriv (verticalMovingHeight a d₀ c₀ h₀)) t :=
    fun t ht ↦ Filter.EventuallyEq.deriv_eq (eventuallyEq_of_mem (Ioi_mem_nhds ht) hd1)
  refine ⟨⟨fun t ht ↦ ⟨hd1 t ht ▸ deriv_verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht.le,
    hd2 t ht ▸ deriv2_verticalMovingHeight_pos ha hd₀ hc₀ hh₀ ht⟩,
    (tendsto_verticalMovingConc_zero_atTop ha hd₀ hc₀ hh₀).congr'
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦
        (hc_eq t ht ⟨(neg_lt_zero.mpr ha).le, (hm.height_pos t ht).le⟩).symm),
    (tendsto_deriv_verticalMovingHeight_atTop ha hd₀ hc₀ hh₀).congr'
      (Filter.eventually_gt_atTop (0 : ℝ) |>.mono fun t ht ↦ (hd1 t ht).symm)⟩, fun hc₁ ↦ ?_⟩
  obtain ⟨t₀, ht₀, hmem, hexp⟩ := exists_verticalMovingMonodLevel_exp_bound_pos ha hd₀ hc₁ hh₀
  refine ⟨t₀, ht₀, verticalMovingMonodLevel a d₀ c₀ h₀, fun t ht ↦ ?_,
    fun t ht ↦ by simpa only [hh_eq ht₀.le, hd1 t₀ ht₀] using hexp t ht⟩
  have ht_pos : 0 < t := ht₀.trans_le ht; have hz_mem := hh_eq ht_pos.le ▸ (hmem t ht).1
  exact ⟨hz_mem, (hc_eq t ht_pos (Ioo_subset_Icc_self hz_mem)).trans (hmem t ht).2⟩
/-- Sub-threshold `c₀ < 1`: `c(z, t) < 1` on `[-a, h(t)]` and `c_{a, ∞}(z) < 1` on `[-a, ∞)`. -/
theorem verticalMovingConc_lt_one_of_lt_one {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀_pos : 0 < c₀) (hc₀_lt : c₀ < 1) (hh₀ : 0 < h₀) :
    (∀ t ≥ 0, ∀ z ∈ Icc (-a) (verticalMovingHeight a d₀ c₀ h₀ t),
      verticalMovingConc a d₀ c₀ h₀ z t < 1) ∧ (∀ z ≥ -a, verticalInfSol a d₀ c₀ z < 1) :=
  ⟨fun _ ht _ hz ↦ (verticalSteadySol_le_c₀ ha hd₀ hc₀_pos (verticalMovingHeight_pos ha hd₀
    hc₀_pos hh₀ ht) hz).trans_lt hc₀_lt,
    fun _ hz ↦ (verticalInfSol_bounds ha hd₀ hc₀_pos hz).2.trans_lt hc₀_lt⟩
/-- Dichotomy for `1 < c₀`: persistent layer `0 < z_*(t) < h_1` when `1 ≤ c_{a, ∞}(0)` versus
depletion (`c(z, t) < 1` on `[0, h(t)]`, `z_*(t) < 0` for large `t`) when `c_{a, ∞}(0) < 1`. -/
theorem verticalMovingMonodLevel_regimes {a d₀ c₀ h₀ : ℝ} (ha : 0 < a) (hd₀ : 0 < d₀)
    (hc₀ : 1 < c₀) (hh₀ : 0 < h₀) :
    (1 ≤ verticalInfSol a d₀ c₀ 0 → 0 ≤ verticalInfLevel a d₀ c₀ 1 ∧
      ∀ t ≥ 0, verticalLevelThreshold a d₀ c₀ 1 < verticalMovingHeight a d₀ c₀ h₀ t →
        0 < verticalMovingMonodLevel a d₀ c₀ h₀ t ∧
          verticalMovingMonodLevel a d₀ c₀ h₀ t < verticalLevelThreshold a d₀ c₀ 1) ∧
    (verticalInfSol a d₀ c₀ 0 < 1 → verticalInfLevel a d₀ c₀ 1 < 0 ∧
      ∃ T ≥ 0, ∀ t ≥ T, verticalMovingMonodLevel a d₀ c₀ h₀ t < 0 ∧
        ∀ z ∈ Icc 0 (verticalMovingHeight a d₀ c₀ h₀ t),
          verticalMovingConc a d₀ c₀ h₀ z t < 1) := by
  have hc₀_p : 0 < c₀ := zero_lt_one.trans hc₀; have h1 : (1 : ℝ) ∈ Ioo 0 c₀ := ⟨zero_lt_one, hc₀⟩
  refine ⟨fun hge ↦ ?_, fun hlt0 ↦ ?_⟩
  · have hz_nn : 0 ≤ verticalInfLevel a d₀ c₀ 1 := by
      by_contra hneg; push Not at hneg
      linarith [strictAntiOn_verticalInfSol ha hd₀ hc₀_p (verticalInfLevel_gt_neg_agar ha hd₀
        hc₀_p h1).le (by linarith : -a ≤ 0) hneg, verticalInfSol_verticalInfLevel ha hd₀ hc₀_p h1]
    exact ⟨hz_nn, fun _ _ hth ↦ ⟨hz_nn.trans_lt (verticalInfLevel_lt_verticalSteadyLevel ha hd₀
      hc₀_p h1 hth), verticalSteadyLevel_lt_levelThreshold ha hd₀ hc₀_p h1 hth⟩⟩
  · have hz_neg : verticalInfLevel a d₀ c₀ 1 < 0 := by
      by_contra hnn; push Not at hnn
      linarith [(strictAntiOn_verticalInfSol ha hd₀ hc₀_p).antitoneOn (by linarith : -a ≤ 0)
        (by linarith [ha, hnn] : -a ≤ verticalInfLevel a d₀ c₀ 1) hnn,
        verticalInfSol_verticalInfLevel ha hd₀ hc₀_p h1]
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp
      (((tendsto_verticalMovingConc_zero_atTop (h₀ := h₀) ha hd₀ hc₀_p hh₀).eventually
        (Iio_mem_nhds hlt0)).and ((tendsto_verticalMovingHeight_atTop (h₀ := h₀) ha hd₀ hc₀_p
          hh₀).eventually (Filter.eventually_gt_atTop (verticalLevelThreshold a d₀ c₀ 1))))
    refine ⟨hz_neg, max T₀ 0, le_max_right _ _, fun t ht ↦ ?_⟩
    obtain ⟨hc0_lt, hth⟩ := hT₀ t ((le_max_left _ _).trans ht)
    have hh_pos := verticalMovingHeight_pos ha hd₀ hc₀_p hh₀ ((le_max_right _ _).trans ht)
    have hcol_lt : ∀ z ∈ Icc 0 (verticalMovingHeight a d₀ c₀ h₀ t),
        verticalMovingConc a d₀ c₀ h₀ z t < 1 := fun z hz ↦
      ((strictAntiOn_verticalSteadySol ha hd₀ hc₀_p hh_pos).antitoneOn
        ⟨(neg_lt_zero.mpr ha).le, hh_pos.le⟩ ⟨by linarith [hz.1], hz.2⟩ hz.1).trans_lt hc0_lt
    refine ⟨?_, hcol_lt⟩; by_contra hnn; push Not at hnn
    linarith [hcol_lt _ ⟨hnn, (verticalMovingMonodLevel_spec ha hd₀ hc₀ hth).1.2.le⟩,
      (verticalMovingMonodLevel_spec ha hd₀ hc₀ hth).2.1]
/-- Non-vacuity benchmark (`a = 1`, `d₀ = 5`, `c₀ = 3 / 2`, `h₀ = 1`): global `C^2` solution,
`h'' > 0`, persistent Monod layer `1 < c_{1, ∞}(0)`, and exponential convergence of `z_*(t)`. -/
theorem verticalDynamics_nonvacuous_benchmark :
    IsVerticalMovingSol 1 5 (3 / 2) 1 (verticalMovingConc 1 5 (3 / 2) 1)
        (verticalMovingHeight 1 5 (3 / 2) 1) ∧
      ContDiffOn ℝ 2 (verticalMovingHeight 1 5 (3 / 2) 1) (Ici 0) ∧
      (∀ t > 0, 0 < deriv (deriv (verticalMovingHeight 1 5 (3 / 2) 1)) t) ∧
      1 < verticalInfSol 1 5 (3 / 2) 0 ∧ 0 ≤ verticalInfLevel 1 5 (3 / 2) 1 := by
  have ha : (0 : ℝ) < 1 := zero_lt_one; have hd₀ : (0 : ℝ) < 5 := by norm_num
  have hc₀ : (0 : ℝ) < 3 / 2 := by norm_num
  have hc₀1 : (1 : ℝ) < 3 / 2 := by norm_num
  have hinf_gt : 1 < verticalInfSol 1 5 (3 / 2) 0 := by
    rw [verticalInfSol_at_zero ha hd₀ hc₀]; by_contra hle; push Not at hle
    nlinarith [verticalLimZero_sq_eq ha hd₀ hc₀,
      monodPotential_le_sq_div_two (verticalLimZero_mem_Ioo ha hd₀ hc₀).1.le]
  exact ⟨verticalMovingSol_spec ha hd₀ hc₀ ha, contDiffOn_verticalMovingHeight ha hd₀ hc₀ ha,
    fun _ ht ↦ deriv2_verticalMovingHeight_pos ha hd₀ hc₀ ha ht, hinf_gt,
    ((verticalMovingMonodLevel_regimes (h₀ := 1) ha hd₀ hc₀1 ha).1 hinf_gt.le).1⟩
end LongTimeDynamics
end Papers.arxiv_2608_22640
end
