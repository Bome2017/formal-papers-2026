module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Variational
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Order.Compact

/-!
# Phase Transition, Concentration Curvature, and Spectrum Regularity

Proves the repaired phase-transition theorem, global variational
uniqueness on `Δ`, the concentration curvature `J''(β̄) = (1 + 4r)^{3/2} / r` and Taylor lower
bound, and Case-1 disproofs of global concavity, differentiability
and analyticity at `0`, and affinity on `[-β*, β*]`.

## Source correspondence

Corresponds to `\label{thm:transition}` (lines 88–90, 288–318), `\label{cor:concentration}`
(lines 106–112, 387–395), and `\label{thm:shape}` (lines 365–367) of `arXiv:2607.21658v1`.

## Formalization Notes

At `β = 0`, `I_r(β) = (1 + |β|) log ρ_r` has left derivative `-log ρ_r < +log ρ_r` right
derivative for all `r > 0`, so `I_r` is neither differentiable/analytic at `0` nor concave on
`[-1, 1]`, and neither `I_r` nor `J_r` is affine on `[-β*, β*]`.
-/

public section

open Set Filter
open scoped Topology

namespace Papers.arxiv_2607_21658

/-! ### 1. Subballistic Affinity and First Derivatives -/

/-- `spectrum r` is affine on `[0, betaStar r]`: `I_r(β) = (1 + β) log ρ_r`. -/
theorem spectrum_affine_subballistic_pos {r β : ℝ} (hβ : β ∈ Icc (0 : ℝ) (betaStar r)) :
    spectrum r β = (1 + β) * Real.log (rho r) := by
  have hle : |β| ≤ betaStar r := by rw [abs_of_nonneg hβ.1]; exact hβ.2
  rw [spectrum_of_abs_le hle, abs_of_nonneg hβ.1]

/-- `spectrum r` is affine on `[-betaStar r, 0]`: `I_r(β) = (1 - β) log ρ_r`. -/
theorem spectrum_affine_subballistic_neg {r β : ℝ} (hβ : β ∈ Icc (-betaStar r) (0 : ℝ)) :
    spectrum r β = (1 - β) * Real.log (rho r) := by
  rw [spectrum_of_abs_le (by rw [abs_of_nonpos hβ.2]; linarith [hβ.1]), abs_of_nonpos hβ.2]
  ring

/-- `spectrum r` preserves affine combinations on `[0, betaStar r]`. -/
theorem spectrum_affineComb_subballistic_pos {r x y a b : ℝ}
    (hx : x ∈ Icc (0 : ℝ) (betaStar r)) (hy : y ∈ Icc (0 : ℝ) (betaStar r))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    spectrum r (a * x + b * y) = a * spectrum r x + b * spectrum r y := by
  have hmem : a * x + b * y ∈ Icc (0 : ℝ) (betaStar r) := by
    simpa [smul_eq_mul] using (convex_Icc (0 : ℝ) (betaStar r)) hx hy ha hb hab
  rw [spectrum_affine_subballistic_pos hmem,
    spectrum_affine_subballistic_pos hx, spectrum_affine_subballistic_pos hy]
  calc (1 + (a * x + b * y)) * Real.log (rho r)
      = (a + b + (a * x + b * y)) * Real.log (rho r) := by rw [hab]
    _ = a * ((1 + x) * Real.log (rho r)) + b * ((1 + y) * Real.log (rho r)) := by ring

/-- `spectrum r` preserves affine combinations on `[-betaStar r, 0]`. -/
theorem spectrum_affineComb_subballistic_neg {r x y a b : ℝ}
    (hx : x ∈ Icc (-betaStar r) (0 : ℝ)) (hy : y ∈ Icc (-betaStar r) (0 : ℝ))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    spectrum r (a * x + b * y) = a * spectrum r x + b * spectrum r y := by
  have hmem : a * x + b * y ∈ Icc (-betaStar r) (0 : ℝ) := by
    simpa [smul_eq_mul] using (convex_Icc (-betaStar r) (0 : ℝ)) hx hy ha hb hab
  rw [spectrum_affine_subballistic_neg hmem,
    spectrum_affine_subballistic_neg hx, spectrum_affine_subballistic_neg hy]
  calc (1 - (a * x + b * y)) * Real.log (rho r)
      = (a + b - (a * x + b * y)) * Real.log (rho r) := by rw [hab]
    _ = a * ((1 - x) * Real.log (rho r)) + b * ((1 - y) * Real.log (rho r)) := by ring

private noncomputable def ballisticExpr (r x : ℝ) : ℝ :=
  x * lampEntropy r ((1 - x) / x)

private noncomputable def ballisticDeriv (r x : ℝ) : ℝ :=
  lampEntropy r ((1 - x) / x) - deriv (lampEntropy r) ((1 - x) / x) / x

private lemma hasDerivAt_one_sub_div {x : ℝ} (hx0 : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) / t) (-1 / x ^ 2) x := by
  have hinv : HasDerivAt (fun t : ℝ ↦ t⁻¹ - 1) (-1 / x ^ 2) x := by
    simpa [neg_div, one_div] using (hasDerivAt_inv hx0.ne').sub_const (1 : ℝ)
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hx0] with t ht
  field_simp [ht.ne']

private lemma hasDerivAt_comp_one_sub_div {f : ℝ → ℝ} {f' x : ℝ} (hx0 : 0 < x)
    (hf : HasDerivAt f f' ((1 - x) / x)) :
    HasDerivAt (fun t : ℝ ↦ f ((1 - t) / t)) (f' * (-1 / x ^ 2)) x :=
  HasDerivAt.comp x (show HasDerivAt f f' ((fun t : ℝ ↦ (1 - t) / t) x) from hf)
    (hasDerivAt_one_sub_div hx0)

private lemma hasDerivAt_ballisticExpr {r x : ℝ} (hx : x ∈ Ioo ((1 : ℝ) / 2) 1) :
    HasDerivAt (ballisticExpr r) (ballisticDeriv r x) x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx0
  have hu1 : (1 - x) / x < 1 := by rw [div_lt_one hx0]; linarith [hx.1]
  have hd_h : HasDerivAt (lampEntropy r) (deriv (lampEntropy r) ((1 - x) / x)) ((1 - x) / x) :=
    (hasDerivAt_lampEntropy hu0.ne' hu1.ne).differentiableAt.hasDerivAt
  have htot := (hasDerivAt_id x).mul (hasDerivAt_comp_one_sub_div hx0 hd_h)
  change HasDerivAt (ballisticExpr r) (ballisticDeriv r x) x
  refine htot.congr_deriv ?_
  dsimp only [ballisticDeriv, id]; field_simp [hx0.ne']; ring

private lemma ballisticDeriv_betaStar {r : ℝ} (hr : 0 < r) :
    ballisticDeriv r (betaStar r) = Real.log (rho r) := by
  have hder : deriv (lampEntropy r) (uCrit r) = Real.log (rho r) := by
    rw [(hasDerivAt_lampEntropy_log_div hr (uCrit_pos hr) (uCrit_lt_one hr)).deriv,
      uCrit_ratio hr]
  rw [ballisticDeriv, one_sub_betaStar_div_betaStar hr, lampEntropy_uCrit hr, hder, betaStar_def]
  field_simp [(by linarith [uCrit_pos hr] : 1 + uCrit r ≠ 0)]; ring

/-- On `(0, betaStar r)`, `spectrum r` has derivative `log (rho r)`. -/
theorem hasDerivAt_spectrum_subballistic_pos {r β : ℝ} (_hr : 0 < r)
    (hβ : β ∈ Ioo (0 : ℝ) (betaStar r)) :
    HasDerivAt (spectrum r) (Real.log (rho r)) β := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (rho r)) (Real.log (rho r)) β := by
    simpa using ((hasDerivAt_id β).const_add (1 : ℝ)).mul_const (Real.log (rho r))
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with x hx
  exact spectrum_affine_subballistic_pos ⟨hx.1.le, hx.2.le⟩

/-- On `(-betaStar r, 0)`, `spectrum r` has derivative `-log (rho r)`. -/
theorem hasDerivAt_spectrum_subballistic_neg {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioo (-betaStar r) (0 : ℝ)) :
    HasDerivAt (spectrum r) (-Real.log (rho r)) β := by
  have hneg : -β ∈ Ioo (0 : ℝ) (betaStar r) := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hcomp := (hasDerivAt_spectrum_subballistic_pos hr hneg).comp β (hasDerivAt_neg β)
  convert hcomp using 1 <;> [ext x; ring]
  exact (spectrum_neg r _).symm

/-- On `(betaStar r, 1)`, `spectrum r` has derivative `h(u) - h'(u) / β` for `u = (1 - β) / β`. -/
theorem hasDerivAt_spectrum_ballistic_pos {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (betaStar r) 1) :
    HasDerivAt (spectrum r)
      (lampEntropy r ((1 - β) / β) - deriv (lampEntropy r) ((1 - β) / β) / β) β := by
  have hball := hasDerivAt_ballisticExpr (r := r) ⟨(half_lt_betaStar hr).trans hβ.1, hβ.2⟩
  refine hball.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with x hx
  have hx0 : 0 < x := (betaStar_pos hr).trans hx.1
  rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hx0]; exact hx.1.le), abs_of_pos hx0]; rfl

/-- On `(-1, -betaStar r)`, `spectrum r` has derivative `-(h(u) - h'(u) / (-β))` with
`u = (1 + β) / (-β)`. -/
theorem hasDerivAt_spectrum_ballistic_neg {r β : ℝ} (hr : 0 < r)
    (hβ : β ∈ Ioo (-1 : ℝ) (-betaStar r)) :
    HasDerivAt (spectrum r)
      (-(lampEntropy r ((1 + β) / (-β)) - deriv (lampEntropy r) ((1 + β) / (-β)) / (-β))) β := by
  have hpos : -β ∈ Ioo (betaStar r) 1 := ⟨by linarith [hβ.2], by linarith [hβ.1]⟩
  have hcomp := (hasDerivAt_spectrum_ballistic_pos hr hpos).comp β (hasDerivAt_neg β)
  convert hcomp using 1
  · ext x; exact (spectrum_neg r x).symm
  · simp [sub_eq_add_neg, add_comm]

/-- At `betaStar r`, `spectrum r` is differentiable with derivative `log (rho r)`. -/
theorem hasDerivAt_spectrum_betaStar {r : ℝ} (hr : 0 < r) :
    HasDerivAt (spectrum r) (Real.log (rho r)) (betaStar r) := by
  let x₀ := betaStar r
  have hx₀_pos : 0 < x₀ := betaStar_pos hr
  have hx₀_lt : x₀ < 1 := betaStar_lt_one hr
  have h_left : HasDerivWithinAt (spectrum r) (Real.log (rho r)) (Iic x₀) x₀ := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ (1 + x) * Real.log (rho r))
        (Real.log (rho r)) (Iic x₀) x₀ := by
      simpa using (((hasDerivAt_id x₀).const_add (1 : ℝ)).mul_const
        (Real.log (rho r))).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (spectrum_affine_subballistic_pos ⟨hx₀_pos.le, le_rfl⟩)
    filter_upwards [nhdsWithin_le_nhds (Ici_mem_nhds hx₀_pos),
      eventually_mem_nhdsWithin] with x hx0 hxx₀
    exact spectrum_affine_subballistic_pos ⟨hx0, hxx₀⟩
  have h_right : HasDerivWithinAt (spectrum r) (Real.log (rho r)) (Ici x₀) x₀ := by
    have hball : HasDerivWithinAt (ballisticExpr r) (Real.log (rho r)) (Ici x₀) x₀ := by
      rw [← ballisticDeriv_betaStar hr]
      exact (hasDerivAt_ballisticExpr ⟨half_lt_betaStar hr, hx₀_lt⟩).hasDerivWithinAt
    have heq₀ : ballisticExpr r x₀ = spectrum r x₀ := by
      rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hx₀_pos]), abs_of_pos hx₀_pos]; rfl
    refine hball.congr_of_eventuallyEq ?_ heq₀.symm
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hx₀_lt),
      eventually_mem_nhdsWithin] with x hx1 hxx₀
    have hx_pos : 0 < x := hx₀_pos.trans_le hxx₀
    rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hx_pos]; exact hxx₀), abs_of_pos hx_pos]
    rfl
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := x₀)]
  exact h_left.union h_right

/-- At `-betaStar r`, `spectrum r` is differentiable with derivative `-log (rho r)`. -/
theorem hasDerivAt_spectrum_neg_betaStar {r : ℝ} (hr : 0 < r) :
    HasDerivAt (spectrum r) (-Real.log (rho r)) (-betaStar r) := by
  have hcomp := (hasDerivAt_spectrum_betaStar hr).comp_of_eq (-betaStar r)
    (hasDerivAt_neg (-betaStar r)) (neg_neg (betaStar r)).symm
  convert hcomp using 1 <;> [ext x; ring]
  exact (spectrum_neg r _).symm

/-! ### 2. `C¹` Regularity on `(-1, 0) ∪ (0, 1)` and Analyticity off `{-β*, 0, β*}` -/

private noncomputable def specDerivPos (r β : ℝ) : ℝ :=
  if β ≤ betaStar r then Real.log (rho r) else ballisticDeriv r β

private lemma continuousAt_ballisticDeriv {r x : ℝ} (hx : x ∈ Ioo ((1 : ℝ) / 2) 1) :
    ContinuousAt (ballisticDeriv r) x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx0
  have hu1 : (1 - x) / x < 1 := by rw [div_lt_one hx0]; linarith [hx.1]
  have hcu : ContinuousAt (fun t : ℝ ↦ (1 - t) / t) x :=
    (continuousAt_const.sub continuousAt_id).div continuousAt_id hx0.ne'
  have hc1 := (continuous_lampEntropy r).continuousAt.comp (f := fun t : ℝ ↦ (1 - t) / t) hcu
  have hd_le : ContinuousAt (deriv (lampEntropy r)) ((1 - x) / x) :=
    (hasDerivAt_deriv_lampEntropy (r := r) hu0 hu1).continuousAt
  have hc2 := hd_le.comp (f := fun t : ℝ ↦ (1 - t) / t) hcu
  exact hc1.sub (hc2.div continuousAt_id hx0.ne')

private lemma continuousOn_specDerivPos {r : ℝ} (hr : 0 < r) :
    ContinuousOn (specDerivPos r) (Ioo 0 1) := by
  intro β hβ
  refine ContinuousAt.continuousWithinAt ?_
  rcases lt_trichotomy β (betaStar r) with hlt | rfl | hgt
  · have hev : specDerivPos r =ᶠ[𝓝 β] fun _ ↦ Real.log (rho r) := by
      filter_upwards [Iio_mem_nhds hlt] with x hx
      exact ite_eq_left_iff.mpr fun h ↦ absurd hx.le (not_le.mpr (not_le.mp h))
    exact continuousAt_const.congr hev.symm
  · have hcL : ContinuousWithinAt (specDerivPos r) (Iic (betaStar r)) (betaStar r) := by
      have hev : specDerivPos r =ᶠ[𝓝[Iic (betaStar r)] (betaStar r)]
          fun _ ↦ Real.log (rho r) := by
        filter_upwards [eventually_mem_nhdsWithin] with x hx
        exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (by simp [specDerivPos])
    have hcR : ContinuousWithinAt (specDerivPos r) (Ici (betaStar r)) (betaStar r) := by
      have hev : specDerivPos r =ᶠ[𝓝[Ici (betaStar r)] (betaStar r)] ballisticDeriv r := by
        filter_upwards [eventually_mem_nhdsWithin] with x hx
        rcases eq_or_lt_of_le hx with rfl | hlt
        · simp [specDerivPos, ballisticDeriv_betaStar hr]
        · exact ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)
      have hc : ContinuousWithinAt (ballisticDeriv r) (Ici (betaStar r)) (betaStar r) :=
        (continuousAt_ballisticDeriv ⟨half_lt_betaStar hr, betaStar_lt_one hr⟩).continuousWithinAt
      exact hc.congr_of_eventuallyEq hev (by simp [specDerivPos, ballisticDeriv_betaStar hr])
    rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := betaStar r)]
    exact hcL.union hcR
  · have hev : specDerivPos r =ᶠ[𝓝 β] ballisticDeriv r := by
      filter_upwards [Ioi_mem_nhds hgt] with x hx
      exact ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
    exact (continuousAt_ballisticDeriv ⟨(half_lt_betaStar hr).trans hgt, hβ.2⟩).congr hev.symm

/-- `spectrum r` is `C¹` on `(0, 1)` for every `r > 0`. -/
theorem contDiffOn_one_spectrum_Ioo_pos {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 1 (spectrum r) (Ioo 0 1) := by
  have h1 : (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 := rfl
  rw [h1, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ioo 0 1)]
  have hderiv : ∀ β ∈ Ioo (0 : ℝ) 1, HasDerivAt (spectrum r) (specDerivPos r β) β := by
    intro β hβ
    rcases lt_trichotomy β (betaStar r) with hlt | rfl | hgt
    · rw [specDerivPos, ite_eq_left_iff.mpr fun h ↦ absurd hlt.le h]
      exact hasDerivAt_spectrum_subballistic_pos hr ⟨hβ.1, hlt⟩
    · rw [specDerivPos, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      exact hasDerivAt_spectrum_betaStar hr
    · rw [specDerivPos, ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
      exact hasDerivAt_spectrum_ballistic_pos hr ⟨hgt, hβ.2⟩
  refine ⟨fun β hβ ↦ (hderiv β hβ).differentiableAt.differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [contDiffOn_zero]
  refine (continuousOn_specDerivPos hr).congr fun β hβ ↦ ?_
  rw [derivWithin_of_isOpen isOpen_Ioo hβ, (hderiv β hβ).deriv]

/-- `spectrum r` is `C¹` on `(-1, 0)` for every `r > 0`. -/
theorem contDiffOn_one_spectrum_Ioo_neg {r : ℝ} (hr : 0 < r) :
    ContDiffOn ℝ 1 (spectrum r) (Ioo (-1) 0) :=
  ((contDiffOn_one_spectrum_Ioo_pos hr).comp contDiff_neg.contDiffOn
    fun _ hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩).congr fun x _ ↦ (spectrum_neg r x).symm

private lemma analyticAt_spectrum_pos {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (0 : ℝ) 1)
    (hp : β ≠ betaStar r) : AnalyticAt ℝ (spectrum r) β := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hana : AnalyticAt ℝ (fun x : ℝ ↦ (1 + x) * Real.log (rho r)) β :=
      ((analyticAt_const (v := (1 : ℝ))).add analyticAt_id).mul analyticAt_const
    refine hana.congr ?_
    filter_upwards [Ioo_mem_nhds hβ.1 hlt] with x hx
    exact (spectrum_affine_subballistic_pos ⟨hx.1.le, hx.2.le⟩).symm
  · have hβ_pos : 0 < β := hβ.1
    have hβ_half : (1 : ℝ) / 2 < β := (half_lt_betaStar hr).trans hgt
    have hc1 : AnalyticAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) β := analyticAt_const
    have hu_ana : AnalyticAt ℝ (fun x : ℝ ↦ (1 - x) / x) β :=
      (hc1.sub analyticAt_id).div analyticAt_id hβ_pos.ne'
    have hv_ana : AnalyticAt ℝ (fun x : ℝ ↦ (2 * x - 1) / x) β :=
      (((analyticAt_const (v := (2 : ℝ))).mul analyticAt_id).sub hc1).div analyticAt_id hβ_pos.ne'
    have hana : AnalyticAt ℝ (fun x : ℝ ↦
        -(1 - x) * Real.log ((1 - x) / x) - (2 * x - 1) * Real.log ((2 * x - 1) / x) +
          (1 - x) * Real.log r) β := by
      have ha1 := (hc1.sub analyticAt_id).neg.mul (hu_ana.log (div_pos (sub_pos.mpr hβ.2) hβ_pos))
      have ha2 := (((analyticAt_const (v := (2 : ℝ))).mul analyticAt_id).sub hc1).mul
        (hv_ana.log (div_pos (by linarith) hβ_pos))
      exact (ha1.sub ha2).add ((hc1.sub analyticAt_id).mul analyticAt_const)
    refine hana.congr ?_
    filter_upwards [Ioo_mem_nhds hgt hβ.2] with x hx
    have hx_pos : 0 < x := (betaStar_pos hr).trans hx.1
    rw [spectrum_of_betaStar_le_abs hr (by rw [abs_of_pos hx_pos]; exact hx.1.le),
      abs_of_pos hx_pos, lampEntropy_eq_neg_mul_log]
    have h1u : 1 - (1 - x) / x = (2 * x - 1) / x := by field_simp [hx_pos.ne']; ring
    rw [h1u]; field_simp [hx_pos.ne']

/-- `spectrum r` is real-analytic at every `β ∈ (-1, 1) \ {-betaStar r, 0, betaStar r}`. -/
theorem analyticAt_spectrum {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (-1 : ℝ) 1) (h0 : β ≠ 0)
    (hp : β ≠ betaStar r) (hm : β ≠ -betaStar r) : AnalyticAt ℝ (spectrum r) β := by
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · have hana_neg : AnalyticAt ℝ (fun x : ℝ ↦ -x) β := analyticAt_id.neg
    have hmem_neg : -β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hβ.1]⟩
    have hne_neg : -β ≠ betaStar r := fun h ↦ hm (by linarith)
    exact ((analyticAt_spectrum_pos hr hmem_neg hne_neg).comp hana_neg).congr
      (Filter.Eventually.of_forall fun x ↦ spectrum_neg r x)
  · exact analyticAt_spectrum_pos hr ⟨hpos, hβ.2⟩ hp

/-! ### 3. Second Derivative and Jump Discontinuity at `betaStar r` -/

/-- On `(0, betaStar r)`, `deriv^[2] (spectrum r) β = 0`. -/
theorem deriv2_spectrum_subballistic {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (0 : ℝ) (betaStar r)) :
    deriv^[2] (spectrum r) β = 0 := by
  have hev : deriv (spectrum r) =ᶠ[𝓝 β] fun _ ↦ Real.log (rho r) := by
    filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with x hx
    exact (hasDerivAt_spectrum_subballistic_pos hr hx).deriv
  simpa [Function.iterate_succ, Function.iterate_zero] using
    ((hasDerivAt_const β (Real.log (rho r))).congr_of_eventuallyEq hev).deriv

private lemma hasDerivAt_ballisticDeriv {r x : ℝ} (hx : x ∈ Ioo ((1 : ℝ) / 2) 1) :
    HasDerivAt (ballisticDeriv r) (deriv^[2] (lampEntropy r) ((1 - x) / x) / x ^ 3) x := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hu0 : 0 < (1 - x) / x := div_pos (sub_pos.mpr hx.2) hx0
  have hu1 : (1 - x) / x < 1 := by rw [div_lt_one hx0]; linarith [hx.1]
  have hd_h : HasDerivAt (lampEntropy r) (deriv (lampEntropy r) ((1 - x) / x)) ((1 - x) / x) :=
    (hasDerivAt_lampEntropy hu0.ne' hu1.ne).differentiableAt.hasDerivAt
  have hd_h' : HasDerivAt (deriv (lampEntropy r))
      (deriv^[2] (lampEntropy r) ((1 - x) / x)) ((1 - x) / x) := by
    rw [deriv2_lampEntropy hu0 hu1]; exact hasDerivAt_deriv_lampEntropy hu0 hu1
  have hsub := (hasDerivAt_comp_one_sub_div hx0 hd_h).sub
    ((hasDerivAt_comp_one_sub_div hx0 hd_h').div (hasDerivAt_id x) hx0.ne')
  change HasDerivAt (ballisticDeriv r) (deriv^[2] (lampEntropy r) ((1 - x) / x) / x ^ 3) x
  refine hsub.congr_deriv ?_
  dsimp only [id]; field_simp [hx0.ne']; ring

/-- On `(betaStar r, 1)`,
`deriv^[2] (spectrum r) β = deriv^[2] (lampEntropy r) ((1 - β) / β) / β ^ 3`. -/
theorem deriv2_spectrum_ballistic {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (betaStar r) 1) :
    deriv^[2] (spectrum r) β = deriv^[2] (lampEntropy r) ((1 - β) / β) / β ^ 3 := by
  have hev : deriv (spectrum r) =ᶠ[𝓝 β] ballisticDeriv r := by
    filter_upwards [Ioo_mem_nhds hβ.1 hβ.2] with x hx
    exact (hasDerivAt_spectrum_ballistic_pos hr hx).deriv
  have hb : β ∈ Ioo ((1 : ℝ) / 2) 1 := ⟨(half_lt_betaStar hr).trans hβ.1, hβ.2⟩
  simpa [Function.iterate_succ, Function.iterate_zero] using
    ((hasDerivAt_ballisticDeriv (r := r) hb).congr_of_eventuallyEq hev).deriv

/-- Explicit rational formula `deriv^[2] (spectrum r) β = -1 / (β * (1 - β) * (2 * β - 1))` on
`(betaStar r, 1)`. -/
theorem deriv2_spectrum_ballistic_eq {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (betaStar r) 1) :
    deriv^[2] (spectrum r) β = -1 / (β * (1 - β) * (2 * β - 1)) := by
  have hb_half : (1 : ℝ) / 2 < β := (half_lt_betaStar hr).trans hβ.1
  have hb0 : 0 < β := by linarith
  have hu0 : 0 < (1 - β) / β := div_pos (sub_pos.mpr hβ.2) hb0
  have hu1 : (1 - β) / β < 1 := by rw [div_lt_one hb0]; linarith
  rw [deriv2_spectrum_ballistic hr hβ, deriv2_lampEntropy hu0 hu1]
  field_simp [hb0.ne', (sub_pos.mpr hβ.2).ne', (by linarith : 2 * β - 1 ≠ 0)]; ring

/-- `deriv^[2] (spectrum r) β < 0` on `(betaStar r, 1)`. -/
theorem deriv2_spectrum_ballistic_neg {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Ioo (betaStar r) 1) :
    deriv^[2] (spectrum r) β < 0 := by
  rw [deriv2_spectrum_ballistic_eq hr hβ]
  have hb_half : (1 : ℝ) / 2 < β := (half_lt_betaStar hr).trans hβ.1
  exact div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (mul_pos (by linarith) (sub_pos.mpr hβ.2)) (by linarith))

/-- The right-hand jump value `deriv^[2] (lampEntropy r) (uCrit r) / betaStar r ^ 3` is strictly
negative for `r > 0`. -/
theorem deriv2_lampEntropy_div_cube_neg {r : ℝ} (hr : 0 < r) :
    deriv^[2] (lampEntropy r) (uCrit r) / betaStar r ^ 3 < 0 := by
  rw [deriv2_lampEntropy (uCrit_pos hr) (uCrit_lt_one hr)]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num)
    (mul_pos (uCrit_pos hr) (sub_pos.mpr (uCrit_lt_one hr)))) (pow_pos (betaStar_pos hr) 3)

/-- Left limit of `deriv^[2] (spectrum r)` at `betaStar r`: tends to `0`. -/
theorem tendsto_deriv2_spectrum_nhdsWithin_Iio_betaStar {r : ℝ} (hr : 0 < r) :
    Tendsto (deriv^[2] (spectrum r)) (𝓝[<] (betaStar r)) (𝓝 0) := by
  have hev : deriv^[2] (spectrum r) =ᶠ[𝓝[<] (betaStar r)] fun _ ↦ (0 : ℝ) := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (betaStar_pos hr)),
      eventually_mem_nhdsWithin] with x hx0 hxx
    exact deriv2_spectrum_subballistic hr ⟨hx0, hxx⟩
  exact tendsto_const_nhds.congr' hev.symm

/-- Right limit of `deriv^[2] (spectrum r)` at `betaStar r`: tends to
`deriv^[2] (lampEntropy r) (uCrit r) / betaStar r ^ 3 < 0`. -/
theorem tendsto_deriv2_spectrum_nhdsWithin_Ioi_betaStar {r : ℝ} (hr : 0 < r) :
    Tendsto (deriv^[2] (spectrum r)) (𝓝[>] (betaStar r))
      (𝓝 (deriv^[2] (lampEntropy r) (uCrit r) / betaStar r ^ 3)) := by
  have heq_lim : deriv^[2] (lampEntropy r) (uCrit r) / betaStar r ^ 3 =
      -1 / (betaStar r * (1 - betaStar r) * (2 * betaStar r - 1)) := by
    rw [deriv2_lampEntropy (uCrit_pos hr) (uCrit_lt_one hr), ← one_sub_betaStar_div_betaStar hr]
    field_simp [(betaStar_pos hr).ne', (sub_pos.mpr (betaStar_lt_one hr)).ne',
      (by linarith [half_lt_betaStar hr] : 2 * betaStar r - 1 ≠ 0)]; ring
  rw [heq_lim]
  have hcont : ContinuousAt (fun x : ℝ ↦ -1 / (x * (1 - x) * (2 * x - 1))) (betaStar r) :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (mul_ne_zero (betaStar_pos hr).ne'
      (sub_pos.mpr (betaStar_lt_one hr)).ne') (by linarith [half_lt_betaStar hr]))
  have hev : deriv^[2] (spectrum r) =ᶠ[𝓝[>] (betaStar r)]
      fun x : ℝ ↦ -1 / (x * (1 - x) * (2 * x - 1)) := by
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (betaStar_lt_one hr)),
      eventually_mem_nhdsWithin] with x hx1 hxx
    exact deriv2_spectrum_ballistic_eq hr ⟨hxx, hx1⟩
  exact hcont.continuousWithinAt.tendsto.congr' hev.symm

/-! ### 4. Concavity, Strict Concavity, and Global Maximizer -/

/-- `spectrum r` is strictly concave on `[betaStar r, 1]`. -/
theorem strictConcaveOn_spectrum_Icc_betaStar_one {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Icc (betaStar r) 1) (spectrum r) :=
  strictConcaveOn_of_deriv2_neg (convex_Icc _ _) (continuous_spectrum hr).continuousOn
    fun _ hβ ↦ deriv2_spectrum_ballistic_neg hr (by rwa [interior_Icc] at hβ)

/-- `spectrum r` is strictly concave on `[-1, -betaStar r]`. -/
theorem strictConcaveOn_spectrum_Icc_neg_one_neg_betaStar {r : ℝ} (hr : 0 < r) :
    StrictConcaveOn ℝ (Icc (-1 : ℝ) (-betaStar r)) (spectrum r) := by
  have hsc := strictConcaveOn_spectrum_Icc_betaStar_one hr
  refine ⟨convex_Icc _ _, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have hnx : -x ∈ Icc (betaStar r) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hny : -y ∈ Icc (betaStar r) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlt := hsc.2 hnx hny (fun h ↦ hne (neg_inj.mp h)) ha hb hab
  have hl : a • x + b • y = -(a • (-x) + b • (-y)) := by simp [smul_eq_mul]; ring
  have hr1 : a • spectrum r x + b • spectrum r y = a • spectrum r (-x) + b • spectrum r (-y) := by
    simp [spectrum_neg]
  rwa [hl, spectrum_neg, hr1]

/-- `spectrum r` is concave on `[0, 1]` for every `r > 0`. -/
theorem concaveOn_spectrum_Icc_zero_one {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (spectrum r) := by
  have hderiv : ∀ β ∈ Ioo (0 : ℝ) 1, DifferentiableAt ℝ (spectrum r) β := fun β hβ ↦ by
    rcases lt_trichotomy β (betaStar r) with hlt | rfl | hgt
    · exact (hasDerivAt_spectrum_subballistic_pos hr ⟨hβ.1, hlt⟩).differentiableAt
    · exact (hasDerivAt_spectrum_betaStar hr).differentiableAt
    · exact (hasDerivAt_spectrum_ballistic_pos hr ⟨hgt, hβ.2⟩).differentiableAt
  have hanti_ball : StrictAntiOn (deriv (spectrum r)) (Ico (betaStar r) 1) := by
    have hcont : ContinuousOn (deriv (spectrum r)) (Ico (betaStar r) 1) := by
      refine ((continuousOn_specDerivPos hr).mono
        fun (x : ℝ) (hx : x ∈ Ico (betaStar r) 1) ↦
          ⟨(betaStar_pos hr).trans_le hx.1, hx.2⟩).congr fun β hβ ↦ ?_
      rcases eq_or_lt_of_le hβ.1 with rfl | hlt
      · rw [(hasDerivAt_spectrum_betaStar hr).deriv, specDerivPos,
          ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
      · rw [(hasDerivAt_spectrum_ballistic_pos hr ⟨hlt, hβ.2⟩).deriv, specDerivPos,
          ite_eq_right_iff.mpr fun h ↦ absurd hlt (not_lt.mpr h)]; rfl
    exact strictAntiOn_of_deriv_neg (convex_Ico _ _) hcont fun β hβ ↦
      deriv2_spectrum_ballistic_neg hr (by rwa [interior_Ico] at hβ)
  have hanti : AntitoneOn (deriv (spectrum r)) (Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ by
    rcases le_or_gt x (betaStar r) with hx_le | hx_gt
    · have hdx : deriv (spectrum r) x = Real.log (rho r) := by
        rcases eq_or_lt_of_le hx_le with rfl | hlt
        · exact (hasDerivAt_spectrum_betaStar hr).deriv
        · exact (hasDerivAt_spectrum_subballistic_pos hr ⟨hx.1, hlt⟩).deriv
      rcases le_or_gt y (betaStar r) with hy_le | hy_gt
      · have hdy : deriv (spectrum r) y = Real.log (rho r) := by
          rcases eq_or_lt_of_le hy_le with rfl | hlt
          · exact (hasDerivAt_spectrum_betaStar hr).deriv
          · exact (hasDerivAt_spectrum_subballistic_pos hr ⟨hy.1, hlt⟩).deriv
        rw [hdx, hdy]
      · rw [hdx, ← (hasDerivAt_spectrum_betaStar hr).deriv]
        exact (hanti_ball ⟨le_rfl, betaStar_lt_one hr⟩ ⟨hy_gt.le, hy.2⟩ hy_gt).le
    · exact hanti_ball.antitoneOn ⟨hx_gt.le, hx.2⟩ ⟨(hx_gt.trans_le hxy).le, hy.2⟩ hxy
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc _ _)
    (continuous_spectrum hr).continuousOn ?_ ?_
  · rw [interior_Icc]; exact fun β hβ ↦ (hderiv β hβ).differentiableWithinAt
  · rwa [interior_Icc]

/-- `spectrum r` is concave on `[-1, 0]` for every `r > 0`. -/
theorem concaveOn_spectrum_Icc_neg_one_zero {r : ℝ} (hr : 0 < r) :
    ConcaveOn ℝ (Icc (-1 : ℝ) 0) (spectrum r) := by
  have hc := concaveOn_spectrum_Icc_zero_one hr
  refine ⟨convex_Icc _ _, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hnx : -x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hny : -y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hle := hc.2 hnx hny ha hb hab
  have hl : a • x + b • y = -(a • (-x) + b • (-y)) := by simp [smul_eq_mul]; ring
  have hr1 : a • spectrum r x + b • spectrum r y = a • spectrum r (-x) + b • spectrum r (-y) := by
    simp [spectrum_neg]
  rwa [hl, spectrum_neg, hr1]

/-- At `betaBar r`, `spectrum r` has zero derivative (`HasDerivAt (spectrum r) 0 (betaBar r)`). -/
theorem hasDerivAt_spectrum_betaBar {r : ℝ} (hr : 0 < r) :
    HasDerivAt (spectrum r) 0 (betaBar r) := by
  have h := hasDerivAt_spectrum_ballistic_pos hr ⟨betaStar_lt_betaBar hr, betaBar_lt_one hr⟩
  have hder : deriv (lampEntropy r) (uBar r) = Real.log (omega r) := by
    have hlog := hasDerivAt_lampEntropy_log_div hr (uBar_pos hr) (uBar_lt_one hr)
    have hrat : r * (1 - uBar r) / uBar r = omega r := by
      rw [one_sub_uBar hr, uBar_def]; field_simp [hr.ne', (add_pos hr (omega_pos hr)).ne']
    rw [hlog.deriv, hrat]
  have hzero : lampEntropy r ((1 - betaBar r) / betaBar r) -
      deriv (lampEntropy r) ((1 - betaBar r) / betaBar r) / betaBar r = 0 := by
    rw [one_sub_betaBar_div_betaBar hr, lampEntropy_uBar hr, hder, betaBar_eq_inv_one_add_uBar hr]
    field_simp [(by linarith [uBar_pos hr] : 1 + uBar r ≠ 0)]; ring
  rwa [hzero] at h

private lemma spectrum_lt_log_omega_of_ne_pos {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (0 : ℝ) 1)
    (hne : x ≠ betaBar r) : spectrum r x < Real.log (omega r) := by
  have hsc := strictConcaveOn_spectrum_Icc_betaStar_one hr
  have hb_mem : betaBar r ∈ Icc (betaStar r) 1 :=
    ⟨(betaStar_lt_betaBar hr).le, (betaBar_lt_one hr).le⟩
  have hd0 := hasDerivAt_spectrum_betaBar hr
  have h_ball : ∀ y ∈ Icc (betaStar r) 1, y ≠ betaBar r → spectrum r y < Real.log (omega r) := by
    intro y hy hyne
    rw [← spectrum_betaBar hr]
    rcases lt_or_gt_of_ne hyne with hlt | hgt
    · have hsl := hsc.lt_slope_of_hasDerivAt hy hb_mem hlt hd0
      rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hsl; linarith
    · have hsl := hsc.slope_lt_of_hasDerivAt hb_mem hy hgt hd0
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hgt), zero_mul] at hsl; linarith
  rcases le_or_gt x (betaStar r) with hle | hgt
  · have hle1 : spectrum r x ≤ spectrum r (betaStar r) := by
      rw [spectrum_affine_subballistic_pos ⟨hx.1, hle⟩,
        spectrum_affine_subballistic_pos ⟨(betaStar_pos hr).le, le_rfl⟩]
      exact mul_le_mul_of_nonneg_right (by linarith) (log_rho_pos hr).le
    exact hle1.trans_lt (h_ball (betaStar r) ⟨le_rfl, (betaStar_lt_one hr).le⟩
      (betaStar_lt_betaBar hr).ne)
  · exact h_ball x ⟨hgt.le, hx.2⟩ hne

/-- On `[-1, 1]`, `spectrum r β ≤ log (omega r)` for every `r > 0`. -/
theorem spectrum_le_log_omega {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (-1 : ℝ) 1) :
    spectrum r β ≤ Real.log (omega r) := by
  have hpos : ∀ x ∈ Icc (0 : ℝ) 1, spectrum r x ≤ Real.log (omega r) := fun x hx ↦ by
    by_cases heq : x = betaBar r
    · rw [heq, spectrum_betaBar hr]
    · exact (spectrum_lt_log_omega_of_ne_pos hr hx heq).le
  rcases le_or_gt 0 β with h0 | hneg
  · exact hpos β ⟨h0, hβ.2⟩
  · rw [← spectrum_neg]; exact hpos (-β) ⟨by linarith, by linarith [hβ.1]⟩

/-- The global maximum `log (omega r)` of `spectrum r` on `[-1, 1]` is attained if and only if
`β = betaBar r ∨ β = -betaBar r`. -/
theorem spectrum_eq_log_omega_iff {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (-1 : ℝ) 1) :
    spectrum r β = Real.log (omega r) ↔ β = betaBar r ∨ β = -betaBar r := by
  constructor
  · intro heq
    rcases le_or_gt 0 β with h0 | hneg
    · left; by_contra hne
      exact (spectrum_lt_log_omega_of_ne_pos hr ⟨h0, hβ.2⟩ hne).ne heq
    · right; by_contra hne
      have heq' : spectrum r (-β) = Real.log (omega r) := by rwa [spectrum_neg]
      exact (spectrum_lt_log_omega_of_ne_pos hr ⟨by linarith, by linarith [hβ.1]⟩
        (fun h ↦ hne (by linarith))).ne heq'
  · rintro (rfl | rfl)
    · exact spectrum_betaBar hr
    · rw [spectrum_neg, spectrum_betaBar hr]

/-- `rateFunction r β ≥ 0` for all `β ∈ [-1, 1]` and `r > 0`. -/
theorem rateFunction_nonneg {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (-1 : ℝ) 1) :
    0 ≤ rateFunction r β := by
  rw [rateFunction_def]; linarith [spectrum_le_log_omega hr hβ]

/-- For `β ∈ [-1, 1]`, `rateFunction r β = 0 ↔ β = betaBar r ∨ β = -betaBar r`. -/
theorem rateFunction_eq_zero_iff {r β : ℝ} (hr : 0 < r) (hβ : β ∈ Icc (-1 : ℝ) 1) :
    rateFunction r β = 0 ↔ β = betaBar r ∨ β = -betaBar r := by
  rw [rateFunction_def, sub_eq_zero, eq_comm]; exact spectrum_eq_log_omega_iff hr hβ

/-! ### 5. Global Polytope and Unique Global Maximizer -/

/-- The global three-parameter polytope `Δ = {(β, ℓ, μ) : β ∈ [0, 1], (ℓ, μ) ∈ Δ_β}`. -/
def globalPolytope : Set (ℝ × ℝ × ℝ) :=
  {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ (q.2.1, q.2.2) ∈ variationalPolytope q.1}

/-- Definitional unfolding of `globalPolytope`. -/
theorem globalPolytope_def :
    globalPolytope = {q | q.1 ∈ Icc (0 : ℝ) 1 ∧ (q.2.1, q.2.2) ∈ variationalPolytope q.1} := by
  rfl

/-- Membership characterization for `globalPolytope`. -/
@[simp, grind =]
theorem mem_globalPolytope_iff {q : ℝ × ℝ × ℝ} :
    q ∈ globalPolytope ↔
      0 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.1 ≤ q.2.1 ∧ 0 ≤ q.2.2 ∧ q.2.2 ≤ q.2.1 ∧
        q.2.2 + 2 * q.2.1 - q.1 ≤ 1 := by
  simp [globalPolytope_def, mem_variationalPolytope_iff, and_assoc]

/-- `globalPolytope` is compact in `ℝ × ℝ × ℝ`. -/
theorem isCompact_globalPolytope : IsCompact globalPolytope := by
  have hsub : globalPolytope ⊆ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun q hq ↦ by
    rw [globalPolytope_def] at hq
    exact ⟨hq.1, variationalPolytope_subset_Icc_prod_Icc q.1 hq.2⟩
  have hclosed : IsClosed globalPolytope := by
    have h1 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {q : ℝ × ℝ × ℝ | q.1 ≤ 1} := isClosed_le continuous_fst continuous_const
    have h3 : IsClosed {q : ℝ × ℝ × ℝ | q.1 ≤ q.2.1} :=
      isClosed_le continuous_fst (continuous_fst.comp continuous_snd)
    have h4 : IsClosed {q : ℝ × ℝ × ℝ | 0 ≤ q.2.2} :=
      isClosed_le continuous_const (continuous_snd.comp continuous_snd)
    have h5 : IsClosed {q : ℝ × ℝ × ℝ | q.2.2 ≤ q.2.1} :=
      isClosed_le (continuous_snd.comp continuous_snd) (continuous_fst.comp continuous_snd)
    have h6 : IsClosed {q : ℝ × ℝ × ℝ | q.2.2 + 2 * q.2.1 - q.1 ≤ 1} :=
      isClosed_le (((continuous_snd.comp continuous_snd).add
        (continuous_const.mul (continuous_fst.comp continuous_snd))).sub continuous_fst)
        continuous_const
    have heq : globalPolytope =
        {q : ℝ × ℝ × ℝ | 0 ≤ q.1} ∩ ({q | q.1 ≤ 1} ∩ ({q | q.1 ≤ q.2.1} ∩
          ({q | 0 ≤ q.2.2} ∩ ({q | q.2.2 ≤ q.2.1} ∩ {q | q.2.2 + 2 * q.2.1 - q.1 ≤ 1})))) := by
      ext q; simp
    rw [heq]; exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter h6))))
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset hclosed hsub

/-- The unique global maximizer `q* = (β̄, β̄, 1 - β̄)` on `globalPolytope`. -/
noncomputable def optGlobal (r : ℝ) : ℝ × ℝ × ℝ :=
  (betaBar r, betaBar r, 1 - betaBar r)

/-- Definitional unfolding of `optGlobal`. -/
theorem optGlobal_def (r : ℝ) : optGlobal r = (betaBar r, betaBar r, 1 - betaBar r) := by rfl

/-- `optGlobal r ∈ globalPolytope` for `r > 0`. -/
theorem optGlobal_mem_globalPolytope {r : ℝ} (hr : 0 < r) : optGlobal r ∈ globalPolytope := by
  have hb_mem : betaBar r ∈ Icc (0 : ℝ) 1 := ⟨(betaBar_pos hr).le, (betaBar_lt_one hr).le⟩
  have hopt : (betaBar r, 1 - betaBar r) = optPoint r (betaBar r) :=
    (optPoint_of_betaStar_le hr (betaStar_lt_betaBar hr).le).symm
  rw [optGlobal_def, globalPolytope_def]
  exact ⟨hb_mem, hopt ▸ optPoint_mem_variationalPolytope hr hb_mem⟩

/-- `variationalFunctional r (optGlobal r).2 = log (omega r)` for `r > 0`. -/
theorem variationalFunctional_optGlobal {r : ℝ} (hr : 0 < r) :
    variationalFunctional r (optGlobal r).2 = Real.log (omega r) := by
  have hb_mem : betaBar r ∈ Icc (0 : ℝ) 1 := ⟨(betaBar_pos hr).le, (betaBar_lt_one hr).le⟩
  have hopt : (optGlobal r).2 = optPoint r (betaBar r) :=
    (optPoint_of_betaStar_le hr (betaStar_lt_betaBar hr).le).symm
  rw [hopt, variationalFunctional_optPoint hr hb_mem, spectrum_betaBar hr]

/-- Uniqueness of the global maximizer on `Δ`: for `q ∈ globalPolytope`, `q ≠ optGlobal r` implies
`variationalFunctional r q.2 < log (omega r)`. -/
theorem variationalFunctional_lt_log_omega_of_ne {r : ℝ} (hr : 0 < r) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ globalPolytope) (hne : q ≠ optGlobal r) :
    variationalFunctional r q.2 < Real.log (omega r) := by
  rw [globalPolytope_def] at hq
  have hq1_icc : q.1 ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hq.1.1], hq.1.2⟩
  by_cases h1 : q.1 = betaBar r
  · have hq2_ne : q.2 ≠ optPoint r q.1 := fun heq ↦ hne (by
      rw [h1, optPoint_of_betaStar_le hr (betaStar_lt_betaBar hr).le] at heq
      rw [optGlobal_def]; exact Prod.ext h1 heq)
    have hlt := variationalFunctional_lt_spectrum_of_ne hr hq.1 hq.2 hq2_ne
    rwa [h1, spectrum_betaBar hr] at hlt
  · have hle := variationalFunctional_le_spectrum hr hq.1 hq.2
    have hne_neg : q.1 ≠ -betaBar r := by linarith [betaBar_pos hr, hq.1.1]
    have hspec_lt : spectrum r q.1 < Real.log (omega r) :=
      lt_of_le_of_ne (spectrum_le_log_omega hr hq1_icc) fun heq ↦ by
        rcases (spectrum_eq_log_omega_iff hr hq1_icc).mp heq with h | h
        · exact h1 h
        · exact hne_neg h
    exact hle.trans_lt hspec_lt

/-- Uniform global variational gap outside `Metric.ball (optGlobal r) ε`. -/
theorem exists_global_variational_gap {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ globalPolytope, ε ≤ dist q (optGlobal r) →
      variationalFunctional r q.2 ≤ Real.log (omega r) - δ := by
  let K : Set (ℝ × ℝ × ℝ) := globalPolytope \ Metric.ball (optGlobal r) ε
  by_cases hne : K.Nonempty
  · have hcont : ContinuousOn (fun q : ℝ × ℝ × ℝ ↦ variationalFunctional r q.2) K :=
      (continuousOn_variationalFunctional r).comp continuous_snd.continuousOn fun q hq ↦ by
        have hq' := hq.1; rw [mem_globalPolytope_iff] at hq'; exact ⟨hq'.2.2.2.1, hq'.2.2.2.2.1⟩
    obtain ⟨q₀, hq₀K, hq₀_max⟩ :=
      (isCompact_globalPolytope.diff Metric.isOpen_ball).exists_isMaxOn hne hcont
    have hlt := variationalFunctional_lt_log_omega_of_ne hr hq₀K.1
      (fun h ↦ hq₀K.2 (h ▸ Metric.mem_ball_self hε))
    refine ⟨Real.log (omega r) - variationalFunctional r q₀.2, sub_pos.mpr hlt, fun q hq hd ↦ ?_⟩
    have hle : variationalFunctional r q.2 ≤ variationalFunctional r q₀.2 :=
      hq₀_max ⟨hq, by simpa [Metric.mem_ball] using hd⟩
    linarith
  · refine ⟨1, zero_lt_one, fun q hq hd ↦ ?_⟩
    exfalso; exact hne ⟨q, hq, by simpa [Metric.mem_ball] using hd⟩

/-! ### 6. Concentration Curvature and Taylor Lower Bound -/

private lemma hasDerivAt_rateFunction_ballistic {r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Ioo (betaStar r) 1) :
    HasDerivAt (rateFunction r) (-ballisticDeriv r x) x := by
  have hj :=
    (hasDerivAt_const x (Real.log (omega r))).sub (hasDerivAt_spectrum_ballistic_pos hr hx)
  have heq : (fun z : ℝ ↦ Real.log (omega r)) - spectrum r = rateFunction r := by
    ext z; exact (rateFunction_def r z).symm
  rwa [heq, zero_sub] at hj

private lemma deriv2_rateFunction_eq {r x : ℝ} (hr : 0 < r) (hx : x ∈ Ioo (betaStar r) 1) :
    deriv^[2] (rateFunction r) x = 1 / (x * (1 - x) * (2 * x - 1)) := by
  have hsub : deriv (rateFunction r) = -deriv (spectrum r) := by
    ext t
    rw [show rateFunction r = fun z ↦ Real.log (omega r) - spectrum r z from
      funext (rateFunction_def r)]
    exact deriv_const_sub _
  have hd2 : deriv^[2] (rateFunction r) x = -deriv^[2] (spectrum r) x := by
    change deriv (deriv (rateFunction r)) x = -deriv (deriv (spectrum r)) x
    rw [hsub]; exact deriv.neg
  rw [hd2, deriv2_spectrum_ballistic_eq hr hx]; ring

private lemma rateFunction_second_value_betaBar {r : ℝ} (hr : 0 < r) :
    1 / (betaBar r * (1 - betaBar r) * (2 * betaBar r - 1)) =
      (1 + 4 * r) ^ ((3 : ℝ) / 2) / r := by
  have h2ω : 2 * omega r - 1 ≠ 0 := by linarith [one_lt_omega hr]
  have h1 : 1 - omega r / (2 * omega r - 1) = (omega r - 1) / (2 * omega r - 1) := by
    rw [one_sub_div h2ω]; ring
  have h2 : 2 * (omega r / (2 * omega r - 1)) - 1 = 1 / (2 * omega r - 1) := by
    calc 2 * (omega r / (2 * omega r - 1)) - 1
        = (2 * omega r) / (2 * omega r - 1) - (2 * omega r - 1) / (2 * omega r - 1) := by
            rw [mul_div_assoc, div_self h2ω]
      _ = 1 / (2 * omega r - 1) := by rw [← sub_div]; ring
  have hsq : omega r * (omega r - 1) = r := by linarith [omega_sq hr.le]
  have hden : betaBar r * (1 - betaBar r) * (2 * betaBar r - 1) = r / (2 * omega r - 1) ^ 3 := by
    rw [betaBar_eq_omega_div hr, h1, h2]
    calc omega r / (2 * omega r - 1) * ((omega r - 1) / (2 * omega r - 1)) *
          (1 / (2 * omega r - 1))
        = (omega r * (omega r - 1)) / (2 * omega r - 1) ^ 3 := by field_simp [h2ω]
      _ = r / (2 * omega r - 1) ^ 3 := by rw [hsq]
  have hrpow : (Real.sqrt (1 + 4 * r)) ^ 3 = (1 + 4 * r) ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((1 + 4 * r) ^ ((1 : ℝ) / 2)) 3,
      ← Real.rpow_mul (by linarith)]
    norm_num
  rw [hden, one_div_div, two_mul_omega_sub_one, hrpow]

/-- Second derivative of the rate function at `betaBar r`:
`J''(β̄) = (1 + 4r)^{3/2} / r`. -/
theorem deriv2_rateFunction_betaBar {r : ℝ} (hr : 0 < r) :
    deriv^[2] (rateFunction r) (betaBar r) = (1 + 4 * r) ^ ((3 : ℝ) / 2) / r := by
  rw [deriv2_rateFunction_eq hr ⟨betaStar_lt_betaBar hr, betaBar_lt_one hr⟩,
    rateFunction_second_value_betaBar hr]

/-- Second derivative of the rate function at `-betaBar r`:
`J''(-β̄) = (1 + 4r)^{3/2} / r`. -/
theorem deriv2_rateFunction_neg_betaBar {r : ℝ} (hr : 0 < r) :
    deriv^[2] (rateFunction r) (-betaBar r) = (1 + 4 * r) ^ ((3 : ℝ) / 2) / r := by
  have hcomp : deriv (rateFunction r) = -(fun x ↦ deriv (rateFunction r) (-x)) := by
    ext x
    have hev : (fun t ↦ rateFunction r (-t)) = rateFunction r := funext (rateFunction_neg r)
    calc deriv (rateFunction r) x = deriv (fun t ↦ rateFunction r (-t)) x := by rw [hev]
      _ = -deriv (rateFunction r) (-x) := deriv_comp_neg (rateFunction r) x
  have hd2 : deriv^[2] (rateFunction r) (-betaBar r) =
      deriv^[2] (rateFunction r) (betaBar r) := by
    change deriv (deriv (rateFunction r)) (-betaBar r) =
      deriv (deriv (rateFunction r)) (betaBar r)
    calc deriv (deriv (rateFunction r)) (-betaBar r)
        = deriv (-(fun x ↦ deriv (rateFunction r) (-x))) (-betaBar r) := by
          conv_lhs => rw [hcomp]
      _ = -deriv (fun x ↦ deriv (rateFunction r) (-x)) (-betaBar r) := deriv.neg
      _ = -(-deriv (deriv (rateFunction r)) (-(-betaBar r))) := by
          rw [deriv_comp_neg (deriv (rateFunction r)) (-betaBar r)]
      _ = deriv (deriv (rateFunction r)) (betaBar r) := by simp
  rw [hd2, deriv2_rateFunction_betaBar hr]

private lemma quad_lower_on_Icc {r c M δ₁ : ℝ} (hr : 0 < r) (hδ₁ : 0 < δ₁)
    (hD_sub : Icc (betaBar r - δ₁) (betaBar r + δ₁) ⊆ Ioo (betaStar r) 1)
    (hD_low : ∀ t ∈ Icc (betaBar r - δ₁) (betaBar r + δ₁),
      M ≤ 1 / (t * (1 - t) * (2 * t - 1))) (hc : M / 2 = c / 2) :
    ∀ y ∈ Icc (betaBar r - δ₁) (betaBar r + δ₁),
      (c / 2) * (y - betaBar r) ^ 2 ≤ rateFunction r y := by
  let D : Set ℝ := Icc (betaBar r - δ₁) (betaBar r + δ₁)
  let g : ℝ → ℝ := fun t ↦ 1 / (t * (1 - t) * (2 * t - 1))
  let φ : ℝ → ℝ := fun t ↦ rateFunction r t - (M / 2) * (t - betaBar r) ^ 2
  let φ' : ℝ → ℝ := fun t ↦ deriv (rateFunction r) t - M * (t - betaBar r)
  have hφ_deriv : ∀ t ∈ D, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hd_J := hasDerivAt_rateFunction_ballistic hr (hD_sub ht)
    have hq_sub : HasDerivAt (fun x : ℝ ↦ x - betaBar r) 1 t := (hasDerivAt_id t).sub_const _
    have hd_q : HasDerivAt (fun x : ℝ ↦ (M / 2) * (x - betaBar r) ^ 2)
        (M * (t - betaBar r)) t := by
      refine (((hq_sub.pow 2).const_mul (M / 2)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_; ring
    refine ((hd_J.sub hd_q).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    dsimp only [φ']; rw [hd_J.deriv]
  have hφ'_deriv : ∀ t ∈ D, HasDerivAt φ' (g t - M) t := fun t ht ↦ by
    have ht_oo := hD_sub ht
    have hev : deriv (rateFunction r) =ᶠ[𝓝 t] fun x ↦ -ballisticDeriv r x := by
      filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with x hx
      exact (hasDerivAt_rateFunction_ballistic hr hx).deriv
    have hd_ball := (hasDerivAt_ballisticDeriv (r := r) ⟨(half_lt_betaStar hr).trans ht_oo.1,
      ht_oo.2⟩).neg
    have hd_J' : HasDerivAt (deriv (rateFunction r)) (g t) t := by
      refine (hd_ball.congr_of_eventuallyEq hev).congr_deriv ?_
      rw [← deriv2_spectrum_ballistic hr ht_oo, deriv2_spectrum_ballistic_eq hr ht_oo]
      dsimp only [g]; ring
    exact hd_J'.sub (by simpa using ((hasDerivAt_id t).sub_const _).const_mul M)
  have hφ'_mono : MonotoneOn φ' D := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun t ht ↦ (hφ'_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ'_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      rw [(hφ'_deriv t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hD_low _ (interior_subset ht)))
  have hφ'_zero : φ' (betaBar r) = 0 := by
    have hj := (hasDerivAt_const (betaBar r) (Real.log (omega r))).sub
      (hasDerivAt_spectrum_betaBar hr)
    have heq : (fun z : ℝ ↦ Real.log (omega r)) - spectrum r = rateFunction r := by
      ext z; exact (rateFunction_def r z).symm
    rw [heq, sub_zero] at hj; simp [φ', hj.deriv]
  have hb_D : betaBar r ∈ D := ⟨by linarith, by linarith⟩
  intro y hy
  have hφ_b : φ (betaBar r) = 0 := by simp [φ, rateFunction_betaBar hr]
  have h0_le_φ : 0 ≤ φ y := by
    rcases le_or_gt (betaBar r) y with hle | hlt
    · have hsub : Icc (betaBar r) (betaBar r + δ₁) ⊆ D := Icc_subset_Icc_left (by linarith)
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (betaBar r) (betaBar r + δ₁))
        (fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦
          (hφ_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hφ_deriv t (hsub (interior_subset ht))).deriv, ← hφ'_zero]
          exact hφ'_mono hb_D (hsub (interior_subset ht)) (interior_subset ht).1)
      rw [← hφ_b]; exact hmono ⟨le_rfl, by linarith⟩ ⟨hle, hy.2⟩ hle
    · have hsub : Icc (betaBar r - δ₁) (betaBar r) ⊆ D := Icc_subset_Icc_right (by linarith)
      have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (betaBar r - δ₁) (betaBar r))
        (fun t ht ↦ (hφ_deriv t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦
          (hφ_deriv t (hsub (interior_subset ht))).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hφ_deriv t (hsub (interior_subset ht))).deriv, ← hφ'_zero]
          exact hφ'_mono (hsub (interior_subset ht)) hb_D (interior_subset ht).2)
      rw [← hφ_b]; exact hanti ⟨hy.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt.le
  dsimp only [φ] at h0_le_φ; rw [← hc]; linarith

/-- Quadratic Taylor lower bound for `rateFunction r` near `±betaBar r`: for every `ε > 0`,
there is `δ > 0` such that for all
`β ∈ [-1, 1]` and `s ∈ (0, δ)` with `s ≤ ||β| - β̄|`,
`((1 + 4r)^{3/2} / (2r) - ε) * s^2 ≤ J(β)`. -/
theorem rateFunction_ge_quad_near_betaBar {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ β ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Ioo 0 δ, s ≤ |(|β| - betaBar r)| →
      ((1 + 4 * r) ^ ((3 : ℝ) / 2) / (2 * r) - ε) * s ^ 2 ≤ rateFunction r β := by
  let c : ℝ := (1 + 4 * r) ^ ((3 : ℝ) / 2) / r
  let M : ℝ := c - 2 * ε
  let g : ℝ → ℝ := fun t ↦ 1 / (t * (1 - t) * (2 * t - 1))
  have hb_mem : betaBar r ∈ Ioo (betaStar r) 1 := ⟨betaStar_lt_betaBar hr, betaBar_lt_one hr⟩
  have hg_cont : ContinuousAt g (betaBar r) :=
    continuousAt_const.div (by fun_prop) (mul_ne_zero (mul_ne_zero (betaBar_pos hr).ne'
      (sub_pos.mpr hb_mem.2).ne') (by linarith [(half_lt_betaStar hr).trans hb_mem.1]))
  have hnhds : Ioo (betaStar r) 1 ∩ {t : ℝ | M < g t} ∈ 𝓝 (betaBar r) :=
    inter_mem (Ioo_mem_nhds hb_mem.1 hb_mem.2) (hg_cont.preimage_mem_nhds (Ioi_mem_nhds (by
      dsimp only [g, M, c]; rw [rateFunction_second_value_betaBar hr]; linarith)))
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ₁ : ℝ := δ₀ / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hδ₀_pos
  have hD_ball : ∀ t ∈ Icc (betaBar r - δ₁) (betaBar r + δ₁), t ∈ Metric.ball (betaBar r) δ₀ :=
    fun t ht ↦ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : betaBar r - δ₀ / 2 ≤ t := ht.1
      have h2 : t ≤ betaBar r + δ₀ / 2 := ht.2
      constructor <;> linarith
  have hφ_ge := quad_lower_on_Icc (r := r) (c := c - 2 * ε) (M := M) hr hδ₁_pos
    (fun t ht ↦ (hball (hD_ball t ht)).1) (fun t ht ↦ le_of_lt (hball (hD_ball t ht)).2) rfl
  let K_out : Set ℝ := Icc (0 : ℝ) 1 \ Ioo (betaBar r - δ₁) (betaBar r + δ₁)
  have h0_K : (0 : ℝ) ∈ K_out := ⟨⟨le_rfl, zero_le_one⟩, fun hm ↦ by
    have hlt := (hball (hD_ball _ ⟨le_rfl, by linarith⟩)).1.1
    linarith [betaStar_pos hr, hm.1]⟩
  obtain ⟨y₀, hy₀K, hy₀_min⟩ := (isCompact_Icc.diff isOpen_Ioo).exists_isMinOn ⟨0, h0_K⟩
    (continuous_rateFunction hr).continuousOn
  have hm_pos : 0 < rateFunction r y₀ :=
    lt_of_le_of_ne (rateFunction_nonneg hr ⟨by linarith [hy₀K.1.1], hy₀K.1.2⟩) fun heq ↦ by
      rcases (rateFunction_eq_zero_iff hr ⟨by linarith [hy₀K.1.1], hy₀K.1.2⟩).mp heq.symm with
        h | h
      · exact hy₀K.2 (h ▸ ⟨by linarith, by linarith⟩)
      · linarith [betaBar_pos hr, hy₀K.1.1]
  let Mpos : ℝ := max 1 (c / 2 - ε)
  have hMpos : 0 < Mpos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let δ : ℝ := min δ₁ (Real.sqrt (rateFunction r y₀ / Mpos))
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (Real.sqrt_pos.mpr (div_pos hm_pos hMpos))
  refine ⟨δ, hδ_pos, fun β hβ s hs hdist ↦ ?_⟩
  have hce : (1 + 4 * r) ^ ((3 : ℝ) / 2) / (2 * r) - ε = c / 2 - ε := by dsimp only [c]; ring
  rw [hce]
  have hy_icc : |β| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg β, abs_le.mpr ⟨hβ.1, hβ.2⟩⟩
  have hJ_abs : rateFunction r β = rateFunction r |β| := by
    rcases le_or_gt 0 β with h0 | hneg
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg hneg, rateFunction_neg]
  rw [hJ_abs]
  by_cases hyD : |β| ∈ Icc (betaBar r - δ₁) (betaBar r + δ₁)
  · by_cases hc_nn : 0 ≤ c / 2 - ε
    · have hs_sq : s ^ 2 ≤ (|β| - betaBar r) ^ 2 := by
        rw [← sq_abs (|β| - betaBar r)]
        exact sq_le_sq' (by linarith [hs.1, abs_nonneg (|β| - betaBar r)]) hdist
      have hge := hφ_ge |β| hyD
      have hcm : (c - 2 * ε) / 2 = c / 2 - ε := by ring
      rw [hcm] at hge
      exact (mul_le_mul_of_nonneg_left hs_sq hc_nn).trans hge
    · exact (mul_nonpos_of_nonpos_of_nonneg (not_le.mp hc_nn).le (sq_nonneg s)).trans
        (rateFunction_nonneg hr ⟨by linarith [hy_icc.1], hy_icc.2⟩)
  · have hyK : |β| ∈ K_out := ⟨hy_icc, fun hm ↦ hyD ⟨hm.1.le, hm.2.le⟩⟩
    have hδ_sq : δ ^ 2 ≤ rateFunction r y₀ / Mpos := by
      calc δ ^ 2 ≤ (Real.sqrt (rateFunction r y₀ / Mpos)) ^ 2 := sq_le_sq'
            (by linarith [hδ_pos, Real.sqrt_nonneg (rateFunction r y₀ / Mpos)]) (min_le_right _ _)
        _ = rateFunction r y₀ / Mpos := Real.sq_sqrt (div_nonneg hm_pos.le hMpos.le)
    calc (c / 2 - ε) * s ^ 2 ≤ Mpos * s ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg s)
      _ ≤ Mpos * δ ^ 2 :=
          mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [hs.1]) hs.2.le) hMpos.le
      _ ≤ Mpos * (rateFunction r y₀ / Mpos) := mul_le_mul_of_nonneg_left hδ_sq hMpos.le
      _ = rateFunction r y₀ := mul_div_cancel₀ _ hMpos.ne'
      _ ≤ rateFunction r |β| := hy₀_min hyK

/-! ### 7. Case-1 Disproofs of Erroneous Global Claims -/

/-- Disproof of global concavity of `spectrum r` on `[-1, 1]` for every `r > 0`:
`I_r(0) = log ρ_r < (1 + β*) log ρ_r = (I_r(-β*) + I_r(β*)) / 2`. -/
theorem not_concaveOn_spectrum_Icc_neg_one_one {r : ℝ} (hr : 0 < r) :
    ¬ ConcaveOn ℝ (Icc (-1 : ℝ) 1) (spectrum r) := by
  intro hc
  have hm : -betaStar r ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [betaStar_lt_one hr], by linarith [betaStar_pos hr]⟩
  have hp : betaStar r ∈ Icc (-1 : ℝ) 1 :=
    ⟨by linarith [betaStar_pos hr], (betaStar_lt_one hr).le⟩
  have hle := hc.2 hm hp (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) / 2 + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (-betaStar r) + (1 / 2 : ℝ) • betaStar r = 0 := by simp [smul_eq_mul]
  rw [hmid, spectrum_zero hr] at hle
  have hlhs : (1 / 2 : ℝ) • spectrum r (-betaStar r) + (1 / 2 : ℝ) • spectrum r (betaStar r) =
      (1 + betaStar r) * Real.log (rho r) := by
    rw [spectrum_neg, spectrum_affine_subballistic_pos ⟨(betaStar_pos hr).le, le_rfl⟩]
    simp [smul_eq_mul]; ring
  rw [hlhs] at hle
  linarith [mul_pos (betaStar_pos hr) (log_rho_pos hr)]

/-- Disproof of differentiability of `spectrum r` at `0` for every `r > 0`. -/
theorem not_differentiableAt_spectrum_zero {r : ℝ} (hr : 0 < r) :
    ¬ DifferentiableAt ℝ (spectrum r) 0 := by
  intro hd
  have h_right : HasDerivWithinAt (spectrum r) (Real.log (rho r)) (Ici 0) 0 := by
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ (1 + x) * Real.log (rho r))
        (Real.log (rho r)) (Ici 0) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).mul_const
        (Real.log (rho r))).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simp [spectrum_zero hr])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (betaStar_pos hr)),
      eventually_mem_nhdsWithin] with x hx1 hx0
    exact spectrum_affine_subballistic_pos ⟨hx0, hx1.le⟩
  have h_left : HasDerivWithinAt (spectrum r) (-Real.log (rho r)) (Iic 0) 0 := by
    have hs : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) 0 :=
      ((hasDerivAt_id (0 : ℝ)).neg.const_add (1 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_add_neg])
    have hlin : HasDerivWithinAt (fun x : ℝ ↦ (1 - x) * Real.log (rho r))
        (-Real.log (rho r)) (Iic 0) 0 := by
      simpa using (hs.mul_const (Real.log (rho r))).hasDerivWithinAt
    refine hlin.congr_of_eventuallyEq ?_ (by simp [spectrum_zero hr])
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds (neg_lt_zero.mpr (betaStar_pos hr))),
      eventually_mem_nhdsWithin] with x hx1 hx0
    exact spectrum_affine_subballistic_neg ⟨hx1.le, hx0⟩
  have eqR : Real.log (rho r) = deriv (spectrum r) 0 := by
    rw [← h_right.derivWithin (uniqueDiffWithinAt_Ici 0),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)]
  have eqL : -Real.log (rho r) = deriv (spectrum r) 0 := by
    rw [← h_left.derivWithin (uniqueDiffWithinAt_Iic 0),
      hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)]
  linarith [log_rho_pos hr]

/-- Disproof of `C¹` regularity of `spectrum r` on `(-1, 1)` for every `r > 0`. -/
theorem not_contDiffOn_one_spectrum_Ioo {r : ℝ} (hr : 0 < r) :
    ¬ ContDiffOn ℝ 1 (spectrum r) (Ioo (-1 : ℝ) 1) := fun hc ↦
  not_differentiableAt_spectrum_zero hr (((hc.differentiableOn one_ne_zero) 0
    ⟨by norm_num, by norm_num⟩).differentiableAt (Ioo_mem_nhds (by norm_num) (by norm_num)))

/-- Disproof of real-analyticity of `spectrum r` at `0` for every `r > 0`. -/
theorem not_analyticAt_spectrum_zero {r : ℝ} (hr : 0 < r) : ¬ AnalyticAt ℝ (spectrum r) 0 :=
  fun ha ↦ not_differentiableAt_spectrum_zero hr ha.differentiableAt

/-- Disproof of midpoint affinity of `spectrum r` on `[-betaStar r, betaStar r]` for `r > 0`. -/
theorem not_affine_spectrum_Icc_neg_betaStar {r : ℝ} (hr : 0 < r) :
    spectrum r 0 ≠ (spectrum r (-betaStar r) + spectrum r (betaStar r)) / 2 := by
  rw [spectrum_zero hr, spectrum_neg,
    spectrum_affine_subballistic_pos ⟨(betaStar_pos hr).le, le_rfl⟩]
  linarith [mul_pos (betaStar_pos hr) (log_rho_pos hr)]

/-- Disproof of midpoint affinity of `rateFunction r` on `[-betaStar r, betaStar r]`
for `r > 0`. -/
theorem not_affine_rateFunction_Icc_neg_betaStar {r : ℝ} (hr : 0 < r) :
    rateFunction r 0 ≠ (rateFunction r (-betaStar r) + rateFunction r (betaStar r)) / 2 := by
  intro heq; apply not_affine_spectrum_Icc_neg_betaStar hr
  simp only [rateFunction_def] at heq; linarith

/-- Concrete `r = 1` disproof of global concavity of `spectrum 1` on `[-1, 1]`. -/
theorem not_concaveOn_spectrum_Icc_neg_one_one_one :
    ¬ ConcaveOn ℝ (Icc (-1 : ℝ) 1) (spectrum 1) :=
  not_concaveOn_spectrum_Icc_neg_one_one zero_lt_one

/-- Concrete `r = 1` disproof of differentiability of `spectrum 1` at `0`. -/
theorem not_differentiableAt_spectrum_zero_one : ¬ DifferentiableAt ℝ (spectrum 1) 0 :=
  not_differentiableAt_spectrum_zero zero_lt_one

/-- Concrete `r = 1` disproof of midpoint affinity of `spectrum 1` on `[-betaStar 1, betaStar 1]`.
-/
theorem not_affine_spectrum_Icc_neg_betaStar_one :
    spectrum 1 0 ≠ (spectrum 1 (-betaStar 1) + spectrum 1 (betaStar 1)) / 2 :=
  not_affine_spectrum_Icc_neg_betaStar zero_lt_one

/-- Concrete `r = 1` disproof of midpoint affinity of `rateFunction 1` on
`[-betaStar 1, betaStar 1]`. -/
theorem not_affine_rateFunction_Icc_neg_betaStar_one :
    rateFunction 1 0 ≠ (rateFunction 1 (-betaStar 1) + rateFunction 1 (betaStar 1)) / 2 :=
  not_affine_rateFunction_Icc_neg_betaStar zero_lt_one

end Papers.arxiv_2607_21658
