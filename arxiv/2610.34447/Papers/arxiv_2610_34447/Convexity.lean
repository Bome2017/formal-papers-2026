module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2610_34447.Auxiliary
public import Papers.arxiv_2610_34447.Defs
public import Papers.arxiv_2610_34447.Existence

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Convexity and Free Boundary Dichotomy (`arXiv:2610.34447`, §3.2)

This module formalizes Section 3.2 (Propositions 3.7, 3.8, and 3.9) of Marius Müller, *An
Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`), proved entirely under standard
Lean axioms:

* **Proposition 3.7:** every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)`
  satisfies `0 ≤ u''` a.e. on `(0, 1)`, `MonotoneOn (derivFun u) (Icc 0 1)`, and
  `ConvexOn ℝ (Icc 0 1) (valFun u)`. The proof constructs the 1D lower convex envelope `w` of
  `valFun u` on `[0, 1]`, establishes `w ∈ W^{2,2}(0, 1) ∩ 𝒜_sym(h)` with `w'' = u''` a.e. on
  `{w = u}` and `w'' = 0` a.e. on `{w < u}`, and compares `ℰ_θ(w)` with `ℰ_θ(u)`.
* **Proposition 3.8:** for `θ, h > 0`, every minimizer `u` of
  `ℰ_θ` in `𝒜_sym(h)` satisfies `derivFun u x ≠ 0` at every zero `x ∈ [0, 1]` of `valFun u`,
  proved via the scaling competitor `u_λ` (`λ > 1`) around the flat zero interval `[x₁, 1 - x₁]`.
* **Proposition 3.9:** for `θ, h > 0`, every minimizer `u` of `ℰ_θ` in
  `𝒜_sym(h)` has free boundary `{x ∈ (0, 1) | valFun u x = 0}` either empty or equal to
  `{a, 1 - a}` for some `a ∈ (0, 1 / 2)`, with `u > 0` on `(0, a) ∪ (1 - a, 1)` and `u < 0` on
  `(a, 1 - a)`.
* **Non-constant minimizer corollary:** every non-constant minimizer `u ≠ constW22 h` has a
  nonempty zero set in `(0, 1)`.

## Main declarations

* `Papers.arxiv_2610_34447.isMinimizer_deriv2Lp_nonneg_ae`
* `Papers.arxiv_2610_34447.isMinimizer_monotoneOn_derivFun`
* `Papers.arxiv_2610_34447.isMinimizer_convexOn`
* `Papers.arxiv_2610_34447.derivFun_ne_zero_of_valFun_eq_zero`
* `Papers.arxiv_2610_34447.zero_set_dichotomy`
* `Papers.arxiv_2610_34447.zero_set_nonempty_of_ne_constW22`

## Source correspondence

* `AltCaffarelliElastica.tex`, §3.2 (lines 694–825):
  * Proposition 3.7 (, lines 700–725):
    `Papers.arxiv_2610_34447.isMinimizer_deriv2Lp_nonneg_ae`,
    `Papers.arxiv_2610_34447.isMinimizer_monotoneOn_derivFun`,
    `Papers.arxiv_2610_34447.isMinimizer_convexOn`.
  * Proposition 3.8 (, lines 733–803):
    `Papers.arxiv_2610_34447.derivFun_ne_zero_of_valFun_eq_zero`.
  * Proposition 3.9 (, lines 811–824):
    `Papers.arxiv_2610_34447.zero_set_dichotomy`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2610_34447

/-! ### Lower convex envelope construction for `W^{2,2}(0, 1)` functions -/

private def convexEnvelopeSet (f : ℝ → ℝ) (x : ℝ) : Set ℝ :=
  {y : ℝ | ∃ g : ℝ → ℝ, ConvexOn ℝ (Icc (0 : ℝ) 1) g ∧
    (∀ t ∈ Icc (0 : ℝ) 1, g t ≤ f t) ∧ g x = y}

private def convexEnvelope (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup (convexEnvelopeSet f x)

private lemma abs_valFun_sub_le (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |valFun u t - valFun u s| ≤ ‖derivRep u‖ * |t - s| := by
  rw [← integral_derivFun_eq_sub u hs ht]
  have hbound : ∀ r ∈ uIoc s t, ‖derivFun u r‖ ≤ ‖derivRep u‖ := fun r hr ↦ by
    have hrIcc := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr
    rw [derivFun_of_mem_Icc u hrIcc]
    exact ContinuousMap.norm_coe_le_norm (derivRep u) ⟨r, hrIcc⟩
  simpa only [Real.norm_eq_abs, abs_sub_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const hbound

private lemma convexEnvelopeSet_nonempty (u : W22Unit) (x : ℝ) :
    (convexEnvelopeSet (valFun u) x).Nonempty := by
  refine ⟨valFun u 0 - ‖derivRep u‖, fun _ ↦ valFun u 0 - ‖derivRep u‖,
    convexOn_const _ (convex_Icc 0 1), fun t ht ↦ ?_, rfl⟩
  have hlip := abs_valFun_sub_le u (left_mem_Icc.2 zero_le_one) ht
  rw [sub_zero, abs_of_nonneg ht.1] at hlip
  nlinarith [(abs_le.1 hlip).1, norm_nonneg (derivRep u), ht.2]

private lemma convexEnvelopeSet_bddAbove (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    BddAbove (convexEnvelopeSet f x) :=
  ⟨f x, by rintro _ ⟨g, -, hgf, rfl⟩; exact hgf x hx⟩

private lemma convexEnvelope_le (u : W22Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    convexEnvelope (valFun u) x ≤ valFun u x :=
  csSup_le (convexEnvelopeSet_nonempty u x) (by rintro _ ⟨g, -, hgf, rfl⟩; exact hgf x hx)

private lemma le_convexEnvelope (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc (0 : ℝ) 1) g)
    (hgf : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ f t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    g x ≤ convexEnvelope f x :=
  le_csSup (convexEnvelopeSet_bddAbove f hx) ⟨g, hg, hgf, rfl⟩

private lemma convexOn_convexEnvelope (u : W22Unit) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (convexEnvelope (valFun u)) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  refine csSup_le (convexEnvelopeSet_nonempty u (a • x + b • y)) ?_
  rintro _ ⟨g, hg, hgf, rfl⟩
  have h1 := hg.2 hx hy ha hb hab
  have h2 := le_convexEnvelope (valFun u) hg hgf hx
  have h3 := le_convexEnvelope (valFun u) hg hgf hy
  simp only [smul_eq_mul] at h1 ⊢
  nlinarith

private lemma convexEnvelope_symm {u : W22Unit} (hsym : IsSymmetricGraph u) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) :
    convexEnvelope (valFun u) (1 - x) = convexEnvelope (valFun u) x := by
  have hle : ∀ z ∈ Icc (0 : ℝ) 1,
      convexEnvelope (valFun u) (1 - z) ≤ convexEnvelope (valFun u) z := by
    intro z hz
    refine csSup_le (convexEnvelopeSet_nonempty u (1 - z)) ?_
    rintro _ ⟨g, hg, hgf, rfl⟩
    refine le_convexEnvelope (valFun u) (g := fun t ↦ g (1 - t)) ?_ ?_ hz
    · refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab ↦ ?_⟩
      have heq : 1 - (a • s + b • t) = a • (1 - s) + b • (1 - t) := by
        simp only [smul_eq_mul]; linear_combination -hab
      change g (1 - (a • s + b • t)) ≤ a • g (1 - s) + b • g (1 - t)
      rw [heq]
      exact hg.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩
        ⟨by linarith [ht.2], by linarith [ht.1]⟩ ha hb hab
    · intro t ht
      simpa only [hsym t ht] using hgf (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h2 := hle (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [sub_sub_cancel] at h2
  exact le_antisymm (hle x hx) h2

private lemma affine_convexOn (a b : ℝ) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t : ℝ ↦ a * t + b) :=
  ⟨convex_Icc 0 1, fun x _ y _ c d _ _ hcd ↦ by
    simp only [smul_eq_mul]
    exact (show a * (c * x + d * y) + b = c * (a * x + b) + d * (a * y + b) by
      linear_combination -b * hcd).le⟩

private lemma convexEnvelope_lower_zero (u : W22Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    valFun u 0 - ‖derivRep u‖ * x ≤ convexEnvelope (valFun u) x := by
  have h := le_convexEnvelope (valFun u) (affine_convexOn (-‖derivRep u‖) (valFun u 0))
    (fun t ht ↦ by
      have hlip := abs_valFun_sub_le u (left_mem_Icc.2 zero_le_one) ht
      rw [sub_zero, abs_of_nonneg ht.1] at hlip
      linarith [(abs_le.1 hlip).1]) hx
  linarith

private lemma convexEnvelope_lower_one (u : W22Unit) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    valFun u 1 - ‖derivRep u‖ * (1 - x) ≤ convexEnvelope (valFun u) x := by
  have h := le_convexEnvelope (valFun u)
    (affine_convexOn ‖derivRep u‖ (valFun u 1 - ‖derivRep u‖))
    (fun t ht ↦ by
      have hlip := abs_valFun_sub_le u (right_mem_Icc.2 zero_le_one) ht
      rw [abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.2 ht.2)] at hlip
      linarith [(abs_le.1 hlip).1]) hx
  linarith

private lemma convexEnvelope_zero (u : W22Unit) : convexEnvelope (valFun u) 0 = valFun u 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  linarith [convexEnvelope_lower_zero u h0, convexEnvelope_le u h0]

private lemma convexEnvelope_one (u : W22Unit) : convexEnvelope (valFun u) 1 = valFun u 1 := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  linarith [convexEnvelope_lower_one u h1, convexEnvelope_le u h1]

private lemma abs_convexEnvelope_sub_le (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |convexEnvelope (valFun u) t - convexEnvelope (valFun u) s| ≤ ‖derivRep u‖ * |t - s| := by
  let w := convexEnvelope (valFun u)
  let M := ‖derivRep u‖
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) w := convexOn_convexEnvelope u
  have h0mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hlt_case : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a < b →
      |w b - w a| ≤ M * (b - a) := by
    intro a b ha hb hab
    have hlow : -M ≤ (w b - w a) / (b - a) := by
      rcases eq_or_lt_of_le ha.1 with rfl | ha0
      · rw [sub_zero, le_div_iff₀ hab]
        linarith [convexEnvelope_lower_zero u hb, convexEnvelope_zero u]
      · refine (le_div_iff₀ (by linarith : (0 : ℝ) < a - 0) |>.2 ?_).trans
          (hconv.slope_mono_adjacent h0mem hb ha0 hab)
        linarith [convexEnvelope_lower_zero u ha, convexEnvelope_zero u]
    have hhigh : (w b - w a) / (b - a) ≤ M := by
      rcases eq_or_lt_of_le hb.2 with rfl | hb1
      · rw [div_le_iff₀ (sub_pos.2 hab)]
        linarith [convexEnvelope_lower_one u ha, convexEnvelope_one u]
      · refine (hconv.slope_mono_adjacent ha h1mem hab hb1).trans
          ((div_le_iff₀ (sub_pos.2 hb1)).2 ?_)
        linarith [convexEnvelope_lower_one u hb, convexEnvelope_one u]
    rw [le_div_iff₀ (sub_pos.2 hab)] at hlow
    rw [div_le_iff₀ (sub_pos.2 hab)] at hhigh
    exact abs_le.2 ⟨by linarith, by linarith⟩
  rcases lt_trichotomy s t with hst | rfl | hts
  · rw [abs_of_pos (sub_pos.2 hst)]; exact hlt_case s t hs ht hst
  · simp
  · rw [abs_sub_comm (w t) (w s), abs_sub_comm t s, abs_of_pos (sub_pos.2 hts)]
    exact hlt_case t s ht hs hts

private lemma continuousOn_convexEnvelope (u : W22Unit) :
    ContinuousOn (convexEnvelope (valFun u)) (Icc (0 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  refine ⟨ε / (‖derivRep u‖ + 1), by positivity, fun y hy hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  calc
    |convexEnvelope (valFun u) y - convexEnvelope (valFun u) x|
      ≤ ‖derivRep u‖ * |y - x| := abs_convexEnvelope_sub_le u hx hy
    _ ≤ ‖derivRep u‖ * (ε / (‖derivRep u‖ + 1)) := mul_le_mul_of_nonneg_left hxy.le (norm_nonneg _)
    _ < (‖derivRep u‖ + 1) * (ε / (‖derivRep u‖ + 1)) := by
          nlinarith [div_pos hε (by positivity : 0 < ‖derivRep u‖ + 1)]
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma convexEnvelope_locally_affine (u : W22Unit) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo (0 : ℝ) 1) (hlt : convexEnvelope (valFun u) x₀ < valFun u x₀) :
    ∃ r > 0, Icc (x₀ - r) (x₀ + r) ⊆ Ioo (0 : ℝ) 1 ∧
      ∃ m b : ℝ, ∀ x ∈ Icc (x₀ - r) (x₀ + r), convexEnvelope (valFun u) x = m * x + b := by
  let w := convexEnvelope (valFun u)
  let δ : ℝ := valFun u x₀ - w x₀
  have hδ : 0 < δ := sub_pos.2 hlt
  have hw_contAt : ContinuousAt w x₀ :=
    (continuousOn_convexEnvelope u x₀ (Ioo_subset_Icc_self hx₀)).continuousAt
      (Icc_mem_nhds hx₀.1 hx₀.2)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.1 hw_contAt (δ / 4) (by linarith)
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.continuousAt_iff.1 ((continuous_valFun u).continuousAt (x := x₀)) (δ / 4) (by linarith)
  let r : ℝ := min (min (r₁ / 2) (r₂ / 2)) (min (x₀ / 2) ((1 - x₀) / 2))
  have hr : 0 < r := by
    have : 0 < x₀ := hx₀.1
    have : 0 < 1 - x₀ := sub_pos.2 hx₀.2
    positivity
  have hsub : Icc (x₀ - r) (x₀ + r) ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    have hrL : r ≤ x₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hrR : r ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨by linarith [hx.1, hx₀.1], by linarith [hx.2, hx₀.2]⟩
  let c : ℝ := x₀ - r
  let d : ℝ := x₀ + r
  have hcd : c < d := by dsimp [c, d]; linarith
  have hc_mem : c ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hsub ⟨le_rfl, hcd.le⟩)
  have hd_mem : d ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (hsub ⟨hcd.le, le_rfl⟩)
  let m : ℝ := (w d - w c) / (d - c)
  let L : ℝ → ℝ := fun x ↦ m * x + (w c - m * c)
  have hLd : L d = w d := by dsimp [L, m]; field_simp [(sub_pos.2 hcd).ne']; ring
  have hconv_w : ConvexOn ℝ (Icc (0 : ℝ) 1) w := convexOn_convexEnvelope u
  have hL_le_w_out : ∀ x ∈ Icc (0 : ℝ) 1, x ∉ Icc c d → L x ≤ w x := by
    intro x hx hx_not
    rcases lt_or_gt_of_ne (fun h ↦ hx_not ⟨h.ge, h.le.trans hcd.le⟩) with hxc | hcx
    · have hs := (div_le_iff₀ (by linarith : 0 < d - x)).1
        (hconv_w.secant_mono_aux3 hx hd_mem hxc hcd)
      have : w d - L x = m * (d - x) := by rw [← hLd]; dsimp [L]; ring
      linarith
    · have hdx : d < x := lt_of_not_ge fun hle ↦ hx_not ⟨hcx.le, hle⟩
      have hs := (le_div_iff₀ (by linarith : 0 < x - c)).1
        (hconv_w.secant_mono_aux2 hc_mem hx hcd hdx)
      have : L x - w c = m * (x - c) := by dsimp [L]; ring
      linarith
  have hw_le_L_in : ∀ x ∈ Icc c d, w x ≤ L x := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · dsimp [L]; linarith
    · rcases eq_or_lt_of_le hx.2 with rfl | hxd
      · rw [hLd]
      · have hs := (div_le_iff₀ (sub_pos.2 hcx)).1 (hconv_w.secant_mono_aux2 hc_mem hd_mem hcx hxd)
        have : L x - w c = m * (x - c) := by dsimp [L]; ring
        linarith
  have hL_le_f_in : ∀ x ∈ Icc c d, L x ≤ valFun u x := by
    intro x hx
    have hdist : ∀ y ∈ Icc c d, |y - x₀| ≤ r := fun y hy ↦ abs_le.2 ⟨by linarith [hy.1],
      by linarith [hy.2]⟩
    have hr1 : r < r₁ := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
    have hr2 : r < r₂ := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr₂)
    have hwc : |w c - w x₀| < δ / 4 := by
      simpa only [Real.dist_eq] using
        hball₁ (by rw [Real.dist_eq]; exact (hdist c ⟨le_rfl, hcd.le⟩).trans_lt hr1)
    have hwd : |w d - w x₀| < δ / 4 := by
      simpa only [Real.dist_eq] using
        hball₁ (by rw [Real.dist_eq]; exact (hdist d ⟨hcd.le, le_rfl⟩).trans_lt hr1)
    have hfx : |valFun u x - valFun u x₀| < δ / 4 := by
      simpa only [Real.dist_eq] using hball₂ (by rw [Real.dist_eq]; exact (hdist x hx).trans_lt hr2)
    have hL_max : L x ≤ max (w c) (w d) := by
      have hne : d - c ≠ 0 := (sub_pos.2 hcd).ne'
      have hcomb : L x = ((d - x) / (d - c)) * w c + ((x - c) / (d - c)) * w d := by
        dsimp [L, m]; field_simp [hne]; ring
      have h1 : 0 ≤ (d - x) / (d - c) := div_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 hcd).le
      have h2 : 0 ≤ (x - c) / (d - c) := div_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hcd).le
      have hsum : (d - x) / (d - c) + (x - c) / (d - c) = 1 := by field_simp [hne]; ring
      rw [hcomb]
      calc
        _ ≤ ((d - x) / (d - c)) * max (w c) (w d) + ((x - c) / (d - c)) * max (w c) (w d) := by
            gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
        _ = max (w c) (w d) := by rw [← add_mul, hsum, one_mul]
    have hmax_lt : max (w c) (w d) < w x₀ + δ / 4 :=
      max_lt (by linarith [(abs_lt.1 hwc).2]) (by linarith [(abs_lt.1 hwd).2])
    linarith [(abs_lt.1 hfx).1]
  have hsup_le : ∀ x ∈ Icc (0 : ℝ) 1, (w ⊔ L) x ≤ valFun u x := fun x hx ↦ by
    change max (w x) (L x) ≤ valFun u x
    have hwx := convexEnvelope_le u hx
    by_cases hcd_x : x ∈ Icc c d
    · exact max_le hwx (hL_le_f_in x hcd_x)
    · exact max_le hwx ((hL_le_w_out x hx hcd_x).trans hwx)
  have hsup_le_w : ∀ x ∈ Icc (0 : ℝ) 1, (w ⊔ L) x ≤ w x := fun x hx ↦
    le_convexEnvelope (valFun u) (hconv_w.sup (affine_convexOn m (w c - m * c))) hsup_le hx
  refine ⟨r, hr, hsub, m, w c - m * c, fun x hx ↦ le_antisymm (hw_le_L_in x hx) ?_⟩
  exact (le_max_right (w x) (L x)).trans (hsup_le_w x (Ioo_subset_Icc_self (hsub hx)))

private lemma hasDerivAt_convexEnvelope_of_eq (u : W22Unit) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (heq : convexEnvelope (valFun u) x = valFun u x) :
    HasDerivAt (convexEnvelope (valFun u)) (derivFun u x) x := by
  let w := convexEnvelope (valFun u)
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) w := convexOn_convexEnvelope u
  have hx_int : x ∈ interior (Icc (0 : ℝ) 1) := by rwa [interior_Icc]
  have hL := hconv.hasDerivWithinAt_leftDeriv_of_mem_interior hx_int
  have hR := hconv.hasDerivWithinAt_rightDeriv_of_mem_interior hx_int
  have hLR := hconv.leftDeriv_le_rightDeriv_of_mem_interior hx_int
  have hf_deriv := hasDerivAt_valFun u hx
  have hR_le : derivWithin w (Ioi x) x ≤ derivFun u x := by
    refine le_of_tendsto_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hR)
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hf_deriv.hasDerivWithinAt) ?_
    filter_upwards [Ioo_mem_nhdsGT hx.2] with y hy
    simp only [slope_def_field, w, heq]
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (convexEnvelope_le u ⟨le_trans hx.1.le hy.1.le, hy.2.le⟩) _)
      (sub_pos.2 hy.1).le
  have hle_L : derivFun u x ≤ derivWithin w (Iio x) x := by
    refine le_of_tendsto_of_tendsto
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hf_deriv.hasDerivWithinAt)
      ((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl x)).1 hL) ?_
    filter_upwards [Ioo_mem_nhdsLT hx.1] with y hy
    simp only [slope_def_field, w, heq, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right
      (sub_le_sub_right (convexEnvelope_le u ⟨hy.1.le, le_trans hy.2.le hx.2.le⟩) _)
      (inv_nonpos.2 (sub_neg.2 hy.2).le)
  rw [le_antisymm (hLR.trans hR_le) hle_L] at hL
  rw [le_antisymm hR_le (hle_L.trans hLR)] at hR
  exact hasDerivWithinAt_univ.1 (by
    rw [← Iic_union_Ici]
    exact (hasDerivWithinAt_Iio_iff_Iic.1 hL).union (hasDerivWithinAt_Ioi_iff_Ici.1 hR))

private lemma differentiableAt_convexEnvelope (u : W22Unit) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (convexEnvelope (valFun u)) x := by
  rcases eq_or_lt_of_le (convexEnvelope_le u (Ioo_subset_Icc_self hx)) with heq | hlt
  · exact (hasDerivAt_convexEnvelope_of_eq u hx heq).differentiableAt
  · obtain ⟨r, hr, -, m, b, haff⟩ := convexEnvelope_locally_affine u hx hlt
    have hev : convexEnvelope (valFun u) =ᶠ[𝓝 x] fun t ↦ m * t + b := by
      filter_upwards [Icc_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r)] with t ht
      exact haff t ht
    exact ((by simpa using ((hasDerivAt_id x).const_mul m).add_const b :
      HasDerivAt (fun t : ℝ ↦ m * t + b) m x).congr_of_eventuallyEq hev).differentiableAt

private lemma hasDerivAt_deriv_convexEnvelope_of_lt (u : W22Unit) {x : ℝ}
    (hx : x ∈ Ioo (0 : ℝ) 1) (hlt : convexEnvelope (valFun u) x < valFun u x) :
    HasDerivAt (deriv (convexEnvelope (valFun u))) 0 x := by
  obtain ⟨r, hr, -, m, b, haff⟩ := convexEnvelope_locally_affine u hx hlt
  have hev : deriv (convexEnvelope (valFun u)) =ᶠ[𝓝 x] fun _ ↦ m := by
    filter_upwards [Ioo_mem_nhds (by linarith : x - r < x) (by linarith : x < x + r)] with t ht
    have hloc : convexEnvelope (valFun u) =ᶠ[𝓝 t] fun s ↦ m * s + b := by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
      exact haff s hs
    exact ((by simpa using ((hasDerivAt_id t).const_mul m).add_const b :
      HasDerivAt (fun s : ℝ ↦ m * s + b) m t).congr_of_eventuallyEq hloc).deriv
  exact (hasDerivAt_const x m).congr_of_eventuallyEq hev

private lemma deriv_convexEnvelope_eq_of_strict_on_Ioo (u : W22Unit) {a b : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a < b)
    (hlt : ∀ x ∈ Ioo a b, convexEnvelope (valFun u) x < valFun u x) :
    deriv (convexEnvelope (valFun u)) a = deriv (convexEnvelope (valFun u)) b := by
  let w := convexEnvelope (valFun u)
  have hderiv_zero : ∀ x ∈ Ioo a b, HasDerivAt (deriv w) 0 x := fun x hx ↦
    hasDerivAt_deriv_convexEnvelope_of_lt u ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩ (hlt x hx)
  let m : ℝ := deriv w ((a + b) / 2)
  have hconst_deriv : ∀ x ∈ Ioo a b, deriv w x = m := fun x hx ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ (hderiv_zero y hy).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ (hderiv_zero y hy).deriv) hx ⟨by linarith, by linarith⟩
  let h : ℝ → ℝ := fun x ↦ w x - m * x
  have hh_cont : ContinuousOn h (Icc a b) :=
    ((continuousOn_convexEnvelope u).mono (Icc_subset_Icc ha.1.le hb.2.le)).sub
      (continuous_const.mul continuous_id).continuousOn
  have hh_deriv : ∀ x ∈ Ioo a b, HasDerivAt h 0 x := fun x hx ↦ by
    have hdw : HasDerivAt w m x := by
      rw [← hconst_deriv x hx]
      exact (differentiableAt_convexEnvelope u ⟨lt_trans ha.1 hx.1, lt_trans hx.2 hb.2⟩).hasDerivAt
    have hdm : HasDerivAt (fun t : ℝ ↦ m * t) m x := by simpa using (hasDerivAt_id x).const_mul m
    simpa only [h, sub_self] using hdw.fun_sub hdm
  have hh_diff : DifferentiableOn ℝ h (interior (Icc a b)) := fun y hy ↦ by
    rw [interior_Icc] at hy; exact (hh_deriv y hy).differentiableAt.differentiableWithinAt
  have hh_d0 : ∀ y ∈ interior (Icc a b), deriv h y = 0 := fun y hy ↦ by
    rw [interior_Icc] at hy; exact (hh_deriv y hy).deriv
  have hmono1 : MonotoneOn h (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b) hh_cont hh_diff fun y hy ↦ (hh_d0 y hy).ge
  have hanti1 : AntitoneOn h (Icc a b) :=
    antitoneOn_of_deriv_nonpos (convex_Icc a b) hh_cont hh_diff fun y hy ↦ (hh_d0 y hy).le
  have hw_aff : ∀ x ∈ Icc a b, w x = w a + m * (x - a) := fun x hx ↦ by
    have heq : h x = h a := le_antisymm
      (hanti1 (left_mem_Icc.2 hab.le) hx hx.1) (hmono1 (left_mem_Icc.2 hab.le) hx hx.1)
    dsimp only [h] at heq; linarith
  have hda : deriv w a = m := by
    have h1 := (differentiableAt_convexEnvelope u ha).hasDerivAt.hasDerivWithinAt (s := Ioi a)
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ w a + m * (x - a)) m (Ioi a) a :=
      (by simpa using (((hasDerivAt_id a).sub_const a).const_mul m).const_add (w a) :
        HasDerivAt (fun x : ℝ ↦ w a + m * (x - a)) m a).hasDerivWithinAt
    have hev : w =ᶠ[𝓝[>] a] fun x ↦ w a + m * (x - a) :=
      Filter.mem_of_superset (Ioo_mem_nhdsGT hab) fun x hx ↦ hw_aff x (Ioo_subset_Icc_self hx)
    exact (h1.derivWithin (uniqueDiffWithinAt_Ioi a)).symm.trans
      ((h2.congr_of_eventuallyEq hev (by simp)).derivWithin (uniqueDiffWithinAt_Ioi a))
  have hdb : deriv w b = m := by
    have h1 := (differentiableAt_convexEnvelope u hb).hasDerivAt.hasDerivWithinAt (s := Iio b)
    have h2 : HasDerivWithinAt (fun x : ℝ ↦ w a + m * (x - a)) m (Iio b) b :=
      (by simpa using (((hasDerivAt_id b).sub_const a).const_mul m).const_add (w a) :
        HasDerivAt (fun x : ℝ ↦ w a + m * (x - a)) m b).hasDerivWithinAt
    have hev : w =ᶠ[𝓝[<] b] fun x ↦ w a + m * (x - a) :=
      Filter.mem_of_superset (Ioo_mem_nhdsLT hab) fun x hx ↦ hw_aff x (Ioo_subset_Icc_self hx)
    exact (h1.derivWithin (uniqueDiffWithinAt_Iio b)).symm.trans
      ((h2.congr_of_eventuallyEq hev (hw_aff b (right_mem_Icc.2 hab.le))).derivWithin
        (uniqueDiffWithinAt_Iio b))
  rw [hda, hdb]

private lemma deriv_convexEnvelope_sub_le_integral (u : W22Unit) {s t : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (hst : s ≤ t) :
    0 ≤ deriv (convexEnvelope (valFun u)) t - deriv (convexEnvelope (valFun u)) s ∧
    deriv (convexEnvelope (valFun u)) t - deriv (convexEnvelope (valFun u)) s ≤
      ∫ r in s..t, |deriv2Lp u r| := by
  let w := convexEnvelope (valFun u)
  have hmono : MonotoneOn (deriv w) (Ioo (0 : ℝ) 1) :=
    ((convexOn_convexEnvelope u).subset Ioo_subset_Icc_self (convex_Ioo 0 1)).monotoneOn_deriv
      (fun x hx ↦ differentiableAt_convexEnvelope u hx)
  refine ⟨sub_nonneg.2 (hmono hs ht hst), ?_⟩
  rcases eq_or_lt_of_le hst with rfl | hst_lt
  · simp
  let wExt : ℝ → ℝ := fun x ↦ w (projIcc 0 1 zero_le_one x)
  have hwExt_cont : Continuous wExt :=
    (continuousOn_convexEnvelope u).comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 1 zero_le_one x).2
  have hwExt_eq : ∀ x ∈ Icc (0 : ℝ) 1, wExt x = w x := fun x hx ↦ by
    simp only [wExt, projIcc_of_mem zero_le_one hx]
  let S : Set ℝ := Icc s t ∩ {x : ℝ | wExt x = valFun u x}
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_eq hwExt_cont (continuous_valFun u))
  by_cases hS : S.Nonempty
  · obtain ⟨s₁, hs₁_mem, hs₁_min⟩ := hS_compact.exists_isLeast hS
    obtain ⟨t₁, ht₁_mem, ht₁_max⟩ := hS_compact.exists_isGreatest hS
    have hs₁_Ioo : s₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hs.1 hs₁_mem.1.1, lt_of_le_of_lt hs₁_mem.1.2 ht.2⟩
    have ht₁_Ioo : t₁ ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_lt_of_le hs.1 ht₁_mem.1.1, lt_of_le_of_lt ht₁_mem.1.2 ht.2⟩
    have hs₁_le_t₁ : s₁ ≤ t₁ := hs₁_min ht₁_mem
    have hds : deriv w s = deriv w s₁ := by
      rcases eq_or_lt_of_le hs₁_mem.1.1 with rfl | hss₁
      · rfl
      · refine deriv_convexEnvelope_eq_of_strict_on_Ioo u hs hs₁_Ioo hss₁ fun x hx ↦ ?_
        have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1.le hx.1.le, le_trans hx.2.le hs₁_Ioo.2.le⟩
        refine lt_of_le_of_ne (convexEnvelope_le u hx01) fun heq ↦ hx.2.not_ge (hs₁_min ?_)
        exact ⟨⟨hx.1.le, le_trans hx.2.le hs₁_mem.1.2⟩, by
          change wExt x = valFun u x; rwa [hwExt_eq x hx01]⟩
    have hdt : deriv w t₁ = deriv w t := by
      rcases eq_or_lt_of_le ht₁_mem.1.2 with rfl | ht₁t
      · rfl
      · refine deriv_convexEnvelope_eq_of_strict_on_Ioo u ht₁_Ioo ht ht₁t fun x hx ↦ ?_
        have hx01 : x ∈ Icc (0 : ℝ) 1 :=
          ⟨le_trans hs.1.le (le_trans ht₁_mem.1.1 hx.1.le), le_trans hx.2.le ht.2.le⟩
        refine lt_of_le_of_ne (convexEnvelope_le u hx01) fun heq ↦ hx.1.not_ge (ht₁_max ?_)
        exact ⟨⟨le_trans ht₁_mem.1.1 hx.1.le, hx.2.le⟩, by
          change wExt x = valFun u x; rwa [hwExt_eq x hx01]⟩
    have hds₁ : deriv w s₁ = derivFun u s₁ :=
      (hasDerivAt_convexEnvelope_of_eq u hs₁_Ioo (by
        have hEq : wExt s₁ = valFun u s₁ := hs₁_mem.2
        rwa [hwExt_eq s₁ (Ioo_subset_Icc_self hs₁_Ioo)] at hEq)).deriv
    have hdt₁ : deriv w t₁ = derivFun u t₁ :=
      (hasDerivAt_convexEnvelope_of_eq u ht₁_Ioo (by
        have hEq : wExt t₁ = valFun u t₁ := ht₁_mem.2
        rwa [hwExt_eq t₁ (Ioo_subset_Icc_self ht₁_Ioo)] at hEq)).deriv
    have hint_01 : IntervalIntegrable (deriv2Lp u) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_deriv2Lp u)
    have hint_abs_01 : IntervalIntegrable (fun r ↦ |deriv2Lp u r|) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_deriv2Lp u).abs
    have hsub1 : uIcc s₁ t₁ ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hs₁_le_t₁, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hs₁_Ioo.1.le ht₁_Ioo.2.le
    have hsub2 : uIcc s t ⊆ uIcc (0 : ℝ) 1 := by
      rw [uIcc_of_le hst, uIcc_of_le zero_le_one]
      exact Icc_subset_Icc hs.1.le ht.2.le
    calc
      deriv w t - deriv w s = derivFun u t₁ - derivFun u s₁ := by rw [← hdt, hds, hds₁, hdt₁]
      _ = ∫ r in s₁..t₁, deriv2Lp u r :=
            (integral_deriv2Lp_eq_derivFun_sub u (Ioo_subset_Icc_self hs₁_Ioo)
              (Ioo_subset_Icc_self ht₁_Ioo)).symm
      _ ≤ ∫ r in s₁..t₁, |deriv2Lp u r| :=
            intervalIntegral.integral_mono_on hs₁_le_t₁ (hint_01.mono_set hsub1)
              (hint_abs_01.mono_set hsub1) fun r _ ↦ le_abs_self _
      _ ≤ ∫ r in s..t, |deriv2Lp u r| := by
            rw [intervalIntegral.integral_of_le hs₁_le_t₁, intervalIntegral.integral_of_le hst]
            exact setIntegral_mono_set
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).1 (hint_abs_01.mono_set hsub2))
              (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
              (Filter.Eventually.of_forall (Ioc_subset_Ioc hs₁_mem.1.1 ht₁_mem.1.2))
  · rw [not_nonempty_iff_eq_empty] at hS
    have hstrict : ∀ x ∈ Ioo s t, w x < valFun u x := fun x hx ↦ by
      have hx01 : x ∈ Icc (0 : ℝ) 1 := ⟨le_trans hs.1.le hx.1.le, le_trans hx.2.le ht.2.le⟩
      refine lt_of_le_of_ne (convexEnvelope_le u hx01) fun heq ↦ ?_
      have hxS : x ∈ S := ⟨Ioo_subset_Icc_self hx, by
        change wExt x = valFun u x; rwa [hwExt_eq x hx01]⟩
      rw [hS] at hxS; exact hxS
    rw [deriv_convexEnvelope_eq_of_strict_on_Ioo u hs ht hst_lt hstrict, sub_self]
    exact intervalIntegral.integral_nonneg hst fun _ _ ↦ abs_nonneg _

private lemma countable_isolated_points (K : Set ℝ) :
    {x ∈ K | ¬ ClusterPt x (𝓟 (K \ {x}))}.Countable := by
  let S := {x ∈ K | ¬ ClusterPt x (𝓟 (K \ {x}))}
  have hchoice : ∀ x ∈ S, ∃ p q : ℚ, (p : ℝ) < x ∧ x < (q : ℝ) ∧
      Ioo (p : ℝ) (q : ℝ) ∩ K ⊆ {x} := by
    intro x hx
    have hnot := hx.2
    rw [clusterPt_principal_iff] at hnot
    push Not at hnot
    obtain ⟨U, hU, hdisj⟩ := hnot
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨p, hpx1, hpx2⟩ := exists_rat_btwn (by linarith : x - r < x)
    obtain ⟨q, hqx1, hqx2⟩ := exists_rat_btwn (by linarith : x < x + r)
    refine ⟨p, q, hpx2, hqx1, fun y hy ↦ ?_⟩
    by_contra hyx
    have hyU : y ∈ U := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1.1], by linarith [hy.1.2]⟩)
    exact Set.notMem_empty y (hdisj ▸ ⟨hyU, hy.2, hyx⟩)
  choose p q hp hq hpq using hchoice
  have hf_inj : Function.Injective (fun x : S ↦ (p x.1 x.2, q x.1 x.2)) := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [Prod.mk.injEq] at hxy
    have hy_mem : y ∈ Ioo (p x hx : ℝ) (q x hx : ℝ) ∩ K :=
      ⟨⟨by rw [hxy.1]; exact hp y hy, by rw [hxy.2]; exact hq y hy⟩, hy.1⟩
    exact Subtype.ext (mem_singleton_iff.1 (hpq x hx hy_mem)).symm
  have : Countable S := hf_inj.countable
  exact Set.countable_coe_iff.1 this

private lemma exists_convexEnvelope_w22 {h : ℝ} {u : W22Unit} (hu : u ∈ admissibleSym h) :
    ∃ wU : W22Unit,
      wU ∈ admissibleSym h ∧
      (∀ x ∈ Icc (0 : ℝ) 1, valFun wU x = convexEnvelope (valFun u) x) ∧
      (∀ x ∈ Ioo (0 : ℝ) 1, valFun wU x = valFun u x → derivFun wU x = derivFun u x) ∧
      (∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
        0 ≤ deriv2Lp wU x ∧
        deriv2Lp wU x = if valFun wU x = valFun u x then deriv2Lp u x else 0) := by
  let w := convexEnvelope (valFun u)
  let M := ‖derivRep u‖
  have hmono_dw : MonotoneOn (deriv w) (Ioo (0 : ℝ) 1) :=
    ((convexOn_convexEnvelope u).subset Ioo_subset_Icc_self (convex_Ioo 0 1)).monotoneOn_deriv
      (fun x hx ↦ differentiableAt_convexEnvelope u hx)
  have hdw_bdd : ∀ x ∈ Ioo (0 : ℝ) 1, |deriv w x| ≤ M := fun x hx ↦ by
    refine le_of_tendsto (hasDerivAt_iff_tendsto_slope.1
      (differentiableAt_convexEnvelope u hx).hasDerivAt).abs ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y hne hy
    simp only [slope_def_field, abs_div]
    rw [div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hne))]
    exact abs_convexEnvelope_sub_le u (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy)
  have himg_ne : (deriv w '' Ioo (0 : ℝ) 1).Nonempty :=
    ⟨deriv w (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have himg_bddB : BddBelow (deriv w '' Ioo (0 : ℝ) 1) :=
    ⟨-M, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hdw_bdd x hx)).1⟩
  have himg_bddA : BddAbove (deriv w '' Ioo (0 : ℝ) 1) :=
    ⟨M, by rintro _ ⟨x, hx, rfl⟩; exact (abs_le.1 (hdw_bdd x hx)).2⟩
  let w' : ℝ → ℝ := fun x ↦
    if x ≤ 0 then sInf (deriv w '' Ioo (0 : ℝ) 1)
    else if 1 ≤ x then sSup (deriv w '' Ioo (0 : ℝ) 1)
    else deriv w x
  have hw'_Ioo : ∀ x ∈ Ioo (0 : ℝ) 1, w' x = deriv w x := fun x hx ↦ by
    simp only [w', not_le.2 hx.1, not_le.2 hx.2, ↓reduceIte]
  have hw'_tendsto_zero : Tendsto (deriv w) (𝓝[>] 0) (𝓝 (w' 0)) := by
    have hw'0 : w' 0 = sInf (deriv w '' Ioo (0 : ℝ) 1) := by simp [w']
    rw [hw'0, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt himg_ne (lt_add_of_pos_right _ hε)
    filter_upwards [Ioo_mem_nhdsGT hx₀.1] with x hx
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, lt_trans hx.2 hx₀.2⟩
    have h1 := csInf_le himg_bddB ⟨x, hx_Ioo, rfl⟩
    have h2 := hmono_dw hx_Ioo hx₀ hx.2.le
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  have hw'_tendsto_one : Tendsto (deriv w) (𝓝[<] 1) (𝓝 (w' 1)) := by
    have hw'1 : w' 1 = sSup (deriv w '' Ioo (0 : ℝ) 1) := by simp [w']
    rw [hw'1, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup himg_ne (sub_lt_self _ hε)
    filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
    have hx_Ioo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hx₀.1 hx.1, hx.2⟩
    have h1 := hmono_dw hx₀ hx_Ioo hx.1.le
    have h2 := le_csSup himg_bddA ⟨x, hx_Ioo, rfl⟩
    rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  let g : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, |deriv2Lp u r|
  have hint_abs : IntervalIntegrable (fun r ↦ |deriv2Lp u r|) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_deriv2Lp u).abs
  have hg_ac : AbsolutelyContinuousOnInterval g 0 1 :=
    hint_abs.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hg_ac.continuousOn
  have hg_sub : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      g t - g s = ∫ r in s..t, |deriv2Lp u r| := fun s hs t ht ↦ by
    have h1 : IntervalIntegrable (fun r ↦ |deriv2Lp u r|) volume 0 s := hint_abs.mono_set (by
      rw [uIcc_of_le hs.1, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_right hs.2)
    have h2 : IntervalIntegrable (fun r ↦ |deriv2Lp u r|) volume s t := hint_abs.mono_set (by
      rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs ht)
    dsimp only [g]; linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hw'_open : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t →
      0 ≤ w' t - w' s ∧ w' t - w' s ≤ g t - g s := fun s hs t ht hst ↦ by
    rw [hw'_Ioo s hs, hw'_Ioo t ht, hg_sub s (Ioo_subset_Icc_self hs) t (Ioo_subset_Icc_self ht)]
    exact deriv_convexEnvelope_sub_le_integral u hs ht hst
  have hg_t0 : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
    (hg_cont 0 (left_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
  have hg_t1 : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) :=
    (hg_cont 1 (right_mem_Icc.2 zero_le_one)).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
  have hw'_left0 : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ w' t - w' 0 ∧ w' t - w' 0 ≤ g t - g 0 := fun t ht ↦ by
    have h1 : Tendsto (fun s ↦ deriv w t - deriv w s) (𝓝[>] 0) (𝓝 (w' t - w' 0)) := by
      rw [hw'_Ioo t ht]; exact tendsto_const_nhds.sub hw'_tendsto_zero
    have h2 : Tendsto (fun s ↦ g t - g s) (𝓝[>] 0) (𝓝 (g t - g 0)) := tendsto_const_nhds.sub hg_t0
    have hev : ∀ᶠ s in 𝓝[>] 0, 0 ≤ deriv w t - deriv w s ∧ deriv w t - deriv w s ≤ g t - g s := by
      filter_upwards [Ioo_mem_nhdsGT ht.1] with s hs
      have hs01 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, lt_trans hs.2 ht.2⟩
      simpa only [hw'_Ioo s hs01, hw'_Ioo t ht] using hw'_open s hs01 t ht hs.2.le
    exact ⟨ge_of_tendsto h1 (hev.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto h1 h2 (hev.mono fun _ h ↦ h.2)⟩
  have hw'_right1 : ∀ s ∈ Ioo (0 : ℝ) 1, 0 ≤ w' 1 - w' s ∧ w' 1 - w' s ≤ g 1 - g s := fun s hs ↦ by
    have h1 : Tendsto (fun t ↦ deriv w t - deriv w s) (𝓝[<] 1) (𝓝 (w' 1 - w' s)) := by
      rw [hw'_Ioo s hs]; exact hw'_tendsto_one.sub tendsto_const_nhds
    have h2 : Tendsto (fun t ↦ g t - g s) (𝓝[<] 1) (𝓝 (g 1 - g s)) := hg_t1.sub tendsto_const_nhds
    have hev : ∀ᶠ t in 𝓝[<] 1, 0 ≤ deriv w t - deriv w s ∧ deriv w t - deriv w s ≤ g t - g s := by
      filter_upwards [Ioo_mem_nhdsLT hs.2] with t ht
      have ht01 : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hs.1 ht.1, ht.2⟩
      simpa only [hw'_Ioo s hs, hw'_Ioo t ht01] using hw'_open s hs t ht01 ht.1.le
    exact ⟨ge_of_tendsto h1 (hev.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto h1 h2 (hev.mono fun _ h ↦ h.2)⟩
  have hw'_01 : 0 ≤ w' 1 - w' 0 ∧ w' 1 - w' 0 ≤ g 1 - g 0 := by
    have h1 := hw'_tendsto_one.sub (tendsto_const_nhds (x := w' 0))
    have h2 := hg_t1.sub (tendsto_const_nhds (x := g 0))
    have hev : ∀ᶠ t in 𝓝[<] 1, 0 ≤ deriv w t - w' 0 ∧ deriv w t - w' 0 ≤ g t - g 0 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
      simpa only [hw'_Ioo t ht] using hw'_left0 t ht
    exact ⟨ge_of_tendsto h1 (hev.mono fun _ h ↦ h.1),
      le_of_tendsto_of_tendsto h1 h2 (hev.mono fun _ h ↦ h.2)⟩
  have hw'_est : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, s ≤ t →
      0 ≤ w' t - w' s ∧ w' t - w' s ≤ g t - g s := fun s hs t ht hst ↦ by
    rcases eq_or_lt_of_le hst with rfl | hst_lt
    · simp
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact hw'_01
      · exact hw'_left0 t ⟨hst_lt, ht1⟩
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · exact hw'_right1 s ⟨hs0, hst_lt⟩
      · exact hw'_open s ⟨hs0, lt_trans hst_lt ht1⟩ t ⟨lt_trans hs0 hst_lt, ht1⟩ hst_lt.le
  have hw'_ac : AbsolutelyContinuousOnInterval w' 0 1 := by
    rw [absolutelyContinuousOnInterval_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδ_g⟩ := (absolutelyContinuousOnInterval_iff g 0 1).1 hg_ac ε hε
    refine ⟨δ, hδ, fun E hE hl ↦ lt_of_le_of_lt (Finset.sum_le_sum fun i hi ↦ ?_) (hδ_g E hE hl)⟩
    have hmem := hE.1 i hi
    rw [uIcc_of_le zero_le_one] at hmem
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total (E.2 i).1 (E.2 i).2 with hle | hge
    · have h := hw'_est _ hmem.1 _ hmem.2 hle
      rw [abs_sub_comm (w' _), abs_sub_comm (g _), abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact h.2
    · have h := hw'_est _ hmem.2 _ hmem.1 hge
      rw [abs_of_nonneg h.1, abs_of_nonneg (h.1.trans h.2)]
      exact h.2
  have hw'_cont : ContinuousOn w' (Icc (0 : ℝ) 1) := by
    simpa only [uIcc_of_le zero_le_one] using hw'_ac.continuousOn
  have hw'_mono : MonotoneOn w' (Icc (0 : ℝ) 1) := fun s hs t ht hst ↦
    sub_nonneg.1 (hw'_est s hs t ht hst).1
  let K : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | w x = valFun u x}
  let K_iso : Set ℝ := {x ∈ K | ¬ ClusterPt x (𝓟 (K \ {x}))}
  have hdiff_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), DifferentiableAt ℝ w' x := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hw'_ac.ae_differentiableAt] with x hx hxI
    exact hx (by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxI)
  have hu_diff_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      HasDerivAt (derivFun u) (deriv2Lp u x) x := by
    have hint_u : IntervalIntegrable (deriv2Lp u) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2 (integrable_deriv2Lp u)
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hint_u.ae_hasDerivAt_integral] with x hx hxI
    have hx_u : x ∈ uIcc (0 : ℝ) 1 := by rw [uIcc_of_le zero_le_one]; exact Ioo_subset_Icc_self hxI
    refine ((hx hx_u 0 (by simp)).const_add (derivFun u 0)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with t ht
    linarith [integral_deriv2Lp_eq_derivFun_sub u (s := 0) (by simp) (Ioo_subset_Icc_self ht)]
  have hnot_iso_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), x ∉ K_iso := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    have h0 : ∀ᵐ x ∂volume, x ∉ K_iso := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using (countable_isolated_points K).measure_zero volume
    filter_upwards [h0] with x hx _; exact hx
  let w'' : ℝ → ℝ := fun x ↦ if w x = valFun u x then deriv2Lp u x else 0
  have hderiv_w'_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      0 ≤ deriv w' x ∧ deriv w' x = w'' x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hdiff_ae, hu_diff_ae, hnot_iso_ae]
      with x hx hx_diff hx_u hx_niso
    have hnonneg : 0 ≤ deriv w' x := by
      refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.1 hx_diff.hasDerivAt) ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with y h hy
      simp only [slope_def_field]
      rcases lt_or_gt_of_ne h with hlt | hgt
      · exact div_nonneg_of_nonpos (sub_nonpos.2 (hw'_mono (Ioo_subset_Icc_self hy)
          (Ioo_subset_Icc_self hx) hlt.le)) (sub_neg.2 hlt).le
      · exact div_nonneg (sub_nonneg.2 (hw'_mono (Ioo_subset_Icc_self hx)
          (Ioo_subset_Icc_self hy) hgt.le)) (sub_pos.2 hgt).le
    refine ⟨hnonneg, ?_⟩
    by_cases hwx : w x = valFun u x
    · simp only [w'', hwx, ↓reduceIte]
      have hclust : ClusterPt x (𝓟 (K \ {x})) := by by_contra hnc; exact hx_niso ⟨⟨hx, hwx⟩, hnc⟩
      have : (𝓝[K \ {x}] x).NeBot := hclust
      have hsub_ne : K \ {x} ⊆ {x}ᶜ := fun _ hy ↦ hy.2
      have ht1 := (hasDerivAt_iff_tendsto_slope.1 hx_diff.hasDerivAt).mono_left
        (nhdsWithin_mono x hsub_ne)
      have ht2 := (hasDerivAt_iff_tendsto_slope.1 hx_u).mono_left (nhdsWithin_mono x hsub_ne)
      have hwx' : w' x = derivFun u x := by
        rw [hw'_Ioo x hx, (hasDerivAt_convexEnvelope_of_eq u hx hwx).deriv]
      have hcongr : slope w' x =ᶠ[𝓝[K \ {x}] x] slope (derivFun u) x := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        have hwy' : w' y = derivFun u y := by
          rw [hw'_Ioo y hy.1.1, (hasDerivAt_convexEnvelope_of_eq u hy.1.1 hy.1.2).deriv]
        simp only [slope_def_field, hwx', hwy']
      exact tendsto_nhds_unique ht1 (ht2.congr' hcongr.symm)
    · simp only [w'', hwx, ↓reduceIte]
      have hlt : w x < valFun u x := (convexEnvelope_le u (Ioo_subset_Icc_self hx)).lt_of_ne hwx
      have hev : w' =ᶠ[𝓝 x] deriv w :=
        Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun t ht ↦ hw'_Ioo t ht
      exact ((hasDerivAt_deriv_convexEnvelope_of_lt u hx hlt).congr_of_eventuallyEq hev).deriv
  have hw''_meas : AEStronglyMeasurable w'' (volume.restrict (Ioo (0 : ℝ) 1)) := by
    let wExt : ℝ → ℝ := fun x ↦ w (projIcc 0 1 zero_le_one x)
    have hwExt_cont : Continuous wExt :=
      (continuousOn_convexEnvelope u).comp_continuous
        (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (projIcc 0 1 zero_le_one x).2
    have hind := (memLp_deriv2Lp u).aestronglyMeasurable.indicator
      (isClosed_eq hwExt_cont (continuous_valFun u)).measurableSet
    refine hind.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_eq : wExt x = w x := by simp [wExt, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
    by_cases hwx : w x = valFun u x
    · have : x ∈ {y : ℝ | wExt y = valFun u y} := by change wExt x = valFun u x; rwa [hx_eq]
      simp [w'', hwx, this]
    · have : x ∉ {y : ℝ | wExt y = valFun u y} := by change wExt x ≠ valFun u x; rwa [hx_eq]
      simp [w'', hwx, this]
  have hw''_memLp : MemLp w'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    (memLp_deriv2Lp u).norm.mono' hw''_meas (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [w'']; split_ifs <;> simp)
  have hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, w' t - w' s = ∫ r in s..t, w'' r := by
    intro s hs t ht
    have hmo : AbsolutelyContinuousOnInterval w' s t :=
      hw'_ac.mono (by rw [uIcc_of_le zero_le_one]; exact uIcc_subset_Icc hs ht)
    rw [← hmo.integral_deriv_eq_sub_of_finiteDimensional]
    refine intervalIntegral.integral_congr_ae ?_
    have hIoo := (ae_restrict_iff' measurableSet_Ioo).1 hderiv_w'_ae
    filter_upwards [hIoo, volume.ae_ne 0, volume.ae_ne 1] with r hr h0 h1 hr_mem
    have hrIcc := uIoc_subset_uIcc.trans (uIcc_subset_Icc hs ht) hr_mem
    exact (hr ⟨lt_of_le_of_ne hrIcc.1 h0.symm, lt_of_le_of_ne hrIcc.2 h1⟩).2
  have hhd_w : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' x) x := fun x hx ↦ by
    rw [hw'_Ioo x hx]; exact (differentiableAt_convexEnvelope u hx).hasDerivAt
  obtain ⟨wU, hwU_val, hwU_deriv, hwU_d2⟩ :=
    exists_w22_of_ftc_memLp (continuousOn_convexEnvelope u) hw'_cont hhd_w hw''_memLp hftc2
  have hwU_adm : wU ∈ admissibleSym h :=
    ⟨fun x hx ↦ by
      rw [hwU_val (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hwU_val x hx,
        convexEnvelope_symm hu.1 hx],
      by rw [hwU_val 0 (left_mem_Icc.2 zero_le_one), convexEnvelope_zero u, hu.2.1],
      by rw [hwU_val 1 (right_mem_Icc.2 zero_le_one), convexEnvelope_one u, hu.2.2]⟩
  refine ⟨wU, hwU_adm, hwU_val, fun x hx heq ↦ ?_, ?_⟩
  · rw [hwU_deriv x (Ioo_subset_Icc_self hx), hw'_Ioo x hx]
    rw [hwU_val x (Ioo_subset_Icc_self hx)] at heq
    exact (hasDerivAt_convexEnvelope_of_eq u hx heq).deriv
  · filter_upwards [ae_restrict_mem measurableSet_Ioo, hwU_d2, hderiv_w'_ae] with x hx hd2 hdw'
    refine ⟨by rw [hd2, ← hdw'.2]; exact hdw'.1, ?_⟩
    rw [hd2, hwU_val x (Ioo_subset_Icc_self hx)]

/-! ### Proposition 3.7: Convexity of minimizers -/

/-- **Proposition 3.7 (, `AltCaffarelliElastica.tex`, lines 700–725).**
Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ > 0`) satisfies `0 ≤ u''` a.e. on `(0, 1)`. -/
theorem isMinimizer_deriv2Lp_nonneg_ae {θ h : ℝ} (hθ : 0 < θ) {u : W22Unit}
    (hmin : IsMinimizer θ h u) :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ deriv2Lp u x := by
  obtain ⟨wU, hwU_adm, hwU_val, hwU_deriv_eq, hwU_d2⟩ := exists_convexEnvelope_w22 hmin.1
  have hpos_le : posMeasure wU ≤ posMeasure u := by
    rw [posMeasure_def, posMeasure_def]
    refine measureReal_mono (fun x hx ↦ ⟨hx.1, ?_⟩)
      (ne_top_of_le_ne_top (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤) (measure_mono (sep_subset _ _)))
    have hle : valFun wU x ≤ valFun u x := by
      rw [hwU_val x (Ioo_subset_Icc_self hx.1)]
      exact convexEnvelope_le u (Ioo_subset_Icc_self hx.1)
    exact lt_of_lt_of_le hx.2 hle
  let Eu : ℝ → ℝ := fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)
  let Ew : ℝ → ℝ := fun x ↦ deriv2Lp wU x ^ 2 / (1 + derivFun wU x ^ 2) ^ (5 / 2 : ℝ)
  have hdiff_ae : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      Eu x - Ew x = if valFun wU x = valFun u x then 0 else Eu x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hwU_d2] with x hx hd2
    by_cases hwx : valFun wU x = valFun u x
    · have hd1 : derivFun wU x = derivFun u x := hwU_deriv_eq x hx hwx
      have hd2' : deriv2Lp wU x = deriv2Lp u x := by simpa [hwx] using hd2.2
      simp [Eu, Ew, hwx, hd1, hd2']
    · have hd2' : deriv2Lp wU x = 0 := by simpa [hwx] using hd2.2
      simp [Eu, Ew, hwx, hd2']
  have hdiff_nonneg : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1), 0 ≤ Eu x - Ew x := by
    filter_upwards [hdiff_ae] with x hx
    rw [hx]; split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
  have hB_le : bendingEnergy u ≤ bendingEnergy wU := by
    have hmin_w := (isMinimizer_iff.1 hmin).2 wU hwU_adm
    rw [altCaffarelliEnergy_def, altCaffarelliEnergy_def] at hmin_w
    nlinarith [mul_le_mul_of_nonneg_left hpos_le hθ.le]
  have hint_diff : ∫ x in Ioo (0 : ℝ) 1, (Eu x - Ew x) = 0 := by
    rw [bendingEnergy_def, bendingEnergy_def] at hB_le
    have hsub := integral_sub (integrableOn_bendingEnergy_integrand u)
      (integrableOn_bendingEnergy_integrand wU)
    have hnn : 0 ≤ ∫ x in Ioo (0 : ℝ) 1, (Eu x - Ew x) := integral_nonneg_of_ae hdiff_nonneg
    dsimp only [Eu, Ew] at hnn ⊢
    linarith
  have hdiff_zero := (integral_eq_zero_iff_of_nonneg_ae hdiff_nonneg
    ((integrableOn_bendingEnergy_integrand u).sub
      (integrableOn_bendingEnergy_integrand wU))).1 hint_diff
  filter_upwards [hwU_d2, hdiff_ae, hdiff_zero] with x hd2 hdx hzero
  by_cases hwx : valFun wU x = valFun u x
  · have : deriv2Lp wU x = deriv2Lp u x := by simpa [hwx] using hd2.2
    rw [← this]; exact hd2.1
  · have hEu0 : Eu x = 0 := by
      have h1 : Eu x - Ew x = 0 := hzero
      simpa [hwx] using hdx.symm.trans h1
    have hden : (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity : 0 < 1 + derivFun u x ^ 2) _).ne'
    rw [sq_eq_zero_iff.1 ((div_eq_zero_iff.1 hEu0).resolve_right hden)]

/-- **Proposition 3.7 (, `AltCaffarelliElastica.tex`, lines 700–725).**
Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ > 0`) has nondecreasing first derivative
`derivFun u` on `[0, 1]`. -/
theorem isMinimizer_monotoneOn_derivFun {θ h : ℝ} (hθ : 0 < θ) {u : W22Unit}
    (hmin : IsMinimizer θ h u) :
    MonotoneOn (derivFun u) (Icc (0 : ℝ) 1) := by
  have hnn := (ae_restrict_iff' measurableSet_Ioo).1 (isMinimizer_deriv2Lp_nonneg_ae hθ hmin)
  intro s hs t ht hst
  have hftc := integral_deriv2Lp_eq_derivFun_sub u hs ht
  have hint_nn : 0 ≤ ∫ r in s..t, deriv2Lp u r := by
    rw [intervalIntegral.integral_of_le hst]
    refine setIntegral_nonneg_ae measurableSet_Ioc ?_
    filter_upwards [hnn, volume.ae_ne 1] with r hr h1 hrIoc
    exact hr ⟨lt_of_le_of_lt hs.1 hrIoc.1, lt_of_le_of_ne (le_trans hrIoc.2 ht.2) h1⟩
  linarith

/-- **Proposition 3.7 (, `AltCaffarelliElastica.tex`, lines 700–725).**
Every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ > 0`) is convex on `[0, 1]`. -/
theorem isMinimizer_convexOn {θ h : ℝ} (hθ : 0 < θ) {u : W22Unit}
    (hmin : IsMinimizer θ h u) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (valFun u) := by
  have hmono := isMinimizer_monotoneOn_derivFun hθ hmin
  refine MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) (continuous_valFun u).continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hasDerivAt_valFun u hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs t ht hst
    rw [deriv_valFun_of_mem_Ioo u hs, deriv_valFun_of_mem_Ioo u ht]
    exact hmono (Ioo_subset_Icc_self hs) (Ioo_subset_Icc_self ht) hst

/-! ### Proposition 3.8: Non-flatness on `{u = 0}` -/

private lemma exists_scaling_competitor {h x₁ lam : ℝ} {u : W22Unit}
    (hu : u ∈ admissibleSym h) (hx₁_pos : 0 < x₁) (hlam1 : 1 < lam)
    (hlam_half : lam * x₁ < 1 / 2)
    (hux₁ : valFun u x₁ = 0) (hdux₁ : derivFun u x₁ = 0) :
    ∃ v : W22Unit,
      v ∈ admissibleSym h ∧
      (∀ x ∈ Icc (0 : ℝ) (lam * x₁), valFun v x = h + lam * (valFun u (x / lam) - h)) ∧
      (∀ x ∈ Icc (lam * x₁) (1 - lam * x₁), valFun v x = (1 - lam) * h) ∧
      bendingEnergy v ≤ (1 / lam) * bendingEnergy u := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_ne : lam ≠ 0 := hlam_pos.ne'
  have hx₁_half : x₁ < 1 / 2 := by nlinarith
  have hx₁_Ioo : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨hx₁_pos, by linarith⟩
  have hLx_pos : 0 < lam * x₁ := mul_pos hlam_pos hx₁_pos
  have harg_Lx : lam * x₁ / lam = x₁ := mul_div_cancel_left₀ x₁ hlam_ne
  let d2 : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator (deriv2Lp u)
  let g : ℝ → ℝ := fun x ↦
    if x ≤ lam * x₁ then h + lam * (valFun u (x / lam) - h) else (1 - lam) * h
  let g' : ℝ → ℝ := fun x ↦ if x ≤ lam * x₁ then derivFun u (x / lam) else 0
  let g'' : ℝ → ℝ := fun x ↦ if x < lam * x₁ then (1 / lam) * d2 (x / lam) else 0
  let f : ℝ → ℝ := fun x ↦ g (min x (1 - x))
  let f' : ℝ → ℝ := fun x ↦ if x ≤ 1 / 2 then g' x else -g' (1 - x)
  let f'' : ℝ → ℝ := fun x ↦ g'' x + g'' (1 - x)
  have hg_cont : Continuous g := by
    refine (continuous_const.add (continuous_const.mul
      (((continuous_valFun u).comp (continuous_id.div_const lam)).sub continuous_const))).if_le
      continuous_const continuous_id continuous_const fun x hx ↦ ?_
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, Function.comp_apply, id_eq]
    rw [hx, harg_Lx, hux₁]; ring
  have hg'_cont : Continuous g' := by
    refine ((continuous_derivFun u).comp (continuous_id.div_const lam)).if_le
      continuous_const continuous_id continuous_const fun x hx ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    rw [hx, harg_Lx, hdux₁]
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) :=
    (hg_cont.comp (continuous_id.min (continuous_const.sub continuous_id))).continuousOn
  have hf'_cont : ContinuousOn f' (Icc (0 : ℝ) 1) := by
    have h1 : Continuous f' := hg'_cont.if_le
      ((hg'_cont.comp (continuous_const.sub continuous_id)).neg)
      continuous_id continuous_const fun x hx ↦ by
        have hnot : ¬ (1 / 2 : ℝ) ≤ lam * x₁ := not_le.2 hlam_half
        have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
        simp only [g', hx, h12, hnot, ↓reduceIte, neg_zero]
    exact h1.continuousOn
  have hg_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt g (g' x) x := by
    have hd_left : ∀ x : ℝ, x / lam ∈ Ioo (0 : ℝ) 1 →
        HasDerivAt (fun t : ℝ ↦ h + lam * (valFun u (t / lam) - h)) (derivFun u (x / lam)) x := by
      intro x hx
      have hd1 : HasDerivAt (fun t : ℝ ↦ valFun u (t / lam))
          (derivFun u (x / lam) * (1 / lam)) x := by
        change HasDerivAt (valFun u ∘ fun t : ℝ ↦ t / lam) _ x
        exact ((hasDerivAt_valFun u hx).comp x ((hasDerivAt_id x).div_const lam)).congr_deriv
          (by ring)
      exact (((hd1.sub_const h).const_mul lam).const_add h).congr_deriv (by field_simp [hlam_ne])
    intro x hx
    rcases lt_trichotomy x (lam * x₁) with hlt | rfl | hgt
    · have hx_div : x / lam ∈ Ioo (0 : ℝ) 1 :=
        ⟨div_pos hx.1 hlam_pos, by rw [div_lt_one hlam_pos]; linarith [hx.2]⟩
      have hev : g =ᶠ[𝓝 x] fun t ↦ h + lam * (valFun u (t / lam) - h) := by
        filter_upwards [Iio_mem_nhds hlt] with t (ht : t < lam * x₁)
        simp only [g, ht.le, ↓reduceIte]
      simpa only [g', hlt.le, ↓reduceIte] using (hd_left x hx_div).congr_of_eventuallyEq hev
    · have hg'Lx : g' (lam * x₁) = 0 := by simp [g', harg_Lx, hdux₁]
      rw [hg'Lx]
      have hL : HasDerivWithinAt g 0 (Iic (lam * x₁)) (lam * x₁) := by
        have hd := hd_left (lam * x₁) (by rwa [harg_Lx])
        rw [harg_Lx, hdux₁] at hd
        refine hd.hasDerivWithinAt.congr (fun t (ht : t ≤ lam * x₁) ↦ by
          simp only [g, ht, ↓reduceIte]) (by simp [g])
      have hR : HasDerivWithinAt g 0 (Ioi (lam * x₁)) (lam * x₁) := by
        have hev : g =ᶠ[𝓝[>] (lam * x₁)] fun _ ↦ (1 - lam) * h := by
          filter_upwards [self_mem_nhdsWithin] with t (ht : lam * x₁ < t)
          simp only [g, not_le.2 ht, ↓reduceIte]
        exact (hasDerivWithinAt_const _ _ _).congr_of_eventuallyEq hev (by
          simp only [g, le_rfl, ↓reduceIte, harg_Lx, hux₁]; ring)
      exact hasDerivWithinAt_univ.1 (by
        rw [← Iic_union_Ici]; exact hL.union (hasDerivWithinAt_Ioi_iff_Ici.1 hR))
    · have hev : g =ᶠ[𝓝 x] fun _ ↦ (1 - lam) * h := by
        filter_upwards [Ioi_mem_nhds hgt] with t (ht : lam * x₁ < t)
        simp only [g, not_le.2 ht, ↓reduceIte]
      simpa only [g', not_le.2 hgt, ↓reduceIte] using
        (hasDerivAt_const x ((1 - lam) * h)).congr_of_eventuallyEq hev
  have hderiv1 : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    rcases lt_trichotomy x (1 / 2 : ℝ) with hlt | rfl | hgt
    · have hev : f =ᶠ[𝓝 x] g := by
        filter_upwards [Iio_mem_nhds hlt] with t (ht : t < 1 / 2)
        simp only [f, min_eq_left (by linarith : t ≤ 1 - t)]
      simpa only [f', hlt.le, ↓reduceIte] using (hg_deriv x hx).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 (1 / 2 : ℝ)] fun _ ↦ (1 - lam) * h := by
        filter_upwards [Ioo_mem_nhds hlam_half (by linarith : (1 / 2 : ℝ) < 1 - lam * x₁)] with t ht
        have hgt_min : lam * x₁ < min t (1 - t) := lt_min ht.1 (by linarith [ht.2])
        simp only [f, g, not_le.2 hgt_min, ↓reduceIte]
      have hf'_half : f' (1 / 2) = 0 := by
        simp only [f', g', le_rfl, not_le.2 hlam_half, ↓reduceIte]
      rw [hf'_half]
      exact (hasDerivAt_const (1 / 2 : ℝ) ((1 - lam) * h)).congr_of_eventuallyEq hev
    · have hev : f =ᶠ[𝓝 x] fun t ↦ g (1 - t) := by
        filter_upwards [Ioi_mem_nhds hgt] with t (ht : 1 / 2 < t)
        simp only [f, min_eq_right (by linarith : 1 - t ≤ t)]
      have h1x : 1 - x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hd : HasDerivAt (fun t : ℝ ↦ g (1 - t)) (-g' (1 - x)) x := by
        change HasDerivAt (g ∘ fun t : ℝ ↦ 1 - t) _ x
        exact ((hg_deriv (1 - x) h1x).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv (by ring)
      simpa only [f', not_le.2 hgt, ↓reduceIte] using hd.congr_of_eventuallyEq hev
  have hd2_int : Integrable d2 volume :=
    (integrable_indicator_iff measurableSet_Ioo).2 (integrable_deriv2Lp u)
  have hd2_sq_int : Integrable (fun x ↦ d2 x ^ 2) volume := by
    refine ((integrable_indicator_iff measurableSet_Ioo).2 (integrable_deriv2Lp_sq u)).congr
      (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Ioo (0 : ℝ) 1 <;> simp [d2, hx]
  have hg''_int : Integrable g'' volume := by
    have h1 : Integrable (fun x ↦ (1 / lam) * d2 (x / lam)) volume := by
      simpa only [div_eq_inv_mul] using
        (hd2_int.comp_mul_left' (inv_ne_zero hlam_ne)).const_mul (1 / lam)
    refine (h1.indicator (measurableSet_Iio (a := lam * x₁))).congr
      (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x < lam * x₁ <;> simp [g'', hx])
  have hg''_sq_int : Integrable (fun x ↦ g'' x ^ 2) volume := by
    have h1 : Integrable (fun x ↦ ((1 / lam) * d2 (x / lam)) ^ 2) volume := by
      refine ((hd2_sq_int.comp_mul_left' (inv_ne_zero hlam_ne)).const_mul ((1 / lam) ^ 2)).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [div_eq_inv_mul]; ring)
    refine (h1.indicator (measurableSet_Iio (a := lam * x₁))).congr
      (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x < lam * x₁ <;> simp [g'', hx])
  have hf''_int : Integrable f'' volume := hg''_int.add (hg''_int.comp_sub_left 1)
  have hf''_memLp : MemLp f'' 2 (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine (memLp_two_iff_integrable_sq hf''_int.aestronglyMeasurable.restrict).2 ?_
    have hsq : Integrable (fun x ↦ g'' x ^ 2 + g'' (1 - x) ^ 2) volume :=
      hg''_sq_int.add (hg''_sq_int.comp_sub_left 1)
    refine (hsq.congr (Filter.Eventually.of_forall fun x ↦ ?_)).integrableOn
    dsimp only [f'', g'']
    by_cases h1 : x < lam * x₁
    · have h2 : ¬ (1 - x < lam * x₁) := by linarith
      simp [h1, h2]
    · simp [h1]
  have hg_ftc : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ), g' t - g' 0 = ∫ r in (0 : ℝ)..t, g'' r := by
    have hleft : ∀ t ∈ Icc (0 : ℝ) (lam * x₁),
        ∫ r in (0 : ℝ)..t, g'' r = derivFun u (t / lam) - derivFun u 0 := fun t ht ↦ by
      have hcongr : ∫ r in (0 : ℝ)..t, g'' r =
          ∫ r in (0 : ℝ)..t, (1 / lam) * deriv2Lp u (r / lam) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [volume.ae_ne (lam * x₁)] with r hLx hr_mem
        rw [uIoc_of_le ht.1] at hr_mem
        have hr_lt : r < lam * x₁ := lt_of_le_of_ne (le_trans hr_mem.2 ht.2) hLx
        have hr_div : r / lam ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hr_mem.1 hlam_pos, by rw [div_lt_one hlam_pos]; linarith⟩
        simp only [g'', hr_lt, ↓reduceIte, d2, indicator_of_mem hr_div]
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (deriv2Lp u) hlam_ne, zero_div, smul_eq_mul]
      have hdiv_mem : t / lam ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg ht.1 hlam_pos.le, by rw [div_le_one hlam_pos]; linarith [ht.2]⟩
      rw [integral_deriv2Lp_eq_derivFun_sub u (left_mem_Icc.2 zero_le_one) hdiv_mem]
      field_simp [hlam_ne]
    intro t ht
    have hg'0 : g' 0 = derivFun u 0 := by simp [g', hLx_pos.le]
    by_cases ht1 : t ≤ lam * x₁
    · simp only [g', ht1, ↓reduceIte, hg'0]; exact (hleft t ⟨ht.1, ht1⟩).symm
    · push Not at ht1
      have hzero_seg : ∫ r in (lam * x₁)..t, g'' r = 0 :=
        (intervalIntegral.integral_congr (g := fun _ ↦ 0) fun r hr ↦ by
          rw [uIcc_of_le ht1.le] at hr; simp [g'', not_lt.2 hr.1]).trans
          intervalIntegral.integral_zero
      rw [← intervalIntegral.integral_add_adjacent_intervals hg''_int.intervalIntegrable
        hg''_int.intervalIntegrable, hleft (lam * x₁) ⟨hLx_pos.le, le_rfl⟩, hzero_seg, add_zero,
        harg_Lx, hdux₁, hg'0]
      simp only [g', not_le.2 ht1, ↓reduceIte]
  have hftc_zero : ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' 0 = ∫ r in (0 : ℝ)..t, f'' r := by
    have hf'0 : f' 0 = g' 0 := by simp [f']
    have hleft_f : ∀ t ∈ Icc (0 : ℝ) (1 / 2 : ℝ), ∫ r in (0 : ℝ)..t, f'' r = g' t - g' 0 := by
      intro t ht
      have hcongr : ∫ r in (0 : ℝ)..t, f'' r = ∫ r in (0 : ℝ)..t, g'' r :=
        intervalIntegral.integral_congr fun r hr ↦ by
          rw [uIcc_of_le ht.1] at hr
          have hnot : ¬ (1 - r < lam * x₁) := by linarith [hr.2, ht.2]
          simp only [f'', g'', hnot, ↓reduceIte, add_zero]
      rw [hcongr, ← hg_ftc t ht]
    intro t ht
    by_cases ht1 : t ≤ 1 / 2
    · rw [hf'0, hleft_f t ⟨ht.1, ht1⟩]; simp only [f', ht1, ↓reduceIte]
    · push Not at ht1
      have hright_f : ∫ r in (1 / 2 : ℝ)..t, f'' r = -g' (1 - t) := by
        have hcongr : ∫ r in (1 / 2 : ℝ)..t, f'' r = ∫ r in (1 / 2 : ℝ)..t, g'' (1 - r) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le ht1.le] at hr
            have hnot : ¬ (r < lam * x₁) := by linarith [hr.1]
            simp only [f'', g'', hnot, ↓reduceIte, zero_add]
        rw [hcongr, integral_comp_sub_left g'' 1, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
        have h1t_mem : 1 - t ∈ Icc (0 : ℝ) (1 / 2 : ℝ) := ⟨by linarith [ht.2], by linarith⟩
        have hadd := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 - t)
          (c := 1 / 2) hg''_int.intervalIntegrable hg''_int.intervalIntegrable
        have h1 := hg_ftc (1 - t) h1t_mem
        have h2 := hg_ftc (1 / 2) ⟨by norm_num, le_rfl⟩
        have hg'_half : g' (1 / 2) = 0 := by simp only [g', not_le.2 hlam_half, ↓reduceIte]
        linarith
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := 1 / 2) (c := t)
        hf''_int.intervalIntegrable hf''_int.intervalIntegrable
      have hg'_half : g' (1 / 2) = 0 := by simp only [g', not_le.2 hlam_half, ↓reduceIte]
      rw [← hsplit, hleft_f (1 / 2) ⟨by norm_num, le_rfl⟩, hright_f, hf'0, hg'_half]
      simp only [f', not_le.2 ht1, ↓reduceIte]; ring
  have hftc2 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, f' t - f' s = ∫ r in s..t, f'' r := by
    intro s hs t ht
    linarith [hftc_zero s hs, hftc_zero t ht,
      intervalIntegral.integral_add_adjacent_intervals (a := 0) (b := s) (c := t)
        hf''_int.intervalIntegrable hf''_int.intervalIntegrable]
  obtain ⟨v, hv_val, hv_deriv, hv_d2⟩ :=
    exists_w22_of_ftc_memLp hf_cont hf'_cont hderiv1 hf''_memLp hftc2
  have hv_adm : v ∈ admissibleSym h :=
    ⟨fun x hx ↦ by
      rw [hv_val (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩, hv_val x hx]
      simp only [f, sub_sub_cancel, min_comm],
      by
        rw [hv_val 0 (left_mem_Icc.2 zero_le_one)]
        simp only [f, g, sub_zero, min_eq_left zero_le_one, zero_div, hLx_pos.le, ↓reduceIte,
          hu.2.1, sub_self, mul_zero, add_zero],
      by
        rw [hv_val 1 (right_mem_Icc.2 zero_le_one)]
        simp only [f, g, sub_self, min_eq_right zero_le_one, zero_div, hLx_pos.le, ↓reduceIte,
          hu.2.1, mul_zero, add_zero]⟩
  have hB_le : bendingEnergy v ≤ (1 / lam) * bendingEnergy u := by
    rw [hv_adm.1.bendingEnergy_eq_two_mul_half, hu.1.bendingEnergy_eq_two_mul_half]
    let Fv : ℝ → ℝ := fun x ↦ deriv2Lp v x ^ 2 / (1 + derivFun v x ^ 2) ^ (5 / 2 : ℝ)
    let Fu : ℝ → ℝ := fun x ↦ deriv2Lp u x ^ 2 / (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ)
    have hFv_int : IntervalIntegrable Fv volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrableOn_bendingEnergy_integrand v)
    have hFu_int : IntervalIntegrable Fu volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).2
        (integrableOn_bendingEnergy_integrand u)
    have hsplit : ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Fv x =
        (∫ x in (0 : ℝ)..(lam * x₁), Fv x) + ∫ x in (lam * x₁)..(1 / 2 : ℝ), Fv x :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hFv_int.mono_set (by
          rw [uIcc_of_le hLx_pos.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by linarith)))
        (hFv_int.mono_set (by
          rw [uIcc_of_le hlam_half.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc hLx_pos.le (by norm_num)))).symm
    have hpart2 : ∫ x in (lam * x₁)..(1 / 2 : ℝ), Fv x = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ 0) ?_).trans
        intervalIntegral.integral_zero
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_d2] with x hx hx_mem
      rw [uIoc_of_le hlam_half.le] at hx_mem
      have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans hLx_pos hx_mem.1, by linarith [hx_mem.2]⟩
      have hd2_0 : deriv2Lp v x = 0 := by
        rw [hx hxIoo]
        simp only [f'', g'', not_lt.2 hx_mem.1.le, (by linarith [hx_mem.2] : ¬ (1 - x < lam * x₁)),
          ↓reduceIte, add_zero]
      simp [Fv, hd2_0]
    have hpart1 : ∫ x in (0 : ℝ)..(lam * x₁), Fv x = (1 / lam) * ∫ y in (0 : ℝ)..x₁, Fu y := by
      have hcongr : ∫ x in (0 : ℝ)..(lam * x₁), Fv x =
          ∫ x in (0 : ℝ)..(lam * x₁), (1 / lam ^ 2) * Fu (x / lam) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' measurableSet_Ioo).1 hv_d2, volume.ae_ne (lam * x₁)]
          with x hx hne hx_mem
        rw [uIoc_of_le hLx_pos.le] at hx_mem
        have hx_lt : x < lam * x₁ := lt_of_le_of_ne hx_mem.2 hne
        have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx_mem.1, by linarith⟩
        have hx_div : x / lam ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hx_mem.1 hlam_pos, by rw [div_lt_one hlam_pos]; linarith⟩
        have hd1 : derivFun v x = derivFun u (x / lam) := by
          rw [hv_deriv x (Ioo_subset_Icc_self hxIoo)]
          simp only [f', g', (by linarith : x ≤ 1 / 2), hx_lt.le, ↓reduceIte]
        have hd2 : deriv2Lp v x = (1 / lam) * deriv2Lp u (x / lam) := by
          rw [hx hxIoo]
          simp only [f'', g'', hx_lt, (by linarith : ¬ (1 - x < lam * x₁)), ↓reduceIte, add_zero,
            d2, indicator_of_mem hx_div]
        dsimp only [Fv, Fu]; rw [hd1, hd2]; ring
      rw [hcongr, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div Fu hlam_ne, zero_div, harg_Lx, smul_eq_mul]
      field_simp [hlam_ne]
    have hmono_u : ∫ y in (0 : ℝ)..x₁, Fu y ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ), Fu y := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hFu_int.mono_set (by
          rw [uIcc_of_le hx₁_pos.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_right (by linarith)))
        (hFu_int.mono_set (by
          rw [uIcc_of_le hx₁_half.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc hx₁_pos.le (by norm_num)))
      have hnn : 0 ≤ ∫ y in x₁..(1 / 2 : ℝ), Fu y :=
        intervalIntegral.integral_nonneg hx₁_half.le fun y _ ↦
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      linarith
    change 2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Fv x ≤
      (1 / lam) * (2 * ∫ x in (0 : ℝ)..(1 / 2 : ℝ), Fu x)
    rw [hsplit, hpart2, add_zero, hpart1]
    nlinarith [show 0 ≤ 2 * (1 / lam) by positivity]
  refine ⟨v, hv_adm, fun x hx ↦ ?_, fun x hx ↦ ?_, hB_le⟩
  · rw [hv_val x ⟨hx.1, by linarith [hx.2]⟩]
    simp only [f, g, min_eq_left (by linarith [hx.2] : x ≤ 1 - x), hx.2, ↓reduceIte]
  · rw [hv_val x ⟨le_trans hLx_pos.le hx.1, by linarith [hx.2]⟩]
    rcases eq_or_lt_of_le (le_min hx.1 (by linarith [hx.2] : lam * x₁ ≤ 1 - x)) with heq | hlt
    · simp only [f, g, ← heq, le_rfl, ↓reduceIte, harg_Lx, hux₁]; ring
    · simp only [f, g, not_le.2 hlt, ↓reduceIte]

/-- **Proposition 3.8 (, `AltCaffarelliElastica.tex`, L733–803).**
For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), `derivFun u` does not vanish at any
zero of `valFun u` in `[0, 1]`. -/
theorem derivFun_ne_zero_of_valFun_eq_zero {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hux : valFun u x = 0) :
    derivFun u x ≠ 0 := by
  intro hdux
  have hu_adm : u ∈ admissibleSym h := hmin.1
  have hmono : MonotoneOn (derivFun u) (Icc (0 : ℝ) 1) := isMinimizer_monotoneOn_derivFun hθ hmin
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (valFun u) := isMinimizer_convexOn hθ hmin
  let S : Set ℝ := {y ∈ Icc (0 : ℝ) 1 | valFun u y = 0 ∧ derivFun u y = 0}
  have hS_compact : IsCompact S :=
    isCompact_Icc.inter_right
      ((isClosed_eq (continuous_valFun u) continuous_const).inter
        (isClosed_eq (continuous_derivFun u) continuous_const))
  obtain ⟨x₁, hx₁_mem, hx₁_min⟩ := hS_compact.exists_isLeast ⟨x, hx, hux, hdux⟩
  have hx₁_Icc : x₁ ∈ Icc (0 : ℝ) 1 := hx₁_mem.1
  have hux₁ : valFun u x₁ = 0 := hx₁_mem.2.1
  have hdux₁ : derivFun u x₁ = 0 := hx₁_mem.2.2
  have hx₁_pos : 0 < x₁ := lt_of_le_of_ne hx₁_Icc.1 fun h0 ↦ by
    rw [← h0, hu_adm.2.1] at hux₁; linarith
  have hx₁_lt1 : x₁ < 1 := lt_of_le_of_ne hx₁_Icc.2 fun h1 ↦ by
    rw [h1, hu_adm.2.2] at hux₁; linarith
  have hS_sym : ∀ y ∈ S, 1 - y ∈ S := fun y hy ↦
    ⟨⟨by linarith [hy.1.2], by linarith [hy.1.1]⟩,
      by rw [hu_adm.1 y hy.1, hy.2.1],
      by rw [hu_adm.1.derivFun_one_sub hy.1, hy.2.2, neg_zero]⟩
  have hx₁_le_half : x₁ ≤ 1 / 2 := by linarith [hx₁_min (hS_sym x₁ hx₁_mem)]
  have hu_nonneg : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ valFun u y := fun y hy ↦ by
    rcases le_total x₁ y with hle | hge
    · have hint : 0 ≤ ∫ r in x₁..y, derivFun u r :=
        intervalIntegral.integral_nonneg hle fun r hr ↦ by
          rw [← hdux₁]; exact hmono hx₁_Icc ⟨le_trans hx₁_Icc.1 hr.1, le_trans hr.2 hy.2⟩ hr.1
      linarith [integral_derivFun_eq_sub u hx₁_Icc hy]
    · have hint : ∫ r in y..x₁, derivFun u r ≤ 0 := by
        rw [← intervalIntegral.integral_zero (a := y) (b := x₁)]
        exact intervalIntegral.integral_mono_on hge
          ((continuous_derivFun u).intervalIntegrable y x₁)
          (continuous_const.intervalIntegrable y x₁) fun r hr ↦ by
            rw [← hdux₁]; exact hmono ⟨le_trans hy.1 hr.1, le_trans hr.2 hx₁_Icc.2⟩ hx₁_Icc hr.2
      linarith [integral_derivFun_eq_sub u hy hx₁_Icc]
  have hzero_eq_S : ∀ y ∈ Icc (0 : ℝ) 1, valFun u y = 0 → y ∈ S := fun y hy huy ↦ by
    have hy0 : 0 < y := lt_of_le_of_ne hy.1 fun h0 ↦ by rw [← h0, hu_adm.2.1] at huy; linarith
    have hy1 : y < 1 := lt_of_le_of_ne hy.2 fun h1 ↦ by rw [h1, hu_adm.2.2] at huy; linarith
    have hloc : IsLocalMin (valFun u) y := by
      filter_upwards [Icc_mem_nhds hy0 hy1] with t ht
      rw [huy]; exact hu_nonneg t ht
    exact ⟨hy, huy, hloc.hasDerivAt_eq_zero (hasDerivAt_valFun u ⟨hy0, hy1⟩)⟩
  -- Claim 1: `{u = 0} = [x₁, 1 - x₁]` and `posMeasure u = 2 * x₁`.
  have hzero_iff : ∀ y ∈ Icc (0 : ℝ) 1, valFun u y = 0 ↔ y ∈ Icc x₁ (1 - x₁) := fun y hy ↦ by
    constructor
    · intro huy
      have hyS := hzero_eq_S y hy huy
      exact ⟨hx₁_min hyS, by linarith [hx₁_min (hS_sym y hyS)]⟩
    · intro hyI
      have hle0 : valFun u y ≤ 0 := by
        rcases eq_or_lt_of_le (show x₁ ≤ 1 - x₁ by linarith) with heq | hlt
        · rw [le_antisymm (by linarith [hyI.2]) hyI.1, hux₁]
        · let t : ℝ := (1 - x₁ - y) / (1 - x₁ - x₁)
          have hden : 0 < 1 - x₁ - x₁ := by linarith
          have ht0 : 0 ≤ t := div_nonneg (by linarith [hyI.2]) hden.le
          have ht1 : 0 ≤ 1 - t := by
            dsimp [t]; rw [sub_nonneg, div_le_one hden]; linarith [hyI.1]
          have hcomb : t • x₁ + (1 - t) • (1 - x₁) = y := by
            simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
          have hc := hconv.2 hx₁_Icc
            (show 1 - x₁ ∈ Icc (0 : ℝ) 1 from ⟨by linarith [hx₁_Icc.2], by linarith [hx₁_Icc.1]⟩)
            ht0 ht1 (add_sub_cancel t 1)
          rw [hcomb, smul_eq_mul, smul_eq_mul, hux₁, hu_adm.1 x₁ hx₁_Icc, hux₁] at hc
          linarith
      exact le_antisymm hle0 (hu_nonneg y hy)
  have hpos_set : {y ∈ Ioo (0 : ℝ) 1 | 0 < valFun u y} = Ioo 0 x₁ ∪ Ioo (1 - x₁) 1 := by
    ext y
    simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    constructor
    · rintro ⟨⟨hy0, hy1⟩, hpos⟩
      have hnot : y ∉ Icc x₁ (1 - x₁) := fun hm ↦ hpos.ne' ((hzero_iff y ⟨hy0.le, hy1.le⟩).2 hm)
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      exact hnot.imp (fun h1 ↦ ⟨hy0, h1⟩) (fun h2 ↦ ⟨h2, hy1⟩)
    · rintro (⟨hy0, hy1⟩ | ⟨hy0, hy1⟩)
      · have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨hy0.le, by linarith⟩
        exact ⟨⟨hy0, by linarith⟩, lt_of_le_of_ne (hu_nonneg y hyIcc) fun heq ↦
          hy1.not_ge ((hzero_iff y hyIcc).1 heq.symm).1⟩
      · have hyIcc : y ∈ Icc (0 : ℝ) 1 := ⟨by linarith, hy1.le⟩
        exact ⟨⟨by linarith, hy1⟩, lt_of_le_of_ne (hu_nonneg y hyIcc) fun heq ↦
          hy0.not_ge ((hzero_iff y hyIcc).1 heq.symm).2⟩
  have hunion_meas : volume.real (Ioo 0 x₁ ∪ Ioo (1 - x₁) 1) = 2 * x₁ := by
    rw [measureReal_union
      (Set.disjoint_left.2 fun y hy1 hy2 ↦ by linarith [hy1.2, hy2.1]) measurableSet_Ioo
      (by simp) (by simp)]
    simp only [measureReal_def, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal hx₁_pos.le,
      show 1 - (1 - x₁) = x₁ by ring]
    ring
  have hpos_meas : posMeasure u = 2 * x₁ := by rw [posMeasure_def, hpos_set, hunion_meas]
  -- Claim 2: `x₁ < 1 / 2`.
  have hx₁_lt_half : x₁ < 1 / 2 := by
    refine lt_of_le_of_ne hx₁_le_half fun hhalf ↦ ?_
    have hE_le : altCaffarelliEnergy θ u ≤ θ := by
      have := (isMinimizer_iff.1 hmin).2 (constW22 h) (constW22_mem_admissibleSym h)
      rwa [altCaffarelliEnergy_constW22_of_pos θ hh] at this
    rw [altCaffarelliEnergy_def, hpos_meas, hhalf] at hE_le
    have hB0 : bendingEnergy u = 0 := le_antisymm (by linarith) (bendingEnergy_nonneg u)
    rw [eq_constW22_of_bendingEnergy_eq_zero hu_adm hB0, valFun_constW22] at hux₁
    linarith
  -- Claim 3: Choose `λ > 1` close to `1` so that `u_λ ≤ 0` on `[x₁, 1 - x₁]`.
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.1 ((continuous_derivFun u).continuousAt (x := x₁)) h hh
  let ε : ℝ := min ((1 / 2 - x₁) / (2 * x₁)) (δ / (2 * x₁))
  have hε : 0 < ε := lt_min (div_pos (by linarith) (by linarith)) (div_pos hδ (by linarith))
  let lam : ℝ := 1 + ε
  have hlam1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_half : lam * x₁ < 1 / 2 := by
    have h2 : ε * x₁ ≤ (1 / 2 - x₁) / 2 := by
      calc
        ε * x₁ ≤ ((1 / 2 - x₁) / (2 * x₁)) * x₁ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hx₁_pos.le
        _ = (1 / 2 - x₁) / 2 := by field_simp [hx₁_pos.ne']
    dsimp [lam]; linarith
  have hderiv_small : ∀ z ∈ Icc (x₁ / lam) x₁, |derivFun u z| ≤ h := fun z hz ↦ by
    have hdist : dist z x₁ < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hz.2)]
      have h2 : x₁ - x₁ / lam = x₁ * ε / lam := by dsimp [lam]; field_simp [hlam_pos.ne']; ring
      have h3 : x₁ * ε / lam < x₁ * ε := div_lt_self (mul_pos hx₁_pos hε) hlam1
      have h4 : x₁ * ε ≤ δ / 2 := by
        calc
          x₁ * ε ≤ x₁ * (δ / (2 * x₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hx₁_pos.le
          _ = δ / 2 := by field_simp [hx₁_pos.ne']
      linarith [hz.1]
    have h := hball hdist
    rw [Real.dist_eq, hdux₁, sub_zero] at h
    exact h.le
  obtain ⟨v, hv_adm, hv_left, hv_mid, hv_B⟩ :=
    exists_scaling_competitor hu_adm hx₁_pos hlam1 hlam_half hux₁ hdux₁
  have hv_nonpos_half : ∀ y ∈ Icc x₁ (1 / 2 : ℝ), valFun v y ≤ 0 := fun y hy ↦ by
    by_cases hyL : y ≤ lam * x₁
    · rw [hv_left y ⟨le_trans hx₁_pos.le hy.1, hyL⟩]
      have hy_div_mem : y / lam ∈ Icc (x₁ / lam) x₁ :=
        ⟨div_le_div_of_nonneg_right hy.1 hlam_pos.le, (div_le_iff₀ hlam_pos).2 (by linarith)⟩
      have hy_div_01 : y / lam ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (le_trans hx₁_pos.le hy.1) hlam_pos.le, le_trans hy_div_mem.2 hx₁_Icc.2⟩
      have hftc := integral_derivFun_eq_sub u hy_div_01 hx₁_Icc
      have hint_bnd : |∫ r in (y / lam)..x₁, derivFun u r| ≤ h * (x₁ - y / lam) := by
        have hconst : ∀ r ∈ uIoc (y / lam) x₁, ‖derivFun u r‖ ≤ h := fun r hr ↦ by
          rw [uIoc_of_le hy_div_mem.2] at hr
          rw [Real.norm_eq_abs]
          exact hderiv_small r ⟨le_trans hy_div_mem.1 hr.1.le, hr.2⟩
        simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hy_div_mem.2)] using
          intervalIntegral.norm_integral_le_of_norm_le_const hconst
      have hu_y : valFun u (y / lam) ≤ h * (x₁ - y / lam) := by
        rw [hux₁, zero_sub] at hftc; linarith [(abs_le.1 hint_bnd).1]
      have hlam_u : lam * valFun u (y / lam) ≤ h * (lam * x₁ - y) := by
        calc
          lam * valFun u (y / lam) ≤ lam * (h * (x₁ - y / lam)) :=
            mul_le_mul_of_nonneg_left hu_y hlam_pos.le
          _ = h * (lam * x₁ - y) := by field_simp [hlam_pos.ne']
      have hstep : h * (lam * x₁ - y) ≤ h * (lam - 1) :=
        mul_le_mul_of_nonneg_left (by nlinarith [hy.1]) hh.le
      linarith
    · push Not at hyL
      rw [hv_mid y ⟨hyL.le, by linarith [hy.2]⟩]; nlinarith
  have hv_nonpos : ∀ y ∈ Icc x₁ (1 - x₁), valFun v y ≤ 0 := fun y hy ↦ by
    rcases le_total y (1 / 2 : ℝ) with hle | hge
    · exact hv_nonpos_half y ⟨hy.1, hle⟩
    · rw [← hv_adm.1 y ⟨le_trans hx₁_pos.le hy.1, by linarith [hy.2]⟩]
      exact hv_nonpos_half (1 - y) ⟨by linarith [hy.2], by linarith⟩
  have hv_pos_le : posMeasure v ≤ posMeasure u := by
    rw [posMeasure_def, hpos_meas, ← hunion_meas]
    refine measureReal_mono ?_ (measure_union_ne_top (by simp) (by simp))
    rintro y ⟨⟨hy0, hy1⟩, hpos⟩
    have hnot : y ∉ Icc x₁ (1 - x₁) := fun hm ↦ hpos.not_ge (hv_nonpos y hm)
    rw [mem_Icc, not_and_or, not_le, not_le] at hnot
    exact hnot.imp (fun h1 ↦ ⟨hy0, h1⟩) (fun h2 ↦ ⟨h2, hy1⟩)
  have hmin_v := (isMinimizer_iff.1 hmin).2 v hv_adm
  rw [altCaffarelliEnergy_def, altCaffarelliEnergy_def] at hmin_v
  have hB_le : bendingEnergy u ≤ (1 / lam) * bendingEnergy u := by
    nlinarith [mul_le_mul_of_nonneg_left hv_pos_le hθ.le]
  have hinv_lt : 1 / lam < 1 := (div_lt_one hlam_pos).2 hlam1
  have hB0 : bendingEnergy u = 0 := by nlinarith [bendingEnergy_nonneg u]
  rw [eq_constW22_of_bendingEnergy_eq_zero hu_adm hB0, valFun_constW22] at hux₁
  linarith

/-! ### Proposition 3.9: Zero set dichotomy -/

/-- **Proposition 3.9 (, `AltCaffarelliElastica.tex`, lines 811–824).**
For every minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`), either
`{x ∈ (0, 1) | valFun u x = 0} = ∅`, or there exists `a ∈ (0, 1 / 2)` such that
`{x ∈ (0, 1) | valFun u x = 0} = {a, 1 - a}`, with `valFun u > 0` on `(0, a) ∪ (1 - a, 1)` and
`valFun u < 0` on `(a, 1 - a)`. -/
theorem zero_set_dichotomy {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h) {u : W22Unit}
    (hmin : IsMinimizer θ h u) :
    {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = ∅ ∨
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2),
      {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a} ∧
      (∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1, 0 < valFun u x) ∧
      (∀ x ∈ Ioo a (1 - a), valFun u x < 0) := by
  let Z : Set ℝ := {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}
  by_cases hZ : Z = ∅
  · exact Or.inl hZ
  right
  have hu_adm : u ∈ admissibleSym h := hmin.1
  have hconv : ConvexOn ℝ (Icc (0 : ℝ) 1) (valFun u) := isMinimizer_convexOn hθ hmin
  have hZ_eq_Icc : Z = {x ∈ Icc (0 : ℝ) 1 | valFun u x = 0} := by
    ext x
    constructor
    · exact fun hx ↦ ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
    · rintro ⟨hxIcc, hx0⟩
      refine ⟨⟨lt_of_le_of_ne hxIcc.1 fun h0 ↦ ?_, lt_of_le_of_ne hxIcc.2 fun h1 ↦ ?_⟩, hx0⟩
      · rw [← h0, hu_adm.2.1] at hx0; linarith
      · rw [h1, hu_adm.2.2] at hx0; linarith
  have hZ_compact : IsCompact Z := by
    rw [hZ_eq_Icc]
    exact isCompact_Icc.inter_right (isClosed_eq (continuous_valFun u) continuous_const)
  obtain ⟨a, haZ, ha_min⟩ := hZ_compact.exists_isLeast (nonempty_iff_ne_empty.2 hZ)
  have ha_Ioo : a ∈ Ioo (0 : ℝ) 1 := haZ.1
  have hua : valFun u a = 0 := haZ.2
  have h1a_Z : 1 - a ∈ Z :=
    ⟨⟨by linarith [ha_Ioo.2], by linarith [ha_Ioo.1]⟩,
      by rw [hu_adm.1 a (Ioo_subset_Icc_self ha_Ioo), hua]⟩
  have ha_lt_half : a < 1 / 2 := by
    refine lt_of_le_of_ne (by linarith [ha_min h1a_Z]) fun hhalf ↦ ?_
    have hne := derivFun_ne_zero_of_valFun_eq_zero hθ hh hmin (Ioo_subset_Icc_self ha_Ioo) hua
    rw [hhalf] at hne
    exact hne hu_adm.1.derivFun_half
  have hpos_left : ∀ x ∈ Ico (0 : ℝ) a, 0 < valFun u x := fun x hx ↦ by
    by_contra hle; push Not at hle
    obtain ⟨y, hyIcc, huy⟩ := intermediate_value_Icc' hx.1 (continuous_valFun u).continuousOn
      ⟨hle, by rw [hu_adm.2.1]; exact hh.le⟩
    have hyZ : y ∈ Z := by
      rw [hZ_eq_Icc]
      exact ⟨⟨hyIcc.1, le_trans hyIcc.2 (le_trans hx.2.le ha_Ioo.2.le)⟩, huy⟩
    exact hx.2.not_ge (le_trans (ha_min hyZ) hyIcc.2)
  have hpos_outer : ∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1, 0 < valFun u x := by
    rintro x (hx | hx)
    · exact hpos_left x ⟨hx.1.le, hx.2⟩
    · rw [← hu_adm.1 x ⟨by linarith [hx.1, ha_Ioo.2], hx.2.le⟩]
      exact hpos_left (1 - x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hda_neg : derivFun u a < 0 := by
    have hne := derivFun_ne_zero_of_valFun_eq_zero hθ hh hmin (Ioo_subset_Icc_self ha_Ioo) hua
    refine lt_of_le_of_ne (le_of_not_gt fun hpos ↦ ?_) hne
    have hslope : Tendsto (slope (valFun u) a) (𝓝[<] a) (𝓝 (derivFun u a)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_valFun u ha_Ioo)).mono_left
        (nhdsWithin_mono a fun y (hy : y < a) ↦ hy.ne)
    obtain ⟨y, hy_slope, hyIoo⟩ := ((tendsto_order.1 hslope).1 0 hpos |>.and
      (Ioo_mem_nhdsLT ha_Ioo.1)).exists
    simp only [slope_def_field, hua, sub_zero] at hy_slope
    have := div_neg_of_pos_of_neg (hpos_left y ⟨hyIoo.1.le, hyIoo.2⟩) (sub_neg.2 hyIoo.2)
    linarith
  have hneg_mid : ∀ x ∈ Ioo a (1 - a), valFun u x < 0 := fun x hx ↦ by
    have hslope : Tendsto (slope (valFun u) a) (𝓝[>] a) (𝓝 (derivFun u a)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_valFun u ha_Ioo)).mono_left
        (nhdsWithin_mono a fun y (hy : a < y) ↦ hy.ne')
    obtain ⟨x₀, hx₀_slope, hx₀_Ioo⟩ := ((tendsto_order.1 hslope).2 0 hda_neg |>.and
      (Ioo_mem_nhdsGT hx.1)).exists
    simp only [slope_def_field, hua, sub_zero] at hx₀_slope
    have hx₀_neg : valFun u x₀ < 0 :=
      ((div_neg_iff.1 hx₀_slope).resolve_left fun h ↦ (sub_pos.2 hx₀_Ioo.1).not_gt h.2).1
    have hx₀_Icc : x₀ ∈ Icc (0 : ℝ) 1 :=
      ⟨le_trans ha_Ioo.1.le hx₀_Ioo.1.le,
        le_trans hx₀_Ioo.2.le (le_trans hx.2.le (by linarith [ha_Ioo.1]))⟩
    let t : ℝ := (1 - a - x) / (1 - a - x₀)
    have hden : 0 < 1 - a - x₀ := by linarith [hx₀_Ioo.2, hx.2]
    have ht_pos : 0 < t := div_pos (sub_pos.2 hx.2) hden
    have ht1 : 0 ≤ 1 - t := by
      dsimp [t]; rw [sub_nonneg, div_le_one hden]; linarith [hx₀_Ioo.2]
    have hcomb : t • x₀ + (1 - t) • (1 - a) = x := by
      simp only [smul_eq_mul, t]; field_simp [hden.ne']; ring
    have hc := hconv.2 hx₀_Icc (Ioo_subset_Icc_self h1a_Z.1) ht_pos.le ht1 (add_sub_cancel t 1)
    rw [hcomb, smul_eq_mul, smul_eq_mul, h1a_Z.2, mul_zero, add_zero] at hc
    exact lt_of_le_of_lt hc (mul_neg_of_pos_of_neg ht_pos hx₀_neg)
  refine ⟨a, ⟨ha_Ioo.1, ha_lt_half⟩, ?_, hpos_outer, hneg_mid⟩
  ext x
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hxZ
    by_contra hne; push Not at hne
    rcases lt_or_gt_of_ne hne.1 with hlt | hgt
    · exact (hpos_outer x (Or.inl ⟨hxZ.1.1, hlt⟩)).ne' hxZ.2
    · rcases lt_or_gt_of_ne hne.2 with hlt2 | hgt2
      · exact (hneg_mid x ⟨hgt, hlt2⟩).ne hxZ.2
      · exact (hpos_outer x (Or.inr ⟨hgt2, hxZ.1.2⟩)).ne' hxZ.2
  · rintro (rfl | rfl)
    · exact haZ
    · exact h1a_Z

/-- Every non-constant minimizer `u ≠ constW22 h` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) vanishes at
some interior point of `(0, 1)`. -/
theorem zero_set_nonempty_of_ne_constW22 {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (hne : u ≠ constW22 h) :
    ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}).Nonempty := by
  by_contra hemp
  rw [not_nonempty_iff_eq_empty] at hemp
  have hu_adm : u ∈ admissibleSym h := hmin.1
  have hpos_all : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < valFun u x := fun x hx ↦ by
    by_contra hle; push Not at hle
    obtain ⟨y, hyIcc, huy⟩ := intermediate_value_Icc' hx.1.le (continuous_valFun u).continuousOn
      ⟨hle, by rw [hu_adm.2.1]; exact hh.le⟩
    have hy0 : 0 < y := lt_of_le_of_ne hyIcc.1 fun h0 ↦ by rw [← h0, hu_adm.2.1] at huy; linarith
    have hy_mem : y ∈ {t ∈ Ioo (0 : ℝ) 1 | valFun u t = 0} :=
      ⟨⟨hy0, lt_of_le_of_lt hyIcc.2 hx.2⟩, huy⟩
    rw [hemp] at hy_mem; exact hy_mem
  have hpos_meas : posMeasure u = 1 := by
    rw [posMeasure_def]
    have hset : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) 1 := by
      ext x; exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, hpos_all x hx⟩⟩
    rw [hset, measureReal_def, Real.volume_Ioo]; norm_num
  have hE_le : altCaffarelliEnergy θ u ≤ θ := by
    rw [((isMinimizer_iff_eq_infEnergy hθ.le).1 hmin).2]
    exact (infEnergy_le_min_theta_c0Sq hθ hh).trans (min_le_left _ _)
  rw [altCaffarelliEnergy_def, hpos_meas, mul_one] at hE_le
  have hB0 : bendingEnergy u = 0 := le_antisymm (by linarith) (bendingEnergy_nonneg u)
  exact hne (eq_constW22_of_bendingEnergy_eq_zero hu_adm hB0)

end Papers.arxiv_2610_34447
