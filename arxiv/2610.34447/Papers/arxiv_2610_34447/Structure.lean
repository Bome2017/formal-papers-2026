module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marius Müller, "An Alt-Caffarelli problem for elastic graphs", arXiv:2610.34447,
https://arxiv.org/abs/2610.34447. Original paper copyright (c) 2026 Marius Müller, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2610_34447.Auxiliary
public import Papers.arxiv_2610_34447.Defs
public import Papers.arxiv_2610_34447.RadonMeasure
public import Papers.arxiv_2610_34447.Regularity

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_34447.Convexity
import Papers.arxiv_2610_34447.InnerVariation
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv

/-!
# Structure Theorem and Shape-Parameter Formulas (`arXiv:2610.34447`, §§1 & 3.2)

This module formalizes the remaining Section 3.2 results and the structure theorem (Theorem 3)
of Marius Müller, *An Alt-Caffarelli problem for elastic graphs* (`arXiv:2610.34447`), proved
entirely under standard Lean axioms:

* `shape_param_formulas`, `shape_param_unique`, `exists_shape_param_of_two_zeros`: explicit shape
  representation on `[a, 1 - a]` in terms of the unique shape parameter `c ∈ (0, c₀)`, constancy
  `v_u ≡ c / (1 - 2 a)` on `[a, 1 - a]`, and free-boundary formulas for `u'(a)`, `v_u(a)`, and
  `u''(a)`.
* `explicit_radonMeasure_and_elastica_const`: exact Dirac-pair formula for the Radon measure `μ`
  and exact piecewise elastica constants `±θ / (2 G⁻¹(c / 2))` and `0`.
* `deriv_deriv2Cont_jump_at_a`, `not_exists_w41_of_two_zeros`: explicit nonzero jump of `u'''` at
  `a` and optimality of `W^{3,∞}` regularity (`u ∉ W^{4,1}(0, 1)`).
* `deriv2Cont_pos_of_zero_set_nonempty`, `strictConvexOn_of_zero_set_nonempty`: strict positivity
  of `u''` on `(0, 1)` and strict convexity of sign-changing minimizers.
* `theorem_structure_of_minimizers`: full structure theorem for non-constant minimizers.
* `satisfies_left_ivp_of_two_zeros`: third-order initial value problem on `[0, a]`.
* `vuCont_sq_eq_on_left`, `derivFun_zero_eq`: first-integral identity for `v_u²` on `[0, a]` and
  boundary slope formula for `u'(0)`.

## Source correspondence

* `AltCaffarelliElastica.tex`, §§1 & 3.2:
  * Theorem 3 (, lines 290–292 & 933–948): `theorem_structure_of_minimizers`.
  * Proposition 3.11 (, , lines 858–874) &
    Remark 3.12 (, lines 876–878):
    `exists_shape_param_of_two_zeros`, `shape_param_formulas`, `shape_param_unique`.
  * Corollary 3.13 (, , lines 880–908):
    `explicit_radonMeasure_and_elastica_const`.
  * Remark 3.14 (, lines 910–912):
    `deriv_deriv2Cont_jump_at_a`, `not_exists_w41_of_two_zeros`.
  * Corollary 3.15 (, lines 916–931):
    `deriv2Cont_pos_of_zero_set_nonempty`, `strictConvexOn_of_zero_set_nonempty`.
  * Remark 3.16 (, , lines 950–958):
    `satisfies_left_ivp_of_two_zeros`.
  * Proposition 3.17 (, lines 967–1011):
    `vuCont_sq_eq_on_left`, `derivFun_zero_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped ContDiff ENNReal Interval NNReal Topology

namespace Papers.arxiv_2610_34447

/-! ### Auxiliary private lemmas -/

private lemma weight_pos' (u : W22Unit) (x : ℝ) :
    0 < (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) :=
  Real.rpow_pos_of_pos (by positivity) _

private lemma deriv2Cont_eq_vuCont_mul (u : W22Unit) (x : ℝ) :
    deriv2Cont u x = vuCont u x * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) := by
  rw [vuCont_def, ← deriv2Cont_def, div_mul_cancel₀ _ (weight_pos' u x).ne']

private lemma hasDerivWithinAt_valFun_Icc (u : W22Unit) {p q x : ℝ}
    (hp : 0 ≤ p) (hq : q ≤ 1) (hx : x ∈ Icc p q) :
    HasDerivWithinAt (valFun u) (derivFun u x) (Icc p q) x := by
  have hftc : ∀ y ∈ Icc p q, valFun u y = valFun u p + ∫ r in p..y, derivFun u r := fun y hy ↦ by
    have hsub := integral_derivFun_eq_sub u
      ⟨hp, (hx.1.trans hx.2).trans hq⟩ ⟨hp.trans hy.1, hy.2.trans hq⟩
    linarith
  have hd := (intervalIntegral.integral_hasDerivAt_right
    ((continuous_derivFun u).intervalIntegrable p x)
    ((continuous_derivFun u).stronglyMeasurableAtFilter volume (𝓝 x))
    (continuous_derivFun u).continuousAt).const_add (valFun u p)
  exact hd.hasDerivWithinAt.congr hftc (hftc x hx)

private lemma eq_of_zero_set_eq_pair {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    (∀ x ∈ Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1, 0 < valFun u x) ∧
    (∀ x ∈ Ioo a (1 - a), valFun u x < 0) ∧
    valFun u a = 0 ∧ valFun u (1 - a) = 0 := by
  have haZ : a ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ]; simp
  have h1aZ : 1 - a ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ]; simp
  rcases zero_set_dichotomy hθ hh hmin with hemp | ⟨a', ha', hZ', hpos, hneg⟩
  · rw [hemp] at haZ; exact False.elim haZ
  · have hmem : a' ∈ ({a, 1 - a} : Set ℝ) := by
      have : a' ∈ {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} := by rw [hZ']; simp
      rwa [hZ] at this
    have ha_eq : a' = a := by
      rcases hmem with rfl | h
      · rfl
      · rw [mem_singleton_iff] at h; linarith [ha.2, ha'.2]
    subst ha_eq
    exact ⟨hpos, hneg, haZ.2, h1aZ.2⟩

private lemma deriv2Cont_nonneg_of_isMinimizer {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ deriv2Cont u x := by
  have hmono := isMinimizer_monotoneOn_derivFun hθ hmin
  have hcont := continuousOn_deriv2Cont_of_isMinimizer hθ hh hmin
  have hIoo : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ deriv2Cont u y := fun y hy ↦ by
    have hd : HasDerivAt (derivFun u) (deriv2Cont u y) y :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin y (Ioo_subset_Icc_self hy)).hasDerivAt
        (Icc_mem_nhds hy.1 hy.2)
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono y (show Ioi y ⊆ {y}ᶜ from fun _ hz ↦ ne_of_gt hz))
    refine ge_of_tendsto hsl ?_
    filter_upwards [Ioo_mem_nhdsGT hy.2] with z hz
    rw [slope_def_field]
    exact div_nonneg (sub_nonneg.2 (hmono (Ioo_subset_Icc_self hy)
      ⟨hy.1.le.trans hz.1.le, hz.2.le⟩ hz.1.le)) (sub_pos.2 hz.1).le
  by_cases hxI : x ∈ Ioo (0 : ℝ) 1
  · exact hIoo x hxI
  · have hcl : x ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]; exact hx
    have ht := (hcont x hx).mono_left (nhdsWithin_mono x Ioo_subset_Icc_self)
    have : (𝓝[Ioo (0 : ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall hIoo)

private lemma is_const_of_hasDerivWithinAt_zero {f : ℝ → ℝ} {p q : ℝ}
    (hf : ∀ x ∈ Icc p q, HasDerivWithinAt f 0 (Icc p q) x) {x y : ℝ}
    (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) : f x = f y := by
  have hconst : ∀ z ∈ Icc p q, f z = f p := fun z hz ↦ by
    have hcont : ContinuousOn f (Icc p z) := fun t ht ↦
      (hf t ⟨ht.1, ht.2.trans hz.2⟩).continuousWithinAt.mono (Icc_subset_Icc_right hz.2)
    have hd : ∀ t ∈ Ioo p z, HasDerivAt f 0 t := fun t ht ↦
      (hf t ⟨ht.1.le, ht.2.le.trans hz.2⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hz.2))
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 hcont hd
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  rw [hconst x hx, hconst y hy]

private lemma hasDerivAt_rescaled_auxUc {a c x : ℝ} (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0) (hx : x ∈ Icc a (1 - a)) :
    HasDerivAt (fun t ↦ -(1 - 2 * a) * auxUc c ((t - a) / (1 - 2 * a)))
      (-auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a)))) x := by
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  have ht_mem : (x - a) / (1 - 2 * a) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.2 hx.1) hlen.le, (div_le_one hlen).2 (by linarith [hx.2])⟩
  have hmem := half_sub_mul_mem_Ioo hc.1 hc.2 ht_mem
  have hd_aff : HasDerivAt (fun t : ℝ ↦ (t - a) / (1 - 2 * a)) (1 / (1 - 2 * a)) x := by
    simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const (1 - 2 * a)
  have hd_comp := (hasDerivAt_auxUc hc.1.ne' hmem).comp x hd_aff
  refine (hd_comp.const_mul (-(1 - 2 * a))).congr_deriv ?_
  field_simp [hlen.ne']

private lemma hasDerivAt_integral_weight' (u : W22Unit) (C x : ℝ) :
    HasDerivAt (fun s ↦ C * ∫ t in (0 : ℝ)..s, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ))
      (C * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x := by
  have hw_cont : Continuous (fun t : ℝ ↦ (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) :=
    (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + derivFun u _ ^ 2).ne'
  exact (intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 x)
    (hw_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hw_cont.continuousAt).const_mul C

/-! ### Shape parameter and explicit representation on `[a, 1 - a]` -/

/-- Any shape parameter `c ∈ (0, c₀)` representing a two-zero minimizer `u` on `(a, 1 - a)` via
`u(x) = -(1 - 2 a) u_c((x - a) / (1 - 2 a))` determines the representation on `[a, 1 - a]`,
constancy `v_u ≡ c / (1 - 2 a)` on `[a, 1 - a]`, and the boundary values of `u'`, `v_u`, `u''`
at `a`. -/
theorem shape_param_formulas {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    (∀ x ∈ Icc a (1 - a), valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) ∧
    (∀ x ∈ Icc a (1 - a), vuCont u x = c / (1 - 2 * a)) ∧
    derivFun u a = -auxGInv (c / 2) ∧
    vuCont u a = c / (1 - 2 * a) ∧
    deriv2Cont u a = (1 + auxGInv (c / 2) ^ 2) ^ (5 / 4 : ℝ) * (c / (1 - 2 * a)) := by
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  have halta : a < 1 - a := by linarith [ha.2]
  let w : ℝ → ℝ := fun t ↦ -(1 - 2 * a) * auxUc c ((t - a) / (1 - 2 * a))
  have hw_cont : ContinuousOn w (Icc a (1 - a)) := by
    refine continuousOn_const.mul ((contDiffOn_auxUc (n := 0) hc.1 hc.2).continuousOn.comp
      ((continuousOn_id.sub continuousOn_const).div_const (1 - 2 * a)) fun x hx ↦ ?_)
    exact ⟨div_nonneg (sub_nonneg.2 hx.1) hlen.le, (div_le_one hlen).2 (by linarith [hx.2])⟩
  have hIcc_eq : ∀ x ∈ Icc a (1 - a), valFun u x = w x :=
    Set.EqOn.of_subset_closure huc (continuous_valFun u).continuousOn hw_cont
      Ioo_subset_Icc_self (by rw [closure_Ioo halta.ne])
  have hdu_Ioo : ∀ x ∈ Ioo a (1 - a),
      derivFun u x = -auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a))) := fun x hx ↦ by
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans (by linarith [ha.1])⟩
    have hev : valFun u =ᶠ[𝓝 x] w := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using huc y hy
    have hd1 := hasDerivAt_valFun u hx01
    have hd2 := (hasDerivAt_rescaled_auxUc ha hc (Ioo_subset_Icc_self hx)).congr_of_eventuallyEq hev
    exact hd1.unique hd2
  have hdu_cont : ContinuousOn (fun x ↦ -auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a))))
      (Icc a (1 - a)) := by
    refine (continuousOn_auxGInv.comp ?_ fun x hx ↦ ?_).neg
    · exact (continuousOn_const.sub (continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).div_const (1 - 2 * a))))
    · exact half_sub_mul_mem_Ioo hc.1 hc.2
        ⟨div_nonneg (sub_nonneg.2 hx.1) hlen.le, (div_le_one hlen).2 (by linarith [hx.2])⟩
  have hdu_Icc : ∀ x ∈ Icc a (1 - a),
      derivFun u x = -auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a))) :=
    Set.EqOn.of_subset_closure hdu_Ioo (continuous_derivFun u).continuousOn hdu_cont
      Ioo_subset_Icc_self (by rw [closure_Ioo halta.ne])
  have hdu_a : derivFun u a = -auxGInv (c / 2) := by
    have h := hdu_Icc a (left_mem_Icc.2 halta.le)
    simpa using h
  have hvu_Ioo : ∀ x ∈ Ioo a (1 - a), vuCont u x = c / (1 - 2 * a) := fun x hx ↦ by
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans (by linarith [ha.1])⟩
    have hmem : c / 2 - c * ((x - a) / (1 - 2 * a)) ∈ Ioo (-c0 / 2) (c0 / 2) :=
      half_sub_mul_mem_Ioo hc.1 hc.2
        ⟨div_nonneg (sub_nonneg.2 hx.1.le) hlen.le, (div_le_one hlen).2 (by linarith [hx.2])⟩
    have hd_arg : HasDerivAt (fun t ↦ c / 2 - c * ((t - a) / (1 - 2 * a)))
        (-(c / (1 - 2 * a))) x := by
      have h1 : HasDerivAt (fun t ↦ (t - a) / (1 - 2 * a)) (1 / (1 - 2 * a)) x := by
        simpa [one_div] using ((hasDerivAt_id x).sub_const a).div_const (1 - 2 * a)
      refine ((h1.const_mul c).const_sub (c / 2)).congr_deriv ?_
      ring
    have hd_rhs : HasDerivAt (fun t ↦ -auxGInv (c / 2 - c * ((t - a) / (1 - 2 * a))))
        ((1 + auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a))) ^ 2) ^ (5 / 4 : ℝ) *
          (c / (1 - 2 * a))) x := by
      have hcomp := ((hasDerivAt_auxGInv hmem).comp x hd_arg).neg
      refine hcomp.congr_deriv ?_
      ring
    have hev : derivFun u =ᶠ[𝓝 x] fun t ↦ -auxGInv (c / 2 - c * ((t - a) / (1 - 2 * a))) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy using hdu_Ioo y hy
    have hd_u : HasDerivAt (derivFun u) (deriv2Cont u x) x :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x (Ioo_subset_Icc_self hx01)).hasDerivAt
        (Icc_mem_nhds hx01.1 hx01.2)
    have hd2_eq : deriv2Cont u x =
        (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (c / (1 - 2 * a)) := by
      have hu := hd_u.unique (hd_rhs.congr_of_eventuallyEq hev)
      rw [hdu_Ioo x hx, neg_sq]; exact hu
    rw [vuCont_def, ← deriv2Cont_def, hd2_eq, mul_div_cancel_left₀ _ (weight_pos' u x).ne']
  have hvu_Icc : ∀ x ∈ Icc a (1 - a), vuCont u x = c / (1 - 2 * a) :=
    Set.EqOn.of_subset_closure hvu_Ioo
      ((continuousOn_vuCont_of_isMinimizer hθ hh hmin).mono
        (Icc_subset_Icc ha.1.le (by linarith [ha.1])))
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo halta.ne])
  have hvu_a : vuCont u a = c / (1 - 2 * a) := hvu_Icc a (left_mem_Icc.2 halta.le)
  have hd2_a : deriv2Cont u a = (1 + auxGInv (c / 2) ^ 2) ^ (5 / 4 : ℝ) * (c / (1 - 2 * a)) := by
    rw [deriv2Cont_eq_vuCont_mul, hvu_a, hdu_a, neg_sq]; ring
  exact ⟨hIcc_eq, hvu_Icc, hdu_a, hvu_a, hd2_a⟩

/-- Uniqueness of the shape parameter `c ∈ (0, c₀)`: any `c` satisfying the rescaled `u_c`
representation on `(a, 1 - a)` equals `(1 - 2 a) v_u(a)`. -/
theorem shape_param_unique {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    c = (1 - 2 * a) * vuCont u a := by
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  have hvu_a := (shape_param_formulas hθ hh hmin ha hc huc).2.2.2.1
  rw [hvu_a, mul_div_cancel₀ _ hlen.ne']

/-- Existence of a unique shape parameter `c ∈ (0, c₀)` such that a two-zero minimizer `u` agrees
on `[a, 1 - a]` with `-(1 - 2 a) u_c((x - a) / (1 - 2 a))`, has constant `v_u ≡ c / (1 - 2 a)` on
`[a, 1 - a]`, and satisfies `u'(a) = -G⁻¹(c / 2)`, `v_u(a) = c / (1 - 2 a)`, and
`u''(a) = (1 + G⁻¹(c / 2)²)^(5/4) * c / (1 - 2 a)`. -/
theorem exists_shape_param_of_two_zeros {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ∃ c ∈ Ioo (0 : ℝ) c0,
      (∀ x ∈ Icc a (1 - a), valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) ∧
      (∀ x ∈ Icc a (1 - a), vuCont u x = c / (1 - 2 * a)) ∧
      derivFun u a = -auxGInv (c / 2) ∧
      vuCont u a = c / (1 - 2 * a) ∧
      deriv2Cont u a = (1 + auxGInv (c / 2) ^ 2) ^ (5 / 4 : ℝ) * (c / (1 - 2 * a)) := by
  have hlen : 0 < 1 - 2 * a := by linarith [ha.2]
  have halta : a < 1 - a := by linarith [ha.2]
  have hIcc_sub : Icc a (1 - a) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha.1.le (by linarith [ha.1])
  obtain ⟨_, _, _, hvu_mid, _, _, _, _, _⟩ := exists_const_elastica_piecewise hθ hh hmin ha hZ
  let ctilde : ℝ := vuCont u a
  have hctilde_nn : 0 ≤ ctilde := by
    have hd2_nn := deriv2Cont_nonneg_of_isMinimizer hθ hh hmin ⟨ha.1.le, by linarith [ha.2]⟩
    rw [show ctilde = vuCont u a from rfl, vuCont_def, ← deriv2Cont_def]
    exact div_nonneg hd2_nn (weight_pos' u a).le
  have hG_deriv : ∀ x ∈ Icc a (1 - a),
      HasDerivWithinAt (fun t ↦ auxG (derivFun u t) - ctilde * t) 0 (Icc a (1 - a)) x := by
    intro x hx
    have hd_du : HasDerivWithinAt (derivFun u) (deriv2Cont u x) (Icc a (1 - a)) x :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x (hIcc_sub hx)).mono hIcc_sub
    have hd_comp : HasDerivWithinAt (fun t ↦ auxG (derivFun u t))
        ((1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ)) * deriv2Cont u x) (Icc a (1 - a)) x :=
      (hasDerivAt_auxG (derivFun u x)).comp_hasDerivWithinAt x hd_du
    have hd_sub := hd_comp.sub ((hasDerivWithinAt_id x (Icc a (1 - a))).const_mul ctilde)
    refine hd_sub.congr_deriv ?_
    have hinv : (1 + derivFun u x ^ 2) ^ (-(5 / 4 : ℝ)) * deriv2Cont u x = ctilde := by
      rw [deriv2Cont_eq_vuCont_mul, hvu_mid x hx,
        show vuCont u a = ctilde from rfl, mul_comm ctilde, ← mul_assoc,
        ← Real.rpow_add (by positivity : (0 : ℝ) < 1 + derivFun u x ^ 2)]
      norm_num
    linarith
  have hG_const : ∀ x ∈ Icc a (1 - a),
      auxG (derivFun u x) - ctilde * x = auxG (derivFun u (1 / 2)) - ctilde * (1 / 2) := fun x hx ↦
    is_const_of_hasDerivWithinAt_zero hG_deriv hx ⟨ha.2.le, by linarith [ha.2]⟩
  have hG_eq : ∀ x ∈ Icc a (1 - a), auxG (derivFun u x) = ctilde * (x - 1 / 2) := fun x hx ↦ by
    have h := hG_const x hx
    rw [hmin.1.1.derivFun_half, auxG_zero] at h
    linarith
  let c : ℝ := (1 - 2 * a) * ctilde
  have hGa : auxG (derivFun u a) = -(c / 2) := by
    have h := hG_eq a (left_mem_Icc.2 halta.le)
    dsimp only [c]; linarith
  have hc_lt : c < c0 := by
    have habs := abs_auxG_lt_half_c0 (derivFun u a)
    rw [hGa, abs_neg, abs_of_nonneg (by positivity : 0 ≤ c / 2)] at habs
    linarith
  have hc_pos : 0 < c := by
    refine lt_of_le_of_ne (mul_nonneg hlen.le hctilde_nn) fun h0 ↦ ?_
    have hGa0 : auxG (derivFun u a) = 0 := by rw [hGa, ← h0]; norm_num
    have hdua0 : derivFun u a = 0 := by
      rw [← auxGInv_auxG (derivFun u a), hGa0, auxGInv_zero]
    have hua0 : valFun u a = 0 := (eq_of_zero_set_eq_pair hθ hh hmin ha hZ).2.2.1
    exact derivFun_ne_zero_of_valFun_eq_zero hθ hh hmin ⟨ha.1.le, by linarith [ha.2]⟩ hua0 hdua0
  have hc_mem : c ∈ Ioo (0 : ℝ) c0 := ⟨hc_pos, hc_lt⟩
  have hdu_eq : ∀ x ∈ Icc a (1 - a),
      derivFun u x = -auxGInv (c / 2 - c * ((x - a) / (1 - 2 * a))) := fun x hx ↦ by
    have harg : ctilde * (x - 1 / 2) = -(c / 2 - c * ((x - a) / (1 - 2 * a))) := by
      dsimp only [c]; field_simp [hlen.ne']; ring
    rw [← auxGInv_auxG (derivFun u x), hG_eq x hx, harg, auxGInv_neg]
  have hdiff_zero : ∀ x ∈ Icc a (1 - a),
      HasDerivWithinAt (fun t ↦ valFun u t - (-(1 - 2 * a) * auxUc c ((t - a) / (1 - 2 * a))))
        0 (Icc a (1 - a)) x := fun x hx ↦ by
    have hd1 := hasDerivWithinAt_valFun_Icc u ha.1.le (by linarith [ha.1]) hx
    have hd2 := (hasDerivAt_rescaled_auxUc ha hc_mem hx).hasDerivWithinAt (s := Icc a (1 - a))
    convert hd1.sub hd2 using 1
    rw [hdu_eq x hx, sub_self]
  have huc_Icc : ∀ x ∈ Icc a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a)) := fun x hx ↦ by
    have hconst := is_const_of_hasDerivWithinAt_zero hdiff_zero hx (left_mem_Icc.2 halta.le)
    have hua0 : valFun u a = 0 := (eq_of_zero_set_eq_pair hθ hh hmin ha hZ).2.2.1
    simp only [sub_self, zero_div, auxUc_zero, mul_zero, hua0] at hconst
    linarith
  exact ⟨c, hc_mem, shape_param_formulas hθ hh hmin ha hc_mem fun x hx ↦
    huc_Icc x (Ioo_subset_Icc_self hx)⟩

/-! ### Explicit Radon measure and piecewise elastica ODE constants -/

private lemma elastica_const_eq_of_shape_param {θ h a c C₁ : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a)))
    (hC1_nn : 0 ≤ C₁)
    (hDB : ∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
      bendingDeriv u φ = -2 * C₁ * (valFun φ a + valFun φ (1 - a))) :
    C₁ = θ / (2 * auxGInv (c / 2)) := by
  have hdu_a : derivFun u a = -auxGInv (c / 2) :=
    (shape_param_formulas hθ hh hmin ha hc huc).2.2.1
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  obtain ⟨hpos_outer, hneg_mid, hua0, hu1a0⟩ := eq_of_zero_set_eq_pair hθ hh hmin ha hZ
  let μ₀ : Measure ℝ := ENNReal.ofReal (2 * C₁) • (Measure.dirac a + Measure.dirac (1 - a))
  obtain ⟨hfin, _, hsupp, hint⟩ := dirac_pair_spec (a := a) (c := 2 * C₁) (by linarith)
  let ε : ℝ := min (a / 2) ((1 - 2 * a) / 2)
  have hε_pos : 0 < ε := lt_min (half_pos ha.1) (by linarith [ha.2])
  obtain ⟨χ, hχ_smooth, _, _, hχ_a, hχ_far, _, hχ_0, hχ_1, hχ_1a⟩ :=
    exists_local_bump_at_a ha hε_pos le_rfl
  have hχ_tsupp : tsupport χ ⊆ Metric.closedBall a (ε / 2) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq]
    by_contra hgt; push Not at hgt
    exact hx (hχ_far x hgt).eq_of_nhds
  have hχ_supp_Ioo : tsupport χ ⊆ Ioo (0 : ℝ) 1 := hχ_tsupp.trans fun x hx ↦ by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hx
    have h1 : ε ≤ a / 2 := min_le_left _ _
    have h2 : ε ≤ (1 - 2 * a) / 2 := min_le_right _ _
    exact ⟨by linarith [ha.1], by linarith [ha.2]⟩
  have hiv := integral_derivFun_mul_radonMeasure_eq hθ hh hmin hfin (hZ ▸ hsupp)
    (fun φ h0 h1 ↦ by rw [hDB φ h0 h1, hZ, hint]; ring) hχ_smooth hχ_supp_Ioo
  have hχa : χ a = 1 := hχ_a.eq_of_nhds
  have hχ1a : χ (1 - a) = 0 := hχ_1a.eq_of_nhds
  have hχ0 : χ 0 = 0 := hχ_0.eq_of_nhds
  have hχ1 : χ 1 = 0 := hχ_1.eq_of_nhds
  have hlhs : ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, derivFun u x * χ x ∂μ₀ =
      2 * C₁ * derivFun u a := by
    rw [hZ, hint, hχa, hχ1a]; ring
  have hpos_set : {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x} = Ioo (0 : ℝ) a ∪ Ioo (1 - a) 1 := by
    ext x; simp only [mem_ofPred_eq, mem_union, mem_Ioo]
    refine ⟨fun ⟨hxI, hp⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_trichotomy x a with h1 | rfl | h1
      · exact Or.inl ⟨hxI.1, h1⟩
      · linarith
      · rcases lt_trichotomy x (1 - a) with h2 | rfl | h2
        · linarith [hneg_mid x ⟨h1, h2⟩]
        · linarith
        · exact Or.inr ⟨h2, hxI.2⟩
    · rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨⟨h0, by linarith [ha.2]⟩, hpos_outer x (Or.inl ⟨h0, h1⟩)⟩
      · exact ⟨⟨by linarith [ha.2], h1⟩, hpos_outer x (Or.inr ⟨h0, h1⟩)⟩
  have hdχ_cont : Continuous (deriv χ) := hχ_smooth.continuous_deriv (by simp)
  have hftc : ∀ {p q : ℝ}, p ≤ q → ∫ x in Ioo p q, deriv χ x = χ q - χ p := fun hpq ↦ by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hχ_smooth.differentiable (by simp) x).hasDerivAt)
      (hdχ_cont.intervalIntegrable _ _)
  have hrhs : ∫ x in {x ∈ Ioo (0 : ℝ) 1 | 0 < valFun u x}, deriv χ x = 1 := by
    rw [hpos_set, setIntegral_union
      (Set.disjoint_left.2 fun _ hy1 hy2 ↦ by linarith [hy1.2, hy2.1, ha.2])
      measurableSet_Ioo (hdχ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      (hdχ_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      hftc ha.1.le, hftc (by linarith [ha.1]), hχa, hχ0, hχ1, hχ1a]
    ring
  rw [hlhs, hrhs, mul_one, hdu_a] at hiv
  have hC1_mul : C₁ * (2 * auxGInv (c / 2)) = θ := by linarith
  exact eq_div_of_mul_eq (by positivity) hC1_mul

/-- Explicit characterization of the unique Radon measure `μ` and the piecewise elastica ODE
constants for a two-zero minimizer in terms of its shape parameter `c ∈ (0, c₀)`. -/
theorem explicit_radonMeasure_and_elastica_const {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    (∀ μ : Measure ℝ, IsFiniteMeasure μ →
      μ ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}ᶜ) = 0 →
      (∀ φ : W22Unit, valFun φ 0 = 0 → valFun φ 1 = 0 →
        bendingDeriv u φ = - ∫ x in {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}, valFun φ x ∂μ) →
      μ = ENNReal.ofReal (θ / auxGInv (c / 2)) • (Measure.dirac a + Measure.dirac (1 - a))) ∧
    (∀ x ∈ Ioo (0 : ℝ) a,
      deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = θ / (2 * auxGInv (c / 2))) ∧
    (∀ x ∈ Ioo a (1 - a),
      deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) = 0) ∧
    (∀ x ∈ Ioo (1 - a) 1,
      deriv (vuCont u) x / (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) =
        -(θ / (2 * auxGInv (c / 2)))) := by
  obtain ⟨C₁, hC1_nn, _, _, _, hodeL, hodeM, hodeR, hDB⟩ :=
    exists_const_elastica_piecewise hθ hh hmin ha hZ
  have hC1 : C₁ = θ / (2 * auxGInv (c / 2)) :=
    elastica_const_eq_of_shape_param hθ hh hmin ha hZ hc huc hC1_nn hDB
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  have h2C1 : 2 * C₁ = θ / auxGInv (c / 2) := by rw [hC1]; field_simp [hGinv_pos.ne']
  subst hC1
  refine ⟨fun μ hfin hsupp heq ↦ ?_, hodeL, hodeM, hodeR⟩
  obtain ⟨hfin₀, _, hsupp₀, hint₀⟩ :=
    dirac_pair_spec (a := a) (c := θ / auxGInv (c / 2)) (div_nonneg hθ.le hGinv_pos.le)
  exact radonMeasure_unique hθ hh hmin hfin hfin₀ hsupp (hZ ▸ hsupp₀) heq
    fun φ h0 h1 ↦ by rw [hDB φ h0 h1, hZ, hint₀, ← h2C1]; ring

/-! ### Jump discontinuity of `u'''` at `a` and non-membership in `W^{4,1}(0, 1)` -/

/-- Explicit left and right limits of `deriv (deriv2Cont u)` at the free-boundary point `a`,
exhibiting a positive jump `(θ / (2 G⁻¹(c / 2))) * (1 + u'(a)²)^(5/2)` across `a`. -/
theorem deriv_deriv2Cont_jump_at_a {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    let J : ℝ := (θ / (2 * auxGInv (c / 2))) * (1 + derivFun u a ^ 2) ^ (5 / 2 : ℝ)
    let L₂ : ℝ := (5 / 2 : ℝ) * vuCont u a * derivFun u a * deriv2Cont u a *
      (1 + derivFun u a ^ 2) ^ (1 / 4 : ℝ)
    0 < J ∧
    Tendsto (deriv (deriv2Cont u)) (𝓝[<] a) (𝓝 (J + L₂)) ∧
    Tendsto (deriv (deriv2Cont u)) (𝓝[>] a) (𝓝 L₂) := by
  intro J L₂
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  obtain ⟨C₁, hC1_nn, hvuL, hvuM, _, _, _, _, hDB⟩ :=
    exists_const_elastica_piecewise hθ hh hmin ha hZ
  have hC1 : C₁ = θ / (2 * auxGInv (c / 2)) :=
    elastica_const_eq_of_shape_param hθ hh hmin ha hZ hc huc hC1_nn hDB
  have hw_deriv : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (fun t ↦ (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ))
        ((5 / 2 : ℝ) * derivFun u x * deriv2Cont u x * (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ)) x := by
    intro x hx
    have hdu : HasDerivAt (derivFun u) (deriv2Cont u x) x :=
      (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x (Ioo_subset_Icc_self hx)).hasDerivAt
        (Icc_mem_nhds hx.1 hx.2)
    have hbase : HasDerivAt (fun t ↦ 1 + derivFun u t ^ 2)
        (2 * derivFun u x * deriv2Cont u x) x := by
      have hsq := hdu.pow 2
      simpa [mul_assoc, mul_comm, mul_left_comm] using hsq.const_add 1
    have hr := hbase.rpow_const (p := (5 / 4 : ℝ)) (Or.inl (by positivity))
    refine hr.congr_deriv ?_
    have hexp : (5 / 4 : ℝ) - 1 = 1 / 4 := by norm_num
    rw [hexp]; ring
  let g₂ : ℝ → ℝ := fun x ↦ (5 / 2 : ℝ) * vuCont u x * derivFun u x * deriv2Cont u x *
    (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ)
  let g₁ : ℝ → ℝ := fun x ↦
    (θ / (2 * auxGInv (c / 2))) * (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) + g₂ x
  have hd_left : ∀ x ∈ Ioo (0 : ℝ) a, deriv (deriv2Cont u) x = g₁ x := fun x hx ↦ by
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, by linarith [hx.2, ha.2]⟩
    have hev_vu : vuCont u =ᶠ[𝓝 x]
        fun s ↦ C₁ * ∫ t in (0 : ℝ)..s, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using hvuL s (Ioo_subset_Icc_self hs)
    have hvu_d : HasDerivAt (vuCont u) (C₁ * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) x :=
      (hasDerivAt_integral_weight' u C₁ x).congr_of_eventuallyEq hev_vu
    have hmul : HasDerivAt (deriv2Cont u)
        (C₁ * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) +
          vuCont u x * ((5 / 2 : ℝ) * derivFun u x * deriv2Cont u x *
            (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ))) x := by
      have hp := hvu_d.mul (hw_deriv x hx01)
      exact hp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ deriv2Cont_eq_vuCont_mul u t)
    rw [hmul.deriv]
    have hpow : (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) =
        (1 + derivFun u x ^ 2) ^ (5 / 2 : ℝ) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + derivFun u x ^ 2)]; norm_num
    dsimp only [g₁, g₂]
    rw [hC1, mul_assoc, hpow]; ring
  have hd_right : ∀ x ∈ Ioo a (1 - a), deriv (deriv2Cont u) x = g₂ x := fun x hx ↦ by
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.trans hx.1, hx.2.trans (by linarith [ha.1])⟩
    have hev_vu : vuCont u =ᶠ[𝓝 x] fun _ ↦ vuCont u a := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs using hvuM s (Ioo_subset_Icc_self hs)
    have hvu_d : HasDerivAt (vuCont u) 0 x :=
      (hasDerivAt_const x (vuCont u a)).congr_of_eventuallyEq hev_vu
    have hmul : HasDerivAt (deriv2Cont u)
        (0 * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ) +
          vuCont u x * ((5 / 2 : ℝ) * derivFun u x * deriv2Cont u x *
            (1 + derivFun u x ^ 2) ^ (1 / 4 : ℝ))) x := by
      have hp := hvu_d.mul (hw_deriv x hx01)
      exact hp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ deriv2Cont_eq_vuCont_mul u t)
    rw [hmul.deriv]; dsimp only [g₂]; ring
  have ha01 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, by linarith [ha.2]⟩
  have hvu_at : ContinuousAt (vuCont u) a :=
    (continuousOn_vuCont_of_isMinimizer hθ hh hmin).continuousAt (Icc_mem_nhds ha01.1 ha01.2)
  have hd2_at : ContinuousAt (deriv2Cont u) a :=
    (continuousOn_deriv2Cont_of_isMinimizer hθ hh hmin).continuousAt (Icc_mem_nhds ha01.1 ha01.2)
  have hg2_at : ContinuousAt g₂ a := by
    have hdu_at := (continuous_derivFun u).continuousAt (x := a)
    have hp_at : ContinuousAt (fun t ↦ (1 + derivFun u t ^ 2) ^ (1 / 4 : ℝ)) a :=
      (continuousAt_const.add (hdu_at.pow 2)).rpow_const
        (Or.inl (by positivity : (0 : ℝ) < 1 + derivFun u a ^ 2).ne')
    exact (((continuousAt_const.mul hvu_at).mul hdu_at).mul hd2_at).mul hp_at
  have hg1_at : ContinuousAt g₁ a := by
    have hdu_at := (continuous_derivFun u).continuousAt (x := a)
    have hp_at : ContinuousAt (fun t ↦ (1 + derivFun u t ^ 2) ^ (5 / 2 : ℝ)) a :=
      (continuousAt_const.add (hdu_at.pow 2)).rpow_const
        (Or.inl (by positivity : (0 : ℝ) < 1 + derivFun u a ^ 2).ne')
    exact (continuousAt_const.mul hp_at).add hg2_at
  refine ⟨mul_pos (div_pos hθ (by positivity)) (Real.rpow_pos_of_pos (by positivity) _), ?_, ?_⟩
  · refine (hg1_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT ha.1] with x hx using (hd_left x hx).symm
  · refine (hg2_at.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by linarith [ha.2] : a < 1 - a)] with x hx
    exact (hd_right x hx).symm

/-- Optimality of `W^{3,∞}(0, 1)` regularity: a two-zero minimizer does not belong to
`W^{4,1}(0, 1)`. -/
theorem not_exists_w41_of_two_zeros {θ h a : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a}) :
    ¬ ∃ W : TauCeti.Wkp volume omega01 1 4,
      (TauCeti.Wkp.value 4 W : ℝ → ℝ) =ᵐ[volume.restrict omega01] valFun u := by
  rintro ⟨W, hW⟩
  obtain ⟨c, hc, huc, _, _, _, _⟩ := exists_shape_param_of_two_zeros hθ hh hmin ha hZ
  obtain ⟨hJ_pos, hL1, hL2⟩ := deriv_deriv2Cont_jump_at_a hθ hh hmin ha hZ hc
    fun x hx ↦ huc x (Ioo_subset_Icc_self hx)
  obtain ⟨d1, hd1⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 3 W 1
  have hval_weak : TauCeti.HasWeakLineDerivOn volume omega01 (valFun u) (derivFun u) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_valFun u).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      ((continuous_derivFun u).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        simpa [one_smul] using (hasDerivAt_valFun u hx).hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd1_ae : (TauCeti.Wkp.value 3 d1 : ℝ → ℝ) =ᵐ[volume.restrict omega01] derivFun u :=
    (hd1.congr_ae hW).ae_eq hval_weak
  obtain ⟨d2, hd2⟩ := TauCeti.Wkp.exists_hasWeakLineDerivOn_value 2 d1 1
  have hd2_cont := continuousOn_deriv2Cont_of_isMinimizer hθ hh hmin
  have hdu_weak : TauCeti.HasWeakLineDerivOn volume omega01 (derivFun u) (deriv2Cont u) 1 :=
    TauCeti.hasWeakLineDerivOn_of_hasLineDerivAt
      ((continuous_derivFun u).continuousOn.locallyIntegrableOn measurableSet_Ioo)
      ((hd2_cont.mono Ioo_subset_Icc_self).locallyIntegrableOn measurableSet_Ioo)
      fun x hx ↦ by
        have hd := (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x
          (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
        simpa [one_smul] using hd.hasFDerivAt.hasLineDerivAt (1 : ℝ)
  have hd2_ae : (TauCeti.Wkp.value 2 d2 : ℝ → ℝ) =ᵐ[volume.restrict omega01] deriv2Cont u :=
    (hd2.congr_ae hd1_ae).ae_eq hdu_weak
  exact TauCeti.Wkp.not_exists_value_ae_eq_of_deriv_jump ha.1 (by linarith [ha.2])
    (hd2_cont.mono fun x hx ↦ ⟨hx.1.le, by linarith [hx.2, ha.2]⟩)
    (hd2_cont.mono fun x hx ↦ ⟨ha.1.le.trans hx.1.le, hx.2.le⟩)
    hL1 hL2 (by linarith) ⟨d2, hd2_ae⟩

/-! ### Strict positivity of `u''` and strict convexity -/

/-- Every sign-changing minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) satisfies `u''(x) > 0`
for all `x ∈ (0, 1)`. -/
theorem deriv2Cont_pos_of_zero_set_nonempty {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u)
    (hne : ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}).Nonempty) :
    ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv2Cont u x := by
  rcases zero_set_dichotomy hθ hh hmin with hemp | ⟨a, ha, hZ, _, _⟩
  · rw [hemp] at hne; exact False.elim (not_nonempty_empty hne)
  obtain ⟨c, hc, huc, hvuM_val, _, _, _⟩ := exists_shape_param_of_two_zeros hθ hh hmin ha hZ
  obtain ⟨C₁, hC1_nn, hvuL, _, hvuR, _, _, _, hDB⟩ :=
    exists_const_elastica_piecewise hθ hh hmin ha hZ
  have hC1 : C₁ = θ / (2 * auxGInv (c / 2)) :=
    elastica_const_eq_of_shape_param hθ hh hmin ha hZ hc
      (fun x hx ↦ huc x (Ioo_subset_Icc_self hx)) hC1_nn hDB
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  have hC1_pos : 0 < C₁ := by rw [hC1]; positivity
  have hvu_left_pos : ∀ y ∈ Ioo (0 : ℝ) a, 0 < vuCont u y := fun y hy ↦ by
    rw [hvuL y (Ioo_subset_Icc_self hy)]
    have hw_cont : Continuous (fun t : ℝ ↦ (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) :=
      (continuous_const.add ((continuous_derivFun u).pow 2)).rpow_const fun _ ↦
        Or.inl (by positivity : (0 : ℝ) < 1 + derivFun u _ ^ 2).ne'
    have hint_ge : y ≤ ∫ t in (0 : ℝ)..y, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) := by
      calc y = ∫ _ in (0 : ℝ)..y, (1 : ℝ) := by simp
        _ ≤ ∫ t in (0 : ℝ)..y, (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ) :=
          intervalIntegral.integral_mono_on hy.1.le intervalIntegrable_const
            (hw_cont.intervalIntegrable 0 y) fun t _ ↦
              Real.one_le_rpow (by linarith [sq_nonneg (derivFun u t)]) (by norm_num)
    exact mul_pos hC1_pos (hy.1.trans_le hint_ge)
  intro x hx
  have hvu_pos : 0 < vuCont u x := by
    by_cases h1 : x < a
    · exact hvu_left_pos x ⟨hx.1, h1⟩
    · by_cases h2 : x ≤ 1 - a
      · rw [hvuM_val x ⟨not_lt.1 h1, h2⟩]
        exact div_pos hc.1 (by linarith [ha.2])
      · rw [hvuR x ⟨(not_le.1 h2).le, hx.2.le⟩]
        exact hvu_left_pos (1 - x) ⟨by linarith [hx.2], by linarith [not_le.1 h2]⟩
  rw [deriv2Cont_eq_vuCont_mul]
  exact mul_pos hvu_pos (weight_pos' u x)

/-- Every sign-changing minimizer `u` of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`) is strictly convex on
`[0, 1]` and on `(0, 1)`. -/
theorem strictConvexOn_of_zero_set_nonempty {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u)
    (hne : ({x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0}).Nonempty) :
    StrictConvexOn ℝ (Icc (0 : ℝ) 1) (valFun u) ∧
    StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (valFun u) := by
  have hd2_pos := deriv2Cont_pos_of_zero_set_nonempty hθ hh hmin hne
  have hdu_mono : StrictMonoOn (derivFun u) (Icc (0 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_derivFun u).continuousOn ?_
    intro x hx
    rw [interior_Icc] at hx
    have hd := (hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x
      (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
    rw [hd.deriv]
    exact hd2_pos x hx
  have hderiv_mono : StrictMonoOn (deriv (valFun u)) (interior (Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hasDerivAt_valFun u hx).deriv, (hasDerivAt_valFun u hy).deriv]
    exact hdu_mono (Ioo_subset_Icc_self hx) (Ioo_subset_Icc_self hy) hxy
  have hsc_Icc : StrictConvexOn ℝ (Icc (0 : ℝ) 1) (valFun u) :=
    hderiv_mono.strictConvexOn_of_deriv (convex_Icc 0 1) (continuous_valFun u).continuousOn
  exact ⟨hsc_Icc, hsc_Icc.subset Ioo_subset_Icc_self (convex_Ioo 0 1)⟩

/-! ### Structure theorem for non-constant minimizers -/

private lemma not_affine_of_strictConvexOn {f : ℝ → ℝ} {p q : ℝ}
    (hp : 0 ≤ p) (hpq : p < q) (hq : q ≤ 1)
    (hsc : StrictConvexOn ℝ (Ioo (0 : ℝ) 1) f) :
    ¬ ∃ m b : ℝ, ∀ x ∈ Icc p q, f x = m * x + b := by
  rintro ⟨m, b, haff⟩
  let x₁ : ℝ := (2 * p + q) / 3
  let x₂ : ℝ := (p + 2 * q) / 3
  have hx₁ : x₁ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hx₂ : x₂ ∈ Ioo (0 : ℝ) 1 := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hne : x₁ ≠ x₂ := by dsimp [x₁, x₂]; linarith
  have hlt := hsc.2 hx₁ hx₂ hne (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hm1 : x₁ ∈ Icc p q := ⟨by dsimp [x₁]; linarith, by dsimp [x₁]; linarith⟩
  have hm2 : x₂ ∈ Icc p q := ⟨by dsimp [x₂]; linarith, by dsimp [x₂]; linarith⟩
  have hmid : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ ∈ Icc p q := by
    simp only [smul_eq_mul, x₁, x₂]; constructor <;> linarith
  rw [haff _ hmid, haff x₁ hm1, haff x₂ hm2] at hlt
  simp only [smul_eq_mul] at hlt
  linarith

/-- Structure theorem for non-constant minimizers of `ℰ_θ` in `𝒜_sym(h)` (`θ, h > 0`):
`W^{3,∞}` regularity, natural boundary conditions `u''(0) = u''(1) = 0`, strict convexity on
`(0, 1)`, existence of `a ∈ (0, 1 / 2)` with `{u = 0} = {a, 1 - a}`, nonvanishing boundary slope
`u'(a), u'(1 - a) ≠ 0`, and decomposition into three non-affine smooth graphical elasticae on
`[0, a]`, `[a, 1 - a]`, and `[1 - a, 1]`. -/
theorem theorem_structure_of_minimizers {θ h : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (hne : u ≠ constW22 h) :
    (∃ W : TauCeti.Wkp volume omega01 ⊤ 3,
      (TauCeti.Wkp.value 3 W : ℝ → ℝ) =ᵐ[volume.restrict omega01] valFun u) ∧
    (deriv2Cont u 0 = 0 ∧ deriv2Cont u 1 = 0) ∧
    (StrictConvexOn ℝ (Ioo (0 : ℝ) 1) (valFun u) ∧ ∀ x ∈ Ioo (0 : ℝ) 1, 0 < deriv2Cont u x) ∧
    ∃ a ∈ Ioo (0 : ℝ) (1 / 2),
      {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a} ∧
      (derivFun u a ≠ 0 ∧ derivFun u (1 - a) ≠ 0) ∧
      (ContDiffOn ℝ ∞ (valFun u) (Icc 0 a) ∧
        ContDiffOn ℝ ∞ (valFun u) (Icc a (1 - a)) ∧
        ContDiffOn ℝ ∞ (valFun u) (Icc (1 - a) 1)) ∧
      ((∀ x ∈ Icc (0 : ℝ) a,
          derivWithin (fun t ↦ derivWithin (vuWithin u 0 a) (Icc 0 a) t /
            (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) (Icc 0 a) x = 0) ∧
        (∀ x ∈ Icc a (1 - a),
          derivWithin (fun t ↦ derivWithin (vuWithin u a (1 - a)) (Icc a (1 - a)) t /
            (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) (Icc a (1 - a)) x = 0) ∧
        (∀ x ∈ Icc (1 - a) 1,
          derivWithin (fun t ↦ derivWithin (vuWithin u (1 - a) 1) (Icc (1 - a) 1) t /
            (1 + derivFun u t ^ 2) ^ (5 / 4 : ℝ)) (Icc (1 - a) 1) x = 0)) ∧
      ((¬ ∃ m b : ℝ, ∀ x ∈ Icc (0 : ℝ) a, valFun u x = m * x + b) ∧
        (¬ ∃ m b : ℝ, ∀ x ∈ Icc a (1 - a), valFun u x = m * x + b) ∧
        (¬ ∃ m b : ℝ, ∀ x ∈ Icc (1 - a) 1, valFun u x = m * x + b)) := by
  have hZne := zero_set_nonempty_of_ne_constW22 hθ hh hmin hne
  obtain ⟨_, _, _, _, _, hd2_0, hd2_1⟩ :=
    exists_delta_smooth_and_deriv2_boundary_eq_zero hh hmin
  have hsc := (strictConvexOn_of_zero_set_nonempty hθ hh hmin hZne).2
  have hd2_pos := deriv2Cont_pos_of_zero_set_nonempty hθ hh hmin hZne
  rcases zero_set_dichotomy hθ hh hmin with hemp | ⟨a, ha, hZ, hpos_outer, hneg_mid⟩
  · rw [hemp] at hZne; exact False.elim (not_nonempty_empty hZne)
  have hua0 : valFun u a = 0 := (eq_of_zero_set_eq_pair hθ hh hmin ha hZ).2.2.1
  have hu1a0 : valFun u (1 - a) = 0 := (eq_of_zero_set_eq_pair hθ hh hmin ha hZ).2.2.2
  have hda_ne : derivFun u a ≠ 0 :=
    derivFun_ne_zero_of_valFun_eq_zero hθ hh hmin ⟨ha.1.le, by linarith [ha.2]⟩ hua0
  have hd1a_ne : derivFun u (1 - a) ≠ 0 :=
    derivFun_ne_zero_of_valFun_eq_zero hθ hh hmin ⟨by linarith [ha.2], by linarith [ha.1]⟩ hu1a0
  have hel1 := contDiffOn_and_elastica_eq_of_ne_zero hmin le_rfl ha.1 (by linarith [ha.2])
    fun x hx ↦ (hpos_outer x (Or.inl hx)).ne'
  have hel2 := contDiffOn_and_elastica_eq_of_ne_zero hmin ha.1.le (by linarith [ha.2])
    (by linarith [ha.1]) fun x hx ↦ (hneg_mid x hx).ne
  have hel3 := contDiffOn_and_elastica_eq_of_ne_zero hmin (by linarith [ha.2]) (by linarith [ha.1])
    le_rfl fun x hx ↦ (hpos_outer x (Or.inr hx)).ne'
  refine ⟨exists_w3infty_of_isMinimizer hθ hh hmin,
    ⟨by rw [deriv2Cont_def]; exact hd2_0, by rw [deriv2Cont_def]; exact hd2_1⟩,
    ⟨hsc, hd2_pos⟩, a, ha, hZ, ⟨hda_ne, hd1a_ne⟩, ⟨hel1.1, hel2.1, hel3.1⟩,
    ⟨hel1.2.2, hel2.2.2, hel3.2.2⟩,
    ⟨not_affine_of_strictConvexOn le_rfl ha.1 (by linarith [ha.2]) hsc,
      not_affine_of_strictConvexOn ha.1.le (by linarith [ha.2]) (by linarith [ha.1]) hsc,
      not_affine_of_strictConvexOn (by linarith [ha.2]) (by linarith [ha.1]) le_rfl hsc⟩⟩

/-! ### Third-order IVP on `[0, a]` and boundary slope formula for `u'(0)` -/

/-- A two-zero minimizer satisfies the third-order initial value problem on `[0, a]` determined by
the shape parameters `(a, c)`. -/
theorem satisfies_left_ivp_of_two_zeros {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    (∀ x ∈ Icc (0 : ℝ) a, HasDerivWithinAt (vuCont u)
      ((θ / (2 * auxGInv (c / 2))) * (1 + derivFun u x ^ 2) ^ (5 / 4 : ℝ)) (Icc 0 a) x) ∧
    valFun u a = 0 ∧
    derivFun u a = -auxGInv (c / 2) ∧
    deriv2Cont u a = (1 + auxGInv (c / 2) ^ 2) ^ (5 / 4 : ℝ) * (c / (1 - 2 * a)) := by
  obtain ⟨C₁, hC1_nn, hvuL, _, _, _, _, _, hDB⟩ :=
    exists_const_elastica_piecewise hθ hh hmin ha hZ
  have hC1 : C₁ = θ / (2 * auxGInv (c / 2)) :=
    elastica_const_eq_of_shape_param hθ hh hmin ha hZ hc huc hC1_nn hDB
  have hform := shape_param_formulas hθ hh hmin ha hc huc
  refine ⟨fun x hx ↦ ?_, (eq_of_zero_set_eq_pair hθ hh hmin ha hZ).2.2.1,
    hform.2.2.1, hform.2.2.2.2⟩
  rw [← hC1]
  exact (hasDerivAt_integral_weight' u C₁ x).hasDerivWithinAt.congr hvuL (hvuL x hx)

/-- First-integral identity for `v_u²` on `[0, a]` in terms of `u'` and the shape parameters
`(a, c)`. -/
theorem vuCont_sq_eq_on_left {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    ∀ x ∈ Icc (0 : ℝ) a,
      vuCont u x ^ 2 = c ^ 2 / (1 - 2 * a) ^ 2 + θ + θ * derivFun u x / auxGInv (c / 2) := by
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  have hivp := satisfies_left_ivp_of_two_zeros hθ hh hmin ha hZ hc huc
  have hvu_a : vuCont u a = c / (1 - 2 * a) :=
    (shape_param_formulas hθ hh hmin ha hc huc).2.2.2.1
  have hIcc_sub : Icc (0 : ℝ) a ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right (by linarith [ha.2])
  let F : ℝ → ℝ := fun t ↦ vuCont u t ^ 2 - (θ / auxGInv (c / 2)) * derivFun u t
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) a, HasDerivWithinAt F 0 (Icc 0 a) x := fun x hx ↦ by
    have hd_vu := hivp.1 x hx
    have hd_sq : HasDerivWithinAt (fun t ↦ vuCont u t ^ 2)
        ((θ / auxGInv (c / 2)) * deriv2Cont u x) (Icc 0 a) x := by
      refine (hd_vu.pow 2).congr_deriv ?_
      rw [deriv2Cont_eq_vuCont_mul u x]
      ring
    have hd_du : HasDerivWithinAt (fun t ↦ (θ / auxGInv (c / 2)) * derivFun u t)
        ((θ / auxGInv (c / 2)) * deriv2Cont u x) (Icc 0 a) x :=
      ((hasDerivWithinAt_derivFun_of_isMinimizer hθ hh hmin x (hIcc_sub hx)).mono
        hIcc_sub).const_mul (θ / auxGInv (c / 2))
    refine (hd_sq.sub hd_du).congr_deriv ?_
    ring
  intro x hx
  have hF_eq : F x = F a :=
    is_const_of_hasDerivWithinAt_zero hF_deriv hx (right_mem_Icc.2 ha.1.le)
  dsimp only [F] at hF_eq
  rw [hvu_a, hivp.2.2.1] at hF_eq
  have hcancel : θ / auxGInv (c / 2) * -auxGInv (c / 2) = -θ := by
    field_simp [hGinv_pos.ne']
  rw [hcancel] at hF_eq
  have hsq : (c / (1 - 2 * a)) ^ 2 = c ^ 2 / (1 - 2 * a) ^ 2 := div_pow c (1 - 2 * a) 2
  have hmul : θ / auxGInv (c / 2) * derivFun u x = θ * derivFun u x / auxGInv (c / 2) := by ring
  linarith

/-- Boundary derivative formula for `u'(0)` of a two-zero minimizer in terms of the shape
parameters `(a, c)`. -/
theorem derivFun_zero_eq {θ h a c : ℝ} (hθ : 0 < θ) (hh : 0 < h)
    {u : W22Unit} (hmin : IsMinimizer θ h u) (ha : a ∈ Ioo (0 : ℝ) (1 / 2))
    (hZ : {x ∈ Ioo (0 : ℝ) 1 | valFun u x = 0} = {a, 1 - a})
    (hc : c ∈ Ioo (0 : ℝ) c0)
    (huc : ∀ x ∈ Ioo a (1 - a),
      valFun u x = -(1 - 2 * a) * auxUc c ((x - a) / (1 - 2 * a))) :
    derivFun u 0 = -auxGInv (c / 2) * (1 + (1 / θ) * (c ^ 2 / (1 - 2 * a) ^ 2)) := by
  have hGinv_pos : 0 < auxGInv (c / 2) := auxGInv_pos (half_pos hc.1) (by linarith [hc.2])
  have h0 := vuCont_sq_eq_on_left hθ hh hmin ha hZ hc huc 0 (left_mem_Icc.2 ha.1.le)
  obtain ⟨_, _, _, _, _, hd2_0, _⟩ :=
    exists_delta_smooth_and_deriv2_boundary_eq_zero hh hmin
  have hvu0 : vuCont u 0 = 0 := by rw [vuCont_def, hd2_0, zero_div]
  rw [hvu0, zero_pow two_ne_zero] at h0
  have h1 : θ * derivFun u 0 / auxGInv (c / 2) = -(c ^ 2 / (1 - 2 * a) ^ 2 + θ) := by linarith
  have h2 : derivFun u 0 = -(auxGInv (c / 2) / θ) * (c ^ 2 / (1 - 2 * a) ^ 2 + θ) := by
    field_simp [hθ.ne', hGinv_pos.ne'] at h1 ⊢
    linarith
  rw [h2]
  field_simp [hθ.ne']
  ring

end Papers.arxiv_2610_34447
