module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diego Guevara, Sabrina Roscani, Piotr Rybka, and Vaughan Voller, "On the closed solution of a
problem coupling fluid infiltration with a hydration reaction", arXiv:2608.20189,
https://arxiv.org/abs/2608.20189. Original paper copyright (c) 2026 Diego Guevara, Sabrina
Roscani, Piotr Rybka, and Vaughan Voller, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2608_20189/README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Calculus and ODE helpers for infiltration with hydration

Self-contained real-analysis and ordinary differential equation lemmas used to solve the
quasi-steady 1D infiltration-hydration moving-boundary problem:

* Triangle integral identities and regularity of the double integral
  `x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z`.
* Uniqueness and integral representation for the 1D Poisson boundary value problem on an interval.
* Moving-domain Leibniz differentiation rule for
  `t ↦ ∫ y in (0 : ℝ)..(s t), y * (1 - Γ y t)` without assuming monotonicity of `s`.
* Closed-form solution of the first-order hydration ODE `g' = 1 - g` on `[h₀, ∞)` with
  `g h₀ = 0`.

## Main declarations

* `Papers.arxiv_2608_20189.intervalIntegral_triangle_eq_mul`
* `Papers.arxiv_2608_20189.hasDerivWithinAt_doubleIntegral_right`
* `Papers.arxiv_2608_20189.contDiffOn_doubleIntegral_right`
* `Papers.arxiv_2608_20189.iteratedDeriv_two_doubleIntegral_right`
* `Papers.arxiv_2608_20189.eq_zero_on_Icc_of_iteratedDeriv_two_eq_zero`
* `Papers.arxiv_2608_20189.poisson_bvp_unique_on_Icc`
* `Papers.arxiv_2608_20189.eq_integral_of_iteratedDeriv_two_eq_hasDerivWithinAt_right`
* `Papers.arxiv_2608_20189.hasDerivAt_movingMoment`
* `Papers.arxiv_2608_20189.eq_one_sub_exp_sub_of_ode`

## Source correspondence

`arXiv:2608.20189`:

* ,  (integration of pressure equation):
  `eq_integral_of_iteratedDeriv_two_eq_hasDerivWithinAt_right`,
  `intervalIntegral_triangle_eq_mul`.
*  (differentiation of the auxiliary moment `J`): `hasDerivAt_movingMoment`.
* Section 3 (uniqueness of the boundary value problem and solution of the hydration ODE):
  `eq_zero_on_Icc_of_iteratedDeriv_two_eq_zero`, `poisson_bvp_unique_on_Icc`,
  `eq_one_sub_exp_sub_of_ode`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology Interval

namespace Papers.arxiv_2608_20189

/-! ### Triangle integral identities and regularity -/

private lemma continuousOn_rightPrimitive {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    ContinuousOn (fun y ↦ ∫ z in y..b, f z) (Set.Icc 0 b) := by
  have hint : IntegrableOn f (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]
    exact hf.integrableOn_Icc
  rw [← Set.uIcc_of_le hb]
  exact intervalIntegral.continuousOn_primitive_interval_left hint

private lemma hasDerivAt_rightPrimitive {f : ℝ → ℝ} {b y : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 b)) (hy : y ∈ Set.Ioo 0 b) :
    HasDerivAt (fun u ↦ ∫ z in u..b, f z) (-f y) y := by
  have hint : IntervalIntegrable f volume y b :=
    (hf.mono (Set.Icc_subset_Icc hy.1.le le_rfl)).intervalIntegrable_of_Icc hy.2.le
  have hsm : StronglyMeasurableAtFilter f (𝓝 y) :=
    (hf.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo y hy
  have hcat : ContinuousAt f y := hf.continuousAt (Icc_mem_nhds hy.1 hy.2)
  exact intervalIntegral.integral_hasDerivAt_left hint hsm hcat

/-- Fubini/integration-by-parts identity on the upper triangle: for continuous `f` on `[0, b]`,
integrating `∫ z in y..b, f z` over `y ∈ [0, b]` yields `∫ z in 0..b, z * f z`. -/
theorem intervalIntegral_triangle_eq_mul {f : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    (∫ y in (0 : ℝ)..b, ∫ z in y..b, f z) = ∫ z in (0 : ℝ)..b, z * f z := by
  let v : ℝ → ℝ := fun y ↦ ∫ z in y..b, f z
  have hv_cont : ContinuousOn v (Set.uIcc 0 b) := by
    rw [Set.uIcc_of_le hb]
    exact continuousOn_rightPrimitive hb hf
  have hu_cont : ContinuousOn (fun y : ℝ ↦ y) (Set.uIcc 0 b) := continuousOn_id
  have hu_deriv : ∀ y ∈ Set.Ioo (min (0 : ℝ) b) (max (0 : ℝ) b), HasDerivAt (fun y : ℝ ↦ y) 1 y :=
    fun y _ ↦ hasDerivAt_id y
  have hv_deriv : ∀ y ∈ Set.Ioo (min (0 : ℝ) b) (max (0 : ℝ) b), HasDerivAt v (-f y) y := by
    rw [min_eq_left hb, max_eq_right hb]
    exact fun y hy ↦ hasDerivAt_rightPrimitive hf hy
  have hu'_int : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 b := intervalIntegrable_const
  have hv'_int : IntervalIntegrable (fun y ↦ -f y) volume 0 b :=
    hf.neg.intervalIntegrable_of_Icc hb
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hvb : v b = 0 := intervalIntegral.integral_same
  simp only [hvb, mul_zero, zero_mul, sub_self, one_mul, zero_sub, mul_neg] at hibp
  rw [intervalIntegral.integral_neg] at hibp
  linarith

/-- Derivative within `[0, b]` of the double integral `x ↦ ∫ y in 0..x, ∫ z in y..b, f z`. -/
theorem hasDerivWithinAt_doubleIntegral_right {f : ℝ → ℝ} {b x : ℝ} (hb : 0 ≤ b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hx : x ∈ Set.Icc 0 b) :
    HasDerivWithinAt (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z)
      (∫ z in x..b, f z) (Set.Icc 0 b) x := by
  let v : ℝ → ℝ := fun y ↦ ∫ z in y..b, f z
  have hv_cont : ContinuousOn v (Set.Icc 0 b) := continuousOn_rightPrimitive hb hf
  have hv_int : IntervalIntegrable v volume 0 x :=
    (hv_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
  have hsm : StronglyMeasurableAtFilter v (𝓝[Set.Icc 0 b] x) :=
    hv_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x
  have hx_fact : Fact (x ∈ Set.Icc 0 b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right hv_int hsm (hv_cont x hx)

/-- On `(0, b)`, the double integral `x ↦ ∫ y in 0..x, ∫ z in y..b, f z` is `C²`. -/
theorem contDiffOn_doubleIntegral_right {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b)) :
    ContDiffOn ℝ 2 (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z) (Set.Ioo 0 b) := by
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z
  let v : ℝ → ℝ := fun y ↦ ∫ z in y..b, f z
  have hF_deriv : ∀ x ∈ Set.Ioo 0 b, HasDerivAt F (v x) x := fun x hx ↦
    (hasDerivWithinAt_doubleIntegral_right hb.le hf (Set.Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hF_diff : DifferentiableOn ℝ F (Set.Ioo 0 b) :=
    fun x hx ↦ (hF_deriv x hx).differentiableAt.differentiableWithinAt
  have hF'_deriv : ∀ x ∈ Set.Ioo 0 b, HasDerivAt (deriv F) (-f x) x := by
    intro x hx
    have heq : deriv F =ᶠ[𝓝 x] v := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hF_deriv y hy).deriv
    exact (hasDerivAt_rightPrimitive hf hx).congr_of_eventuallyEq heq
  have hF'_diff : DifferentiableOn ℝ (deriv F) (Set.Ioo 0 b) :=
    fun x hx ↦ (hF'_deriv x hx).differentiableAt.differentiableWithinAt
  have hF''_cont : ContinuousOn (deriv (deriv F)) (Set.Ioo 0 b) :=
    (hf.mono Set.Ioo_subset_Icc_self).neg.congr fun x hx ↦ (hF'_deriv x hx).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hF_diff, fun h ↦ by simp at h, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hF'_diff, fun h ↦ by simp at h, contDiffOn_zero.mpr hF''_cont⟩

/-- On `(0, b)`, the second iterated derivative of `x ↦ ∫ y in 0..x, ∫ z in y..b, f z` is
`-f x`. -/
theorem iteratedDeriv_two_doubleIntegral_right {f : ℝ → ℝ} {b x : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hx : x ∈ Set.Ioo 0 b) :
    iteratedDeriv 2 (fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z) x = -f x := by
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z
  let v : ℝ → ℝ := fun y ↦ ∫ z in y..b, f z
  have hF_deriv : ∀ y ∈ Set.Ioo 0 b, HasDerivAt F (v y) y := fun y hy ↦
    (hasDerivWithinAt_doubleIntegral_right hb.le hf (Set.Ioo_subset_Icc_self hy)).hasDerivAt
      (Icc_mem_nhds hy.1 hy.2)
  have heq : deriv F =ᶠ[𝓝 x] v := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hF_deriv y hy).deriv
  have hF'' : HasDerivAt (deriv F) (-f x) x :=
    (hasDerivAt_rightPrimitive hf hx).congr_of_eventuallyEq heq
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact hF''.deriv

/-! ### 1D Poisson BVP uniqueness and integration -/

private lemma exists_slope_of_iteratedDeriv_two_eq_zero {w : ℝ → ℝ} {a b : ℝ}
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_c2 : ContDiffOn ℝ 2 w (Set.Ioo a b))
    (hw_deriv2 : ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 w x = 0) :
    ∃ c : ℝ, ∀ x ∈ Set.Icc a b, w b - w x = c * (b - x) := by
  have h1 : DifferentiableOn ℝ w (Set.Ioo a b) ∧ ContDiffOn ℝ 1 (deriv w) (Set.Ioo a b) := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 1)).mp hw_c2
    exact ⟨h.1, h.2.2⟩
  have h2 : DifferentiableOn ℝ (deriv w) (Set.Ioo a b) := by
    have h := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo (n := 0)).mp h1.2
    exact h.1
  have hzero : Set.EqOn (deriv (deriv w)) 0 (Set.Ioo a b) := by
    intro x hx
    simpa [iteratedDeriv_succ, iteratedDeriv_one] using hw_deriv2 x hx
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo h2 hzero
  have hw_deriv : ∀ x ∈ Set.Ioo a b, HasDerivAt w c x := by
    intro x hx
    have hdiff : DifferentiableAt ℝ w x := (h1.1 x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)
    rw [← hc x hx]
    exact hdiff.hasDerivAt
  refine ⟨c, fun x hx ↦ ?_⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.2
    (hw_cont.mono (Set.Icc_subset_Icc_left hx.1))
    (fun t ht ↦ hw_deriv t ⟨hx.1.trans_lt ht.1, ht.2⟩)
    intervalIntegrable_const
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hi.symm

/-- Uniqueness for the homogeneous 1D Dirichlet problem on `[a, b]`: a function continuous on
`[a, b]`, `C²` on `(a, b)` with vanishing second derivative on `(a, b)` and vanishing at both
endpoints, vanishes identically on `[a, b]`. -/
theorem eq_zero_on_Icc_of_iteratedDeriv_two_eq_zero {w : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hw_cont : ContinuousOn w (Set.Icc a b)) (hw_c2 : ContDiffOn ℝ 2 w (Set.Ioo a b))
    (hw_deriv2 : ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 w x = 0)
    (hwa : w a = 0) (hwb : w b = 0) :
    ∀ x ∈ Set.Icc a b, w x = 0 := by
  obtain ⟨c, hline⟩ := exists_slope_of_iteratedDeriv_two_eq_zero hw_cont hw_c2 hw_deriv2
  have ha := hline a (Set.left_mem_Icc.mpr hab.le)
  rw [hwa, hwb, sub_zero] at ha
  have hc : c = 0 := by
    rcases mul_eq_zero.mp ha.symm with hc0 | hba
    · exact hc0
    · linarith
  intro x hx
  have hx' := hline x hx
  rw [hwb, hc, zero_mul, zero_sub, neg_eq_zero] at hx'
  exact hx'

/-- Uniqueness for the 1D Poisson Dirichlet problem on `[a, b]`. -/
theorem poisson_bvp_unique_on_Icc {u₁ u₂ f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu₁_cont : ContinuousOn u₁ (Set.Icc a b)) (hu₂_cont : ContinuousOn u₂ (Set.Icc a b))
    (hu₁_c2 : ContDiffOn ℝ 2 u₁ (Set.Ioo a b)) (hu₂_c2 : ContDiffOn ℝ 2 u₂ (Set.Ioo a b))
    (hu₁_eq : ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 u₁ x = f x)
    (hu₂_eq : ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 u₂ x = f x)
    (ha : u₁ a = u₂ a) (hb : u₁ b = u₂ b) :
    ∀ x ∈ Set.Icc a b, u₁ x = u₂ x := by
  have hw := eq_zero_on_Icc_of_iteratedDeriv_two_eq_zero hab (hu₁_cont.sub hu₂_cont)
    (hu₁_c2.sub hu₂_c2) (fun x hx ↦ ?_) (sub_eq_zero.mpr ha) (sub_eq_zero.mpr hb)
  · intro x hx
    exact sub_eq_zero.mp (hw x hx)
  · have h1 : ContDiffAt ℝ 2 u₁ x := hu₁_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have h2 : ContDiffAt ℝ 2 u₂ x := hu₂_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)
    rw [iteratedDeriv_sub h1 h2, hu₁_eq x hx, hu₂_eq x hx, sub_self]

/-- Integration of `u'' = f` on `(0, b)` using the right endpoint value and right-endpoint
derivative `u'b`, together with the first-moment identity for `u b - u 0`. -/
theorem eq_integral_of_iteratedDeriv_two_eq_hasDerivWithinAt_right
    {f u : ℝ → ℝ} {b u'b : ℝ} (hb : 0 < b)
    (hf : ContinuousOn f (Set.Icc 0 b)) (hu_cont : ContinuousOn u (Set.Icc 0 b))
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Ioo 0 b))
    (hu_eq : ∀ x ∈ Set.Ioo 0 b, iteratedDeriv 2 u x = f x)
    (hu'b : HasDerivWithinAt u u'b (Set.Icc 0 b) b) :
    (∀ x ∈ Set.Icc 0 b, u x = u b - u'b * (b - x) + ∫ y in x..b, ∫ z in y..b, f z) ∧
      u b - u 0 = u'b * b - ∫ z in (0 : ℝ)..b, z * f z := by
  let F : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..x, ∫ z in y..b, f z
  let g : ℝ → ℝ := u + F
  have hF_deriv : ∀ x ∈ Set.Icc 0 b,
      HasDerivWithinAt F (∫ z in x..b, f z) (Set.Icc 0 b) x :=
    fun x hx ↦ hasDerivWithinAt_doubleIntegral_right hb.le hf hx
  have hF_cont : ContinuousOn F (Set.Icc 0 b) :=
    fun x hx ↦ (hF_deriv x hx).continuousWithinAt
  have hF_c2 : ContDiffOn ℝ 2 F (Set.Ioo 0 b) := contDiffOn_doubleIntegral_right hb hf
  have hg_deriv2 : ∀ x ∈ Set.Ioo 0 b, iteratedDeriv 2 g x = 0 := by
    intro x hx
    have hu_at : ContDiffAt ℝ 2 u x := hu_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)
    have hF_at : ContDiffAt ℝ 2 F x := hF_c2.contDiffAt (isOpen_Ioo.mem_nhds hx)
    rw [iteratedDeriv_add hu_at hF_at, hu_eq x hx,
      iteratedDeriv_two_doubleIntegral_right hb hf hx, add_neg_cancel]
  obtain ⟨c, hline⟩ := exists_slope_of_iteratedDeriv_two_eq_zero
    (hu_cont.add hF_cont) (hu_c2.add hF_c2) hg_deriv2
  have hg_b : HasDerivWithinAt g u'b (Set.Icc 0 b) b := by
    have hFb := hF_deriv b (Set.right_mem_Icc.mpr hb.le)
    rw [intervalIntegral.integral_same] at hFb
    simpa only [add_zero] using hu'b.add hFb
  have hc : c = u'b := by
    have htend : Tendsto (slope g b) (𝓝[<] b) (𝓝 u'b) := by
      have hsub := hasDerivWithinAt_iff_tendsto_slope.mp (hg_b.mono Set.Ioo_subset_Icc_self)
      rw [Set.sdiff_singleton_eq_self Set.right_notMem_Ioo] at hsub
      exact hsub.mono_left (nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hb))
    have hev : slope g b =ᶠ[𝓝[<] b] fun _ ↦ c := by
      filter_upwards [Ioo_mem_nhdsLT hb] with x hx
      have hx' : x ∈ Set.Icc 0 b := Set.Ioo_subset_Icc_self hx
      have hxne : x - b ≠ 0 := sub_ne_zero.mpr hx.2.ne
      rw [slope_def_field]
      have hgb := hline x hx'
      have h1 : g x - g b = -(c * (b - x)) := by linarith only [hgb]
      rw [h1]
      field_simp
      ring
    exact tendsto_const_nhds_iff.mp (htend.congr' hev)
  have hv_cont : ContinuousOn (fun y ↦ ∫ z in y..b, f z) (Set.Icc 0 b) :=
    continuousOn_rightPrimitive hb.le hf
  have hrep : ∀ x ∈ Set.Icc 0 b,
      u x = u b - u'b * (b - x) + ∫ y in x..b, ∫ z in y..b, f z := by
    intro x hx
    have hsub : F b - F x = ∫ y in x..b, ∫ z in y..b, f z := by
      have h0b : IntervalIntegrable (fun y ↦ ∫ z in y..b, f z) volume 0 b :=
        hv_cont.intervalIntegrable_of_Icc hb.le
      have h0x : IntervalIntegrable (fun y ↦ ∫ z in y..b, f z) volume 0 x :=
        (hv_cont.mono (Set.Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1
      dsimp only [F]
      exact intervalIntegral.integral_interval_sub_left h0b h0x
    have hgx := hline x hx
    rw [hc] at hgx
    change u b + F b - (u x + F x) = u'b * (b - x) at hgx
    linarith
  refine ⟨hrep, ?_⟩
  have h0 := hrep 0 (Set.left_mem_Icc.mpr hb.le)
  rw [sub_zero, intervalIntegral_triangle_eq_mul hb.le hf] at h0
  linarith

/-! ### Moving-domain Leibniz rule -/

private lemma exists_delta_uncurry_sub_lt {Γ : ℝ → ℝ → ℝ} {t₀ b ε : ℝ} {Q : Set (ℝ × ℝ)}
    (hQ : ∀ y ∈ Set.Icc 0 b, (y, t₀) ∈ Q)
    (hΓ : ContinuousOn (Function.uncurry Γ) Q) (hb : 0 ≤ b) (hε : 0 < ε) :
    ∃ δ > 0, ∀ y ∈ Set.Icc 0 b, ∀ τ, |τ - t₀| < δ → (y, τ) ∈ Q →
      |Γ y τ - Γ y t₀| < ε := by
  have h_ball : ∀ y ∈ Set.Icc 0 b, ∃ r > 0,
      ∀ q ∈ Q, dist q (y, t₀) < r → |Γ q.1 q.2 - Γ y t₀| < ε / 2 := by
    intro y hy
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousWithinAt_iff.mp (hΓ (y, t₀) (hQ y hy))
      (ε / 2) (half_pos hε)
    exact ⟨r, hr_pos, fun q hq hdist ↦ hr hq hdist⟩
  choose r hr_pos hr using h_ball
  have hcov : Set.Icc 0 b ⊆ ⋃ y : {y // y ∈ Set.Icc 0 b}, Metric.ball y.1 (r y.1 y.2 / 2) := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos y hy))⟩
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun y : {y // y ∈ Set.Icc 0 b} ↦ Metric.ball y.1 (r y.1 y.2 / 2))
    (fun _ ↦ Metric.isOpen_ball) hcov
  have ht_ne : t.Nonempty := by
    obtain ⟨y, hy_t, -⟩ := Set.mem_iUnion₂.mp (ht (Set.left_mem_Icc.mpr hb))
    exact ⟨y, hy_t⟩
  refine ⟨t.inf' ht_ne (fun y ↦ r y.1 y.2 / 2), ?_, ?_⟩
  · rw [gt_iff_lt, Finset.lt_inf'_iff]
    intro y _
    exact half_pos (hr_pos y.1 y.2)
  · intro y hy τ hτ hq
    obtain ⟨y₀, hy₀_t, hy_ball⟩ := Set.mem_iUnion₂.mp (ht hy)
    have hδ_le : t.inf' ht_ne (fun z ↦ r z.1 z.2 / 2) ≤ r y₀.1 y₀.2 / 2 :=
      Finset.inf'_le _ hy₀_t
    have hτ_r : |τ - t₀| < r y₀.1 y₀.2 / 2 := hτ.trans_le hδ_le
    have hy_r : dist y y₀.1 < r y₀.1 y₀.2 :=
      (Metric.mem_ball.mp hy_ball).trans (half_lt_self (hr_pos y₀.1 y₀.2))
    have hd1 : dist (y, t₀) (y₀.1, t₀) < r y₀.1 y₀.2 := by
      simpa [Prod.dist_eq, dist_self, hr_pos y₀.1 y₀.2] using hy_r
    have hd2 : dist (y, τ) (y₀.1, t₀) < r y₀.1 y₀.2 := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hy_r, ?_⟩
      simpa [Real.dist_eq] using hτ_r.trans (half_lt_self (hr_pos y₀.1 y₀.2))
    have h1 := hr y₀.1 y₀.2 (y, t₀) (hQ y hy) hd1
    have h2 := hr y₀.1 y₀.2 (y, τ) hq hd2
    calc
      |Γ y τ - Γ y t₀| = |(Γ y τ - Γ y₀.1 t₀) - (Γ y t₀ - Γ y₀.1 t₀)| := by ring_nf
      _ ≤ |Γ y τ - Γ y₀.1 t₀| + |Γ y t₀ - Γ y₀.1 t₀| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

private lemma abs_uIcc_sub_le {t₀ t τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t) : |τ - t₀| ≤ |t - t₀| := by
  rcases le_total t₀ t with hle | hle
  · rw [Set.uIcc_of_le hle] at hτ
    rw [abs_of_nonneg (sub_nonneg.mpr hτ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_sub_right hτ.2 t₀
  · rw [Set.uIcc_of_ge hle] at hτ
    rw [abs_sub_comm τ t₀, abs_sub_comm t t₀,
      abs_of_nonneg (sub_nonneg.mpr hτ.2), abs_of_nonneg (sub_nonneg.mpr hle)]
    exact sub_le_sub_left hτ.1 t₀

private lemma movingMoment_interior_bound {t₀ t m η₃ : ℝ} {s : ℝ → ℝ} {Γ : ℝ → ℝ → ℝ}
    (huIcc_pos : ∀ τ ∈ Set.uIcc t₀ t, 0 < τ) (hm_pos : 0 < m) (hm_le_t₀ : m ≤ s t₀)
    (hmin : ∀ τ ∈ Set.uIcc t₀ t, m ≤ s τ)
    (hΓ_deriv : ∀ τ > 0, ∀ x ∈ Set.Ioo 0 (s τ), HasDerivAt (fun r ↦ Γ x r) (1 - Γ x τ) τ)
    (hΓ_close : ∀ y ∈ Set.Icc 0 m, ∀ τ ∈ Set.uIcc t₀ t, |Γ y τ - Γ y t₀| ≤ η₃)
    (hη₃ : 0 ≤ η₃) :
    |∫ y in (0 : ℝ)..m, (y * (1 - Γ y t) - y * (1 - Γ y t₀) + (t - t₀) * (y * (1 - Γ y t₀)))| ≤
      s t₀ ^ 2 * η₃ * |t - t₀| := by
  have hs₀_pos : 0 < s t₀ := hm_pos.trans_le hm_le_t₀
  have hpt : ∀ y ∈ Set.Ioo 0 m,
      ‖y * (1 - Γ y t) - y * (1 - Γ y t₀) + (t - t₀) * (y * (1 - Γ y t₀))‖ ≤
        s t₀ * (η₃ * |t - t₀|) := by
    intro y hy
    rw [Real.norm_eq_abs]
    have hy_cc : y ∈ Set.Icc 0 m := Set.Ioo_subset_Icc_self hy
    have hG_deriv : ∀ τ ∈ Set.uIcc t₀ t, HasDerivAt (fun r ↦ 1 - Γ y r) (-(1 - Γ y τ)) τ := by
      intro τ hτ
      have hy_sτ : y ∈ Set.Ioo 0 (s τ) := ⟨hy.1, hy.2.trans_le (hmin τ hτ)⟩
      simpa using (hasDerivAt_const τ (1 : ℝ)).fun_sub (hΓ_deriv τ (huIcc_pos τ hτ) y hy_sτ)
    have hG_cont : ContinuousOn (fun τ ↦ -(1 - Γ y τ)) (Set.uIcc t₀ t) :=
      ((continuousOn_of_forall_continuousAt fun τ hτ ↦
        (hG_deriv τ hτ).continuousAt).neg).congr (fun _ _ ↦ rfl)
    have hG_ftc : ∫ τ in t₀..t, -(1 - Γ y τ) = (1 - Γ y t) - (1 - Γ y t₀) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hG_cont.intervalIntegrable
    have hG_int : (1 - Γ y t) - (1 - Γ y t₀) + (t - t₀) * (1 - Γ y t₀) =
        ∫ τ in t₀..t, (Γ y τ - Γ y t₀) := by
      have hadd := intervalIntegral.integral_add hG_cont.intervalIntegrable
        (intervalIntegrable_const (c := 1 - Γ y t₀) (a := t₀) (b := t) (μ := volume))
      rw [hG_ftc, intervalIntegral.integral_const, smul_eq_mul] at hadd
      rw [← hadd]
      exact intervalIntegral.integral_congr fun τ _ ↦ by ring
    have hG_norm : |(1 - Γ y t) - (1 - Γ y t₀) + (t - t₀) * (1 - Γ y t₀)| ≤ η₃ * |t - t₀| := by
      rw [hG_int, ← Real.norm_eq_abs]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Real.norm_eq_abs]
      exact hΓ_close y hy_cc τ (Set.uIoc_subset_uIcc hτ)
    have hF_eq : y * (1 - Γ y t) - y * (1 - Γ y t₀) + (t - t₀) * (y * (1 - Γ y t₀)) =
        y * ((1 - Γ y t) - (1 - Γ y t₀) + (t - t₀) * (1 - Γ y t₀)) := by ring
    rw [hF_eq, abs_mul, abs_of_pos hy.1]
    exact mul_le_mul (hy.2.le.trans hm_le_t₀) hG_norm (abs_nonneg _) hs₀_pos.le
  have hae : ∀ᵐ y, y ∈ Set.uIoc 0 m →
      ‖y * (1 - Γ y t) - y * (1 - Γ y t₀) + (t - t₀) * (y * (1 - Γ y t₀))‖ ≤
        s t₀ * (η₃ * |t - t₀|) := by
    rw [Set.uIoc_of_le hm_pos.le]
    filter_upwards [volume.ae_ne m] with y hy_ne hy_mem
    exact hpt y ⟨hy_mem.1, lt_of_le_of_ne hy_mem.2 hy_ne⟩
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hm_pos] at hnorm
  have hm_mul : s t₀ * (η₃ * |t - t₀|) * m ≤ s t₀ ^ 2 * η₃ * |t - t₀| := by
    have h1 : s t₀ * (η₃ * |t - t₀|) * m ≤ s t₀ * (η₃ * |t - t₀|) * s t₀ :=
      mul_le_mul_of_nonneg_left hm_le_t₀ (by positivity)
    have h2 : s t₀ * (η₃ * |t - t₀|) * s t₀ = s t₀ ^ 2 * η₃ * |t - t₀| := by ring
    exact h1.trans_eq h2
  exact hnorm.trans hm_mul

private lemma movingMoment_boundary_diff_bound {m s_t s₀ η₂ M_s dt : ℝ} {Ft F₀ : ℝ → ℝ}
    (hmt : m ≤ s_t) (hms₀ : m ≤ s₀) (hFt : ∀ y ∈ Set.uIoc m s_t, |Ft y - s₀| ≤ η₂)
    (hF₀ : ∀ y ∈ Set.uIoc m s₀, |F₀ y - s₀| ≤ η₂)
    (hmt_bd : s_t - m ≤ 2 * M_s * dt) (hms₀_bd : s₀ - m ≤ M_s * dt) (hη₂ : 0 ≤ η₂) :
    |(∫ y in m..s_t, (Ft y - s₀)) - ∫ y in m..s₀, (F₀ y - s₀)| ≤ 3 * M_s * η₂ * dt := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := s_t)
    (f := fun y ↦ Ft y - s₀) fun y hy ↦ by rw [Real.norm_eq_abs]; exact hFt y hy
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := s₀)
    (f := fun y ↦ F₀ y - s₀) fun y hy ↦ by rw [Real.norm_eq_abs]; exact hF₀ y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hmt)] at h1
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hms₀)] at h2
  have hsum : (s_t - m) + (s₀ - m) ≤ 3 * M_s * dt := by linarith only [hmt_bd, hms₀_bd]
  calc
    |(∫ y in m..s_t, (Ft y - s₀)) - ∫ y in m..s₀, (F₀ y - s₀)| ≤
        |∫ y in m..s_t, (Ft y - s₀)| + |∫ y in m..s₀, (F₀ y - s₀)| := abs_sub _ _
    _ ≤ η₂ * (s_t - m) + η₂ * (s₀ - m) := add_le_add h1 h2
    _ = η₂ * ((s_t - m) + (s₀ - m)) := by ring
    _ ≤ η₂ * (3 * M_s * dt) := mul_le_mul_of_nonneg_left hsum hη₂
    _ = 3 * M_s * η₂ * dt := by ring

private lemma movingMoment_tail_bound {t₀ t m s₀ M₀ M_s δ ε : ℝ} {F₀ : ℝ → ℝ}
    (hm_pos : 0 < m) (hm_le : m ≤ s₀) (hM₀_nonneg : 0 ≤ M₀)
    (hM₀ : ∀ y ∈ Set.Icc 0 s₀, |F₀ y| ≤ M₀) (hm_bd : s₀ - m ≤ M_s * |t - t₀|)
    (hM_s : 0 < M_s) (ht_dist : |t - t₀| < δ) (hδ_M₀ : δ ≤ ε / (4 * (M_s * M₀ + 1)))
    (hε : 0 < ε) :
    |(t - t₀) * ∫ y in m..s₀, F₀ y| ≤ (ε / 4) * |t - t₀| := by
  have hnorm : |∫ y in m..s₀, F₀ y| ≤ M₀ * (s₀ - m) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := m) (b := s₀)
      (C := M₀) (f := F₀) fun y hy ↦ by
        rw [Set.uIoc_of_le hm_le] at hy
        rw [Real.norm_eq_abs]
        exact hM₀ y ⟨hm_pos.le.trans hy.1.le, hy.2⟩
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hm_le)] at h
  have hsm : M₀ * (s₀ - m) ≤ ε / 4 := by
    have h1 : M₀ * (s₀ - m) ≤ M₀ * (M_s * |t - t₀|) :=
      mul_le_mul_of_nonneg_left hm_bd hM₀_nonneg
    have h2 : M₀ * (M_s * |t - t₀|) ≤ M₀ * (M_s * δ) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht_dist.le hM_s.le) hM₀_nonneg
    have h3 : M₀ * (M_s * δ) ≤ ε / 4 := by
      have hδ' := mul_le_mul_of_nonneg_left hδ_M₀ (by positivity : 0 ≤ M_s * M₀)
      calc
        M₀ * (M_s * δ) = M_s * M₀ * δ := by ring
        _ ≤ M_s * M₀ * (ε / (4 * (M_s * M₀ + 1))) := hδ'
        _ ≤ ε / 4 := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith only [hε, hM_s, hM₀_nonneg]
    exact h1.trans (h2.trans h3)
  rw [abs_mul]
  calc
    |t - t₀| * |∫ y in m..s₀, F₀ y| ≤ |t - t₀| * (ε / 4) :=
      mul_le_mul_of_nonneg_left (hnorm.trans hsm) (abs_nonneg _)
    _ = (ε / 4) * |t - t₀| := mul_comm _ _

private lemma movingMoment_boundary_terms_bound {t₀ t m M_s δ δ₂ η₂ ε : ℝ}
    {s : ℝ → ℝ} {F : ℝ → ℝ → ℝ} {Q : Set (ℝ × ℝ)}
    (hm_le_t : m ≤ s t) (hm_le_t₀ : m ≤ s t₀)
    (hQ_t : ∀ y ∈ Set.Icc m (s t), (y, t) ∈ Q)
    (hQ_t₀ : ∀ y ∈ Set.Icc m (s t₀), (y, t₀) ∈ Q)
    (hs_t_bd : |s t - s t₀| ≤ M_s * |t - t₀|)
    (hm_t₀_bd : s t₀ - m ≤ M_s * |t - t₀|) (hm_t_bd : s t - m ≤ 2 * M_s * |t - t₀|)
    (hM_s : 0 < M_s) (ht_dist : |t - t₀| < δ)
    (hδ_δ₂_div : δ ≤ δ₂ / (M_s + 1)) (hδ_δ₂ : δ ≤ δ₂) (hδ₂_pos : 0 < δ₂)
    (hδ₂ : ∀ q ∈ Q, dist q (s t₀, t₀) < δ₂ → |F q.1 q.2 - s t₀| < η₂)
    (hη₂ : 0 ≤ η₂) (hη₂_bnd : 3 * M_s * η₂ ≤ ε / 4) :
    |(∫ y in m..(s t), (F y t - s t₀)) - ∫ y in m..(s t₀), (F y t₀ - s t₀)| ≤
      (ε / 4) * |t - t₀| := by
  have hM_s_lt : M_s * |t - t₀| < δ₂ := by
    have h1 : M_s * |t - t₀| < M_s * δ := mul_lt_mul_of_pos_left ht_dist hM_s
    have h2 : M_s * δ ≤ M_s * (δ₂ / (M_s + 1)) := mul_le_mul_of_nonneg_left hδ_δ₂_div hM_s.le
    have h3 : M_s * (δ₂ / (M_s + 1)) < δ₂ := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith only [hδ₂_pos, hM_s]
    exact h1.trans_le (h2.trans h3.le)
  have hFt_bnd : ∀ y ∈ Set.uIoc m (s t), |F y t - s t₀| ≤ η₂ := by
    intro y hy
    rw [Set.uIoc_of_le hm_le_t] at hy
    have hy_t₀ : |y - s t₀| ≤ M_s * |t - t₀| := by
      have hst_bnd := abs_le.mp hs_t_bd
      rw [abs_le]
      constructor <;> linarith only [hy.1, hy.2, hm_t₀_bd, hst_bnd.1, hst_bnd.2]
    have hd : dist (y, t) (s t₀, t₀) < δ₂ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      exact ⟨hy_t₀.trans_lt hM_s_lt, ht_dist.trans_le hδ_δ₂⟩
    exact (hδ₂ (y, t) (hQ_t y ⟨hy.1.le, hy.2⟩) hd).le
  have hFt₀_bnd : ∀ y ∈ Set.uIoc m (s t₀), |F y t₀ - s t₀| ≤ η₂ := by
    intro y hy
    rw [Set.uIoc_of_le hm_le_t₀] at hy
    have hy_t₀ : |y - s t₀| ≤ M_s * |t - t₀| := by
      rw [abs_le]
      constructor <;> linarith only [hy.1, hy.2, hm_t₀_bd]
    have hd : dist (y, t₀) (s t₀, t₀) < δ₂ := by
      simpa [Prod.dist_eq, Real.dist_eq, hδ₂_pos] using hy_t₀.trans_lt hM_s_lt
    exact (hδ₂ (y, t₀) (hQ_t₀ y ⟨hy.1.le, hy.2⟩) hd).le
  have h3 := movingMoment_boundary_diff_bound hm_le_t hm_le_t₀ hFt_bnd hFt₀_bnd
    hm_t_bd hm_t₀_bd hη₂
  exact h3.trans (mul_le_mul_of_nonneg_right hη₂_bnd (abs_nonneg _))

private lemma movingMoment_secant_bound {s : ℝ → ℝ} {t₀ s' η₁ δ₁ : ℝ}
    (hδ₁ : ∀ y ∈ Metric.ball t₀ δ₁, ‖s y - s t₀ - (y - t₀) • s'‖ ≤ η₁ * ‖y - t₀‖)
    (hη₁_le : η₁ ≤ 1) {t τ : ℝ} (hτ_ball : τ ∈ Metric.ball t₀ δ₁)
    (hτ_sub : |τ - t₀| ≤ |t - t₀|) :
    |s τ - s t₀| ≤ (|s'| + 1) * |t - t₀| := by
  have hlin := hδ₁ τ hτ_ball
  simp only [Real.norm_eq_abs, smul_eq_mul] at hlin
  have hle1 : |s τ - s t₀| ≤ (|s'| + 1) * |τ - t₀| := by
    calc
      |s τ - s t₀| = |(s τ - s t₀ - (τ - t₀) * s') + (τ - t₀) * s'| := by ring_nf
      _ ≤ |s τ - s t₀ - (τ - t₀) * s'| + |(τ - t₀) * s'| := abs_add_le _ _
      _ ≤ η₁ * |τ - t₀| + |τ - t₀| * |s'| := by rw [abs_mul]; exact add_le_add hlin le_rfl
      _ ≤ 1 * |τ - t₀| + |τ - t₀| * |s'| := by gcongr
      _ = (|s'| + 1) * |τ - t₀| := by ring
  exact hle1.trans (mul_le_mul_of_nonneg_left hτ_sub (by positivity))

private lemma movingMoment_linear_error_bound {s : ℝ → ℝ} {t₀ s' η₁ δ₁ t ε : ℝ}
    (hs₀_pos : 0 < s t₀) (hε : 0 < ε) (hη₁_le : η₁ ≤ ε / (4 * (s t₀ + 1)))
    (hδ₁ : ∀ y ∈ Metric.ball t₀ δ₁, ‖s y - s t₀ - (y - t₀) • s'‖ ≤ η₁ * ‖y - t₀‖)
    (ht_ball : t ∈ Metric.ball t₀ δ₁) :
    |s t₀ * (s t - s t₀ - (t - t₀) * s')| ≤ (ε / 4) * |t - t₀| := by
  have hlin := hδ₁ t ht_ball
  simp only [Real.norm_eq_abs, smul_eq_mul] at hlin
  have hη₁_bnd : s t₀ * η₁ ≤ ε / 4 := by
    have h1 : s t₀ * η₁ ≤ s t₀ * (ε / (4 * (s t₀ + 1))) :=
      mul_le_mul_of_nonneg_left hη₁_le hs₀_pos.le
    refine h1.trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith only [hε, hs₀_pos]
  rw [abs_mul, abs_of_pos hs₀_pos]
  exact (mul_le_mul_of_nonneg_left hlin hs₀_pos.le).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη₁_bnd (abs_nonneg _))

/-- Moving-domain Leibniz rule for the moment `t ↦ ∫ y in 0..(s t), y * (1 - Γ y t)` at `t₀ > 0`,
without requiring monotonicity of `s`. -/
theorem hasDerivAt_movingMoment {t₀ s' : ℝ} {s : ℝ → ℝ} {Γ : ℝ → ℝ → ℝ}
    (ht₀ : 0 < t₀) (hs_cont : ContinuousOn s (Set.Ioi 0))
    (hs_pos : ∀ t > 0, 0 < s t) (hs_deriv : HasDerivAt s s' t₀)
    (hΓ_cont : ContinuousOn (Function.uncurry Γ)
      {q : ℝ × ℝ | 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2})
    (hΓ_bc : Γ (s t₀) t₀ = 0)
    (hΓ_deriv : ∀ t > 0, ∀ x ∈ Set.Ioo 0 (s t), HasDerivAt (fun τ ↦ Γ x τ) (1 - Γ x t) t) :
    HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..(s t), y * (1 - Γ y t))
      (s t₀ * s' - ∫ y in (0 : ℝ)..(s t₀), y * (1 - Γ y t₀)) t₀ := by
  let Q : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ 0 ≤ q.1 ∧ q.1 ≤ s q.2}
  let F : ℝ → ℝ → ℝ := fun y t ↦ y * (1 - Γ y t)
  let I : ℝ → ℝ := fun t ↦ ∫ y in (0 : ℝ)..(s t), F y t
  let L : ℝ := s t₀ * s' - I t₀
  have hF_cont : ContinuousOn (Function.uncurry F) Q :=
    continuousOn_fst.mul (continuousOn_const.sub hΓ_cont)
  have hq₀ : (s t₀, t₀) ∈ Q := ⟨ht₀, (hs_pos t₀ ht₀).le, le_rfl⟩
  have hF_q₀ : F (s t₀) t₀ = s t₀ := by simp [F, hΓ_bc]
  have hF_slice_cont : ∀ {t : ℝ}, 0 < t → ContinuousOn (fun y ↦ F y t) (Set.Icc 0 (s t)) :=
    fun ht ↦ hF_cont.comp (continuousOn_id.prodMk continuousOn_const) (fun _ hy ↦ ⟨ht, hy.1, hy.2⟩)
  have hs₀_pos : 0 < s t₀ := hs_pos t₀ ht₀
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF_slice_cont ht₀)
  set M₀ : ℝ := max B₀ 0
  have hM₀_nonneg : 0 ≤ M₀ := le_max_right _ _
  have hM₀ : ∀ y ∈ Set.Icc 0 (s t₀), |F y t₀| ≤ M₀ :=
    fun y hy ↦ (hB₀ y hy).trans (le_max_left _ _)
  refine HasDerivAt.of_isLittleO (Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_)
  set M_s : ℝ := |s'| + 1
  have hM_s : 0 < M_s := by positivity
  set η₁ : ℝ := min 1 (ε / (4 * (s t₀ + 1)))
  have hη₁ : 0 < η₁ := lt_min one_pos (by positivity)
  set η₂ : ℝ := ε / (4 * (3 * M_s + 1))
  have hη₂ : 0 < η₂ := by positivity
  set η₃ : ℝ := ε / (4 * (s t₀ ^ 2 + 1))
  have hη₃ : 0 < η₃ := by positivity
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (Asymptotics.isLittleO_iff.mp hs_deriv.isLittleO hη₁)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hF_cont (s t₀, t₀) hq₀)
    η₂ hη₂
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := exists_delta_uncurry_sub_lt (Q := Q)
    (fun y hy ↦ ⟨ht₀, hy.1, hy.2⟩) hΓ_cont hs₀_pos.le hη₃
  set δ : ℝ := min (min (t₀ / 2) δ₁)
    (min (min (δ₂ / (M_s + 1)) δ₂) (min δ₃ (ε / (4 * (M_s * M₀ + 1)))))
  have hδ_pos : 0 < δ := by positivity
  refine Metric.eventually_nhds_iff_ball.mpr ⟨δ, hδ_pos, fun t ht ↦ ?_⟩
  have ht_dist : |t - t₀| < δ := by simpa [Real.dist_eq] using ht
  have hδ_t₀ : δ ≤ t₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_δ₂_div : δ ≤ δ₂ / (M_s + 1) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ_δ₂ : δ ≤ δ₂ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ_δ₃ : δ ≤ δ₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_M₀ : δ ≤ ε / (4 * (M_s * M₀ + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht_pos : 0 < t := by linarith only [ht₀, (abs_lt.mp (ht_dist.trans_le hδ_t₀)).1]
  have huIcc_pos : ∀ τ ∈ Set.uIcc t₀ t, 0 < τ := fun τ hτ ↦
    Set.ordConnected_Ioi.uIcc_subset ht₀ ht_pos hτ
  have huIcc_ball : ∀ τ ∈ Set.uIcc t₀ t, |τ - t₀| < δ := fun τ hτ ↦
    (abs_uIcc_sub_le hτ).trans_lt ht_dist
  have hs_lip : ∀ τ ∈ Set.uIcc t₀ t, |s τ - s t₀| ≤ M_s * |t - t₀| := fun τ hτ ↦
    movingMoment_secant_bound hδ₁ (min_le_left _ _)
      (by rw [Metric.mem_ball, Real.dist_eq]; exact (huIcc_ball τ hτ).trans_le hδ_δ₁)
      (abs_uIcc_sub_le hτ)
  obtain ⟨τ_min, hτ_min_mem, hτ_min⟩ := isCompact_uIcc.exists_isMinOn
    ⟨t₀, Set.left_mem_uIcc⟩ (hs_cont.mono fun τ hτ ↦ huIcc_pos τ hτ)
  set m : ℝ := s τ_min
  have hm_pos : 0 < m := hs_pos τ_min (huIcc_pos τ_min hτ_min_mem)
  have hm_le_t₀ : m ≤ s t₀ := hτ_min Set.left_mem_uIcc
  have hm_le_t : m ≤ s t := hτ_min Set.right_mem_uIcc
  have hm_t₀_bound : s t₀ - m ≤ M_s * |t - t₀| := by
    have h := hs_lip τ_min hτ_min_mem
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm_le_t₀)] at h
  have hm_t_bound : s t - m ≤ 2 * M_s * |t - t₀| := by
    have h1 := hs_lip t Set.right_mem_uIcc
    have h2 : |s t - m| ≤ |s t - s t₀| + |s t₀ - m| := by
      calc
        |s t - m| = |(s t - s t₀) + (s t₀ - m)| := by ring_nf
        _ ≤ |s t - s t₀| + |s t₀ - m| := abs_add_le _ _
    rw [abs_of_nonneg (sub_nonneg.mpr hm_le_t), abs_of_nonneg (sub_nonneg.mpr hm_le_t₀)] at h2
    linarith only [h1, h2, hm_t₀_bound]
  have h0m_Ft : IntervalIntegrable (fun y ↦ F y t) volume 0 m :=
    ((hF_slice_cont ht_pos).mono (Set.Icc_subset_Icc_right hm_le_t)).intervalIntegrable_of_Icc
      hm_pos.le
  have h0m_Ft₀ : IntervalIntegrable (fun y ↦ F y t₀) volume 0 m :=
    ((hF_slice_cont ht₀).mono (Set.Icc_subset_Icc_right hm_le_t₀)).intervalIntegrable_of_Icc
      hm_pos.le
  have hmst_Ft : IntervalIntegrable (fun y ↦ F y t) volume m (s t) :=
    ((hF_slice_cont ht_pos).mono (Set.Icc_subset_Icc_left hm_pos.le)).intervalIntegrable_of_Icc
      hm_le_t
  have hmst₀_Ft₀ : IntervalIntegrable (fun y ↦ F y t₀) volume m (s t₀) :=
    ((hF_slice_cont ht₀).mono (Set.Icc_subset_Icc_left hm_pos.le)).intervalIntegrable_of_Icc
      hm_le_t₀
  have h_split_t : I t = (∫ y in (0 : ℝ)..m, F y t) + ∫ y in m..(s t), F y t :=
    (intervalIntegral.integral_add_adjacent_intervals h0m_Ft hmst_Ft).symm
  have h_split_t₀ : I t₀ = (∫ y in (0 : ℝ)..m, F y t₀) + ∫ y in m..(s t₀), F y t₀ :=
    (intervalIntegral.integral_add_adjacent_intervals h0m_Ft₀ hmst₀_Ft₀).symm
  set p1 : ℝ := ∫ y in (0 : ℝ)..m, (F y t - F y t₀ + (t - t₀) * F y t₀)
  set p2 : ℝ := (t - t₀) * ∫ y in m..(s t₀), F y t₀
  set p3 : ℝ := (∫ y in m..(s t), (F y t - s t₀)) - ∫ y in m..(s t₀), (F y t₀ - s t₀)
  set p4 : ℝ := s t₀ * (s t - s t₀ - (t - t₀) * s')
  have hdecomp : I t - I t₀ - (t - t₀) * L = p1 + p2 + p3 + p4 := by
    have hp1 : p1 = (∫ y in (0 : ℝ)..m, F y t) - (∫ y in (0 : ℝ)..m, F y t₀) +
        (t - t₀) * ∫ y in (0 : ℝ)..m, F y t₀ := by
      dsimp only [p1]
      rw [intervalIntegral.integral_add (h0m_Ft.sub h0m_Ft₀) (h0m_Ft₀.const_mul (t - t₀)),
        intervalIntegral.integral_sub h0m_Ft h0m_Ft₀, intervalIntegral.integral_const_mul]
    have hp3 : p3 = (∫ y in m..(s t), F y t) - (∫ y in m..(s t₀), F y t₀) -
        (s t - s t₀) * s t₀ := by
      dsimp only [p3]
      rw [intervalIntegral.integral_sub hmst_Ft intervalIntegrable_const,
        intervalIntegral.integral_sub hmst₀_Ft₀ intervalIntegrable_const,
        intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
      ring
    rw [hp1, hp3]
    dsimp only [p2, p4, L]
    rw [h_split_t, h_split_t₀]
    ring
  have hp1_bound : |p1| ≤ (ε / 4) * |t - t₀| := by
    have hΓ_close : ∀ y ∈ Set.Icc 0 m, ∀ τ ∈ Set.uIcc t₀ t, |Γ y τ - Γ y t₀| ≤ η₃ := by
      intro y hy τ hτ
      have hy_cc : y ∈ Set.Icc 0 (s t₀) := ⟨hy.1, hy.2.trans hm_le_t₀⟩
      have hq : (y, τ) ∈ Q := ⟨huIcc_pos τ hτ, hy.1, hy.2.trans (hτ_min hτ)⟩
      exact (hδ₃ y hy_cc τ ((huIcc_ball τ hτ).trans_le hδ_δ₃) hq).le
    have h1 := movingMoment_interior_bound huIcc_pos hm_pos hm_le_t₀ hτ_min hΓ_deriv hΓ_close
      hη₃.le
    have hη₃_bnd : s t₀ ^ 2 * η₃ ≤ ε / 4 := by
      dsimp only [η₃]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hε]
    exact h1.trans (mul_le_mul_of_nonneg_right hη₃_bnd (abs_nonneg _))
  have hp2_bound : |p2| ≤ (ε / 4) * |t - t₀| :=
    movingMoment_tail_bound hm_pos hm_le_t₀ hM₀_nonneg hM₀ hm_t₀_bound hM_s ht_dist hδ_M₀ hε
  have hp3_bound : |p3| ≤ (ε / 4) * |t - t₀| := by
    have hδ₂' : ∀ q ∈ Q, dist q (s t₀, t₀) < δ₂ → |F q.1 q.2 - s t₀| < η₂ := by
      intro q hq hd
      have h := hδ₂ hq hd
      simp only [Real.dist_eq, Function.uncurry_apply_pair, hF_q₀] at h
      exact h
    have hη₂_bnd : 3 * M_s * η₂ ≤ ε / 4 := by
      dsimp only [η₂]
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith only [hε, hM_s]
    exact movingMoment_boundary_terms_bound (Q := Q) hm_le_t hm_le_t₀
      (fun y hy ↦ ⟨ht_pos, hm_pos.le.trans hy.1, hy.2⟩)
      (fun y hy ↦ ⟨ht₀, hm_pos.le.trans hy.1, hy.2⟩)
      (hs_lip t Set.right_mem_uIcc) hm_t₀_bound hm_t_bound hM_s ht_dist
      hδ_δ₂_div hδ_δ₂ hδ₂_pos hδ₂' hη₂.le hη₂_bnd
  have hp4_bound : |p4| ≤ (ε / 4) * |t - t₀| :=
    movingMoment_linear_error_bound hs₀_pos hε (min_le_right _ _) hδ₁
      (by rw [Metric.mem_ball, Real.dist_eq]; exact ht_dist.trans_le hδ_δ₁)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, hdecomp]
  calc
    |p1 + p2 + p3 + p4| ≤ |p1 + p2 + p3| + |p4| := abs_add_le _ _
    _ ≤ (|p1 + p2| + |p3|) + |p4| := by gcongr; exact abs_add_le _ _
    _ ≤ ((|p1| + |p2|) + |p3|) + |p4| := by gcongr; exact abs_add_le _ _
    _ ≤ (((ε / 4) * |t - t₀| + (ε / 4) * |t - t₀|) + (ε / 4) * |t - t₀|) +
        (ε / 4) * |t - t₀| := by gcongr
    _ = ε * |t - t₀| := by ring

/-! ### First-order hydration ODE -/

/-- Unique closed-form solution of `g' = 1 - g` on `(h₀, ∞)` with `g h₀ = 0` and right
continuity at `h₀`. -/
theorem eq_one_sub_exp_sub_of_ode {h₀ : ℝ} {g : ℝ → ℝ}
    (hg_cont : ContinuousWithinAt g (Set.Ici h₀) h₀) (hg₀ : g h₀ = 0)
    (hg_deriv : ∀ t > h₀, HasDerivAt g (1 - g t) t) :
    ∀ t ≥ h₀, g t = 1 - Real.exp (h₀ - t) := by
  intro t ht
  let Φ : ℝ → ℝ := fun τ ↦ Real.exp τ * (g τ - 1)
  have hΦ_cont : ContinuousOn Φ (Set.Icc h₀ t) := by
    intro τ hτ
    rcases eq_or_lt_of_le hτ.1 with rfl | hτ_gt
    · exact (Real.continuous_exp.continuousAt.continuousWithinAt).mul
        ((hg_cont.mono Set.Icc_subset_Ici_self).sub continuousWithinAt_const)
    · exact ((Real.continuous_exp.continuousAt).mul
        ((hg_deriv τ hτ_gt).continuousAt.sub continuousAt_const)).continuousWithinAt
  have hΦ_deriv : ∀ τ ∈ Set.Ioo h₀ t, HasDerivAt Φ 0 τ := by
    intro τ hτ
    have h := (Real.hasDerivAt_exp τ).mul ((hg_deriv τ hτ.1).sub_const 1)
    convert h using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hΦ_cont hΦ_deriv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hftc
  have hΦ₀ : Φ h₀ = -Real.exp h₀ := by simp [Φ, hg₀]
  have hΦt : Real.exp t * (g t - 1) = -Real.exp h₀ := by
    change Φ t = -Real.exp h₀
    linarith [hftc, hΦ₀]
  have hexp : Real.exp (h₀ - t) = Real.exp h₀ / Real.exp t := Real.exp_sub h₀ t
  have hpos : 0 < Real.exp t := Real.exp_pos t
  have hgt1 : g t - 1 = -Real.exp (h₀ - t) := by
    rw [hexp]
    field_simp
    linarith
  linarith

end Papers.arxiv_2608_20189
