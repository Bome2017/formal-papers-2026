module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
El Mahdi Khribch and Badr-Eddine Chérief-Abdellatif,
"Convex Order Comparisons for Sub-Gamma Random Variables",
arXiv:2609.02398 (2026-09-02), https://arxiv.org/abs/2609.02398v1.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors or copyright holders is implied.
See README.md. -/

public import PaperLib.Probability.ConvexOrder.IntegratedSurvival

import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Stieltjes

/-!
# One-Dimensional Convex Order, Stop-Loss Reflection, and Compensated Hinge Representation

This module formalizes the one-dimensional convex-order and compensated-hinge infrastructure
for `arXiv:2609.02398v1`:

1. Supporting affine tangent bounds (`convexOn_support_le_of_rightDeriv`), global affine minorants
   (`convexOn_exists_affine_le`), equivalence between `IsConvexOrderLe` and the extended-sense
   convex order (`Integrable f ν → Integrable f μ ∧ ∫ f ∂μ ≤ ∫ f ∂ν`), the stop-loss
   characterization (`prop:hinge`), sign-flip closure, and the reflection identity (`eqn:flip`)
   for `callPriceMeasure`.
2. The Stieltjes function of the right derivative `t ↦ derivWithin f (Set.Ioi t) t`, its
   left-limit identification with the left derivative, the compensated hinge measure representation
   (`eqn:hinge`) of every convex function `f : ℝ → ℝ`, and strict integral comparison from strict
   pointwise stop-loss dominance on non-affine convex test functions (used in `cor:noextremal`).

## Main declarations

* `convexOn_support_le_of_rightDeriv`, `convexOn_exists_affine_le`,
  `isConvexOrderLe_iff_extended`,
  `isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le`,
  `isConvexOrderLe_map_neg`, `callPriceMeasure_map_neg_eq`
* `rightDerivStieltjes`, `rightDerivStieltjes_def`,
  `rightDerivStieltjes_apply`, `leftLim_rightDerivStieltjes`,
  `convexOn_hinge_representation`,
  `integral_lt_of_callPriceMeasure_lt_of_not_affine`

## Source correspondence

Read against `sections/results_sg.tex` and
`sections/app_se.tex` (`arXiv:2609.02398v1`):

* `\label{eqn:cxdef}`: `convexOn_exists_affine_le`, `isConvexOrderLe_iff_extended`.
* `\label{prop:hinge}`: `isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le`.
* `\label{eqn:flip}`: `isConvexOrderLe_map_neg`, `callPriceMeasure_map_neg_eq`.
* `\label{eqn:hinge}`: `rightDerivStieltjes`, `leftLim_rightDerivStieltjes`,
  `convexOn_hinge_representation`.
* Strict expectation comparison in the proof of `\label{cor:noextremal}`:
  `integral_lt_of_callPriceMeasure_lt_of_not_affine`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2609_02398

/-! ### Affine minorants, extended convex order, and stop-loss reflection -/

section AffineMinorantAndExtendedOrder

/-- Right-derivative supporting affine tangent lower bound for a convex function on `ℝ`:
for all `t x : ℝ`, `f t + derivWithin f (Set.Ioi t) t * (x - t) ≤ f x`. -/
theorem convexOn_support_le_of_rightDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (t x : ℝ) : f t + derivWithin f (Set.Ioi t) t * (x - t) ≤ f x := by
  rcases lt_trichotomy x t with hxt | rfl | htx
  · have hsl := (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hxt).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxt)] at hsl
    linarith
  · simp
  · have hsl := hf.rightDeriv_le_slope_of_mem_interior (x := t) (y := x) (by simp) trivial htx
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htx)] at hsl
    linarith

private lemma convexOn_support_le_of_leftDeriv {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (t x : ℝ) : f t + derivWithin f (Set.Iio t) t * (x - t) ≤ f x := by
  rcases lt_trichotomy x t with hxt | rfl | htx
  · have hsl := hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hxt
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxt)] at hsl
    linarith
  · simp
  · have hsl := (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans
      (hf.rightDeriv_le_slope_of_mem_interior (x := t) (y := x) (by simp) trivial htx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr htx)] at hsl
    linarith

/-- Every convex function `f : ℝ → ℝ` on `Set.univ` admits a global affine minorant
`x ↦ a * x + b ≤ f x`. -/
theorem convexOn_exists_affine_le {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ a b : ℝ, ∀ x : ℝ, a * x + b ≤ f x := by
  refine ⟨derivWithin f (Set.Ioi 0) 0, f 0, fun x ↦ ?_⟩
  have h := convexOn_support_le_of_rightDeriv hf 0 x
  linarith

private lemma tendsto_finset_sup'_atTop {u : ℕ → ℝ} {b : ℝ}
    (hle : ∀ i, u i ≤ b) (hsup : (⨆ i, u i) = b) :
    Tendsto (fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u)
      atTop (𝓝 b) := by
  let S : ℕ → ℝ := fun N ↦ (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one u
  have hmono : Monotone S := fun _ _ hMN ↦
    Finset.sup'_mono u (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one
  refine tendsto_atTop_isLUB hmono ⟨?_, fun c hc ↦ ?_⟩
  · rintro _ ⟨N, rfl⟩
    exact (Finset.sup'_le_iff Finset.nonempty_range_add_one u).mpr fun i _ ↦ hle i
  · rw [← hsup]
    exact ciSup_le fun i ↦
      (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_self i))).trans
        (hc (Set.mem_range_self i))

/-- Extended-sense characterization of `IsConvexOrderLe` for probability measures on `ℝ`:
`IsConvexOrderLe μ ν` holds if and only if both measures have integrable identity and, for every
convex `f : ℝ → ℝ` that is `ν`-integrable, `f` is also `μ`-integrable and
`∫ x, f x ∂μ ≤ ∫ y, f y ∂ν`. -/
theorem isConvexOrderLe_iff_extended {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧
        ∀ f : ℝ → ℝ, ConvexOn ℝ Set.univ f → Integrable f ν →
          Integrable f μ ∧ ∫ x, f x ∂μ ≤ ∫ y, f y ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, fun f hf hfν ↦ ?_⟩,
    fun ⟨hμ, hν, hext⟩ ↦ isConvexOrderLe_iff.mpr ⟨hμ, hν, fun f hf _ hfν ↦ (hext f hf hfν).2⟩⟩
  obtain ⟨a, b, haff⟩ := convexOn_exists_affine_le hf
  have haff_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ -(a * x + b)) :=
    ⟨convex_univ, fun x _ y _ s t _ _ hst ↦ by
      simp only [smul_eq_mul]
      have : s * -(a * x + b) + t * -(a * y + b) = -(a * (s * x + t * y) + (s + t) * b) := by ring
      rw [this, hst, one_mul]⟩
  let g : ℝ → ℝ := fun x ↦ f x - (a * x + b)
  have hg_conv : ConvexOn ℝ Set.univ g :=
    ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ by
      have hf2 := hf.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
      have ha2 := haff_conv.2 (Set.mem_univ x) (Set.mem_univ y) hs ht hst
      simp only [smul_eq_mul] at hf2 ha2 ⊢
      dsimp only [g]
      linarith⟩
  have hg_nonneg : ∀ x : ℝ, 0 ≤ g x := fun x ↦ sub_nonneg.mpr (haff x)
  have hg_cont : Continuous g := continuousOn_univ.mp (hg_conv.continuousOn isOpen_univ)
  have haff_int : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable id ξ → Integrable (fun x : ℝ ↦ a * x + b) ξ := fun ξ _ hξ ↦
    (hξ.const_mul a).add (integrable_const b)
  have hgν : Integrable g ν := hfν.sub (haff_int ν h.integrable_right)
  obtain ⟨L, U, hle, hsup⟩ := hg_conv.real_univ_sSup_of_nat_affine_eq hg_cont.lowerSemicontinuous
  let s_N : ℕ → ℝ → ℝ := fun N x ↦
    (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun i ↦ U i + L i x)
  let h_N : ℕ → ℝ → ℝ := fun N x ↦ max 0 (s_N N x)
  have hs_conv : ∀ N, ConvexOn ℝ Set.univ (s_N N) := fun N ↦
    convexOn_finset_sup'_affine _ _ U L
  have hh_conv : ∀ N, ConvexOn ℝ Set.univ (h_N N) := fun N ↦
    (convexOn_const 0 convex_univ).sup (hs_conv N)
  have hs_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (s_N N) :=
    fun N ↦ lipschitzWith_finset_sup'_affine _ _ U L
  have hh_lip : ∀ N, LipschitzWith
      ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦ ‖L i‖₊) (h_N N) :=
    fun N ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      simp only [h_N, Real.dist_eq]
      exact (abs_max_sub_max_le_max 0 (s_N N x) 0 (s_N N y)).trans
        (max_le (by simp only [sub_self, abs_zero]; positivity)
          (by simpa only [Real.dist_eq] using (hs_lip N).dist_le_mul x y))
  have hh_le : ∀ N x, h_N N x ≤ g x := fun N x ↦
    max_le (hg_nonneg x) ((Finset.sup'_le_iff Finset.nonempty_range_add_one _).mpr
      fun i _ ↦ by
        have hix : L i x + U i ≤ g x := hle i x
        linarith)
  have hh_mono : ∀ x, Monotone (fun N ↦ h_N N x) := fun x _ _ hMN ↦
    max_le_max_left 0 (Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right hMN 1))
      Finset.nonempty_range_add_one)
  have hh_tendsto : ∀ x, Tendsto (fun N ↦ h_N N x) atTop (𝓝 (g x)) := fun x ↦ by
    have hle_x : ∀ i, U i + L i x ≤ g x := fun i ↦ by
      have hix : L i x + U i ≤ g x := hle i x
      linarith
    have hsup_x : (⨆ i, U i + L i x) = g x := by
      have hx := congrFun hsup x
      simpa only [iSup_apply, Pi.add_apply, Function.const_apply, add_comm (U _)] using hx
    have hs_tend := tendsto_finset_sup'_atTop hle_x hsup_x
    have hmax := tendsto_const_nhds (x := (0 : ℝ)).max hs_tend
    simpa only [h_N, max_eq_right (hg_nonneg x)] using hmax
  have hh_bound : ∀ N, ∫⁻ x, ENNReal.ofReal (h_N N x) ∂μ ≤ ENNReal.ofReal (∫ y, g y ∂ν) := by
    intro N
    have hhμ : Integrable (h_N N) μ :=
      integrable_of_lipschitzWith_of_integrable_id h.integrable_left (hh_lip N)
    have hhν : Integrable (h_N N) ν :=
      integrable_of_lipschitzWith_of_integrable_id h.integrable_right (hh_lip N)
    rw [← ofReal_integral_eq_lintegral_ofReal hhμ (ae_of_all _ fun x ↦ le_max_left 0 _)]
    exact ENNReal.ofReal_le_ofReal ((h.integral_le (hh_conv N) hhμ hhν).trans
      (integral_mono hhν hgν (hh_le N)))
  have hl_tend : Tendsto (fun N ↦ ∫⁻ x, ENNReal.ofReal (h_N N x) ∂μ) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (g x) ∂μ)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun N ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hh_lip N).continuous.measurable.aemeasurable)
      (ae_of_all _ fun x _ _ hMN ↦ ENNReal.ofReal_le_ofReal (hh_mono x hMN))
      (ae_of_all _ fun x ↦ ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hh_tendsto x))
  have hgμ_ne_top : ∫⁻ x, ENNReal.ofReal (g x) ∂μ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      (le_of_tendsto hl_tend (Eventually.of_forall hh_bound))
  have hgμ : Integrable g μ :=
    (lintegral_ofReal_ne_top_iff_integrable hg_cont.aestronglyMeasurable
      (ae_of_all _ hg_nonneg)).mp hgμ_ne_top
  have hfμ : Integrable f μ := by
    have hsum : (fun x ↦ g x + (a * x + b)) = f := funext fun x ↦ by simp [g]
    exact hsum ▸ hgμ.add (haff_int μ h.integrable_left)
  exact ⟨hfμ, h.integral_le hf hfμ hfν⟩

/-- Stop-loss characterization of `IsConvexOrderLe` for probability measures on `ℝ`:
`IsConvexOrderLe μ ν` holds if and only if both measures have integrable identity, equal means,
and `callPriceMeasure μ t ≤ callPriceMeasure ν t` for all `t : ℝ`. -/
theorem isConvexOrderLe_iff_integral_eq_and_callPriceMeasure_le {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsConvexOrderLe μ ν ↔
      Integrable id μ ∧ Integrable id ν ∧ (∫ x, x ∂μ = ∫ y, y ∂ν) ∧
        ∀ t : ℝ, callPriceMeasure μ t ≤ callPriceMeasure ν t := by
  rw [isConvexOrderLe_iff_isCallConvexOrder, isCallConvexOrder_iff]

/-- Closure of `IsConvexOrderLe` on `ℝ` under sign flip `x ↦ -x`. -/
theorem isConvexOrderLe_map_neg {μ ν : Measure ℝ} (h : IsConvexOrderLe μ ν) :
    IsConvexOrderLe (μ.map Neg.neg) (ν.map Neg.neg) := by
  have hμ_neg : Integrable id (μ.map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      h.integrable_left.neg
  have hν_neg : Integrable id (ν.map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr
      h.integrable_right.neg
  refine isConvexOrderLe_iff.mpr ⟨hμ_neg, hν_neg, fun f hf hfμ hfν ↦ ?_⟩
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hfμ' : Integrable (fun x ↦ f (-x)) μ :=
    (integrable_map_measure hfc.aestronglyMeasurable measurable_neg.aemeasurable).mp hfμ
  have hfν' : Integrable (fun y ↦ f (-y)) ν :=
    (integrable_map_measure hfc.aestronglyMeasurable measurable_neg.aemeasurable).mp hfν
  have hf_comp : ConvexOn ℝ Set.univ (fun x : ℝ ↦ f (-x)) :=
    hf.comp_linearMap (-LinearMap.id)
  rw [integral_map measurable_neg.aemeasurable hfc.aestronglyMeasurable,
    integral_map measurable_neg.aemeasurable hfc.aestronglyMeasurable]
  exact h.integral_le hf_comp hfμ' hfν'

/-- Reflection identity for the stop-loss transform of a centered probability measure on `ℝ`:
`callPriceMeasure (μ.map Neg.neg) (-t) = callPriceMeasure μ t + t`. -/
theorem callPriceMeasure_map_neg_eq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) (hmean : ∫ x, x ∂μ = 0) (t : ℝ) :
    callPriceMeasure (μ.map Neg.neg) (-t) = callPriceMeasure μ t + t := by
  rw [callPriceMeasure_apply,
    integral_map measurable_neg.aemeasurable
      (lipschitzWith_one_callPayoff_right (-t)).continuous.aestronglyMeasurable]
  have hpt : (fun x : ℝ ↦ callPayoff (-t) (-x)) = fun x ↦ callPayoff t x + (t - x) := by
    ext x
    simp only [callPayoff_apply, sub_neg_eq_add]
    rcases le_total x t with hxt | htx
    · rw [max_eq_left (by linarith), max_eq_right (sub_nonpos.mpr hxt)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (sub_nonneg.mpr htx)]; ring
  rw [hpt, integral_add (f := callPayoff t) (g := fun x ↦ t - x)
      (integrable_callPayoff_of_integrable_id hμ t) ((integrable_const t).sub hμ),
    ← callPriceMeasure_apply, integral_sub (f := fun _ ↦ t) (g := fun x ↦ x)
      (integrable_const t) hμ,
    integral_const, probReal_univ, one_smul, show ∫ x, x ∂μ = 0 from hmean, sub_zero]

end AffineMinorantAndExtendedOrder

/-! ### Hinge measure representation and strict integral comparison -/

section HingeRepresentation

private lemma rightContinuous_rightDeriv_of_convexOn_univ {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (x : ℝ) :
    ContinuousWithinAt (fun z ↦ derivWithin f (Set.Ioi z) z) (Set.Ici x) x := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hinf := hf.rightDeriv_eq_sInf_slope_of_mem_interior (x := x) (by simp)
  obtain ⟨s, ⟨b, ⟨_, hxb⟩, rfl⟩, hsb⟩ := (csInf_lt_iff
    (bddBelow_slope_lt_of_mem_interior hf (by simp))
    ⟨slope f x (x + 1), x + 1, ⟨trivial, lt_add_one x⟩, rfl⟩).mp
      (by linarith : sInf (slope f x '' {y | y ∈ (Set.univ : Set ℝ) ∧ x < y}) <
        derivWithin f (Set.Ioi x) x + ε / 2)
  have hcont_slope : ContinuousAt (fun z : ℝ ↦ (f b - f z) / (b - z)) x :=
    (continuousAt_const.sub hcont.continuousAt).div
      (continuousAt_const.sub continuousAt_id) (sub_ne_zero.mpr hxb.ne')
  obtain ⟨δ₁, hδ₁, hclose⟩ := Metric.continuousAt_iff.mp hcont_slope (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (b - x), lt_min hδ₁ (sub_pos.mpr hxb), fun z (hz : x ≤ z) hz_dist ↦ ?_⟩
  have hzb : z < b := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz)] at hz_dist
    linarith [hz_dist.trans_le (min_le_right δ₁ (b - x))]
  have hd_ge := hf.monotoneOn_rightDeriv (by simp) (by simp) hz
  have hd_le := hf.rightDeriv_le_slope_of_mem_interior (x := z) (y := b) (by simp) trivial hzb
  rw [slope_def_field] at hd_le hsb
  have hdist_slope := hclose (hz_dist.trans_le (min_le_left δ₁ (b - x)))
  rw [Real.dist_eq] at hdist_slope ⊢
  rw [abs_of_nonneg (sub_nonneg.mpr hd_ge)]
  linarith [abs_lt.mp hdist_slope]

/-- The `StieltjesFunction ℝ` formed by the right-hand derivative `t ↦ derivWithin f (Ioi t) t`
of a convex function `f : ℝ → ℝ` on `Set.univ`. -/
noncomputable def rightDerivStieltjes {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    StieltjesFunction ℝ where
  toFun t := derivWithin f (Set.Ioi t) t
  mono' _ _ hxy := ConvexOn.monotoneOn_rightDeriv hf (by simp) (by simp) hxy
  right_continuous' x := rightContinuous_rightDeriv_of_convexOn_univ hf x

/-- Definitional unfolding of `rightDerivStieltjes`. -/
theorem rightDerivStieltjes_def {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    (rightDerivStieltjes hf : ℝ → ℝ) = fun t ↦ derivWithin f (Set.Ioi t) t := by
  rfl

/-- Evaluation formula for `rightDerivStieltjes`. -/
@[simp, grind =]
theorem rightDerivStieltjes_apply {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (t : ℝ) :
    rightDerivStieltjes hf t = derivWithin f (Set.Ioi t) t := by
  rfl

/-- The left limit of `rightDerivStieltjes hf` at `a` equals the left-hand derivative
`derivWithin f (Set.Iio a) a`. -/
theorem leftLim_rightDerivStieltjes {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (a : ℝ) :
    Function.leftLim (rightDerivStieltjes hf) a = derivWithin f (Set.Iio a) a := by
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have htend : Tendsto (rightDerivStieltjes hf) (𝓝[<] a)
      (𝓝 (Function.leftLim (rightDerivStieltjes hf) a)) :=
    (rightDerivStieltjes hf).mono.tendsto_leftLim a
  have hle_left : Function.leftLim (rightDerivStieltjes hf) a ≤ derivWithin f (Set.Iio a) a := by
    refine le_of_tendsto htend ?_
    filter_upwards [self_mem_nhdsWithin] with z (hza : z < a)
    exact (hf.rightDeriv_le_slope_of_mem_interior (by simp) trivial hza).trans
      (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hza)
  have hleft_le : derivWithin f (Set.Iio a) a ≤ Function.leftLim (rightDerivStieltjes hf) a := by
    rw [hf.leftDeriv_eq_sSup_slope_of_mem_interior (by simp)]
    refine csSup_le ⟨slope f a (a - 1), a - 1, ⟨trivial, sub_one_lt a⟩, rfl⟩ ?_
    rintro _ ⟨w, ⟨_, hwa : w < a⟩, rfl⟩
    have hsl_tend : Tendsto (fun z : ℝ ↦ (f z - f w) / (z - w)) (𝓝[<] a) (𝓝 (slope f a w)) := by
      have hc : ContinuousAt (fun z : ℝ ↦ (f z - f w) / (z - w)) a :=
        (hcont.continuousAt.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hwa.ne')
      rw [slope_comm, slope_def_field]
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto hsl_tend htend ?_
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hwa), self_mem_nhdsWithin] with
      z (hwz : w < z) (_ : z < a)
    rw [← slope_def_field]
    exact (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hwz).trans
      (hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp))
  exact le_antisymm hle_left hleft_le

private lemma setLIntegral_hinge_Ici {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : ℝ} (hx : 0 ≤ x) :
    ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (max (x - t) 0) ∂(rightDerivStieltjes hf).measure =
      ENNReal.ofReal (f x - f 0 - derivWithin f (Set.Iio 0) 0 * x) := by
  let S := rightDerivStieltjes hf
  let μ := S.measure
  let s := derivWithin f (Set.Iio 0) 0
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hIcc : ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (max (x - t) 0) ∂μ =
      ∫⁻ t in Set.Icc 0 x, ENNReal.ofReal (max (x - t) 0) ∂μ := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : 0 ≤ t
    · by_cases htx : t ≤ x
      · simp [Set.indicator_of_mem, ht0, htx]
      · have hxt : x ≤ t := (not_le.mp htx).le
        simp only [Set.indicator_of_mem (Set.mem_Ici.mpr ht0),
          Set.indicator_of_notMem (fun h : t ∈ Set.Icc 0 x ↦ htx h.2)]
        rw [max_eq_right (sub_nonpos.mpr hxt), ENNReal.ofReal_zero]
    · simp [Set.indicator_of_notMem, ht0]
  have hinner_t : ∀ t : ℝ, 0 ≤ t →
      ENNReal.ofReal (max (x - t) 0) =
        ∫⁻ u in Set.Ioc 0 x, (if t < u then (1 : ℝ≥0∞) else 0) ∂volume := by
    intro t ht0
    have hset : (fun u : ℝ ↦ if t < u then (1 : ℝ≥0∞) else 0) =
        (Set.Ioi t).indicator (fun _ ↦ 1) := by
      ext u; simp [Set.indicator_apply]
    rw [hset, lintegral_indicator measurableSet_Ioi, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ioi]
    rcases le_or_gt x t with hxt | htx
    · have hemp : Set.Ioi t ∩ Set.Ioc 0 x = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ by
        simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc] at hu
        linarith
      rw [hemp, measure_empty, max_eq_right (sub_nonpos.mpr hxt), ENNReal.ofReal_zero]
    · have heq : Set.Ioi t ∩ Set.Ioc 0 x = Set.Ioc t x := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ht0.trans_lt h1, h2⟩⟩
      rw [heq, Real.volume_Ioc, max_eq_left (sub_nonneg.mpr htx.le)]
  have hswap : ∫⁻ t in Set.Icc 0 x,
        (∫⁻ u in Set.Ioc 0 x, (if t < u then (1 : ℝ≥0∞) else 0) ∂volume) ∂μ =
      ∫⁻ u in Set.Ioc 0 x,
        (∫⁻ t in Set.Icc 0 x, (if t < u then (1 : ℝ≥0∞) else 0) ∂μ) ∂volume := by
    have : IsFiniteMeasure (μ.restrict (Set.Icc 0 x)) := ⟨by simp [μ]⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc 0 x)) := ⟨by simp⟩
    have hm : Measurable (Function.uncurry fun t u : ℝ ↦ if t < u then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd) measurable_const
        measurable_const
    exact lintegral_lintegral_swap hm.aemeasurable
  have hinner_u : ∀ u ∈ Set.Ioc 0 x,
      (∫⁻ t in Set.Icc 0 x, (if t < u then (1 : ℝ≥0∞) else 0) ∂μ) =
        ENNReal.ofReal (derivWithin f (Set.Iio u) u - s) := by
    intro u hu
    have hset : (fun t : ℝ ↦ if t < u then (1 : ℝ≥0∞) else 0) =
        (Set.Iio u).indicator (fun _ ↦ 1) := by
      ext t; simp [Set.indicator_apply]
    have heq : Set.Iio u ∩ Set.Icc 0 x = Set.Ico 0 u := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.le.trans hu.2⟩⟩
    rw [hset, lintegral_indicator measurableSet_Iio, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iio, heq, StieltjesFunction.measure_Ico,
      leftLim_rightDerivStieltjes hf u, leftLim_rightDerivStieltjes hf 0]
  have hae : (fun u ↦ ENNReal.ofReal (derivWithin f (Set.Iio u) u - s)) =ᵐ[
      volume.restrict (Set.Ioc 0 x)]
      fun u ↦ ENNReal.ofReal (S u - s) := by
    have hnull : (volume : Measure ℝ) {u | Function.leftLim S u ≠ S u} = 0 :=
      S.countable_leftLim_ne.measure_zero volume
    have hae_vol : ∀ᵐ u ∂volume, Function.leftLim S u = S u := by
      rw [ae_iff]; simpa only [Classical.not_not] using hnull
    filter_upwards [ae_restrict_of_ae hae_vol] with u hu
    rw [← hu, leftLim_rightDerivStieltjes hf u]
  have hint_S : IntegrableOn (fun u ↦ (S u : ℝ)) (Set.Ioc 0 x) volume :=
    ((S.mono.monotoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_deriv : IntegrableOn (fun u ↦ S u - s) (Set.Ioc 0 x) volume :=
    hint_S.sub (integrableOn_const (hs := measure_Ioc_lt_top.ne))
  have hnn_deriv : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 x)] (fun u ↦ S u - s) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
      sub_nonneg.mpr ((hf.leftDeriv_le_rightDeriv_of_mem_interior (by simp)).trans
        (S.mono hu.1.le))
  have hftc : ∫ u in Set.Ioc 0 x, (S u - s) = f x - f 0 - s * x := by
    have hS_int : IntegrableOn (fun t ↦ derivWithin f (Set.Ioi t) t) (Set.Ioc 0 x) volume :=
      hint_S.congr_fun (fun u _ ↦ rfl) measurableSet_Ioc
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx hcont.continuousOn
      (fun t _ ↦ hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hS_int)
    rw [intervalIntegral.integral_of_le hx] at h1
    have h1' : ∫ u in Set.Ioc 0 x, (S u : ℝ) = f x - f 0 := by
      simpa [S, rightDerivStieltjes_apply] using h1
    rw [integral_sub hint_S (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
      h1', setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx, sub_zero, mul_comm]
  rw [hIcc, setLIntegral_congr_fun measurableSet_Icc (fun t ht ↦ hinner_t t ht.1), hswap,
    setLIntegral_congr_fun measurableSet_Ioc hinner_u, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint_deriv hnn_deriv, hftc]

private lemma setLIntegral_hinge_Iio {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    {x : ℝ} (hx : x ≤ 0) :
    ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (max (t - x) 0) ∂(rightDerivStieltjes hf).measure =
      ENNReal.ofReal (f x - f 0 - derivWithin f (Set.Iio 0) 0 * x) := by
  let S := rightDerivStieltjes hf
  let μ := S.measure
  let s := derivWithin f (Set.Iio 0) 0
  have hcont : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hIco : ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (max (t - x) 0) ∂μ =
      ∫⁻ t in Set.Ico x 0, ENNReal.ofReal (max (t - x) 0) ∂μ := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht0 : t < 0
    · by_cases hxt : x ≤ t
      · simp [Set.indicator_of_mem, ht0, hxt]
      · have htx : t ≤ x := (not_le.mp hxt).le
        simp only [Set.indicator_of_mem (Set.mem_Iio.mpr ht0),
          Set.indicator_of_notMem (fun h : t ∈ Set.Ico x 0 ↦ hxt h.1)]
        rw [max_eq_right (sub_nonpos.mpr htx), ENNReal.ofReal_zero]
    · simp [Set.indicator_of_notMem, ht0]
  have hinner_t : ∀ t : ℝ, t < 0 →
      ENNReal.ofReal (max (t - x) 0) =
        ∫⁻ u in Set.Ioc x 0, (if u ≤ t then (1 : ℝ≥0∞) else 0) ∂volume := by
    intro t ht0
    have hset : (fun u : ℝ ↦ if u ≤ t then (1 : ℝ≥0∞) else 0) =
        (Set.Iic t).indicator (fun _ ↦ 1) := by
      ext u; simp [Set.indicator_apply]
    rw [hset, lintegral_indicator measurableSet_Iic, setLIntegral_one,
      Measure.restrict_apply measurableSet_Iic]
    rcases le_or_gt t x with htx | hxt
    · have hemp : Set.Iic t ∩ Set.Ioc x 0 = ∅ := Set.eq_empty_of_forall_notMem fun u hu ↦ by
        simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc] at hu
        linarith
      rw [hemp, measure_empty, max_eq_right (sub_nonpos.mpr htx), ENNReal.ofReal_zero]
    · have heq : Set.Iic t ∩ Set.Ioc x 0 = Set.Ioc x t := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt ht0 |>.le⟩⟩
      rw [heq, Real.volume_Ioc, max_eq_left (sub_nonneg.mpr hxt.le)]
  have hswap : ∫⁻ t in Set.Ico x 0,
        (∫⁻ u in Set.Ioc x 0, (if u ≤ t then (1 : ℝ≥0∞) else 0) ∂volume) ∂μ =
      ∫⁻ u in Set.Ioc x 0,
        (∫⁻ t in Set.Ico x 0, (if u ≤ t then (1 : ℝ≥0∞) else 0) ∂μ) ∂volume := by
    have : IsFiniteMeasure (μ.restrict (Set.Ico x 0)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (Set.Ico_subset_Icc_self : Set.Ico x 0 ⊆ Set.Icc x 0))
          (by simp [μ])⟩
    have : IsFiniteMeasure (volume.restrict (Set.Ioc x 0)) := ⟨by simp⟩
    have hm : Measurable (Function.uncurry fun t u : ℝ ↦ if u ≤ t then (1 : ℝ≥0∞) else 0) :=
      Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
        measurable_const
    exact lintegral_lintegral_swap hm.aemeasurable
  have hinner_u : ∀ u ∈ Set.Ioc x 0,
      (∫⁻ t in Set.Ico x 0, (if u ≤ t then (1 : ℝ≥0∞) else 0) ∂μ) =
        ENNReal.ofReal (s - derivWithin f (Set.Iio u) u) := by
    intro u hu
    have hset : (fun t : ℝ ↦ if u ≤ t then (1 : ℝ≥0∞) else 0) =
        (Set.Ici u).indicator (fun _ ↦ 1) := by
      ext t; simp [Set.indicator_apply]
    have heq : Set.Ici u ∩ Set.Ico x 0 = Set.Ico u 0 := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ico]
      exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, hu.1.le.trans h1, h2⟩⟩
    rw [hset, lintegral_indicator measurableSet_Ici, setLIntegral_one,
      Measure.restrict_apply measurableSet_Ici, heq, StieltjesFunction.measure_Ico,
      leftLim_rightDerivStieltjes hf 0, leftLim_rightDerivStieltjes hf u]
  have hae : (fun u ↦ ENNReal.ofReal (s - derivWithin f (Set.Iio u) u)) =ᵐ[
      volume.restrict (Set.Ioc x 0)]
      fun u ↦ ENNReal.ofReal (s - S u) := by
    have hnull : (volume : Measure ℝ) {u | Function.leftLim S u ≠ S u} = 0 :=
      S.countable_leftLim_ne.measure_zero volume
    have hae_vol : ∀ᵐ u ∂volume, Function.leftLim S u = S u := by
      rw [ae_iff]; simpa only [Classical.not_not] using hnull
    filter_upwards [ae_restrict_of_ae hae_vol] with u hu
    rw [← hu, leftLim_rightDerivStieltjes hf u]
  have hint_S : IntegrableOn (fun u ↦ (S u : ℝ)) (Set.Ioc x 0) volume :=
    ((S.mono.monotoneOn _).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hint_deriv : IntegrableOn (fun u ↦ s - S u) (Set.Ioc x 0) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_S
  have hnn_deriv : 0 ≤ᵐ[volume.restrict (Set.Ioc x 0)] (fun u ↦ s - S u) := by
    rw [← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (a := x) (b := 0))]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ sub_nonneg.mpr ?_
    exact (hf.rightDeriv_le_slope_of_mem_interior (by simp) trivial hu.2).trans
      (hf.slope_le_leftDeriv_of_mem_interior trivial (by simp) hu.2)
  have hftc : ∫ u in Set.Ioc x 0, (s - S u) = f x - f 0 - s * x := by
    have hS_int : IntegrableOn (fun t ↦ derivWithin f (Set.Ioi t) t) (Set.Ioc x 0) volume :=
      hint_S.congr_fun (fun u _ ↦ rfl) measurableSet_Ioc
    have h1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx hcont.continuousOn
      (fun t _ ↦ hf.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr hS_int)
    rw [intervalIntegral.integral_of_le hx] at h1
    have h1' : ∫ u in Set.Ioc x 0, (S u : ℝ) = f 0 - f x := by
      simpa [S, rightDerivStieltjes_apply] using h1
    rw [integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_S,
      h1', setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hx, zero_sub]
    ring
  rw [hIco, setLIntegral_congr_fun measurableSet_Ico (fun t ht ↦ hinner_t t ht.2), hswap,
    setLIntegral_congr_fun measurableSet_Ioc hinner_u, lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint_deriv hnn_deriv, hftc]

/-- **Convex hinge measure representation**: every convex function `f : ℝ → ℝ` on `Set.univ`
admits a locally finite Borel measure `μ` on `ℝ` and a slope `s : ℝ` such that `f` is
represented everywhere by compensated positive and negative hinges against `μ`, and `μ = 0`
if and only if `f` is affine. -/
theorem convexOn_hinge_representation {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∃ (μ : Measure ℝ) (s : ℝ),
      (∀ a b : ℝ, μ (Set.Icc a b) < ⊤) ∧
      (∀ x : ℝ, f x = f 0 + s * x + (∫ t in Set.Ici 0, max (x - t) 0 ∂μ) +
        (∫ t in Set.Iio 0, max (t - x) 0 ∂μ)) ∧
      (μ = 0 ↔ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b) := by
  let S := rightDerivStieltjes hf
  let μ := S.measure
  let s := derivWithin f (Set.Iio 0) 0
  refine ⟨μ, s, fun a b ↦ by simp [μ], fun x ↦ ?_, ?_⟩
  · have hsup : 0 ≤ f x - f 0 - s * x := by
      have h := convexOn_support_le_of_leftDeriv hf 0 x
      linarith
    rcases le_or_gt 0 x with hx | hx
    · have hIio_zero : ∫ t in Set.Iio (0 : ℝ), max (t - x) 0 ∂μ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t < 0) ↦
          max_eq_right (sub_nonpos.mpr (ht.le.trans hx))
      have hl : ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (max (x - t) 0) ∂μ =
          ENNReal.ofReal (f x - f 0 - s * x) := setLIntegral_hinge_Ici hf hx
      have hint : IntegrableOn (fun t ↦ max (x - t) 0) (Set.Ici 0) μ :=
        (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
          (ae_of_all _ fun _ ↦ le_max_right _ _)).mp (by
            simpa only [Pi.zero_apply] using hl.symm ▸ ENNReal.ofReal_ne_top)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
        ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ le_max_right _ _) hsup] at hl
      rw [hl, hIio_zero]
      ring
    · have hIci_zero : ∫ t in Set.Ici (0 : ℝ), max (x - t) 0 ∂μ = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 ≤ t) ↦
          max_eq_right (sub_nonpos.mpr (hx.le.trans ht))
      have hl : ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (max (t - x) 0) ∂μ =
          ENNReal.ofReal (f x - f 0 - s * x) := setLIntegral_hinge_Iio hf hx.le
      have hint : IntegrableOn (fun t ↦ max (t - x) 0) (Set.Iio 0) μ :=
        (lintegral_ofReal_ne_top_iff_integrable (by fun_prop)
          (ae_of_all _ fun _ ↦ le_max_right _ _)).mp (by
            simpa only [Pi.zero_apply] using hl.symm ▸ ENNReal.ofReal_ne_top)
      rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ le_max_right _ _),
        ENNReal.ofReal_eq_ofReal_iff
          (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ le_max_right _ _) hsup] at hl
      rw [hl, hIci_zero]
      ring
  · constructor
    · intro hμ0
      refine ⟨s, f 0, fun x ↦ ?_⟩
      have hsup : 0 ≤ f x - f 0 - s * x := by
        have h := convexOn_support_le_of_leftDeriv hf 0 x
        linarith
      rcases le_or_gt 0 x with hx | hx
      · have hl := setLIntegral_hinge_Ici hf hx
        change ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (max (x - t) 0) ∂μ = _ at hl
        rw [hμ0, Measure.restrict_zero, lintegral_zero_measure, eq_comm, ENNReal.ofReal_eq_zero]
          at hl
        linarith
      · have hl := setLIntegral_hinge_Iio hf hx.le
        change ∫⁻ t in Set.Iio (0 : ℝ), ENNReal.ofReal (max (t - x) 0) ∂μ = _ at hl
        rw [hμ0, Measure.restrict_zero, lintegral_zero_measure, eq_comm, ENNReal.ofReal_eq_zero]
          at hl
        linarith
    · rintro ⟨a, b, haff⟩
      have hS_const : S = StieltjesFunction.const ℝ a := by
        ext t
        have hf_eq : f = fun x ↦ a * x + b := funext haff
        have hd : HasDerivAt f a t := by
          rw [hf_eq]
          simpa using ((hasDerivAt_id t).const_mul a).add_const b
        rw [rightDerivStieltjes_apply, hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t),
          StieltjesFunction.const_apply]
      rw [show μ = S.measure from rfl, hS_const, StieltjesFunction.measure_const]

private lemma integrableOn_hinge_right {μ : Measure ℝ}
    (hfin : ∀ a b : ℝ, μ (Set.Icc a b) < ⊤) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ max (x - t) 0) (Set.Ici 0) μ := by
  have : IsLocallyFiniteMeasure μ := ⟨fun z ↦ ⟨Set.Icc (z - 1) (z + 1),
    Icc_mem_nhds (sub_one_lt z) (lt_add_one z), hfin (z - 1) (z + 1)⟩⟩
  have hsupp : IntegrableOn (fun t : ℝ ↦ max (x - t) 0) (Set.Icc 0 (max x 0)) μ :=
    ((continuous_const.sub continuous_id).max continuous_const).integrableOn_Icc
  refine ⟨(continuous_const.sub continuous_id).max continuous_const |>.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ t in Set.Ici 0, ‖max (x - t) 0‖ₑ ∂μ ≤
      ∫⁻ t in Set.Icc 0 (max x 0), ‖max (x - t) 0‖ₑ ∂μ := by
    rw [← lintegral_indicator measurableSet_Ici, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht0 : 0 ≤ t
    · by_cases htx : t ≤ max x 0
      · simp [Set.indicator_of_mem, ht0, htx]
      · have htx' : x ≤ t := (le_max_left x 0).trans (not_le.mp htx).le
        simp [Set.indicator_of_mem, ht0, max_eq_right (sub_nonpos.mpr htx')]
    · simp [Set.indicator_of_notMem, ht0]
  exact lt_of_le_of_lt hle hsupp.2

private lemma integrableOn_hinge_left {μ : Measure ℝ}
    (hfin : ∀ a b : ℝ, μ (Set.Icc a b) < ⊤) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ max (t - x) 0) (Set.Iio 0) μ := by
  have : IsLocallyFiniteMeasure μ := ⟨fun z ↦ ⟨Set.Icc (z - 1) (z + 1),
    Icc_mem_nhds (sub_one_lt z) (lt_add_one z), hfin (z - 1) (z + 1)⟩⟩
  have hsupp : IntegrableOn (fun t : ℝ ↦ max (t - x) 0) (Set.Icc (min x 0) 0) μ :=
    ((continuous_id.sub continuous_const).max continuous_const).integrableOn_Icc
  refine ⟨(continuous_id.sub continuous_const).max continuous_const |>.aestronglyMeasurable, ?_⟩
  have hle : ∫⁻ t in Set.Iio 0, ‖max (t - x) 0‖ₑ ∂μ ≤
      ∫⁻ t in Set.Icc (min x 0) 0, ‖max (t - x) 0‖ₑ ∂μ := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Icc]
    refine lintegral_mono fun t ↦ ?_
    by_cases ht0 : t < 0
    · by_cases htx : min x 0 ≤ t
      · simp [Set.indicator_of_mem, ht0, ht0.le, htx]
      · have htx' : t ≤ x := (not_le.mp htx).le.trans (min_le_left x 0)
        simp [Set.indicator_of_mem, ht0, max_eq_right (sub_nonpos.mpr htx')]
    · simp [Set.indicator_of_notMem, ht0]
  exact lt_of_le_of_lt hle hsupp.2

private lemma sigmaFinite_of_Icc_lt_top {μ : Measure ℝ}
    (hfin : ∀ a b : ℝ, μ (Set.Icc a b) < ⊤) : SigmaFinite μ :=
  ⟨⟨{
    set n := Set.Icc (-(n : ℝ)) (n : ℝ)
    set_mem _ := trivial
    finite n := hfin (-(n : ℝ)) (n : ℝ)
    spanning := Set.iUnion_eq_univ_iff.mpr fun x ↦ by
      obtain ⟨n, hn⟩ := exists_nat_ge |x|
      exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  }⟩⟩

private lemma lintegral_hinge_expectation {ξ μ : Measure ℝ} [IsProbabilityMeasure ξ]
    (hξ : Integrable id ξ) (hξ_mean : ∫ x, x ∂ξ = 0)
    (hfin : ∀ a b : ℝ, μ (Set.Icc a b) < ⊤)
    {f : ℝ → ℝ} {s : ℝ}
    (hrep : ∀ x : ℝ, f x = f 0 + s * x + (∫ t in Set.Ici 0, max (x - t) 0 ∂μ) +
      (∫ t in Set.Iio 0, max (t - x) 0 ∂μ)) :
    ∫⁻ x, ENNReal.ofReal (f x - f 0 - s * x) ∂ξ =
      (∫⁻ t in Set.Ici 0, ENNReal.ofReal (callPriceMeasure ξ t) ∂μ) +
        (∫⁻ t in Set.Iio 0, ENNReal.ofReal (callPriceMeasure ξ t + t) ∂μ) := by
  have : SigmaFinite μ := sigmaFinite_of_Icc_lt_top hfin
  have h1_eq : ∀ x : ℝ,
      ENNReal.ofReal (∫ t in Set.Ici 0, max (x - t) 0 ∂μ) =
        ∫⁻ t in Set.Ici 0, ENNReal.ofReal (max (x - t) 0) ∂μ := fun x ↦
    ofReal_integral_eq_lintegral_ofReal (integrableOn_hinge_right hfin x)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
  have h2_eq : ∀ x : ℝ,
      ENNReal.ofReal (∫ t in Set.Iio 0, max (t - x) 0 ∂μ) =
        ∫⁻ t in Set.Iio 0, ENNReal.ofReal (max (t - x) 0) ∂μ := fun x ↦
    ofReal_integral_eq_lintegral_ofReal (integrableOn_hinge_left hfin x)
      (ae_of_all _ fun _ ↦ le_max_right _ _)
  have hpt : (fun x : ℝ ↦ ENNReal.ofReal (f x - f 0 - s * x)) =
      fun x ↦ (∫⁻ t in Set.Ici 0, ENNReal.ofReal (max (x - t) 0) ∂μ) +
        (∫⁻ t in Set.Iio 0, ENNReal.ofReal (max (t - x) 0) ∂μ) := by
    ext x
    have hf_sub : f x - f 0 - s * x = (∫ t in Set.Ici 0, max (x - t) 0 ∂μ) +
        (∫ t in Set.Iio 0, max (t - x) 0 ∂μ) := by linarith [hrep x]
    rw [hf_sub, ENNReal.ofReal_add
      (setIntegral_nonneg measurableSet_Ici fun _ _ ↦ le_max_right _ _)
      (setIntegral_nonneg measurableSet_Iio fun _ _ ↦ le_max_right _ _), h1_eq x, h2_eq x]
  have hm1 : Measurable (Function.uncurry fun x t : ℝ ↦ ENNReal.ofReal (max (x - t) 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  have hm2 : Measurable (Function.uncurry fun x t : ℝ ↦ ENNReal.ofReal (max (t - x) 0)) := by
    refine ENNReal.measurable_ofReal.comp ?_
    fun_prop
  have hm_int1 : Measurable (fun x : ℝ ↦
      ∫⁻ t in Set.Ici 0, ENNReal.ofReal (max (x - t) 0) ∂μ) :=
    hm1.lintegral_prod_right'
  have hswap1 : ∫⁻ x, (∫⁻ t in Set.Ici 0, ENNReal.ofReal (max (x - t) 0) ∂μ) ∂ξ =
      ∫⁻ t in Set.Ici 0, (∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ξ) ∂μ :=
    lintegral_lintegral_swap hm1.aemeasurable
  have hswap2 : ∫⁻ x, (∫⁻ t in Set.Iio 0, ENNReal.ofReal (max (t - x) 0) ∂μ) ∂ξ =
      ∫⁻ t in Set.Iio 0, (∫⁻ x, ENNReal.ofReal (max (t - x) 0) ∂ξ) ∂μ :=
    lintegral_lintegral_swap hm2.aemeasurable
  have hin1 : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (max (x - t) 0) ∂ξ =
      ENNReal.ofReal (callPriceMeasure ξ t) := fun t ↦ by
    have hpay : (fun x : ℝ ↦ ENNReal.ofReal (max (x - t) 0)) =
        fun x ↦ ENNReal.ofReal (callPayoff t x) := by
      ext x; rw [callPayoff_apply]
    rw [hpay, ← ofReal_integral_eq_lintegral_ofReal (integrable_callPayoff_of_integrable_id hξ t)
      (ae_of_all _ fun x ↦ callPayoff_nonneg t x), callPriceMeasure_apply]
  have hin2 : ∀ t : ℝ, ∫⁻ x, ENNReal.ofReal (max (t - x) 0) ∂ξ =
      ENNReal.ofReal (callPriceMeasure ξ t + t) := fun t ↦ by
    have hpt2 : (fun x : ℝ ↦ max (t - x) 0) = fun x ↦ callPayoff t x + (t - x) := by
      ext x
      rw [callPayoff_apply]
      rcases le_total x t with hxt | htx
      · rw [max_eq_left (sub_nonneg.mpr hxt), max_eq_right (sub_nonpos.mpr hxt)]; ring
      · rw [max_eq_right (sub_nonpos.mpr htx), max_eq_left (sub_nonneg.mpr htx)]; ring
    have hint2 : Integrable (fun x : ℝ ↦ max (t - x) 0) ξ := by
      rw [hpt2]
      exact (integrable_callPayoff_of_integrable_id hξ t).add ((integrable_const t).sub hξ)
    rw [← ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ le_max_right _ _),
      hpt2, integral_add (f := callPayoff t) (g := fun x ↦ t - x)
        (integrable_callPayoff_of_integrable_id hξ t) ((integrable_const t).sub hξ),
      ← callPriceMeasure_apply, integral_sub (f := fun _ ↦ t) (g := fun x ↦ x)
        (integrable_const t) hξ,
      integral_const, probReal_univ, one_smul, show ∫ x, x ∂ξ = 0 from hξ_mean, sub_zero]
  rw [hpt, lintegral_add_left hm_int1, hswap1, hswap2]
  simp_rw [hin1, hin2]

/-- **Strict integral comparison under strict stop-loss dominance**: if `μ_X, μ_W` are centered
probability measures on `ℝ` with `callPriceMeasure μ_X t < callPriceMeasure μ_W t` for all
`t : ℝ`, and `f : ℝ → ℝ` is convex, non-affine, and `μ_W`-integrable, then `f` is `μ_X`-integrable
and `∫ x, f x ∂μ_X < ∫ y, f y ∂μ_W`. -/
theorem integral_lt_of_callPriceMeasure_lt_of_not_affine {μ_X μ_W : Measure ℝ}
    [IsProbabilityMeasure μ_X] [IsProbabilityMeasure μ_W]
    (hX : Integrable id μ_X) (hW : Integrable id μ_W)
    (hX_mean : ∫ x, x ∂μ_X = 0) (hW_mean : ∫ y, y ∂μ_W = 0)
    (hcall : ∀ t : ℝ, callPriceMeasure μ_X t < callPriceMeasure μ_W t)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (hf_not_affine : ¬ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b)
    (hfW : Integrable f μ_W) :
    Integrable f μ_X ∧ ∫ x, f x ∂μ_X < ∫ y, f y ∂μ_W := by
  obtain ⟨μ, s, hfin, hrep, hμ0⟩ := convexOn_hinge_representation hf
  have hμ_ne : μ ≠ 0 := fun h ↦ hf_not_affine (hμ0.mp h)
  have hfc : Continuous f := continuousOn_univ.mp (hf.continuousOn isOpen_univ)
  have hnn_f : ∀ x : ℝ, 0 ≤ f x - f 0 - s * x := fun x ↦ by
    have h := hrep x
    have h1 := setIntegral_nonneg (s := Set.Ici (0 : ℝ)) (μ := μ) measurableSet_Ici
      (fun t _ ↦ le_max_right (x - t) 0)
    have h2 := setIntegral_nonneg (s := Set.Iio (0 : ℝ)) (μ := μ) measurableSet_Iio
      (fun t _ ↦ le_max_right (t - x) 0)
    linarith
  have hsubW_int : Integrable (fun y : ℝ ↦ f y - f 0 - s * y) μ_W :=
    (hfW.sub (integrable_const (f 0))).sub (hW.const_mul s)
  have hW_eq := lintegral_hinge_expectation hW hW_mean hfin hrep
  have hX_eq := lintegral_hinge_expectation hX hX_mean hfin hrep
  have hW_lt_top : (∫⁻ t in Set.Ici 0, ENNReal.ofReal (callPriceMeasure μ_W t) ∂μ) +
      (∫⁻ t in Set.Iio 0, ENNReal.ofReal (callPriceMeasure μ_W t + t) ∂μ) < ⊤ := by
    rw [← hW_eq, ← ofReal_integral_eq_lintegral_ofReal hsubW_int (ae_of_all _ hnn_f)]
    exact ENNReal.ofReal_lt_top
  have hX_le_W : ∫⁻ x, ENNReal.ofReal (f x - f 0 - s * x) ∂μ_X ≤
      ∫⁻ y, ENNReal.ofReal (f y - f 0 - s * y) ∂μ_W := by
    rw [hX_eq, hW_eq]
    exact add_le_add
      (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hcall t).le)
      (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (by linarith [hcall t]))
  have hsubX_int : Integrable (fun x : ℝ ↦ f x - f 0 - s * x) μ_X :=
    (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (ae_of_all _ hnn_f)).mp
      (lt_of_le_of_lt hX_le_W (hW_eq ▸ hW_lt_top)).ne
  have hfX : Integrable f μ_X := by
    have hsum : (fun x : ℝ ↦ (f x - f 0 - s * x) + (f 0 + s * x)) = f :=
      funext fun x ↦ by ring
    exact hsum ▸ hsubX_int.add ((integrable_const (f 0)).add (hX.const_mul s))
  refine ⟨hfX, ?_⟩
  have hW_ci_top : (∫⁻ t in Set.Ici 0, ENNReal.ofReal (callPriceMeasure μ_W t) ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt le_self_add hW_lt_top).ne
  have hW_io_top : (∫⁻ t in Set.Iio 0, ENNReal.ofReal (callPriceMeasure μ_W t + t) ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt le_add_self hW_lt_top).ne
  have hX_ci_top : (∫⁻ t in Set.Ici 0, ENNReal.ofReal (callPriceMeasure μ_X t) ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hcall t).le)
      hW_ci_top.lt_top).ne
  have hX_io_top : (∫⁻ t in Set.Iio 0, ENNReal.ofReal (callPriceMeasure μ_X t + t) ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (by linarith [hcall t]))
      hW_io_top.lt_top).ne
  have hcont_W : Continuous (callPriceMeasure μ_W) :=
    continuousOn_univ.mp ((convexOn_callPriceMeasure hW).continuousOn isOpen_univ)
  have hcont_X : Continuous (callPriceMeasure μ_X) :=
    continuousOn_univ.mp ((convexOn_callPriceMeasure hX).continuousOn isOpen_univ)
  have hW_ci_int : IntegrableOn (callPriceMeasure μ_W) (Set.Ici 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := μ.restrict (Set.Ici 0))
      hcont_W.aestronglyMeasurable
      (ae_of_all _ fun t ↦ callPriceMeasure_nonneg μ_W t)).mp hW_ci_top
  have hX_ci_int : IntegrableOn (callPriceMeasure μ_X) (Set.Ici 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := μ.restrict (Set.Ici 0))
      hcont_X.aestronglyMeasurable
      (ae_of_all _ fun t ↦ callPriceMeasure_nonneg μ_X t)).mp hX_ci_top
  have hnn_W_io : ∀ t : ℝ, 0 ≤ callPriceMeasure μ_W t + t := fun t ↦ by
    have hj := callPayoff_integral_le_callPriceMeasure hW t
    rw [hW_mean, callPayoff_apply, zero_sub] at hj
    exact le_trans (by linarith [le_max_left (-t) (0 : ℝ)]) (add_le_add_left hj t)
  have hnn_X_io : ∀ t : ℝ, 0 ≤ callPriceMeasure μ_X t + t := fun t ↦ by
    have hj := callPayoff_integral_le_callPriceMeasure hX t
    rw [hX_mean, callPayoff_apply, zero_sub] at hj
    exact le_trans (by linarith [le_max_left (-t) (0 : ℝ)]) (add_le_add_left hj t)
  have hW_io_int : IntegrableOn (fun t ↦ callPriceMeasure μ_W t + t) (Set.Iio 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := μ.restrict (Set.Iio 0))
      (hcont_W.add continuous_id).aestronglyMeasurable
      (ae_of_all _ hnn_W_io)).mp hW_io_top
  have hX_io_int : IntegrableOn (fun t ↦ callPriceMeasure μ_X t + t) (Set.Iio 0) μ :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := μ.restrict (Set.Iio 0))
      (hcont_X.add continuous_id).aestronglyMeasurable
      (ae_of_all _ hnn_X_io)).mp hX_io_top
  let g : ℝ → ℝ := fun t ↦ callPriceMeasure μ_W t - callPriceMeasure μ_X t
  have hg_ci : IntegrableOn g (Set.Ici 0) μ := hW_ci_int.sub hX_ci_int
  have hg_io : IntegrableOn g (Set.Iio 0) μ := by
    refine (hW_io_int.sub hX_io_int).congr_fun (fun t _ ↦ ?_) measurableSet_Iio
    dsimp only [g, Pi.sub_apply]; ring
  have hg_int : Integrable g μ := by
    rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ))]
    exact hg_io.union hg_ci
  have hg_pos : ∀ t : ℝ, 0 < g t := fun t ↦ sub_pos.mpr (hcall t)
  have hg_int_pos : 0 < ∫ t, g t ∂μ := by
    refine lt_of_le_of_ne (integral_nonneg fun t ↦ (hg_pos t).le) ?_
    intro heq
    have hae : ∀ᵐ t ∂μ, g t = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun t ↦ (hg_pos t).le) hg_int).mp heq.symm
    have h0 : μ Set.univ = 0 := by
      rw [ae_iff] at hae
      convert hae using 2
      ext t
      simp [(hg_pos t).ne']
    exact hμ_ne (Measure.measure_univ_eq_zero.mp h0)
  have h_id_sub : ∀ (ξ : Measure ℝ) [IsProbabilityMeasure ξ],
      Integrable id ξ → ∫ x, x ∂ξ = 0 → Integrable f ξ →
      ∫ x, f x ∂ξ - f 0 = ∫ x, (f x - f 0 - s * x) ∂ξ := fun ξ _ hξ hmean hfξ ↦ by
    rw [integral_sub (f := fun x ↦ f x - f 0) (g := fun x ↦ s * x)
        (hfξ.sub (integrable_const (f 0))) (hξ.const_mul s),
      integral_sub (f := f) (g := fun _ ↦ f 0) hfξ (integrable_const (f 0)),
      integral_const, probReal_univ, one_smul, integral_const_mul,
      show ∫ x, x ∂ξ = 0 from hmean, mul_zero, sub_zero]
  have hX_val : ENNReal.ofReal (∫ x, f x ∂μ_X - f 0) =
      ENNReal.ofReal ((∫ t in Set.Ici 0, callPriceMeasure μ_X t ∂μ) +
        (∫ t in Set.Iio 0, (callPriceMeasure μ_X t + t) ∂μ)) := by
    rw [h_id_sub μ_X hX hX_mean hfX,
      ofReal_integral_eq_lintegral_ofReal hsubX_int (ae_of_all _ hnn_f), hX_eq,
      ENNReal.ofReal_add
        (setIntegral_nonneg measurableSet_Ici fun t _ ↦ callPriceMeasure_nonneg μ_X t)
        (setIntegral_nonneg measurableSet_Iio fun t _ ↦ hnn_X_io t),
      ofReal_integral_eq_lintegral_ofReal hX_ci_int
        (ae_of_all _ fun t ↦ callPriceMeasure_nonneg μ_X t),
      ofReal_integral_eq_lintegral_ofReal hX_io_int (ae_of_all _ hnn_X_io)]
  have hW_val : ENNReal.ofReal (∫ y, f y ∂μ_W - f 0) =
      ENNReal.ofReal ((∫ t in Set.Ici 0, callPriceMeasure μ_W t ∂μ) +
        (∫ t in Set.Iio 0, (callPriceMeasure μ_W t + t) ∂μ)) := by
    rw [h_id_sub μ_W hW hW_mean hfW,
      ofReal_integral_eq_lintegral_ofReal hsubW_int (ae_of_all _ hnn_f), hW_eq,
      ENNReal.ofReal_add
        (setIntegral_nonneg measurableSet_Ici fun t _ ↦ callPriceMeasure_nonneg μ_W t)
        (setIntegral_nonneg measurableSet_Iio fun t _ ↦ hnn_W_io t),
      ofReal_integral_eq_lintegral_ofReal hW_ci_int
        (ae_of_all _ fun t ↦ callPriceMeasure_nonneg μ_W t),
      ofReal_integral_eq_lintegral_ofReal hW_io_int (ae_of_all _ hnn_W_io)]
  have hX_real : ∫ x, f x ∂μ_X - f 0 = (∫ t in Set.Ici 0, callPriceMeasure μ_X t ∂μ) +
      (∫ t in Set.Iio 0, (callPriceMeasure μ_X t + t) ∂μ) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (by rw [h_id_sub μ_X hX hX_mean hfX]; exact integral_nonneg hnn_f)
      (add_nonneg (setIntegral_nonneg measurableSet_Ici fun t _ ↦ callPriceMeasure_nonneg μ_X t)
        (setIntegral_nonneg measurableSet_Iio fun t _ ↦ hnn_X_io t))).mp hX_val
  have hW_real : ∫ y, f y ∂μ_W - f 0 = (∫ t in Set.Ici 0, callPriceMeasure μ_W t ∂μ) +
      (∫ t in Set.Iio 0, (callPriceMeasure μ_W t + t) ∂μ) :=
    (ENNReal.ofReal_eq_ofReal_iff
      (by rw [h_id_sub μ_W hW hW_mean hfW]; exact integral_nonneg hnn_f)
      (add_nonneg (setIntegral_nonneg measurableSet_Ici fun t _ ↦ callPriceMeasure_nonneg μ_W t)
        (setIntegral_nonneg measurableSet_Iio fun t _ ↦ hnn_W_io t))).mp hW_val
  have hdiff : (∫ y, f y ∂μ_W) - (∫ x, f x ∂μ_X) = ∫ t, g t ∂μ := by
    have hsplit : ∫ t, g t ∂μ = (∫ t in Set.Iio 0, g t ∂μ) + (∫ t in Set.Ici 0, g t ∂μ) := by
      rw [← setIntegral_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)),
        setIntegral_union (Set.Iio_disjoint_Ici le_rfl) measurableSet_Ici hg_io hg_ci]
    have hci : ∫ t in Set.Ici 0, g t ∂μ =
        (∫ t in Set.Ici 0, callPriceMeasure μ_W t ∂μ) -
          (∫ t in Set.Ici 0, callPriceMeasure μ_X t ∂μ) :=
      integral_sub hW_ci_int hX_ci_int
    have hio : ∫ t in Set.Iio 0, g t ∂μ =
        (∫ t in Set.Iio 0, (callPriceMeasure μ_W t + t) ∂μ) -
          (∫ t in Set.Iio 0, (callPriceMeasure μ_X t + t) ∂μ) := by
      rw [← integral_sub hW_io_int hX_io_int]
      refine setIntegral_congr_fun measurableSet_Iio fun t _ ↦ ?_
      dsimp only [g, Pi.sub_apply]; ring
    linarith
  linarith

end HingeRepresentation

end Papers.arxiv_2609_02398
