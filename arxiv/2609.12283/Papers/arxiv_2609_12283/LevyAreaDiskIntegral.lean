module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Schachermayer, Josef Teichmann,
   Valentin Tissot-Daguette, "An Elementary Proof of the Hambly-Lyons Uniqueness Theorem",
   arXiv:2609.12283, https://arxiv.org/abs/2609.12283. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Papers.arxiv_2609_12283.WindingFormApprox

import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.PolarCoord
import TauCeti.Topology.MetricSpace.Arclength.Basic

/-!
# Totalized Winding Numbers, Measure-Zero BV Traces, and Disk Integrals

This module defines the totalized integer-valued winding number `windingNumberTotal` on `ℂ`,
proves that the trace of any continuous bounded-variation planar curve has planar Lebesgue measure
zero (`volume_range_toComplex_eq_zero`), and establishes the disk inverse-norm bound and the
potential-theoretic disk integral formula (`integral_ball_sub_div_norm_sq`), working in Lean with
standard axioms.

## Main declarations

- `windingNumberTotal`: totalized integer-valued winding number `ℂ → ℤ` of a continuous closed
  planar loop, agreeing with `windingNumberBV` off the trace and taking the value `0` on the trace.
- `volume_range_toComplex_eq_zero`: planar Lebesgue measure zero of the trace of any continuous
  bounded-variation planar curve.
- `lintegral_ball_inv_norm_le`, `integrableOn_ball_inv_norm`: disk inverse-norm upper bound and
  local integrability on open disks in `ℂ`.
- `integral_ball_sub_div_norm_sq`: evaluation of
  `∫ z₀ in Metric.ball 0 R, conj (z - z₀) / ‖z - z₀‖²` for `z ∈ Metric.ball 0 R`.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 2, Proposition `\label{prop:levyarea_winding}` and Equation
  `\label{eq:LevyvsWinding}`: `windingNumberTotal`, `volume_range_toComplex_eq_zero`,
  `lintegral_ball_inv_norm_le`, `integrableOn_ball_inv_norm`, `integral_ball_sub_div_norm_sq`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Totalized winding number and Lebesgue measure zero of BV traces -/

/-- Totalized integer-valued winding number `Wind_{z₀}(γ)` of a continuous closed planar loop
`γ : I → EuclideanSpace ℝ (Fin 2)`, agreeing with `windingNumberBV` off the trace of `γ` and
taking the value `0` on the trace. -/
noncomputable def windingNumberTotal (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) : ℤ := by
  classical
  exact if hz₀ : z₀ ∉ Set.range (toComplex ∘ γ) then
    windingNumberBV γ hγ hclosed z₀ hz₀
  else 0

theorem windingNumberTotal_def (γ : I → EuclideanSpace ℝ (Fin 2)) (hγ : Continuous γ)
    (hclosed : γ 0 = γ 1) (z₀ : ℂ) [Decidable (z₀ ∉ Set.range (toComplex ∘ γ))] :
    windingNumberTotal γ hγ hclosed z₀ =
      if hz₀ : z₀ ∉ Set.range (toComplex ∘ γ) then
        windingNumberBV γ hγ hclosed z₀ hz₀
      else 0 := by
  unfold windingNumberTotal; split_ifs <;> rfl

@[simp]
theorem windingNumberTotal_of_notMem_range {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ γ)) :
    windingNumberTotal γ hγ hclosed z₀ = windingNumberBV γ hγ hclosed z₀ hz₀ := by
  classical rw [windingNumberTotal_def, dite_eq_left hz₀]

@[simp]
theorem windingNumberTotal_of_mem_range {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) {z₀ : ℂ}
    (hz₀ : z₀ ∈ Set.range (toComplex ∘ γ)) :
    windingNumberTotal γ hγ hclosed z₀ = 0 := by
  classical rw [windingNumberTotal_def, dite_eq_right (not_not.mpr hz₀)]

theorem windingNumberTotal_eq_zero_of_lt_norm {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) {c z₀ : ℂ}
    (hout : ∀ t : I, ‖toComplex (γ t) - c‖ < ‖z₀ - c‖) :
    windingNumberTotal γ hγ hclosed z₀ = 0 := by
  have hz₀ : z₀ ∉ Set.range (toComplex ∘ γ) := fun ⟨t, h⟩ ↦ lt_irrefl _ (h ▸ hout t)
  rw [windingNumberTotal_of_notMem_range hγ hclosed hz₀]
  exact windingNumberBV_eq_zero_of_lt_norm hγ hclosed c z₀ hz₀ hout

theorem windingNumberTotal_eq_zero_of_outside_ball {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : Continuous γ) (hclosed : γ 0 = γ 1) {z₀ : ℂ}
    (hout : ∀ t : I, ‖toComplex (γ t)‖ < ‖z₀‖) :
    windingNumberTotal γ hγ hclosed z₀ = 0 :=
  windingNumberTotal_eq_zero_of_lt_norm hγ hclosed (c := 0) (by simpa using hout)

/-- The trace of any continuous bounded-variation planar curve has planar Lebesgue measure zero. -/
theorem volume_range_toComplex_eq_zero {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) :
    MeasureTheory.volume (Set.range (toComplex ∘ γ)) = 0 := by
  let η : ℝ → ℂ := Set.IccExtend zero_le_one (toComplex ∘ γ)
  have hη_cont : ContinuousOn η (Set.Icc 0 1) :=
    (continuous_toComplex.comp hγ.continuous).Icc_extend'.continuousOn
  have hη_bv : BoundedVariationOn η (Set.Icc 0 1) := by
    refine ne_top_of_le_ne_top hγ.boundedVariationOn (iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_)
    have hsum :
        ∑ k ∈ Finset.range n, edist (η (u (k + 1))) (η (u k)) =
          ∑ k ∈ Finset.range n, edist (γ ⟨u (k + 1), hus (k + 1)⟩) (γ ⟨u k, hus k⟩) :=
      Finset.sum_congr rfl fun k _ ↦ by
        dsimp [η]
        rw [Set.IccExtend_of_mem zero_le_one _ (hus (k + 1)),
          Set.IccExtend_of_mem zero_le_one _ (hus k)]
        exact isometry_toComplex.edist_eq _ _
    rw [hsum]
    exact eVariationOn.sum_le (f := γ) (u := fun k ↦ (⟨u k, hus k⟩ : I))
      (fun _ _ hij ↦ Subtype.mk_le_mk.mpr (hu hij)) fun _ ↦ Set.mem_univ _
  let V : ℝ := (eVariationOn η (Set.Icc 0 1)).toReal
  obtain ⟨g, hg_lip, hg_fac⟩ := hη_bv.exists_arclength_factorization hη_cont zero_le_one
  rw [show Set.range (toComplex ∘ γ) = g '' Set.Icc 0 V by
    rw [← hη_bv.image_variationOnFromTo_Icc hη_cont zero_le_one, ← Set.image_comp,
      Set.EqOn.image_eq hg_fac.1]
    ext z; simp only [mem_range, Function.comp_apply, mem_image, η]
    exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.2, ht ▸ Set.IccExtend_of_mem zero_le_one (toComplex ∘ γ) t.2⟩,
      fun ⟨t, ht, hzt⟩ ↦
        ⟨⟨t, ht⟩, hzt ▸ (Set.IccExtend_of_mem zero_le_one (toComplex ∘ γ) ht).symm⟩⟩]
  have hlim0 : Tendsto (fun N : ℕ ↦ ENNReal.ofReal (Real.pi * (V + 1) ^ 2 / (N : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hreal : Tendsto (fun N : ℕ ↦ Real.pi * (V + 1) ^ 2 / (N : ℝ)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
  refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_) bot_le
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN1
  have hN : 0 < N := Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let r : ℝ := (V + 1) / (N : ℝ)
  have hr_pos : 0 < r := by positivity
  have hcov : g '' Set.Icc 0 V ⊆
      ⋃ k ∈ Finset.range N, Metric.ball (g ((k : ℝ) * V / (N : ℝ))) r := by
    rintro _ ⟨s, hs, rfl⟩
    by_cases hV0 : V = 0
    · exact mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr hN,
        by simpa [le_antisymm (hV0 ▸ hs.2) hs.1, hV0, Metric.mem_ball] using hr_pos⟩
    have hV_pos : 0 < V := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV0)
    let k : ℕ := min ⌊s * (N : ℝ) / V⌋₊ (N - 1)
    have hk_lt : k < N := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN Nat.zero_lt_one)
    refine mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt, ?_⟩
    have hk_lo : (k : ℝ) * V ≤ s * (N : ℝ) := (le_div_iff₀ hV_pos).mp
      ((Nat.cast_le.mpr (Nat.min_le_left _ _)).trans (Nat.floor_le (by positivity [hs.1])))
    have hk_hi : s * (N : ℝ) ≤ ((k : ℝ) + 1) * V := by
      rcases le_or_gt ⌊s * (N : ℝ) / V⌋₊ (N - 1) with hle | hgt
      · rw [show k = ⌊s * (N : ℝ) / V⌋₊ from Nat.min_eq_left hle]
        exact (div_le_iff₀ hV_pos).mp (Nat.lt_floor_add_one _).le
      · rw [show k = N - 1 from Nat.min_eq_right hgt.le, Nat.cast_sub hN1, Nat.cast_one]
        nlinarith [hs.2]
    rw [Metric.mem_ball]
    have hdist : dist s ((k : ℝ) * V / (N : ℝ)) < r := by
      rw [Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · dsimp [r]
        rw [← neg_div, lt_sub_iff_add_lt, ← add_div, div_lt_iff₀ hN_pos]
        nlinarith
      · dsimp [r]
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hN_pos]
        nlinarith
    exact ((hg_lip.dist_le_mul s hs _ ⟨by positivity, (div_le_iff₀ hN_pos).mpr
      (by have : (k : ℝ) ≤ N := Nat.cast_le.mpr hk_lt.le; nlinarith)⟩).trans_eq
      (by simp)).trans_lt hdist
  calc volume (g '' Set.Icc 0 V)
    ≤ ∑ k ∈ Finset.range N, volume (Metric.ball (g ((k : ℝ) * V / (N : ℝ))) r) :=
        (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
    _ = ENNReal.ofReal (Real.pi * (V + 1) ^ 2 / (N : ℝ)) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.volume_ball]
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hr_pos.le,
          ← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
        dsimp [r]; congr 1; field_simp [hN_pos.ne']

/-! ### Disk inverse-norm bound and potential-theoretic disk integral -/

private lemma ball_ae_eq_closedAnnulus (r : ℝ) :
    Metric.ball (0 : ℂ) r =ᵐ[volume] {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} := by
  rw [ae_eq_set]
  refine ⟨measure_mono_null (fun w hw ↦ ?_) (Measure.addHaar_sphere volume (0 : ℂ) r),
    measure_mono_null (fun w hw ↦ ?_) (Measure.addHaar_sphere volume (0 : ℂ) r)⟩
  · simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, mem_ofPred_eq, sub_zero] at hw
    exact (hw.2 ⟨norm_nonneg w, hw.1.le⟩).elim
  · simp only [Set.mem_sdiff, Metric.mem_ball, dist_zero_right, not_lt, mem_ofPred_eq,
      sub_zero] at hw
    rw [Metric.mem_sphere, dist_zero_right]; exact le_antisymm hw.1.2 hw.2

/-- Upper bound `2 π r` for the lower Lebesgue integral of `‖c - z₀‖⁻¹` over an open disk of
radius `r > 0`. -/
theorem lintegral_ball_inv_norm_le (c : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z₀ in Metric.ball c r, ENNReal.ofReal ‖c - z₀‖⁻¹) ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  have hlin_pre :
      (∫⁻ z₀ in Metric.ball c r, ENNReal.ofReal ‖c - z₀‖⁻¹) =
      ∫⁻ w in Metric.ball (0 : ℂ) r, ENNReal.ofReal ‖w‖⁻¹ := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
      ← (Measure.measurePreserving_sub_left volume c).lintegral_comp_emb
        (Homeomorph.subLeft c).measurableEmbedding
        ((Metric.ball (0 : ℂ) r).indicator fun w : ℂ ↦ ENNReal.ofReal ‖w‖⁻¹)]
    refine lintegral_congr fun z₀ ↦ ?_
    by_cases hz₀ : z₀ ∈ Metric.ball c r
    · rw [indicator_of_mem hz₀,
        indicator_of_mem (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz₀)]
    · rw [indicator_of_notMem hz₀,
        indicator_of_notMem (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz₀)]
  rw [hlin_pre, Measure.restrict_congr_set (ball_ae_eq_closedAnnulus r),
    show {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} = (fun w : ℂ ↦ ‖w‖) ⁻¹' Set.Icc 0 r by ext w; simp,
    ← lintegral_indicator (measurableSet_Icc.preimage continuous_norm.measurable),
    ← Complex.lintegral_comp_polarCoord_symm]
  calc (∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • ((fun w : ℂ ↦ ‖w‖) ⁻¹' Set.Icc 0 r).indicator
          (fun w : ℂ ↦ ENNReal.ofReal ‖w‖⁻¹) (Complex.polarCoord.symm p))
    ≤ ∫⁻ _ in Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi, 1 := by
        rw [← lintegral_indicator
              (Complex.polarCoord_target ▸ measurableSet_Ioi.prod measurableSet_Ioo),
          ← lintegral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
        refine lintegral_mono fun p ↦ ?_
        by_cases hp : p ∈ Complex.polarCoord.target
        · have hp' : 0 < p.1 ∧ p.2 ∈ Set.Ioo (-Real.pi) Real.pi := by
            simpa [Complex.polarCoord_target] using hp
          rw [indicator_of_mem hp, smul_eq_mul]
          by_cases hp1 : p.1 ≤ r
          · rw [indicator_of_mem (show Complex.polarCoord.symm p ∈ _ by
                  simp [abs_of_pos hp'.1, hp'.1.le, hp1]),
              Complex.norm_polarCoord_symm, abs_of_pos hp'.1,
              indicator_of_mem (s := Set.Icc (0 : ℝ) r ×ˢ Set.Icc (-Real.pi) Real.pi)
                ⟨⟨hp'.1.le, hp1⟩, hp'.2.1.le, hp'.2.2.le⟩,
              ← ENNReal.ofReal_mul hp'.1.le, mul_inv_cancel₀ hp'.1.ne', ENNReal.ofReal_one]
          · rw [indicator_of_notMem (show Complex.polarCoord.symm p ∉ _ by
                  simp [abs_of_pos hp'.1, hp1]), mul_zero]; exact bot_le
        · rw [indicator_of_notMem hp]; exact bot_le
    _ = ENNReal.ofReal (2 * Real.pi * r) := by
        rw [lintegral_const, one_mul, Measure.volume_eq_prod, Measure.restrict_apply_univ,
          Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (sub_nonneg.mpr hr.le)]; congr 1; ring

/-- Integrability of `z₀ ↦ ‖c - z₀‖⁻¹` on `Metric.ball c r` for `r > 0`, with integral bounded by
`2 π r`. -/
theorem integrableOn_ball_inv_norm (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun z₀ : ℂ ↦ ‖c - z₀‖⁻¹) (Metric.ball c r) volume ∧
      ∫ z₀ in Metric.ball c r, ‖c - z₀‖⁻¹ ≤ 2 * Real.pi * r := by
  have hint : IntegrableOn (fun z₀ : ℂ ↦ ‖c - z₀‖⁻¹) (Metric.ball c r) volume :=
    ⟨(by fun_prop : Measurable fun z₀ : ℂ ↦ ‖c - z₀‖⁻¹
      ).aestronglyMeasurable.mono_measure Measure.restrict_le_self, by
      rw [hasFiniteIntegral_iff_norm]
      simp_rw [Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      exact lt_of_le_of_lt (lintegral_ball_inv_norm_le c hr) ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun _ ↦ inv_nonneg.mpr (norm_nonneg _))]
  exact lintegral_ball_inv_norm_le c hr

private lemma integral_Icc_pi_poisson_kernel {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hne : r ≠ a) :
    ∫ θ in (-Real.pi)..Real.pi,
        (a - r * Real.cos θ) / (a ^ 2 + r ^ 2 - 2 * a * r * Real.cos θ) =
      if r < a then 2 * Real.pi / a else 0 := by
  have hden_pos : ∀ θ : ℝ, 0 < a ^ 2 + r ^ 2 - 2 * a * r * Real.cos θ := fun θ ↦ by
    nlinarith [Real.cos_le_one θ, sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm),
      show (0 : ℝ) ≤ 2 * a * r by positivity]
  let h : ℝ → ℝ := fun θ ↦ (a - r * Real.cos θ) / (a ^ 2 + r ^ 2 - 2 * a * r * Real.cos θ)
  have hh_cont : Continuous h := by unfold h; fun_prop (disch := intro θ; exact (hden_pos θ).ne')
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
    (hh_cont.intervalIntegrable _ _) (hh_cont.intervalIntegrable _ _)]
  have hneg := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi) (f := h)
  rw [neg_zero, show (fun θ : ℝ ↦ h (-θ)) = h by ext θ; dsimp [h]; rw [Real.cos_neg]] at hneg
  rw [show (∫ θ in (-Real.pi)..0, h θ) + ∫ θ in (0 : ℝ)..Real.pi, h θ =
    2 * ∫ θ in (0 : ℝ)..Real.pi, h θ by linarith]
  let c : ℝ := (a + r) / (a - r)
  let F : ℝ → ℝ := fun θ ↦ (θ + 2 * Real.arctan (c * Real.tan (θ / 2))) / (2 * a)
  have hF_deriv : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, HasDerivAt F (h θ) θ := fun θ hθ ↦ by
    have hhalf : θ / 2 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have htan : HasDerivAt (fun s : ℝ ↦ Real.tan (s / 2))
        ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)) θ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_tan_of_mem_Ioo hhalf).comp θ ((hasDerivAt_id θ).div_const 2)
    have harctan : HasDerivAt (fun s : ℝ ↦ Real.arctan (c * Real.tan (s / 2)))
        (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
          (c * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2)))) θ := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_arctan (c * Real.tan (θ / 2))).comp θ (htan.const_mul c)
    have halg : (1 + 2 * (1 / (1 + (c * Real.tan (θ / 2)) ^ 2) *
        (c * ((1 / Real.cos (θ / 2) ^ 2) * (1 / 2))))) / (2 * a) = h θ := by
      have hsin_cos := Real.sin_sq_add_cos_sq (θ / 2)
      have hcos2 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        have h2 := Real.cos_two_mul (θ / 2); rw [show 2 * (θ / 2) = θ by ring] at h2; linarith
      rw [Real.tan_eq_sin_div_cos]; dsimp [h, c]; rw [hcos2]
      have hden_pos' :
          0 < (a - r) ^ 2 * Real.cos (θ / 2) ^ 2 + (a + r) ^ 2 * Real.sin (θ / 2) ^ 2 := by
        rw [show (a - r) ^ 2 * Real.cos (θ / 2) ^ 2 + (a + r) ^ 2 * Real.sin (θ / 2) ^ 2 =
            a ^ 2 + r ^ 2 - 2 * a * r * Real.cos θ by
          rw [hcos2]; linear_combination (a ^ 2 + r ^ 2) * hsin_cos]
        exact hden_pos θ
      have hden_orig :
          a ^ 2 + r ^ 2 - 2 * a * r * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) ≠ 0 := by
        rw [← hcos2]; exact (hden_pos θ).ne'
      field_simp [ha.ne', (Real.cos_pos_of_mem_Ioo hhalf).ne', (sub_ne_zero.mpr hne.symm),
        hden_pos'.ne', hden_orig]
      rw [show Real.cos (θ / 2) ^ 2 = 1 - Real.sin (θ / 2) ^ 2 by linarith [hsin_cos]]; ring
    exact halg ▸ ((hasDerivAt_id θ).add (harctan.const_mul 2)).div_const (2 * a)
  let b_seq : ℕ → ℝ := fun n ↦ Real.pi - Real.pi / ((n : ℝ) + 2)
  have hb_mem : ∀ n : ℕ, b_seq n ∈ Set.Ioo (0 : ℝ) Real.pi := fun n ↦
    ⟨sub_pos.mpr ((div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
      (by nlinarith [Real.pi_pos])), sub_lt_self _ (div_pos Real.pi_pos (by positivity))⟩
  have hb_lim : Tendsto b_seq Filter.atTop (𝓝 Real.pi) := by
    simpa [b_seq] using (tendsto_const_nhds (x := Real.pi)).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have htan_lim : Tendsto (fun n : ℕ ↦ Real.tan (b_seq n / 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_tan_pi_div_two.comp (tendsto_nhdsWithin_iff.mpr ⟨hb_lim.div_const 2,
      Eventually.of_forall fun n ↦ div_lt_div_of_pos_right (hb_mem n).2 zero_lt_two⟩)
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..b_seq n, h θ)
      Filter.atTop (𝓝 (∫ θ in (0 : ℝ)..Real.pi, h θ)) :=
    ((intervalIntegral.continuous_primitive (fun a b ↦ hh_cont.intervalIntegrable a b) 0
      ).continuousAt.tendsto.comp hb_lim)
  have hlim_rhs : Tendsto (fun n : ℕ ↦ F (b_seq n)) Filter.atTop
      (𝓝 ((Real.pi + 2 * (if r < a then Real.pi / 2 else -(Real.pi / 2))) / (2 * a))) := by
    have harctan_lim : Tendsto (fun n : ℕ ↦ Real.arctan (c * Real.tan (b_seq n / 2)))
        Filter.atTop (𝓝 (if r < a then Real.pi / 2 else -(Real.pi / 2))) := by
      split_ifs with hlt
      · exact (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
          (htan_lim.const_mul_atTop (div_pos (by positivity) (sub_pos.mpr hlt)))
      · exact (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
          (htan_lim.const_mul_atTop_of_neg (div_neg_of_pos_of_neg (by positivity)
            (sub_neg.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne.symm))))
    exact (hb_lim.add (harctan_lim.const_mul 2)).div_const (2 * a)
  have hlim_eq : Tendsto (fun n : ℕ ↦ ∫ θ in (0 : ℝ)..b_seq n, h θ) Filter.atTop
      (𝓝 ((Real.pi + 2 * (if r < a then Real.pi / 2 else -(Real.pi / 2))) / (2 * a))) :=
    hlim_rhs.congr fun n ↦ by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ hθ ↦ hF_deriv θ
        (Set.uIcc_of_le (hb_mem n).1.le ▸ hθ |> fun h' ↦
          ⟨by linarith [h'.1, Real.pi_pos], by linarith [h'.2, (hb_mem n).2]⟩))
        (hh_cont.intervalIntegrable 0 (b_seq n))]
      simp [F]
  rw [tendsto_nhds_unique hlim_int hlim_eq]
  split_ifs <;> field_simp [ha.ne'] <;> ring

/-- Pointwise norm bound `‖(conj w / ‖w‖²) * d‖ ≤ ‖w‖⁻¹ * ‖d‖` on `ℂ`. -/
theorem norm_conj_div_norm_sq_mul_le (w d : ℂ) :
    ‖(starRingEnd ℂ w / (‖w‖ ^ 2 : ℂ)) * d‖ ≤ ‖w‖⁻¹ * ‖d‖ := by
  by_cases hw0 : w = 0
  · simp [hw0]
  · have hnpos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    rw [norm_mul, norm_div, Complex.norm_conj, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), sq, ← div_div, div_self hnpos.ne', one_div]

/-- **Potential-theoretic disk integral**: for `R > 0` and `z ∈ Metric.ball (0 : ℂ) R`,
`∫ z₀ in Metric.ball (0 : ℂ) R, conj (z - z₀) / ‖z - z₀‖² = π * conj z`. -/
theorem integral_ball_sub_div_norm_sq {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ∫ z₀ in Metric.ball (0 : ℂ) R, starRingEnd ℂ (z - z₀) / (‖z - z₀‖ ^ 2 : ℂ) =
      (Real.pi : ℂ) * starRingEnd ℂ z := by
  by_cases hz0 : z = 0
  · subst hz0; simp only [zero_sub, map_neg, norm_neg, map_zero, mul_zero]
    have hneg_eq :
        (∫ z₀ in Metric.ball (0 : ℂ) R, -starRingEnd ℂ z₀ / (‖z₀‖ ^ 2 : ℂ)) =
        -(∫ z₀ in Metric.ball (0 : ℂ) R, -starRingEnd ℂ z₀ / (‖z₀‖ ^ 2 : ℂ)) := by
      conv_lhs =>
        rw [← (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
          (Homeomorph.neg ℂ).measurableEmbedding
          (fun w : ℂ ↦ -starRingEnd ℂ w / (‖w‖ ^ 2 : ℂ)) (Metric.ball (0 : ℂ) R),
          show (Neg.neg : ℂ → ℂ) ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball (0 : ℂ) R by
            ext w; simp [Metric.mem_ball]]
      simp only [map_neg, neg_neg, norm_neg, neg_div, integral_neg]
    exact Complex.ext
      (by have h := congrArg Complex.re hneg_eq; simp only [Complex.neg_re, Complex.zero_re] at h ⊢
          linarith)
      (by have h := congrArg Complex.im hneg_eq; simp only [Complex.neg_im, Complex.zero_im] at h ⊢
          linarith)
  let a : ℝ := ‖z‖
  have ha : 0 < a := norm_pos_iff.mpr hz0
  have haR : a < R := by simpa [a, Metric.mem_ball] using hz
  let u : ℂ := z / (a : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u, a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), div_self ha.ne']
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm]; exact one_ne_zero)
  have hz_eq : z = u * (a : ℂ) := (div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr ha.ne')).symm
  let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun w ↦ u * w, map_add' := mul_add u,
      map_smul' := fun c w ↦ by simp only [RingHom.id_apply, Complex.real_smul]; ring,
      invFun := fun w ↦ u⁻¹ * w, left_inv := inv_mul_cancel_left₀ hu_ne,
      right_inv := mul_inv_cancel_left₀ hu_ne,
      norm_map' := fun w ↦ by change ‖u * w‖ = ‖w‖; rw [norm_mul, hu_norm, one_mul] }
  suffices hreal :
      ∫ w in Metric.ball (0 : ℂ) R, starRingEnd ℂ ((a : ℂ) - w) / (‖(a : ℂ) - w‖ ^ 2 : ℂ) =
        (Real.pi : ℂ) * (a : ℂ) by
    rw [← rot.measurePreserving.setIntegral_preimage_emb rot.toHomeomorph.measurableEmbedding
      (fun z₀ : ℂ ↦ starRingEnd ℂ (z - z₀) / (‖z - z₀‖ ^ 2 : ℂ)) (Metric.ball (0 : ℂ) R),
      show rot ⁻¹' Metric.ball (0 : ℂ) R = Metric.ball (0 : ℂ) R by
        ext w; simp [rot, Metric.mem_ball, hu_norm],
      show (fun w : ℂ ↦ starRingEnd ℂ (z - rot w) / (‖z - rot w‖ ^ 2 : ℂ)) =
        fun w : ℂ ↦ starRingEnd ℂ u * (starRingEnd ℂ ((a : ℂ) - w) / (‖(a : ℂ) - w‖ ^ 2 : ℂ)) by
          ext w; change starRingEnd ℂ (z - u * w) / (‖z - u * w‖ ^ 2 : ℂ) = _
          rw [hz_eq, ← mul_sub, map_mul, norm_mul, hu_norm, one_mul, mul_div_assoc],
      integral_const_mul, hreal, hz_eq, map_mul, Complex.conj_ofReal]; ring
  rw [Measure.restrict_congr_set (ball_ae_eq_closedAnnulus R)]
  have hpolar := Complex.integral_comp_polarCoord_symm_Icc
    (fun w : ℂ ↦ starRingEnd ℂ ((a : ℂ) - w) / (‖(a : ℂ) - w‖ ^ 2 : ℂ)) 0 le_rfl (b := R)
  simp only [zero_add] at hpolar
  rw [show Set.Icc ((0 : ℝ), -Real.pi) (R, Real.pi) =
      Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi by
    ext p; simp [Set.Icc, Prod.le_def, and_assoc, and_left_comm], Measure.volume_eq_prod] at hpolar
  rw [← hpolar]
  let G : ℝ × ℝ → ℂ := fun p ↦ p.1 •
    (starRingEnd ℂ ((a : ℂ) - Complex.polarCoord.symm p) /
      (‖(a : ℂ) - Complex.polarCoord.symm p‖ ^ 2 : ℂ))
  have hG_int : IntegrableOn G (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-Real.pi) Real.pi)
      (volume.prod volume) := by
    let f : ℂ → ℂ := (Metric.closedBall (0 : ℂ) R).indicator
      fun w ↦ starRingEnd ℂ ((a : ℂ) - w) / (‖(a : ℂ) - w‖ ^ 2 : ℂ)
    have hf_meas : Measurable f :=
      ((Complex.conjCLE.continuous.measurable.comp (measurable_const.sub measurable_id)).div
        ((Complex.continuous_ofReal.measurable.comp
          (continuous_const.sub continuous_id).measurable.norm).pow_const 2)).indicator
        measurableSet_closedBall
    have hf_int : Integrable f volume := by
      refine ((integrableOn_ball_inv_norm (a : ℂ)
          (by positivity : 0 < a + R + 1)).1.integrable_indicator
        measurableSet_ball).mono' hf_meas.aestronglyMeasurable
        (Eventually.of_forall fun w ↦ ?_)
      by_cases hw : w ∈ Metric.closedBall (0 : ℂ) R
      · have hw_ball : w ∈ Metric.ball (a : ℂ) (a + R + 1) := by
          simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero] at hw ⊢
          calc ‖w - (a : ℂ)‖ ≤ ‖w‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
            _ < a + R + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; linarith
        dsimp [f]; rw [indicator_of_mem hw, indicator_of_mem hw_ball]
        simpa using norm_conj_div_norm_sq_mul_le ((a : ℂ) - w) 1
      · dsimp [f]; rw [indicator_of_notMem hw, norm_zero]
        exact indicator_nonneg (fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)) w
    refine ((hf_int.comp_complexPolarCoord_symm.mono_set
      (s := Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi)
      fun _ hp ↦ ⟨hp.1.1, hp.2⟩).congr_fun (fun p hp ↦ ?_)
      (measurableSet_Ioo.prod measurableSet_Ioo)).congr_set_ae (by
        filter_upwards [QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
            (Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := R)).symm,
          QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
            (Ioo_ae_eq_Icc (a := -Real.pi) (b := Real.pi)).symm] with p hp1 hp2
        simp only [Set.mem_prod, hp1, hp2])
    dsimp [G, f]; rw [indicator_of_mem (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
        abs_of_pos hp.1.1]; exact hp.1.2.le)]
  rw [MeasureTheory.setIntegral_prod _ hG_int,
    setIntegral_congr_set (Ioc_ae_eq_Icc (a := (0 : ℝ)) (b := R)).symm,
    ← intervalIntegral.integral_of_le hR.le]
  simp_rw [setIntegral_congr_set (Ioc_ae_eq_Icc (a := -Real.pi) (b := Real.pi)).symm,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hinner_ae :
      ∀ᵐ r : ℝ, r ∈ Set.uIoc (0 : ℝ) R →
        (∫ θ in (-Real.pi)..Real.pi, G (r, θ)) =
          ((if r < a then 2 * Real.pi * r / a else 0 : ℝ) : ℂ) := by
    filter_upwards [show ∀ᵐ r : ℝ, r ≠ 0 by simp [ae_iff, measure_singleton],
      show ∀ᵐ r : ℝ, r ≠ a by simp [ae_iff, measure_singleton]] with r hr0 hra hr_mem
    rw [Set.uIoc_of_le hR.le] at hr_mem
    have hr_pos : 0 < r := hr_mem.1
    let D : ℝ → ℝ := fun θ ↦ a ^ 2 + r ^ 2 - 2 * a * r * Real.cos θ
    have hD_pos : ∀ θ : ℝ, 0 < D θ := fun θ ↦ by
      dsimp [D]; nlinarith [Real.cos_le_one θ, sq_pos_of_ne_zero (sub_ne_zero.mpr hra.symm),
        show (0 : ℝ) ≤ 2 * a * r by positivity]
    have hG_decomp : ∀ θ : ℝ, G (r, θ) =
        ((r * (a - r * Real.cos θ) / D θ : ℝ) : ℂ) +
        ((r ^ 2 * Real.sin θ / D θ : ℝ) : ℂ) * Complex.I := fun θ ↦ by
      dsimp [G]; rw [Complex.polarCoord_symm_apply]
      have hnorm_sq : (‖(a : ℂ) - (r : ℂ) * (Real.cos θ + Real.sin θ * Complex.I)‖ ^ 2 : ℂ) =
          ((D θ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_pow, Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.add_re,
          Complex.mul_im, Complex.I_re, mul_zero, sub_zero, Complex.I_im, mul_one,
          Complex.sub_im, Complex.ofReal_im, Complex.add_im, zero_add, zero_sub]
        congr 1; dsimp [D]; linear_combination r ^ 2 * Real.sin_sq_add_cos_sq θ
      rw [hnorm_sq, div_eq_mul_inv, ← Complex.ofReal_inv]
      apply Complex.ext <;>
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
          Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
          mul_zero, mul_one, sub_zero, zero_add, zero_sub, mul_neg, neg_mul] <;> ring
    simp_rw [hG_decomp]
    have hre_cont : Continuous (fun θ : ℝ ↦ r * (a - r * Real.cos θ) / D θ) := by
      unfold D; fun_prop (disch := intro θ; exact (hD_pos θ).ne')
    have him_cont : Continuous (fun θ : ℝ ↦ r ^ 2 * Real.sin θ / D θ) := by
      unfold D; fun_prop (disch := intro θ; exact (hD_pos θ).ne')
    rw [intervalIntegral.integral_add
        (f := fun θ : ℝ ↦ ((r * (a - r * Real.cos θ) / D θ : ℝ) : ℂ))
        (g := fun θ : ℝ ↦ ((r ^ 2 * Real.sin θ / D θ : ℝ) : ℂ) * Complex.I)
        ((Complex.continuous_ofReal.comp hre_cont).intervalIntegrable _ _)
        (((Complex.continuous_ofReal.comp him_cont).mul continuous_const).intervalIntegrable _ _),
      intervalIntegral.integral_ofReal, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_ofReal]
    have him_zero : ∫ θ in (-Real.pi)..Real.pi, r ^ 2 * Real.sin θ / D θ = 0 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (him_cont.intervalIntegrable (-Real.pi) 0) (him_cont.intervalIntegrable 0 Real.pi)]
      have h1 := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi)
        (f := fun θ : ℝ ↦ r ^ 2 * Real.sin θ / D θ)
      rw [neg_zero, show (fun θ : ℝ ↦ r ^ 2 * Real.sin (-θ) / D (-θ)) =
          fun θ : ℝ ↦ -(r ^ 2 * Real.sin θ / D θ) by
        ext θ; dsimp [D]; rw [Real.sin_neg, Real.cos_neg]; ring,
        intervalIntegral.integral_neg] at h1; linarith
    have hre_val : ∫ θ in (-Real.pi)..Real.pi, r * (a - r * Real.cos θ) / D θ =
        if r < a then 2 * Real.pi * r / a else 0 := by
      rw [show (fun θ : ℝ ↦ r * (a - r * Real.cos θ) / D θ) =
          fun θ : ℝ ↦ r * ((a - r * Real.cos θ) / D θ) by ext θ; ring,
        intervalIntegral.integral_const_mul, integral_Icc_pi_poisson_kernel ha hr_pos hra]
      split_ifs <;> ring
    rw [him_zero, hre_val, Complex.ofReal_zero, zero_mul, add_zero]
  let φ_r : ℝ → ℂ := fun r ↦ ((if r < a then 2 * Real.pi * r / a else 0 : ℝ) : ℂ)
  have hφ_int : ∀ c d : ℝ, IntervalIntegrable φ_r volume c d := fun c d ↦ by
    refine (IntegrableOn.of_bound (by simp)
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_const.mul measurable_id).div_const a).ite measurableSet_Iio measurable_const)
      ).aestronglyMeasurable (2 * Real.pi * (max |c| |d|) / a) ?_).intervalIntegrable
    rw [ae_restrict_iff' measurableSet_uIcc]; refine Eventually.of_forall fun r hr ↦ ?_
    dsimp [φ_r]; rw [Complex.norm_real, Real.norm_eq_abs]
    split_ifs
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi), abs_of_pos ha]
      rcases Set.mem_uIcc.mp hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have : |r| ≤ max |c| |d| := abs_le.mpr
          ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le c).trans h1),
            h2.trans ((le_abs_self d).trans (le_max_right _ _))⟩
        gcongr
      · have : |r| ≤ max |c| |d| := abs_le.mpr
          ⟨(neg_le_neg (le_max_right _ _)).trans ((neg_abs_le d).trans h1),
            h2.trans ((le_abs_self c).trans (le_max_left _ _))⟩
        gcongr
    · simp only [abs_zero]; positivity
  have hint1 : ∫ r in (0 : ℝ)..a, φ_r r = ∫ r in (0 : ℝ)..a, ((2 * Real.pi * r / a : ℝ) : ℂ) :=
    intervalIntegral.integral_congr_ae (by
      filter_upwards [show ∀ᵐ r : ℝ, r ≠ a by simp [ae_iff, measure_singleton]] with r hra hr
      rw [Set.uIoc_of_le ha.le] at hr; dsimp [φ_r]
      rw [ite_eq_left_iff.mpr fun h ↦ (h (lt_of_le_of_ne hr.2 hra)).elim])
  have hint2 : ∫ r in a..R, φ_r r = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := R) (μ := volume) (E := ℂ)]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun r hr ↦ ?_)
    rw [Set.uIoc_of_le haR.le] at hr; dsimp [φ_r]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hr.1.le h).elim, Complex.ofReal_zero]
  rw [intervalIntegral.integral_congr_ae hinner_ae,
    ← intervalIntegral.integral_add_adjacent_intervals (b := a) (hφ_int 0 a) (hφ_int a R),
    hint1, hint2, add_zero, intervalIntegral.integral_ofReal,
    show (fun r : ℝ ↦ 2 * Real.pi * r / a) = fun r : ℝ ↦ (2 * Real.pi / a) * r by ext r; ring,
    intervalIntegral.integral_const_mul, integral_id]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_pow]
  field_simp [ha.ne']

end Papers.arxiv_2609_12283
