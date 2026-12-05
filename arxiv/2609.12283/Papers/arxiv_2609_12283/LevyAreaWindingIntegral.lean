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

public import Papers.arxiv_2609_12283.LevyAreaPolyApprox

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# Winding-Number Integral Representation of Planar Lévy Area

This module formalizes the planar Lebesgue-integral representation of Lévy area via topological
winding numbers (`levyArea_eq_integral_windingNumber`) and the vanishing of planar Lévy area for
tree-like paths (`levyArea_eq_zero_of_isTreeLikePath`), under standard Lean axioms.

## Main declarations

- `integrable_windingNumberTotal`: Lebesgue integrability of `z₀ ↦ (windingNumberTotal ... z₀ : ℝ)`
  on `ℂ` for any continuous closed bounded-variation planar loop.
- `levyArea_eq_integral_windingNumber`: integral representation
  `levyArea γ = ∫ z₀ in (Set.range (toComplex ∘ γ))ᶜ, (windingNumberTotal ... z₀ : ℝ)` for any
  continuous closed bounded-variation planar loop `γ`.
- `levyArea_eq_zero_of_isTreeLikePath`: vanishing of `levyArea β` for every continuous
  bounded-variation tree-like planar path `β`.

## Source correspondence

Citing Walter Schachermayer, Josef Teichmann, and Valentin Tissot-Daguette, *An Elementary Proof of
the Hambly--Lyons Uniqueness Theorem* (`arXiv:2609.12283`,
`hambly_lyons_20260528.tex`):
- Section 2, Proposition `\label{prop:levyarea_winding}` and Equation
  `\label{eq:LevyvsWinding}`: `integrable_windingNumberTotal`,
  `levyArea_eq_integral_windingNumber`.
- Section 3, Lemma `\label{lem:2DTreeLikeLemma}` (vanishing planar Lévy
  area for tree-like paths): `levyArea_eq_zero_of_isTreeLikePath`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal unitInterval

namespace Papers.arxiv_2609_12283

/-! ### Uniform L¹ winding-number bound, integrability, and main theorems -/

private noncomputable def angularStieltjesSum
    (η : I → EuclideanSpace ℝ (Fin 2)) (m : ℕ) (z₀ : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range m,
    (((planarX η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.re) /
        ((planarX η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.re) ^ 2 +
          (planarY η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.im) ^ 2)) *
      (planarY η (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (m : ℝ)) -
        planarY η (0 + (k : ℝ) * (1 - 0) / (m : ℝ))) -
    ((planarY η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.im) /
        ((planarX η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.re) ^ 2 +
          (planarY η (0 + (k : ℝ) * (1 - 0) / (m : ℝ)) - z₀.im) ^ 2)) *
      (planarX η (0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (m : ℝ)) -
        planarX η (0 + (k : ℝ) * (1 - 0) / (m : ℝ))))

private lemma continuousOn_angularForm {η : I → EuclideanSpace ℝ (Fin 2)}
    (hη : Continuous η) {z₀ : ℂ} (hz₀ : z₀ ∉ Set.range (toComplex ∘ η)) :
    ContinuousOn (fun t ↦ (planarX η t - z₀.re) /
        ((planarX η t - z₀.re) ^ 2 + (planarY η t - z₀.im) ^ 2)) (Set.Icc 0 1) ∧
      ContinuousOn (fun t ↦ (planarY η t - z₀.im) /
        ((planarX η t - z₀.re) ^ 2 + (planarY η t - z₀.im) ^ 2)) (Set.Icc 0 1) := by
  have hden_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      0 < (planarX η t - z₀.re) ^ 2 + (planarY η t - z₀.im) ^ 2 := fun t ht ↦ by
    let s : I := ⟨t, ht⟩
    have hnorm : ‖toComplex (η s) - z₀‖ ^ 2 =
        (planarX η t - z₀.re) ^ 2 + (planarY η t - z₀.im) ^ 2 := by
      rw [planarX_apply η s, planarY_apply η s, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im]
      ring
    rw [← hnorm]; exact sq_pos_of_pos (norm_pos_iff.mpr fun h ↦ hz₀ ⟨s, sub_eq_zero.mp h⟩)
  have hden : ContinuousOn (fun t ↦
      (planarX η t - z₀.re) ^ 2 + (planarY η t - z₀.im) ^ 2) (Set.Icc 0 1) :=
    (((continuous_planarX hη).continuousOn.sub continuousOn_const).pow 2).add
      (((continuous_planarY hη).continuousOn.sub continuousOn_const).pow 2)
  exact ⟨((continuous_planarX hη).continuousOn.sub continuousOn_const).div hden
      fun t ht ↦ (hden_pos t ht).ne',
    ((continuous_planarY hη).continuousOn.sub continuousOn_const).div hden
      fun t ht ↦ (hden_pos t ht).ne'⟩

private lemma tendsto_angularStieltjesSum {η : I → EuclideanSpace ℝ (Fin 2)}
    (hη : IsContBV η) (hclosed : η 0 = η 1) {z₀ : ℂ}
    (hz₀ : z₀ ∉ Set.range (toComplex ∘ η)) :
    Tendsto (fun m ↦ angularStieltjesSum η m z₀) Filter.atTop
      (𝓝 (windingNumberTotal η hη.continuous hclosed z₀ : ℝ)) := by
  rw [windingNumberTotal_of_notMem_range hη.continuous hclosed hz₀]
  obtain ⟨hfx, hfy⟩ := continuousOn_angularForm hη.continuous hz₀
  have hlim := ((tendsto_stieltjesSum_uniform zero_le_one hfx hη.isContBVOn_planarY).sub
    (tendsto_stieltjesSum_uniform zero_le_one hfy hη.isContBVOn_planarX)).const_mul
      (2 * Real.pi)⁻¹
  rw [← two_pi_mul_windingNumberBV_eq_stieltjesIntegral hη hclosed z₀ hz₀,
    ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at hlim
  simpa only [angularStieltjesSum, Finset.sum_sub_distrib] using hlim

private lemma lintegral_abs_windingNumberTotal_le {η : I → EuclideanSpace ℝ (Fin 2)}
    (hη : IsContBV η) (hclosed : η 0 = η 1) {E : Set ℂ} (hE : MeasurableSet E)
    (hE_fin : volume E ≠ ∞) {δ : ℝ} (hδ : 0 < δ) :
    (∫⁻ z₀ in E, ENNReal.ofReal |(windingNumberTotal η hη.continuous hclosed z₀ : ℝ)|) ≤
      ENNReal.ofReal (((2 * Real.pi * δ + δ⁻¹ * (volume E).toReal) / (2 * Real.pi)) *
        (eVariationOn η Set.univ).toReal) := by
  let B : ℕ → ℂ → ℝ := fun m z₀ ↦
    (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range m,
      ‖toComplex (η (gridPt m k)) - z₀‖⁻¹ * ‖η (gridPt m (k + 1)) - η (gridPt m k)‖
  have hae_bound : ∀ᵐ z₀ ∂(volume.restrict E),
      ENNReal.ofReal |(windingNumberTotal η hη.continuous hclosed z₀ : ℝ)| ≤
        liminf (fun m : ℕ ↦ ENNReal.ofReal (B m z₀)) Filter.atTop := by
    filter_upwards [ae_mono Measure.restrict_le_self (compl_mem_ae_iff.mpr
      (volume_range_toComplex_eq_zero hη))] with z₀ hz₀
    rw [(ENNReal.tendsto_ofReal (tendsto_angularStieltjesSum hη hclosed hz₀).abs).liminf_eq.symm]
    refine liminf_le_liminf ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m _
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [angularStieltjesSum, B]
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * Real.pi)⁻¹)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k hk ↦ ?_)) (by positivity)
    have hk' : k < m := Finset.mem_range.mp hk
    rw [show 0 + (k : ℝ) * (1 - 0) / (m : ℝ) = (gridPt m k : ℝ) by rw [coe_gridPt hk'.le]; ring,
      show 0 + ((k + 1 : ℕ) : ℝ) * (1 - 0) / (m : ℝ) = (gridPt m (k + 1) : ℝ) by
        rw [coe_gridPt hk']; ring,
      planarX_apply, planarX_apply, planarY_apply, planarY_apply]
    let dx : ℝ := η (gridPt m (k + 1)) 0 - η (gridPt m k) 0
    let dy : ℝ := η (gridPt m (k + 1)) 1 - η (gridPt m k) 1
    let u : ℝ := η (gridPt m k) 0 - z₀.re
    let v : ℝ := η (gridPt m k) 1 - z₀.im
    have hden_eq : u ^ 2 + v ^ 2 = ‖toComplex (η (gridPt m k)) - z₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; dsimp [u, v]; ring
    have hd_eq : dx ^ 2 + dy ^ 2 = ‖η (gridPt m (k + 1)) - η (gridPt m k)‖ ^ 2 := by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Fin.sum_univ_two]; dsimp [dx, dy]; simp [sq_abs]
    have hnpos : 0 < ‖toComplex (η (gridPt m k)) - z₀‖ :=
      norm_pos_iff.mpr fun h ↦ hz₀ ⟨gridPt m k, sub_eq_zero.mp h⟩
    have hcs : |u * dy - v * dx| ≤
        ‖toComplex (η (gridPt m k)) - z₀‖ * ‖η (gridPt m (k + 1)) - η (gridPt m k)‖ := by
      rw [← abs_of_nonneg (mul_nonneg hnpos.le (norm_nonneg _)), ← sq_le_sq]
      nlinarith [sq_nonneg (u * dx + v * dy), hden_eq, hd_eq]
    rw [show u / (u ^ 2 + v ^ 2) * dy - v / (u ^ 2 + v ^ 2) * dx =
        (u * dy - v * dx) / ‖toComplex (η (gridPt m k)) - z₀‖ ^ 2 by rw [hden_eq]; ring,
      abs_div, abs_pow, abs_of_pos hnpos, sq, ← div_div, div_le_iff₀ hnpos, div_le_iff₀ hnpos]
    calc |u * dy - v * dx|
      ≤ ‖toComplex (η (gridPt m k)) - z₀‖ * ‖η (gridPt m (k + 1)) - η (gridPt m k)‖ := hcs
      _ = ‖toComplex (η (gridPt m k)) - z₀‖⁻¹ * ‖η (gridPt m (k + 1)) - η (gridPt m k)‖ *
          ‖toComplex (η (gridPt m k)) - z₀‖ * ‖toComplex (η (gridPt m k)) - z₀‖ := by
        field_simp [hnpos.ne']
  refine (lintegral_mono_ae hae_bound).trans
    ((MeasureTheory.lintegral_liminf_le fun m ↦ ENNReal.measurable_ofReal.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (continuous_const.sub continuous_id).norm.measurable.inv.mul measurable_const))).trans ?_)
  refine (liminf_le_liminf ?_).trans_eq (liminf_const (f := Filter.atTop) _)
  filter_upwards [Filter.eventually_ge_atTop 1] with m _
  have hmeas_term : ∀ k : ℕ, Measurable (fun z₀ : ℂ ↦
      ENNReal.ofReal (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ *
        ‖η (gridPt m (k + 1)) - η (gridPt m k)‖)) := fun _ ↦
    ENNReal.measurable_ofReal.comp
      ((continuous_const.sub continuous_id).norm.measurable.inv.mul measurable_const)
  have hterm : ∀ k ∈ Finset.range m,
      (∫⁻ z₀ in E, ENNReal.ofReal
        (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ * ‖η (gridPt m (k + 1)) - η (gridPt m k)‖)) ≤
      ENNReal.ofReal ((2 * Real.pi * δ + δ⁻¹ * (volume E).toReal) *
        ‖η (gridPt m (k + 1)) - η (gridPt m k)‖) := by
    intro k _
    let c : ℂ := toComplex (η (gridPt m k))
    have hsplit : (∫⁻ z₀ in E, ENNReal.ofReal ‖c - z₀‖⁻¹) ≤
        ENNReal.ofReal (2 * Real.pi * δ + δ⁻¹ * (volume E).toReal) := by
      have hout : (∫⁻ z₀ in E \ Metric.ball c δ, ENNReal.ofReal ‖c - z₀‖⁻¹) ≤
          ENNReal.ofReal (δ⁻¹ * (volume E).toReal) :=
        (setLIntegral_mono' (hE.diff measurableSet_ball) fun z₀ hz₀ ↦
          ENNReal.ofReal_le_ofReal (inv_anti₀ hδ
            (by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz₀.2))).trans
          ((lintegral_mono_set Set.sdiff_subset).trans_eq (by
            rw [lintegral_const, Measure.restrict_apply_univ,
              ENNReal.ofReal_mul (inv_nonneg.mpr hδ.le), ENNReal.ofReal_toReal hE_fin]))
      exact ((lintegral_mono_set fun z hz ↦ by_cases (fun h : z ∈ Metric.ball c δ ↦ Or.inl h)
          (fun h ↦ Or.inr ⟨hz, h⟩)).trans (lintegral_union_le _ _ _)).trans
        ((add_le_add (lintegral_ball_inv_norm_le c hδ) hout).trans_eq
          (ENNReal.ofReal_add (by positivity) (by positivity)).symm)
    simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr (norm_nonneg _))]
    have hmeas_inv : Measurable (fun z₀ : ℂ ↦
        ENNReal.ofReal ‖toComplex (η (gridPt m k)) - z₀‖⁻¹) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_const.sub continuous_id).norm.measurable.inv)
    rw [lintegral_mul_const _ hmeas_inv, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_right hsplit zero_le
  have hvar : ∑ k ∈ Finset.range m, ‖η (gridPt m (k + 1)) - η (gridPt m k)‖ ≤
      (eVariationOn η Set.univ).toReal := by
    refine (ENNReal.ofReal_le_iff_le_toReal hη.boundedVariationOn).mp ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
    simp_rw [ofReal_norm, ← eDist_eq_eNorm_sub]
    exact eVariationOn.sum_le (monotone_gridPt m) fun _ ↦ Set.mem_univ _
  have hlin_sum : ∀ n : ℕ,
      (∫⁻ z₀ in E, ∑ k ∈ Finset.range n,
        ENNReal.ofReal (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ *
          ‖η (gridPt m (k + 1)) - η (gridPt m k)‖)) =
      ∑ k ∈ Finset.range n, ∫⁻ z₀ in E,
        ENNReal.ofReal (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ *
          ‖η (gridPt m (k + 1)) - η (gridPt m k)‖) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        rw [lintegral_add_right _ (hmeas_term n), ih]
  calc (∫⁻ z₀ in E, ENNReal.ofReal (B m z₀))
    = ENNReal.ofReal (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range m, ∫⁻ z₀ in E,
        ENNReal.ofReal (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ *
          ‖η (gridPt m (k + 1)) - η (gridPt m k)‖) := by
        rw [show (fun z₀ : ℂ ↦ ENNReal.ofReal (B m z₀)) =
            fun z₀ ↦ ENNReal.ofReal (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range m,
              ENNReal.ofReal (‖toComplex (η (gridPt m k)) - z₀‖⁻¹ *
                ‖η (gridPt m (k + 1)) - η (gridPt m k)‖) by
          ext z₀; dsimp [B]
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity],
          lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hmeas_term k), hlin_sum m]
    _ ≤ ENNReal.ofReal (((2 * Real.pi * δ + δ⁻¹ * (volume E).toReal) / (2 * Real.pi)) *
          ∑ k ∈ Finset.range m, ‖η (gridPt m (k + 1)) - η (gridPt m k)‖) := by
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le).trans_eq ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← Finset.mul_sum,
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal (((2 * Real.pi * δ + δ⁻¹ * (volume E).toReal) / (2 * Real.pi)) *
          (eVariationOn η Set.univ).toReal) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hvar (by positivity))

/-- Planar Lebesgue integrability of the totalized winding number `z₀ ↦ Wind_{z₀}(γ)` for any
continuous closed bounded-variation planar loop `γ`. -/
theorem integrable_windingNumberTotal {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hclosed : γ 0 = γ 1) :
    MeasureTheory.Integrable
      (fun z₀ : ℂ ↦ (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ))
      MeasureTheory.volume := by
  obtain ⟨B, hB⟩ :=
    (isCompact_range (continuous_norm.comp (continuous_toComplex.comp hγ.continuous))).bddAbove
  let R : ℝ := max B 0 + 1
  have hR_bound : ∀ t : I, ‖toComplex (γ t)‖ < R := fun t ↦
    lt_of_le_of_lt ((hB ⟨t, rfl⟩).trans (le_max_left B 0)) (lt_add_one _)
  have hre : Measurable Complex.re := Complex.measurable_re
  have him : Measurable Complex.im := Complex.measurable_im
  refine ⟨aestronglyMeasurable_of_tendsto_ae Filter.atTop
    (fun m ↦ (Measurable.const_mul (Finset.measurable_sum _ fun _ _ ↦
      (((measurable_const.sub hre).div
        (((measurable_const.sub hre).pow_const 2).add
          ((measurable_const.sub him).pow_const 2))).mul measurable_const).sub
      (((measurable_const.sub him).div
        (((measurable_const.sub hre).pow_const 2).add
          ((measurable_const.sub him).pow_const 2))).mul measurable_const)) _).aestronglyMeasurable)
    (by filter_upwards [compl_mem_ae_iff.mpr (volume_range_toComplex_eq_zero hγ)] with z₀ hz₀
        exact tendsto_angularStieltjesSum hγ hclosed hz₀), ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hsupp : (∫⁻ z₀ : ℂ, ENNReal.ofReal ‖(windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ)‖) =
      ∫⁻ z₀ in Metric.ball (0 : ℂ) R,
        ENNReal.ofReal |(windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ)| := by
    simp_rw [Real.norm_eq_abs]; rw [← lintegral_indicator measurableSet_ball]
    refine lintegral_congr fun z₀ ↦ ?_
    by_cases hz₀ : z₀ ∈ Metric.ball (0 : ℂ) R
    · rw [indicator_of_mem hz₀]
    · simp only [Metric.mem_ball, dist_zero_right, not_lt] at hz₀
      rw [indicator_of_notMem (by simpa [Metric.mem_ball] using hz₀),
        windingNumberTotal_eq_zero_of_outside_ball hγ.continuous hclosed fun t ↦
          (hR_bound t).trans_le hz₀, Int.cast_zero, abs_zero, ENNReal.ofReal_zero]
  rw [hsupp]
  exact lt_of_le_of_lt (lintegral_abs_windingNumberTotal_le hγ hclosed measurableSet_ball
    (by simp [Complex.volume_ball, ENNReal.mul_eq_top]) zero_lt_one) ENNReal.ofReal_lt_top

private noncomputable def dyadicIdx (n : ℕ) (t : I) : ℕ :=
  min ⌊(t : ℝ) * ((2 ^ n : ℕ) : ℝ)⌋₊ (2 ^ n - 1)

private lemma dyadic_cell_bounds (n : ℕ) (t : I) :
    dyadicIdx n t < 2 ^ n ∧
    (dyadicIdx n t : ℝ) ≤ (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ∧
    (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((dyadicIdx n t + 1 : ℕ) : ℝ) ∧
    dist (gridPt (2 ^ n) (dyadicIdx n t)) t ≤ 1 / ((2 ^ n : ℕ) : ℝ) ∧
    dist (gridPt (2 ^ n) (dyadicIdx n t + 1)) t ≤ 1 / ((2 ^ n : ℕ) : ℝ) := by
  have hm_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.two_pow_pos n)
  have hk : dyadicIdx n t < 2 ^ n := Nat.lt_of_le_of_lt (Nat.min_le_right _ _)
    (Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one)
  have ht1 : (dyadicIdx n t : ℝ) ≤ (t : ℝ) * ((2 ^ n : ℕ) : ℝ) :=
    (Nat.cast_le.mpr (Nat.min_le_left _ _)).trans
      (Nat.floor_le (mul_nonneg t.2.1 (Nat.cast_nonneg _)))
  have ht2 : (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((dyadicIdx n t + 1 : ℕ) : ℝ) := by
    rcases le_or_gt ⌊(t : ℝ) * ((2 ^ n : ℕ) : ℝ)⌋₊ (2 ^ n - 1) with hle | hgt
    · dsimp [dyadicIdx]; rw [Nat.min_eq_left hle]; push_cast; exact (Nat.lt_floor_add_one _).le
    · rw [show ((dyadicIdx n t + 1 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) by
        dsimp [dyadicIdx]; rw [Nat.min_eq_right hgt.le, Nat.sub_add_cancel (Nat.one_le_of_lt hk)]]
      exact mul_le_of_le_one_left hm_pos.le t.2.2
  have hdist_cell : ∀ j : ℕ, j ≤ 2 ^ n → (j : ℝ) - 1 ≤ (t : ℝ) * ((2 ^ n : ℕ) : ℝ) →
      (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ (j : ℝ) + 1 →
      dist (gridPt (2 ^ n) j) t ≤ 1 / ((2 ^ n : ℕ) : ℝ) := fun j hj hlo hhi ↦ by
    rw [Subtype.dist_eq, coe_gridPt hj, Real.dist_eq, abs_sub_le_iff]; refine ⟨?_, ?_⟩
    · rw [sub_le_iff_le_add, div_le_iff₀ hm_pos, add_mul, one_div_mul_cancel hm_pos.ne']; nlinarith
    · rw [sub_le_iff_le_add, add_comm, ← add_div, le_div_iff₀ hm_pos]; linarith
  have ht2' : (t : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ (dyadicIdx n t : ℝ) + 1 := by
    simpa [Nat.cast_add_one] using ht2
  refine ⟨hk, ht1, ht2, hdist_cell _ hk.le (by linarith) ht2',
    hdist_cell _ hk (by rw [Nat.cast_add_one]; linarith) (by rw [Nat.cast_add_one]; linarith)⟩

private lemma eVariationOn_IccExtend_eq {E : Type*} [PseudoEMetricSpace E]
    (γ : I → E) :
    eVariationOn (Set.IccExtend zero_le_one γ) (Set.Icc 0 1) = eVariationOn γ Set.univ := by
  refine le_antisymm
    (iSup_le fun ⟨l, u, hu, hus⟩ ↦ ?_)
    (iSup_le fun ⟨l, u, hu, _⟩ ↦ ?_)
  · have hsum :
        ∑ j ∈ Finset.range l,
            edist (Set.IccExtend zero_le_one γ (u (j + 1)))
              (Set.IccExtend zero_le_one γ (u j)) =
          ∑ j ∈ Finset.range l, edist (γ ⟨u (j + 1), hus (j + 1)⟩) (γ ⟨u j, hus j⟩) :=
      Finset.sum_congr rfl fun j _ ↦
        congrArg₂ edist (Set.IccExtend_of_mem zero_le_one γ (hus (j + 1)))
          (Set.IccExtend_of_mem zero_le_one γ (hus j))
    rw [hsum]
    exact eVariationOn.sum_le (u := fun j ↦ (⟨u j, hus j⟩ : I))
      (fun _ _ hij ↦ Subtype.mk_le_mk.mpr (hu hij)) fun _ ↦ Set.mem_univ _
  · have hsum :
        ∑ j ∈ Finset.range l, edist (γ (u (j + 1))) (γ (u j)) =
          ∑ j ∈ Finset.range l,
            edist (Set.IccExtend zero_le_one γ (u (j + 1)))
              (Set.IccExtend zero_le_one γ (u j)) :=
      Finset.sum_congr rfl fun j _ ↦
        (congrArg₂ edist (Set.IccExtend_of_mem zero_le_one γ (u (j + 1)).2)
          (Set.IccExtend_of_mem zero_le_one γ (u j).2)).symm
    rw [hsum]
    exact eVariationOn.sum_le (u := fun j ↦ (u j : ℝ))
      (fun _ _ hij ↦ Subtype.coe_le_coe.mpr (hu hij)) fun j ↦ (u j).2

/-- **Winding-number integral representation of planar Lévy area** (Proposition 2.6, Equation
`\label{eq:LevyvsWinding}`): for every continuous closed
bounded-variation planar loop `γ`, `levyArea γ` equals the planar Lebesgue integral of its
integer-valued winding number `Wind_{z₀}(γ)` over `ℂ \ γ([0, 1])`. -/
theorem levyArea_eq_integral_windingNumber {γ : I → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsContBV γ) (hclosed : γ 0 = γ 1) :
    levyArea γ =
      ∫ z₀ in (Set.range (toComplex ∘ γ))ᶜ,
        (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ) ∂MeasureTheory.volume := by
  rw [(setIntegral_compl (isCompact_range (continuous_toComplex.comp hγ.continuous)).measurableSet
    (integrable_windingNumberTotal hγ hclosed)).trans
    (by rw [setIntegral_measure_zero _ (volume_range_toComplex_eq_zero hγ), sub_zero])]
  let m : ℕ → ℕ := fun n ↦ 2 ^ n
  have hm_pos : ∀ n : ℕ, (0 : ℝ) < (m n : ℝ) := fun n ↦ Nat.cast_pos.mpr (Nat.two_pow_pos n)
  let v : ℕ → ℕ → EuclideanSpace ℝ (Fin 2) := fun n k ↦ γ (gridPt (m n) k)
  let γn : ℕ → I → EuclideanSpace ℝ (Fin 2) := fun n ↦ polyPath (v n) (m n)
  have hγn_bv : ∀ n : ℕ, IsContBV (γn n) := fun n ↦ isContBV_polyPath (v n) (m n)
  have hγn_closed : ∀ n : ℕ, γn n 0 = γn n 1 := fun n ↦ by
    dsimp [γn, v]; rw [polyPath_zero, polyPath_one, gridPt_zero,
      gridPt_self Nat.one_le_two_pow, hclosed]
  have hγn_var : ∀ n : ℕ,
      (eVariationOn (γn n) Set.univ).toReal ≤ (eVariationOn γ Set.univ).toReal := fun n ↦
    ENNReal.toReal_mono hγ.boundedVariationOn ((eVariationOn_polyPath_le (v n) (m n)).trans (by
      simp_rw [ofReal_norm, ← eDist_eq_eNorm_sub]
      exact eVariationOn.sum_le (monotone_gridPt (m n)) fun _ ↦ Set.mem_univ _))
  have hmesh_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (m n : ℝ)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
  have hunif : TendstoUniformly γn γ Filter.atTop := by
    rw [Metric.tendstoUniformly_iff]; intro ε hε
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous hγ.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hmesh_lim.eventually (gt_mem_nhds hδ)] with n hmesh t
    obtain ⟨hk, ht1, ht2, hd0_t, hd1_t⟩ := dyadic_cell_bounds n t
    set k : ℕ := dyadicIdx n t
    change (t : ℝ) * (m n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) at ht2
    set s : ℝ := (t : ℝ) * (m n : ℝ) - (k : ℝ)
    have hs0 : 0 ≤ s := sub_nonneg.mpr ht1
    have hs1 : s ≤ 1 := by push_cast at ht2; dsimp [s]; linarith
    rw [dist_comm, dist_eq_norm, show γn n t - γ t =
        (1 - s) • (γ (gridPt (m n) k) - γ t) + s • (γ (gridPt (m n) (k + 1)) - γ t) by
      dsimp [γn, v]; rw [polyPath_on_seg _ hk ht1 ht2]
      rw [show (t : ℝ) * ((2 ^ n : ℕ) : ℝ) - (k : ℝ) = s from rfl]; module]
    calc ‖(1 - s) • (γ (gridPt (m n) k) - γ t) + s • (γ (gridPt (m n) (k + 1)) - γ t)‖
      ≤ (1 - s) * ‖γ (gridPt (m n) k) - γ t‖ + s * ‖γ (gridPt (m n) (k + 1)) - γ t‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hs1),
            Real.norm_of_nonneg hs0]
      _ ≤ (1 - s) * (ε / 2) + s * (ε / 2) := by
          gcongr <;> rw [← dist_eq_norm] <;>
            [exact (huc (hd0_t.trans_lt hmesh)).le; exact (huc (hd1_t.trans_lt hmesh)).le]
      _ < ε := by linarith
  let η_ext : ℝ → EuclideanSpace ℝ (Fin 2) := Set.IccExtend zero_le_one γ
  have hη_ext : IsContBVOn η_ext 0 1 := hγ.isContBVOn_extend
  have hloc : LocallyBoundedVariationOn η_ext (Set.Icc 0 1) :=
    hη_ext.boundedVariationOn.locallyBoundedVariationOn
  let φ : ℝ → ℝ := variationOnFromTo η_ext (Set.Icc 0 1) 0
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := fun x hx ↦
    (hη_ext.boundedVariationOn.continuousWithinAt_variationOnFromTo_iff
      (Set.left_mem_Icc.mpr zero_le_one) hx).mpr (hη_ext.continuousOn x hx)
  have hφ_mono : MonotoneOn φ (Set.Icc 0 1) :=
    variationOnFromTo.monotoneOn hloc (Set.left_mem_Icc.mpr zero_le_one)
  have hv_ext : ∀ n k, k ≤ m n → v n k = η_ext ((k : ℝ) / (m n : ℝ)) := fun n k hk ↦ by
    dsimp [v, η_ext]; rw [← coe_gridPt hk, Set.IccExtend_of_mem zero_le_one γ (gridPt _ _).2]
  have hcell_Icc : ∀ n k, k < m n →
      ((k : ℝ) / (m n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
      (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 ∧
      ((k : ℝ) / (m n : ℝ)) ≤ (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) := fun n k hk ↦
    ⟨⟨by positivity, (div_le_one (hm_pos n)).mpr (Nat.cast_le.mpr hk.le)⟩,
     ⟨by positivity, (div_le_one (hm_pos n)).mpr (Nat.cast_le.mpr hk)⟩,
     div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) (hm_pos n).le⟩
  have h_arc_sum : ∀ n : ℕ, ∑ k ∈ Finset.range (m n), ‖v n (k + 1) - v n k‖ ≤
      (eVariationOn γ Set.univ).toReal := fun n ↦ by
    calc ∑ k ∈ Finset.range (m n), ‖v n (k + 1) - v n k‖
      ≤ ∑ k ∈ Finset.range (m n),
          (φ (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) - φ ((k : ℝ) / (m n : ℝ))) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          obtain ⟨hm0, hm1, hle⟩ := hcell_Icc n k (Finset.mem_range.mp hk)
          rw [hv_ext n (k + 1) (Finset.mem_range.mp hk),
            hv_ext n k (Finset.mem_range.mp hk).le, ← dist_eq_norm, dist_comm]
          have hdist := LocallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo hloc
            (Set.left_mem_Icc.mpr zero_le_one) hm0 hm1
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hφ_mono hm0 hm1 hle))] at hdist
      _ = φ 1 - φ 0 := by
          rw [Finset.sum_range_sub (fun k ↦ φ ((k : ℝ) / (m n : ℝ))) (m n),
            div_self (hm_pos n).ne', Nat.cast_zero, zero_div]
      _ ≤ (eVariationOn γ Set.univ).toReal := by
          have hφ0 : φ 0 = 0 := variationOnFromTo.self _ _ _
          have hφ1 : φ 1 ≤ (eVariationOn η_ext (Set.Icc 0 1)).toReal :=
            (le_abs_self _).trans (variationOnFromTo.abs_le_eVariationOn hη_ext.boundedVariationOn)
          rw [eVariationOn_IccExtend_eq] at hφ1
          rw [hφ0, sub_zero]
          exact hφ1
  let Vγ : ℝ := (eVariationOn γ Set.univ).toReal
  have hVγ_nonneg : 0 ≤ Vγ := ENNReal.toReal_nonneg
  have hint_lim : Tendsto
      (fun n : ℕ ↦
        ∫ z₀ : ℂ, (windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ : ℝ))
      Filter.atTop
      (𝓝 (∫ z₀ : ℂ, (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    let η₁ : ℝ := ε / (2 * ((2 * Real.pi + 1) / (2 * Real.pi)) * (Vγ + 1))
    have hη₁ : 0 < η₁ := by positivity
    let μ₀ : ℝ := min (1 / 2) ((η₁ / 2) ^ 2 / (2 * (9 * Real.pi * (Vγ + 1))))
    have hμ₀ : 0 < μ₀ := by positivity
    obtain ⟨δ_arc, hδ_arc, hd_arc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) μ₀ hμ₀
    have hδ_arc' : 0 < min δ_arc μ₀ := lt_min hδ_arc hμ₀
    filter_upwards [hmesh_lim.eventually (gt_mem_nhds hδ_arc'),
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
        Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (𝓝 0)).eventually
        (gt_mem_nhds (by positivity : 0 < η₁ / 2))] with n hmesh_n hU_small
    let r : ℕ → ℝ := fun k ↦
      (φ (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) - φ ((k : ℝ) / (m n : ℝ))) + 1 / (m n : ℝ)
    have hr_pos : ∀ k < m n, 0 < r k := fun k hk ↦ by
      obtain ⟨hm0, hm1, hle⟩ := hcell_Icc n k hk
      have hmono : φ ((k : ℝ) / (m n : ℝ)) ≤ φ (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) :=
        hφ_mono hm0 hm1 hle
      dsimp [r]; positivity
    let U : Set ℂ := ⋃ k ∈ Finset.range (m n), Metric.ball (toComplex (v n k)) (3 * r k)
    have hU_meas : MeasurableSet U :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_ball
    have hU_fin : volume U ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.sum_ne_top.mpr fun k _ ↦ ?_)
        (measure_biUnion_finset_le _ _)
      simp [Complex.volume_ball, ENNReal.mul_eq_top]
    have hU_vol : (volume U).toReal ≤ (η₁ / 2) ^ 2 := by
      have hvol_le : volume U ≤ ENNReal.ofReal ((η₁ / 2) ^ 2) := by
        calc volume U
          ≤ ∑ k ∈ Finset.range (m n), volume (Metric.ball (toComplex (v n k)) (3 * r k)) :=
              measure_biUnion_finset_le _ _
          _ = ENNReal.ofReal (9 * Real.pi * ∑ k ∈ Finset.range (m n), (r k) ^ 2) := by
              rw [ENNReal.ofReal_mul (by positivity),
                ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
              simp only [Complex.volume_ball, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hrk := hr_pos k (Finset.mem_range.mp hk)
              rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_coe_nnreal,
                ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
              congr 1; have hpi : (NNReal.pi : ℝ) = Real.pi := rfl; rw [hpi]; ring
          _ ≤ ENNReal.ofReal ((η₁ / 2) ^ 2) := by
              refine ENNReal.ofReal_le_ofReal ?_
              have hr_le : ∀ k ∈ Finset.range (m n), r k ≤ 2 * μ₀ := fun k hk ↦ by
                obtain ⟨hm0, hm1, hle⟩ := hcell_Icc n k (Finset.mem_range.mp hk)
                have hdist :
                    dist (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) ((k : ℝ) / (m n : ℝ)) < δ_arc := by
                  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hle)]
                  have hstep : (((k + 1 : ℕ) : ℝ) / (m n : ℝ)) - ((k : ℝ) / (m n : ℝ)) =
                      1 / (m n : ℝ) := by push_cast; ring
                  rw [hstep]; exact lt_of_lt_of_le hmesh_n (min_le_left _ _)
                have hdiff := hd_arc _ hm1 _ hm0 hdist
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hφ_mono hm0 hm1 hle))] at hdiff
                have hmesh_mu : 1 / (m n : ℝ) < μ₀ :=
                  lt_of_lt_of_le hmesh_n (min_le_right _ _)
                dsimp [r]; linarith
              have hsum_r : ∑ k ∈ Finset.range (m n), r k ≤ Vγ + 1 := by
                have hφ1 : φ 1 ≤ (eVariationOn η_ext (Set.Icc 0 1)).toReal :=
                  (le_abs_self _).trans
                    (variationOnFromTo.abs_le_eVariationOn hη_ext.boundedVariationOn)
                rw [eVariationOn_IccExtend_eq] at hφ1
                dsimp [r, φ]
                rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                  nsmul_eq_mul, mul_one_div_cancel (hm_pos n).ne',
                  Finset.sum_range_sub (fun k ↦ variationOnFromTo η_ext (Set.Icc 0 1) 0
                    ((k : ℝ) / (m n : ℝ))) (m n),
                  div_self (hm_pos n).ne', Nat.cast_zero, zero_div, variationOnFromTo.self,
                  sub_zero]
                linarith
              calc 9 * Real.pi * ∑ k ∈ Finset.range (m n), (r k) ^ 2
                ≤ 9 * Real.pi * ∑ k ∈ Finset.range (m n), (2 * μ₀) * r k := by
                    refine mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
                    have hrk := hr_pos k (Finset.mem_range.mp hk)
                    rw [sq]; exact mul_le_mul_of_nonneg_right (hr_le k hk) hrk.le
                _ = (9 * Real.pi * (2 * μ₀)) * ∑ k ∈ Finset.range (m n), r k := by
                    rw [← Finset.mul_sum]; ring
                _ ≤ (9 * Real.pi * (2 * μ₀)) * (Vγ + 1) :=
                    mul_le_mul_of_nonneg_left hsum_r (by positivity)
                _ = (2 * (9 * Real.pi * (Vγ + 1))) * μ₀ := by ring
                _ ≤ (2 * (9 * Real.pi * (Vγ + 1))) *
                      ((η₁ / 2) ^ 2 / (2 * (9 * Real.pi * (Vγ + 1)))) :=
                    mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
                _ = (η₁ / 2) ^ 2 :=
                    mul_div_cancel₀ _ (by positivity)
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have hagree : ∀ z₀ ∉ U,
        windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ =
          windingNumberTotal γ hγ.continuous hclosed z₀ := by
      intro z₀ hz₀
      have hpt : ∀ t : I,
          2 * r (dyadicIdx n t) < ‖toComplex (γ t) - z₀‖ ∧
          2 * r (dyadicIdx n t) < ‖toComplex (γn n t) - z₀‖ ∧
          ‖toComplex (γn n t) - toComplex (γ t)‖ < ‖toComplex (γ t) - z₀‖ := by
        intro t
        obtain ⟨hk, ht1, ht2, _, _⟩ := dyadic_cell_bounds n t
        set k : ℕ := dyadicIdx n t
        change (t : ℝ) * (m n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) at ht2
        obtain ⟨hm0, hm1, hle⟩ := hcell_Icc n k hk
        have htk : (k : ℝ) / (m n : ℝ) ≤ (t : ℝ) := (div_le_iff₀ (hm_pos n)).mpr ht1
        have htk1 : (t : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / (m n : ℝ) := (le_div_iff₀ (hm_pos n)).mpr ht2
        have hd_γ : ‖toComplex (γ t) - toComplex (v n k)‖ < r k := by
          rw [← toComplex_sub, norm_toComplex, ← dist_eq_norm,
            (Set.IccExtend_of_mem zero_le_one γ t.2).symm, hv_ext n k hk.le]
          have hdist := LocallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo hloc
            (Set.left_mem_Icc.mpr zero_le_one) t.2 hm0
          rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hm0 t.2 htk))] at hdist
          have hmono := hφ_mono t.2 hm1 htk1
          dsimp [r]; linarith [div_pos zero_lt_one (hm_pos n)]
        have hd_v1 : ‖toComplex (v n (k + 1)) - toComplex (v n k)‖ < r k := by
          rw [← toComplex_sub, norm_toComplex, ← dist_eq_norm,
            hv_ext n (k + 1) hk, hv_ext n k hk.le]
          have hdist := LocallyBoundedVariationOn.dist_le_abs_sub_variationOnFromTo hloc
            (Set.left_mem_Icc.mpr zero_le_one) hm1 hm0
          rw [abs_of_nonneg (sub_nonneg.mpr (hφ_mono hm0 hm1 hle))] at hdist
          dsimp [r]; linarith [div_pos zero_lt_one (hm_pos n)]
        have hd_γn : ‖toComplex (γn n t) - toComplex (v n k)‖ < r k := by
          dsimp [γn]; rw [polyPath_on_seg (v n) hk ht1 ht2, toComplex_add, toComplex_smul,
            add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1)]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hd_v1
          push_cast at ht2; linarith
        have hz_far : 3 * r k ≤ ‖toComplex (v n k) - z₀‖ := by
          simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using
            fun hmem ↦ hz₀ (mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk, hmem⟩)
        have hfar_pt : ∀ w : EuclideanSpace ℝ (Fin 2),
            ‖toComplex w - toComplex (v n k)‖ < r k → 2 * r k < ‖toComplex w - z₀‖ := by
          intro w hw
          have := norm_sub_norm_le (toComplex (v n k) - z₀) (toComplex (v n k) - toComplex w)
          rw [sub_sub_sub_cancel_left, norm_sub_rev (toComplex (v n k)) (toComplex w)] at this
          linarith
        have h3 : ‖toComplex (γn n t) - toComplex (γ t)‖ < ‖toComplex (γ t) - z₀‖ := by
          have := norm_sub_le (toComplex (γn n t) - toComplex (v n k))
            (toComplex (γ t) - toComplex (v n k))
          rw [sub_sub_sub_cancel_right] at this; linarith [hfar_pt (γ t) hd_γ]
        exact ⟨hfar_pt (γ t) hd_γ, hfar_pt (γn n t) hd_γn, h3⟩
      have hz₁ : z₀ ∉ Set.range (toComplex ∘ γn n) := by
        rintro ⟨t, rfl⟩; have := hr_pos (dyadicIdx n t) (dyadic_cell_bounds n t).1
        have := (hpt t).2.1; simp at this; linarith
      have hz₂ : z₀ ∉ Set.range (toComplex ∘ γ) := by
        rintro ⟨t, rfl⟩; have := hr_pos (dyadicIdx n t) (dyadic_cell_bounds n t).1
        have := (hpt t).1; simp at this; linarith
      rw [windingNumberTotal_of_notMem_range (hγn_bv n).continuous (hγn_closed n) hz₁,
        windingNumberTotal_of_notMem_range hγ.continuous hclosed hz₂]
      exact windingNumberBV_eq_of_norm_sub_lt (hγn_bv n).continuous (hγn_closed n)
        hγ.continuous hclosed z₀ hz₁ hz₂ fun t ↦ (hpt t).2.2
    let δ : ℝ := √((volume U).toReal) + 1 / ((n : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hsq_le : √((volume U).toReal) ≤ η₁ / 2 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, hU_vol⟩
    have hinv_le : δ⁻¹ * (volume U).toReal ≤ η₁ / 2 := by
      have hsqrt_le : √((volume U).toReal) ≤ δ := le_add_of_nonneg_right (by positivity)
      calc δ⁻¹ * (volume U).toReal
        ≤ δ⁻¹ * (δ * (η₁ / 2)) := by
            gcongr; rw [← Real.mul_self_sqrt ENNReal.toReal_nonneg]
            nlinarith [Real.sqrt_nonneg (volume U).toReal]
        _ = η₁ / 2 := by field_simp [hδ.ne']
    have hbound_loop : ∀ (η : I → EuclideanSpace ℝ (Fin 2)) (hη : IsContBV η) (hcl : η 0 = η 1),
        (eVariationOn η Set.univ).toReal ≤ Vγ →
        |∫ z₀ in U, (windingNumberTotal η hη.continuous hcl z₀ : ℝ)| ≤
          η₁ * ((2 * Real.pi + 1) / (2 * Real.pi)) * Vγ := by
      intro η hη hcl hvar_η
      have hint_U : IntegrableOn (fun z₀ : ℂ ↦ (windingNumberTotal η hη.continuous hcl z₀ : ℝ))
          U volume := (integrable_windingNumberTotal hη hcl).integrableOn
      have habs_le : ENNReal.ofReal |∫ z₀ in U, (windingNumberTotal η hη.continuous hcl z₀ : ℝ)| ≤
          ENNReal.ofReal (((2 * Real.pi * δ + δ⁻¹ * (volume U).toReal) / (2 * Real.pi)) *
            (eVariationOn η Set.univ).toReal) :=
        (ENNReal.ofReal_le_ofReal abs_integral_le_integral_abs).trans
          ((ofReal_integral_eq_lintegral_ofReal hint_U.norm
            (Eventually.of_forall fun _ ↦ abs_nonneg _)).trans_le
            (lintegral_abs_windingNumberTotal_le hη hcl hU_meas hU_fin hδ))
      calc |∫ z₀ in U, (windingNumberTotal η hη.continuous hcl z₀ : ℝ)|
        ≤ ((2 * Real.pi * δ + δ⁻¹ * (volume U).toReal) / (2 * Real.pi)) *
            (eVariationOn η Set.univ).toReal :=
            (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp habs_le
        _ ≤ ((2 * Real.pi * η₁ + η₁) / (2 * Real.pi)) * Vγ := by
            gcongr
            · dsimp [δ]; linarith [hsq_le, hU_small]
            · linarith [hinv_le, (by positivity : 0 ≤ η₁ / 2)]
        _ = η₁ * ((2 * Real.pi + 1) / (2 * Real.pi)) * Vγ := by ring
    have hint_diff :
        (∫ z₀ : ℂ, (windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ : ℝ)) -
        (∫ z₀ : ℂ, (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ)) =
        (∫ z₀ in U, (windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ : ℝ)) -
        (∫ z₀ in U, (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ)) := by
      rw [← integral_sub (integrable_windingNumberTotal (hγn_bv n) (hγn_closed n))
          (integrable_windingNumberTotal hγ hclosed),
        ← integral_sub (integrable_windingNumberTotal (hγn_bv n) (hγn_closed n)).integrableOn
          (integrable_windingNumberTotal hγ hclosed).integrableOn]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun z₀ hz₀ ↦ by
        simp [hagree z₀ hz₀]).symm
    rw [Real.dist_eq, hint_diff]
    calc |(∫ z₀ in U, (windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ : ℝ)) -
          (∫ z₀ in U, (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ))|
      ≤ |∫ z₀ in U, (windingNumberTotal (γn n) (hγn_bv n).continuous (hγn_closed n) z₀ : ℝ)| +
          |∫ z₀ in U, (windingNumberTotal γ hγ.continuous hclosed z₀ : ℝ)| := abs_sub _ _
      _ ≤ η₁ * ((2 * Real.pi + 1) / (2 * Real.pi)) * Vγ +
            η₁ * ((2 * Real.pi + 1) / (2 * Real.pi)) * Vγ :=
          add_le_add (hbound_loop (γn n) (hγn_bv n) (hγn_closed n) (hγn_var n))
            (hbound_loop γ hγ hclosed le_rfl)
      _ = ε * (Vγ / (Vγ + 1)) := by
          dsimp [η₁]; field_simp [Real.pi_pos.ne', (by positivity : Vγ + 1 ≠ 0)]; ring
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  exact tendsto_nhds_unique (tendsto_levyArea_of_tendstoUniformly hγ hγn_bv hγn_var hunif)
    (hint_lim.congr fun n ↦ (levyArea_polyPath_eq_integral_windingNumber (v := v n) (m := m n)
      Nat.one_le_two_pow
      (by dsimp [v]; rw [gridPt_zero, gridPt_self Nat.one_le_two_pow, hclosed])).symm)

/-- **Vanishing planar Lévy area on tree-like paths** (Lemma 3.4):
every continuous bounded-variation tree-like planar path has zero Lévy area. -/
theorem levyArea_eq_zero_of_isTreeLikePath {β : I → EuclideanSpace ℝ (Fin 2)}
    (hβ : IsContBV β) (htree : IsTreeLikePath β) :
    levyArea β = 0 := by
  have hclosed : β 0 = β 1 := htree.endpoints_eq
  rw [levyArea_eq_integral_windingNumber hβ hclosed]
  refine setIntegral_eq_zero_of_forall_eq_zero fun z₀ hz₀ ↦ ?_
  rw [windingNumberTotal_of_notMem_range hβ.continuous hclosed hz₀,
    windingNumberBV_eq_zero_of_isTreeLikePath htree hclosed z₀ hz₀, Int.cast_zero]

end Papers.arxiv_2609_12283
