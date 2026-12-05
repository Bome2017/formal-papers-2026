module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Abdelkader, David M. Mount, "Convex
   Approximation and the Hilbert Geometry", arXiv:2607.28885, https://arxiv.org/abs/2607.28885,
   DOI: https://doi.org/10.1137/1.9781611977936.2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28885.Delone
public import Papers.arxiv_2607_28885.NearPolarity

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Hilbert Volume Entropy and Delone Set Size Bound (Theorem 3.1)

This module proves Theorem 3.1 (`size-bound.thm`) of Abdelkader and Mount,
*"Convex Approximation and the Hilbert Geometry"* (`arXiv:2607.28885`), unconditionally under
standard Lean axioms:

- `lintegral_inv_volume_macbeathRegion_le`: for every `d ≥ 2`, `γ ∈ (0, 1]`, `γ`-canonical convex
  body `K ⊆ ℝᵈ`, and `0 < δ < 1`,
  `∫_{(1-δ) K} vol(M^1_K(z))⁻¹ dz ≤ C(d, γ) (1 / δ)^{(d-1)/2}`
  (and `≤ C(γ) (1 + log (1 / δ))` when `d = 1`).
- `hilbert_ball_volume_bound`: Hilbert ball volume-entropy bound
  `∫_{B_K(0, r)} vol(M^1_K(z))⁻¹ dz ≤ C(d, γ) e^{(d-1) r}` for `d ≥ 2`.
- `delone_size_bound_approx` / `delone_size_bound_approx_dim_one`: parametric Delone-packing
  cardinality bounds for any `κ`-approximate Macbeath ellipsoid family (reused for the
  constructively rounded `2√d`-ellipsoids in `Construction.lean`).
- **Theorem 3.1 (`delone_size_bound`, `size-bound.thm`)**: for `d ≥ 2` and any `γ`-canonical
  convex body `K ⊆ ℝᵈ`, every packing set (and hence every maximal Delone set) `X_ε ⊆ K_ε`
  satisfies `|X_ε| ≤ C(d, γ) (1 / ε)^{(d-1)/2}`, together with the sharp `d = 1` bound
  `delone_size_bound_dim_one` (`|X_ε| ≤ C(γ) (1 + log (1 / ε))`).

## Main results

* `Papers.arxiv_2607_28885.lintegral_inv_volume_macbeathRegion_le`
* `Papers.arxiv_2607_28885.hilbert_ball_volume_bound`
* `Papers.arxiv_2607_28885.delone_size_bound_approx`
* `Papers.arxiv_2607_28885.delone_size_bound`
* `Papers.arxiv_2607_28885.delone_size_bound_dim_one`
-/

public section

namespace Papers.arxiv_2607_28885

open Metric Set Topology MeasureTheory
open scoped Pointwise ENNReal RealInnerProductSpace

/-! ### Layer-Cake Representation and Radial `τ`-Integrals -/

/-- Layer-cake upper bound for `(1 - t)^{-(d+1)}` when `t ≤ 1 - δ` and `0 < δ ≤ 1/8`. -/
private theorem ofReal_inv_one_sub_pow_le' (d : ℕ) {δ t : ℝ}
    (hδ0 : 0 < δ) (_hδ8 : δ ≤ 1 / 8) (ht : t ≤ 1 - δ) :
    ENNReal.ofReal (((1 - t)⁻¹) ^ (d + 1)) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) +
        ENNReal.ofReal ((d : ℝ) + 1) *
          ∫⁻ τ in Set.Ioc δ (1 / 8),
            ({ τ : ℝ | 1 - τ ≤ t }).indicator (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
  by_cases ht78 : t ≤ 7 / 8
  · have h1mt : (1 / 8 : ℝ) ≤ 1 - t := by linarith
    have hinv : (1 - t)⁻¹ ≤ 8 := by
      have : (8 : ℝ) = (1 / 8 : ℝ)⁻¹ := by norm_num
      rw [this]
      exact inv_anti₀ (by norm_num) h1mt
    have hpow : ((1 - t)⁻¹) ^ (d + 1) ≤ (8 : ℝ) ^ (d + 1) :=
      pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) hinv _
    exact (ENNReal.ofReal_le_ofReal hpow).trans le_self_add
  · push Not at ht78
    set s : ℝ := 1 - t
    have hs_ge : δ ≤ s := by dsimp [s]; linarith
    have hs_pos : 0 < s := lt_of_lt_of_le hδ0 hs_ge
    have hs_lt : s < 1 / 8 := by dsimp [s]; linarith
    have hsub_ioc : Set.Ioc s (1 / 8) ⊆ { τ : ℝ | 1 - τ ≤ t } ∩ Set.Ioc δ (1 / 8) := by
      intro τ hτ
      have hτ1 : 1 - t < τ := hτ.1
      exact ⟨show 1 - τ ≤ t by linarith, lt_of_le_of_lt hs_ge hτ.1, hτ.2⟩
    have hmeas_set : MeasurableSet { τ : ℝ | 1 - τ ≤ t } :=
      (isClosed_le (continuous_const.sub continuous_id) continuous_const).measurableSet
    have hge_ioc :
        (∫⁻ τ in Set.Ioc s (1 / 8), ENNReal.ofReal (τ⁻¹ ^ (d + 2))) ≤
          ∫⁻ τ in Set.Ioc δ (1 / 8),
            ({ τ : ℝ | 1 - τ ≤ t }).indicator (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
      rw [setLIntegral_indicator hmeas_set]
      exact lintegral_mono_set hsub_ioc
    -- Compute `∫_s^{1/8} τ^{-(d+2)} dτ` via `integral_rpow`.
    have hrpow_eq : ∀ τ ∈ Set.Ioc s (1 / 8),
        τ⁻¹ ^ (d + 2) = τ ^ (-((d : ℝ) + 2)) := fun τ hτ => by
      have hτ0 : 0 < τ := lt_trans hs_pos hτ.1
      have hnat : ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [Real.rpow_neg hτ0.le, hnat, Real.rpow_natCast, inv_pow]
    have hint_cont : ContinuousOn (fun τ : ℝ => τ ^ (-((d : ℝ) + 2))) (Set.Icc s (1 / 8)) := by
      refine ContinuousOn.rpow_const continuousOn_id fun τ hτ => Or.inl ?_
      exact (lt_of_lt_of_le hs_pos hτ.1).ne'
    have hint_int : IntegrableOn (fun τ : ℝ => τ ^ (-((d : ℝ) + 2))) (Set.Ioc s (1 / 8)) volume :=
      (hint_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    have hnn_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc s (1 / 8)), 0 ≤ τ ^ (-((d : ℝ) + 2)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      exact Real.rpow_nonneg (lt_trans hs_pos hτ.1).le _
    have hlint_eq : (∫⁻ τ in Set.Ioc s (1 / 8), ENNReal.ofReal (τ⁻¹ ^ (d + 2))) =
        ENNReal.ofReal (∫ τ in s..(1 / 8), τ ^ (-((d : ℝ) + 2))) := by
      rw [intervalIntegral.integral_of_le hs_lt.le,
        MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_int hnn_ae]
      refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
      rw [hrpow_eq τ hτ]
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc s (1 / 8) := by
      rw [Set.uIcc_of_le hs_lt.le]
      rintro ⟨h0, _⟩; linarith
    have hint_val : (∫ τ in s..(1 / 8), τ ^ (-((d : ℝ) + 2))) =
        (((1 / 8 : ℝ) ^ (-((d : ℝ) + 1)) - s ^ (-((d : ℝ) + 1))) / (-((d : ℝ) + 1))) := by
      have h := integral_rpow (a := s) (b := 1 / 8) (r := -((d : ℝ) + 2))
        (Or.inr ⟨by linarith, h0_notMem⟩)
      have hexp : -((d : ℝ) + 2) + 1 = -((d : ℝ) + 1) := by ring
      rw [hexp] at h
      exact h
    have hval_pos : ((d : ℝ) + 1) * (∫ τ in s..(1 / 8), τ ^ (-((d : ℝ) + 2))) =
        (s⁻¹) ^ (d + 1) - (8 : ℝ) ^ (d + 1) := by
      rw [hint_val]
      have hd1_ne : (d : ℝ) + 1 ≠ 0 := by positivity
      have hs_rpow : s ^ (-((d : ℝ) + 1)) = (s⁻¹) ^ (d + 1) := by
        rw [Real.rpow_neg hs_pos.le]
        have hnat : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hnat, Real.rpow_natCast, inv_pow]
      have h8_rpow : (1 / 8 : ℝ) ^ (-((d : ℝ) + 1)) = (8 : ℝ) ^ (d + 1) := by
        rw [Real.rpow_neg (by norm_num)]
        have hnat : ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hnat, Real.rpow_natCast, ← inv_pow]
        norm_num
      rw [hs_rpow, h8_rpow]
      field_simp [hd1_ne]
      ring
    have hsub_nn : 0 ≤ (s⁻¹) ^ (d + 1) - (8 : ℝ) ^ (d + 1) := by
      have : (8 : ℝ) ≤ s⁻¹ := by
        have h8 : (8 : ℝ) = (1 / 8 : ℝ)⁻¹ := by norm_num
        rw [h8]; exact inv_anti₀ hs_pos hs_lt.le
      have : (8 : ℝ) ^ (d + 1) ≤ (s⁻¹) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) this _
      linarith
    have heq_main : ENNReal.ofReal ((s⁻¹) ^ (d + 1)) =
        ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) +
          ENNReal.ofReal ((d : ℝ) + 1) *
            ∫⁻ τ in Set.Ioc s (1 / 8), ENNReal.ofReal (τ⁻¹ ^ (d + 2)) := by
      rw [hlint_eq, ← ENNReal.ofReal_mul (by positivity), hval_pos,
        ← ENNReal.ofReal_add (by positivity) hsub_nn, add_sub_cancel]
    calc ENNReal.ofReal (((1 - t)⁻¹) ^ (d + 1))
        = ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) +
            ENNReal.ofReal ((d : ℝ) + 1) *
              ∫⁻ τ in Set.Ioc s (1 / 8), ENNReal.ofReal (τ⁻¹ ^ (d + 2)) := heq_main
      _ ≤ ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) +
            ENNReal.ofReal ((d : ℝ) + 1) *
              ∫⁻ τ in Set.Ioc δ (1 / 8),
                ({ τ : ℝ | 1 - τ ≤ t }).indicator
                  (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by gcongr

/-- Radial integral bound for `d ≥ 2`:
`∫_δ^{1/8} τ^{-(d+1)/2} dτ ≤ (2 / (d - 1)) * (1 / δ)^{(d-1)/2}`. -/
private theorem lintegral_rpow_neg_le_dim_ge_two {d : ℕ} (hd : 2 ≤ d) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    (∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2)))) ≤
      ENNReal.ofReal ((2 / ((d : ℝ) - 1)) * (1 / δ) ^ (((d : ℝ) - 1) / 2)) := by
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 hd_gt1
  set r : ℝ := -(((d : ℝ) + 1) / 2)
  have hr1 : r + 1 = -(((d : ℝ) - 1) / 2) := by dsimp [r]; ring
  have hr_ne : r ≠ -1 := by dsimp [r]; linarith
  have h0_notMem : (0 : ℝ) ∉ Set.uIcc δ (1 / 8) := by
    rw [Set.uIcc_of_le hδ8]
    rintro ⟨h0, _⟩; linarith
  have hint_cont : ContinuousOn (fun τ : ℝ => τ ^ r) (Set.Icc δ (1 / 8)) :=
    ContinuousOn.rpow_const continuousOn_id fun τ hτ => Or.inl (lt_of_lt_of_le hδ0 hτ.1).ne'
  have hint_int : IntegrableOn (fun τ : ℝ => τ ^ r) (Set.Ioc δ (1 / 8)) volume :=
    (hint_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc δ (1 / 8)), 0 ≤ τ ^ r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact Real.rpow_nonneg (lt_trans hδ0 hτ.1).le _
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_int hnn_ae,
    ← intervalIntegral.integral_of_le hδ8,
    integral_rpow (Or.inr ⟨hr_ne, h0_notMem⟩), hr1]
  apply ENNReal.ofReal_le_ofReal
  have h8_nn : 0 ≤ (1 / 8 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) := Real.rpow_nonneg (by norm_num) _
  have hδ_eq : δ ^ (-(((d : ℝ) - 1) / 2)) = (1 / δ) ^ (((d : ℝ) - 1) / 2) := by
    rw [Real.rpow_neg hδ0.le, one_div, Real.inv_rpow hδ0.le]
  have hdiv : ((1 / 8 : ℝ) ^ (-(((d : ℝ) - 1) / 2)) - δ ^ (-(((d : ℝ) - 1) / 2))) /
      (-(((d : ℝ) - 1) / 2)) =
      (2 / ((d : ℝ) - 1)) * (δ ^ (-(((d : ℝ) - 1) / 2)) -
        (1 / 8 : ℝ) ^ (-(((d : ℝ) - 1) / 2))) := by
    field_simp [hd1_pos.ne']; ring
  rw [hdiv, hδ_eq]
  nlinarith [div_pos zero_lt_two hd1_pos]

/-- Radial integral bound for `d = 1`:
`∫_δ^{1/8} τ^{-1} dτ ≤ log(1 / δ)`. -/
private theorem lintegral_rpow_neg_le_dim_one {δ : ℝ} (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    (∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((1 : ℕ) : ℝ) + 1) / 2))) ≤
      ENNReal.ofReal (Real.log (1 / δ)) := by
  have heq_fn : ∀ τ ∈ Set.Ioc δ (1 / 8),
      τ ^ (-((((1 : ℕ) : ℝ) + 1) / 2)) = τ⁻¹ := fun τ hτ => by
    have hτ0 : 0 < τ := lt_trans hδ0 hτ.1
    have hexp : -((((1 : ℕ) : ℝ) + 1) / 2) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
  have hint_cont : ContinuousOn (fun τ : ℝ => τ⁻¹) (Set.Icc δ (1 / 8)) :=
    continuousOn_id.inv₀ fun τ hτ => (lt_of_lt_of_le hδ0 hτ.1).ne'
  have hint_int : IntegrableOn (fun τ : ℝ => τ⁻¹) (Set.Ioc δ (1 / 8)) volume :=
    (hint_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hnn_ae : ∀ᵐ τ ∂volume.restrict (Set.Ioc δ (1 / 8)), 0 ≤ τ⁻¹ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact inv_nonneg.2 (lt_trans hδ0 hτ.1).le
  have hcongr : (∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((1 : ℕ) : ℝ) + 1) / 2))) =
      ∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal τ⁻¹ := by
    refine setLIntegral_congr_fun measurableSet_Ioc fun τ hτ => ?_
    have hexp : -(((1 : ℕ) : ℝ) + 1) / 2 = -((((1 : ℕ) : ℝ) + 1) / 2) := by ring
    rw [hexp, heq_fn τ hτ]
  rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint_int hnn_ae,
    ← intervalIntegral.integral_of_le hδ8, integral_inv_of_pos hδ0 (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by norm_num) hδ0.le)

/-! ### Core Integral Bounds on `∫_{(1-δ) K} vol(M^1_K(z))⁻¹ dz` -/

/-- Auxiliary combined upper bound on `∫_{(1-δ) K} vol((K - z)°) dz` in terms of the radial
integral over `τ ∈ (δ, 1/8]` when `0 < δ ≤ 1/8`. -/
private theorem lintegral_polarBody_translate_le_small {d : ℕ} (hd : 1 ≤ d) {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ8 : δ ≤ 1 / 8) :
    (∫⁻ z in (1 - δ) • (K : Set (EuclideanSpace ℝ (Fin d))),
      volume (polarBody ((fun k => k - z) '' (K : Set (EuclideanSpace ℝ (Fin d)))))) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 +
      ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2))) := by
  have hγ := hK.γ_pos
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_lt1 : 1 - δ < 1 := by linarith
  set A : Set (EuclideanSpace ℝ (Fin d)) := (1 - δ) • (K : Set _)
  set B : Set (EuclideanSpace ℝ (Fin d)) := polarBody (K : Set (EuclideanSpace ℝ (Fin d)))
  have hA_meas : MeasurableSet A :=
    (K.isCompact.image (continuous_const_smul (1 - δ))).isClosed.measurableSet
  have hB_meas : MeasurableSet B :=
    (isClosed_polarBody (K : Set (EuclideanSpace ℝ (Fin d)))).measurableSet
  have hA_sub_int : A ⊆ interior (K : Set _) := by
    rintro _ ⟨y, hy, rfl⟩
    have heq : 1 - δ = 1 - 2 * (δ * γ / 2) / γ := by field_simp [hγ.ne']
    rw [heq]
    exact erosion_subset_interior hK.zero_mem_interior hγ (by positivity) (by nlinarith)
      (mem_erosion_iff.2 ⟨y, hy, rfl⟩)
  have hA_sub_K : A ⊆ (K : Set _) := hA_sub_int.trans interior_subset
  have hinner_le : ∀ z ∈ A, ∀ η ∈ B, inner ℝ η z ≤ 1 - δ := by
    rintro _ ⟨y, hy, rfl⟩ η hη
    rw [inner_smul_right]
    calc (1 - δ) * inner ℝ η y ≤ (1 - δ) * 1 := by gcongr; exact (mem_polarBody_iff.1 hη) y hy
      _ = 1 - δ := mul_one _
  -- Replace `vol((K - z)°)` via projective Jacobian and apply layer-cake pointwise.
  have hstep1 : (∫⁻ z in A, volume (polarBody ((fun k => k - z) '' (K : Set _)))) ≤
      (∫⁻ z in A, ∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
        ENNReal.ofReal ((d : ℝ) + 1) *
          ∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
            ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
              (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
    have hpt_z : ∀ z ∈ A, volume (polarBody ((fun k => k - z) '' (K : Set _))) ≤
        (∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
          ENNReal.ofReal ((d : ℝ) + 1) *
            ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
              ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
      intro z hz
      rw [volume_polarBody_translate hK.zero_mem_interior (hA_sub_int hz)]
      have hmeas_inner : Measurable (fun η : EuclideanSpace ℝ (Fin d) =>
          ∫⁻ τ in Set.Ioc δ (1 / 8),
            ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
              (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) := by
        let G : Set (EuclideanSpace ℝ (Fin d) × ℝ) := { p | 1 - p.2 ≤ inner ℝ p.1 z }
        have hG : MeasurableSet G :=
          (isClosed_le (continuous_const.sub continuous_snd)
            (continuous_fst.inner continuous_const)).measurableSet
        have hfn : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ =>
            G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) p) :=
          (ENNReal.measurable_ofReal.comp
            ((measurable_snd.inv).pow_const (d + 2))).indicator hG
        have heq : (fun η : EuclideanSpace ℝ (Fin d) =>
            ∫⁻ τ in Set.Ioc δ (1 / 8),
              ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) =
            fun η => ∫⁻ τ,
              G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) (η, τ)
                ∂volume.restrict (Set.Ioc δ (1 / 8)) := by
          ext η; refine lintegral_congr fun τ => ?_
          by_cases h : 1 - τ ≤ inner ℝ η z
          · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (η, τ) ∈ G from h)]
          · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (η, τ) ∉ G from h)]
        rw [heq]
        exact hfn.lintegral_prod_right'
      calc (∫⁻ η in B, ENNReal.ofReal (((1 - inner ℝ η z)⁻¹) ^ (d + 1)))
          ≤ ∫⁻ η in B,
              (ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) +
                ENNReal.ofReal ((d : ℝ) + 1) *
                  ∫⁻ τ in Set.Ioc δ (1 / 8),
                    ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                      (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) :=
            setLIntegral_mono' hB_meas fun η hη =>
              ofReal_inv_one_sub_pow_le' d hδ0 hδ8 (hinner_le z hz η hη)
        _ = (∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
              ENNReal.ofReal ((d : ℝ) + 1) *
                ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
                  ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                    (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
            rw [lintegral_add_left measurable_const,
              lintegral_const_mul _ hmeas_inner]
    have hmeas_z : Measurable (fun z : EuclideanSpace ℝ (Fin d) =>
        ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
          ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
            (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) := by
      let G : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
        { p | 1 - p.2 ≤ inner ℝ p.1.2 p.1.1 }
      have hG : MeasurableSet G :=
        (isClosed_le (continuous_const.sub continuous_snd)
          ((continuous_snd.comp continuous_fst).inner
            (continuous_fst.comp continuous_fst))).measurableSet
      have hfn : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ =>
          G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) p) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_snd.inv).pow_const (d + 2))).indicator hG
      have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          ∫⁻ τ,
            G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) (p, τ)
              ∂volume.restrict (Set.Ioc δ (1 / 8))) :=
        hfn.lintegral_prod_right'
      have heq : (fun z : EuclideanSpace ℝ (Fin d) =>
          ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
            ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
              (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) =
          fun z => ∫⁻ η,
            (∫⁻ τ,
              G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) ((z, η), τ)
                ∂volume.restrict (Set.Ioc δ (1 / 8)))
              ∂volume.restrict B := by
        ext z; refine lintegral_congr fun η => lintegral_congr fun τ => ?_
        by_cases h : 1 - τ ≤ inner ℝ η z
        · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ((z, η), τ) ∈ G from h)]
        · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ((z, η), τ) ∉ G from h)]
      rw [heq]
      exact h1.lintegral_prod_right'
    calc (∫⁻ z in A, volume (polarBody ((fun k => k - z) '' (K : Set _))))
        ≤ ∫⁻ z in A,
            ((∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
              ENNReal.ofReal ((d : ℝ) + 1) *
                ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
                  ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                    (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) :=
          setLIntegral_mono' hA_meas hpt_z
      _ = (∫⁻ z in A, ∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
            ENNReal.ofReal ((d : ℝ) + 1) *
              ∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
                ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                  (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := by
          rw [lintegral_add_left measurable_const, lintegral_const_mul _ hmeas_z]
  -- Bound Term 1 (`8^{d+1} * vol(A) * vol(B)`).
  have hvol_A : volume A ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ d) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    calc volume A ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) :=
          measure_mono (hA_sub_K.trans hK.subset_closedBall)
      _ = volume ((1 / 2 : ℝ) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          congr 1; ext y
          simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
          constructor
          · intro hy
            refine ⟨(2 : ℝ) • y, ?_, by rw [smul_smul]; norm_num⟩
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
          · rintro ⟨u, hu, rfl⟩
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ d) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [Measure.addHaar_smul_of_nonneg volume (by norm_num : (0 : ℝ) ≤ 1 / 2),
            finrank_euclideanSpace_fin]
  have hvol_B : volume B ≤ ENNReal.ofReal ((2 / γ) ^ d) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    have hB_sub : B ⊆ Metric.closedBall 0 (2 / γ) := by
      have h := polarBody_anti hK.closedBall_subset
      rw [polarBody_closedBall (half_pos hγ)] at h
      have heq : (γ / 2)⁻¹ = 2 / γ := by field_simp [hγ.ne']
      rwa [heq] at h
    calc volume B ≤ volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (2 / γ)) :=
          measure_mono hB_sub
      _ = volume ((2 / γ) • Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          congr 1; ext y
          simp only [Metric.mem_closedBall, dist_zero_right, Set.mem_smul_set]
          constructor
          · intro hy
            refine ⟨(γ / 2) • y, ?_, by
              rw [smul_smul]
              have : 2 / γ * (γ / 2) = 1 := by field_simp [hγ.ne']
              rw [this, one_smul]⟩
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            have := mul_le_mul_of_nonneg_left hy (half_pos hγ).le
            have heq : γ / 2 * (2 / γ) = 1 := by field_simp [hγ.ne']
            linarith
          · rintro ⟨u, hu, rfl⟩
            rw [norm_smul, Real.norm_of_nonneg (by positivity)]
            calc 2 / γ * ‖u‖ ≤ 2 / γ * 1 := by gcongr
              _ = 2 / γ := mul_one _
      _ = ENNReal.ofReal ((2 / γ) ^ d) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
          rw [Measure.addHaar_smul_of_nonneg volume (by positivity : (0 : ℝ) ≤ 2 / γ),
            finrank_euclideanSpace_fin]
  have hterm1 : (∫⁻ z in A, ∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) ≤
      ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) *
        (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 := by
    rw [setLIntegral_const, setLIntegral_const]
    set ω := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
    calc ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) * volume B * volume A
        ≤ ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) *
            (ENNReal.ofReal ((2 / γ) ^ d) * ω) *
            (ENNReal.ofReal ((1 / 2 : ℝ) ^ d) * ω) := by gcongr
      _ = (ENNReal.ofReal ((8 : ℝ) ^ (d + 1)) *
            (ENNReal.ofReal ((2 / γ) ^ d) * ENNReal.ofReal ((1 / 2 : ℝ) ^ d))) * ω ^ 2 := by
            rw [sq]; ring
      _ = ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) * ω ^ 2 := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← mul_pow]
            congr 2
            have : 2 / γ * (1 / 2 : ℝ) = 1 / γ := by field_simp [hγ.ne']
            rw [this]
  -- Bound Term 2 by Tonelli swap into `∫_δ^{1/8} τ^{-(d+2)} (vol × vol)(S_τ) dτ`.
  have hterm2 : (∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
        ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
          (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) ≤
      ENNReal.ofReal (nearPolarityConst d γ) *
        volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
        ∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2))) := by
    let G : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × ℝ) :=
      { p | 1 - p.2 ≤ inner ℝ p.1.2 p.1.1 }
    have hG : MeasurableSet G :=
      (isClosed_le (continuous_const.sub continuous_snd)
        ((continuous_snd.comp continuous_fst).inner
          (continuous_fst.comp continuous_fst))).measurableSet
    let F : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) → ℝ → ℝ≥0∞ :=
      fun p τ => G.indicator (fun q => ENNReal.ofReal (q.2⁻¹ ^ (d + 2))) (p, τ)
    have hF_meas : Measurable (Function.uncurry F) :=
      (ENNReal.measurable_ofReal.comp
        ((measurable_snd.inv).pow_const (d + 2))).indicator hG
    have hprod_id : (∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
        ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
          (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) =
        ∫⁻ τ in Set.Ioc δ (1 / 8),
          ∫⁻ p, F p τ ∂((volume.restrict A).prod (volume.restrict B)) := by
      have h1 : (∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
          ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
            (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ) =
          ∫⁻ p, (∫⁻ τ in Set.Ioc δ (1 / 8), F p τ)
            ∂((volume.restrict A).prod (volume.restrict B)) := by
        rw [MeasureTheory.lintegral_prod
          (fun p => ∫⁻ τ in Set.Ioc δ (1 / 8), F p τ)
          hF_meas.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun z => lintegral_congr fun η => lintegral_congr fun τ => ?_
        by_cases h : 1 - τ ≤ inner ℝ η z
        · dsimp only [F]
          rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ((z, η), τ) ∈ G from h)]
        · dsimp only [F]
          rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show ((z, η), τ) ∉ G from h)]
      rw [h1, lintegral_lintegral_swap hF_meas.aemeasurable]
    rw [hprod_id, ← lintegral_const_mul _
      (show Measurable (fun τ : ℝ => ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2)))) from
        ENNReal.measurable_ofReal.comp (measurable_id.pow_const (-(((d : ℝ) + 1) / 2))))]
    refine setLIntegral_mono' measurableSet_Ioc fun τ hτ => ?_
    have hτ0 : 0 < τ := lt_trans hδ0 hτ.1
    have hτ8 : τ ≤ 1 / 8 := hτ.2
    have hslice_le : (∫⁻ p, F p τ ∂((volume.restrict A).prod (volume.restrict B))) ≤
        ENNReal.ofReal (τ⁻¹ ^ (d + 2)) * (volume.prod volume) (nearPolaritySet K τ) := by
      have hAB : (volume.restrict A).prod (volume.restrict B) =
          (volume.prod volume).restrict (A ×ˢ B) :=
        Measure.prod_restrict A B
      rw [hAB]
      have hpt : ∀ p ∈ A ×ˢ B, F p τ ≤
          (nearPolaritySet K τ).indicator (fun _ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) p := by
        rintro ⟨z, η⟩ ⟨hzA, hηB⟩
        by_cases h : 1 - τ ≤ inner ℝ η z
        · have hmem : (z, η) ∈ nearPolaritySet K τ :=
            mem_nearPolaritySet_iff.2 ⟨hA_sub_K hzA, hηB, h⟩
          dsimp only [F]
          rw [Set.indicator_of_mem (show ((z, η), τ) ∈ G from h), Set.indicator_of_mem hmem]
        · dsimp only [F]
          rw [Set.indicator_of_notMem (show ((z, η), τ) ∉ G from h)]
          exact zero_le
      calc (∫⁻ p in A ×ˢ B, F p τ ∂volume.prod volume)
          ≤ ∫⁻ p in A ×ˢ B,
              (nearPolaritySet K τ).indicator (fun _ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) p
              ∂volume.prod volume :=
            setLIntegral_mono' (hA_meas.prod hB_meas) hpt
        _ ≤ ∫⁻ p, (nearPolaritySet K τ).indicator (fun _ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) p
              ∂volume.prod volume :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (τ⁻¹ ^ (d + 2)) * (volume.prod volume) (nearPolaritySet K τ) :=
            lintegral_indicator_const (isClosed_nearPolaritySet K τ).measurableSet _
    have hnp := volume_nearPolaritySet_le hd hK hτ0 hτ8
    have hpow_merge : τ⁻¹ ^ (d + 2) * (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2)) =
        nearPolarityConst d γ * τ ^ (-(((d : ℝ) + 1) / 2)) := by
      have hinv : τ⁻¹ ^ (d + 2) = τ ^ (-((d : ℝ) + 2)) := by
        rw [Real.rpow_neg hτ0.le]
        have hnat : ((d : ℝ) + 2) = ((d + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hnat, Real.rpow_natCast, inv_pow]
      rw [hinv]
      calc τ ^ (-((d : ℝ) + 2)) * (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2))
          = nearPolarityConst d γ * (τ ^ (-((d : ℝ) + 2)) * τ ^ (((d : ℝ) + 3) / 2)) := by ring
        _ = nearPolarityConst d γ * τ ^ (-((d : ℝ) + 2) + (((d : ℝ) + 3) / 2)) := by
              rw [← Real.rpow_add hτ0]
        _ = nearPolarityConst d γ * τ ^ (-(((d : ℝ) + 1) / 2)) := by congr 2; ring
    calc (∫⁻ p, F p τ ∂((volume.restrict A).prod (volume.restrict B)))
        ≤ ENNReal.ofReal (τ⁻¹ ^ (d + 2)) * (volume.prod volume) (nearPolaritySet K τ) := hslice_le
      _ ≤ ENNReal.ofReal (τ⁻¹ ^ (d + 2)) *
            (ENNReal.ofReal (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2)) *
              volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) := by gcongr
      _ = ENNReal.ofReal (τ⁻¹ ^ (d + 2) * (nearPolarityConst d γ * τ ^ (((d : ℝ) + 3) / 2))) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      _ = ENNReal.ofReal (nearPolarityConst d γ) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2))) := by
            rw [hpow_merge, ENNReal.ofReal_mul (nearPolarityConst_pos hd hγ).le]
            ring
  calc (∫⁻ z in A, volume (polarBody ((fun k => k - z) '' (K : Set _))))
      ≤ (∫⁻ z in A, ∫⁻ η in B, ENNReal.ofReal ((8 : ℝ) ^ (d + 1))) +
          ENNReal.ofReal ((d : ℝ) + 1) *
            ∫⁻ z in A, ∫⁻ η in B, ∫⁻ τ in Set.Ioc δ (1 / 8),
              ({ τ : ℝ | 1 - τ ≤ inner ℝ η z }).indicator
                (fun τ => ENNReal.ofReal (τ⁻¹ ^ (d + 2))) τ := hstep1
    _ ≤ ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) *
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 +
        ENNReal.ofReal ((d : ℝ) + 1) *
          (ENNReal.ofReal (nearPolarityConst d γ) *
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
            ∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2)))) := by
          gcongr
    _ = ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) *
          (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2 +
        ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) *
          volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) *
          ∫⁻ τ in Set.Ioc δ (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2))) := by
          congr 1
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]

/-- Convert `∫_{(1-δ) K} vol((K - z)°) dz` into `∫_{(1-δ) K} vol(M^1_K(z))⁻¹ dz` via
`volume_macbeathRegion_inv_le`. -/
private theorem lintegral_inv_macbeath_le_mul_polar {d : ℕ} (hd : 1 ≤ d) {γ δ : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹) ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * (Real.sqrt d) ^ d) *
        ((volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)) ^ 2)⁻¹ *
        ∫⁻ z in (1 - δ) • (K : Set _),
          volume (polarBody ((fun k => k - z) '' (K : Set (EuclideanSpace ℝ (Fin d))))) := by
  have hγ := hK.γ_pos
  set ω := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : ω ≠ 0 := (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hω_top : ω ≠ ⊤ := measure_closedBall_lt_top.ne
  have hω2_pos : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_pos
  have hω2_top : ω ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hω_top
  set A : Set (EuclideanSpace ℝ (Fin d)) := (1 - δ) • (K : Set _)
  have hA_meas : MeasurableSet A :=
    (K.isCompact.image (continuous_const_smul (1 - δ))).isClosed.measurableSet
  have hA_sub_int : A ⊆ interior (K : Set _) := by
    rintro _ ⟨y, hy, rfl⟩
    have heq : 1 - δ = 1 - 2 * (δ * γ / 2) / γ := by field_simp [hγ.ne']
    rw [heq]
    exact erosion_subset_interior hK.zero_mem_interior hγ (by positivity) (by nlinarith)
      (mem_erosion_iff.2 ⟨y, hy, rfl⟩)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd)
  have hpt : ∀ z ∈ A, (volume (macbeathRegion K 1 z))⁻¹ ≤
      ENNReal.ofReal ((4 : ℝ) ^ d * (Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
        volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
    intro z hz
    have hinv := volume_macbeathRegion_inv_le hd (hA_sub_int hz)
    have hMz_pos : volume (macbeathRegion K 1 z) ≠ 0 := by
      have hz_int := hA_sub_int hz
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz_int)
      have hsub : Metric.closedBall z (r / 2) ⊆ macbeathRegion K 1 z := by
        intro y hy
        rw [Metric.mem_closedBall, dist_eq_norm] at hy
        refine mem_macbeathRegion_iff.2 ⟨y - z, ?_, ?_, by simp⟩
        · apply hball; rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel]; linarith
        · apply hball
          rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]; linarith
      exact (lt_of_lt_of_le (Metric.measure_closedBall_pos volume z (half_pos hr))
        (measure_mono hsub)).ne'
    have hMz_top : volume (macbeathRegion K 1 z) ≠ ⊤ :=
      (isCompact_macbeathRegion K 1 z).measure_lt_top.ne
    have hmul_le : ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) * ω ^ 2 *
        (volume (macbeathRegion K 1 z))⁻¹ ≤
        ENNReal.ofReal ((4 : ℝ) ^ d) *
          volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
      calc ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) * ω ^ 2 * (volume (macbeathRegion K 1 z))⁻¹
          ≤ ENNReal.ofReal ((4 : ℝ) ^ d) * volume (macbeathRegion K 1 z) *
              volume (polarBody ((fun k => k - z) '' (K : Set _))) *
              (volume (macbeathRegion K 1 z))⁻¹ := by gcongr
        _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
              (volume (macbeathRegion K 1 z) * (volume (macbeathRegion K 1 z))⁻¹) *
              volume (polarBody ((fun k => k - z) '' (K : Set _))) := by ring
        _ = ENNReal.ofReal ((4 : ℝ) ^ d) *
              volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
            rw [ENNReal.mul_inv_cancel hMz_pos hMz_top, mul_one]
    have hcancel_sd : ENNReal.ofReal ((Real.sqrt d) ^ d) *
        ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow,
        mul_inv_cancel₀ hsd_pos.ne', one_pow, ENNReal.ofReal_one]
    calc (volume (macbeathRegion K 1 z))⁻¹
        = ENNReal.ofReal ((Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
            (ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) * ω ^ 2 *
              (volume (macbeathRegion K 1 z))⁻¹) := by
            have h1 : ENNReal.ofReal ((Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
                (ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d) * ω ^ 2 *
                  (volume (macbeathRegion K 1 z))⁻¹) =
                (ENNReal.ofReal ((Real.sqrt d) ^ d) * ENNReal.ofReal ((Real.sqrt d)⁻¹ ^ d)) *
                  ((ω ^ 2)⁻¹ * ω ^ 2) * (volume (macbeathRegion K 1 z))⁻¹ := by ring
            rw [h1, hcancel_sd, ENNReal.inv_mul_cancel hω2_pos hω2_top, one_mul, one_mul]
      _ ≤ ENNReal.ofReal ((Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
            (ENNReal.ofReal ((4 : ℝ) ^ d) *
              volume (polarBody ((fun k => k - z) '' (K : Set _)))) := by gcongr
      _ = ENNReal.ofReal ((4 : ℝ) ^ d * (Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
            volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
  calc (∫⁻ z in A, (volume (macbeathRegion K 1 z))⁻¹)
      ≤ ∫⁻ z in A, ENNReal.ofReal ((4 : ℝ) ^ d * (Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
          volume (polarBody ((fun k => k - z) '' (K : Set _))) :=
        setLIntegral_mono' hA_meas hpt
    _ = ENNReal.ofReal ((4 : ℝ) ^ d * (Real.sqrt d) ^ d) * (ω ^ 2)⁻¹ *
          ∫⁻ z in A, volume (polarBody ((fun k => k - z) '' (K : Set _))) :=
        lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.inv_ne_top.2 hω2_pos))

/-- **Inverse-Macbeath Volume Entropy Integral (`d ≥ 2`)**: for `2 ≤ d` and `0 < γ ≤ 1`,
there exists `C > 0` depending only on `d` and `γ` such that for every `γ`-canonical convex body
`K ⊆ ℝᵈ` and every `0 < δ < 1`,
`∫_{(1-δ) K} vol(M^1_K(z))⁻¹ dz ≤ C * (1 / δ)^{(d-1)/2}`. -/
theorem lintegral_inv_volume_macbeathRegion_le {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d))), IsCanonicalForm γ K →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹) ≤
          ENNReal.ofReal (C * (1 / δ) ^ (((d : ℝ) - 1) / 2)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := sub_pos.2 hd_gt1
  set ω := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)
  have hω_pos : ω ≠ 0 := (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hω_top : ω ≠ ⊤ := measure_closedBall_lt_top.ne
  have hω_real_pos : 0 < ω.toReal := ENNReal.toReal_pos hω_pos hω_top
  set A_c : ℝ := (4 : ℝ) ^ d * (Real.sqrt d) ^ d
  set C1 : ℝ := A_c * ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d)
  set C2 : ℝ := A_c * (((d : ℝ) + 1) * nearPolarityConst d γ / ω.toReal *
    (2 / ((d : ℝ) - 1)))
  set C : ℝ := (C1 + C2) * (8 : ℝ) ^ (((d : ℝ) - 1) / 2)
  have hC_pos : 0 < C := by
    have hnp := nearPolarityConst_pos hd1 hγ0
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 (Nat.cast_pos.2 hd1)
    dsimp [C, C1, C2, A_c]
    positivity
  refine ⟨C, hC_pos, fun K hK δ hδ0 hδ1 => ?_⟩
  -- Handle `δ ≤ 1/8` directly and reduce `1/8 < δ < 1` to `δ' = 1/8` by monotonicity!
  set δ' : ℝ := min δ (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_le8 : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt hδ'_le8 (by norm_num)
  have hsub_smul :
      (1 - δ) • (K : Set (EuclideanSpace ℝ (Fin d))) ⊆
        (1 - δ') • (K : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨y, hy, rfl⟩
    have hle : 1 - δ ≤ 1 - δ' := sub_le_sub_left (min_le_left _ _) 1
    have hpos' : 0 < 1 - δ' := by linarith
    refine ⟨((1 - δ) / (1 - δ')) • y, ?_,
      by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hpos'.ne']⟩
    have hr0 : 0 ≤ (1 - δ) / (1 - δ') := div_nonneg (by linarith) hpos'.le
    have hr1 : (1 - δ) / (1 - δ') ≤ 1 := (div_le_one hpos').2 hle
    simpa using K.convex hy hK.zero_mem hr0 (sub_nonneg.2 hr1) (by ring)
  have hbase := lintegral_inv_macbeath_le_mul_polar hd1 hK hδ'_pos hδ'_lt1
  have hpol := lintegral_polarBody_translate_le_small hd1 hK hδ'_pos hδ'_le8
  have hrad := lintegral_rpow_neg_le_dim_ge_two hd hδ'_pos hδ'_le8
  have hω_eq : ω = ENNReal.ofReal ω.toReal := (ENNReal.ofReal_toReal hω_top).symm
  have hω_inv_cancel : (ω ^ 2)⁻¹ * ω ^ 2 = 1 :=
    ENNReal.inv_mul_cancel (pow_ne_zero 2 hω_pos) (ENNReal.pow_ne_top hω_top)
  have hω_inv_single : (ω ^ 2)⁻¹ * ω = ENNReal.ofReal ω.toReal⁻¹ := by
    calc (ω ^ 2)⁻¹ * ω = ω⁻¹ * (ω⁻¹ * ω) := by
          rw [sq, ENNReal.mul_inv (Or.inl hω_pos) (Or.inl hω_top), mul_assoc]
      _ = ω⁻¹ := by rw [ENNReal.inv_mul_cancel hω_pos hω_top, mul_one]
      _ = ENNReal.ofReal ω.toReal⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hω_real_pos, ENNReal.ofReal_toReal hω_top]
  have h1_le_pow : (1 : ℝ) ≤ (1 / δ') ^ (((d : ℝ) - 1) / 2) := by
    have h1 : (1 : ℝ) ≤ 1 / δ' := (one_le_div hδ'_pos).2 (by linarith)
    exact Real.one_le_rpow h1 (by positivity)
  have hδ'_bound : (1 / δ') ^ (((d : ℝ) - 1) / 2) ≤
      (8 : ℝ) ^ (((d : ℝ) - 1) / 2) * (1 / δ) ^ (((d : ℝ) - 1) / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    dsimp [δ']
    rcases le_total δ (1 / 8) with hle | hge
    · rw [min_eq_left hle]
      have : (1 / δ) ≤ 8 * (1 / δ) := by nlinarith [div_pos one_pos hδ0]
      exact this
    · rw [min_eq_right hge]
      have : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ0).2 hδ1.le
      nlinarith
  calc (∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹)
      ≤ ∫⁻ z in (1 - δ') • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹ :=
        lintegral_mono_set hsub_smul
    _ ≤ ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
          ∫⁻ z in (1 - δ') • (K : Set (EuclideanSpace ℝ (Fin d))),
            volume (polarBody ((fun k => k - z) '' (K : Set (EuclideanSpace ℝ (Fin d))))) := hbase
    _ ≤ ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
          (ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) * ω ^ 2 +
            ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) * ω *
              ENNReal.ofReal ((2 / ((d : ℝ) - 1)) * (1 / δ') ^ (((d : ℝ) - 1) / 2))) := by
          gcongr
          calc (∫⁻ z in (1 - δ') • (K : Set (EuclideanSpace ℝ (Fin d))),
                  volume (polarBody ((fun k => k - z) '' (K : Set (EuclideanSpace ℝ (Fin d))))))
              ≤ ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) * ω ^ 2 +
                  ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) * ω *
                    ∫⁻ τ in Set.Ioc δ' (1 / 8), ENNReal.ofReal (τ ^ (-(((d : ℝ) + 1) / 2))) := hpol
            _ ≤ ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) * ω ^ 2 +
                  ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) * ω *
                    ENNReal.ofReal ((2 / ((d : ℝ) - 1)) * (1 / δ') ^ (((d : ℝ) - 1) / 2)) := by
                  gcongr
    _ = ENNReal.ofReal C1 +
          ENNReal.ofReal (C2 * (1 / δ') ^ (((d : ℝ) - 1) / 2)) := by
          rw [mul_add]
          congr 1
          · calc ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
                  (ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d) * ω ^ 2)
                = (ENNReal.ofReal A_c * ENNReal.ofReal ((8 : ℝ) ^ (d + 1) * (1 / γ) ^ d)) *
                    ((ω ^ 2)⁻¹ * ω ^ 2) := by ring
              _ = ENNReal.ofReal C1 := by
                    rw [hω_inv_cancel, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          · have hnp := nearPolarityConst_pos hd1 hγ0
            calc ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
                  (ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) * ω *
                    ENNReal.ofReal ((2 / ((d : ℝ) - 1)) * (1 / δ') ^ (((d : ℝ) - 1) / 2)))
                = ENNReal.ofReal A_c *
                    ENNReal.ofReal (((d : ℝ) + 1) * nearPolarityConst d γ) *
                    ((ω ^ 2)⁻¹ * ω) *
                    ENNReal.ofReal ((2 / ((d : ℝ) - 1)) * (1 / δ') ^ (((d : ℝ) - 1) / 2)) := by
                    ring
              _ = ENNReal.ofReal (C2 * (1 / δ') ^ (((d : ℝ) - 1) / 2)) := by
                    rw [hω_inv_single, ← ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul (by positivity)]
                    congr 1; dsimp [C2]; ring
    _ ≤ ENNReal.ofReal (C * (1 / δ) ^ (((d : ℝ) - 1) / 2)) := by
          have hnp := nearPolarityConst_pos hd1 hγ0
          have hC1_nn : 0 ≤ C1 := by dsimp [C1, A_c]; positivity
          have hC2_nn : 0 ≤ C2 := by dsimp [C2, A_c]; positivity
          rw [← ENNReal.ofReal_add hC1_nn (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          calc C1 + C2 * (1 / δ') ^ (((d : ℝ) - 1) / 2)
              ≤ (C1 + C2) * (1 / δ') ^ (((d : ℝ) - 1) / 2) := by nlinarith
            _ ≤ (C1 + C2) * ((8 : ℝ) ^ (((d : ℝ) - 1) / 2) *
                  (1 / δ) ^ (((d : ℝ) - 1) / 2)) := by gcongr
            _ = C * (1 / δ) ^ (((d : ℝ) - 1) / 2) := by dsimp [C]; ring

/-- **Inverse-Macbeath Volume Entropy Integral (`d = 1`)**: for `0 < γ ≤ 1`,
`∫_{(1-δ) K} vol(M^1_K(z))⁻¹ dz ≤ C(γ) * (1 + log (1 / δ))`. -/
theorem lintegral_inv_volume_macbeathRegion_le_dim_one {γ : ℝ}
    (hγ0 : 0 < γ) (_hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin 1))), IsCanonicalForm γ K →
      ∀ δ : ℝ, 0 < δ → δ < 1 →
        (∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹) ≤
          ENNReal.ofReal (C * (1 + Real.log (1 / δ))) := by
  set ω := volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1)
  have hω_pos : ω ≠ 0 := (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
  have hω_top : ω ≠ ⊤ := measure_closedBall_lt_top.ne
  have hω_real_pos : 0 < ω.toReal := ENNReal.toReal_pos hω_pos hω_top
  set A_c : ℝ := (4 : ℝ) ^ 1 * (Real.sqrt 1) ^ 1
  set C1 : ℝ := A_c * ((8 : ℝ) ^ 2 * (1 / γ) ^ 1)
  set C2 : ℝ := A_c * (((1 : ℝ) + 1) * nearPolarityConst 1 γ / ω.toReal)
  set C : ℝ := C1 + C2 * (1 + Real.log 8)
  have hnp := nearPolarityConst_pos (d := 1) le_rfl hγ0
  have hlog8 : 0 < Real.log 8 := Real.log_pos (by norm_num)
  have hC_pos : 0 < C := by dsimp [C, C1, C2, A_c]; positivity
  refine ⟨C, hC_pos, fun K hK δ hδ0 hδ1 => ?_⟩
  set δ' : ℝ := min δ (1 / 8)
  have hδ'_pos : 0 < δ' := lt_min hδ0 (by norm_num)
  have hδ'_le8 : δ' ≤ 1 / 8 := min_le_right _ _
  have hδ'_lt1 : δ' < 1 := lt_of_le_of_lt hδ'_le8 (by norm_num)
  have hsub_smul :
      (1 - δ) • (K : Set (EuclideanSpace ℝ (Fin 1))) ⊆
        (1 - δ') • (K : Set (EuclideanSpace ℝ (Fin 1))) := by
    rintro _ ⟨y, hy, rfl⟩
    have hle : 1 - δ ≤ 1 - δ' := sub_le_sub_left (min_le_left _ _) 1
    have hpos' : 0 < 1 - δ' := by linarith
    refine ⟨((1 - δ) / (1 - δ')) • y, ?_,
      by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hpos'.ne']⟩
    have hr0 : 0 ≤ (1 - δ) / (1 - δ') := div_nonneg (by linarith) hpos'.le
    have hr1 : (1 - δ) / (1 - δ') ≤ 1 := (div_le_one hpos').2 hle
    simpa using K.convex hy hK.zero_mem hr0 (sub_nonneg.2 hr1) (by ring)
  have hbase := lintegral_inv_macbeath_le_mul_polar (d := 1) le_rfl hK hδ'_pos hδ'_lt1
  have hpol := lintegral_polarBody_translate_le_small (d := 1) le_rfl hK hδ'_pos hδ'_le8
  have hrad := lintegral_rpow_neg_le_dim_one hδ'_pos hδ'_le8
  have hω_eq : ω = ENNReal.ofReal ω.toReal := (ENNReal.ofReal_toReal hω_top).symm
  have hω_inv_cancel : (ω ^ 2)⁻¹ * ω ^ 2 = 1 :=
    ENNReal.inv_mul_cancel (pow_ne_zero 2 hω_pos) (ENNReal.pow_ne_top hω_top)
  have hω_inv_single : (ω ^ 2)⁻¹ * ω = ENNReal.ofReal ω.toReal⁻¹ := by
    calc (ω ^ 2)⁻¹ * ω = ω⁻¹ * (ω⁻¹ * ω) := by
          rw [sq, ENNReal.mul_inv (Or.inl hω_pos) (Or.inl hω_top), mul_assoc]
      _ = ω⁻¹ := by rw [ENNReal.inv_mul_cancel hω_pos hω_top, mul_one]
      _ = ENNReal.ofReal ω.toReal⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hω_real_pos, ENNReal.ofReal_toReal hω_top]
  have hlog_nn : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).2 hδ1.le)
  have hlog'_nn : 0 ≤ Real.log (1 / δ') := Real.log_nonneg ((one_le_div hδ'_pos).2 hδ'_lt1.le)
  have hlog_bound : Real.log (1 / δ') ≤ Real.log 8 + Real.log (1 / δ) := by
    dsimp [δ']
    rcases le_total δ (1 / 8) with hle | hge
    · rw [min_eq_left hle]; linarith
    · rw [min_eq_right hge]
      have : (1 : ℝ) / (1 / 8 : ℝ) = 8 := by norm_num
      rw [this]; linarith
  calc (∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹)
      ≤ ∫⁻ z in (1 - δ') • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹ :=
        lintegral_mono_set hsub_smul
    _ ≤ ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
          ∫⁻ z in (1 - δ') • (K : Set _),
            volume (polarBody ((fun k => k - z) '' (K : Set _))) := by
          simpa [A_c] using hbase
    _ ≤ ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
          (ENNReal.ofReal ((8 : ℝ) ^ 2 * (1 / γ) ^ 1) * ω ^ 2 +
            ENNReal.ofReal (((1 : ℝ) + 1) * nearPolarityConst 1 γ) * ω *
              ENNReal.ofReal (Real.log (1 / δ'))) := by
          gcongr
          have hrad' :
              (∫⁻ τ in Set.Ioc δ' (1 / 8), ENNReal.ofReal (τ ^ (-(((1 : ℕ) : ℝ) + 1) / 2))) ≤
                ENNReal.ofReal (Real.log (1 / δ')) := hrad
          have hpol' :
              (∫⁻ z in (1 - δ') • (K : Set (EuclideanSpace ℝ (Fin 1))),
                volume (polarBody ((fun k => k - z) '' (K : Set (EuclideanSpace ℝ (Fin 1)))))) ≤
                ENNReal.ofReal ((8 : ℝ) ^ 2 * (1 / γ) ^ 1) * ω ^ 2 +
                  ENNReal.ofReal (((1 : ℝ) + 1) * nearPolarityConst 1 γ) * ω *
                    ∫⁻ τ in Set.Ioc δ' (1 / 8),
                      ENNReal.ofReal (τ ^ (-(((1 : ℕ) : ℝ) + 1) / 2)) := by
            simpa [neg_div] using hpol
          exact hpol'.trans (by gcongr)
    _ = ENNReal.ofReal C1 + ENNReal.ofReal (C2 * Real.log (1 / δ')) := by
          rw [mul_add]
          congr 1
          · calc ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
                  (ENNReal.ofReal ((8 : ℝ) ^ 2 * (1 / γ) ^ 1) * ω ^ 2)
                = (ENNReal.ofReal A_c * ENNReal.ofReal ((8 : ℝ) ^ 2 * (1 / γ) ^ 1)) *
                    ((ω ^ 2)⁻¹ * ω ^ 2) := by ring
              _ = ENNReal.ofReal C1 := by
                    rw [hω_inv_cancel, mul_one, ← ENNReal.ofReal_mul (by positivity)]
          · calc ENNReal.ofReal A_c * (ω ^ 2)⁻¹ *
                  (ENNReal.ofReal (((1 : ℝ) + 1) * nearPolarityConst 1 γ) * ω *
                    ENNReal.ofReal (Real.log (1 / δ')))
                = ENNReal.ofReal A_c *
                    ENNReal.ofReal (((1 : ℝ) + 1) * nearPolarityConst 1 γ) *
                    ((ω ^ 2)⁻¹ * ω) * ENNReal.ofReal (Real.log (1 / δ')) := by ring
              _ = ENNReal.ofReal (C2 * Real.log (1 / δ')) := by
                    rw [hω_inv_single, ← ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul (by positivity),
                      ← ENNReal.ofReal_mul (by positivity)]
                    congr 1; dsimp [C2]; ring
    _ ≤ ENNReal.ofReal (C * (1 + Real.log (1 / δ))) := by
          have hC1_nn : 0 ≤ C1 := by dsimp [C1, A_c]; positivity
          have hC2_nn : 0 ≤ C2 := by dsimp [C2, A_c]; positivity
          rw [← ENNReal.ofReal_add hC1_nn (mul_nonneg hC2_nn hlog'_nn)]
          apply ENNReal.ofReal_le_ofReal
          dsimp [C]
          have h1 : C2 * Real.log (1 / δ') ≤ C2 * (Real.log 8 + Real.log (1 / δ)) :=
            mul_le_mul_of_nonneg_left hlog_bound hC2_nn
          have h2 : 0 ≤ C1 * Real.log (1 / δ) := mul_nonneg hC1_nn hlog_nn
          have h3 : 0 ≤ C2 * Real.log 8 * Real.log (1 / δ) :=
            mul_nonneg (mul_nonneg hC2_nn hlog8.le) hlog_nn
          linarith

/-! ### Hilbert Ball Volume Entropy Bound -/

/-- **Hilbert Ball Volume Entropy Bound (`d ≥ 2`)**: for `2 ≤ d` and `0 < γ ≤ 1`, there exists
`C > 0` depending only on `d` and `γ` such that for every `γ`-canonical convex body `K ⊆ ℝᵈ`
and every radius `r > 0`,
`∫_{B_K(0, r)} vol(M^1_K(z))⁻¹ dz ≤ C * exp((d - 1) r)`. -/
theorem hilbert_ball_volume_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d))), IsCanonicalForm γ K →
      ∀ r : ℝ, 0 < r →
        (∫⁻ z in hilbertBall K 0 r, (volume (macbeathRegion K 1 z))⁻¹) ≤
          ENNReal.ofReal (C * Real.exp (((d : ℝ) - 1) * r)) := by
  obtain ⟨C, hC_pos, hC⟩ := lintegral_inv_volume_macbeathRegion_le hd hγ0 hγ1
  refine ⟨C, hC_pos, fun K hK r hr => ?_⟩
  set δ : ℝ := Real.exp (-(2 * r))
  have hδ0 : 0 < δ := Real.exp_pos _
  have hδ1 : δ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hsub : hilbertBall K 0 r ⊆ (1 - δ) • (K : Set _) := by
    have h := hilbertBall_origin_subset_smul hK.zero_mem_interior r
    simpa [δ] using h
  have hexp_eq : (1 / δ) ^ (((d : ℝ) - 1) / 2) = Real.exp (((d : ℝ) - 1) * r) := by
    have h1 : 1 / δ = Real.exp (2 * r) := by dsimp [δ]; rw [one_div, ← Real.exp_neg, neg_neg]
    rw [h1, ← Real.exp_mul]
    congr 1; ring
  calc (∫⁻ z in hilbertBall K 0 r, (volume (macbeathRegion K 1 z))⁻¹)
      ≤ ∫⁻ z in (1 - δ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹ :=
        lintegral_mono_set hsub
    _ ≤ ENNReal.ofReal (C * (1 / δ) ^ (((d : ℝ) - 1) / 2)) := hC K hK δ hδ0 hδ1
    _ = ENNReal.ofReal (C * Real.exp (((d : ℝ) - 1) * r)) := by rw [hexp_eq]

/-! ### Theorem 3.1 (`size-bound.thm`): Parametric & Exact Delone Size Bounds -/

/-- Packing-to-integral reduction for any `κ`-approximate family of centered ellipsoids
`E_r(x) = x + r • L_x(B(0, 1))` with `E_r(x) ⊆ M^r_K(x) ⊆ E_{κ r}(x)`. -/
private theorem packing_card_mul_le_lintegral {d : ℕ} (_hd : 1 ≤ d) {γ ε κ lamP' : ℝ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin d))} (hK : IsCanonicalForm γ K)
    (hε0 : 0 < ε) (hε : 2 * ε < γ) (hκ : 1 ≤ κ)
    (hlam0 : 0 < lamP') (hlam5 : lamP' ≤ 1 / 5)
    (L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)))
    (hE_sub : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x)
    (hE_sup : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1)
    {F : Finset (EuclideanSpace ℝ (Fin d))}
    (hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ erosion γ ε K)
    (hF_disj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1)) :
    (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) ≤
      ∫⁻ z in (1 - ε / γ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹ := by
  have hγ := hK.γ_pos
  let Ep : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1
  have hEp_meas : ∀ x ∈ F, MeasurableSet (Ep x) := fun x _ =>
    ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
      (continuous_const.add
        (continuous_const_smul lamP' |>.comp (L x).continuous))).isClosed.measurableSet
  have hEp_sub : ∀ x ∈ F, Ep x ⊆ (1 - ε / γ) • (K : Set _) := by
    intro x hx
    have hx_er : x ∈ erosion γ ε K := hF_sub hx
    rcases mem_erosion_iff.1 hx_er with ⟨y, hyK, rfl⟩
    intro z hz
    have hzM := hE_sub _ hx_er lamP' hlam0.le hz
    rcases mem_macbeathRegion_iff.1 hzM with ⟨v, hv1, _, rfl⟩
    set c : ℝ := 1 - 2 * ε / γ
    have hc0 : 0 < c := by dsimp [c]; rw [sub_pos, div_lt_one hγ]; exact hε
    have hsum_le : (1 - lamP') * c + lamP' ≤ 1 - ε / γ := by
      have : (1 - lamP') * (2 * ε / γ) ≥ ε / γ := by
        have hpos : 0 < ε / γ := div_pos hε0 hγ
        have h2 : 2 * ε / γ = 2 * (ε / γ) := by ring
        nlinarith
      dsimp [c]; linarith
    set s : ℝ := 1 - ε / γ
    have hs_pos : 0 < s := by dsimp [s]; rw [sub_pos, div_lt_one hγ]; linarith
    have hcoef1 : 0 ≤ (1 - lamP') * c / s :=
      div_nonneg (mul_nonneg (by linarith) hc0.le) hs_pos.le
    have hcoef2 : 0 ≤ lamP' / s := by positivity
    have hcoef3 : 0 ≤ 1 - (1 - lamP') * c / s - lamP' / s := by
      have hdiv : ((1 - lamP') * c + lamP') / s ≤ 1 := (div_le_one hs_pos).2 hsum_le
      rw [add_div] at hdiv; linarith
    set w : EuclideanSpace ℝ (Fin d) :=
      ((1 - lamP') * c / s) • y + (lamP' / s) • (c • y + v)
    have hwK : w ∈ (K : Set _) := by
      -- Convex combination of `y`, `c • y + v`, and `0` in `K`.
      set a1 : ℝ := (1 - lamP') * c / s
      set a2 : ℝ := lamP' / s
      have ha12_pos : 0 < a1 + a2 := by positivity
      have ha12_le : a1 + a2 ≤ 1 := by linarith
      set u : EuclideanSpace ℝ (Fin d) :=
        (a1 / (a1 + a2)) • y + (a2 / (a1 + a2)) • (c • y + v)
      have huK : u ∈ (K : Set _) :=
        K.convex hyK hv1 (div_nonneg hcoef1 ha12_pos.le) (div_nonneg hcoef2 ha12_pos.le)
          (by rw [← add_div, div_self ha12_pos.ne'])
      have hw_eq : w = (a1 + a2) • u + (1 - (a1 + a2)) • (0 : EuclideanSpace ℝ (Fin d)) := by
        rw [smul_zero, add_zero]
        dsimp only [w, u]
        symm
        rw [smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ ha12_pos.ne', mul_div_cancel₀ _ ha12_pos.ne']
      rw [hw_eq]
      exact K.convex huK hK.zero_mem ha12_pos.le (sub_nonneg.2 ha12_le) (by ring)
    refine ⟨w, hwK, ?_⟩
    dsimp [w]
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
      mul_div_cancel₀ _ hs_pos.ne']
    module
  have hcell_lb : ∀ x ∈ F, ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) ≤
      ∫⁻ z in Ep x, (volume (macbeathRegion K 1 z))⁻¹ := by
    intro x hx
    have hx_er : x ∈ erosion γ ε K := hF_sub hx
    have hx_K : x ∈ (K : Set _) := erosion_subset hK.zero_mem hγ hε0.le hε.le hx_er
    have hvol_scale : ∀ r : ℝ, 0 ≤ r →
        volume ((fun u => x + r • L x u) '' Metric.closedBall 0 1) =
          ENNReal.ofReal (r ^ d) *
            volume ((fun u => x + L x u) '' Metric.closedBall 0 1) := by
      intro r hr
      have htrans (s : Set (EuclideanSpace ℝ (Fin d))) :
          volume ((fun v => x + v) '' s) = volume s := by
        have hpre : (fun v => x + v) '' s = (fun v => -x + v) ⁻¹' s := by
          ext y; constructor
          · rintro ⟨v, hv, rfl⟩; simpa using hv
          · intro hy; exact ⟨-x + y, hy, by abel_nf⟩
        rw [hpre, MeasureTheory.measure_preimage_add]
      have h1 : (fun u => x + r • L x u) '' Metric.closedBall 0 1 =
          (fun v => x + v) '' (r • (L x '' Metric.closedBall 0 1)) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨r • L x u, ⟨L x u, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      have h2 : (fun u => x + L x u) '' Metric.closedBall 0 1 =
          (fun v => x + v) '' (L x '' Metric.closedBall 0 1) := by
        ext y; constructor
        · rintro ⟨u, hu, rfl⟩; exact ⟨L x u, ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩
      rw [h1, h2, htrans, htrans, Measure.addHaar_smul_of_nonneg volume hr,
        finrank_euclideanSpace_fin]
    have hvol_Ep_pos : volume (Ep x) ≠ 0 := by
      rw [hvol_scale lamP' hlam0.le]
      have hLlin : LinearMap.det ((L x).toLinearEquiv.toLinearMap) ≠ 0 := by
        have hmul : LinearMap.det ((L x).toLinearEquiv.toLinearMap) *
            LinearMap.det ((L x).symm.toLinearEquiv.toLinearMap) = 1 := by
          rw [← LinearMap.det_comp]
          have : (L x).toLinearEquiv.toLinearMap.comp
              (L x).symm.toLinearEquiv.toLinearMap = LinearMap.id := by ext u; simp
          rw [this, LinearMap.det_id]
        exact left_ne_zero_of_mul_eq_one hmul
      have h1_pos : volume ((fun u => x + L x u) '' Metric.closedBall 0 1) ≠ 0 := by
        have htrans : volume ((fun u => x + L x u) '' Metric.closedBall 0 1) =
            volume ((L x).toLinearEquiv.toLinearMap '' Metric.closedBall 0 1) := by
          have hpre : (fun u => x + L x u) '' Metric.closedBall 0 1 =
              (fun v => -x + v) ⁻¹' ((L x).toLinearEquiv.toLinearMap '' Metric.closedBall 0 1) := by
            ext y; constructor
            · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, by simp⟩
            · rintro ⟨u, hu, heq⟩
              exact ⟨u, hu, by change x + L x u = y; dsimp at heq; rw [heq]; abel_nf⟩
          rw [hpre, MeasureTheory.measure_preimage_add]
        rw [htrans, Measure.addHaar_image_linearMap]
        exact mul_ne_zero (ENNReal.ofReal_pos.2 (abs_pos.2 hLlin)).ne'
          (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'
      exact mul_ne_zero (ENNReal.ofReal_pos.2 (pow_pos hlam0 d)).ne' h1_pos
    have hvol_Ep_top : volume (Ep x) ≠ ⊤ :=
      ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) 1).image
        (continuous_const.add
          (continuous_const_smul lamP' |>.comp (L x).continuous))).measure_lt_top.ne
    have hpt : ∀ z ∈ Ep x,
        ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) * (volume (Ep x))⁻¹ ≤
          (volume (macbeathRegion K 1 z))⁻¹ := by
      intro z hz
      have hzM : z ∈ macbeathRegion K lamP' x := hE_sub x hx_er lamP' hlam0.le hz
      have hzK : z ∈ (K : Set _) :=
        macbeathRegion_subset hlam0.le (by linarith) hx_K hzM
      have hinter : (macbeathRegion K lamP' x ∩ macbeathRegion K lamP' z).Nonempty :=
        ⟨z, hzM, center_mem_macbeathRegion hzK lamP'⟩
      have hexp := expansion_containment hlam0 (by linarith) hx_K hinter
        (α := 1 / lamP') (by positivity)
      rw [one_div_mul_cancel hlam0.ne'] at hexp
      have hβ_le : (2 + 1 / lamP' * (1 + lamP')) / (1 - lamP') * lamP' ≤ 2 := by
        have h1m : 0 < 1 - lamP' := by linarith
        have heq : (2 + 1 / lamP' * (1 + lamP')) / (1 - lamP') * lamP' =
            (1 + 3 * lamP') / (1 - lamP') := by field_simp [hlam0.ne', h1m.ne']; ring
        rw [heq, div_le_iff₀ h1m]; linarith
      have hβ_nn : 0 ≤ (2 + 1 / lamP' * (1 + lamP')) / (1 - lamP') * lamP' := by
        have : 0 < 1 - lamP' := by linarith
        positivity
      have hMz_sub : macbeathRegion K 1 z ⊆
          (fun u => x + (2 * κ) • L x u) '' Metric.closedBall 0 1 :=
        (hexp.trans (macbeathRegion_mono hβ_nn hβ_le hx_K)).trans (hE_sup x hx_er 2 (by norm_num))
      have hvol_le : volume (macbeathRegion K 1 z) ≤
          ENNReal.ofReal ((2 * κ / lamP') ^ d) * volume (Ep x) := by
        calc volume (macbeathRegion K 1 z)
            ≤ volume ((fun u => x + (2 * κ) • L x u) '' Metric.closedBall 0 1) :=
              measure_mono hMz_sub
          _ = ENNReal.ofReal ((2 * κ) ^ d) *
                volume ((fun u => x + L x u) '' Metric.closedBall 0 1) :=
              hvol_scale (2 * κ) (by positivity)
          _ = ENNReal.ofReal ((2 * κ / lamP') ^ d) * volume (Ep x) := by
              rw [hvol_scale lamP' hlam0.le, ← mul_assoc,
                ← ENNReal.ofReal_mul (by positivity), ← mul_pow,
                div_mul_cancel₀ _ hlam0.ne']
      have hinv_le : (ENNReal.ofReal ((2 * κ / lamP') ^ d) * volume (Ep x))⁻¹ ≤
          (volume (macbeathRegion K 1 z))⁻¹ := ENNReal.inv_le_inv.2 hvol_le
      have hinv_eq : (ENNReal.ofReal ((2 * κ / lamP') ^ d) * volume (Ep x))⁻¹ =
          ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) * (volume (Ep x))⁻¹ := by
        rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← inv_pow, inv_div]
      rwa [← hinv_eq]
    calc ENNReal.ofReal ((lamP' / (2 * κ)) ^ d)
        = ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) * (volume (Ep x))⁻¹ * volume (Ep x) := by
            rw [mul_assoc, ENNReal.inv_mul_cancel hvol_Ep_pos hvol_Ep_top, mul_one]
      _ = ∫⁻ _ in Ep x, ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) * (volume (Ep x))⁻¹ := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ z in Ep x, (volume (macbeathRegion K 1 z))⁻¹ :=
            setLIntegral_mono' (hEp_meas x hx) hpt
  have hsum : (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) ≤
      ∑ x ∈ F, ∫⁻ z in Ep x, (volume (macbeathRegion K 1 z))⁻¹ := by
    calc (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (2 * κ)) ^ d)
        = ∑ _ ∈ F, ENNReal.ofReal ((lamP' / (2 * κ)) ^ d) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ F, ∫⁻ z in Ep x, (volume (macbeathRegion K 1 z))⁻¹ :=
            Finset.sum_le_sum hcell_lb
  have hunion : (∑ x ∈ F, ∫⁻ z in Ep x, (volume (macbeathRegion K 1 z))⁻¹) =
      ∫⁻ z in ⋃ x ∈ F, Ep x, (volume (macbeathRegion K 1 z))⁻¹ :=
    (lintegral_biUnion_finset hF_disj hEp_meas _).symm
  calc (F.card : ℝ≥0∞) * ENNReal.ofReal ((lamP' / (2 * κ)) ^ d)
      ≤ ∫⁻ z in ⋃ x ∈ F, Ep x, (volume (macbeathRegion K 1 z))⁻¹ := hsum.trans_eq hunion
    _ ≤ ∫⁻ z in (1 - ε / γ) • (K : Set _), (volume (macbeathRegion K 1 z))⁻¹ :=
          lintegral_mono_set (Set.iUnion₂_subset hEp_sub)

/-- **Parametric Delone Packing Size Bound (`d ≥ 2`)**: for any `κ`-approximate family of
Macbeath ellipsoids (`1 ≤ κ`, `0 < lamP' ≤ 1/5`) and `2 ≤ d`, any finite packing set `F ⊆ K_ε`
has cardinality `|F| ≤ C(d, γ, κ, lamP') * (1 / ε)^{(d-1)/2}`. -/
theorem delone_size_bound_approx {d : ℕ} (hd : 2 ≤ d) {γ κ lamP' : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hκ : 1 ≤ κ) (hlam0 : 0 < lamP') (hlam5 : lamP' ≤ 1 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d))), IsCanonicalForm γ K →
      ∀ ε : ℝ, 0 < ε → 2 * ε < γ →
        ∀ (L : EuclideanSpace ℝ (Fin d) →
            (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d))),
          (∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
            (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x) →
          (∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
            macbeathRegion K r x ⊆ (fun u => x + (r * κ) • L x u) '' Metric.closedBall 0 1) →
          ∀ (F : Finset (EuclideanSpace ℝ (Fin d))),
            (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ erosion γ ε K →
            (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
              (fun x => (fun u => x + lamP' • L x u) '' Metric.closedBall 0 1) →
            (F.card : ℝ) ≤ C * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lintegral_inv_volume_macbeathRegion_le hd hγ0 hγ1
  set C : ℝ := C₀ * (2 * κ / lamP') ^ d * γ ^ (((d : ℝ) - 1) / 2)
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun K hK ε hε0 hε L hE_sub hE_sup F hF_sub hF_disj => ?_⟩
  have hδ0 : 0 < ε / γ := div_pos hε0 hγ0
  have hδ1 : ε / γ < 1 := (div_lt_one hγ0).2 (by linarith)
  have h1 := packing_card_mul_le_lintegral (by omega) hK hε0 hε hκ hlam0 hlam5 L
    hE_sub hE_sup hF_sub hF_disj
  have h2 := hC₀ K hK (ε / γ) hδ0 hδ1
  have hcomb : ENNReal.ofReal ((F.card : ℝ) * (lamP' / (2 * κ)) ^ d) ≤
      ENNReal.ofReal (C₀ * (1 / (ε / γ)) ^ (((d : ℝ) - 1) / 2)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact h1.trans h2
  have hreal : (F.card : ℝ) * (lamP' / (2 * κ)) ^ d ≤
      C₀ * (1 / (ε / γ)) ^ (((d : ℝ) - 1) / 2) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hcomb
  have hpow_split : (1 / (ε / γ)) ^ (((d : ℝ) - 1) / 2) =
      γ ^ (((d : ℝ) - 1) / 2) * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
    have : 1 / (ε / γ) = γ * (1 / ε) := by field_simp [hγ0.ne', hε0.ne']
    rw [this, Real.mul_rpow hγ0.le (by positivity)]
  rw [hpow_split] at hreal
  have hdiv := (le_div_iff₀ (pow_pos (div_pos hlam0 (by positivity)) d)).2 hreal
  refine hdiv.trans_eq ?_
  dsimp [C]
  have hinv : ((lamP' / (2 * κ)) ^ d)⁻¹ = (2 * κ / lamP') ^ d := by
    rw [← inv_pow, inv_div]
  rw [div_eq_mul_inv, hinv]
  ring

/-- **Theorem 3.1 (`size-bound.thm`, Delone Set Size Bound, `d ≥ 2`)**:
For every dimension `d ≥ 2` and `γ ∈ (0, 1]`, there exists `C > 0` depending only on `d` and `γ`
such that for any `γ`-canonical convex body `K ⊆ ℝᵈ`, any `0 < ε < γ / 2`, and any finite
packing set `X ⊆ K_ε` (in particular any maximal Delone set `X_ε`),
`|X| ≤ C * (1 / ε)^{(d - 1) / 2}`.
(Dimension `d ≥ 2` is sharp: `size_bound_false_dim_one` in `Delone.lean` disproves the bound
at `d = 1`, where `delone_size_bound_dim_one` below gives the sharp `O(1 + log(1 / ε))` bound.) -/
theorem delone_size_bound {d : ℕ} (hd : 2 ≤ d) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin d))), IsCanonicalForm γ K →
      ∀ ε : ℝ, 0 < ε → 2 * ε < γ →
        ∀ (X : Finset (EuclideanSpace ℝ (Fin d))),
          IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin d))) →
          (X.card : ℝ) ≤ C * (1 / ε) ^ (((d : ℝ) - 1) / 2) := by
  have hd1 : 1 ≤ d := by omega
  have hκ : 1 ≤ Real.sqrt d := by
    rw [Real.le_sqrt zero_le_one (Nat.cast_nonneg d)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    linarith
  obtain ⟨C, hC_pos, hC⟩ := delone_size_bound_approx hd hγ0 hγ1 hκ (lambdaP_pos hd1)
    (lambdaP_lt_one_fifth hd1).le
  refine ⟨C, hC_pos, fun K hK ε hε0 hε X hX => ?_⟩
  classical
  let L : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) := fun x =>
    if hx : x ∈ interior (K : Set _) then (exists_macbeath_john_equiv hx).choose
    else ContinuousLinearEquiv.refl ℝ _
  have hL_eq : ∀ x ∈ erosion γ ε K, ∀ r : ℝ,
      macbeathEllipsoid K r x = (fun u => x + r • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r
    have hx_int : x ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hx
    have hspec := (exists_macbeath_john_equiv hx_int).choose_spec
    simpa [L, hx_int] using hspec.1 r
  have hE_sub : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x := by
    intro x hx r _
    rw [← hL_eq x hx r]
    exact macbeathEllipsoid_subset_macbeathRegion r x
  have hE_sup : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K r x ⊆
        (fun u => x + (r * Real.sqrt d) • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r _
    have hx_int : x ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hx
    rw [← hL_eq x hx (r * Real.sqrt d)]
    exact macbeathRegion_subset_macbeathEllipsoid_sqrt r hx_int
  have hF_disj : (X : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint
      (fun x => (fun u => x + lambdaP d • L x u) '' Metric.closedBall 0 1) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    have h1 := hL_eq x (hX.subset_erosion hx) (lambdaP d)
    have h2 := hL_eq y (hX.subset_erosion hy) (lambdaP d)
    rw [← h1, ← h2]
    exact hX.pairwiseDisjoint hx hy hxy
  exact hC K hK ε hε0 hε L hE_sub hE_sup X hX.subset_erosion hF_disj

/-- **Sharp 1D Delone Set Size Bound (`d = 1`)**: for `d = 1` and `0 < γ ≤ 1`, any finite
packing set `X ⊆ K_ε` satisfies `|X| ≤ C(γ) * (1 + log (1 / ε))`. -/
theorem delone_size_bound_dim_one {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : ConvexBody (EuclideanSpace ℝ (Fin 1))), IsCanonicalForm γ K →
      ∀ ε : ℝ, 0 < ε → 2 * ε < γ →
        ∀ (X : Finset (EuclideanSpace ℝ (Fin 1))),
          IsPackingEllipsoidSet K γ ε (X : Set (EuclideanSpace ℝ (Fin 1))) →
          (X.card : ℝ) ≤ C * (1 + Real.log (1 / ε)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := lintegral_inv_volume_macbeathRegion_le_dim_one hγ0 hγ1
  set C : ℝ := C₀ * (2 * Real.sqrt 1 / lambdaP 1) ^ 1
  have hC_pos : 0 < C := by
    have := lambdaP_pos (d := 1) le_rfl
    dsimp [C]; positivity
  refine ⟨C, hC_pos, fun K hK ε hε0 hε X hX => ?_⟩
  classical
  let L : EuclideanSpace ℝ (Fin 1) →
      (EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1)) := fun x =>
    if hx : x ∈ interior (K : Set _) then (exists_macbeath_john_equiv hx).choose
    else ContinuousLinearEquiv.refl ℝ _
  have hL_eq : ∀ x ∈ erosion γ ε K, ∀ r : ℝ,
      macbeathEllipsoid K r x = (fun u => x + r • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r
    have hx_int : x ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hx
    have hspec := (exists_macbeath_john_equiv hx_int).choose_spec
    simpa [L, hx_int] using hspec.1 r
  have hE_sub : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      (fun u => x + r • L x u) '' Metric.closedBall 0 1 ⊆ macbeathRegion K r x := by
    intro x hx r _; rw [← hL_eq x hx r]; exact macbeathEllipsoid_subset_macbeathRegion r x
  have hE_sup : ∀ x ∈ erosion γ ε K, ∀ r : ℝ, 0 ≤ r →
      macbeathRegion K r x ⊆
        (fun u => x + (r * Real.sqrt 1) • L x u) '' Metric.closedBall 0 1 := by
    intro x hx r _
    have hx_int : x ∈ interior (K : Set _) :=
      erosion_subset_interior hK.zero_mem_interior hγ0 hε0 hε hx
    rw [← hL_eq x hx (r * Real.sqrt 1)]
    simpa using macbeathRegion_subset_macbeathEllipsoid_sqrt r hx_int
  have hF_disj : (X : Set (EuclideanSpace ℝ (Fin 1))).PairwiseDisjoint
      (fun x => (fun u => x + lambdaP 1 • L x u) '' Metric.closedBall 0 1) := by
    intro x hx y hy hxy
    dsimp only [Function.onFun]
    rw [← hL_eq x (hX.subset_erosion hx) (lambdaP 1),
      ← hL_eq y (hX.subset_erosion hy) (lambdaP 1)]
    exact hX.pairwiseDisjoint hx hy hxy
  have hδ0 : 0 < ε / γ := div_pos hε0 hγ0
  have hδ1 : ε / γ < 1 := (div_lt_one hγ0).2 (by linarith)
  have h1 := packing_card_mul_le_lintegral (d := 1) le_rfl hK hε0 hε (by simp)
    (lambdaP_pos (d := 1) le_rfl) (lambdaP_lt_one_fifth (d := 1) le_rfl).le L
    hE_sub hE_sup hX.subset_erosion hF_disj
  have h2 := hC₀ K hK (ε / γ) hδ0 hδ1
  have hlog_le : Real.log (1 / (ε / γ)) ≤ Real.log (1 / ε) := by
    apply Real.log_le_log (by positivity)
    have : 1 / (ε / γ) = γ / ε := by field_simp [hγ0.ne', hε0.ne']
    rw [this]
    exact div_le_div_of_nonneg_right hγ1 hε0.le
  have hcomb : ENNReal.ofReal ((X.card : ℝ) * (lambdaP 1 / (2 * Real.sqrt 1)) ^ 1) ≤
      ENNReal.ofReal (C₀ * (1 + Real.log (1 / (ε / γ)))) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    exact h1.trans h2
  have hreal : (X.card : ℝ) * (lambdaP 1 / (2 * Real.sqrt 1)) ^ 1 ≤
      C₀ * (1 + Real.log (1 / (ε / γ))) :=
    (ENNReal.ofReal_le_ofReal_iff (by
      have := Real.log_nonneg ((one_le_div hδ0).2 hδ1.le); positivity)).1 hcomb
  have hreal2 : (X.card : ℝ) * (lambdaP 1 / (2 * Real.sqrt 1)) ^ 1 ≤
      C₀ * (1 + Real.log (1 / ε)) := hreal.trans (by gcongr)
  have hdiv := (le_div_iff₀ (pow_pos (div_pos (lambdaP_pos (d := 1) le_rfl) (by positivity)) 1)).2
    hreal2
  refine hdiv.trans_eq ?_
  dsimp [C]
  have hinv : ((lambdaP 1 / (2 * Real.sqrt 1)) ^ 1)⁻¹ = (2 * Real.sqrt 1 / lambdaP 1) ^ 1 := by
    rw [← inv_pow, inv_div]
  rw [div_eq_mul_inv, hinv]
  ring

end Papers.arxiv_2607_28885
