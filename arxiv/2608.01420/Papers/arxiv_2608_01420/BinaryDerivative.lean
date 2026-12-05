module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ratan Bahadur Thapa, "Local Second-Order
   Bounds for Aggregation-Order Variation in Density Fusion", arXiv:2608.01420,
   https://arxiv.org/abs/2608.01420. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01420.BinaryAsymptotics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.Order.IntermediateValue

/-!
# Derivative Asymptotics of the Binary Balancing Residual

Formalizes parametric differentiation and derivative asymptotics of the binary balancing
residual (Section 4, lines 200–238, and Appendix A.2, lines 858–940) of Ratan Bahadur Thapa,
"Local Second-Order Bounds for Aggregation-Order Variation in Density Fusion" (`arXiv:2608.01420`).

## Main declarations

- `balancingResidualDeriv`: formal `t`-derivative `∂_t Φ_ε(t)` of the balancing residual.
- `deriv_g_bound_at_one`: local quadratic Taylor error bound for `x ↦ f x - x f'(x)` near `1`.
- `hasDerivAt_fDiv_left`: differentiability under the integral sign for
  `t ↦ D_f(r^ε ‖ (1 - t) r^ε + t s^ε)`.
- `hasDerivAt_balancingResidual`: differentiability of `t ↦ Φ_ε(t)` on `(0, 1)`.
- `deriv_balancingResidual_asymptotic`: uniform expansion `∂_t Φ_ε(t) = ε^2 Φ_2'(t) + o(ε^2)`
  on `[0, 1]`.

## Source correspondence

- Section 4 (lines 202–238) and Appendix A.2 (lines 858–940), parametric differentiation and
  uniform derivative expansion of `Φ_ε(t)` used in Lemma `\label{lem:root}`:
  `balancingResidualDeriv`, `hasDerivAt_balancingResidual`, `deriv_balancingResidual_asymptotic`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_01420

open Filter MeasureTheory Set
open scoped Topology Asymptotics

public section

/-- Formal `t`-derivative `∂_t Φ_ε(t)` obtained by differentiating under the integral sign. -/
noncomputable def balancingResidualDeriv {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : ℝ → ℝ) (r s : ℝ → Ω → ℝ) (a b eps t : ℝ) : ℝ :=
  let pt := segmentDensity (r eps) (s eps) t
  let g := fun x ↦ f x - x * deriv f x
  ∫ ω, (s eps ω - r eps ω) * (a * g (r eps ω / pt ω) - b * g (s eps ω / pt ω)) ∂μ

/-! ### Differentiability Under the Integral Sign and Derivative Asymptotics -/

/-- Taylor bound `|(f(1 + z) - (1 + z) f'(1 + z)) - (-2 A_2 z)| ≤ C_g |z|^2` near `z = 0`. -/
lemma deriv_g_bound_at_one {f : ℝ → ℝ} (hf : SmoothDivergenceGen f) :
    ∃ δ_g > 0, ∃ C_g > 0, ∀ z : ℝ, |z| ≤ δ_g →
      |(f (1 + z) - (1 + z) * deriv f (1 + z)) - (-2 * coeffA2 f * z)| ≤ C_g * |z| ^ 2 := by
  obtain ⟨δ₀, _, _, _, htaylor⟩ := taylor_bounds_at_one hf
  obtain ⟨δ₁, hδ₁, _, htb⟩ := htaylor 1 zero_lt_one
  set δ_g := min δ₁ 1
  have hδ_g : 0 < δ_g := lt_min hδ₁ zero_lt_one
  set C_g := 2 + |coeffA2 f| + 6 * |coeffA3 f| + 1
  have hC_g : 0 < C_g := by positivity
  refine ⟨δ_g, hδ_g, C_g, hC_g, ?_⟩
  intro z hz
  have hz1 : |z| ≤ δ₁ := hz.trans (min_le_left _ _)
  have hz_le1 : |z| ≤ 1 := hz.trans (min_le_right _ _)
  obtain ⟨hb0, hb1⟩ := htb z hz1
  rw [one_mul] at hb0 hb1
  have hdecomp : (f (1 + z) - (1 + z) * deriv f (1 + z)) - (-2 * coeffA2 f * z) =
      (f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
      (1 + z) * (deriv f (1 + z) -
        (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
      (-coeffA2 f - 3 * coeffA3 f) * z ^ 2 - 2 * coeffA3 f * z ^ 3 := by
    rw [coeffA2_def, coeffA3_def, secondDerivAtOne_def, thirdDerivAtOne_def]; ring
  have h1z : |1 + z| ≤ 2 := by
    calc |1 + z| ≤ |(1 : ℝ)| + |z| := abs_add_le _ _
      _ = 1 + |z| := by norm_num
      _ ≤ 1 + 1 := by linarith [hz_le1]
      _ = 2 := by norm_num
  have hz3 : |z| ^ 3 ≤ |z| ^ 2 := by nlinarith [abs_nonneg z, sq_nonneg |z|]
  have hm0 : |f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)| ≤ |z| ^ 3 := by
    simpa [sub_sub] using hb0
  have hm1 : |(1 + z) * (deriv f (1 + z) -
      (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2))| ≤
      2 * |z| ^ 2 := by
    rw [abs_mul]
    have hb1' : |deriv f (1 + z) -
        (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)| ≤ |z| ^ 2 := by
      simpa [sub_sub, sq_abs] using hb1
    exact mul_le_mul h1z hb1' (abs_nonneg _) zero_le_two
  have hm2 : |(-coeffA2 f - 3 * coeffA3 f) * z ^ 2| ≤
      (|coeffA2 f| + 3 * |coeffA3 f|) * |z| ^ 2 := by
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    calc |-coeffA2 f - 3 * coeffA3 f| ≤ |-coeffA2 f| + |3 * coeffA3 f| := abs_sub _ _
      _ = |coeffA2 f| + 3 * |coeffA3 f| := by
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have hm3 : |2 * coeffA3 f * z ^ 3| ≤ 2 * |coeffA3 f| * |z| ^ 3 := by
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsum_tri : |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
      (1 + z) * (deriv f (1 + z) -
        (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
      (-coeffA2 f - 3 * coeffA3 f) * z ^ 2 - 2 * coeffA3 f * z ^ 3| ≤
      |z| ^ 3 + 2 * |z| ^ 2 + (|coeffA2 f| + 3 * |coeffA3 f|) * |z| ^ 2 +
      2 * |coeffA3 f| * |z| ^ 3 := by
    have t1 : |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
        (1 + z) * (deriv f (1 + z) -
          (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
        (-coeffA2 f - 3 * coeffA3 f) * z ^ 2 - 2 * coeffA3 f * z ^ 3| ≤
        |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
          (1 + z) * (deriv f (1 + z) -
            (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
          (-coeffA2 f - 3 * coeffA3 f) * z ^ 2| +
        |2 * coeffA3 f * z ^ 3| := abs_sub _ _
    have t2 : |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
        (1 + z) * (deriv f (1 + z) -
          (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
        (-coeffA2 f - 3 * coeffA3 f) * z ^ 2| ≤
        |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
          (1 + z) * (deriv f (1 + z) -
            (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2))| +
        |(-coeffA2 f - 3 * coeffA3 f) * z ^ 2| := abs_add_le _ _
    have t3 : |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
        (1 + z) * (deriv f (1 + z) -
          (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2))| ≤
        |f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)| +
        |(1 + z) * (deriv f (1 + z) -
          (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2))| := abs_sub _ _
    linarith [t1, t2, t3, hm0, hm1, hm2, hm3]
  rw [hdecomp]
  calc |(f (1 + z) - (coeffA2 f * z ^ 2 + coeffA3 f * z ^ 3)) -
          (1 + z) * (deriv f (1 + z) -
            (secondDerivAtOne f * z + (1 / 2 : ℝ) * thirdDerivAtOne f * z ^ 2)) +
          (-coeffA2 f - 3 * coeffA3 f) * z ^ 2 - 2 * coeffA3 f * z ^ 3|
      ≤ |z| ^ 3 + 2 * |z| ^ 2 + (|coeffA2 f| + 3 * |coeffA3 f|) * |z| ^ 2 +
          2 * |coeffA3 f| * |z| ^ 3 := hsum_tri
    _ ≤ C_g * |z| ^ 2 := by
        have : |z| ^ 3 ≤ |z| ^ 2 := hz3
        nlinarith [abs_nonneg (coeffA2 f), abs_nonneg (coeffA3 f), sq_nonneg |z|]

/-- For sufficiently small `ε`, `t ↦ D_f(r^ε ‖ (1 - t) r^ε + t s^ε)` is differentiable on `(0, 1)`
with integrable derivative `∫ (s^ε - r^ε) {f(r^ε / p_t^ε) - (r^ε / p_t^ε) f'(r^ε / p_t^ε)} dμ`. -/
lemma hasDerivAt_fDiv_left {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ}
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      Integrable (fun ω ↦ (s ε ω - r ε ω) *
        (f (r ε ω / segmentDensity (r ε) (s ε) t ω) -
          (r ε ω / segmentDensity (r ε) (s ε) t ω) *
            deriv f (r ε ω / segmentDensity (r ε) (s ε) t ω))) μ ∧
      HasDerivAt (fun u ↦ fDiv μ f (r ε) (segmentDensity (r ε) (s ε) u))
        (∫ ω, (s ε ω - r ε ω) *
          (f (r ε ω / segmentDensity (r ε) (s ε) t ω) -
            (r ε ω / segmentDensity (r ε) (s ε) t ω) *
              deriv f (r ε ω / segmentDensity (r ε) (s ε) t ω)) ∂μ) t := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hchart_comp⟩, hchart_conv⟩ := lem_chart hp hr hs
  obtain ⟨δ₀, hδ₀, hf0_diff, hf1_diff, _⟩ := taylor_bounds_at_one hf
  obtain ⟨Cr, hCr, hbr⟩ := hr.ratio_sub_one_bound hp
  obtain ⟨Cs, hCs, hbs⟩ := hs.ratio_sub_one_bound hp
  set δ₁ := min (δ₀ / 2) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := min_le_right _ _
  have hsub_ioo : Icc (1 - δ₁) (1 + δ₁) ⊆ Ioo (1 - δ₀) (1 + δ₀) := by
    intro x hx
    exact ⟨by linarith [hx.1, hδ₁_lt], by linarith [hx.2, hδ₁_lt]⟩
  have hf_cont : ContinuousOn f (Icc (1 - δ₁) (1 + δ₁)) :=
    (hf0_diff.mono hsub_ioo).continuousOn
  have hdf_cont : ContinuousOn (deriv f) (Icc (1 - δ₁) (1 + δ₁)) :=
    (hf1_diff.mono hsub_ioo).continuousOn
  have hg_cont : ContinuousOn (fun x ↦ f x - x * deriv f x) (Icc (1 - δ₁) (1 + δ₁)) :=
    hf_cont.sub (continuousOn_id.mul hdf_cont)
  obtain ⟨Kf, hKf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont
  obtain ⟨Kg, hKg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  set Kf' := max Kf 0
  set Kg' := max Kg 0
  have hf_smooth := hf
  rw [localChartPerturbation_iff] at hr hs
  rw [probDensity_iff] at hp
  rw [smoothDivergenceGen_iff] at hf
  obtain ⟨_, _, _, _, hr_meas, _⟩ := hr
  obtain ⟨_, _, _, _, hs_meas, _⟩ := hs
  filter_upwards [hchart_comp, hchart_conv δ₁ hδ₁, hbr, hbs] with ε hcomp hconv hεr hεs t ht
  have ht_Icc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  set F : ℝ → Ω → ℝ := fun u ω ↦
    segmentDensity (r ε) (s ε) u ω * f (r ε ω / segmentDensity (r ε) (s ε) u ω)
  set F' : ℝ → Ω → ℝ := fun u ω ↦
    (s ε ω - r ε ω) *
      (f (r ε ω / segmentDensity (r ε) (s ε) u ω) -
        (r ε ω / segmentDensity (r ε) (s ε) u ω) *
          deriv f (r ε ω / segmentDensity (r ε) (s ε) u ω))
  have hf_clamp_meas :
      Measurable (fun x : ℝ ↦ f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) x)) :=
    (hf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x ↦ Subtype.coe_prop _)).measurable
  have hdf_clamp_meas :
      Measurable (fun x : ℝ ↦ deriv f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) x)) :=
    (hdf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x ↦ Subtype.coe_prop _)).measurable
  have hF_meas : ∀ u ∈ Ioo (0 : ℝ) 1, AEStronglyMeasurable (F u) μ := by
    intro u hu
    have hseg_m : Measurable (segmentDensity (r ε) (s ε) u) := by
      have heq : segmentDensity (r ε) (s ε) u =
          fun ω ↦ (1 - u) * r ε ω + u * s ε ω := by ext ω; rw [segmentDensity_apply]
      rw [heq]
      exact (measurable_const.mul (hr_meas ε)).add (measurable_const.mul (hs_meas ε))
    have hrat_m : Measurable (fun ω ↦ r ε ω / segmentDensity (r ε) (s ε) u ω) :=
      (hr_meas ε).div hseg_m
    refine (hseg_m.mul (hf_clamp_meas.comp hrat_m)).aestronglyMeasurable.congr ?_
    filter_upwards [hconv] with ω hω_conv
    obtain ⟨hzr, _⟩ := hω_conv u (Ioo_subset_Icc_self hu)
    have hmem : r ε ω / segmentDensity (r ε) (s ε) u ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
      rw [abs_le] at hzr; constructor <;> linarith [hzr.1, hzr.2]
    change segmentDensity (r ε) (s ε) u ω *
        f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (r ε ω / segmentDensity (r ε) (s ε) u ω)) =
      segmentDensity (r ε) (s ε) u ω * f (r ε ω / segmentDensity (r ε) (s ε) u ω)
    rw [congrArg Subtype.val (projIcc_of_mem (by linarith) hmem)]
  have hF'_meas : AEStronglyMeasurable (F' t) μ := by
    have hseg_m : Measurable (segmentDensity (r ε) (s ε) t) := by
      have heq : segmentDensity (r ε) (s ε) t =
          fun ω ↦ (1 - t) * r ε ω + t * s ε ω := by ext ω; rw [segmentDensity_apply]
      rw [heq]
      exact (measurable_const.mul (hr_meas ε)).add (measurable_const.mul (hs_meas ε))
    have hrat_m : Measurable (fun ω ↦ r ε ω / segmentDensity (r ε) (s ε) t ω) :=
      (hr_meas ε).div hseg_m
    have hm_clamp : Measurable (fun ω ↦ (s ε ω - r ε ω) *
        (f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (r ε ω / segmentDensity (r ε) (s ε) t ω)) -
          (r ε ω / segmentDensity (r ε) (s ε) t ω) *
            deriv f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith)
              (r ε ω / segmentDensity (r ε) (s ε) t ω)))) :=
      ((hs_meas ε).sub (hr_meas ε)).mul
        ((hf_clamp_meas.comp hrat_m).sub (hrat_m.mul (hdf_clamp_meas.comp hrat_m)))
    refine hm_clamp.aestronglyMeasurable.congr ?_
    filter_upwards [hconv] with ω hω_conv
    obtain ⟨hzr, _⟩ := hω_conv t ht_Icc
    have hmem : r ε ω / segmentDensity (r ε) (s ε) t ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
      rw [abs_le] at hzr; constructor <;> linarith [hzr.1, hzr.2]
    dsimp only [F']
    rw [congrArg Subtype.val (projIcc_of_mem (by linarith) hmem)]
  have hF_int : Integrable (F t) μ := by
    refine (hp.2.2.1.const_mul (c₂ * Kf')).mono' (hF_meas t ht) ?_
    filter_upwards [hcomp, hconv] with ω hω_comp hω_conv
    obtain ⟨hpt_lo, hpt_hi⟩ := hω_comp t ht_Icc
    obtain ⟨hzr, _⟩ := hω_conv t ht_Icc
    have hpω : 0 < p ω := hp.2.1 ω
    have hpt_nonneg : 0 ≤ segmentDensity (r ε) (s ε) t ω :=
      le_trans (mul_nonneg (le_of_lt hc₁) (le_of_lt hpω)) hpt_lo
    have hrat_mem : r ε ω / segmentDensity (r ε) (s ε) t ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
      rw [abs_le] at hzr; constructor <;> linarith [hzr.1, hzr.2]
    have hf_bd : |f (r ε ω / segmentDensity (r ε) (s ε) t ω)| ≤ Kf' := by
      rw [← Real.norm_eq_abs]; exact (hKf _ hrat_mem).trans (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpt_nonneg]
    calc segmentDensity (r ε) (s ε) t ω * |f (r ε ω / segmentDensity (r ε) (s ε) t ω)|
        ≤ (c₂ * p ω) * Kf' :=
          mul_le_mul hpt_hi hf_bd (abs_nonneg _) (mul_nonneg (le_of_lt hc₂) (le_of_lt hpω))
      _ = c₂ * Kf' * p ω := by ring
  have h_bound : ∀ᵐ ω ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖F' u ω‖ ≤ ((Cs + Cr) * |ε| * Kg') * p ω := by
    filter_upwards [hconv, hεr, hεs] with ω hω_conv hωr hωs u hu
    obtain ⟨hzr, _⟩ := hω_conv u (Ioo_subset_Icc_self hu)
    have hpω : 0 < p ω := hp.2.1 ω
    have hrat_mem : r ε ω / segmentDensity (r ε) (s ε) u ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
      rw [abs_le] at hzr; constructor <;> linarith [hzr.1, hzr.2]
    have hg_bd : |f (r ε ω / segmentDensity (r ε) (s ε) u ω) -
        (r ε ω / segmentDensity (r ε) (s ε) u ω) *
          deriv f (r ε ω / segmentDensity (r ε) (s ε) u ω)| ≤ Kg' := by
      rw [← Real.norm_eq_abs]; exact (hKg _ hrat_mem).trans (le_max_left _ _)
    have hsr : |s ε ω - r ε ω| ≤ (Cs + Cr) * |ε| * p ω := by
      calc |s ε ω - r ε ω| = |(s ε ω - p ω) - (r ε ω - p ω)| := by ring_nf
        _ ≤ |s ε ω - p ω| + |r ε ω - p ω| := abs_sub _ _
        _ ≤ Cs * |ε| * p ω + Cr * |ε| * p ω := add_le_add hωs hωr
        _ = (Cs + Cr) * |ε| * p ω := by ring
    have hKg_nn : 0 ≤ Kg' := le_max_right _ _
    rw [Real.norm_eq_abs, abs_mul]
    calc |s ε ω - r ε ω| * |f (r ε ω / segmentDensity (r ε) (s ε) u ω) -
            (r ε ω / segmentDensity (r ε) (s ε) u ω) *
              deriv f (r ε ω / segmentDensity (r ε) (s ε) u ω)|
        ≤ ((Cs + Cr) * |ε| * p ω) * Kg' :=
          mul_le_mul hsr hg_bd (abs_nonneg _)
            (mul_nonneg (mul_nonneg (add_nonneg (le_of_lt hCs) (le_of_lt hCr)) (abs_nonneg ε))
              (le_of_lt hpω))
      _ = ((Cs + Cr) * |ε| * Kg') * p ω := by ring
  have h_diff : ∀ᵐ ω ∂μ, ∀ u ∈ Ioo (0 : ℝ) 1, HasDerivAt (F · ω) (F' u ω) u := by
    filter_upwards [hcomp, hconv] with ω hω_comp hω_conv u hu
    have hu_Icc := Ioo_subset_Icc_self hu
    obtain ⟨hpt_lo, _⟩ := hω_comp u hu_Icc
    obtain ⟨hzr, _⟩ := hω_conv u hu_Icc
    have hpω : 0 < p ω := hp.2.1 ω
    have hpt_pos : 0 < segmentDensity (r ε) (s ε) u ω := (mul_pos hc₁ hpω).trans_le hpt_lo
    have hpt_ne : segmentDensity (r ε) (s ε) u ω ≠ 0 := ne_of_gt hpt_pos
    have hrat_mem : r ε ω / segmentDensity (r ε) (s ε) u ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
      rw [abs_le] at hzr; constructor <;> linarith [hzr.1, hzr.2]
    have hseg_d : HasDerivAt (fun v ↦ segmentDensity (r ε) (s ε) v ω) (s ε ω - r ε ω) u := by
      have heq : (fun v ↦ segmentDensity (r ε) (s ε) v ω) =
          fun v ↦ (1 - v) * r ε ω + v * s ε ω := by ext v; rw [segmentDensity_apply]
      rw [heq]
      have h1 : HasDerivAt (fun v : ℝ ↦ (1 - v) * r ε ω) (-r ε ω) u := by
        simpa using ((hasDerivAt_id u).const_sub (1 : ℝ)).mul_const (r ε ω)
      have h2 : HasDerivAt (fun v : ℝ ↦ v * s ε ω) (s ε ω) u := by
        simpa using (hasDerivAt_id u).mul_const (s ε ω)
      convert h1.add h2 using 1
      ring
    have hrat_d : HasDerivAt (fun v ↦ r ε ω / segmentDensity (r ε) (s ε) v ω)
        (-(r ε ω * (s ε ω - r ε ω)) / (segmentDensity (r ε) (s ε) u ω) ^ 2) u := by
      have hd := (hasDerivAt_const u (r ε ω)).div hseg_d hpt_ne
      convert hd using 1
      ring
    have hf_d : HasDerivAt f (deriv f (r ε ω / segmentDensity (r ε) (s ε) u ω))
        (r ε ω / segmentDensity (r ε) (s ε) u ω) :=
      (hf0_diff.differentiableAt (isOpen_Ioo.mem_nhds (hsub_ioo hrat_mem))).hasDerivAt
    have hcomp_d := hf_d.comp u hrat_d
    have hmul_d := hseg_d.mul hcomp_d
    have hder_eq : (s ε ω - r ε ω) * f (r ε ω / segmentDensity (r ε) (s ε) u ω) +
        segmentDensity (r ε) (s ε) u ω *
          (deriv f (r ε ω / segmentDensity (r ε) (s ε) u ω) *
            (-(r ε ω * (s ε ω - r ε ω)) / (segmentDensity (r ε) (s ε) u ω) ^ 2)) = F' u ω := by
      dsimp only [F']
      field_simp [hpt_ne]
      ring
    rw [← hder_eq]
    exact hmul_d
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (isOpen_Ioo.mem_nhds ht)
    ((Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht)) fun u hu ↦ hF_meas u hu)
    hF_int
    hF'_meas
    h_bound
    (hp.2.2.1.const_mul _)
    h_diff
  have heq_fn : (fun u ↦ fDiv μ f (r ε) (segmentDensity (r ε) (s ε) u)) =
      fun u ↦ ∫ ω, F u ω ∂μ := by
    ext u; rw [fDiv_def]
  rw [heq_fn]
  exact hmain

/-- Differentiability of `t ↦ Φ_ε(t)` on `(0, 1)` for sufficiently small `ε`. -/
lemma hasDerivAt_balancingResidual {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ} (a b : ℝ)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (balancingResidual μ f r s a b ε)
        (balancingResidualDeriv μ f r s a b ε t) t := by
  filter_upwards [hasDerivAt_fDiv_left hp hf hr hs,
    hasDerivAt_fDiv_left hp hf hs hr] with ε hdL hdR t ht
  have h1t : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self 1 ht.1⟩
  have hseg_1t : segmentDensity (s ε) (r ε) (1 - t) = segmentDensity (r ε) (s ε) t := by
    ext ω; simp only [segmentDensity_apply]; ring
  have hseg_fn : (fun u ↦ segmentDensity (s ε) (r ε) (1 - u)) = segmentDensity (r ε) (s ε) := by
    ext u ω; simp only [segmentDensity_apply]; ring
  obtain ⟨hintL, hderL⟩ := hdL t ht
  obtain ⟨hintR, hderR⟩ := hdR (1 - t) h1t
  rw [hseg_1t] at hintR hderR
  have hR_comp : HasDerivAt (fun u ↦ fDiv μ f (s ε) (segmentDensity (r ε) (s ε) u))
      (-(∫ ω, (r ε ω - s ε ω) *
        (f (s ε ω / segmentDensity (r ε) (s ε) t ω) -
          (s ε ω / segmentDensity (r ε) (s ε) t ω) *
            deriv f (s ε ω / segmentDensity (r ε) (s ε) t ω)) ∂μ)) t := by
    have hd1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have hcomp : HasDerivAt (fun u ↦ fDiv μ f (s ε) (segmentDensity (s ε) (r ε) (1 - u)))
        ((∫ ω, (r ε ω - s ε ω) *
          (f (s ε ω / segmentDensity (r ε) (s ε) t ω) -
            (s ε ω / segmentDensity (r ε) (s ε) t ω) *
              deriv f (s ε ω / segmentDensity (r ε) (s ε) t ω)) ∂μ) * -1) t :=
      hderR.comp t hd1
    have heq_f : (fun u ↦ fDiv μ f (s ε) (segmentDensity (s ε) (r ε) (1 - u))) =
        fun u ↦ fDiv μ f (s ε) (segmentDensity (r ε) (s ε) u) := by
      ext u; rw [congrFun hseg_fn u]
    rw [heq_f] at hcomp
    convert hcomp using 1
    ring
  have hcomb : HasDerivAt (fun u ↦ a * fDiv μ f (r ε) (segmentDensity (r ε) (s ε) u) -
      b * fDiv μ f (s ε) (segmentDensity (r ε) (s ε) u))
      (a * (∫ ω, (s ε ω - r ε ω) *
          (f (r ε ω / segmentDensity (r ε) (s ε) t ω) -
            (r ε ω / segmentDensity (r ε) (s ε) t ω) *
              deriv f (r ε ω / segmentDensity (r ε) (s ε) t ω)) ∂μ) -
        b * -(∫ ω, (r ε ω - s ε ω) *
          (f (s ε ω / segmentDensity (r ε) (s ε) t ω) -
            (s ε ω / segmentDensity (r ε) (s ε) t ω) *
              deriv f (s ε ω / segmentDensity (r ε) (s ε) t ω)) ∂μ)) t :=
    (hderL.const_mul a).sub (hR_comp.const_mul b)
  have heq_res : (fun u ↦ a * fDiv μ f (r ε) (segmentDensity (r ε) (s ε) u) -
      b * fDiv μ f (s ε) (segmentDensity (r ε) (s ε) u)) =
      balancingResidual μ f r s a b ε := by
    ext u; rw [balancingResidual_def]
  rw [heq_res] at hcomb
  convert hcomb using 1
  rw [balancingResidualDeriv]
  dsimp only
  set g := fun x ↦ f x - x * deriv f x
  set pt := segmentDensity (r ε) (s ε) t
  have h1 : a * (∫ ω, (s ε ω - r ε ω) * g (r ε ω / pt ω) ∂μ) -
      b * -(∫ ω, (r ε ω - s ε ω) * g (s ε ω / pt ω) ∂μ) =
      (∫ ω, a * ((s ε ω - r ε ω) * g (r ε ω / pt ω)) ∂μ) -
        (∫ ω, b * ((s ε ω - r ε ω) * g (s ε ω / pt ω)) ∂μ) := by
    have hneg : (∫ ω, (r ε ω - s ε ω) * g (s ε ω / pt ω) ∂μ) =
        -(∫ ω, (s ε ω - r ε ω) * g (s ε ω / pt ω) ∂μ) := by
      rw [← integral_neg]; congr 1; ext ω; ring
    rw [hneg, integral_const_mul, integral_const_mul]; ring
  have hintR' : Integrable (fun ω ↦ (s ε ω - r ε ω) * g (s ε ω / pt ω)) μ := by
    have heq : (fun ω ↦ (s ε ω - r ε ω) * g (s ε ω / pt ω)) =
        fun ω ↦ -((r ε ω - s ε ω) * g (s ε ω / pt ω)) := by ext ω; ring
    rw [heq]; exact hintR.neg
  rw [h1, ← integral_sub (hintL.const_mul a) (hintR'.const_mul b)]
  congr 1; ext ω; ring

private lemma deriv_balancingResidual_pointwise
    (f : ℝ → ℝ) (a b ε t η M c₁' M₁ δ_g C_g K_g C_d pω hAω BAω hBω BBω rω sω : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hc₁' : 0 < c₁') (hc₁'_le1 : c₁' ≤ 1)
    (hM₁_ge1 : 1 ≤ M₁) (hM₁_eq : M₁ = (M + 1) / c₁') (hC_g : 0 < C_g)
    (hK_g : K_g = 1100 * (|coeffA2 f| + C_g + 1) * M₁ ^ 4)
    (hC_d : C_d = 5000 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 + 1)
    (hC_d_pos : 0 < C_d) (hε1 : |ε| ≤ 1) (hε_η : |ε| ≤ η / C_d) (hpω : 0 < pω)
    (hpt_div_ge : c₁' ≤ ((1 - t) * rω + t * sω) / pω)
    (htg : ∀ z : ℝ, |z| ≤ δ_g →
      |(f (1 + z) - (1 + z) * deriv f (1 + z)) - (-2 * coeffA2 f * z)| ≤ C_g * |z| ^ 2)
    (hzr_small : |rω / ((1 - t) * rω + t * sω) - 1| ≤ δ_g)
    (hzs_small : |sω / ((1 - t) * rω + t * sω) - 1| ≤ δ_g)
    (hωA : |hAω| ≤ M * pω) (hωB : |hBω| ≤ M * pω)
    (hωBA : |BAω| ≤ M * pω) (hωBB : |BBω| ≤ M * pω)
    (hωr : |rω - (pω + ε * hAω + ε ^ 2 * BAω)| ≤ |ε| ^ 2 * pω)
    (hωs : |sω - (pω + ε * hBω + ε ^ 2 * BBω)| ≤ |ε| ^ 2 * pω) :
    |(sω - rω) * (a * (f (rω / ((1 - t) * rω + t * sω)) -
          (rω / ((1 - t) * rω + t * sω)) * deriv f (rω / ((1 - t) * rω + t * sω))) -
        b * (f (sω / ((1 - t) * rω + t * sω)) -
          (sω / ((1 - t) * rω + t * sω)) * deriv f (sω / ((1 - t) * rω + t * sω)))) -
      ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * ((hBω - hAω) / pω) ^ 2 * pω)| ≤
        η * |ε| ^ 2 * pω := by
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one hM₁_ge1
  have hM_nonneg : 0 ≤ M := by
    have : 0 ≤ M * pω := (abs_nonneg hAω).trans hωA
    exact nonneg_of_mul_nonneg_left this hpω
  have hM_le_M₁ : M + 1 ≤ M₁ := by
    rw [hM₁_eq]; exact le_div_self (by linarith) hc₁' hc₁'_le1
  set ptω := (1 - t) * rω + t * sω
  have hpt_pos : 0 < ptω := by
    have h1 : 0 < c₁' * pω := mul_pos hc₁' hpω
    have h2 : c₁' * pω ≤ ptω := (le_div_iff₀ hpω).mp hpt_div_ge
    exact h1.trans_le h2
  have hpt_ne : ptω ≠ 0 := ne_of_gt hpt_pos
  set g := fun x ↦ f x - x * deriv f x
  set uA := hAω / pω
  set uB := hBω / pω
  set bA := BAω / pω
  set bB := BBω / pω
  set Δ := (hBω - hAω) / pω
  set νt := uA + t * Δ
  set ct := bA + t * (bB - bA)
  set ρA := (rω - (pω + ε * hAω + ε ^ 2 * BAω)) / pω
  set ρB := (sω - (pω + ε * hBω + ε ^ 2 * BBω)) / pω
  set ρt := (1 - t) * ρA + t * ρB
  have huA : |uA| ≤ M := by
    dsimp only [uA]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωA
  have huB : |uB| ≤ M := by
    dsimp only [uB]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωB
  have hbA : |bA| ≤ M := by
    dsimp only [bA]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωBA
  have hbB : |bB| ≤ M := by
    dsimp only [bB]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωBB
  have hΔ : |Δ| ≤ 2 * M := by
    have hΔ_eq : Δ = uB - uA := by dsimp only [Δ, uB, uA]; ring
    rw [hΔ_eq]; exact (abs_sub _ _).trans (by linarith [huA, huB])
  have hbd : |bB - bA| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hbA, hbB])
  have hνt : |νt| ≤ 3 * M := by
    calc |uA + t * Δ| ≤ |uA| + |t * Δ| := abs_add_le _ _
      _ = |uA| + |t| * |Δ| := by rw [abs_mul]
      _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ = 3 * M := by ring
  have hct : |ct| ≤ 3 * M := by
    calc |bA + t * (bB - bA)| ≤ |bA| + |t * (bB - bA)| := abs_add_le _ _
      _ = |bA| + |t| * |bB - bA| := by rw [abs_mul]
      _ ≤ M + 1 * (2 * M) := by rw [abs_of_nonneg ht.1]; gcongr; exact ht.2
      _ = 3 * M := by ring
  have hρA : |ρA| ≤ |ε| ^ 2 := by
    dsimp only [ρA]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωr
  have hρB : |ρB| ≤ |ε| ^ 2 := by
    dsimp only [ρB]; rw [abs_div, abs_of_pos hpω, div_le_iff₀ hpω]; exact hωs
  have hρt : |ρt| ≤ |ε| ^ 2 := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    calc |(1 - t) * ρA + t * ρB| ≤ |(1 - t) * ρA| + |t * ρB| := abs_add_le _ _
      _ = (1 - t) * |ρA| + t * |ρB| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1t, abs_of_nonneg ht.1]
      _ ≤ (1 - t) * |ε| ^ 2 + t * |ε| ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hρA h1t) (mul_le_mul_of_nonneg_left hρB ht.1)
      _ = |ε| ^ 2 := by ring
  have hr_ratio : rω / pω = 1 + ε * uA + ε ^ 2 * bA + ρA := by
    dsimp only [uA, bA, ρA]; field_simp [ne_of_gt hpω]; ring
  have hs_ratio : sω / pω = 1 + ε * uB + ε ^ 2 * bB + ρB := by
    dsimp only [uB, bB, ρB]; field_simp [ne_of_gt hpω]; ring
  have hpt_ratio : ptω / pω = 1 + ε * νt + ε ^ 2 * ct + ρt := by
    have : ptω / pω = (1 - t) * (rω / pω) + t * (sω / pω) := by dsimp only [ptω]; ring
    rw [this, hr_ratio, hs_ratio]; dsimp only [νt, ct, Δ, uA, uB, ρt]; ring
  set zr := rω / ptω - 1
  set zs := sω / ptω - 1
  have hε2_1 : |ε| ^ 2 ≤ |ε| := by
    calc |ε| ^ 2 = |ε| * |ε| := sq _
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left hε1 (abs_nonneg _)
      _ = |ε| := mul_one _
  have hmid_pt : |ε * νt + ε ^ 2 * ct + ρt| ≤ (6 * M + 1) * |ε| := by
    calc _ ≤ |ε * νt + ε ^ 2 * ct| + |ρt| := abs_add_le _ _
      _ ≤ |ε| * |νt| + |ε| ^ 2 * |ct| + |ρt| := by
          have := abs_add_le (ε * νt) (ε ^ 2 * ct)
          rw [abs_mul, abs_mul, abs_pow] at this; linarith
      _ ≤ |ε| * (3 * M) + |ε| * (3 * M) + 1 * |ε| := by
          have hρ1 : |ρt| ≤ 1 * |ε| := by linarith
          gcongr
      _ = (6 * M + 1) * |ε| := by ring
  have hM1_div : (M + 1) ^ 2 / c₁' ≤ M₁ ^ 2 := by
    have hc1_sq : c₁' ^ 2 ≤ c₁' := by
      calc c₁' ^ 2 = c₁' * c₁' := sq _
        _ ≤ c₁' * 1 := mul_le_mul_of_nonneg_left hc₁'_le1 (le_of_lt hc₁')
        _ = c₁' := mul_one _
    rw [hM₁_eq, div_pow]
    exact div_le_div_of_nonneg_left (sq_nonneg (M + 1)) (sq_pos_of_pos hc₁') hc1_sq
  have hzr_lin : |zr - (-ε * t * Δ)| ≤ 15 * M₁ ^ 2 * |ε| ^ 2 := by
    have hnum : (zr - (-ε * t * Δ)) * (ptω / pω) =
        ε ^ 2 * (bA - ct) + (ρA - ρt) + ε * t * Δ * (ε * νt + ε ^ 2 * ct + ρt) := by
      have hzr_mul : zr * (ptω / pω) = rω / pω - ptω / pω := by
        dsimp only [zr]; field_simp [hpt_ne, ne_of_gt hpω]
      calc (zr - (-ε * t * Δ)) * (ptω / pω)
          = zr * (ptω / pω) + ε * t * Δ * (ptω / pω) := by ring
        _ = (rω / pω - ptω / pω) + ε * t * Δ * (ptω / pω) := by rw [hzr_mul]
        _ = _ := by rw [hr_ratio, hpt_ratio]; dsimp only [νt, ct, Δ, uA, uB]; ring
    have hb_diff : |bA - ct| ≤ 2 * M := by
      have heq : bA - ct = -t * (bB - bA) := by dsimp only [ct]; ring
      rw [heq, abs_mul, abs_neg, abs_of_nonneg ht.1]
      calc t * |bB - bA| ≤ 1 * (2 * M) :=
            mul_le_mul ht.2 hbd (abs_nonneg _) zero_le_one
        _ = 2 * M := one_mul _
    have hnum_abs : |(zr - (-ε * t * Δ)) * (ptω / pω)| ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 := by
      rw [hnum]
      have h1 : |ε ^ 2 * (bA - ct) + (ρA - ρt)| ≤ (2 * M + 2) * |ε| ^ 2 := by
        calc |ε ^ 2 * (bA - ct) + (ρA - ρt)|
            ≤ |ε ^ 2 * (bA - ct)| + |ρA - ρt| := abs_add_le _ _
          _ ≤ |ε| ^ 2 * |bA - ct| + (|ρA| + |ρt|) :=
              add_le_add (by rw [abs_mul, abs_pow]) (abs_sub _ _)
          _ ≤ |ε| ^ 2 * (2 * M) + (|ε| ^ 2 + |ε| ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hb_diff (sq_nonneg _)) (add_le_add hρA hρt)
          _ = (2 * M + 2) * |ε| ^ 2 := by ring
      have h2 : |ε * t * Δ * (ε * νt + ε ^ 2 * ct + ρt)| ≤
          2 * M * (6 * M + 1) * |ε| ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg ht.1]
        have h3 : |ε| * t * |Δ| ≤ |ε| * 1 * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) hΔ (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) zero_le_one)
        have h4 : |ε| * t * |Δ| * |ε * νt + ε ^ 2 * ct + ρt| ≤
            (|ε| * 1 * (2 * M)) * ((6 * M + 1) * |ε|) :=
          mul_le_mul h3 hmid_pt (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one)
            (mul_nonneg zero_le_two hM_nonneg))
        calc |ε| * t * |Δ| * |ε * νt + ε ^ 2 * ct + ρt|
            ≤ |ε| * 1 * (2 * M) * ((6 * M + 1) * |ε|) := h4
          _ = 2 * M * (6 * M + 1) * |ε| ^ 2 := by ring
      have hpoly : (2 * M + 2) + 2 * M * (6 * M + 1) ≤ 15 * (M + 1) ^ 2 := by
        have hdiff : 15 * (M + 1) ^ 2 - ((2 * M + 2) + 2 * M * (6 * M + 1)) =
            3 * M ^ 2 + 26 * M + 13 := by ring
        nlinarith only [sq_nonneg M, hM_nonneg, hdiff]
      calc |ε ^ 2 * (bA - ct) + (ρA - ρt) + ε * t * Δ * (ε * νt + ε ^ 2 * ct + ρt)|
          ≤ |ε ^ 2 * (bA - ct) + (ρA - ρt)| +
              |ε * t * Δ * (ε * νt + ε ^ 2 * ct + ρt)| := abs_add_le _ _
        _ ≤ (2 * M + 2) * |ε| ^ 2 + 2 * M * (6 * M + 1) * |ε| ^ 2 := add_le_add h1 h2
        _ = ((2 * M + 2) + 2 * M * (6 * M + 1)) * |ε| ^ 2 := by ring
        _ ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc₁' hpt_div_ge)] at hnum_abs
    have hdiv : |zr - (-ε * t * Δ)| * c₁' ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 :=
      (mul_le_mul_of_nonneg_left hpt_div_ge (abs_nonneg _)).trans hnum_abs
    rw [← le_div_iff₀ hc₁'] at hdiv
    calc |zr - (-ε * t * Δ)| ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 / c₁' := hdiv
      _ = 15 * ((M + 1) ^ 2 / c₁') * |ε| ^ 2 := by ring
      _ ≤ 15 * M₁ ^ 2 * |ε| ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_div (by norm_num))
            (sq_nonneg _)
  have hzs_lin : |zs - (ε * (1 - t) * Δ)| ≤ 15 * M₁ ^ 2 * |ε| ^ 2 := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t_le : 1 - t ≤ 1 := by linarith only [ht.1]
    have hnum : (zs - (ε * (1 - t) * Δ)) * (ptω / pω) =
        ε ^ 2 * (bB - ct) + (ρB - ρt) - ε * (1 - t) * Δ * (ε * νt + ε ^ 2 * ct + ρt) := by
      have hzs_mul : zs * (ptω / pω) = sω / pω - ptω / pω := by
        dsimp only [zs]; field_simp [hpt_ne, ne_of_gt hpω]
      calc (zs - (ε * (1 - t) * Δ)) * (ptω / pω)
          = zs * (ptω / pω) - ε * (1 - t) * Δ * (ptω / pω) := by ring
        _ = (sω / pω - ptω / pω) - ε * (1 - t) * Δ * (ptω / pω) := by rw [hzs_mul]
        _ = _ := by rw [hs_ratio, hpt_ratio]; dsimp only [νt, ct, Δ, uA, uB]; ring
    have hb_diff : |bB - ct| ≤ 2 * M := by
      have heq : bB - ct = (1 - t) * (bB - bA) := by dsimp only [ct]; ring
      rw [heq, abs_mul, abs_of_nonneg h1t]
      calc (1 - t) * |bB - bA| ≤ 1 * (2 * M) :=
            mul_le_mul h1t_le hbd (abs_nonneg _) zero_le_one
        _ = 2 * M := one_mul _
    have hnum_abs : |(zs - (ε * (1 - t) * Δ)) * (ptω / pω)| ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 := by
      rw [hnum]
      have h1 : |ε ^ 2 * (bB - ct) + (ρB - ρt)| ≤ (2 * M + 2) * |ε| ^ 2 := by
        calc |ε ^ 2 * (bB - ct) + (ρB - ρt)|
            ≤ |ε ^ 2 * (bB - ct)| + |ρB - ρt| := abs_add_le _ _
          _ ≤ |ε| ^ 2 * |bB - ct| + (|ρB| + |ρt|) :=
              add_le_add (by rw [abs_mul, abs_pow]) (abs_sub _ _)
          _ ≤ |ε| ^ 2 * (2 * M) + (|ε| ^ 2 + |ε| ^ 2) :=
              add_le_add (mul_le_mul_of_nonneg_left hb_diff (sq_nonneg _)) (add_le_add hρB hρt)
          _ = (2 * M + 2) * |ε| ^ 2 := by ring
      have h2 : |ε * (1 - t) * Δ * (ε * νt + ε ^ 2 * ct + ρt)| ≤
          2 * M * (6 * M + 1) * |ε| ^ 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg h1t]
        have h3 : |ε| * (1 - t) * |Δ| ≤ |ε| * 1 * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1t_le (abs_nonneg _)) hΔ (abs_nonneg _)
            (mul_nonneg (abs_nonneg _) zero_le_one)
        have h4 : |ε| * (1 - t) * |Δ| * |ε * νt + ε ^ 2 * ct + ρt| ≤
            (|ε| * 1 * (2 * M)) * ((6 * M + 1) * |ε|) :=
          mul_le_mul h3 hmid_pt (abs_nonneg _) (mul_nonneg (mul_nonneg (abs_nonneg _) zero_le_one)
            (mul_nonneg zero_le_two hM_nonneg))
        calc |ε| * (1 - t) * |Δ| * |ε * νt + ε ^ 2 * ct + ρt|
            ≤ |ε| * 1 * (2 * M) * ((6 * M + 1) * |ε|) := h4
          _ = 2 * M * (6 * M + 1) * |ε| ^ 2 := by ring
      have hpoly : (2 * M + 2) + 2 * M * (6 * M + 1) ≤ 15 * (M + 1) ^ 2 := by
        have hdiff : 15 * (M + 1) ^ 2 - ((2 * M + 2) + 2 * M * (6 * M + 1)) =
            3 * M ^ 2 + 26 * M + 13 := by ring
        nlinarith only [sq_nonneg M, hM_nonneg, hdiff]
      calc |ε ^ 2 * (bB - ct) + (ρB - ρt) - ε * (1 - t) * Δ * (ε * νt + ε ^ 2 * ct + ρt)|
          ≤ |ε ^ 2 * (bB - ct) + (ρB - ρt)| +
              |ε * (1 - t) * Δ * (ε * νt + ε ^ 2 * ct + ρt)| := abs_sub _ _
        _ ≤ (2 * M + 2) * |ε| ^ 2 + 2 * M * (6 * M + 1) * |ε| ^ 2 := add_le_add h1 h2
        _ = ((2 * M + 2) + 2 * M * (6 * M + 1)) * |ε| ^ 2 := by ring
        _ ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 := mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    rw [abs_mul, abs_of_pos (lt_of_lt_of_le hc₁' hpt_div_ge)] at hnum_abs
    have hdiv : |zs - (ε * (1 - t) * Δ)| * c₁' ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 :=
      (mul_le_mul_of_nonneg_left hpt_div_ge (abs_nonneg _)).trans hnum_abs
    rw [← le_div_iff₀ hc₁'] at hdiv
    calc |zs - (ε * (1 - t) * Δ)| ≤ 15 * (M + 1) ^ 2 * |ε| ^ 2 / c₁' := hdiv
      _ = 15 * ((M + 1) ^ 2 / c₁') * |ε| ^ 2 := by ring
      _ ≤ 15 * M₁ ^ 2 * |ε| ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM1_div (by norm_num))
            (sq_nonneg _)
  have h2M_M₁2 : 2 * M ≤ 2 * M₁ ^ 2 := by
    have h1 : M ≤ M₁ := by linarith only [hM_le_M₁]
    have h2 : M₁ ≤ M₁ ^ 2 := by
      calc M₁ = M₁ * 1 := (mul_one _).symm
        _ ≤ M₁ * M₁ := mul_le_mul_of_nonneg_left hM₁_ge1 (le_of_lt hM₁)
        _ = M₁ ^ 2 := (sq _).symm
    linarith only [h1, h2]
  have hzr_abs : |zr| ≤ 17 * M₁ ^ 2 * |ε| := by
    have hlin : |-ε * t * Δ| ≤ 2 * M * |ε| := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg ht.1]
      calc |ε| * t * |Δ| ≤ |ε| * 1 * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)) hΔ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_le_one)
        _ = 2 * M * |ε| := by ring
    have hrem : |zr - (-ε * t * Δ)| ≤ 15 * M₁ ^ 2 * |ε| :=
      hzr_lin.trans (mul_le_mul_of_nonneg_left hε2_1 (by positivity))
    calc |zr| = |(-ε * t * Δ) + (zr - (-ε * t * Δ))| := by ring_nf
      _ ≤ |-ε * t * Δ| + |zr - (-ε * t * Δ)| := abs_add_le _ _
      _ ≤ 2 * M * |ε| + 15 * M₁ ^ 2 * |ε| := add_le_add hlin hrem
      _ = (2 * M + 15 * M₁ ^ 2) * |ε| := by ring
      _ ≤ 17 * M₁ ^ 2 * |ε| :=
          mul_le_mul_of_nonneg_right (by linarith only [h2M_M₁2]) (abs_nonneg _)
  have hzs_abs : |zs| ≤ 17 * M₁ ^ 2 * |ε| := by
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have h1t_le : 1 - t ≤ 1 := by linarith only [ht.1]
    have hlin : |ε * (1 - t) * Δ| ≤ 2 * M * |ε| := by
      rw [abs_mul, abs_mul, abs_of_nonneg h1t]
      calc |ε| * (1 - t) * |Δ| ≤ |ε| * 1 * (2 * M) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1t_le (abs_nonneg _)) hΔ (abs_nonneg _)
              (mul_nonneg (abs_nonneg _) zero_le_one)
        _ = 2 * M * |ε| := by ring
    have hrem : |zs - (ε * (1 - t) * Δ)| ≤ 15 * M₁ ^ 2 * |ε| :=
      hzs_lin.trans (mul_le_mul_of_nonneg_left hε2_1 (by positivity))
    calc |zs| = |(ε * (1 - t) * Δ) + (zs - (ε * (1 - t) * Δ))| := by ring_nf
      _ ≤ |ε * (1 - t) * Δ| + |zs - (ε * (1 - t) * Δ)| := abs_add_le _ _
      _ ≤ 2 * M * |ε| + 15 * M₁ ^ 2 * |ε| := add_le_add hlin hrem
      _ = (2 * M + 15 * M₁ ^ 2) * |ε| := by ring
      _ ≤ 17 * M₁ ^ 2 * |ε| :=
          mul_le_mul_of_nonneg_right (by linarith only [h2M_M₁2]) (abs_nonneg _)
  have hgr := htg zr hzr_small
  have hgs := htg zs hzs_small
  have h1zr : 1 + zr = rω / ptω := by dsimp only [zr]; ring
  have h1zs : 1 + zs = sω / ptω := by dsimp only [zs]; ring
  rw [h1zr] at hgr
  rw [h1zs] at hgs
  have hM₁_24 : M₁ ^ 2 ≤ M₁ ^ 4 := pow_le_pow_right₀ hM₁_ge1 (by decide : 2 ≤ 4)
  have hneg2 : |-2 * coeffA2 f| = 2 * |coeffA2 f| := by rw [abs_mul]; norm_num
  have hK_poly : 289 * C_g * M₁ ^ 4 + 30 * |coeffA2 f| * M₁ ^ 2 ≤ K_g := by
    have h1 : 289 * C_g * M₁ ^ 4 ≤ 550 * (|coeffA2 f| + C_g + 1) * M₁ ^ 4 :=
      mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (coeffA2 f), hC_g])
        (pow_nonneg (le_of_lt hM₁) 4)
    have h2 : 30 * |coeffA2 f| * M₁ ^ 2 ≤ 550 * (|coeffA2 f| + C_g + 1) * M₁ ^ 4 :=
      calc 30 * |coeffA2 f| * M₁ ^ 2
          ≤ 30 * |coeffA2 f| * M₁ ^ 4 :=
            mul_le_mul_of_nonneg_left hM₁_24 (mul_nonneg (by norm_num) (abs_nonneg _))
        _ ≤ 550 * (|coeffA2 f| + C_g + 1) * M₁ ^ 4 :=
            mul_le_mul_of_nonneg_right (by linarith only [abs_nonneg (coeffA2 f), hC_g])
              (pow_nonneg (le_of_lt hM₁) 4)
    rw [hK_g]; linarith only [h1, h2]
  have hgr_lin : |g (rω / ptω) - (2 * coeffA2 f * ε * t * Δ)| ≤ K_g * |ε| ^ 2 := by
    have heq : g (rω / ptω) - (2 * coeffA2 f * ε * t * Δ) =
        (g (rω / ptω) - (-2 * coeffA2 f * zr)) +
          (-2 * coeffA2 f) * (zr - (-ε * t * Δ)) := by ring
    rw [heq]
    have ht1 : C_g * |zr| ^ 2 ≤ C_g * (17 * M₁ ^ 2 * |ε|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzr_abs 2) (le_of_lt hC_g)
    have ht2 : 2 * |coeffA2 f| * |zr - (-ε * t * Δ)| ≤
        2 * |coeffA2 f| * (15 * M₁ ^ 2 * |ε| ^ 2) :=
      mul_le_mul_of_nonneg_left hzr_lin (mul_nonneg zero_le_two (abs_nonneg _))
    calc _ ≤ |g (rω / ptω) - (-2 * coeffA2 f * zr)| +
          |(-2 * coeffA2 f) * (zr - (-ε * t * Δ))| := abs_add_le _ _
      _ ≤ C_g * |zr| ^ 2 + 2 * |coeffA2 f| * |zr - (-ε * t * Δ)| := by
          rw [abs_mul, hneg2]; exact add_le_add hgr le_rfl
      _ ≤ C_g * (17 * M₁ ^ 2 * |ε|) ^ 2 + 2 * |coeffA2 f| * (15 * M₁ ^ 2 * |ε| ^ 2) :=
          add_le_add ht1 ht2
      _ = (289 * C_g * M₁ ^ 4 + 30 * |coeffA2 f| * M₁ ^ 2) * |ε| ^ 2 := by ring
      _ ≤ K_g * |ε| ^ 2 := mul_le_mul_of_nonneg_right hK_poly (sq_nonneg _)
  have hgs_lin : |g (sω / ptω) - (-2 * coeffA2 f * ε * (1 - t) * Δ)| ≤ K_g * |ε| ^ 2 := by
    have heq : g (sω / ptω) - (-2 * coeffA2 f * ε * (1 - t) * Δ) =
        (g (sω / ptω) - (-2 * coeffA2 f * zs)) +
          (-2 * coeffA2 f) * (zs - (ε * (1 - t) * Δ)) := by ring
    rw [heq]
    have ht1 : C_g * |zs| ^ 2 ≤ C_g * (17 * M₁ ^ 2 * |ε|) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hzs_abs 2) (le_of_lt hC_g)
    have ht2 : 2 * |coeffA2 f| * |zs - (ε * (1 - t) * Δ)| ≤
        2 * |coeffA2 f| * (15 * M₁ ^ 2 * |ε| ^ 2) :=
      mul_le_mul_of_nonneg_left hzs_lin (mul_nonneg zero_le_two (abs_nonneg _))
    calc _ ≤ |g (sω / ptω) - (-2 * coeffA2 f * zs)| +
          |(-2 * coeffA2 f) * (zs - (ε * (1 - t) * Δ))| := abs_add_le _ _
      _ ≤ C_g * |zs| ^ 2 + 2 * |coeffA2 f| * |zs - (ε * (1 - t) * Δ)| := by
          rw [abs_mul, hneg2]; exact add_le_add hgs le_rfl
      _ ≤ C_g * (17 * M₁ ^ 2 * |ε|) ^ 2 + 2 * |coeffA2 f| * (15 * M₁ ^ 2 * |ε| ^ 2) :=
          add_le_add ht1 ht2
      _ = (289 * C_g * M₁ ^ 4 + 30 * |coeffA2 f| * M₁ ^ 2) * |ε| ^ 2 := by ring
      _ ≤ K_g * |ε| ^ 2 := mul_le_mul_of_nonneg_right hK_poly (sq_nonneg _)
  set comb_g := a * g (rω / ptω) - b * g (sω / ptω)
  set comb_lin := ε * (2 * coeffA2 f * (a * t + b * (1 - t)) * Δ)
  have hK_g_nn : 0 ≤ K_g := by
    rw [hK_g]
    exact mul_nonneg (mul_nonneg (by norm_num) (by linarith only [abs_nonneg (coeffA2 f), hC_g]))
      (pow_nonneg (le_of_lt hM₁) 4)
  have hcomb_diff : |comb_g - comb_lin| ≤ (|a| + |b|) * K_g * |ε| ^ 2 := by
    have heq : comb_g - comb_lin =
        a * (g (rω / ptω) - (2 * coeffA2 f * ε * t * Δ)) -
        b * (g (sω / ptω) - (-2 * coeffA2 f * ε * (1 - t) * Δ)) := by
      dsimp only [comb_g, comb_lin]; ring
    rw [heq]
    calc _ ≤ |a * (g (rω / ptω) - (2 * coeffA2 f * ε * t * Δ))| +
          |b * (g (sω / ptω) - (-2 * coeffA2 f * ε * (1 - t) * Δ))| := abs_sub _ _
      _ = |a| * |g (rω / ptω) - (2 * coeffA2 f * ε * t * Δ)| +
          |b| * |g (sω / ptω) - (-2 * coeffA2 f * ε * (1 - t) * Δ)| := by rw [abs_mul, abs_mul]
      _ ≤ |a| * (K_g * |ε| ^ 2) + |b| * (K_g * |ε| ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hgr_lin (abs_nonneg a))
            (mul_le_mul_of_nonneg_left hgs_lin (abs_nonneg b))
      _ = (|a| + |b|) * K_g * |ε| ^ 2 := by ring
  have hcomb_lin_abs : |comb_lin| ≤ 4 * (|a| + |b|) * |coeffA2 f| * M * |ε| := by
    have hab_t : |a * t + b * (1 - t)| ≤ |a| + |b| := by
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h1t_le : 1 - t ≤ 1 := by linarith only [ht.1]
      calc _ ≤ |a * t| + |b * (1 - t)| := abs_add_le _ _
        _ = |a| * t + |b| * (1 - t) := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg h1t]
        _ ≤ |a| * 1 + |b| * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg a))
              (mul_le_mul_of_nonneg_left h1t_le (abs_nonneg b))
        _ = |a| + |b| := by ring
    dsimp only [comb_lin]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hprod1 : 2 * |coeffA2 f| * |a * t + b * (1 - t)| ≤ 2 * |coeffA2 f| * (|a| + |b|) :=
      mul_le_mul_of_nonneg_left hab_t (mul_nonneg zero_le_two (abs_nonneg _))
    have hprod2 : 2 * |coeffA2 f| * |a * t + b * (1 - t)| * |Δ| ≤
        2 * |coeffA2 f| * (|a| + |b|) * (2 * M) :=
      mul_le_mul hprod1 hΔ (abs_nonneg _)
        (mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
          (add_nonneg (abs_nonneg a) (abs_nonneg b)))
    calc |ε| * (2 * |coeffA2 f| * |a * t + b * (1 - t)| * |Δ|)
        ≤ |ε| * (2 * |coeffA2 f| * (|a| + |b|) * (2 * M)) :=
          mul_le_mul_of_nonneg_left hprod2 (abs_nonneg _)
      _ = 4 * (|a| + |b|) * |coeffA2 f| * M * |ε| := by ring
  have hsr_ratio : (sω - rω) / pω = ε * Δ + (ε ^ 2 * (bB - bA) + (ρB - ρA)) := by
    have : (sω - rω) / pω = sω / pω - rω / pω := sub_div _ _ _
    rw [this, hs_ratio, hr_ratio]; dsimp only [Δ, uA, uB]; ring
  have hsr_rem : |ε ^ 2 * (bB - bA) + (ρB - ρA)| ≤ (2 * M + 2) * |ε| ^ 2 := by
    calc _ ≤ |ε ^ 2 * (bB - bA)| + |ρB - ρA| := abs_add_le _ _
      _ ≤ |ε| ^ 2 * |bB - bA| + (|ρB| + |ρA|) :=
          add_le_add (by rw [abs_mul, abs_pow]) (abs_sub _ _)
      _ ≤ |ε| ^ 2 * (2 * M) + (|ε| ^ 2 + |ε| ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left hbd (sq_nonneg _)) (add_le_add hρB hρA)
      _ = (2 * M + 2) * |ε| ^ 2 := by ring
  have hsr_abs : |(sω - rω) / pω| ≤ (4 * M + 2) * |ε| := by
    rw [hsr_ratio]
    have hrem1 : (2 * M + 2) * |ε| ^ 2 ≤ (2 * M + 2) * |ε| :=
      mul_le_mul_of_nonneg_left hε2_1 (by linarith only [hM_nonneg])
    calc _ ≤ |ε * Δ| + |ε ^ 2 * (bB - bA) + (ρB - ρA)| := abs_add_le _ _
      _ ≤ |ε| * (2 * M) + (2 * M + 2) * |ε| ^ 2 := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hΔ (abs_nonneg _)) hsr_rem
      _ ≤ |ε| * (2 * M) + (2 * M + 2) * |ε| := add_le_add le_rfl hrem1
      _ = (4 * M + 2) * |ε| := by ring
  have hCd_poly : (4 * M + 2) * (|a| + |b|) * K_g +
      4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M ≤ C_d := by
    have h4M : 4 * M + 2 ≤ 4 * M₁ := by linarith only [hM_le_M₁]
    have h2M : 2 * M + 2 ≤ 4 * M₁ := by linarith only [hM_le_M₁, hM_nonneg]
    have hM_le1 : M ≤ M₁ := by linarith only [hM_le_M₁]
    have hM1_25 : M₁ ^ 2 ≤ M₁ ^ 5 := pow_le_pow_right₀ hM₁_ge1 (by decide : 2 ≤ 5)
    have hab_nn : 0 ≤ |a| + |b| := add_nonneg (abs_nonneg a) (abs_nonneg b)
    have hab_le : |a| + |b| ≤ |a| + |b| + 1 := le_add_of_nonneg_right zero_le_one
    have hab1_nn : 0 ≤ |a| + |b| + 1 := by linarith only [hab_nn]
    have hA2_le : |coeffA2 f| ≤ |coeffA2 f| + C_g + 1 := by
      linarith only [hC_g]
    have hA2C_nn : 0 ≤ |coeffA2 f| + C_g + 1 := by linarith only [abs_nonneg (coeffA2 f), hC_g]
    have h4M1_nn : 0 ≤ 4 * M₁ := by linarith only [hM₁]
    have h4M2_nn : 0 ≤ 4 * M + 2 := by linarith only [hM_nonneg]
    have h2M2_nn : 0 ≤ 2 * M + 2 := by linarith only [hM_nonneg]
    have ht1 : (4 * M + 2) * (|a| + |b|) * K_g ≤
        4400 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 := by
      calc (4 * M + 2) * (|a| + |b|) * K_g
          ≤ (4 * M₁) * (|a| + |b| + 1) * K_g :=
            mul_le_mul_of_nonneg_right (mul_le_mul h4M hab_le hab_nn h4M1_nn) hK_g_nn
        _ = 4400 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 := by
            rw [hK_g]; ring
    have ht2 : 4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M ≤
        16 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 := by
      have h1 : 4 * (2 * M + 2) ≤ 4 * (4 * M₁) := mul_le_mul_of_nonneg_left h2M zero_le_four
      have h2 : 4 * (2 * M + 2) * (|a| + |b|) ≤ 4 * (4 * M₁) * (|a| + |b| + 1) :=
        mul_le_mul h1 hab_le hab_nn (mul_nonneg zero_le_four h4M1_nn)
      have h3 : 4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| ≤
          4 * (4 * M₁) * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) :=
        mul_le_mul h2 hA2_le (abs_nonneg _)
          (mul_nonneg (mul_nonneg zero_le_four h4M1_nn) hab1_nn)
      have h4 : 4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M ≤
          4 * (4 * M₁) * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ :=
        mul_le_mul h3 hM_le1 hM_nonneg
          (mul_nonneg (mul_nonneg (mul_nonneg zero_le_four h4M1_nn) hab1_nn) hA2C_nn)
      calc 4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M
          ≤ 4 * (4 * M₁) * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ := h4
        _ = 16 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 2 := by ring
        _ ≤ 16 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 :=
            mul_le_mul_of_nonneg_left hM1_25
              (mul_nonneg (mul_nonneg (by norm_num) hab1_nn) hA2C_nn)
    have hbase_nn : 0 ≤ (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 :=
      mul_nonneg (mul_nonneg hab1_nn hA2C_nn) (pow_nonneg (le_of_lt hM₁) 5)
    calc (4 * M + 2) * (|a| + |b|) * K_g +
          4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M
        ≤ 4400 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 +
            16 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 := add_le_add ht1 ht2
      _ = 4416 * ((|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5) := by ring
      _ ≤ 5000 * ((|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5) + 1 := by
          linarith only [hbase_nn]
      _ = C_d := by rw [hC_d]; ring
  have hratio_diff : |(sω - rω) / pω * comb_g -
      ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * Δ ^ 2)| ≤ C_d * |ε| ^ 3 := by
    have heq : (sω - rω) / pω * comb_g -
        ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * Δ ^ 2) =
        ((sω - rω) / pω) * (comb_g - comb_lin) +
        (ε ^ 2 * (bB - bA) + (ρB - ρA)) * comb_lin := by
      rw [hsr_ratio]; dsimp only [comb_lin]; ring
    rw [heq]
    have hm1 : |(sω - rω) / pω| * |comb_g - comb_lin| ≤
        ((4 * M + 2) * |ε|) * ((|a| + |b|) * K_g * |ε| ^ 2) :=
      mul_le_mul hsr_abs hcomb_diff (abs_nonneg _)
        (mul_nonneg (by linarith only [hM_nonneg]) (abs_nonneg _))
    have hm2 : |ε ^ 2 * (bB - bA) + (ρB - ρA)| * |comb_lin| ≤
        ((2 * M + 2) * |ε| ^ 2) * (4 * (|a| + |b|) * |coeffA2 f| * M * |ε|) :=
      mul_le_mul hsr_rem hcomb_lin_abs (abs_nonneg _)
        (mul_nonneg (by linarith only [hM_nonneg]) (sq_nonneg _))
    calc _ ≤ |((sω - rω) / pω) * (comb_g - comb_lin)| +
          |(ε ^ 2 * (bB - bA) + (ρB - ρA)) * comb_lin| := abs_add_le _ _
      _ = |(sω - rω) / pω| * |comb_g - comb_lin| +
          |ε ^ 2 * (bB - bA) + (ρB - ρA)| * |comb_lin| := by rw [abs_mul, abs_mul]
      _ ≤ ((4 * M + 2) * |ε|) * ((|a| + |b|) * K_g * |ε| ^ 2) +
          ((2 * M + 2) * |ε| ^ 2) * (4 * (|a| + |b|) * |coeffA2 f| * M * |ε|) :=
          add_le_add hm1 hm2
      _ = ((4 * M + 2) * (|a| + |b|) * K_g +
            4 * (2 * M + 2) * (|a| + |b|) * |coeffA2 f| * M) * |ε| ^ 3 := by ring
      _ ≤ C_d * |ε| ^ 3 := mul_le_mul_of_nonneg_right hCd_poly (pow_nonneg (abs_nonneg ε) 3)
  have hprod : (sω - rω) * comb_g -
      ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * Δ ^ 2 * pω) =
      ((sω - rω) / pω * comb_g -
        ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * Δ ^ 2)) * pω := by
    have : sω - rω = ((sω - rω) / pω) * pω := (div_mul_cancel₀ _ (ne_of_gt hpω)).symm
    conv_lhs => rw [this]
    ring
  dsimp only [g, ptω, Δ, comb_g] at hprod hratio_diff
  rw [hprod, abs_mul, abs_of_pos hpω]
  have hCd_η : C_d * |ε| ^ 3 ≤ η * |ε| ^ 2 := by
    calc C_d * |ε| ^ 3 = (C_d * |ε|) * |ε| ^ 2 := by ring
      _ ≤ (C_d * (η / C_d)) * |ε| ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε_η (le_of_lt hC_d_pos))
            (sq_nonneg _)
      _ = η * |ε| ^ 2 := by field_simp [ne_of_gt hC_d_pos]
  exact (mul_le_mul_of_nonneg_right hratio_diff (le_of_lt hpω)).trans
    (mul_le_mul_of_nonneg_right hCd_η (le_of_lt hpω))

/-- Uniform second-order expansion of the derivative
`∂_t Φ_ε(t) = ε^2 Φ_2'(t) + o(ε^2)` for `t ∈ [0, 1]`. -/
lemma deriv_balancingResidual_asymptotic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℝ → ℝ} {p hA BA hB BB : Ω → ℝ} {r s : ℝ → Ω → ℝ} (a b : ℝ)
    (hp : ProbDensity μ p) (hf : SmoothDivergenceGen f)
    (hr : LocalChartPerturbation μ p hA BA r)
    (hs : LocalChartPerturbation μ p hB BB s) :
    ∀ η > 0, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
      |balancingResidualDeriv μ f r s a b ε t -
        ε ^ 2 * quadBalancePhi2Deriv μ f p hA hB a b t| ≤ η * |ε| ^ 2 := by
  obtain ⟨⟨c₁, c₂, hc₁, hc₂, hchart_comp⟩, hchart_conv⟩ := lem_chart hp hr hs
  obtain ⟨δ_g, hδ_g, C_g, hC_g, htg⟩ := deriv_g_bound_at_one hf
  obtain ⟨δ₀, hδ₀, hf0_diff, hf1_diff, _⟩ := taylor_bounds_at_one hf
  set δ₁ := min (δ₀ / 2) (1 / 2)
  have hδ₁ : 0 < δ₁ := lt_min (half_pos hδ₀) (by norm_num)
  have hδ₁_lt : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀)
  have hsub_ioo : Icc (1 - δ₁) (1 + δ₁) ⊆ Ioo (1 - δ₀) (1 + δ₀) := by
    intro x hx; exact ⟨by linarith [hx.1, hδ₁_lt], by linarith [hx.2, hδ₁_lt]⟩
  have hf_cont : ContinuousOn f (Icc (1 - δ₁) (1 + δ₁)) :=
    (hf0_diff.mono hsub_ioo).continuousOn
  have hdf_cont : ContinuousOn (deriv f) (Icc (1 - δ₁) (1 + δ₁)) :=
    (hf1_diff.mono hsub_ioo).continuousOn
  have hp_prob := hp
  have hf_smooth := hf
  rw [localChartPerturbation_iff, pInfLittleO2_iff] at hr hs
  rw [probDensity_iff] at hp
  rw [smoothDivergenceGen_iff] at hf
  obtain ⟨hhA_b, hBA_b, _, _, hr_meas, hr_rem_b, hr_rem_o⟩ := hr
  obtain ⟨hhB_b, hBB_b, _, _, hs_meas, hs_rem_b, hs_rem_o⟩ := hs
  have hhA := hhA_b; have hBA := hBA_b; have hhB := hhB_b; have hBB := hBB_b
  rw [pInfBounded_iff] at hhA hBA hhB hBB
  set M := max (max (pInfNorm μ p hA) (pInfNorm μ p hB))
    (max (pInfNorm μ p BA) (pInfNorm μ p BB)) + 1
  have hM_hA : pInfNorm μ p hA ≤ M :=
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hM_hB : pInfNorm μ p hB ≤ M :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hM_BA : pInfNorm μ p BA ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  have hM_BB : pInfNorm μ p BB ≤ M :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one))
  set c₁' := min c₁ 1
  have hc₁' : 0 < c₁' := lt_min hc₁ zero_lt_one
  have hc₁'_le1 : c₁' ≤ 1 := min_le_right _ _
  have hc₁'_le : c₁' ≤ c₁ := min_le_left _ _
  set M₁ := (M + 1) / c₁'
  have hM₁_ge1 : 1 ≤ M₁ := by
    dsimp only [M₁]
    rw [le_div_iff₀ hc₁', one_mul]
    linarith [pInfNorm_nonneg μ p hA, le_max_left (pInfNorm μ p hA) (pInfNorm μ p hB),
      le_max_left (max (pInfNorm μ p hA) (pInfNorm μ p hB))
        (max (pInfNorm μ p BA) (pInfNorm μ p BB))]
  set δ_g' := min δ_g δ₁
  have hδ_g' : 0 < δ_g' := lt_min hδ_g hδ₁
  intro η hη
  set K_g := 1100 * (|coeffA2 f| + C_g + 1) * M₁ ^ 4
  set C_d := 5000 * (|a| + |b| + 1) * (|coeffA2 f| + C_g + 1) * M₁ ^ 5 + 1
  have hC_d : 0 < C_d := by positivity
  have hε_small : ∀ᶠ ε in 𝓝 (0 : ℝ), |ε| ≤ min 1 (η / C_d) := by
    have h := Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hη hC_d))
    filter_upwards [h] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    exact le_of_lt hε
  filter_upwards [hchart_comp, hchart_conv δ_g' hδ_g',
    hr_rem_b, hr_rem_o.bound zero_lt_one, hs_rem_b, hs_rem_o.bound zero_lt_one, hε_small] with
    ε hcomp hconv hr_b hr_o hs_b hs_o hε_le t ht
  rw [Real.norm_of_nonneg (pInfNorm_nonneg μ p _), one_mul, Real.norm_eq_abs, abs_sq] at hr_o hs_o
  have hr_o' : pInfNorm μ p (fun ω ↦ r ε ω - (p ω + ε * hA ω + ε ^ 2 * BA ω)) ≤ |ε| ^ 2 := by
    simpa [sq_abs] using hr_o
  have hs_o' : pInfNorm μ p (fun ω ↦ s ε ω - (p ω + ε * hB ω + ε ^ 2 * BB ω)) ≤ |ε| ^ 2 := by
    simpa [sq_abs] using hs_o
  have hε1 : |ε| ≤ 1 := hε_le.trans (min_le_left _ _)
  have hε_η : |ε| ≤ η / C_d := hε_le.trans (min_le_right _ _)
  set pt := segmentDensity (r ε) (s ε) t
  set g := fun x ↦ f x - x * deriv f x
  let main_integrand : Ω → ℝ := fun ω ↦
    ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)) * (contrastRatio p hA hB ω) ^ 2 * p ω)
  have hintJ := PInfBounded.integrable_contrast_sq hp_prob hhA_b hhB_b
  have hmain_int : Integrable main_integrand μ := by
    have heq : main_integrand = fun ω ↦
        (ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)))) *
          (contrastRatio p hA hB ω ^ 2 * p ω) := by
      ext ω; dsimp only [main_integrand]; ring
    rw [heq]
    exact hintJ.const_mul _
  have hmain_eq : ∫ ω, main_integrand ω ∂μ =
      ε ^ 2 * quadBalancePhi2Deriv μ f p hA hB a b t := by
    have heq : main_integrand = fun ω ↦
        (ε ^ 2 * (2 * coeffA2 f * (a * t + b * (1 - t)))) *
          (contrastRatio p hA hB ω ^ 2 * p ω) := by
      ext ω; dsimp only [main_integrand]; ring
    rw [heq, integral_const_mul, quadBalancePhi2Deriv_def, quadraticMoment_def]
    ring
  have hae_diff : ∀ᵐ ω ∂μ,
      |(s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) - main_integrand ω| ≤
        η * |ε| ^ 2 * p ω := by
    filter_upwards [hcomp, hconv, hhA_b.ae_le hp_prob, hhB_b.ae_le hp_prob,
      hBA_b.ae_le hp_prob, hBB_b.ae_le hp_prob, hr_b.ae_le hp_prob, hs_b.ae_le hp_prob] with
      ω hω_comp hω_conv hωA hωB hωBA hωBB hωr hωs
    obtain ⟨hpt_lo, _⟩ := hω_comp t ht
    obtain ⟨hzr_small', hzs_small'⟩ := hω_conv t ht
    have hpω : 0 < p ω := hp.2.1 ω
    have hpt_eq : pt ω = (1 - t) * r ε ω + t * s ε ω := segmentDensity_apply _ _ _ _
    have hpt_div_ge : c₁' ≤ ((1 - t) * r ε ω + t * s ε ω) / p ω := by
      rw [le_div_iff₀ hpω, ← hpt_eq]
      exact (mul_le_mul_of_nonneg_right hc₁'_le (le_of_lt hpω)).trans hpt_lo
    have hzr_small : |r ε ω / ((1 - t) * r ε ω + t * s ε ω) - 1| ≤ δ_g := by
      rw [← hpt_eq]; exact hzr_small'.trans (min_le_left _ _)
    have hzs_small : |s ε ω / ((1 - t) * r ε ω + t * s ε ω) - 1| ≤ δ_g := by
      rw [← hpt_eq]; exact hzs_small'.trans (min_le_left _ _)
    dsimp only [g, main_integrand]
    rw [hpt_eq, contrastRatio_apply, ratioPerturb_apply, ratioPerturb_apply]
    have hΔ_sub : hB ω / p ω - hA ω / p ω = (hB ω - hA ω) / p ω := (sub_div _ _ _).symm
    rw [hΔ_sub]
    exact deriv_balancingResidual_pointwise f a b ε t η M c₁' M₁ δ_g C_g K_g C_d
      (p ω) (hA ω) (BA ω) (hB ω) (BB ω) (r ε ω) (s ε ω)
      ht hc₁' hc₁'_le1 hM₁_ge1 rfl hC_g rfl rfl hC_d hε1 hε_η hpω
      hpt_div_ge htg hzr_small hzs_small
      (hωA.trans (by gcongr)) (hωB.trans (by gcongr))
      (hωBA.trans (by gcongr)) (hωBB.trans (by gcongr))
      (hωr.trans (mul_le_mul_of_nonneg_right hr_o' (le_of_lt hpω)))
      (hωs.trans (mul_le_mul_of_nonneg_right hs_o' (le_of_lt hpω)))
  have hdiff_int : Integrable (fun ω ↦
      (s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) - main_integrand ω) μ := by
    have hpt_m : Measurable pt := by
      have heq : pt = fun ω ↦ (1 - t) * r ε ω + t * s ε ω := by
        ext ω; dsimp only [pt]; rw [segmentDensity_apply]
      rw [heq]; exact (measurable_const.mul (hr_meas ε)).add (measurable_const.mul (hs_meas ε))
    have hf_clamp_meas :
        Measurable (fun x : ℝ ↦ f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) x)) :=
      (hf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun x ↦ Subtype.coe_prop _)).measurable
    have hdf_clamp_meas :
        Measurable (fun x : ℝ ↦ deriv f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) x)) :=
      (hdf_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun x ↦ Subtype.coe_prop _)).measurable
    have hgr_m : AEStronglyMeasurable (fun ω ↦ g (r ε ω / pt ω)) μ := by
      have hm_clamp : Measurable (fun ω ↦
          f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (r ε ω / pt ω)) -
            (r ε ω / pt ω) *
              deriv f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (r ε ω / pt ω))) :=
        (hf_clamp_meas.comp ((hr_meas ε).div hpt_m)).sub
          (((hr_meas ε).div hpt_m).mul (hdf_clamp_meas.comp ((hr_meas ε).div hpt_m)))
      refine hm_clamp.aestronglyMeasurable.congr ?_
      filter_upwards [hconv] with ω hω_conv
      obtain ⟨hzr, _⟩ := hω_conv t ht
      have hmem : r ε ω / pt ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
        have hle := hzr.trans (min_le_right _ _)
        rw [abs_le] at hle; constructor <;> linarith [hle.1, hle.2]
      dsimp only [g]
      rw [congrArg Subtype.val (projIcc_of_mem (by linarith) hmem)]
    have hgs_m : AEStronglyMeasurable (fun ω ↦ g (s ε ω / pt ω)) μ := by
      have hm_clamp : Measurable (fun ω ↦
          f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (s ε ω / pt ω)) -
            (s ε ω / pt ω) *
              deriv f ↑(projIcc (1 - δ₁) (1 + δ₁) (by linarith) (s ε ω / pt ω))) :=
        (hf_clamp_meas.comp ((hs_meas ε).div hpt_m)).sub
          (((hs_meas ε).div hpt_m).mul (hdf_clamp_meas.comp ((hs_meas ε).div hpt_m)))
      refine hm_clamp.aestronglyMeasurable.congr ?_
      filter_upwards [hconv] with ω hω_conv
      obtain ⟨_, hzs⟩ := hω_conv t ht
      have hmem : s ε ω / pt ω ∈ Icc (1 - δ₁) (1 + δ₁) := by
        have hle := hzs.trans (min_le_right _ _)
        rw [abs_le] at hle; constructor <;> linarith [hle.1, hle.2]
      dsimp only [g]
      rw [congrArg Subtype.val (projIcc_of_mem (by linarith) hmem)]
    have hm1 : AEStronglyMeasurable (fun ω ↦
        (s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω))) μ :=
      ((hs_meas ε).sub (hr_meas ε)).aestronglyMeasurable.mul
        ((hgr_m.const_mul a).sub (hgs_m.const_mul b))
    have hm2 : Measurable main_integrand := by
      dsimp only [main_integrand]
      simp only [contrastRatio_apply, ratioPerturb_apply]
      have := hhA.1; have := hhB.1; have := hp.1
      fun_prop
    refine (hp.2.2.1.const_mul (η * |ε| ^ 2)).mono' (hm1.sub hm2.aestronglyMeasurable) ?_
    filter_upwards [hae_diff] with ω hω
    rwa [Real.norm_eq_abs]
  have hder_int : Integrable (fun ω ↦
      (s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω))) μ := by
    have heq : (fun ω ↦ (s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω))) =
        fun ω ↦ main_integrand ω +
          ((s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) - main_integrand ω) := by
      ext ω; ring
    rw [heq]; exact hmain_int.add hdiff_int
  have hint_sub : balancingResidualDeriv μ f r s a b ε t - ∫ ω, main_integrand ω ∂μ =
      ∫ ω, ((s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) -
        main_integrand ω) ∂μ := by
    rw [balancingResidualDeriv]
    exact (integral_sub hder_int hmain_int).symm
  rw [← hmain_eq, hint_sub]
  calc |∫ ω, ((s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) -
        main_integrand ω) ∂μ|
      ≤ ∫ ω, |(s ε ω - r ε ω) * (a * g (r ε ω / pt ω) - b * g (s ε ω / pt ω)) -
          main_integrand ω| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, η * |ε| ^ 2 * p ω ∂μ :=
        integral_mono_ae hdiff_int.abs (hp.2.2.1.const_mul _) hae_diff
    _ = η * |ε| ^ 2 * ∫ ω, p ω ∂μ := integral_const_mul _ _
    _ = η * |ε| ^ 2 := by rw [hp.2.2.2, mul_one]


end

end Papers.arxiv_2608_01420
