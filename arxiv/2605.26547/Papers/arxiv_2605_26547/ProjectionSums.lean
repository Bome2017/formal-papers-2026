module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haishan Ye, "High-Probability Last-Iterate Guarantees for Two-Point Gaussian Zeroth-Order
Stochastic Gradient Descent", arXiv:2605.26547v2, https://arxiv.org/abs/2605.26547. Original paper
copyright (c) 2026 Haishan Ye, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2605_26547/README.md. -/

public import PaperLib.Probability.Martingale.Transform.Basic
public import Mathlib.Probability.Distributions.Beta
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic

import Papers.arxiv_2605_26547.BetaProjection
import Papers.arxiv_2605_26547.Concentration

/-!
# Conditional Projection Martingales and Projection Deficit Infrastructure

Conditional Beta-projection moment identities and shifted projection-deficit martingales with
respect to an arbitrary filtration `ℱ : Filtration ℕ mΩ` for adaptive normalized Gaussian
directional projections.

## Main declarations

* `Papers.arxiv_2605_26547.sq_inner_div_norm_sq_ae_eq_one_random`: almost-sure unit value in
  dimension `d = 1`.
* `Papers.arxiv_2605_26547.condExp_comp_sq_inner_div_norm_sq_ae_eq`,
  `Papers.arxiv_2605_26547.condExp_sub_proj_eq_zero`,
  `Papers.arxiv_2605_26547.condExp_sub_proj_sq_le`,
  `Papers.arxiv_2605_26547.condExp_abs_proj_sub_pow_le`: conditional Beta-projection moment
  identities and bounds with respect to `ℱ t`.
* `Papers.arxiv_2605_26547.shiftedFiltration`, `Papers.arxiv_2605_26547.projDeficitStep`,
  `Papers.arxiv_2605_26547.martingale_shifted_projDeficit`: adaptive projection-deficit
  martingale infrastructure.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_26547

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal InnerProductSpace

/-! ### Conditional Beta-projection moments and martingale infrastructure -/

section ConditionalProjection

private def clampUnit (x : ℝ) : ℝ :=
  max 0 (min x 1)

private lemma continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_id.min continuous_const)

private lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

private lemma clampUnit_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    clampUnit x = x := by
  dsimp [clampUnit]
  rw [min_eq_left hx.2, max_eq_right hx.1]

/-- For any unit vector `y`, `⟪z, y⟫_ℝ ^ 2 / ‖z‖ ^ 2 ∈ [0, 1]`. -/
theorem sq_inner_div_norm_sq_mem_Icc {d : ℕ} (z : EuclideanSpace ℝ (Fin d))
    {y : EuclideanSpace ℝ (Fin d)} (hy : ‖y‖ = 1) :
    ⟪z, y⟫_ℝ ^ 2 / ‖z‖ ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · have hz2 : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
    rw [div_le_one hz2]
    have hcs := abs_real_inner_le_norm z y
    rw [hy, mul_one] at hcs
    have hsq : |⟪z, y⟫_ℝ| ^ 2 ≤ ‖z‖ ^ 2 := by
      nlinarith [abs_nonneg ⟪z, y⟫_ℝ, norm_nonneg z]
    simpa [sq_abs] using hsq

private lemma measurable_sq_inner_div_norm_sq_uncurry {d : ℕ} :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.1, p.2⟫_ℝ ^ 2 / ‖p.1‖ ^ 2) :=
  (continuous_inner.measurable.pow_const 2).div (measurable_fst.norm.pow_const 2)

/-- Strong measurability of `ω ↦ ⟪u ω, a ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2` from strong measurability of
`u` and `a`. -/
theorem stronglyMeasurable_sq_inner_div_norm_sq {Ω : Type*} {m : MeasurableSpace Ω}
    {d : ℕ} {u a : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : StronglyMeasurable[m] u) (ha : StronglyMeasurable[m] a) :
    StronglyMeasurable[m] (fun ω ↦ ⟪u ω, a ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2) :=
  (measurable_sq_inner_div_norm_sq_uncurry.comp (hu.measurable.prodMk ha.measurable)
    ).stronglyMeasurable

/-- In dimension `d = 1`, `⟪u ω, a ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2 = 1` almost surely for any unit
vector process `a`. -/
theorem sq_inner_div_norm_sq_ae_eq_one_random
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : d = 1) {u a : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ProbabilityTheory.HasLaw u
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha : ∀ ω, ‖a ω‖ = 1) :
    ∀ᵐ ω ∂P, ⟪u ω, a ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2 = 1 := by
  subst hd
  filter_upwards [ae_ne_zero_of_hasLaw_stdGaussian le_rfl hu] with ω hω
  have ha_sq : a ω 0 ^ 2 = 1 := by
    have hnorm := EuclideanSpace.real_norm_sq_eq (a ω)
    rw [Fin.sum_univ_one, ha ω, one_pow] at hnorm
    exact hnorm.symm
  have hnorm_ne : ‖u ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hω)
  have hnum : ⟪u ω, a ω⟫_ℝ ^ 2 = ‖u ω‖ ^ 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_one, RCLike.inner_apply, conj_trivial,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one]
    calc (a ω 0 * u ω 0) ^ 2 = u ω 0 ^ 2 * a ω 0 ^ 2 := by ring
      _ = u ω 0 ^ 2 := by rw [ha_sq, mul_one]
  rw [hnum, div_self hnorm_ne]

private lemma measurable_clamp_proj_prod {d : ℕ} {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      clampUnit p.1.1 * g (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))) := by
  have h1 : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      clampUnit p.1.1) :=
    (continuous_clampUnit.comp (continuous_fst.comp continuous_fst)).measurable
  have hnum : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ⟪p.2, p.1.2⟫_ℝ ^ 2) :=
    ((continuous_snd.inner (continuous_snd.comp continuous_fst)).pow 2).measurable
  have hden : Measurable (fun p : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2) :=
    (continuous_snd.norm.pow 2).measurable
  exact h1.mul ((hg.comp continuous_clampUnit).measurable.comp (hnum.div hden))

/-- Conditional expectation of any continuous function of `⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2`
given `ℱ t` equals the corresponding `Beta(1 / 2, (d - 1) / 2)` integral when `d ≥ 2`. -/
theorem condExp_comp_sq_inner_div_norm_sq_ae_eq
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : ∀ t, Measurable (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {t : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha_norm : ∀ ω, ‖a ω‖ = 1)
    {g : ℝ → ℝ} (hg : Continuous g) :
    P[fun ω ↦ g (⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) | ℱ t] =ᵐ[P]
      fun _ ↦ ∫ x, g x ∂ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2) := by
  let γ := ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))
  let μβ := ProbabilityTheory.betaMeasure (1 / 2) (((d : ℝ) - 1) / 2)
  let c : ℝ := ∫ x, g x ∂μβ
  have hm_le : ℱ t ≤ mΩ := ℱ.le t
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) 1) hg.continuousOn
  let f : Ω → ℝ := fun ω ↦ g (⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2)
  have hf_sm : StronglyMeasurable f :=
    hg.comp_stronglyMeasurable (stronglyMeasurable_sq_inner_div_norm_sq
      (hu_meas t).stronglyMeasurable (ha_meas.mono hm_le))
  have hf_int : Integrable f P := by
    refine Integrable.of_bound hf_sm.aestronglyMeasurable M (ae_of_all _ fun ω ↦ ?_)
    exact hM _ (sq_inner_div_norm_sq_mem_Icc (u t ω) (ha_norm ω))
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm_le hf_int
    (fun s _ _ ↦ (integrable_const c).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable
  have hs0 : MeasurableSet s := hm_le s hs
  let ind : Ω → ℝ := s.indicator fun _ ↦ (1 : ℝ)
  have hind_m : Measurable[ℱ t] ind := by
    let _ : MeasurableSpace Ω := ℱ t
    exact measurable_const.indicator hs
  let Y : Ω → ℝ × EuclideanSpace ℝ (Fin d) := fun ω ↦ (ind ω, a ω)
  have hY_m : Measurable[ℱ t] Y := hind_m.prodMk ha_meas.measurable
  have hY_m0 : Measurable Y := hY_m.mono hm_le le_rfl
  have hindep_Yu : ProbabilityTheory.IndepFun Y (u t) P :=
    (ProbabilityTheory.IndepFun_iff_Indep Y (u t) P).mpr
      (ProbabilityTheory.indep_of_indep_of_le_left (hu_indep t) hY_m.comap_le)
  have hmap_prod : P.map (fun ω ↦ (Y ω, u t ω)) = (P.map Y).prod γ := by
    rw [hindep_Yu.map_prod_eq_prod_map_map hY_m0.aemeasurable (hu_meas t).aemeasurable,
      (hu t).map_eq]
  let Φ : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    clampUnit p.1.1 * g (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))
  have hΦ_meas : Measurable Φ := measurable_clamp_proj_prod hg
  let _ : IsProbabilityMeasure (P.map Y) :=
    ⟨by rw [Measure.map_apply hY_m0 MeasurableSet.univ]; simp⟩
  have hΦ_int : Integrable Φ ((P.map Y).prod γ) := by
    refine Integrable.of_bound hΦ_meas.aestronglyMeasurable M (ae_of_all _ fun p ↦ ?_)
    have hcl := clampUnit_mem_Icc p.1.1
    have hcl_norm : |clampUnit p.1.1| ≤ 1 := by rw [abs_of_nonneg hcl.1]; exact hcl.2
    have hg_norm : |g (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2))| ≤ M := by
      simpa only [Real.norm_eq_abs] using hM _ (clampUnit_mem_Icc _)
    rw [Real.norm_eq_abs]
    dsimp [Φ]
    rw [abs_mul]
    nlinarith [abs_nonneg (g (clampUnit (⟪p.2, p.1.2⟫_ℝ ^ 2 / ‖p.2‖ ^ 2)))]
  have hΦ_comp (ω : Ω) : Φ (Y ω, u t ω) = s.indicator f ω := by
    dsimp [Φ, Y, ind, f]
    rw [clampUnit_eq_of_mem_Icc (sq_inner_div_norm_sq_mem_Icc (u t ω) (ha_norm ω))]
    by_cases hω : ω ∈ s
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
    · simp [hω, clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
  have hf_rhs : ∫ ω in s, f ω ∂P = ∫ p, Φ p ∂((P.map Y).prod γ) := by
    rw [← integral_indicator hs0]
    simp_rw [← hΦ_comp]
    rw [← hmap_prod, integral_map (hY_m0.prodMk (hu_meas t)).aemeasurable]
    simpa [hmap_prod] using hΦ_int.aestronglyMeasurable
  have hy_norm_ae : ∀ᵐ y : ℝ × EuclideanSpace ℝ (Fin d) ∂(P.map Y), ‖y.2‖ = 1 :=
    (ae_map_iff hY_m0.aemeasurable
      (measurableSet_eq_fun measurable_snd.norm measurable_const)).mpr (ae_of_all _ ha_norm)
  have hinner_eq : (fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦
      ∫ z : EuclideanSpace ℝ (Fin d), Φ (y, z) ∂γ) =ᵐ[P.map Y]
      fun y : ℝ × EuclideanSpace ℝ (Fin d) ↦ clampUnit y.1 * c := by
    filter_upwards [hy_norm_ae] with y hy
    dsimp [Φ]
    rw [integral_const_mul]
    congr 1
    have hclamp_z (z : EuclideanSpace ℝ (Fin d)) :
        clampUnit (⟪z, y.2⟫_ℝ ^ 2 / ‖z‖ ^ 2) = ⟪z, y.2⟫_ℝ ^ 2 / ‖z‖ ^ 2 :=
      clampUnit_eq_of_mem_Icc (sq_inner_div_norm_sq_mem_Icc z hy)
    simp_rw [hclamp_z]
    have hlaw_beta : ProbabilityTheory.HasLaw
        (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, y.2⟫_ℝ ^ 2 / ‖z‖ ^ 2) μβ γ :=
      hasLaw_sq_inner_div_norm_sq_betaMeasure hd hy (ProbabilityTheory.HasLaw.id (μ := γ))
    change ∫ z : EuclideanSpace ℝ (Fin d),
      (g ∘ fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, y.2⟫_ℝ ^ 2 / ‖z‖ ^ 2) z ∂γ = c
    exact hlaw_beta.integral_comp hg.aestronglyMeasurable
  rw [hf_rhs, integral_prod Φ hΦ_int, integral_congr_ae hinner_eq, integral_mul_const]
  have hmap_fst : ∫ y : ℝ × EuclideanSpace ℝ (Fin d), clampUnit y.1 ∂(P.map Y) = P.real s := by
    change ∫ y : ℝ × EuclideanSpace ℝ (Fin d), (clampUnit ∘ Prod.fst) y ∂(P.map Y) = P.real s
    rw [integral_map hY_m0.aemeasurable
      (continuous_clampUnit.measurable.comp measurable_fst).aestronglyMeasurable]
    have hind_clamp (ω : Ω) : (clampUnit ∘ Prod.fst) (Y ω) = ind ω := by
      dsimp [Y, ind]
      by_cases hω : ω ∈ s
      · simp [hω, clampUnit_eq_of_mem_Icc ⟨zero_le_one, le_rfl⟩]
      · simp [hω, clampUnit_eq_of_mem_Icc ⟨le_rfl, zero_le_one⟩]
    simp_rw [hind_clamp]
    rw [integral_indicator hs0, setIntegral_const, smul_eq_mul, mul_one]
  rw [hmap_fst, setIntegral_const, smul_eq_mul]

private lemma integrable_proj_of_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {d : ℕ} {u a : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : Measurable u) (ha : StronglyMeasurable a) (ha_norm : ∀ ω, ‖a ω‖ = 1) :
    Integrable (fun ω ↦ ⟪u ω, a ω⟫_ℝ ^ 2 / ‖u ω‖ ^ 2) P := by
  refine Integrable.of_bound
    (stronglyMeasurable_sq_inner_div_norm_sq hu.stronglyMeasurable ha).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  have hmem := sq_inner_div_norm_sq_mem_Icc (u ω) (ha_norm ω)
  rw [Real.norm_of_nonneg hmem.1]
  exact hmem.2

/-- Conditional centering `P[1 / d - ⟪u t ·, a ·⟫ ^ 2 / ‖u t ·‖ ^ 2 | ℱ t] = 0` almost surely
when `d ≥ 2`. -/
theorem condExp_sub_proj_eq_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : ∀ t, Measurable (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {t : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha_norm : ∀ ω, ‖a ω‖ = 1) :
    P[fun ω ↦ 1 / (d : ℝ) - ⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 | ℱ t] =ᵐ[P] 0 := by
  have hm_le := ℱ.le t
  have hproj_int : Integrable (fun ω ↦ ⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) P :=
    integrable_proj_of_measurable (hu_meas t) (ha_meas.mono hm_le) ha_norm
  have hce := condExp_comp_sq_inner_div_norm_sq_ae_eq hd hu_meas hu_indep hu ha_meas ha_norm
    (g := fun x : ℝ ↦ x) continuous_id
  rw [integral_betaProjMeasure_eq hd] at hce
  have hsub := condExp_sub (integrable_const (1 / (d : ℝ))) hproj_int (ℱ t)
  filter_upwards [hsub, hce] with ω hω_sub hω_ce
  change P[(fun _ ↦ 1 / (d : ℝ)) - (fun ω' ↦ ⟪u t ω', a ω'⟫_ℝ ^ 2 / ‖u t ω'‖ ^ 2) |
    ℱ t] ω = 0
  rw [hω_sub, Pi.sub_apply, condExp_const hm_le (1 / (d : ℝ)), hω_ce, sub_self]

/-- Conditional variance bound `≤ 2 / d ^ 2` for centered normalized Gaussian projections when
`d ≥ 2`. -/
theorem condExp_sub_proj_sq_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 2 ≤ d)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : ∀ t, Measurable (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {t : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha_norm : ∀ ω, ‖a ω‖ = 1) :
    P[fun ω ↦ (1 / (d : ℝ) - ⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2) ^ 2 | ℱ t] ≤ᵐ[P]
      fun _ ↦ 2 / (d : ℝ) ^ 2 := by
  have hce := condExp_comp_sq_inner_div_norm_sq_ae_eq hd hu_meas hu_indep hu ha_meas ha_norm
    (g := fun x : ℝ ↦ (1 / (d : ℝ) - x) ^ 2) ((continuous_const.sub continuous_id).pow 2)
  have hvar := integral_sub_mean_sq_betaProjMeasure_le hd
  filter_upwards [hce] with ω hω
  exact hω.trans_le hvar

/-- Conditional Bernstein `m`-th moment bound for centered normalized Gaussian projections when
`d ≥ 2` and `m ≥ 2`. -/
theorem condExp_abs_proj_sub_pow_le
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d m : ℕ} (hd : 2 ≤ d) (hm : 2 ≤ m)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hu_meas : ∀ t, Measurable (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    {t : ℕ} {a : Ω → EuclideanSpace ℝ (Fin d)}
    (ha_meas : StronglyMeasurable[ℱ t] a) (ha_norm : ∀ ω, ‖a ω‖ = 1) :
    P[fun ω ↦ |⟪u t ω, a ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 - 1 / (d : ℝ)| ^ m | ℱ t] ≤ᵐ[P]
      fun _ ↦ (m.factorial : ℝ) / 2 * (32 / (d : ℝ) ^ 2) * (4 / (d : ℝ)) ^ (m - 2) := by
  have hce := condExp_comp_sq_inner_div_norm_sq_ae_eq hd hu_meas hu_indep hu ha_meas ha_norm
    (g := fun x : ℝ ↦ |x - 1 / (d : ℝ)| ^ m)
    (((continuous_id.sub continuous_const).abs).pow m)
  have hmom := integral_abs_sub_mean_pow_betaProjMeasure_le hd hm
  filter_upwards [hce] with ω hω
  exact hω.trans_le hmom

/-- Time-shifted filtration `(ℱ (k₀ + r))_{r ∈ ℕ}`. -/
def shiftedFiltration {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k₀ : ℕ) : Filtration ℕ mΩ where
  seq r := ℱ (k₀ + r)
  mono' _ _ hr := ℱ.mono (Nat.add_le_add_left hr k₀)
  le' r := ℱ.le (k₀ + r)

/-- Value of the time-shifted filtration `shiftedFiltration ℱ k₀` at step `r`. -/
@[simp]
theorem shiftedFiltration_apply {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (k₀ r : ℕ) :
    shiftedFiltration ℱ k₀ r = ℱ (k₀ + r) := by rfl

/-- Projection deficit step `1 / d - ⟪u t ω, a t ω⟫ ^ 2 / ‖u t ω‖ ^ 2` truncated to `t < T`. -/
def projDeficitStep {Ω : Type*} {d : ℕ} (T : ℕ)
    (u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ℝ :=
  if t < T then 1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 else 0

/-- Defining formula for `Papers.arxiv_2605_26547.projDeficitStep`. -/
theorem projDeficitStep_def {Ω : Type*} {d : ℕ} (T : ℕ)
    (u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    projDeficitStep T u a t ω =
      if t < T then 1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 else 0 := by rfl

/-- Strong measurability of `projDeficitStep T u a t` with respect to `ℱ (t + 1)`. -/
theorem stronglyMeasurable_projDeficitStep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {d T : ℕ} {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t)) (t : ℕ) :
    StronglyMeasurable[ℱ (t + 1)] (projDeficitStep T u a t) := by
  by_cases ht : t < T
  · have hfn : projDeficitStep T u a t =
        fun ω ↦ 1 / (d : ℝ) - ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 := by
      ext ω; simp [projDeficitStep, ht]
    rw [hfn]
    exact stronglyMeasurable_const.sub (stronglyMeasurable_sq_inner_div_norm_sq
      (hu_adp t) ((ha_meas t ht).mono (ℱ.mono (Nat.le_succ t))))
  · have hfn : projDeficitStep T u a t = fun _ ↦ (0 : ℝ) := by ext ω; simp [projDeficitStep, ht]
    rw [hfn]; exact stronglyMeasurable_const

/-- Uniform bound `|projDeficitStep T u a t ω| ≤ 1` for `d ≥ 1` and unit vectors `a`. -/
theorem abs_projDeficitStep_le_one {Ω : Type*} {d T : ℕ} (hd : 1 ≤ d)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1) (t : ℕ) (ω : Ω) :
    |projDeficitStep T u a t ω| ≤ 1 := by
  dsimp [projDeficitStep]
  split_ifs with ht
  · have hmem := sq_inner_div_norm_sq_mem_Icc (u t ω) (ha_norm t ht ω)
    have h1d0 : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
    have h1d1 : 1 / (d : ℝ) ≤ 1 := div_le_one_of_le₀ (Nat.one_le_cast.mpr hd) (by positivity)
    exact abs_le.mpr ⟨by linarith [hmem.2], by linarith [hmem.1]⟩
  · simp

/-- Upper bound `projDeficitStep T u a t ω ≤ 1 / d`. -/
theorem projDeficitStep_le_inv_dim {Ω : Type*} {d T : ℕ}
    (u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    projDeficitStep T u a t ω ≤ 1 / (d : ℝ) := by
  dsimp [projDeficitStep]
  split_ifs with ht
  · linarith [show 0 ≤ ⟪u t ω, a t ω⟫_ℝ ^ 2 / ‖u t ω‖ ^ 2 by positivity]
  · positivity

/-- Shifted partial-sum martingale properties for `projDeficitStep` when `d ≥ 2`. -/
theorem martingale_shifted_projDeficit
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {d T : ℕ} (hd : 2 ≤ d)
    {u a : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu_meas : ∀ t, Measurable (u t))
    (hu_adp : ∀ t, StronglyMeasurable[ℱ (t + 1)] (u t))
    (hu_indep : ∀ t, ProbabilityTheory.Indep (ℱ t) (MeasurableSpace.comap (u t) inferInstance) P)
    (hu : ∀ t, ProbabilityTheory.HasLaw (u t)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (ha_meas : ∀ t < T, StronglyMeasurable[ℱ t] (a t))
    (ha_norm : ∀ t < T, ∀ ω, ‖a t ω‖ = 1) (k₀ : ℕ) :
    let 𝒢 := shiftedFiltration ℱ k₀
    let M : ℕ → Ω → ℝ := fun r ω ↦ ∑ s ∈ Finset.range r, projDeficitStep T u a (k₀ + s) ω
    Martingale M 𝒢 P ∧
      (∀ r, MemLp (M r) 2 P) ∧
      (M 0 = fun _ ↦ 0) ∧
      (∀ r ω, M (r + 1) ω - M r ω ≤ 1 / (d : ℝ)) ∧
      (∀ r, MeasureTheory.predictableQuadVariation M 𝒢 P r ≤ᵐ[P]
        fun _ ↦ (r : ℝ) * (2 / (d : ℝ) ^ 2)) := by
  let 𝒢 := shiftedFiltration ℱ k₀
  let Z := projDeficitStep T u a
  let M : ℕ → Ω → ℝ := fun r ω ↦ ∑ s ∈ Finset.range r, Z (k₀ + s) ω
  have hZ_sm (s : ℕ) : StronglyMeasurable[𝒢 (s + 1)] (Z (k₀ + s)) := by
    change StronglyMeasurable[ℱ (k₀ + (s + 1))] (Z (k₀ + s))
    rw [← Nat.add_assoc]
    exact stronglyMeasurable_projDeficitStep hu_adp ha_meas (k₀ + s)
  have hZ_L2 (s : ℕ) : MemLp (Z (k₀ + s)) 2 P := by
    refine MemLp.of_bound ((hZ_sm s).mono (𝒢.le (s + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_projDeficitStep_le_one (by omega) ha_norm (k₀ + s) ω
  have hM_adp : StronglyAdapted 𝒢 M := fun r ↦ by
    have hfn : M r = ∑ s ∈ Finset.range r, Z (k₀ + s) := by ext ω; simp [M]
    rw [hfn]
    refine Finset.stronglyMeasurable_sum _ fun s hs ↦ ?_
    exact (hZ_sm s).mono (𝒢.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
  have hM_L2 (r : ℕ) : MemLp (M r) 2 P := by
    refine MemLp.of_bound ((hM_adp r).mono (𝒢.le r)).aestronglyMeasurable (r : ℝ)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc |∑ s ∈ Finset.range r, Z (k₀ + s) ω|
        ≤ ∑ s ∈ Finset.range r, |Z (k₀ + s) ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range r, (1 : ℝ) :=
          Finset.sum_le_sum fun s _ ↦ abs_projDeficitStep_le_one (by omega) ha_norm (k₀ + s) ω
      _ = (r : ℝ) := by simp
  have hZ_ce (s : ℕ) : P[Z (k₀ + s) | 𝒢 s] =ᵐ[P] 0 := by
    change P[Z (k₀ + s) | ℱ (k₀ + s)] =ᵐ[P] 0
    by_cases hs : k₀ + s < T
    · have hfn : Z (k₀ + s) =
          fun ω ↦ 1 / (d : ℝ) - ⟪u (k₀ + s) ω, a (k₀ + s) ω⟫_ℝ ^ 2 / ‖u (k₀ + s) ω‖ ^ 2 := by
        ext ω; simp [Z, projDeficitStep, hs]
      rw [hfn]
      exact condExp_sub_proj_eq_zero hd hu_meas hu_indep hu (ha_meas (k₀ + s) hs)
        (ha_norm (k₀ + s) hs)
    · have hfn : Z (k₀ + s) = 0 := by ext ω; simp [Z, projDeficitStep, hs]
      rw [hfn, condExp_zero]
  have hM_mg : Martingale M 𝒢 P := by
    refine martingale_nat hM_adp (fun r ↦ (hM_L2 r).integrable one_le_two) fun r ↦ ?_
    have hsucc : M (r + 1) = M r + Z (k₀ + r) := by
      ext ω; simp [M, Finset.sum_range_succ]
    rw [hsucc]
    have hadd := condExp_add ((hM_L2 r).integrable one_le_two) ((hZ_L2 r).integrable one_le_two)
      (𝒢 r)
    have hself := condExp_of_stronglyMeasurable (𝒢.le r) (hM_adp r)
      ((hM_L2 r).integrable one_le_two)
    filter_upwards [hadd, hZ_ce r] with ω hω_add hω_z
    rw [hω_add, Pi.add_apply, hself, hω_z, Pi.zero_apply, add_zero]
  have hM_inc (r : ℕ) (ω : Ω) : M (r + 1) ω - M r ω ≤ 1 / (d : ℝ) := by
    simp only [M, Finset.sum_range_succ, add_sub_cancel_left]
    exact projDeficitStep_le_inv_dim u a (k₀ + r) ω
  have hZ_sq_ce (s : ℕ) :
      P[fun ω ↦ ‖M (s + 1) ω - M s ω‖ ^ 2 | 𝒢 s] ≤ᵐ[P] fun _ ↦ 2 / (d : ℝ) ^ 2 := by
    have hdiff : (fun ω ↦ ‖M (s + 1) ω - M s ω‖ ^ 2) = fun ω ↦ Z (k₀ + s) ω ^ 2 := by
      ext ω
      simp only [M, Finset.sum_range_succ, add_sub_cancel_left, Real.norm_eq_abs, sq_abs]
    rw [hdiff]
    change P[fun ω ↦ Z (k₀ + s) ω ^ 2 | ℱ (k₀ + s)] ≤ᵐ[P] fun _ ↦ 2 / (d : ℝ) ^ 2
    by_cases hs : k₀ + s < T
    · have hfn : (fun ω ↦ Z (k₀ + s) ω ^ 2) =
          fun ω ↦ (1 / (d : ℝ) - ⟪u (k₀ + s) ω, a (k₀ + s) ω⟫_ℝ ^ 2 / ‖u (k₀ + s) ω‖ ^ 2) ^ 2 := by
        ext ω; simp [Z, projDeficitStep, hs]
      rw [hfn]
      exact condExp_sub_proj_sq_le hd hu_meas hu_indep hu (ha_meas (k₀ + s) hs)
        (ha_norm (k₀ + s) hs)
    · have hfn : (fun ω ↦ Z (k₀ + s) ω ^ 2) = 0 := by ext ω; simp [Z, projDeficitStep, hs]
      rw [hfn, condExp_zero]
      exact ae_of_all _ fun _ ↦ by positivity
  refine ⟨hM_mg, hM_L2, by ext _ω; simp, hM_inc, fun r ↦ ?_⟩
  have hall : ∀ᵐ ω ∂P, ∀ s ∈ Finset.range r,
      P[fun ω' ↦ ‖M (s + 1) ω' - M s ω'‖ ^ 2 | 𝒢 s] ω ≤ 2 / (d : ℝ) ^ 2 :=
    (Finset.eventually_all (I := Finset.range r)).mpr fun s _ ↦ hZ_sq_ce s
  filter_upwards [hall] with ω hω
  rw [MeasureTheory.predictableQuadVariation_def]
  calc ∑ s ∈ Finset.range r, P[fun ω' ↦ ‖M (s + 1) ω' - M s ω'‖ ^ 2 | 𝒢 s] ω
      ≤ ∑ _ ∈ Finset.range r, (2 / (d : ℝ) ^ 2) := Finset.sum_le_sum hω
    _ = (r : ℝ) * (2 / (d : ℝ) ^ 2) := by simp

end ConditionalProjection

end Papers.arxiv_2605_26547

end
