module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong

import PaperLib.Analysis.Convex.ConjugateSmoothness
import TauCeti.MeasureTheory.OptimalTransport.Brenier
import TauCeti.MeasureTheory.OptimalTransport.Gluing
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Structural Results and Stability Sandwich for Valid Transport Map Estimation

Formalization of the structural results in Sections 2.2 and 3.1–3.2 of Balakrishnan
(arXiv:2606.30574v1):
- Lemma 1 (`lem:ot-stability`): quantitative `L²(μ)` stability of quadratic optimal transport maps
  when the target Brenier potential is `α`-strongly convex and `β`-smooth
  (`integral_norm_sub_sq_le_of_strongConvexOn_hasLipschitzGrad`,
  `lot_le_of_strongConvexOn_hasLipschitzGrad`).
- Lemma 2 (`lem:main`): valid-projection lower bound `W_p^p(T_hat_# μ, ν) ≤ L_{valid,p}(T_hat)`
  and exact equality whenever an optimal Monge map exists from `T_hat_# μ` to `ν`
  (`wassersteinEDist_rpow_le_lvalidp`, `lvalidp_eq_wassersteinEDist_rpow_of_otMap`, and `p = 2`
  specializations `wassersteinEDist_sq_le_lvalid`, `lvalid_eq_wassersteinEDist_sq_of_otMap`).
- Lemma 3 (`lem:wasserstein-lower-bound-valid map`): minimax lower bound
  `M_{W_2}(𝔑) ≤ M_valid(𝔑)` (`wtwominimaxrisk_le_validminimaxrisk`).
- Proposition 1 (`prop:stability-sandwich`): stability sandwich
  `M_{W_2}(𝔑) ≤ M_valid(𝔑) ≤ M_OT(𝔑) ≤ C_stab * M_{W_2}(𝔑)`
  (`otminimaxrisk_le_mul_wtwominimaxrisk`, `stability_sandwich`,
  `stability_sandwich_of_exists_otMap`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_30574

section OTStability

section BregmanHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma sub_fenchel_pointwise_le_of_strongConvexOn {α : ℝ} {φ₀ : E → ℝ} {T₀ : E → E}
    (hα : 0 < α) (hconv : StrongConvexOn univ α φ₀)
    (hgrad : ∀ x : E, HasFDerivAt φ₀ (innerSL ℝ (T₀ x)) x) (x z u : E) :
    ⟪u, z⟫ - φ₀ u ≤ ⟪x, z⟫ - φ₀ x + (1 / (2 * α)) * ‖T₀ x - z‖ ^ 2 := by
  have hsc := hconv.add_inner_add_half_le_of_hasFDerivAt (hgrad x) u
  have hsq : 0 ≤ (α / 2) * ‖(u - x) - α⁻¹ • (z - T₀ x)‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα.le),
    mul_pow] at hsq
  have hαne : α ≠ 0 := hα.ne'
  have hcomp :
      (α / 2) * (‖u - x‖ ^ 2 - 2 * (α⁻¹ * ⟪u - x, z - T₀ x⟫) + (α⁻¹) ^ 2 * ‖z - T₀ x‖ ^ 2) =
        (α / 2) * ‖u - x‖ ^ 2 - ⟪u - x, z - T₀ x⟫ + (1 / (2 * α)) * ‖z - T₀ x‖ ^ 2 := by
    field_simp [hαne]
  rw [hcomp] at hsq
  have hinner : ⟪u, z⟫ - ⟪x, z⟫ = ⟪u - x, z - T₀ x⟫ + ⟪T₀ x, u - x⟫ := by
    simp only [inner_sub_left, inner_sub_right]
    rw [real_inner_comm (T₀ x) u, real_inner_comm (T₀ x) x]
    ring
  rw [norm_sub_rev (T₀ x) z]
  linarith

private lemma fenchelConjugate_coe_ne_top_of_strongConvexOn {α : ℝ} {φ₀ : E → ℝ} {T₀ : E → E}
    (hα : 0 < α) (hconv : StrongConvexOn univ α φ₀)
    (hgrad : ∀ x : E, HasFDerivAt φ₀ (innerSL ℝ (T₀ x)) x) (z : E) :
    fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z ≠ ⊤ := by
  have hbound : ∀ u : E,
      (innerₗ E u z : EReal) - (φ₀ u : EReal) ≤
        ((⟪(0 : E), z⟫ - φ₀ 0 + (1 / (2 * α)) * ‖T₀ 0 - z‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    have hineq := sub_fenchel_pointwise_le_of_strongConvexOn hα hconv hgrad 0 z u
    simpa [innerₗ_apply_apply, EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hineq
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (fenchelConjugate_le (innerₗ E) hbound)

private lemma bregman_le_of_strongConvexOn {α : ℝ} {φ₀ : E → ℝ} {T₀ : E → E}
    (hα : 0 < α) (hconv : StrongConvexOn univ α φ₀)
    (hgrad : ∀ x : E, HasFDerivAt φ₀ (innerSL ℝ (T₀ x)) x) (x z : E) :
    φ₀ x + (fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z).toReal - ⟪x, z⟫ ≤
      (1 / (2 * α)) * ‖T₀ x - z‖ ^ 2 := by
  have hbound : ∀ u : E,
      (innerₗ E u z : EReal) - (φ₀ u : EReal) ≤
        ((⟪x, z⟫ - φ₀ x + (1 / (2 * α)) * ‖T₀ x - z‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    have hineq := sub_fenchel_pointwise_le_of_strongConvexOn hα hconv hgrad x z u
    simpa [innerₗ_apply_apply, EReal.coe_sub] using EReal.coe_le_coe_iff.mpr hineq
  have hle := fenchelConjugate_le (innerₗ E) hbound
  have hne_top := fenchelConjugate_coe_ne_top_of_strongConvexOn hα hconv hgrad z
  have hne_bot := fenchelConjugate_coe_ne_bot φ₀ z
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  linarith

private lemma div_norm_sq_le_bregman_of_hasLipschitzGrad {β : ℝ} {φ₀ : E → ℝ} {T₀ : E → E}
    (hβ : 0 < β) (hconv : ConvexOn ℝ univ φ₀) (hsmooth : HasLipschitzGrad β φ₀ T₀)
    (hnt : ∀ z : E, fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z ≠ ⊤) (x z : E) :
    (1 / (2 * β)) * ‖T₀ x - z‖ ^ 2 ≤
      φ₀ x + (fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z).toReal - ⟪x, z⟫ := by
  have h1 := toReal_fenchelConjugate_grad_add_inner_add_sq_le hβ hconv hsmooth x (hnt z)
  have h2 := toReal_fenchelConjugate_coe_grad hconv (hsmooth.hasFDerivAt x)
  rw [h2, inner_sub_right, norm_sub_rev z (T₀ x)] at h1
  linarith

private lemma integrable_inner_of_memLp {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → E} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫) m := by
  have hf2 : Integrable (fun ω ↦ ‖f ω‖ ^ 2) m := by
    simpa using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hg2 : Integrable (fun ω ↦ ‖g ω‖ ^ 2) m := by
    simpa using hg.integrable_norm_rpow (by norm_num) (by norm_num)
  refine Integrable.mono' (hf2.add hg2)
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable) ?_
  filter_upwards with ω
  rw [Real.norm_eq_abs]
  have h1 : |⟪f ω, g ω⟫| ≤ ‖f ω‖ * ‖g ω‖ := abs_real_inner_le_norm (f ω) (g ω)
  have h2 : 2 * (‖f ω‖ * ‖g ω‖) ≤ ‖f ω‖ ^ 2 + ‖g ω‖ ^ 2 := by
    rw [← mul_assoc]
    exact two_mul_le_add_sq ‖f ω‖ ‖g ω‖
  have h3 : 0 ≤ ‖f ω‖ * ‖g ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  dsimp
  linarith

end BregmanHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_norm_sq_of_hasFiniteMoment {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : HasFiniteMoment 2 μ) : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := by
  have h := hμ.memLp_id.integrable_norm_rpow (by norm_num) (by norm_num)
  simpa using h

private lemma integrable_norm_of_hasFiniteMoment {μ : Measure E} [IsFiniteMeasure μ]
    (hμ : HasFiniteMoment 2 μ) : Integrable (fun x : E ↦ ‖x‖) μ :=
  (hμ.memLp_id.integrable one_le_two).norm

/-- **Lemma 1 (`lem:ot-stability`, real-valued form)**: if `φ₀` is `α`-strongly convex and
`β`-smooth with gradient `T₀` pushing `μ` onto `ν`, and `T_hat` is a quadratic OT map from `μ`
to `ν_hat`, then `∫ ‖T_hat x - T₀ x‖^2 dμ ≤ (β / α) * W_2^2(ν_hat, ν)`. -/
theorem integral_norm_sub_sq_le_of_strongConvexOn_hasLipschitzGrad {α β : ℝ}
    {μ ν ν_hat : Measure E} [IsProbabilityMeasure μ]
    (hα : 0 < α) (hαβ : α ≤ β)
    (hμ2 : HasFiniteMoment 2 μ) (hνhat2 : HasFiniteMoment 2 ν_hat)
    {φ₀ : E → ℝ} {T₀ T_hat : E → E}
    (hconv : StrongConvexOn univ α φ₀) (hsmooth : HasLipschitzGrad β φ₀ T₀)
    (hT₀ : IsValidTransportMap μ ν T₀) (hT_hat : IsQuadraticOTMap μ ν_hat T_hat) :
    ∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ ≤ (β / α) * (wassersteinEDist 2 ν_hat ν).toReal ^ 2 := by
  have hβ : 0 < β := hα.trans_le hαβ
  have hconv0 : ConvexOn ℝ univ φ₀ :=
    hconv.convexOn (fun r ↦ mul_nonneg (div_nonneg hα.le zero_le_two) (sq_nonneg r))
  obtain ⟨hT₀_meas, hT₀_eq⟩ := isValidTransportMap_iff.mp hT₀
  obtain ⟨hThat_meas, hThat_opt⟩ := isQuadraticOTMap_iff.mp hT_hat
  have hThat_eq : μ.map T_hat = ν_hat := hThat_opt.map_eq
  have : IsProbabilityMeasure ν :=
    hT₀_eq ▸ (Measure.isProbabilityMeasure_map_iff hT₀_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν_hat :=
    hThat_eq ▸ (Measure.isProbabilityMeasure_map_iff hThat_meas.aemeasurable).mpr inferInstance
  have hν2 : HasFiniteMoment 2 ν := by
    have hlip : LipschitzWith (Real.toNNReal β) T₀ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal β hsmooth.nonneg] using hsmooth.lipschitz x y
    rw [← hT₀_eq]
    exact hμ2.map (fun _ ↦ measurable_edist_right) hT₀_meas hlip
  let φ₀Star : E → ℝ := fun z ↦ (fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z).toReal
  have hnt : ∀ z : E, fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z ≠ ⊤ :=
    fenchelConjugate_coe_ne_top_of_strongConvexOn hα hconv hsmooth.hasFDerivAt
  have hdom : {z : E | fenchelConjugate (innerₗ E) (fun u ↦ (φ₀ u : EReal)) z ≠ ⊤} = univ :=
    eq_univ_of_forall hnt
  have hφ₀_cont : Continuous φ₀ := hsmooth.continuous
  have hφ₀Star_cont : Continuous φ₀Star :=
    continuous_toReal_fenchelConjugate_of_effectiveDomain_eq_univ hdom
  have hμ_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ := integrable_norm_sq_of_hasFiniteMoment hμ2
  have hμ_norm : Integrable (fun x : E ↦ ‖x‖) μ := integrable_norm_of_hasFiniteMoment hμ2
  have hνhat_sq : Integrable (fun y : E ↦ ‖y‖ ^ 2) ν_hat :=
    integrable_norm_sq_of_hasFiniteMoment hνhat2
  have hφ₀_int : Integrable φ₀ μ := by
    refine Integrable.mono'
      (((integrable_const |φ₀ 0|).add (hμ_norm.const_mul ‖T₀ 0‖)).add
        (hμ_sq.const_mul (β / 2)))
      hφ₀_cont.aestronglyMeasurable ?_
    filter_upwards with x
    have habs := hsmooth.abs_sub_sub_inner_le 0 x
    simp only [sub_zero] at habs
    rw [Real.norm_eq_abs]
    have hle := (abs_le.mp habs).2
    have hge := (abs_le.mp habs).1
    have hinner : |⟪T₀ 0, x⟫| ≤ ‖T₀ 0‖ * ‖x‖ := abs_real_inner_le_norm (T₀ 0) x
    have habs_x : |φ₀ x| ≤ |φ₀ 0| + ‖T₀ 0‖ * ‖x‖ + (β / 2) * ‖x‖ ^ 2 := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;>
        linarith [le_abs_self (φ₀ 0), neg_le_abs (φ₀ 0), le_abs_self ⟪T₀ 0, x⟫,
          neg_le_abs ⟪T₀ 0, x⟫]
    dsimp
    exact habs_x
  have hφ₀Star_int_νhat : Integrable φ₀Star ν_hat := by
    let C : ℝ := |φ₀ 0| + (1 / α) * ‖T₀ 0‖ ^ 2
    refine Integrable.mono' ((integrable_const C).add (hνhat_sq.const_mul (1 / α)))
      hφ₀Star_cont.aestronglyMeasurable ?_
    filter_upwards with z
    have hup := bregman_le_of_strongConvexOn hα hconv hsmooth.hasFDerivAt 0 z
    have hfy := inner_le_add_toReal_fenchelConjugate (hnt z) 0
    simp only [inner_zero_left, sub_zero] at hup hfy
    have htri : ‖T₀ 0 - z‖ ^ 2 ≤ 2 * ‖T₀ 0‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      have h1 : ‖T₀ 0 - z‖ ≤ ‖T₀ 0‖ + ‖z‖ := norm_sub_le (T₀ 0) z
      have h2 : (‖T₀ 0‖ + ‖z‖) ^ 2 ≤ 2 * ‖T₀ 0‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
        nlinarith [sq_nonneg (‖T₀ 0‖ - ‖z‖)]
      have h3 : ‖T₀ 0 - z‖ ^ 2 ≤ (‖T₀ 0‖ + ‖z‖) ^ 2 := by
        nlinarith [norm_nonneg (T₀ 0 - z), norm_nonneg (T₀ 0), norm_nonneg z]
      linarith
    have hup' : φ₀Star z ≤ C + (1 / α) * ‖z‖ ^ 2 := by
      have hmul : (1 / (2 * α)) * ‖T₀ 0 - z‖ ^ 2 ≤
          (1 / α) * ‖T₀ 0‖ ^ 2 + (1 / α) * ‖z‖ ^ 2 := by
        have := mul_le_mul_of_nonneg_left htri (by positivity : 0 ≤ 1 / (2 * α))
        have hαne : α ≠ 0 := hα.ne'
        calc (1 / (2 * α)) * ‖T₀ 0 - z‖ ^ 2
            ≤ (1 / (2 * α)) * (2 * ‖T₀ 0‖ ^ 2 + 2 * ‖z‖ ^ 2) := this
          _ = (1 / α) * ‖T₀ 0‖ ^ 2 + (1 / α) * ‖z‖ ^ 2 := by field_simp [hαne]
      dsimp [C, φ₀Star] at hup ⊢
      linarith [le_abs_self (φ₀ 0), neg_le_abs (φ₀ 0)]
    have hlow' : -(C + (1 / α) * ‖z‖ ^ 2) ≤ φ₀Star z := by
      have hC_nn : 0 ≤ (1 / α) * ‖T₀ 0‖ ^ 2 + (1 / α) * ‖z‖ ^ 2 := by positivity
      dsimp [C, φ₀Star] at hfy ⊢
      linarith [neg_le_abs (φ₀ 0), le_abs_self (φ₀ 0)]
    rw [Real.norm_eq_abs]
    dsimp
    exact abs_le.mpr ⟨hlow', hup'⟩
  -- Optimal coupling `γ` of `(ν_hat, ν)`
  obtain ⟨γ, hγ, hγ_opt⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 2) (by norm_num) (by norm_num) ν_hat ν ⟨ν_hat.prod ν, isCoupling_prod ν_hat ν⟩
  have : IsFiniteMeasure γ := hγ.isFiniteMeasure
  -- Glue `graphPlan T₀ μ` with `γ.map Prod.swap`
  have hglue_cond : (graphPlan T₀ μ).snd = (γ.map Prod.swap).fst := by
    rw [snd_graphPlan hT₀_meas.aemeasurable, hT₀_eq, hγ.swap.fst_eq]
  have : IsFiniteMeasure (γ.map Prod.swap) := hγ.swap.isFiniteMeasure
  obtain ⟨ζ, hζ₁, hζ₂⟩ :=
    MeasureTheory.Measure.exists_glue_of_standardBorel_right (π := graphPlan T₀ μ)
      (σ := γ.map Prod.swap) hglue_cond
  let πXY : Measure (E × E) := ζ.map (Prod.map id Prod.snd)
  have hπXY : IsCoupling πXY μ ν_hat := by
    refine ⟨?_, ?_⟩
    · rw [Measure.fst_map_prodMap_id_snd hζ₁, fst_graphPlan hT₀_meas.aemeasurable]
    · rw [Measure.snd_map_prodMap_id_snd hζ₂, hγ.swap.snd_eq]
  have : IsProbabilityMeasure πXY := hπXY.isProbabilityMeasure
  have : IsProbabilityMeasure ζ := by
    constructor
    have h1 := congr_arg (fun m : Measure (E × E) ↦ m univ) hζ₁
    rw [Measure.map_apply (measurable_id.prodMap measurable_fst) MeasurableSet.univ,
      Set.preimage_univ] at h1
    simpa [measure_univ] using h1
  -- Pushforward & integrability facts along `T_hat`, `πXY`, and `ζ`
  have hφ₀Star_That_int : Integrable (fun x ↦ φ₀Star (T_hat x)) μ := by
    change Integrable (φ₀Star ∘ T_hat) μ
    rw [← integrable_map_measure hφ₀Star_cont.aestronglyMeasurable hThat_meas.aemeasurable,
      hThat_eq]
    exact hφ₀Star_int_νhat
  have hφ₀Star_That_eq : ∫ x, φ₀Star (T_hat x) ∂μ = ∫ y, φ₀Star y ∂ν_hat := by
    rw [← hThat_eq, integral_map hThat_meas.aemeasurable hφ₀Star_cont.aestronglyMeasurable]
  have hThat_memLp : MemLp T_hat 2 μ :=
    memLp_of_hasFiniteMoment_map hThat_meas.aemeasurable (hThat_eq ▸ hνhat2)
  have hT₀_memLp : MemLp T₀ 2 μ :=
    memLp_of_hasFiniteMoment_map hT₀_meas.aemeasurable (hT₀_eq ▸ hν2)
  have hThat_sq_int : Integrable (fun x ↦ ‖T_hat x‖ ^ 2) μ := by
    simpa using hThat_memLp.integrable_norm_rpow (by norm_num) (by norm_num)
  have hThat_sq_eq : ∫ x, ‖T_hat x‖ ^ 2 ∂μ = ∫ y, ‖y‖ ^ 2 ∂ν_hat := by
    rw [← hThat_eq, integral_map hThat_meas.aemeasurable
      (by fun_prop : Continuous fun y : E ↦ ‖y‖ ^ 2).aestronglyMeasurable]
  have hinner_That_int : Integrable (fun x ↦ ⟪x, T_hat x⟫) μ :=
    integrable_inner_of_memLp hμ2.memLp_id hThat_memLp
  have hπXY_fst_sq_int : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2) πXY :=
    hπXY.integrable_comp_fst hμ_sq
  have hπXY_snd_sq_int : Integrable (fun z : E × E ↦ ‖z.2‖ ^ 2) πXY :=
    hπXY.integrable_comp_snd hνhat_sq
  have hπXY_fst_memLp : MemLp (fun z : E × E ↦ z.1) 2 πXY :=
    hμ2.memLp_id.comp_measurePreserving hπXY.measurePreserving_fst
  have hπXY_snd_memLp : MemLp (fun z : E × E ↦ z.2) 2 πXY :=
    hνhat2.memLp_id.comp_measurePreserving hπXY.measurePreserving_snd
  have hinner_πXY_int : Integrable (fun z : E × E ↦ ⟪z.1, z.2⟫) πXY :=
    integrable_inner_of_memLp hπXY_fst_memLp hπXY_snd_memLp
  -- Optimality of `T_hat` implies `∫ ⟪z.1, z.2⟫ dπXY ≤ ∫ ⟪x, T_hat x⟫ dμ`
  have hinner_opt : ∫ z : E × E, ⟪z.1, z.2⟫ ∂πXY ≤ ∫ x, ⟪x, T_hat x⟫ ∂μ := by
    have hcost_That :
        ∫⁻ x, edist x (T_hat x) ^ (2 : ℝ) ∂μ ≤ ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂πXY := by
      have h1 : transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ T_hat =
          transportCost (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν_hat :=
        hThat_opt.transportMapCost_eq
      have h2 := transportCost_le_lintegral hπXY (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ))
      simpa [transportMapCost_def] using h1.trans_le h2
    have h_int_πXY_sub : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) πXY :=
      integrable_norm_sub_sq_of_hasFiniteMoment
        (hπXY.fst_eq.symm ▸ hμ2) (hπXY.snd_eq.symm ▸ hνhat2)
    have hl1 : ∫⁻ x, edist x (T_hat x) ^ (2 : ℝ) ∂μ =
        ENNReal.ofReal (∫ x, ‖x - T_hat x‖ ^ 2 ∂μ) := by
      have hgp_int : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) (graphPlan T_hat μ) :=
        integrable_norm_sub_sq_of_hasFiniteMoment
          ((fst_graphPlan hThat_meas.aemeasurable).symm ▸ hμ2)
          ((snd_graphPlan hThat_meas.aemeasurable ▸ hThat_eq).symm ▸ hνhat2)
      rw [← lintegral_graphPlan hThat_meas.aemeasurable
        (measurable_edist.pow_const 2).aemeasurable]
      have hpow : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
          fun z : E × E ↦ edist z.1 z.2 ^ 2 := by
        ext z; exact ENNReal.rpow_two _
      rw [hpow, lintegral_edist_sq_eq_ofReal_integral hgp_int,
        integral_graphPlan hThat_meas.aemeasurable hgp_int.aestronglyMeasurable]
    have hl2 : ∫⁻ z : E × E, edist z.1 z.2 ^ (2 : ℝ) ∂πXY =
        ENNReal.ofReal (∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂πXY) := by
      have hpow : (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) =
          fun z : E × E ↦ edist z.1 z.2 ^ 2 := by
        ext z; exact ENNReal.rpow_two _
      rw [hpow, lintegral_edist_sq_eq_ofReal_integral h_int_πXY_sub]
    rw [hl1, hl2, ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)] at hcost_That
    have hexp_That : ∫ x, ‖x - T_hat x‖ ^ 2 ∂μ =
        ∫ x, ‖x‖ ^ 2 ∂μ - 2 * ∫ x, ⟪x, T_hat x⟫ ∂μ + ∫ x, ‖T_hat x‖ ^ 2 ∂μ := by
      have hfun : (fun x ↦ ‖x - T_hat x‖ ^ 2) =
          fun x ↦ ‖x‖ ^ 2 - 2 * ⟪x, T_hat x⟫ + ‖T_hat x‖ ^ 2 := by
        ext x; rw [norm_sub_sq_real]
      have hadd := integral_add (hμ_sq.sub (hinner_That_int.const_mul 2)) hThat_sq_int
      have hsub := integral_sub hμ_sq (hinner_That_int.const_mul 2)
      rw [hfun]
      dsimp at hadd hsub
      rw [hadd, hsub, integral_const_mul]
    have hexp_πXY : ∫ z : E × E, ‖z.1 - z.2‖ ^ 2 ∂πXY =
        ∫ x, ‖x‖ ^ 2 ∂μ - 2 * ∫ z : E × E, ⟪z.1, z.2⟫ ∂πXY + ∫ x, ‖T_hat x‖ ^ 2 ∂μ := by
      have hfun : (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2) =
          fun z ↦ ‖z.1‖ ^ 2 - 2 * ⟪z.1, z.2⟫ + ‖z.2‖ ^ 2 := by
        ext z; rw [norm_sub_sq_real]
      have hadd := integral_add (hπXY_fst_sq_int.sub (hinner_πXY_int.const_mul 2)) hπXY_snd_sq_int
      have hsub := integral_sub hπXY_fst_sq_int (hinner_πXY_int.const_mul 2)
      rw [hfun]
      dsimp at hadd hsub
      rw [hadd, hsub, integral_const_mul,
        hπXY.integral_comp_fst
          (by fun_prop : Continuous fun x : E ↦ ‖x‖ ^ 2).aestronglyMeasurable,
        hπXY.integral_comp_snd
          (by fun_prop : Continuous fun y : E ↦ ‖y‖ ^ 2).aestronglyMeasurable,
        hThat_sq_eq]
    linarith
  -- Relate integrals on `ζ` to `μ`, `ν_hat`, `πXY`, and `γ`
  have hmp_πXY : MeasurePreserving (Prod.map id Prod.snd) ζ πXY :=
    ⟨measurable_id.prodMap measurable_snd, rfl⟩
  have hmp_fst : MeasurePreserving (fun w : E × E × E ↦ w.1) ζ μ := by
    have hcomp : (fun w : E × E × E ↦ w.1) = Prod.fst ∘ Prod.map id Prod.snd := rfl
    rw [hcomp]
    exact hπXY.measurePreserving_fst.comp hmp_πXY
  have hmp_snd_snd : MeasurePreserving (fun w : E × E × E ↦ w.2.2) ζ ν_hat := by
    have hcomp : (fun w : E × E × E ↦ w.2.2) = Prod.snd ∘ Prod.map id Prod.snd := rfl
    rw [hcomp]
    exact hπXY.measurePreserving_snd.comp hmp_πXY
  have hmp_γ : MeasurePreserving (fun w : E × E × E ↦ (w.2.2, w.2.1)) ζ γ := by
    have hmeas : Measurable (fun w : E × E × E ↦ (w.2.2, w.2.1)) :=
      measurable_snd.snd.prodMk measurable_snd.fst
    refine ⟨hmeas, ?_⟩
    have hcomp : (fun w : E × E × E ↦ (w.2.2, w.2.1)) = Prod.swap ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_swap measurable_snd]
    change Measure.map Prod.swap ζ.snd = γ
    rw [hζ₂, Measure.map_map measurable_swap measurable_swap]
    simp
  have hζ_φ₀_int : Integrable (fun w : E × E × E ↦ φ₀ w.1) ζ :=
    hmp_fst.integrable_comp_of_integrable hφ₀_int
  have hζ_φ₀Star_int : Integrable (fun w : E × E × E ↦ φ₀Star w.2.2) ζ :=
    hmp_snd_snd.integrable_comp_of_integrable hφ₀Star_int_νhat
  have hζ_inner_int : Integrable (fun w : E × E × E ↦ ⟪w.1, w.2.2⟫) ζ :=
    hmp_πXY.integrable_comp_of_integrable hinner_πXY_int
  have hγ_sub_int : Integrable (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) γ :=
    integrable_norm_sub_sq_of_hasFiniteMoment
      (hγ.fst_eq.symm ▸ hνhat2) (hγ.snd_eq.symm ▸ hν2)
  have hζ_zy_int : Integrable (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) ζ := by
    have hfun : (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) =
        fun w ↦ ‖(fun p : E × E ↦ p.1 - p.2) (w.2.2, w.2.1)‖ ^ 2 := by
      ext w; simp [norm_sub_rev]
    rw [hfun]
    exact hmp_γ.integrable_comp_of_integrable hγ_sub_int
  have hae_ζ : ∀ᵐ w : E × E × E ∂ζ, w.2.1 = T₀ w.1 := by
    have hae_gp : ∀ᵐ p : E × E ∂graphPlan T₀ μ, p.2 = T₀ p.1 :=
      ae_snd_eq_graphPlan hT₀_meas.aemeasurable
    have h := ae_of_ae_map (measurable_id.prodMap measurable_fst).aemeasurable
      (hζ₁.symm ▸ hae_gp)
    simpa using h
  have hζ_T₀y_eq : (fun w : E × E × E ↦ ‖T₀ w.1 - w.2.2‖ ^ 2) =ᵐ[ζ]
      fun w ↦ ‖w.2.1 - w.2.2‖ ^ 2 := by
    filter_upwards [hae_ζ] with w hw
    rw [hw]
  have hζ_T₀y_int : Integrable (fun w : E × E × E ↦ ‖T₀ w.1 - w.2.2‖ ^ 2) ζ :=
    hζ_zy_int.congr hζ_T₀y_eq.symm
  -- Combine lower Bregman bound on `μ`, optimality of `T_hat`, and upper Bregman bound on `ζ`
  have hdiff_int : Integrable (fun x ↦ ‖T_hat x - T₀ x‖ ^ 2) μ := by
    have hsub : MemLp (fun x ↦ T_hat x - T₀ x) 2 μ := hThat_memLp.sub hT₀_memLp
    simpa using hsub.integrable_norm_rpow (by norm_num) (by norm_num)
  have hLHS : (1 / (2 * β)) * ∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ ≤
      ∫ x, φ₀ x ∂μ + ∫ y, φ₀Star y ∂ν_hat - ∫ x, ⟪x, T_hat x⟫ ∂μ := by
    rw [← integral_const_mul]
    have hmono : ∫ x, (1 / (2 * β)) * ‖T_hat x - T₀ x‖ ^ 2 ∂μ ≤
        ∫ x, (φ₀ x + φ₀Star (T_hat x) - ⟪x, T_hat x⟫) ∂μ := by
      refine integral_mono (hdiff_int.const_mul _)
        ((hφ₀_int.add hφ₀Star_That_int).sub hinner_That_int) fun x ↦ ?_
      rw [norm_sub_rev (T_hat x) (T₀ x)]
      exact div_norm_sq_le_bregman_of_hasLipschitzGrad hβ hconv0 hsmooth hnt x (T_hat x)
    have hrhs : ∫ x, (φ₀ x + φ₀Star (T_hat x) - ⟪x, T_hat x⟫) ∂μ =
        ∫ x, φ₀ x ∂μ + ∫ y, φ₀Star y ∂ν_hat - ∫ x, ⟪x, T_hat x⟫ ∂μ := by
      have hsub := integral_sub (hφ₀_int.add hφ₀Star_That_int) hinner_That_int
      have hadd := integral_add hφ₀_int hφ₀Star_That_int
      dsimp at hsub hadd
      rw [hsub, hadd, hφ₀Star_That_eq]
    linarith
  have hRHS : ∫ x, φ₀ x ∂μ + ∫ y, φ₀Star y ∂ν_hat - ∫ z : E × E, ⟪z.1, z.2⟫ ∂πXY ≤
      (1 / (2 * α)) * (wassersteinEDist 2 ν_hat ν).toReal ^ 2 := by
    have hζ_lhs : ∫ x, φ₀ x ∂μ + ∫ y, φ₀Star y ∂ν_hat - ∫ z : E × E, ⟪z.1, z.2⟫ ∂πXY =
        ∫ w : E × E × E, (φ₀ w.1 + φ₀Star w.2.2 - ⟪w.1, w.2.2⟫) ∂ζ := by
      have hsub := integral_sub (hζ_φ₀_int.add hζ_φ₀Star_int) hζ_inner_int
      have hadd := integral_add hζ_φ₀_int hζ_φ₀Star_int
      dsimp at hsub hadd
      have h1 : ∫ w : E × E × E, φ₀ w.1 ∂ζ = ∫ x, φ₀ x ∂μ := by
        rw [← hmp_fst.map_eq, integral_map hmp_fst.measurable.aemeasurable
          hφ₀_cont.aestronglyMeasurable]
      have h2 : ∫ w : E × E × E, φ₀Star w.2.2 ∂ζ = ∫ y, φ₀Star y ∂ν_hat := by
        rw [← hmp_snd_snd.map_eq, integral_map hmp_snd_snd.measurable.aemeasurable
          hφ₀Star_cont.aestronglyMeasurable]
      have h3 : ∫ w : E × E × E, ⟪w.1, w.2.2⟫ ∂ζ = ∫ z : E × E, ⟪z.1, z.2⟫ ∂πXY := by
        have hfun : (fun w : E × E × E ↦ ⟪w.1, w.2.2⟫) =
            fun w ↦ (fun z : E × E ↦ ⟪z.1, z.2⟫) (Prod.map id Prod.snd w) := rfl
        rw [hfun, ← hmp_πXY.map_eq, integral_map hmp_πXY.measurable.aemeasurable
          (continuous_fst.inner continuous_snd).aestronglyMeasurable]
      rw [hsub, hadd, h1, h2, h3]
    have hmono : ∫ w : E × E × E, (φ₀ w.1 + φ₀Star w.2.2 - ⟪w.1, w.2.2⟫) ∂ζ ≤
        ∫ w : E × E × E, (1 / (2 * α)) * ‖T₀ w.1 - w.2.2‖ ^ 2 ∂ζ :=
      integral_mono ((hζ_φ₀_int.add hζ_φ₀Star_int).sub hζ_inner_int) (hζ_T₀y_int.const_mul _)
        fun w ↦ bregman_le_of_strongConvexOn hα hconv hsmooth.hasFDerivAt w.1 w.2.2
    have hcongr : ∫ w : E × E × E, (1 / (2 * α)) * ‖T₀ w.1 - w.2.2‖ ^ 2 ∂ζ =
        (1 / (2 * α)) * ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ := by
      rw [integral_const_mul, integral_congr_ae hζ_T₀y_eq]
      congr 1
      have hfun : (fun w : E × E × E ↦ ‖w.2.1 - w.2.2‖ ^ 2) =
          fun w ↦ (fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2) (w.2.2, w.2.1) := by
        ext w; simp [norm_sub_rev]
      rw [hfun, ← hmp_γ.map_eq, integral_map hmp_γ.measurable.aemeasurable
        (by fun_prop : Continuous fun p : E × E ↦ ‖p.1 - p.2‖ ^ 2).aestronglyMeasurable]
    have hW2 : ∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ = (wassersteinEDist 2 ν_hat ν).toReal ^ 2 := by
      have he1 : ∫⁻ p : E × E, edist p.1 p.2 ^ (2 : ℝ) ∂γ =
          wassersteinEDist 2 ν_hat ν ^ (2 : ℝ) := by
        have h2 : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
        rw [← h2, ← hγ_opt, eLpNorm_rpow_eq_lintegral (p := 2) (by norm_num) (by norm_num)
          measurable_edist.aemeasurable]
      have he2 : ∫⁻ p : E × E, edist p.1 p.2 ^ (2 : ℝ) ∂γ =
          ENNReal.ofReal (∫ p : E × E, ‖p.1 - p.2‖ ^ 2 ∂γ) := by
        have hpow : (fun p : E × E ↦ edist p.1 p.2 ^ (2 : ℝ)) =
            fun p : E × E ↦ edist p.1 p.2 ^ 2 := by
          ext p; exact ENNReal.rpow_two _
        rw [hpow, lintegral_edist_sq_eq_ofReal_integral hγ_sub_int]
      have hne_top : wassersteinEDist 2 ν_hat ν ≠ ⊤ :=
        (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hνhat2).mp
          hν2
      have htoReal := congr_arg ENNReal.toReal (he2.symm.trans he1)
      rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        ENNReal.toReal_pow] at htoReal
      exact htoReal
    rw [hW2] at hcongr
    linarith
  have hmid : (1 / (2 * β)) * ∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ ≤
      (1 / (2 * α)) * (wassersteinEDist 2 ν_hat ν).toReal ^ 2 := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2 * β)
  have hβne : β ≠ 0 := hβ.ne'
  have hαne : α ≠ 0 := hα.ne'
  calc ∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ
      = (2 * β) * ((1 / (2 * β)) * ∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ) := by field_simp [hβne]
    _ ≤ (2 * β) * ((1 / (2 * α)) * (wassersteinEDist 2 ν_hat ν).toReal ^ 2) := hmul
    _ = (β / α) * (wassersteinEDist 2 ν_hat ν).toReal ^ 2 := by field_simp [hαne]

/-- **Lemma 1 (`lem:ot-stability`, `ℝ≥0∞` / `lot` form)**: if `φ₀` is `α`-strongly convex and
`β`-smooth with gradient `T₀` pushing `μ` onto `ν`, and `T_hat` is a quadratic OT map from `μ`
to `ν_hat`, then `lot μ T₀ T_hat ≤ ENNReal.ofReal (β / α) * wassersteinEDist 2 ν_hat ν ^ (2 : ℝ)`.
-/
theorem lot_le_of_strongConvexOn_hasLipschitzGrad {α β : ℝ}
    {μ ν ν_hat : Measure E} [IsProbabilityMeasure μ]
    (hα : 0 < α) (hαβ : α ≤ β)
    (hμ2 : HasFiniteMoment 2 μ) (hνhat2 : HasFiniteMoment 2 ν_hat)
    {φ₀ : E → ℝ} {T₀ T_hat : E → E}
    (hconv : StrongConvexOn univ α φ₀) (hsmooth : HasLipschitzGrad β φ₀ T₀)
    (hT₀ : IsValidTransportMap μ ν T₀) (hT_hat : IsQuadraticOTMap μ ν_hat T_hat) :
    lot μ T₀ T_hat ≤ ENNReal.ofReal (β / α) * wassersteinEDist 2 ν_hat ν ^ (2 : ℝ) := by
  obtain ⟨hT₀_meas, hT₀_eq⟩ := isValidTransportMap_iff.mp hT₀
  obtain ⟨hThat_meas, hThat_opt⟩ := isQuadraticOTMap_iff.mp hT_hat
  have hThat_eq : μ.map T_hat = ν_hat := hThat_opt.map_eq
  have : IsProbabilityMeasure ν :=
    hT₀_eq ▸ (Measure.isProbabilityMeasure_map_iff hT₀_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν_hat :=
    hThat_eq ▸ (Measure.isProbabilityMeasure_map_iff hThat_meas.aemeasurable).mpr inferInstance
  have hν2 : HasFiniteMoment 2 ν := by
    have hlip : LipschitzWith (Real.toNNReal β) T₀ :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal β hsmooth.nonneg] using hsmooth.lipschitz x y
    rw [← hT₀_eq]
    exact hμ2.map (fun _ ↦ measurable_edist_right) hT₀_meas hlip
  have hThat_memLp : MemLp T_hat 2 μ :=
    memLp_of_hasFiniteMoment_map hThat_meas.aemeasurable (hThat_eq ▸ hνhat2)
  have hT₀_memLp : MemLp T₀ 2 μ :=
    memLp_of_hasFiniteMoment_map hT₀_meas.aemeasurable (hT₀_eq ▸ hν2)
  have hdiff_int : Integrable (fun x ↦ ‖T_hat x - T₀ x‖ ^ 2) μ := by
    have hsub : MemLp (fun x ↦ T_hat x - T₀ x) 2 μ := hThat_memLp.sub hT₀_memLp
    simpa using hsub.integrable_norm_rpow (by norm_num) (by norm_num)
  have hlot_eq : lot μ T₀ T_hat = ENNReal.ofReal (∫ x, ‖T_hat x - T₀ x‖ ^ 2 ∂μ) := by
    rw [lot_def, ofReal_integral_eq_lintegral_ofReal hdiff_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [eDist_eq_eNorm_sub, ENNReal.rpow_two, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hreal := integral_norm_sub_sq_le_of_strongConvexOn_hasLipschitzGrad hα hαβ hμ2 hνhat2
    hconv hsmooth hT₀ hT_hat
  have hne_top : wassersteinEDist 2 ν_hat ν ≠ ⊤ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hνhat2).mp hν2
  have hofReal := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (div_nonneg (hα.le.trans hαβ) hα.le),
    ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne_top,
    ← ENNReal.rpow_two] at hofReal
  exact hlot_eq.symm ▸ hofReal

end OTStability

section ProjectionRisk

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **Lemma 2 (`lem:main`, inequality)**: for any `1 ≤ p < ∞` and any measurable map
`T_hat : E → E`, `W_p^p(T_hat_# μ, ν) ≤ L_{valid,p}(T_hat)`. -/
theorem wassersteinEDist_rpow_le_lvalidp {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) {T_hat : E → E} (hT_hat : Measurable T_hat) :
    wassersteinEDist p (μ.map T_hat) ν ^ p.toReal ≤ lvalidp p.toReal μ ν T_hat := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  refine le_lvalidp fun T hT ↦ ?_
  obtain ⟨hT_meas, hT_eq⟩ := isValidTransportMap_iff.mp hT
  let π : Measure (E × E) := μ.map (fun x ↦ (T_hat x, T x))
  have hπ : IsCoupling π (μ.map T_hat) ν :=
    isCoupling_map_prodMk_of_aemeasurable hT_hat.aemeasurable hT_meas.aemeasurable rfl hT_eq
  have hle := wassersteinEDist_rpow_le_lintegral measurable_edist hp0 hp_top hπ
  have hmap : ∫⁻ z : E × E, edist z.1 z.2 ^ p.toReal ∂π =
      ∫⁻ x, edist (T_hat x) (T x) ^ p.toReal ∂μ :=
    lintegral_map (measurable_edist.pow_const p.toReal) (hT_hat.prodMk hT_meas)
  exact hle.trans_eq hmap

/-- **Lemma 2 (`lem:main`, equality)**: if there exists a measurable Kantorovich optimal transport
map `S` for `edist(·, ·)^p` from `T_hat_# μ` to `ν`, then
`L_{valid,p}(T_hat) = W_p^p(T_hat_# μ, ν)`. -/
theorem lvalidp_eq_wassersteinEDist_rpow_of_otMap {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (μ ν : Measure E) {T_hat S : E → E} (hT_hat : Measurable T_hat) (hS_meas : Measurable S)
    (hS : IsKantorovichOptimalTransportMap (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal)
      (μ.map T_hat) ν S) :
    lvalidp p.toReal μ ν T_hat = wassersteinEDist p (μ.map T_hat) ν ^ p.toReal := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  refine le_antisymm ?_ (wassersteinEDist_rpow_le_lvalidp hp hp_top μ ν hT_hat)
  have hTStar : IsValidTransportMap μ ν (S ∘ T_hat) := by
    rw [isValidTransportMap_iff]
    refine ⟨hS_meas.comp hT_hat, ?_⟩
    rw [← Measure.map_map hS_meas hT_hat]
    exact hS.map_eq
  have hle := lvalidp_le_lintegral (p := p.toReal) (T_hat := T_hat) hTStar
  have hm_fun : Measurable (fun z : E ↦ edist z (S z) ^ p.toReal) :=
    (measurable_edist.comp (measurable_id.prodMk hS_meas)).pow_const p.toReal
  have hmap : ∫⁻ x, edist (T_hat x) ((S ∘ T_hat) x) ^ p.toReal ∂μ =
      ∫⁻ z, edist z (S z) ^ p.toReal ∂(μ.map T_hat) :=
    (lintegral_map hm_fun hT_hat).symm
  have hc_eq : transportMapCost (fun z : E × E ↦ edist z.1 z.2 ^ p.toReal) (μ.map T_hat) S =
      ∫⁻ z, edist z (S z) ^ p.toReal ∂(μ.map T_hat) :=
    transportMapCost_def
  rw [hmap, ← hc_eq, hS.transportMapCost_eq,
    ← wassersteinEDist_rpow_eq_transportCost measurable_edist hp0 hp_top] at hle
  exact hle

/-- **Lemma 2 (`lem:main`, `p = 2` inequality)**: for any measurable map `T_hat : E → E`,
`W_2^2(T_hat_# μ, ν) ≤ lvalid μ ν T_hat`. -/
theorem wassersteinEDist_sq_le_lvalid (μ ν : Measure E) {T_hat : E → E}
    (hT_hat : Measurable T_hat) :
    wassersteinEDist 2 (μ.map T_hat) ν ^ (2 : ℝ) ≤ lvalid μ ν T_hat := by
  simpa [lvalid_def] using
    wassersteinEDist_rpow_le_lvalidp (p := 2) one_le_two (by norm_num) μ ν hT_hat

/-- **Lemma 2 (`lem:main`, `p = 2` equality)**: if there exists a quadratic OT map `S` from
`T_hat_# μ` to `ν`, then `lvalid μ ν T_hat = W_2^2(T_hat_# μ, ν)`. -/
theorem lvalid_eq_wassersteinEDist_sq_of_otMap (μ ν : Measure E) {T_hat S : E → E}
    (hT_hat : Measurable T_hat) (hS : IsQuadraticOTMap (μ.map T_hat) ν S) :
    lvalid μ ν T_hat = wassersteinEDist 2 (μ.map T_hat) ν ^ (2 : ℝ) := by
  obtain ⟨hS_meas, hS_ot⟩ := isQuadraticOTMap_iff.mp hS
  simpa [lvalid_def] using
    lvalidp_eq_wassersteinEDist_rpow_of_otMap (p := 2) one_le_two (by norm_num) μ ν hT_hat
      hS_meas (by simpa using hS_ot)

end ProjectionRisk

section MinimaxLowerBound

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
  [OpensMeasurableSpace E] [SecondCountableTopology E]

/-- **Lemma 3 (`lem:wasserstein-lower-bound-valid map`)**: for any sample size `n`, known
source probability measure `μ`, and target class `𝔑`,
`wtwominimaxrisk n 𝔑 ≤ validminimaxrisk n μ 𝔑`. -/
theorem wtwominimaxrisk_le_validminimaxrisk (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) :
    wtwominimaxrisk n 𝔑 ≤ validminimaxrisk n μ 𝔑 := by
  refine le_validminimaxrisk fun T_hat hT ↦ ?_
  have hν_meas := measurable_inducedDistEstimator μ hT
  refine (wtwominimaxrisk_le n 𝔑 hν_meas).trans (iSup₂_mono fun ν _ ↦ ?_)
  rw [rvalid_def]
  refine lintegral_mono fun y ↦ ?_
  have hTy : Measurable (T_hat y) := hT.comp (measurable_const.prodMk measurable_id)
  exact wassersteinEDist_sq_le_lvalid μ ν hTy

end MinimaxLowerBound

section StabilitySandwich

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Upper bound `M_OT(𝔑) ≤ C_stab * M_{W_2}(𝔑)` under an abstract stability assumption. -/
theorem otminimaxrisk_le_mul_wtwominimaxrisk (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) (C_stab : ℝ)
    (hstab : ∀ (ν_hat : (Fin n → E) → ProbabilityMeasure E), Measurable ν_hat →
      ∃ T_hat : (Fin n → E) → E → E, Measurable (Function.uncurry T_hat) ∧
        ∀ ν ∈ 𝔑, ∀ y : Fin n → E,
          otLoss μ ν (T_hat y) ≤
            ENNReal.ofReal C_stab * wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ)) :
    otminimaxrisk n μ 𝔑 ≤ ENNReal.ofReal C_stab * wtwominimaxrisk n 𝔑 := by
  set c : ℝ≥0∞ := ENNReal.ofReal C_stab
  have hc_top : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hbound : ∀ (ν_hat : (Fin n → E) → ProbabilityMeasure E), Measurable ν_hat →
      otminimaxrisk n μ 𝔑 ≤
        c * ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
          ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) := by
    intro ν_hat hν_hat
    obtain ⟨T_hat, hT_meas, hT_stab⟩ := hstab ν_hat hν_hat
    refine (otminimaxrisk_le n μ 𝔑 hT_meas).trans (iSup₂_le fun ν hν ↦ ?_)
    have hrisk : otRisk n μ ν T_hat ≤
        c * ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) := by
      rw [otRisk_def, ← lintegral_const_mul' c _ hc_top]
      exact lintegral_mono fun y ↦ hT_stab ν hν y
    have hsup :
        ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) ≤
          ⨆ (ν : Measure E) (_ : ν ∈ 𝔑),
            ∫⁻ y, wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ) ∂(iidSampleMeasure n ν) :=
      le_iSup_of_le ν (le_iSup_of_le hν le_rfl)
    exact hrisk.trans (mul_le_mul_of_nonneg_left hsup zero_le)
  rcases eq_or_ne c 0 with hc0 | hc0
  · let ν₀ : (Fin n → E) → ProbabilityMeasure E := fun _ ↦ ⟨μ, inferInstance⟩
    have h0 := hbound ν₀ measurable_const
    rw [hc0, zero_mul] at h0 ⊢
    exact h0
  · have hinv : c⁻¹ * otminimaxrisk n μ 𝔑 ≤ wtwominimaxrisk n 𝔑 := by
      refine le_wtwominimaxrisk fun ν_hat hν_hat ↦ ?_
      have h1 := mul_le_mul_of_nonneg_left (a := c⁻¹) (hbound ν_hat hν_hat) zero_le
      rwa [← mul_assoc, ENNReal.inv_mul_cancel hc0 hc_top, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left (a := c) hinv zero_le
    rwa [← mul_assoc, ENNReal.mul_inv_cancel hc0 hc_top, one_mul] at h2

/-- **Proposition 1 (`prop:stability-sandwich`)**: stability inequality
`otLoss μ ν (T_hat y) ≤ ENNReal.ofReal C_stab * W_2^2(ν_hat y, ν)` sandwiches the three
minimax risks: `M_{W_2}(𝔑) ≤ M_valid(𝔑) ≤ M_OT(𝔑) ≤ C_stab * M_{W_2}(𝔑)`. -/
theorem stability_sandwich [OpensMeasurableSpace E] [SecondCountableTopology E]
    (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) (C_stab : ℝ)
    (hstab : ∀ (ν_hat : (Fin n → E) → ProbabilityMeasure E), Measurable ν_hat →
      ∃ T_hat : (Fin n → E) → E → E, Measurable (Function.uncurry T_hat) ∧
        ∀ ν ∈ 𝔑, ∀ y : Fin n → E,
          otLoss μ ν (T_hat y) ≤
            ENNReal.ofReal C_stab * wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ)) :
    wtwominimaxrisk n 𝔑 ≤ validminimaxrisk n μ 𝔑 ∧
      validminimaxrisk n μ 𝔑 ≤ otminimaxrisk n μ 𝔑 ∧
        otminimaxrisk n μ 𝔑 ≤ ENNReal.ofReal C_stab * wtwominimaxrisk n 𝔑 :=
  ⟨wtwominimaxrisk_le_validminimaxrisk n μ 𝔑,
    validminimaxrisk_le_otminimaxrisk n μ 𝔑,
    otminimaxrisk_le_mul_wtwominimaxrisk n μ 𝔑 C_stab hstab⟩

/-- **Proposition 1 (`prop:stability-sandwich`, target-map form)**: when a quadratic OT map
exists from `μ` to every `ν ∈ 𝔑` and stability holds against `lot μ T_ν`, the three minimax
risks satisfy the stability sandwich. -/
theorem stability_sandwich_of_exists_otMap [OpensMeasurableSpace E] [SecondCountableTopology E]
    (n : ℕ) (μ : Measure E) [IsProbabilityMeasure μ]
    (𝔑 : Set (Measure E)) (C_stab : ℝ)
    (hOT : ∀ ν ∈ 𝔑, ∃ T_ν : E → E, IsQuadraticOTMap μ ν T_ν)
    (hstab : ∀ (ν_hat : (Fin n → E) → ProbabilityMeasure E), Measurable ν_hat →
      ∃ T_hat : (Fin n → E) → E → E, Measurable (Function.uncurry T_hat) ∧
        ∀ ν ∈ 𝔑, ∀ T_ν : E → E, IsQuadraticOTMap μ ν T_ν → ∀ y : Fin n → E,
          lot μ T_ν (T_hat y) ≤
            ENNReal.ofReal C_stab * wassersteinEDist 2 (ν_hat y : Measure E) ν ^ (2 : ℝ)) :
    wtwominimaxrisk n 𝔑 ≤ validminimaxrisk n μ 𝔑 ∧
      validminimaxrisk n μ 𝔑 ≤ otminimaxrisk n μ 𝔑 ∧
        otminimaxrisk n μ 𝔑 ≤ ENNReal.ofReal C_stab * wtwominimaxrisk n 𝔑 := by
  refine stability_sandwich n μ 𝔑 C_stab fun ν_hat hν_hat ↦ ?_
  obtain ⟨T_hat, hT_meas, hT_stab⟩ := hstab ν_hat hν_hat
  refine ⟨T_hat, hT_meas, fun ν hν y ↦ ?_⟩
  obtain ⟨T_ν, hT_ν⟩ := hOT ν hν
  rw [otLoss_def]
  exact (iInf₂_le T_ν hT_ν).trans (hT_stab ν hν T_ν hT_ν y)

end StabilitySandwich

end Papers.arxiv_2606_30574

end
