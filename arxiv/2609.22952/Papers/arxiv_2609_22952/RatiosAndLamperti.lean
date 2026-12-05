module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nomvelo Karabo Sibisi, Sibusiso Sibisi,
   "Representation-free Densities of Ratios and Powers of Stable Variables", arXiv:2609.22952,
   https://arxiv.org/abs/2609.22952. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_22952.PollardAndProducts
public import Mathlib.Probability.Distributions.Beta

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Probability.Distributions.Arcsine.PDF
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Stable Ratios, Power Laws, Lamperti Law, and Beta(1/2, 1/2) Specialization

Formalizes Corollary 1 `IndepFun` instantiations, Table 1 & 2 entries (`free:stableRatio2`,
`simple:stableRatio2`, `free:stableRatioPower2`, `simple:stableRatioPower2`, `free:mittagRatio`,
`simple:mittagRatio`, `free:stableRatioInv`, `simple:stableRatioInv`, `free:stableRatio[0,1]`,
`simple:stableRatio[0,1]`, `simple:stableRatioBetaDensity`), Proposition 5
(`prop:freeLampertiDensity`), and Section 3.1 (`sec:lamperti`) of Sibisi and Sibisi
(`arXiv:2609.22952`), under standard Lean axioms.

## Main declarations

* Row 6 & `IndepFun`: `indepFun_mul_rpow_ml_eq_stableMLProductLaw`,
  `indepFun_div_eq_stableMLProductLaw`, `stieltjes_stableMLProductLaw`.
* Row 7 & 8: `stableRatioPowerDensity`, `stableRatioPowerLaw_eq_withDensity`,
  `indepFun_div_rpow_neg_eq_withDensity`, `stableRatioPowerDensity_eq_simple`,
  `mittagRatioLaw_eq_stableRatioPower`, `mittagRatioLaw_eq_withDensity`,
  `mittagRatioDensity_eq_simple`.
* Row 9: `stableRatioInvLaw_eq_stableMLProductLaw_inv`, `stableRatioInvLaw_eq_map_neg_one`,
  `stableRatioInvDensity_eq`, `stableRatioInvDensity_eq_simple`, `laplace_stableRatioInvLaw`,
  `stieltjes_stableRatioInvLaw`.
* Row 11, Prop 5 & Sec 3.1: `lampertiDensity`, `lampertiSimpleDensity`, `lampertiLaw_eq_map`,
  `indepFun_div_add_eq_lampertiLaw`, `lampertiLaw_eq_withDensity`, `lampertiDensity_eq_simple`,
  `stieltjes_lampertiLaw`, `stieltjes_lampertiDensity`, `lampertiLaw_occupation_specialization`.
* Row 14: `lampertiSimpleDensity_half_one`, `lampertiLaw_half_one_eq_betaMeasure`,
  `stieltjes_betaMeasure_half`, `stieltjes_betaPDFReal_half`.
-/

public section

namespace Papers.arxiv_2609_22952

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Private Measure and Positivity Helpers -/

private lemma prod_ae_pos {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), 0 < p.1 ∧ 0 < p.2 := by
  have hsub : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ ⊆ Iic 0 ×ˢ univ ∪ univ ×ˢ Iic 0 := fun p hp ↦ by
    simp only [mem_compl_iff, mem_prod, mem_Ioi, not_and, not_lt] at hp
    exact (le_or_gt p.1 0).elim (fun h ↦ Or.inl ⟨h, mem_univ _⟩) fun h ↦ Or.inr ⟨mem_univ _, hp h⟩
  filter_upwards [ae_iff.mpr (measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hμ, zero_mul]) (by rw [Measure.prod_prod, hν, mul_zero])))]
    with p hp using by simpa [mem_Ioi] using hp

private lemma isProbabilityMeasure_of_map_stableLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α z : ℝ} {S : Ω → ℝ} (hS : AEMeasurable S P)
    (hS_law : P.map S = stableLaw α z) (hα0 : 0 < α) (hα1 : α < 1) : IsProbabilityMeasure P :=
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  ⟨by rw [← Set.preimage_univ (f := S), ← Measure.map_apply_of_aemeasurable hS MeasurableSet.univ,
    hS_law]; exact measure_univ⟩

private lemma map_comp_prod_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hind : IndepFun X Y P)
    {μ ν : Measure ℝ} (hX_law : P.map X = μ) (hY_law : P.map Y = ν) [IsProbabilityMeasure P]
    {φ : ℝ × ℝ → ℝ} (hφ : Measurable φ) :
    P.map (fun ω ↦ φ (X ω, Y ω)) = (μ.prod ν).map φ := by
  have hpair := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX hY).mp hind
  rw [hX_law, hY_law] at hpair
  rw [← hpair, AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hX.prodMk hY)]; rfl

private lemma hασ_of_nonpos {α σ z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t ≤ 0) :
    hασ α σ z t = 0 := by
  rw [hασ_apply, productDensity_apply]
  exact (setIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 0) fun _ _ ↦
    fα_of_nonpos hα0 hα1 ht).trans (by simp)

private lemma measurable_hασ_scale {α σ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hσ0 : 0 < σ)
    (hσ1 : σ < 1) (c : ℝ) : Measurable (fun w : ℝ ↦ hασ α σ w c) := by
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  have hsm : StronglyMeasurable (Function.uncurry fun w u : ℝ ↦ fα α (w * u) c) := by
    rw [show (Function.uncurry fun w u : ℝ ↦ fα α (w * u) c) = Function.uncurry (fα α) ∘
      fun p : ℝ × ℝ ↦ (p.1 * p.2, c) by ext ⟨w, u⟩; rfl]
    exact ((measurable_uncurry_fα hα0 hα1).comp ((measurable_fst.mul measurable_snd).prodMk
      measurable_const)).stronglyMeasurable
  rw [show (fun w : ℝ ↦ hασ α σ w c) = fun w : ℝ ↦
      ∫ u in Ioi 0, fα α (w * u) c ∂(mlLaw σ 1) from
    funext fun w ↦ by rw [hασ_apply, productDensity_apply]]
  exact (hsm.integral_prod_right (ν := (mlLaw σ 1).restrict (Ioi 0))).measurable

private lemma rpow_two_mul {w α : ℝ} (hw : 0 < w) : w ^ (2 * α) = (w ^ α) ^ 2 := by
  rw [← Real.rpow_mul_natCast hw.le]; congr 1; ring

private lemma rpow_sub_one {w α : ℝ} (hw : 0 < w) : w ^ (α - 1) = w ^ α * w⁻¹ := by
  rw [sub_eq_add_neg, Real.rpow_add hw, Real.rpow_neg_one]

private lemma quad_cos_pos {α z w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    0 < z ^ 2 + 2 * z * w ^ α * Real.cos (Real.pi * α) + w ^ (2 * α) := by
  have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have hsq : (z + w ^ α * Real.cos (Real.pi * α)) ^ 2 + (w ^ α * Real.sin (Real.pi * α)) ^ 2 =
      z ^ 2 + 2 * z * w ^ α * Real.cos (Real.pi * α) + w ^ (2 * α) := by
    have := Real.sin_sq_add_cos_sq (Real.pi * α)
    rw [rpow_two_mul hw]; nlinarith [sq_nonneg (w ^ α)]
  rw [← hsq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hw α) hsin))

private lemma lampertiDenom_pos {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : u ∈ Ioo 0 1) :
    0 < z ^ 2 * u ^ (2 * α) + 2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) +
      (1 - u) ^ (2 * α) := by
  have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
    (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
  have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hsq : (z * u ^ α + (1 - u) ^ α * Real.cos (Real.pi * α)) ^ 2 +
      ((1 - u) ^ α * Real.sin (Real.pi * α)) ^ 2 =
      z ^ 2 * u ^ (2 * α) + 2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) +
        (1 - u) ^ (2 * α) := by
    have := Real.sin_sq_add_cos_sq (Real.pi * α)
    rw [rpow_two_mul hu.1, rpow_two_mul hu1]; nlinarith [sq_nonneg ((1 - u) ^ α)]
  rw [← hsq]; exact add_pos_of_nonneg_of_pos (sq_nonneg _)
    (sq_pos_of_pos (mul_pos (Real.rpow_pos_of_pos hu1 α) hsin))

private lemma stableLaw_eq_map_scale {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    stableLaw α z = (stableLaw α 1).map (fun s ↦ z ^ (1 / α) * s) := by
  simpa [stableLaw_apply, show (2 : ℝ) / (2 * α) = 1 / α by field_simp [hα0.ne']] using
    (ProbabilityTheory.stableSubMeasure_map_scale (α := 2 * α) (t := z)
      (by linarith) (by linarith) hz).symm

/-! ### Section 1: Corollary 1 `IndepFun` Instantiations and Row 6 -/

/-- Corollary 1 (`cor:stableMLproduct`): for independent `S ~ stableLaw α z` and
`M ~ mlLaw σ 1`, the law of $S M^{1/\alpha}$ is `stableMLProductLaw α σ z`. -/
theorem indepFun_mul_rpow_ml_eq_stableMLProductLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α σ z : ℝ} {S M : Ω → ℝ} (hS : AEMeasurable S P)
    (hM : AEMeasurable M P) (hind : IndepFun S M P) (hS_law : P.map S = stableLaw α z)
    (hM_law : P.map M = mlLaw σ 1) (hα0 : 0 < α) (hα1 : α < 1) :
    P.map (fun ω ↦ S ω * M ω ^ (1 / α)) = stableMLProductLaw α σ z := by
  rw [stableMLProductLaw_apply]
  exact indepFun_mul_rpow_eq_productLaw hS hM hind hS_law hM_law hα0 hα1

/-- Corollary 1 & Row 6 (`free:stableRatio2`): for independent `S ~ stableLaw α z` and
`S' ~ stableLaw α 1`, the law of $S / S'$ equals `stableMLProductLaw α α z`. -/
theorem indepFun_div_eq_stableMLProductLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z : ℝ} {S S' : Ω → ℝ} (hS : AEMeasurable S P) (hS' : AEMeasurable S' P)
    (hind : IndepFun S S' P) (hS_law : P.map S = stableLaw α z)
    (hS'_law : P.map S' = stableLaw α 1) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    P.map (fun ω ↦ S ω / S' ω) = stableMLProductLaw α α z := by
  have _ := isProbabilityMeasure_of_map_stableLaw hS hS_law hα0 hα1
  exact (map_comp_prod_of_indepFun hS hS' hind hS_law hS'_law
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / p.2)).trans
    (stableMLProductLaw_self_eq_ratio hα0 hα1 hz)

/-- Row 6 (`free:stableRatio2`, `simple:stableRatio2`): Stieltjes transform of
`stableMLProductLaw α α z` for $s > 0$. -/
theorem stieltjes_stableMLProductLaw {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hs : 0 < s) :
    ∫ t, (s + t)⁻¹ ∂(stableMLProductLaw α α z) = s ^ (α - 1) / (z + s ^ α) := by
  rw [integral_stableMLProductLaw_eq hα0 hα1 hα0 hα1 hz]; exact stieltjes_hαα hα0 hα1 hz hs

/-- Row 6 (`free:stableRatio2`): Stieltjes transform of $S_{\alpha;z} / S_\alpha$ for $s > 0$. -/
theorem stieltjes_stableRatio {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hs : 0 < s) :
    ∫ t, (s + t)⁻¹ ∂(((stableLaw α z).prod (stableLaw α 1)).map (fun p : ℝ × ℝ ↦ p.1 / p.2)) =
      s ^ (α - 1) / (z + s ^ α) := by
  rw [stableMLProductLaw_self_eq_ratio hα0 hα1 hz]
  exact stieltjes_stableMLProductLaw hα0 hα1 hz hs

/-! ### Section 2: Row 7 (`free:stableRatioPower2`, `simple:stableRatioPower2`) -/

/-- Representation-free density of $(S_{\alpha;z} / S_\alpha)^{-\beta}$ ($\beta > 0$):
$(\beta t)^{-1} h_{\alpha,\alpha}(1 \mid z t^{\alpha/\beta})$ ($t > 0$) and $0$ ($t \le 0$). -/
def stableRatioPowerDensity (α z β t : ℝ) : ℝ :=
  if 0 < t then (β * t)⁻¹ * hασ α α (z * t ^ (α / β)) 1 else 0
/-- Definitional unfolding of `stableRatioPowerDensity`. -/
theorem stableRatioPowerDensity_def (α z β t : ℝ) : stableRatioPowerDensity α z β t =
    if 0 < t then (β * t)⁻¹ * hασ α α (z * t ^ (α / β)) 1 else 0 := by rfl
/-- Evaluation lemma for `stableRatioPowerDensity`. -/
@[simp] theorem stableRatioPowerDensity_apply (α z β t : ℝ) : stableRatioPowerDensity α z β t =
    if 0 < t then (β * t)⁻¹ * hασ α α (z * t ^ (α / β)) 1 else 0 := by rfl

/-- Nonnegativity of `stableRatioPowerDensity` for `0 < β`. -/
lemma stableRatioPowerDensity_nonneg {α z β : ℝ} (hβ : 0 < β) (t : ℝ) :
    0 ≤ stableRatioPowerDensity α z β t := by
  rw [stableRatioPowerDensity_apply]; split_ifs with ht
  · exact mul_nonneg (inv_nonneg.mpr (mul_pos hβ ht).le) (hασ_nonneg α α _ 1)
  · exact le_rfl

/-- Measurability of `t ↦ stableRatioPowerDensity α z β t`. -/
@[fun_prop] lemma measurable_stableRatioPowerDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z β : ℝ) : Measurable (stableRatioPowerDensity α z β) := by
  rw [show stableRatioPowerDensity α z β = _ from funext (stableRatioPowerDensity_apply α z β)]
  refine Measurable.ite measurableSet_Ioi ?_ measurable_const
  exact ((measurable_const.mul measurable_id).inv).mul
    ((measurable_hασ_scale hα0 hα1 hα0 hα1 1).comp (measurable_const.mul
      (measurable_id.pow_const _)))

/-- Row 7 (`free:stableRatioPower2`): density representation of
$(S_{\alpha;z} / S_\alpha)^{-\beta}$ for $\beta > 0$. -/
theorem stableRatioPowerLaw_eq_withDensity {α z β : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) :
    ((stableLaw α z).prod (stableLaw α 1)).map (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (stableRatioPowerDensity α z β t)) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  rw [show (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-β)) =
      (fun t : ℝ ↦ t ^ (-β)) ∘ (fun p : ℝ × ℝ ↦ p.1 / p.2) by rfl,
    ← Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ (-β))
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / p.2),
    stableMLProductLaw_self_eq_ratio hα0 hα1 hz,
    stableMLProductPowerLaw_eq_withDensity hα0 hα1 hα0 hα1 hz hβ]; rfl

/-- Row 7 (`free:stableRatioPower2`, `IndepFun` form): for independent `S ~ stableLaw α z` and
`S' ~ stableLaw α 1`, $(S / S')^{-\beta}$ has density `stableRatioPowerDensity α z β`. -/
theorem indepFun_div_rpow_neg_eq_withDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z β : ℝ} {S S' : Ω → ℝ} (hS : AEMeasurable S P) (hS' : AEMeasurable S' P)
    (hind : IndepFun S S' P) (hS_law : P.map S = stableLaw α z)
    (hS'_law : P.map S' = stableLaw α 1) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hβ : 0 < β) :
    P.map (fun ω ↦ (S ω / S' ω) ^ (-β)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (stableRatioPowerDensity α z β t)) := by
  have _ := isProbabilityMeasure_of_map_stableLaw hS hS_law hα0 hα1
  exact (map_comp_prod_of_indepFun hS hS' hind hS_law hS'_law
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-β))).trans
    (stableRatioPowerLaw_eq_withDensity hα0 hα1 hz hβ)

/-- Row 7 (`simple:stableRatioPower2`): simple closed-form density of
$(S_{\alpha;z} / S_\alpha)^{-\beta}$ at $t > 0$. -/
theorem stableRatioPowerDensity_eq_simple {α z β t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hβ : 0 < β) (ht : 0 < t) :
    stableRatioPowerDensity α z β t =
      (Real.sin (Real.pi * α) / (Real.pi * β)) * (z * t ^ (α / β - 1)) /
        (z ^ 2 * t ^ (2 * α / β) + 2 * z * t ^ (α / β) * Real.cos (Real.pi * α) + 1) := by
  rw [stableRatioPowerDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
    hαα_eq_simple hα0 hα1 (mul_pos hz (Real.rpow_pos_of_pos ht _)) one_pos]
  simp only [Real.one_rpow, mul_one]
  have ht2 : t ^ (2 * α / β) = (t ^ (α / β)) ^ 2 := by
    rw [show 2 * α / β = 2 * (α / β) by ring, rpow_two_mul ht]
  have hden1 : 0 < (z * t ^ (α / β)) ^ 2 +
      2 * (z * t ^ (α / β)) * Real.cos (Real.pi * α) + 1 := by
    simpa using quad_cos_pos hα0 hα1 one_pos (z := z * t ^ (α / β))
  have hden2 : 0 < z ^ 2 * t ^ (2 * α / β) +
      2 * z * t ^ (α / β) * Real.cos (Real.pi * α) + 1 := by
    rw [ht2, show z ^ 2 * (t ^ (α / β)) ^ 2 + 2 * z * t ^ (α / β) * Real.cos (Real.pi * α) + 1 =
      (z * t ^ (α / β)) ^ 2 + 2 * (z * t ^ (α / β)) * Real.cos (Real.pi * α) + 1 by ring]
    exact hden1
  rw [rpow_sub_one ht, ht2]
  field_simp [Real.pi_pos.ne', hβ.ne', ht.ne', hden1.ne', hden2.ne']

/-! ### Section 3: Row 8 (`free:mittagRatio`, `simple:mittagRatio`) -/

/-- Row 8 (`free:mittagRatio`): distributional equivalence
$M_\alpha / M'_\alpha \stackrel{d}{=} (S_\alpha / S'_\alpha)^{-\alpha}$. -/
theorem mittagRatioLaw_eq_stableRatioPower {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ((mlLaw α 1).prod (mlLaw α 1)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      ((stableLaw α 1).prod (stableLaw α 1)).map (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-α)) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  let _ := isProbabilityMeasure_mlLaw hα0 hα1 one_pos
  have hm : Measurable (fun u : ℝ ↦ u ^ (-α)) := by fun_prop
  rw [mlLaw_apply, Measure.map_prod_map (stableLaw α 1) (stableLaw α 1) hm hm,
    Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / p.2) (hm.prodMap hm)]
  refine Measure.map_congr ?_
  filter_upwards [prod_ae_pos (stableLaw_Iic_zero hα0 hα1 one_pos)
    (stableLaw_Iic_zero hα0 hα1 one_pos)] with p hp
  dsimp only [Function.comp_apply, Prod.map]
  exact (Real.div_rpow hp.1.le hp.2.le (-α)).symm

/-- Row 8 (`free:mittagRatio`): density identity
`stableRatioPowerDensity α 1 α t = (α * t)⁻¹ * hασ α α t 1` for $t > 0$. -/
theorem mittagRatioDensity_eq {α t : ℝ} (hα : α ≠ 0) (ht : 0 < t) :
    stableRatioPowerDensity α 1 α t = (α * t)⁻¹ * hασ α α t 1 := by
  rw [stableRatioPowerDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
    div_self hα, Real.rpow_one, one_mul]

/-- Row 8 (`free:mittagRatio`): Lebesgue density representation of $M_\alpha / M'_\alpha$. -/
theorem mittagRatioLaw_eq_withDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ((mlLaw α 1).prod (mlLaw α 1)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (stableRatioPowerDensity α 1 α t)) := by
  rw [mittagRatioLaw_eq_stableRatioPower hα0 hα1]
  exact stableRatioPowerLaw_eq_withDensity hα0 hα1 one_pos hα0

/-- Row 8 (`simple:mittagRatio`): simple density of $M_\alpha / M'_\alpha$ at $t > 0$. -/
theorem mittagRatioDensity_eq_simple {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) :
    stableRatioPowerDensity α 1 α t =
      (Real.sin (Real.pi * α) / (Real.pi * α)) *
        (t ^ 2 + 2 * t * Real.cos (Real.pi * α) + 1)⁻¹ := by
  rw [stableRatioPowerDensity_eq_simple hα0 hα1 one_pos hα0 ht, div_self hα0.ne',
    show 2 * α / α = 2 by field_simp [hα0.ne'], sub_self, Real.rpow_zero, Real.rpow_one,
    Real.rpow_two]
  simp only [one_pow, one_mul, mul_one]; rw [← div_eq_mul_inv]

/-! ### Section 4: Row 9 (`free:stableRatioInv`, `simple:stableRatioInv`) -/

/-- Row 9 (`free:stableRatioInv`): the inverse ratio $S_\alpha / S_{\alpha;z}$ has law
`stableMLProductLaw α α z⁻¹`. -/
theorem stableRatioInvLaw_eq_stableMLProductLaw_inv {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) :
    ((stableLaw α 1).prod (stableLaw α z)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      stableMLProductLaw α α z⁻¹ := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z⁻¹
  set c : ℝ := z ^ (1 / α)
  have hm1 : Measurable (fun s : ℝ ↦ c * s) := by fun_prop
  have hm2 : Measurable (fun s : ℝ ↦ c⁻¹ * s) := by fun_prop
  have hdiv : Measurable (fun p : ℝ × ℝ ↦ p.1 / p.2) := by fun_prop
  have h1 : stableLaw α z = (stableLaw α 1).map (fun s ↦ c * s) :=
    stableLaw_eq_map_scale hα0 hα1 hz
  have h2 : stableLaw α z⁻¹ = (stableLaw α 1).map (fun s ↦ c⁻¹ * s) := by
    rw [stableLaw_eq_map_scale hα0 hα1 (inv_pos.mpr hz), Real.inv_rpow hz.le (1 / α)]
  have hlhs : (stableLaw α 1).prod ((stableLaw α 1).map (fun s ↦ c * s)) =
      ((stableLaw α 1).prod (stableLaw α 1)).map (Prod.map id (fun s ↦ c * s)) := by
    rw [← Measure.map_prod_map _ _ measurable_id hm1, Measure.map_id]
  have hrhs : ((stableLaw α 1).map (fun s ↦ c⁻¹ * s)).prod (stableLaw α 1) =
      ((stableLaw α 1).prod (stableLaw α 1)).map (Prod.map (fun s ↦ c⁻¹ * s) id) := by
    rw [← Measure.map_prod_map _ _ hm2 measurable_id, Measure.map_id]
  rw [← stableMLProductLaw_self_eq_ratio hα0 hα1 (inv_pos.mpr hz), h1, h2, hlhs, hrhs,
    Measure.map_map hdiv (measurable_id.prodMap hm1),
    Measure.map_map hdiv (hm2.prodMap measurable_id)]
  congr 1; ext ⟨a, b⟩
  simp only [Function.comp_apply, Prod.map, id_eq, div_eq_mul_inv, mul_inv]; ring

/-- Row 9 (`free:stableRatioInv`): distributional equivalence
$S_\alpha / S_{\alpha;z} \stackrel{d}{=} (S_{\alpha;z} / S_\alpha)^{-1}$. -/
theorem stableRatioInvLaw_eq_map_neg_one {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ((stableLaw α 1).prod (stableLaw α z)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      (stableMLProductLaw α α z).map (fun t : ℝ ↦ t ^ (-1 : ℝ)) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  have hdiv : Measurable (fun p : ℝ × ℝ ↦ p.1 / p.2) := by fun_prop
  rw [← stableMLProductLaw_self_eq_ratio hα0 hα1 hz,
    Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ t ^ (-1 : ℝ)) hdiv,
    ← Measure.prod_swap (μ := stableLaw α z) (ν := stableLaw α 1),
    Measure.map_map hdiv measurable_swap]
  refine Measure.map_congr ?_
  filter_upwards [prod_ae_pos (stableLaw_Iic_zero hα0 hα1 hz)
    (stableLaw_Iic_zero hα0 hα1 one_pos)] with p _
  simp only [Function.comp_apply, Prod.swap, Real.rpow_neg_one, inv_div]

/-- Row 9 (`free:stableRatioInv`): Lebesgue density representation of
$S_\alpha / S_{\alpha;z}$. -/
theorem stableRatioInvLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ((stableLaw α 1).prod (stableLaw α z)).map (fun p : ℝ × ℝ ↦ p.1 / p.2) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (hασ α α z⁻¹ t)) := by
  rw [stableRatioInvLaw_eq_stableMLProductLaw_inv hα0 hα1 hz]
  exact stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 (inv_pos.mpr hz)

/-- Row 9 (`simple:stableRatioInv`): simple density of $S_\alpha / S_{\alpha;z}$ at $t > 0$. -/
theorem stableRatioInvDensity_eq_simple {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (ht : 0 < t) :
    t⁻¹ * hασ α α (z * t ^ α) 1 =
      (Real.sin (Real.pi * α) / Real.pi) * (z * t ^ (α - 1)) /
        (z ^ 2 * t ^ (2 * α) + 2 * z * t ^ α * Real.cos (Real.pi * α) + 1) := by
  have h := stableRatioPowerDensity_eq_simple hα0 hα1 hz one_pos ht
  rw [stableRatioPowerDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h ht),
    one_mul, div_one] at h
  simpa [div_one, mul_one] using h

/-- Row 9 (`free:stableRatioInv`): identity $t^{-1} h_{\alpha,\alpha}(1 \mid z t^\alpha) =
h_{\alpha,\alpha}(t \mid z^{-1})$ for $t > 0$. -/
theorem stableRatioInvDensity_eq {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (ht : 0 < t) :
    t⁻¹ * hασ α α (z * t ^ α) 1 = hασ α α z⁻¹ t := by
  rw [stableRatioInvDensity_eq_simple hα0 hα1 hz ht, hαα_eq_simple hα0 hα1 (inv_pos.mpr hz) ht]
  have hden1 : 0 < z ^ 2 * t ^ (2 * α) + 2 * z * t ^ α * Real.cos (Real.pi * α) + 1 := by
    have h := quad_cos_pos hα0 hα1 one_pos (z := z * t ^ α)
    simp only [Real.one_rpow, mul_one] at h
    rw [mul_pow, ← rpow_two_mul ht, ← mul_assoc 2 z (t ^ α)] at h; exact h
  have hden2 : 0 < (z⁻¹) ^ 2 + 2 * z⁻¹ * t ^ α * Real.cos (Real.pi * α) + t ^ (2 * α) :=
    quad_cos_pos hα0 hα1 ht
  field_simp [Real.pi_pos.ne', hz.ne', hden1.ne', hden2.ne']; ring

/-- Row 9 (`free:stableRatioInv`, `simple:stableRatioInv`): Laplace transform of
$S_\alpha / S_{\alpha;z}$ equals $E_\alpha(-x^\alpha / z)$ for $x \ge 0$. -/
theorem laplace_stableRatioInvLaw {α z x : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hx : 0 ≤ x) :
    ∫ t, Real.exp (-(x * t)) ∂(((stableLaw α 1).prod (stableLaw α z)).map
        (fun p : ℝ × ℝ ↦ p.1 / p.2)) =
      Real.mittagLefflerOne α (-x ^ α / z) := by
  rw [stableRatioInvLaw_eq_stableMLProductLaw_inv hα0 hα1 hz,
    laplace_stableMLProductLaw hα0 hα1 hα0 hα1 (inv_pos.mpr hz) hx]; congr 1; ring

/-- Row 9 (`free:stableRatioInv`, `simple:stableRatioInv`): Stieltjes transform of
$S_\alpha / S_{\alpha;z}$ equals $z s^{\alpha - 1} / (1 + z s^\alpha)$ for $s > 0$. -/
theorem stieltjes_stableRatioInvLaw {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hs : 0 < s) :
    ∫ t, (s + t)⁻¹ ∂(((stableLaw α 1).prod (stableLaw α z)).map
        (fun p : ℝ × ℝ ↦ p.1 / p.2)) =
      z * s ^ (α - 1) / (1 + z * s ^ α) := by
  rw [stableRatioInvLaw_eq_stableMLProductLaw_inv hα0 hα1 hz,
    stieltjes_stableMLProductLaw hα0 hα1 (inv_pos.mpr hz) hs]
  have h1 : 0 < z⁻¹ + s ^ α := by positivity
  have h2 : 0 < 1 + z * s ^ α := by positivity
  field_simp [hz.ne', h1.ne', h2.ne']

/-! ### Section 5: Row 11, Proposition 5, and Section 3.1 (Lamperti Law) -/

/-- Representation-free Lamperti density on $(0, 1)$:
$u^{-2} h_{\alpha,\alpha}((1 - u)/u \mid z)$ for $u \in (0, 1)$ and $0$ otherwise. -/
def lampertiDensity (α z u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then (u ^ 2)⁻¹ * hασ α α z ((1 - u) / u) else 0
/-- Definitional unfolding of `lampertiDensity`. -/
theorem lampertiDensity_def (α z u : ℝ) : lampertiDensity α z u =
    if u ∈ Ioo 0 1 then (u ^ 2)⁻¹ * hασ α α z ((1 - u) / u) else 0 := by rfl
/-- Evaluation lemma for `lampertiDensity`. -/
@[simp] theorem lampertiDensity_apply (α z u : ℝ) : lampertiDensity α z u =
    if u ∈ Ioo 0 1 then (u ^ 2)⁻¹ * hασ α α z ((1 - u) / u) else 0 := by rfl

/-- Nonnegativity of `lampertiDensity`. -/
lemma lampertiDensity_nonneg (α z u : ℝ) : 0 ≤ lampertiDensity α z u := by
  rw [lampertiDensity_apply]; split_ifs with hu
  · exact mul_nonneg (inv_nonneg.mpr (sq_nonneg u)) (hασ_nonneg α α z _)
  · exact le_rfl

/-- Vanishing of `lampertiDensity` outside `(0, 1)`. -/
lemma lampertiDensity_of_notMem {α z u : ℝ} (hu : u ∉ Ioo 0 1) : lampertiDensity α z u = 0 := by
  rw [lampertiDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

/-- Measurability of `u ↦ lampertiDensity α z u`. -/
@[fun_prop] lemma measurable_lampertiDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    Measurable (lampertiDensity α z) := by
  rw [show lampertiDensity α z = _ from funext (lampertiDensity_apply α z)]
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact (measurable_id.pow_const 2).inv.mul ((measurable_hασ hα0 hα1 hα0 hα1 z).comp
    ((measurable_const.sub measurable_id).div measurable_id))

/-- Simple closed-form Lamperti density on $(0, 1)$ (Row 11, `simple:stableRatio[0,1]`). -/
def lampertiSimpleDensity (α z u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then
    (Real.sin (Real.pi * α) / Real.pi) * (z * u ^ (α - 1) * (1 - u) ^ (α - 1)) /
      (z ^ 2 * u ^ (2 * α) + 2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) +
        (1 - u) ^ (2 * α))
  else 0
/-- Definitional unfolding of `lampertiSimpleDensity`. -/
theorem lampertiSimpleDensity_def (α z u : ℝ) : lampertiSimpleDensity α z u =
    if u ∈ Ioo 0 1 then
      (Real.sin (Real.pi * α) / Real.pi) * (z * u ^ (α - 1) * (1 - u) ^ (α - 1)) /
        (z ^ 2 * u ^ (2 * α) + 2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) +
          (1 - u) ^ (2 * α))
    else 0 := by rfl
/-- Evaluation lemma for `lampertiSimpleDensity`. -/
@[simp] theorem lampertiSimpleDensity_apply (α z u : ℝ) : lampertiSimpleDensity α z u =
    if u ∈ Ioo 0 1 then
      (Real.sin (Real.pi * α) / Real.pi) * (z * u ^ (α - 1) * (1 - u) ^ (α - 1)) /
        (z ^ 2 * u ^ (2 * α) + 2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) +
          (1 - u) ^ (2 * α))
    else 0 := by rfl

/-- Nonnegativity of `lampertiSimpleDensity` for `0 < α < 1` and `0 ≤ z`. -/
lemma lampertiSimpleDensity_nonneg {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 ≤ z) (u : ℝ) :
    0 ≤ lampertiSimpleDensity α z u := by
  rw [lampertiSimpleDensity_apply]; split_ifs with hu
  · have hsin : 0 < Real.sin (Real.pi * α) := Real.sin_pos_of_pos_of_lt_pi
      (mul_pos Real.pi_pos hα0) (mul_lt_of_lt_one_right Real.pi_pos hα1)
    exact div_nonneg (mul_nonneg (div_nonneg hsin.le Real.pi_pos.le)
      (mul_nonneg (mul_nonneg hz (Real.rpow_nonneg hu.1.le _))
        (Real.rpow_nonneg (sub_nonneg.mpr hu.2.le) _))) (lampertiDenom_pos hα0 hα1 hu).le
  · exact le_rfl

/-- Measurability of `u ↦ lampertiSimpleDensity α z u`. -/
@[fun_prop] lemma measurable_lampertiSimpleDensity (α z : ℝ) :
    Measurable (lampertiSimpleDensity α z) := by
  rw [show lampertiSimpleDensity α z = _ from funext (lampertiSimpleDensity_apply α z)]
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const; fun_prop

/-- Row 11 (`free:stableRatio[0,1]`) & Proposition 5 (`prop:freeLampertiDensity`): the law of
$S_\alpha / (S_\alpha + S_{\alpha;z})$ equals
`(stableMLProductLaw α α z).map (fun t ↦ (1 + t)⁻¹)`. -/
theorem lampertiLaw_eq_map {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ((stableLaw α 1).prod (stableLaw α z)).map (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) =
      (stableMLProductLaw α α z).map (fun t : ℝ ↦ (1 + t)⁻¹) := by
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 1
  let _ := isProbabilityMeasure_stableLaw hα0 hα1 z
  rw [← stableMLProductLaw_self_eq_ratio hα0 hα1 hz,
    Measure.map_map (by fun_prop : Measurable fun t : ℝ ↦ (1 + t)⁻¹)
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / p.2),
    ← Measure.prod_swap (μ := stableLaw α z) (ν := stableLaw α 1),
    Measure.map_map (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) measurable_swap]
  refine Measure.map_congr ?_
  filter_upwards [prod_ae_pos (stableLaw_Iic_zero hα0 hα1 hz)
    (stableLaw_Iic_zero hα0 hα1 one_pos)] with p hp
  simp only [Function.comp_apply, Prod.swap]
  field_simp [hp.1.ne', hp.2.ne', (add_pos hp.2 hp.1).ne']

/-- Row 11 (`free:stableRatio[0,1]`, `IndepFun` form): for independent `S ~ stableLaw α 1` and
`S' ~ stableLaw α z`, $S / (S + S')$ has law
`(stableMLProductLaw α α z).map (fun t ↦ (1 + t)⁻¹)`. -/
theorem indepFun_div_add_eq_lampertiLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z : ℝ} {S S' : Ω → ℝ} (hS : AEMeasurable S P) (hS' : AEMeasurable S' P)
    (hind : IndepFun S S' P) (hS_law : P.map S = stableLaw α 1)
    (hS'_law : P.map S' = stableLaw α z) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    P.map (fun ω ↦ S ω / (S ω + S' ω)) =
      (stableMLProductLaw α α z).map (fun t : ℝ ↦ (1 + t)⁻¹) := by
  have _ := isProbabilityMeasure_of_map_stableLaw hS hS_law hα0 hα1
  exact (map_comp_prod_of_indepFun hS hS' hind hS_law hS'_law
    (by fun_prop : Measurable fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2))).trans
    (lampertiLaw_eq_map hα0 hα1 hz)

/-- Proposition 5 (`prop:freeLampertiDensity`, `eq:freeLampertiDensity`): the Lamperti law has
Lebesgue density `lampertiDensity α z`. -/
theorem lampertiLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (stableMLProductLaw α α z).map (fun t : ℝ ↦ (1 + t)⁻¹) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (lampertiDensity α z u)) := by
  let φ : ℝ → ℝ := fun t ↦ (1 + t)⁻¹; let ψ : ℝ → ℝ := fun u ↦ (1 - u) / u
  let ψ' : ℝ → ℝ := fun u ↦ -(u ^ 2)⁻¹
  have hφ_m : Measurable φ := (measurable_const.add measurable_id).inv
  have hIoi : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hIoo : MeasurableSet (Ioo (0 : ℝ) 1) := measurableSet_Ioo
  ext A hA
  rw [stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 hz,
    Measure.map_apply hφ_m hA, withDensity_apply _ (hφ_m hA), withDensity_apply _ hA]
  have hlhs : ∫⁻ t in φ ⁻¹' A, ENNReal.ofReal (hασ α α z t) =
      ∫⁻ t in Ioi 0 ∩ φ ⁻¹' A, ENNReal.ofReal (hασ α α z t) := by
    have ha := lintegral_add_compl (μ := volume.restrict (φ ⁻¹' A))
      (fun t ↦ ENNReal.ofReal (hασ α α z t)) hIoi
    rw [Measure.restrict_restrict hIoi.compl, (setLIntegral_congr_fun (hIoi.compl.inter (hφ_m hA))
      (g := fun _ ↦ 0) fun t ht ↦ by
        rw [hασ_of_nonpos hα0 hα1 (not_lt.mp ht.1), ENNReal.ofReal_zero]).trans lintegral_zero,
      add_zero, Measure.restrict_restrict hIoi] at ha; exact ha.symm
  have hrhs : ∫⁻ u in A, ENNReal.ofReal (lampertiDensity α z u) =
      ∫⁻ u in Ioo 0 1 ∩ A, ENNReal.ofReal (lampertiDensity α z u) := by
    have ha := lintegral_add_compl (μ := volume.restrict A)
      (fun u ↦ ENNReal.ofReal (lampertiDensity α z u)) hIoo
    rw [Measure.restrict_restrict hIoo.compl, (setLIntegral_congr_fun (hIoo.compl.inter hA)
      (g := fun _ ↦ 0) fun u hu ↦ by
        rw [lampertiDensity_of_notMem hu.1, ENNReal.ofReal_zero]).trans lintegral_zero,
      add_zero, Measure.restrict_restrict hIoo] at ha; exact ha.symm
  have hφ_pos : ∀ t > 0, φ t ∈ Ioo 0 1 := fun t ht ↦
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hψ_pos : ∀ u ∈ Ioo (0 : ℝ) 1, 0 < ψ u := fun u hu ↦ div_pos (sub_pos.mpr hu.2) hu.1
  have hφψ : ∀ u ∈ Ioo (0 : ℝ) 1, φ (ψ u) = u := fun u hu ↦ by
    dsimp [φ, ψ]; field_simp [hu.1.ne']; ring
  have hψφ : ∀ t > 0, ψ (φ t) = t := fun t ht ↦ by
    dsimp [φ, ψ]; field_simp [(by linarith : 1 + t ≠ 0)]; ring
  have him : ψ '' (Ioo (0 : ℝ) 1 ∩ A) = Ioi 0 ∩ φ ⁻¹' A := Subset.antisymm
    (by rintro _ ⟨u, ⟨hu, huA⟩, rfl⟩
        exact ⟨hψ_pos u hu, by change φ (ψ u) ∈ A; rwa [hφψ u hu]⟩)
    (fun t ht ↦ ⟨φ t, ⟨hφ_pos t ht.1, ht.2⟩, hψφ t ht.1⟩)
  have hψ_inj : InjOn ψ (Ioo 0 1 ∩ A) := fun a ha b hb hab ↦ by
    rw [← hφψ a ha.1, hab, hφψ b hb.1]
  have hψ_deriv : ∀ u ∈ Ioo (0 : ℝ) 1 ∩ A, HasDerivWithinAt ψ (ψ' u) (Ioo 0 1 ∩ A) u :=
    fun u hu ↦ (((hasDerivAt_inv hu.1.1.ne').sub_const 1).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_ne.mem_nhds hu.1.1.ne') fun x hx ↦ by
        dsimp [ψ]; field_simp [hx])).hasDerivWithinAt
  rw [hlhs, hrhs, ← him, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (hIoo.inter hA) hψ_deriv hψ_inj]
  refine setLIntegral_congr_fun (hIoo.inter hA) fun u hu ↦ ?_
  have habs : |ψ' u| = (u ^ 2)⁻¹ := by
    dsimp [ψ']; rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu.1.1))]
  rw [habs, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg u)), lampertiDensity_apply,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h hu.1)]

/-- Row 11 (`simple:stableRatio[0,1]`): equality of the representation-free and simple
Lamperti densities on `(0, 1)`. -/
theorem lampertiDensity_eq_simple {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hu : u ∈ Ioo 0 1) : lampertiDensity α z u = lampertiSimpleDensity α z u := by
  have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  have hq : 0 < (1 - u) / u := div_pos hu1 hu0
  rw [lampertiDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu),
    lampertiSimpleDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu),
    hαα_eq_simple hα0 hα1 hz hq]
  have hden1 : 0 < z ^ 2 + 2 * z * ((1 - u) / u) ^ α * Real.cos (Real.pi * α) +
      ((1 - u) / u) ^ (2 * α) := quad_cos_pos hα0 hα1 hq
  have hden2 : 0 < z ^ 2 * u ^ (2 * α) +
      2 * z * u ^ α * (1 - u) ^ α * Real.cos (Real.pi * α) + (1 - u) ^ (2 * α) :=
    lampertiDenom_pos hα0 hα1 hu
  rw [rpow_two_mul hq, Real.div_rpow hu1.le hu0.le α] at hden1
  rw [rpow_two_mul hu0, rpow_two_mul hu1] at hden2
  rw [rpow_sub_one hq, rpow_two_mul hq, Real.div_rpow hu1.le hu0.le α, rpow_sub_one hu0,
    rpow_sub_one hu1, rpow_two_mul hu0, rpow_two_mul hu1]
  field_simp [Real.pi_pos.ne', hu0.ne', hu1.ne', (Real.rpow_pos_of_pos hu0 α).ne',
    (Real.rpow_pos_of_pos hu1 α).ne', hden1.ne', hden2.ne']

/-- Row 11 (`simple:stableRatio[0,1]`): Lebesgue density representation via
`lampertiSimpleDensity`. -/
theorem lampertiLaw_eq_withDensity_simple {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    ((stableLaw α 1).prod (stableLaw α z)).map (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (lampertiSimpleDensity α z u)) := by
  rw [lampertiLaw_eq_map hα0 hα1 hz, lampertiLaw_eq_withDensity hα0 hα1 hz]
  refine withDensity_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  by_cases hu : u ∈ Ioo 0 1
  · rw [lampertiDensity_eq_simple hα0 hα1 hz hu]
  · rw [lampertiDensity_of_notMem hu, lampertiSimpleDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

/-- Expectation against `(stableMLProductLaw α α z).map (fun t ↦ (1 + t)⁻¹)` as an integral on
`(0, 1)` against `lampertiDensity α z`. -/
lemma integral_lampertiLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ u, g u ∂((stableMLProductLaw α α z).map (fun t : ℝ ↦ (1 + t)⁻¹)) =
      ∫ u in Ioo 0 1, g u * lampertiDensity α z u := by
  rw [lampertiLaw_eq_withDensity hα0 hα1 hz,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_lampertiDensity hα0 hα1 z).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_indicator measurableSet_Ioo]
  congr 1; ext u; by_cases hu : u ∈ Ioo 0 1
  · rw [Set.indicator_of_mem hu, ENNReal.toReal_ofReal (lampertiDensity_nonneg α z u),
      smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hu, lampertiDensity_of_notMem hu, ENNReal.ofReal_zero,
      ENNReal.toReal_zero, zero_smul]

/-- Proposition 5 (`prop:freeLampertiDensity`, `eq:freeLampertiDensityST`) & Row 11: Stieltjes
transform of the Lamperti law for $s > 0$. -/
theorem stieltjes_lampertiLaw {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (hs : 0 < s) :
    ∫ u, (s + u)⁻¹ ∂((stableMLProductLaw α α z).map (fun t : ℝ ↦ (1 + t)⁻¹)) =
      (z * s ^ (α - 1) + (1 + s) ^ (α - 1)) / (z * s ^ α + (1 + s) ^ α) := by
  rw [integral_map (by fun_prop : Measurable fun t : ℝ ↦ (1 + t)⁻¹).aemeasurable
      (by fun_prop : Measurable fun u : ℝ ↦ (s + u)⁻¹).aestronglyMeasurable,
    integral_stableMLProductLaw_eq hα0 hα1 hα0 hα1 hz]
  have hint_h : IntegrableOn (hασ α α z) (Ioi 0) :=
    ⟨(measurable_hασ hα0 hα1 hα0 hα1 z).aestronglyMeasurable, by
      let _ := isProbabilityMeasure_stableMLProductLaw hα0 hα1 hα0 hα1 z
      rw [HasFiniteIntegral, show (∫⁻ t in Ioi 0, ‖hασ α α z t‖ₑ) =
          (stableMLProductLaw α α z) (Ioi 0) by
        rw [stableMLProductLaw_eq_withDensity hα0 hα1 hα0 hα1 hz,
          withDensity_apply _ measurableSet_Ioi]
        exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
          Real.eNorm_eq_ofReal (hασ_nonneg α α z t)]
      exact measure_lt_top _ _⟩
  let r : ℝ := 1 + s⁻¹; have hr : 0 < r := by positivity
  have hint_st : IntegrableOn (fun t : ℝ ↦ (r + t)⁻¹ * hασ α α z t) (Ioi 0) :=
    (hint_h.const_mul r⁻¹).mono' (((measurable_const.add measurable_id).inv.mul
      (measurable_hασ hα0 hα1 hα0 hα1 z)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        have hnn : 0 ≤ (r + t)⁻¹ * hασ α α z t :=
          mul_nonneg (inv_nonneg.mpr (by linarith [ht.out])) (hασ_nonneg α α z t)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hr (by linarith [ht.out]))
          (hασ_nonneg α α z t))
  have hrewrite : ∫ t in Ioi 0, (s + (1 + t)⁻¹)⁻¹ * hασ α α z t =
      s⁻¹ * ∫ t in Ioi 0, (hασ α α z t - s⁻¹ * ((r + t)⁻¹ * hασ α α z t)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := ht
    have h1 : 0 < 1 + t := by linarith
    have h3 : 0 < 1 + s + s * t := by positivity
    rw [show s + (1 + t)⁻¹ = (1 + s + s * t) / (1 + t) by field_simp [h1.ne']; ring,
      show r + t = (1 + s + s * t) / s by dsimp [r]; field_simp [hs.ne']; ring]
    field_simp [hs.ne', h1.ne', h3.ne']; ring
  rw [hrewrite, integral_sub hint_h (hint_st.const_mul s⁻¹), integral_const_mul,
    setIntegral_hασ_Ioi hα0 hα1 hα0 hα1 hz, stieltjes_hαα hα0 hα1 hz hr]
  have hs1 : 0 < 1 + s := by linarith
  have hr_eq : r = (1 + s) / s := by dsimp [r]; field_simp [hs.ne']; ring
  have hra1 : r ^ (α - 1) = (1 + s) ^ (α - 1) / s ^ (α - 1) := by
    rw [hr_eq, Real.div_rpow hs1.le hs.le (α - 1)]
  have hra : r ^ α = (1 + s) ^ α / s ^ α := by rw [hr_eq, Real.div_rpow hs1.le hs.le α]
  have hs_pow : s * s ^ (α - 1) = s ^ α := by rw [rpow_sub_one hs]; field_simp [hs.ne']
  have h1s_pow : (1 + s) ^ α = (1 + s) * (1 + s) ^ (α - 1) := by
    rw [rpow_sub_one hs1]; field_simp [hs1.ne']
  have hden1 : 0 < z + (1 + s) ^ α / s ^ α := by positivity
  have hden2 : 0 < z * s ^ α + (1 + s) ^ α := by positivity
  have hfrac : s⁻¹ * ((1 + s) ^ (α - 1) / s ^ (α - 1) / (z + (1 + s) ^ α / s ^ α)) =
      (1 + s) ^ (α - 1) / (z * s ^ α + (1 + s) ^ α) := by
    field_simp [hs.ne', (Real.rpow_pos_of_pos hs (α - 1)).ne',
      (Real.rpow_pos_of_pos hs α).ne', hden1.ne', hden2.ne']
    rw [← hs_pow]
  rw [hra1, hra, hfrac]; field_simp [hs.ne', hden2.ne']; rw [← hs_pow, h1s_pow]; ring

/-- Proposition 5 (`prop:freeLampertiDensity`, `eq:freeLampertiDensityST`): density integral
form of the Stieltjes transform of `lampertiDensity α z` for $s > 0$. -/
theorem stieltjes_lampertiDensity {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hs : 0 < s) :
    ∫ u in Ioo 0 1, (s + u)⁻¹ * lampertiDensity α z u =
      (z * s ^ (α - 1) + (1 + s) ^ (α - 1)) / (z * s ^ α + (1 + s) ^ α) := by
  rw [← integral_lampertiLaw_eq hα0 hα1 hz]; exact stieltjes_lampertiLaw hα0 hα1 hz hs

/-- Section 3.1 (`sec:lamperti`): Lamperti's 1958 occupation-time law and Stieltjes transform
obtained by specializing $z = (1 - \alpha) / \alpha$. -/
theorem lampertiLaw_occupation_specialization {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ((stableLaw α 1).prod (stableLaw α ((1 - α) / α))).map
        (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (lampertiSimpleDensity α ((1 - α) / α) u)) ∧
    ∀ s : ℝ, 0 < s →
      ∫ u, (s + u)⁻¹ ∂(((stableLaw α 1).prod (stableLaw α ((1 - α) / α))).map
          (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2))) =
        ((1 - α) * s ^ (α - 1) + α * (1 + s) ^ (α - 1)) /
          ((1 - α) * s ^ α + α * (1 + s) ^ α) := by
  have hz : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
  refine ⟨lampertiLaw_eq_withDensity_simple hα0 hα1 hz, fun s hs ↦ ?_⟩
  rw [lampertiLaw_eq_map hα0 hα1 hz, stieltjes_lampertiLaw hα0 hα1 hz hs]
  have h1 : 0 < (1 - α) * s ^ α + α * (1 + s) ^ α := by positivity
  have h2 : 0 < (1 - α) / α * s ^ α + (1 + s) ^ α := by positivity
  field_simp [hα0.ne', h1.ne', h2.ne']

/-! ### Section 6: Row 14 (`simple:stableRatioBetaDensity`, $\alpha = 1/2, z = 1$) -/

/-- Row 14 (`simple:stableRatioBetaDensity`): at $\alpha = 1/2, z = 1$ on $(0, 1)$,
`lampertiSimpleDensity (1 / 2) 1 u = (Real.pi * Real.sqrt (u * (1 - u)))⁻¹`. -/
theorem lampertiSimpleDensity_half_one_eq_inv_sqrt {u : ℝ} (hu : u ∈ Ioo 0 1) :
    lampertiSimpleDensity (1 / 2) 1 u = (Real.pi * Real.sqrt (u * (1 - u)))⁻¹ := by
  have hu0 : 0 < u := hu.1; have hu1 : 0 < 1 - u := sub_pos.mpr hu.2
  rw [lampertiSimpleDensity_apply, ite_eq_left_iff.mpr fun h ↦ False.elim (h hu)]
  have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by rw [mul_one_div, Real.sin_pi_div_two]
  have hcos : Real.cos (Real.pi * (1 / 2)) = 0 := by rw [mul_one_div, Real.cos_pi_div_two]
  have hden : (1 : ℝ) ^ 2 * u ^ (2 * (1 / 2 : ℝ)) +
      2 * 1 * u ^ (1 / 2 : ℝ) * (1 - u) ^ (1 / 2 : ℝ) * 0 + (1 - u) ^ (2 * (1 / 2 : ℝ)) = 1 := by
    rw [show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]; ring
  rw [hsin, hcos, hden, div_one, show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
    Real.rpow_neg hu0.le, Real.rpow_neg hu1.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul hu0.le]
  ring

/-- Row 14 (`simple:stableRatioBetaDensity`): pointwise agreement of
`lampertiSimpleDensity (1 / 2) 1` with `ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2)` on `ℝ`. -/
theorem lampertiSimpleDensity_half_one_eq_betaPDFReal (u : ℝ) :
    lampertiSimpleDensity (1 / 2) 1 u = ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u := by
  rw [← TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal u]
  by_cases hu : u ∈ Ioo 0 1
  · rw [TauCeti.Probability.arcsinePDFReal_of_mem hu,
      show 1 / (Real.pi * Real.sqrt (u * (1 - u))) = (Real.pi * Real.sqrt (u * (1 - u)))⁻¹ from
        one_div _]
    exact lampertiSimpleDensity_half_one_eq_inv_sqrt hu
  · rw [TauCeti.Probability.arcsinePDFReal_of_notMem hu, lampertiSimpleDensity_apply,
      ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]

/-- Row 14 (`simple:stableRatioBetaDensity`): on $(0, 1)$, `lampertiSimpleDensity (1 / 2) 1 u`
equals both `betaPDFReal (1 / 2) (1 / 2) u` and `(π * √(u * (1 - u)))⁻¹`. -/
theorem lampertiSimpleDensity_half_one {u : ℝ} (hu : u ∈ Ioo 0 1) :
    lampertiSimpleDensity (1 / 2) 1 u = ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u ∧
    lampertiSimpleDensity (1 / 2) 1 u = (Real.pi * Real.sqrt (u * (1 - u)))⁻¹ :=
  ⟨lampertiSimpleDensity_half_one_eq_betaPDFReal u, lampertiSimpleDensity_half_one_eq_inv_sqrt hu⟩

/-- Row 14 (`simple:stableRatioBetaDensity`): the law of $S_{1/2} / (S_{1/2} + S'_{1/2})$ equals
`ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)`. -/
theorem lampertiLaw_half_one_eq_betaMeasure :
    ((stableLaw (1 / 2) 1).prod (stableLaw (1 / 2) 1)).map (fun p : ℝ × ℝ ↦ p.1 / (p.1 + p.2)) =
      ProbabilityTheory.betaMeasure (1 / 2) (1 / 2) := by
  rw [lampertiLaw_eq_withDensity_simple (by norm_num) (by norm_num) one_pos,
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  simp_rw [lampertiSimpleDensity_half_one_eq_betaPDFReal]

/-- Row 14 (`simple:stableRatioBetaDensity`): Stieltjes transform of
`betaMeasure (1 / 2) (1 / 2)` equals $(s (1 + s))^{-1/2}$ for $s > 0$. -/
theorem stieltjes_betaMeasure_half {s : ℝ} (hs : 0 < s) :
    ∫ u, (s + u)⁻¹ ∂(ProbabilityTheory.betaMeasure (1 / 2) (1 / 2)) =
      (Real.sqrt (s * (1 + s)))⁻¹ := by
  rw [← lampertiLaw_half_one_eq_betaMeasure,
    lampertiLaw_eq_map (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) one_pos,
    stieltjes_lampertiLaw (by norm_num) (by norm_num) one_pos hs]
  have hs1 : 0 < 1 + s := by linarith
  have ha : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hb : 0 < Real.sqrt (1 + s) := Real.sqrt_pos.mpr hs1
  have hab : 0 < Real.sqrt s + Real.sqrt (1 + s) := add_pos ha hb
  rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num, Real.rpow_neg hs.le, Real.rpow_neg hs1.le,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_mul hs.le]
  field_simp [ha.ne', hb.ne', hab.ne']; ring

/-- Row 14 (`simple:stableRatioBetaDensity`): density integral form of the Stieltjes transform of
`betaPDFReal (1 / 2) (1 / 2)` on `(0, 1)` for $s > 0$. -/
theorem stieltjes_betaPDFReal_half {s : ℝ} (hs : 0 < s) :
    ∫ u in Ioo 0 1, (s + u)⁻¹ * ProbabilityTheory.betaPDFReal (1 / 2) (1 / 2) u =
      (Real.sqrt (s * (1 + s)))⁻¹ := by
  have h := TauCeti.Probability.integral_betaMeasure_eq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun u ↦ (s + u)⁻¹)
  rw [stieltjes_betaMeasure_half hs] at h
  rw [h, ← integral_indicator measurableSet_Ioo]; congr 1; ext u
  by_cases hu : u ∈ Ioo 0 1
  · rw [Set.indicator_of_mem hu, smul_eq_mul, mul_comm]
  · rw [Set.indicator_of_notMem hu, ← TauCeti.Probability.arcsinePDFReal_eq_betaPDFReal u,
      TauCeti.Probability.arcsinePDFReal_of_notMem hu, zero_smul]

end

end Papers.arxiv_2609_22952
