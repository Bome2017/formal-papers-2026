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
public import Papers.arxiv_2609_22952.BFRYContourKernel

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# BFRY Law, Ratio-Power Densities, Stieltjes Transforms, and Source Discrepancies

Formalizes Proposition 4 (`prop:stableRatioPowerDensity`), Proposition 6 (`prop:freeBFRYDensity`),
and Rows 10, 12, and 13 of Tables 1 and 2 in Sibisi and Sibisi, *Representation-free Densities of
Ratios and Powers of Stable Variables* (`arXiv:2609.22952`), under standard Lean axioms, together
with formal counterexamples and sharp repairs for local statement discrepancies in the preprint.

## Main declarations

* Prop 4 & Row 10: `bfryRatioPowerLaw`, `bfryRatioPowerDensity`,
  `bfryRatioPowerLaw_eq_withDensity`, `indepFun_bfryRatioPowerLaw`,
  `bfryRatioPowerDensity_eq_simple`, `stieltjes_bfryRatioPowerLaw_of_ne` / `_of_eq`, and
  discrepancy results `bfryRatioPowerLaw_stieltjes_ne_paper`,
  `bfryRatioPowerLaw_eq_mlRatio_pos_rpow`, `bfryRatioPowerLaw_ne_mlRatio_neg_rpow`,
  `bfryRatioPower_stieltjes_half_two_one`.
* Prop 6 & Rows 12–13: `bfryIntervalLaw`, `bfryIntervalDensity`, `bfryIntervalSimpleDensity`,
  `bfryIntervalLaw_eq_ratio`, `bfryIntervalLaw_one_eq_mittagRatio`,
  `bfryIntervalLaw_eq_withDensity`, `bfryIntervalDensity_eq_simple`,
  `stieltjes_bfryIntervalLaw_of_ne` / `_of_eq` / `_one`, and discrepancy results
  `bfryIntervalLaw_stieltjes_ne_paper`, `bfryIntervalLaw_stieltjes_half_two_one_contra`.

## Source correspondence

* `Stable_rv_Products_2026.tex`: Table 1 Rows 10, 12, 13
  (L644–653, L677–694), Table 2 Rows 10, 12, 13 (L769–805), `prop:stableRatioPowerDensity`
  (L1087–1188), `prop:freeBFRYDensity` (L1239–1280).
-/

public section
namespace Papers.arxiv_2609_22952
noncomputable section
open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Real Topology

/-! ### Private Helpers -/

private lemma ae_Ioi_of_Iic_zero {F : Measure ℝ} (hF0 : F (Iic 0) = 0) : ∀ᵐ u ∂F, u ∈ Ioi 0 :=
  ae_iff.mpr <| (show {u : ℝ | ¬ u ∈ Ioi 0} = Iic 0 by ext u; simp) ▸ hF0

private lemma prod_ae_pos {μ ν : Measure ℝ} [SFinite ν] (hμ : μ (Iic 0) = 0)
    (hν : ν (Iic 0) = 0) : ∀ᵐ p : ℝ × ℝ ∂(μ.prod ν), 0 < p.1 ∧ 0 < p.2 := by
  have hsub : (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))ᶜ ⊆ Iic 0 ×ˢ univ ∪ univ ×ˢ Iic 0 := fun p hp ↦ by
    simp only [mem_compl_iff, mem_prod, mem_Ioi, not_and, not_lt] at hp
    exact (le_or_gt p.1 0).elim (fun h ↦ Or.inl ⟨h, mem_univ _⟩) fun h ↦ Or.inr ⟨mem_univ _, hp h⟩
  filter_upwards [ae_iff.mpr (measure_mono_null hsub (measure_union_null
    (by rw [Measure.prod_prod, hμ, zero_mul]) (by rw [Measure.prod_prod, hν, mul_zero])))]
    with p hp using by simpa [mem_Ioi] using hp

private lemma rpow_two_mul_eq {t α : ℝ} (ht : 0 < t) : t ^ (2 * α) = (t ^ α) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; congr 1; ring

private lemma rpow_one_div_rpow {a p : ℝ} (ha : 0 < a) (hp : p ≠ 0) : (a ^ (1 / p)) ^ p = a := by
  rw [← Real.rpow_mul ha.le, one_div_mul_cancel hp, Real.rpow_one]

private lemma bfryQuad_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < x ^ 2 - 2 * x * Real.cos (Real.pi * α) + 1 :=
  by nlinarith [Real.sin_sq_add_cos_sq (Real.pi * α), sq_nonneg (x - Real.cos (Real.pi * α)),
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1))]

private lemma hασ_one_sub_one {α w : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw : 0 < w) :
    hασ (1 - α) (1 - α) w 1 = (Real.sin (Real.pi * α) / Real.pi) * w /
      (w ^ 2 - 2 * w * Real.cos (Real.pi * α) + 1) := by
  rw [hαα_eq_simple (sub_pos.mpr hα1) (by linarith) hw one_pos]
  simp only [Real.one_rpow, mul_one]
  rw [show Real.pi * (1 - α) = Real.pi - Real.pi * α by ring, Real.sin_pi_sub, Real.cos_pi_sub]
  ring_nf

private lemma continuousOn_Ioi_eq_of_ae {f g : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    (hg : ContinuousOn g (Ioi 0)) (hae : f =ᵐ[volume] g) {t : ℝ} (ht : 0 < t) : f t = g t := by
  by_contra hne
  have hU : IsOpen {s ∈ Ioi (0 : ℝ) | f s ≠ g s} := isOpen_iff_mem_nhds.mpr fun s hs ↦ by
    filter_upwards [isOpen_Ioi.mem_nhds hs.1, ((hf.continuousAt (isOpen_Ioi.mem_nhds hs.1)).sub
      (hg.continuousAt (isOpen_Ioi.mem_nhds hs.1))).eventually_ne (sub_ne_zero.mpr hs.2)]
      with x h1 h2 using ⟨h1, mt sub_eq_zero.mpr h2⟩
  exact (hU.measure_pos volume ⟨t, ht, hne⟩).ne'
    (measure_mono_null (fun _ h ↦ h.2) (ae_iff.mp hae))

private lemma stableLaw_one_sub_scale {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    (stableLaw (1 - α) 1).map (fun s ↦ s * z ^ (1 / (1 - α))) = stableLaw (1 - α) z := by
  have hσ0 := sub_pos.mpr hα1
  have h := ProbabilityTheory.stableSubMeasure_map_scale (α := 2 * (1 - α)) (t := z)
    (by linarith) (by linarith) hz
  rw [show (2 : ℝ) / (2 * (1 - α)) = 1 / (1 - α) by field_simp [hσ0.ne']] at h
  rw [stableLaw_apply, stableLaw_apply, ← h]; congr 1; ext s; exact mul_comm s _

private lemma measurable_hασ_one {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Measurable (fun w : ℝ ↦ hασ (1 - α) (1 - α) w 1) := by
  have hσ0 : 0 < 1 - α := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  let _ := isProbabilityMeasure_mlLaw hσ0 hσ1 one_pos
  simp_rw [hασ_apply, productDensity_apply]
  exact ((show StronglyMeasurable (Function.uncurry fun w u : ℝ ↦ fα (1 - α) (w * u) 1) from
    ((measurable_uncurry_fα hσ0 hσ1).comp ((measurable_fst.mul measurable_snd).prodMk
      measurable_const)).stronglyMeasurable).integral_prod_right
    (ν := (mlLaw (1 - α) 1).restrict (Ioi 0))).measurable

private lemma withDensity_map_Ioi_to_Ioo_eq {f g φ ψ ψ' : ℝ → ℝ}
    (hf0 : ∀ t ≤ 0, f t = 0) (hg0 : ∀ u ∉ Ioo 0 1, g u = 0) (hφ_m : Measurable φ)
    (hφ_mem : ∀ t > 0, φ t ∈ Ioo 0 1) (hψ_pos : ∀ u ∈ Ioo 0 1, 0 < ψ u)
    (hψ_l : ∀ u ∈ Ioo 0 1, φ (ψ u) = u) (hψ_r : ∀ t > 0, ψ (φ t) = t)
    (hψ_d : ∀ u ∈ Ioo 0 1, HasDerivAt ψ (ψ' u) u)
    (heq : ∀ u ∈ Ioo 0 1, |ψ' u| * f (ψ u) = g u) :
    (volume.withDensity (fun t ↦ ENNReal.ofReal (f t))).map φ =
      volume.withDensity (fun u ↦ ENNReal.ofReal (g u)) := by
  have hres {h : ℝ → ℝ} {A S : Set ℝ} (hA : MeasurableSet A) (hS : MeasurableSet S)
      (hh0 : ∀ x ∉ A, h x = 0) :
      ∫⁻ x in S, ENNReal.ofReal (h x) = ∫⁻ x in A ∩ S, ENNReal.ofReal (h x) := by
    rw [← lintegral_add_compl (μ := volume.restrict S) (fun x ↦ ENNReal.ofReal (h x)) hA,
      Measure.restrict_restrict hA, Measure.restrict_restrict hA.compl,
      (setLIntegral_congr_fun (hA.compl.inter hS) (g := fun _ ↦ 0) fun x hx ↦ by
        rw [hh0 x hx.1, ENNReal.ofReal_zero]).trans lintegral_zero, add_zero]
  ext S hS; rw [Measure.map_apply hφ_m hS, withDensity_apply _ (hφ_m hS), withDensity_apply _ hS,
    hres measurableSet_Ioi (hφ_m hS) (fun t ht ↦ hf0 t (not_lt.mp ht)),
    hres measurableSet_Ioo hS hg0]
  have him : ψ '' (Ioo (0 : ℝ) 1 ∩ S) = Ioi 0 ∩ φ ⁻¹' S := Subset.antisymm
    (by rintro _ ⟨u, ⟨hu, huS⟩, rfl⟩; exact ⟨hψ_pos u hu, by change φ (ψ u) ∈ S; rwa [hψ_l u hu]⟩)
    (fun t ht ↦ ⟨φ t, ⟨hφ_mem t ht.1, ht.2⟩, hψ_r t ht.1⟩)
  rw [← him, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    (measurableSet_Ioo.inter hS) (fun u hu ↦ (hψ_d u hu.1).hasDerivWithinAt)
    fun a ha b hb hab ↦ by rw [← hψ_l a ha.1, hab, hψ_l b hb.1]]
  exact setLIntegral_congr_fun (measurableSet_Ioo.inter hS) fun u hu ↦ by
    rw [← ENNReal.ofReal_mul (abs_nonneg _), heq u hu.1]

private lemma integral_withDensity_support {f : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    (hm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfout : ∀ x ∉ S, f x = 0) (g : ℝ → ℝ) :
    ∫ x, g x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (f x)) = ∫ x in S, g x * f x := by
  rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator hS]
  congr 1; ext x; by_cases hx : x ∈ S
  · simp [hx, ENNReal.toReal_ofReal (hf0 x), smul_eq_mul, mul_comm]
  · simp [hx, hfout x hx]

private lemma prod_map_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ : Ω → ℝ} {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁]
    (hX₁ : AEMeasurable X₁ P) (hX₂ : AEMeasurable X₂ P) (hind : IndepFun X₁ X₂ P)
    (h₁ : P.map X₁ = ν₁) (h₂ : P.map X₂ = ν₂) (φ : ℝ × ℝ → ℝ) (hφ : Measurable φ) :
    P.map (fun ω ↦ φ (X₁ ω, X₂ ω)) = (ν₁.prod ν₂).map φ := by
  let _ : IsProbabilityMeasure P := ⟨by rw [← Set.preimage_univ (f := X₁),
    ← Measure.map_apply_of_aemeasurable hX₁ MeasurableSet.univ, h₁]; exact measure_univ⟩
  have hp := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hX₁ hX₂).mp hind
  rw [h₁, h₂] at hp; exact (AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable
    (hX₁.prodMk hX₂)).symm.trans (congrArg (Measure.map φ) hp)

private lemma prod_map_fst_mul {μ ν : Measure ℝ} [SFinite ν] (c : ℝ)
    (φ : ℝ × ℝ → ℝ) (hφ : Measurable φ) :
    ((μ.map (fun s ↦ s * c)).prod ν).map φ = (μ.prod ν).map (fun p ↦ φ (p.1 * c, p.2)) := by
  rw [← Measure.map_id (μ := ν), Measure.map_prod_map _ _ (by fun_prop) measurable_id,
    Measure.map_id, Measure.map_map hφ ((by fun_prop : Measurable fun s : ℝ ↦ s * c).prodMap
      measurable_id)]; rfl

private lemma rpow_mul_eq_one_iff {α z s : ℝ} (hα0 : 0 < α) (hz : 0 < z) (hs : 0 < s) :
    z ^ (1 / α) * s = 1 ↔ z * s ^ α = 1 :=
  ⟨fun h ↦ by have h1 := congrArg (· ^ α) h; rwa [Real.mul_rpow (Real.rpow_pos_of_pos hz _).le
      hs.le, rpow_one_div_rpow hz hα0.ne', Real.one_rpow] at h1,
   fun h ↦ by have h1 := congrArg (· ^ (1 / α)) h; rwa [Real.mul_rpow hz.le
      (Real.rpow_pos_of_pos hs _).le, ← Real.rpow_mul hs.le, mul_one_div_cancel hα0.ne',
      Real.rpow_one, Real.one_rpow] at h1⟩

/-! ### Proposition 4 and Row 10: Ratio-Power Law $(S_{1-\alpha;z}/S_{1-\alpha})^{-\beta}$ -/

/-- Law of $(S_{1-\alpha;z} / S_{1-\alpha})^{-\beta}$ (`0 < α < 1`, `0 < z`,
$\beta = (1 - \alpha)/\alpha$). -/
def bfryRatioPowerLaw (α z : ℝ) : Measure ℝ := ((stableLaw (1 - α) z).prod
  (stableLaw (1 - α) 1)).map (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-((1 - α) / α)))
/-- Definitional unfolding of `bfryRatioPowerLaw`. -/
lemma bfryRatioPowerLaw_def (α z : ℝ) : bfryRatioPowerLaw α z = ((stableLaw (1 - α) z).prod
    (stableLaw (1 - α) 1)).map (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-((1 - α) / α))) := by rfl
/-- Evaluation lemma for `bfryRatioPowerLaw`. -/
@[simp] lemma bfryRatioPowerLaw_apply (α z : ℝ) : bfryRatioPowerLaw α z =
    ((stableLaw (1 - α) z).prod (stableLaw (1 - α) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-((1 - α) / α))) := by rfl

/-- Representation-free density of `bfryRatioPowerLaw α z`:
$\frac{1}{\beta t} h_{1-\alpha, 1-\alpha}(1 \mid z t^\alpha)$ for $t > 0$ and $0$ otherwise. -/
def bfryRatioPowerDensity (α z t : ℝ) : ℝ :=
  if 0 < t then (((1 - α) / α) * t)⁻¹ * hασ (1 - α) (1 - α) (z * t ^ α) 1 else 0
/-- Definitional unfolding of `bfryRatioPowerDensity`. -/
lemma bfryRatioPowerDensity_def (α z t : ℝ) : bfryRatioPowerDensity α z t =
    if 0 < t then (((1 - α) / α) * t)⁻¹ * hασ (1 - α) (1 - α) (z * t ^ α) 1 else 0 := by rfl
/-- Evaluation lemma for `bfryRatioPowerDensity`. -/
@[simp] lemma bfryRatioPowerDensity_apply (α z t : ℝ) : bfryRatioPowerDensity α z t =
    if 0 < t then (((1 - α) / α) * t)⁻¹ * hασ (1 - α) (1 - α) (z * t ^ α) 1 else 0 := by rfl

/-- `bfryRatioPowerLaw α z` is a probability measure for `0 < α < 1`. -/
lemma isProbabilityMeasure_bfryRatioPowerLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    IsProbabilityMeasure (bfryRatioPowerLaw α z) := by
  let _ := isProbabilityMeasure_stableLaw (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1) z
  let _ := isProbabilityMeasure_stableLaw (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1) 1
  rw [bfryRatioPowerLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- Nonnegativity of `bfryRatioPowerDensity`. -/
lemma bfryRatioPowerDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z t : ℝ) :
    0 ≤ bfryRatioPowerDensity α z t := by
  rw [bfryRatioPowerDensity_apply]; split_ifs
  · have := sub_pos.mpr hα1; exact mul_nonneg (by positivity) (hασ_nonneg _ _ _ _)
  · exact le_rfl

/-- Measurability of `t ↦ bfryRatioPowerDensity α z t`. -/
@[fun_prop] lemma measurable_bfryRatioPowerDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (z : ℝ) : Measurable (bfryRatioPowerDensity α z) := by
  rw [funext (bfryRatioPowerDensity_apply α z)]
  exact Measurable.ite measurableSet_Ioi ((measurable_const.mul measurable_id).inv.mul
    ((measurable_hασ_one hα0 hα1).comp (measurable_const.mul (measurable_id.pow_const α))))
    measurable_const

/-- Proposition 4 (`prop:stableRatioPowerDensity`, `eq:stableRatioPowerDensity`): Lebesgue density
representation of `bfryRatioPowerLaw α z`. -/
theorem bfryRatioPowerLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryRatioPowerLaw α z =
      volume.withDensity (fun t ↦ ENNReal.ofReal (bfryRatioPowerDensity α z t)) := by
  have hσ0 := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  have hmap : bfryRatioPowerLaw α z =
      (stableMLProductLaw (1 - α) (1 - α) z).map (fun t ↦ t ^ (-((1 - α) / α))) := by
    rw [bfryRatioPowerLaw_apply, ← stableMLProductLaw_self_eq_ratio hσ0 hσ1 hz,
      Measure.map_map (by fun_prop) (by fun_prop)]; rfl
  rw [hmap, stableMLProductPowerLaw_eq_withDensity hσ0 hσ1 hσ0 hσ1 hz (div_pos hσ0 hα0)]
  have h1 : (1 - α) / ((1 - α) / α) = α := by field_simp [hσ0.ne', hα0.ne']
  congr 1; ext t; simp [bfryRatioPowerDensity_apply, h1]

/-- `bfryRatioPowerLaw α z` gives zero mass to `(-∞, 0]`. -/
lemma bfryRatioPowerLaw_Iic_zero {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryRatioPowerLaw α z (Iic 0) = 0 := by
  rw [bfryRatioPowerLaw_eq_withDensity hα0 hα1 hz, withDensity_apply _ measurableSet_Iic]
  exact (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun t ht ↦ by
    simp [bfryRatioPowerDensity_apply, not_lt.mpr ht]).trans lintegral_zero

/-- Expectation against `bfryRatioPowerLaw α z` as an integral on `(0, ∞)`. -/
lemma integral_bfryRatioPowerLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (g : ℝ → ℝ) :
    ∫ t, g t ∂(bfryRatioPowerLaw α z) = ∫ t in Ioi 0, g t * bfryRatioPowerDensity α z t := by
  rw [bfryRatioPowerLaw_eq_withDensity hα0 hα1 hz]
  exact integral_withDensity_support measurableSet_Ioi
    (measurable_bfryRatioPowerDensity hα0 hα1 z) (bfryRatioPowerDensity_nonneg hα0 hα1 z)
    (fun t ht ↦ by simp [bfryRatioPowerDensity_apply, mem_Ioi.not.mp ht]) g

/-- Distributional identity for independent stable variables $S_1 \sim S_{1-\alpha;z}$ and
$S_2 \sim S_{1-\alpha}$: $(S_1 / S_2)^{-(1-\alpha)/\alpha}$ has law `bfryRatioPowerLaw α z`. -/
theorem indepFun_bfryRatioPowerLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z : ℝ} {S₁ S₂ : Ω → ℝ} (hS₁ : AEMeasurable S₁ P) (hS₂ : AEMeasurable S₂ P)
    (hind : IndepFun S₁ S₂ P) (hS₁_law : P.map S₁ = stableLaw (1 - α) z)
    (hS₂_law : P.map S₂ = stableLaw (1 - α) 1) (hα0 : 0 < α) (hα1 : α < 1) :
    P.map (fun ω ↦ (S₁ ω / S₂ ω) ^ (-((1 - α) / α))) = bfryRatioPowerLaw α z := by
  have _ := isProbabilityMeasure_stableLaw (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1) z
  rw [bfryRatioPowerLaw_apply]; exact prod_map_of_indepFun hS₁ hS₂ hind hS₁_law hS₂_law
    (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-((1 - α) / α))) (by fun_prop)

/-- Table 2 Row 10 (`simple:stableRatioPower3`): simple explicit density of
`bfryRatioPowerLaw α z` for $t > 0$. -/
theorem bfryRatioPowerDensity_eq_simple {α z t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (ht : 0 < t) : bfryRatioPowerDensity α z t =
      (Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) * (z * t ^ (α - 1)) /
        (z ^ 2 * t ^ (2 * α) - 2 * z * t ^ α * Real.cos (Real.pi * α) + 1) := by
  rw [bfryRatioPowerDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ht)),
    hασ_one_sub_one hα0 hα1 (mul_pos hz (Real.rpow_pos_of_pos ht α)), mul_pow,
    ← rpow_two_mul_eq ht, Real.rpow_sub ht, Real.rpow_one]
  have hden : z ^ 2 * t ^ (2 * α) - 2 * z * t ^ α * Real.cos (Real.pi * α) + 1 ≠ 0 := by
    have hq := bfryQuad_pos hα0 hα1 (z * t ^ α); rw [mul_pow, ← rpow_two_mul_eq ht] at hq; linarith
  field_simp [hα0.ne', (sub_pos.mpr hα1).ne', ht.ne', Real.pi_pos.ne', hden]

private lemma stieltjes_bfryRatioPowerDensity_eq_kernel {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) :
    ∫ t in Ioi 0, (s + t)⁻¹ * bfryRatioPowerDensity α z t = (z ^ (1 / α) / ((1 - α) / α)) *
      ∫ w in Ioi 0, bfryKernelIntegrand α (z ^ (1 / α) * s) w := by
  set c : ℝ := z ^ (1 / α); have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hcα : c ^ α = z := rpow_one_div_rpow hz hα0.ne'
  have hrew : ∫ t in Ioi 0, (s + t)⁻¹ * bfryRatioPowerDensity α z t =
      (c ^ 2 / ((1 - α) / α)) * ∫ t in Ioi 0, bfryKernelIntegrand α (c * s) (t * c) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hw := mul_pos ht hc
    have hden : (t * c) ^ (2 * α) - 2 * (t * c) ^ α * Real.cos (Real.pi * α) + 1 ≠ 0 := by
      have hq := bfryQuad_pos hα0 hα1 ((t * c) ^ α); rw [← rpow_two_mul_eq hw] at hq; exact hq.ne'
    rw [bfryRatioPowerDensity_eq_simple hα0 hα1 hz ht, bfryKernelIntegrand_apply, mul_assoc 2 z,
      show z * t ^ α = (t * c) ^ α by rw [Real.mul_rpow ht.le hc.le, hcα, mul_comm],
      show z ^ 2 * t ^ (2 * α) = (t * c) ^ (2 * α) by
        rw [Real.mul_rpow ht.le hc.le, rpow_two_mul_eq hc, hcα, mul_comm (t ^ (2 * α))],
      show z * t ^ (α - 1) = c * (t * c) ^ (α - 1) by
        rw [Real.mul_rpow ht.le hc.le, Real.rpow_sub hc, Real.rpow_one, hcα]; field_simp [hc.ne'],
      show s + t = c⁻¹ * (c * s + t * c) by field_simp [hc.ne']]
    field_simp [hc.ne', (add_pos (mul_pos hc hs) hw).ne', (div_pos (sub_pos.mpr hα1) hα0).ne',
      Real.pi_pos.ne', hden]
  have hchg := MeasureTheory.integral_comp_mul_right_Ioi (bfryKernelIntegrand α (c * s)) 0 hc
  simp only [zero_mul, smul_eq_mul] at hchg; rw [hrew, hchg, ← mul_assoc]
  congr 1; field_simp [hc.ne', hα0.ne', (sub_pos.mpr hα1).ne']

/-- Exact Stieltjes transform of `bfryRatioPowerDensity α z` on `(0, ∞)` when
$z s^\alpha \ne 1$. -/
theorem stieltjes_bfryRatioPowerDensity_of_ne {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (hne : z * s ^ α ≠ 1) :
    ∫ t in Ioi 0, (s + t)⁻¹ * bfryRatioPowerDensity α z t =
      ((1 - α) / α)⁻¹ * (z * s ^ (α - 1) / (1 - z * s ^ α)) +
        ((1 - α) * (s - z ^ (-(1 / α))))⁻¹ := by
  set c : ℝ := z ^ (1 / α); have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hcα : c ^ α = z := rpow_one_div_rpow hz hα0.ne'
  have hne_cs : c * s ≠ 1 := mt (rpow_mul_eq_one_iff hα0 hz hs).mp hne
  rw [stieltjes_bfryRatioPowerDensity_eq_kernel hα0 hα1 hz hs,
    bfryKernelIntegral_eq hα0 hα1 (mul_pos hc hs) hne_cs,
    show (c * s) ^ α = z * s ^ α by rw [Real.mul_rpow hc.le hs.le, hcα],
    show (c * s) ^ (α - 1) = c⁻¹ * (z * s ^ (α - 1)) by
      rw [Real.mul_rpow hc.le hs.le, Real.rpow_sub hc, Real.rpow_one, hcα]; ring,
    show z ^ (-(1 / α)) = c⁻¹ by dsimp [c]; rw [Real.rpow_neg hz.le], mul_add]
  have hsc : s - c⁻¹ ≠ 0 := fun h ↦ hne_cs (by rw [sub_eq_zero.mp h, mul_inv_cancel₀ hc.ne'])
  congr 1 <;> field_simp [hc.ne', hα0.ne', (sub_pos.mpr hα1).ne', sub_ne_zero.mpr hne.symm,
    sub_ne_zero.mpr hne_cs, hsc] <;> ring

/-- Exact Stieltjes transform of `bfryRatioPowerLaw α z` when $z s^\alpha \ne 1$. -/
theorem stieltjes_bfryRatioPowerLaw_of_ne {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (hne : z * s ^ α ≠ 1) : ∫ t, (s + t)⁻¹ ∂(bfryRatioPowerLaw α z) =
      ((1 - α) / α)⁻¹ * (z * s ^ (α - 1) / (1 - z * s ^ α)) +
        ((1 - α) * (s - z ^ (-(1 / α))))⁻¹ := (integral_bfryRatioPowerLaw_eq hα0 hα1 hz _).trans
  (stieltjes_bfryRatioPowerDensity_of_ne hα0 hα1 hz hs hne)

/-- Exact Stieltjes transform of `bfryRatioPowerDensity α z` on `(0, ∞)` at $z s^\alpha = 1$. -/
theorem stieltjes_bfryRatioPowerDensity_of_eq {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (heq : z * s ^ α = 1) :
    ∫ t in Ioi 0, (s + t)⁻¹ * bfryRatioPowerDensity α z t = z ^ (1 / α) / 2 := by
  rw [stieltjes_bfryRatioPowerDensity_eq_kernel hα0 hα1 hz hs,
    (rpow_mul_eq_one_iff hα0 hz hs).mpr heq, bfryKernelIntegral_one hα0 hα1]
  field_simp [hα0.ne', (sub_pos.mpr hα1).ne']

/-- Exact Stieltjes transform of `bfryRatioPowerDensity α z` at $z s^\alpha = 1$, equal to
$(2 s)^{-1}$. -/
theorem stieltjes_bfryRatioPowerDensity_of_eq_inv {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (heq : z * s ^ α = 1) :
    ∫ t in Ioi 0, (s + t)⁻¹ * bfryRatioPowerDensity α z t = (2 * s)⁻¹ := by
  rw [stieltjes_bfryRatioPowerDensity_of_eq hα0 hα1 hz hs heq]
  have hcs := (rpow_mul_eq_one_iff hα0 hz hs).mpr heq; field_simp [hs.ne']; linarith

/-- Exact Stieltjes transform of `bfryRatioPowerLaw α z` at $z s^\alpha = 1$, equal to
$z^{1/\alpha} / 2$. -/
theorem stieltjes_bfryRatioPowerLaw_of_eq {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (heq : z * s ^ α = 1) :
    ∫ t, (s + t)⁻¹ ∂(bfryRatioPowerLaw α z) = z ^ (1 / α) / 2 :=
  (integral_bfryRatioPowerLaw_eq hα0 hα1 hz _).trans
    (stieltjes_bfryRatioPowerDensity_of_eq hα0 hα1 hz hs heq)

/-- Exact Stieltjes transform of `bfryRatioPowerLaw α z` at $z s^\alpha = 1$, equal to
$(2 s)^{-1}$. -/
theorem stieltjes_bfryRatioPowerLaw_of_eq_inv {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (heq : z * s ^ α = 1) :
    ∫ t, (s + t)⁻¹ ∂(bfryRatioPowerLaw α z) = (2 * s)⁻¹ :=
  (integral_bfryRatioPowerLaw_eq hα0 hα1 hz _).trans
    (stieltjes_bfryRatioPowerDensity_of_eq_inv hα0 hα1 hz hs heq)

/-! ### Discrepancies and Sharp Repairs on Row 10 and Proposition 4 -/

/-- Discrepancy between the true Stieltjes transform of `bfryRatioPowerLaw α z` and
`eq:stableRatioPowerST` when $z s^\alpha \ne 1$. -/
theorem bfryRatioPowerLaw_stieltjes_sub_paper {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (hne : z * s ^ α ≠ 1) : ∫ t, (s + t)⁻¹ ∂(bfryRatioPowerLaw α z) -
      ((1 - α) / α)⁻¹ * (z * s ^ (α - 1) / (1 - z * s ^ α)) =
        ((1 - α) * (s - z ^ (-(1 / α))))⁻¹ := by
  rw [stieltjes_bfryRatioPowerLaw_of_ne hα0 hα1 hz hs hne]; ring

/-- Discrepancy on Proposition 4 (`eq:stableRatioPowerST` L1094–1097, Table 1 L652, Table 2 L775):
the analytically continued expression differs from the true Stieltjes transform for all
`0 < α < 1`, `0 < z`, `0 < s`. -/
theorem bfryRatioPowerLaw_stieltjes_ne_paper {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) : ∫ t, (s + t)⁻¹ ∂(bfryRatioPowerLaw α z) ≠
      ((1 - α) / α)⁻¹ * (z * s ^ (α - 1) / (1 - z * s ^ α)) := by
  by_cases heq : z * s ^ α = 1
  · rw [stieltjes_bfryRatioPowerLaw_of_eq hα0 hα1 hz hs heq, heq, sub_self, div_zero, mul_zero]
    exact (div_pos (Real.rpow_pos_of_pos hz _) two_pos).ne'
  · intro h; have hd := bfryRatioPowerLaw_stieltjes_sub_paper hα0 hα1 hz hs heq
    rw [h, sub_self] at hd
    exact inv_ne_zero (mul_ne_zero (sub_pos.mpr hα1).ne' fun h0 ↦ heq <|
      (rpow_mul_eq_one_iff hα0 hz hs).mp (by rw [sub_eq_zero.mp h0, Real.rpow_neg hz.le,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hz _).ne'])) hd.symm

/-- Sharp repair for Table 1/2 Row 10 (L648, L772): with exponent $+1/\alpha$,
$(M_{1-\alpha;z} / M_{1-\alpha})^{1/\alpha} \stackrel{d}{=}$ `bfryRatioPowerLaw α z`. -/
theorem bfryRatioPowerLaw_eq_mlRatio_pos_rpow {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryRatioPowerLaw α z = ((mlLaw (1 - α) z).prod (mlLaw (1 - α) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (1 / α)) := by
  have hσ0 := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 z
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 1
  have hm : Measurable (fun t : ℝ ↦ t ^ (-(1 - α))) := measurable_id.pow_const _
  rw [mlLaw_apply, mlLaw_apply, Measure.map_prod_map _ _ hm hm,
    Measure.map_map (by fun_prop) (hm.prodMap hm), bfryRatioPowerLaw_apply]
  refine Measure.map_congr ?_; filter_upwards [prod_ae_pos (stableLaw_Iic_zero hσ0 hσ1 hz)
    (stableLaw_Iic_zero hσ0 hσ1 one_pos)] with p hp
  dsimp only [Function.comp_apply, Prod.map]; rw [← Real.div_rpow hp.1.le hp.2.le,
    ← Real.rpow_mul (div_pos hp.1 hp.2).le, show -(1 - α) * (1 / α) = -((1 - α) / α) by ring]

/-- Law of the paper's Row 10 expression with exponent $-1/\alpha$:
$(M_{1-\alpha;z} / M_{1-\alpha})^{-1/\alpha} \stackrel{d}{=}$ `bfryRatioPowerLaw α z⁻¹`. -/
theorem mlRatio_neg_rpow_eq_bfryRatioPowerLaw_inv {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) : ((mlLaw (1 - α) z).prod (mlLaw (1 - α) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-(1 / α))) = bfryRatioPowerLaw α z⁻¹ := by
  have hσ0 := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 z
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 1
  set c : ℝ := z ^ (1 / (1 - α)); have hc : 0 < c := Real.rpow_pos_of_pos hz _
  have hm : Measurable (fun t : ℝ ↦ t ^ (-(1 - α))) := measurable_id.pow_const _
  rw [mlLaw_apply, mlLaw_apply, Measure.map_prod_map _ _ hm hm,
    Measure.map_map (by fun_prop) (hm.prodMap hm), (stableLaw_one_sub_scale hα0 hα1 hz).symm,
    prod_map_fst_mul c _ (by fun_prop),
    ← Measure.prod_swap (μ := stableLaw (1 - α) 1) (ν := stableLaw (1 - α) 1),
    Measure.map_map (by fun_prop) measurable_swap, bfryRatioPowerLaw_apply,
    ← stableLaw_one_sub_scale hα0 hα1 (inv_pos.mpr hz), Real.inv_rpow hz.le,
    prod_map_fst_mul c⁻¹ _ (by fun_prop)]
  refine Measure.map_congr ?_; filter_upwards [prod_ae_pos (stableLaw_Iic_zero hσ0 hσ1 one_pos)
    (stableLaw_Iic_zero hσ0 hσ1 one_pos)] with p hp
  dsimp only [Function.comp_apply, Prod.map, Prod.swap]
  have hd := mul_pos hp.2 hc
  rw [← Real.div_rpow hd.le hp.1.le, ← Real.rpow_mul (div_pos hd hp.1).le,
    show -(1 - α) * -(1 / α) = (1 - α) / α by ring, ← inv_div p.1 (p.2 * c),
    Real.inv_rpow (div_pos hp.1 hd).le, ← Real.rpow_neg (div_pos hp.1 hd).le,
    show p.1 / (p.2 * c) = p.1 * c⁻¹ / p.2 by field_simp [hc.ne', hp.2.ne']]

/-- Discrepancy on Table 1/2 Row 10 (L648, L772): the exponent `-1/α` on `M_{1-α;z}/M_{1-α}` fails
whenever `z ≠ 1`. -/
theorem bfryRatioPowerLaw_ne_mlRatio_neg_rpow {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hz1 : z ≠ 1) :
    bfryRatioPowerLaw α z ≠ ((mlLaw (1 - α) z).prod (mlLaw (1 - α) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-(1 / α))) := by
  intro heq
  rw [mlRatio_neg_rpow_eq_bfryRatioPowerLaw_inv hα0 hα1 hz, bfryRatioPowerLaw_eq_withDensity
    hα0 hα1 hz, bfryRatioPowerLaw_eq_withDensity hα0 hα1 (inv_pos.mpr hz)] at heq
  have hae := ((withDensity_eq_iff_of_sigmaFinite
    (measurable_bfryRatioPowerDensity hα0 hα1 z).ennreal_ofReal.aemeasurable
    (measurable_bfryRatioPowerDensity hα0 hα1 z⁻¹).ennreal_ofReal.aemeasurable).mp heq).mono
    fun t ht ↦ (ENNReal.ofReal_eq_ofReal_iff (bfryRatioPowerDensity_nonneg hα0 hα1 z t)
      (bfryRatioPowerDensity_nonneg hα0 hα1 z⁻¹ t)).mp ht
  have hcont (w : ℝ) (hw : 0 < w) : ContinuousOn (bfryRatioPowerDensity α w) (Ioi 0) := by
    have hrp (p : ℝ) : ContinuousOn (fun t : ℝ ↦ t ^ p) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun _ ht ↦ Or.inl ht.ne'
    refine (ContinuousOn.div (continuousOn_const.mul (continuousOn_const.mul (hrp (α - 1))))
      (((continuousOn_const.mul (hrp (2 * α))).sub ((continuousOn_const.mul
        (hrp α)).mul continuousOn_const)).add continuousOn_const) fun t ht ↦ ?_).congr
      fun t ht ↦ bfryRatioPowerDensity_eq_simple hα0 hα1 hw ht
    have hq := bfryQuad_pos hα0 hα1 (w * t ^ α); rw [mul_pow, ← rpow_two_mul_eq ht] at hq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; linarith
  set t₀ : ℝ := (2 : ℝ) ^ (1 / α); have ht₀ : 0 < t₀ := Real.rpow_pos_of_pos two_pos _
  have htα : t₀ ^ α = 2 := rpow_one_div_rpow two_pos hα0.ne'
  have hpt := continuousOn_Ioi_eq_of_ae (hcont z hz) (hcont z⁻¹ (inv_pos.mpr hz)) hae ht₀
  rw [bfryRatioPowerDensity_eq_simple hα0 hα1 hz ht₀, bfryRatioPowerDensity_eq_simple hα0 hα1
    (inv_pos.mpr hz) ht₀, htα, show t₀ ^ (2 * α) = 4 by rw [rpow_two_mul_eq ht₀, htα]; norm_num]
    at hpt
  have hconst : Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α)) * t₀ ^ (α - 1) ≠ 0 := by
    have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hα0)
      (mul_lt_of_lt_one_right Real.pi_pos hα1); have := sub_pos.mpr hα1; positivity
  have hrat : z / (z ^ 2 * 4 - 2 * z * 2 * Real.cos (Real.pi * α) + 1) =
      z⁻¹ / ((z⁻¹) ^ 2 * 4 - 2 * z⁻¹ * 2 * Real.cos (Real.pi * α) + 1) :=
    mul_left_cancel₀ hconst (by convert hpt using 1 <;> ring)
  rw [div_eq_div_iff (by have := bfryQuad_pos hα0 hα1 (z * 2); linarith)
    (by have := bfryQuad_pos hα0 hα1 (z⁻¹ * 2); linarith)] at hrat
  field_simp [hz.ne'] at hrat
  exact hz1 ((sq_eq_one_iff.mp (by nlinarith : z ^ 2 = 1)).resolve_right (by linarith))

/-- Concrete witness at $\alpha = 1/2, z = 2, s = 1$ distinguishing $(S_{1/2;2}/S_{1/2})^{-1}$
(Stieltjes value $2/3$) from $(M_{1/2;2}/M_{1/2})^{-2}$ (Stieltjes value $1/3$). -/
theorem bfryRatioPower_stieltjes_half_two_one :
    ∫ t, (1 + t)⁻¹ ∂(bfryRatioPowerLaw (1 / 2) 2) = 2 / 3 ∧
    ∫ t, (1 + t)⁻¹ ∂(((mlLaw (1 - 1 / 2) 2).prod (mlLaw (1 - 1 / 2) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-(1 / (1 / 2 : ℝ))))) = 1 / 3 ∧
    ∫ t, (1 + t)⁻¹ ∂(bfryRatioPowerLaw (1 / 2) 2) ≠
      ∫ t, (1 + t)⁻¹ ∂(((mlLaw (1 - 1 / 2) 2).prod (mlLaw (1 - 1 / 2) 1)).map
        (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-(1 / (1 / 2 : ℝ))))) := by
  have h2 : (2 : ℝ) ^ (-(1 / (1 / 2 : ℝ))) = 1 / 4 := by
    rw [show -(1 / (1 / 2 : ℝ)) = (-2 : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_two]; norm_num
  have h1 : ∫ t, (1 + t)⁻¹ ∂(bfryRatioPowerLaw (1 / 2) 2) = 2 / 3 := by
    rw [stieltjes_bfryRatioPowerLaw_of_ne (by norm_num) (by norm_num) (by norm_num) one_pos
      (by norm_num), Real.one_rpow, h2]; norm_num
  have h3 : ∫ t, (1 + t)⁻¹ ∂(((mlLaw (1 - 1 / 2) 2).prod (mlLaw (1 - 1 / 2) 1)).map
      (fun p : ℝ × ℝ ↦ (p.1 / p.2) ^ (-(1 / (1 / 2 : ℝ))))) = 1 / 3 := by
    rw [mlRatio_neg_rpow_eq_bfryRatioPowerLaw_inv (by norm_num) (by norm_num) (by norm_num),
      stieltjes_bfryRatioPowerLaw_of_ne (by norm_num) (by norm_num) (by norm_num) one_pos
        (by norm_num), Real.one_rpow, Real.inv_rpow zero_le_two, h2]; norm_num
  exact ⟨h1, h3, by rw [h1, h3]; norm_num⟩

/-! ### Proposition 6 and Rows 12–13: BFRY Interval Law on `(0, 1)` -/

/-- Law of $U = (1 + (S_{1-\alpha;z} / S_{1-\alpha})^{-\beta})^{-1}$ on $(0, 1)$. -/
def bfryIntervalLaw (α z : ℝ) : Measure ℝ := (bfryRatioPowerLaw α z).map (fun t ↦ (1 + t)⁻¹)
/-- Definitional unfolding of `bfryIntervalLaw`. -/
lemma bfryIntervalLaw_def (α z : ℝ) :
    bfryIntervalLaw α z = (bfryRatioPowerLaw α z).map (fun t ↦ (1 + t)⁻¹) := by rfl
/-- Evaluation lemma for `bfryIntervalLaw`. -/
@[simp] lemma bfryIntervalLaw_apply (α z : ℝ) :
    bfryIntervalLaw α z = (bfryRatioPowerLaw α z).map (fun t ↦ (1 + t)⁻¹) := by rfl

/-- Representation-free density of `bfryIntervalLaw α z` on $(0, 1)$:
$\frac{1}{\beta u (1 - u)} h_{1-\alpha, 1-\alpha}(1 \mid z ((1 - u) / u)^\alpha)$ on $(0, 1)$ and
$0$ elsewhere. -/
def bfryIntervalDensity (α z u : ℝ) : ℝ := if u ∈ Ioo 0 1 then (((1 - α) / α) * u * (1 - u))⁻¹ *
  hασ (1 - α) (1 - α) (z * ((1 - u) / u) ^ α) 1 else 0
/-- Definitional unfolding of `bfryIntervalDensity`. -/
lemma bfryIntervalDensity_def (α z u : ℝ) : bfryIntervalDensity α z u = if u ∈ Ioo 0 1 then
    (((1 - α) / α) * u * (1 - u))⁻¹ * hασ (1 - α) (1 - α) (z * ((1 - u) / u) ^ α) 1 else 0 := by rfl
/-- Evaluation lemma for `bfryIntervalDensity`. -/
@[simp] lemma bfryIntervalDensity_apply (α z u : ℝ) : bfryIntervalDensity α z u =
    if u ∈ Ioo 0 1 then (((1 - α) / α) * u * (1 - u))⁻¹ *
      hασ (1 - α) (1 - α) (z * ((1 - u) / u) ^ α) 1 else 0 := by rfl

/-- Simple explicit density of `bfryIntervalLaw α z` on $(0, 1)$ (Table 2 Row 12). -/
def bfryIntervalSimpleDensity (α z u : ℝ) : ℝ :=
  if u ∈ Ioo 0 1 then (Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) *
    (z * (1 - u) ^ (α - 1) * u ^ (α - 1)) / (u ^ (2 * α) - 2 * z * (1 - u) ^ α * u ^ α *
      Real.cos (Real.pi * α) + z ^ 2 * (1 - u) ^ (2 * α)) else 0
/-- Definitional unfolding of `bfryIntervalSimpleDensity`. -/
lemma bfryIntervalSimpleDensity_def (α z u : ℝ) : bfryIntervalSimpleDensity α z u =
    if u ∈ Ioo 0 1 then (Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) *
      (z * (1 - u) ^ (α - 1) * u ^ (α - 1)) / (u ^ (2 * α) - 2 * z * (1 - u) ^ α * u ^ α *
        Real.cos (Real.pi * α) + z ^ 2 * (1 - u) ^ (2 * α)) else 0 := by rfl
/-- Evaluation lemma for `bfryIntervalSimpleDensity`. -/
@[simp] lemma bfryIntervalSimpleDensity_apply (α z u : ℝ) : bfryIntervalSimpleDensity α z u =
    if u ∈ Ioo 0 1 then (Real.sin (Real.pi * α) / (Real.pi * ((1 - α) / α))) *
      (z * (1 - u) ^ (α - 1) * u ^ (α - 1)) / (u ^ (2 * α) - 2 * z * (1 - u) ^ α * u ^ α *
        Real.cos (Real.pi * α) + z ^ 2 * (1 - u) ^ (2 * α)) else 0 := by rfl

/-- `bfryIntervalLaw α z` is a probability measure for `0 < α < 1`. -/
lemma isProbabilityMeasure_bfryIntervalLaw {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    IsProbabilityMeasure (bfryIntervalLaw α z) := by
  let _ := isProbabilityMeasure_bfryRatioPowerLaw hα0 hα1 z; rw [bfryIntervalLaw_apply]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

/-- `bfryIntervalLaw α z` assigns zero mass to `(0, 1)ᶜ`. -/
lemma bfryIntervalLaw_compl_Ioo {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryIntervalLaw α z (Ioo 0 1)ᶜ = 0 := by
  rw [bfryIntervalLaw_apply, Measure.map_apply (by fun_prop) measurableSet_Ioo.compl]
  exact measure_mono_null (fun t ht ↦ not_lt.mp fun ht0 ↦ ht
    ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩)
    (bfryRatioPowerLaw_Iic_zero hα0 hα1 hz)

/-- `bfryIntervalLaw α z` assigns unit mass to `(0, 1)`. -/
lemma bfryIntervalLaw_Ioo {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryIntervalLaw α z (Ioo 0 1) = 1 := let _ := isProbabilityMeasure_bfryIntervalLaw hα0 hα1 z
  (prob_compl_eq_zero_iff (μ := bfryIntervalLaw α z) measurableSet_Ioo).mp
    (bfryIntervalLaw_compl_Ioo hα0 hα1 hz)

/-- Nonnegativity of `bfryIntervalDensity`. -/
lemma bfryIntervalDensity_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z u : ℝ) :
    0 ≤ bfryIntervalDensity α z u := by
  rw [bfryIntervalDensity_apply]; split_ifs with hu
  · have := sub_pos.mpr hα1; have := hu.1; have := sub_pos.mpr hu.2
    exact mul_nonneg (by positivity) (hασ_nonneg _ _ _ _)
  · exact le_rfl

/-- Measurability of `u ↦ bfryIntervalDensity α z u`. -/
@[fun_prop] lemma measurable_bfryIntervalDensity {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (z : ℝ) :
    Measurable (bfryIntervalDensity α z) := by
  rw [funext (bfryIntervalDensity_apply α z)]
  exact Measurable.ite measurableSet_Ioo (((measurable_const.mul measurable_id).mul
    (measurable_const.sub measurable_id)).inv.mul ((measurable_hασ_one hα0 hα1).comp
      (measurable_const.mul (((measurable_const.sub measurable_id).div measurable_id).pow_const
        α)))) measurable_const

/-- Table 1 Row 12 (`free:stableRatioPower[0,1]`): ratio expression
$S_{1-\alpha}^{-\beta} / (S_{1-\alpha}^{-\beta} + S_{1-\alpha;z}^{-\beta})$. -/
theorem bfryIntervalLaw_eq_ratio {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryIntervalLaw α z = ((stableLaw (1 - α) 1).prod (stableLaw (1 - α) z)).map (fun p : ℝ × ℝ ↦
      p.1 ^ (-((1 - α) / α)) / (p.1 ^ (-((1 - α) / α)) + p.2 ^ (-((1 - α) / α)))) := by
  have hσ0 := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 z
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 1
  rw [bfryIntervalLaw_apply, bfryRatioPowerLaw_apply, Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.prod_swap (μ := stableLaw (1 - α) 1) (ν := stableLaw (1 - α) z),
    Measure.map_map (by fun_prop) measurable_swap]
  refine Measure.map_congr ?_; filter_upwards [prod_ae_pos (stableLaw_Iic_zero hσ0 hσ1 one_pos)
    (stableLaw_Iic_zero hσ0 hσ1 hz)] with p hp
  have hp1 := (Real.rpow_pos_of_pos hp.1 (-((1 - α) / α))).ne'
  have hp2 := (add_pos (Real.rpow_pos_of_pos hp.1 (-((1 - α) / α)))
    (Real.rpow_pos_of_pos hp.2 (-((1 - α) / α)))).ne'
  dsimp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap]
  rw [Real.div_rpow hp.2.le hp.1.le]; field_simp

/-- Distributional identity for independent stable variables $S_1 \sim S_{1-\alpha}$ and
$S_2 \sim S_{1-\alpha;z}$: $S_1^{-\beta} / (S_1^{-\beta} + S_2^{-\beta})$ has law
`bfryIntervalLaw α z`. -/
theorem indepFun_bfryIntervalLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α z : ℝ} {S₁ S₂ : Ω → ℝ} (hS₁ : AEMeasurable S₁ P) (hS₂ : AEMeasurable S₂ P)
    (hind : IndepFun S₁ S₂ P) (hS₁_law : P.map S₁ = stableLaw (1 - α) 1)
    (hS₂_law : P.map S₂ = stableLaw (1 - α) z) (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    P.map (fun ω ↦ S₁ ω ^ (-((1 - α) / α)) /
        (S₁ ω ^ (-((1 - α) / α)) + S₂ ω ^ (-((1 - α) / α)))) = bfryIntervalLaw α z := by
  have _ := isProbabilityMeasure_stableLaw (by linarith : 0 < 1 - α) (by linarith : 1 - α < 1) 1
  rw [bfryIntervalLaw_eq_ratio hα0 hα1 hz]; exact prod_map_of_indepFun hS₁ hS₂ hind hS₁_law
    hS₂_law (fun p : ℝ × ℝ ↦ p.1 ^ (-((1 - α) / α)) /
      (p.1 ^ (-((1 - α) / α)) + p.2 ^ (-((1 - α) / α)))) (by fun_prop)

/-- Table 1 Row 13 (`free:mittagRatioPower[0,1]` L688): Mittag-Leffler ratio representation at
$z = 1$. -/
theorem bfryIntervalLaw_one_eq_mittagRatio {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    bfryIntervalLaw α 1 = ((mlLaw (1 - α) 1).prod (mlLaw (1 - α) 1)).map
      (fun p : ℝ × ℝ ↦ p.1 ^ (1 / α) / (p.1 ^ (1 / α) + p.2 ^ (1 / α))) := by
  have hσ0 := sub_pos.mpr hα1; have hσ1 : 1 - α < 1 := by linarith
  let _ := isProbabilityMeasure_stableLaw hσ0 hσ1 1
  have hm : Measurable (fun t : ℝ ↦ t ^ (-(1 - α))) := measurable_id.pow_const _
  rw [bfryIntervalLaw_eq_ratio hα0 hα1 one_pos, mlLaw_apply, Measure.map_prod_map _ _ hm hm,
    Measure.map_map (by fun_prop) (hm.prodMap hm)]
  refine Measure.map_congr ?_; filter_upwards [prod_ae_pos (stableLaw_Iic_zero hσ0 hσ1 one_pos)
    (stableLaw_Iic_zero hσ0 hσ1 one_pos)] with p hp
  dsimp only [Function.comp_apply, Prod.map]; rw [← Real.rpow_mul hp.1.le,
    ← Real.rpow_mul hp.2.le, show -(1 - α) * (1 / α) = -((1 - α) / α) by ring]

/-- Proposition 6 (`prop:freeBFRYDensity`, `eq:freeBFRYDensity`): Lebesgue density representation
of `bfryIntervalLaw α z`. -/
theorem bfryIntervalLaw_eq_withDensity {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) :
    bfryIntervalLaw α z =
      volume.withDensity (fun u ↦ ENNReal.ofReal (bfryIntervalDensity α z u)) := by
  rw [bfryIntervalLaw_apply, bfryRatioPowerLaw_eq_withDensity hα0 hα1 hz]
  refine withDensity_map_Ioi_to_Ioo_eq (ψ := fun u ↦ (1 - u) / u) (ψ' := fun u ↦ -(u ^ 2)⁻¹)
    (fun t ht ↦ by simp [bfryRatioPowerDensity_apply, not_lt.mpr ht])
    (fun u hu ↦ by rw [bfryIntervalDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)])
    (by fun_prop) (fun _ ht ↦ ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩)
    (fun _ hu ↦ div_pos (sub_pos.mpr hu.2) hu.1) (fun u hu ↦ by field_simp [hu.1.ne']; ring)
    (fun t ht ↦ by field_simp [(by linarith : 1 + t ≠ 0)]; ring)
    (fun u hu ↦ ((hasDerivAt_inv hu.1.ne').sub_const 1).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ne.mem_nhds hu.1.ne') fun x hx ↦ by
        dsimp; rw [sub_div, div_self hx, one_div])) fun u hu ↦ ?_
  have hu0 := hu.1; have hu1 := sub_pos.mpr hu.2
  rw [abs_neg, abs_inv, abs_of_pos (sq_pos_of_pos hu0), bfryRatioPowerDensity_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (div_pos hu1 hu0))), bfryIntervalDensity_apply,
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu)), ← mul_assoc]
  congr 1; field_simp [(div_pos (sub_pos.mpr hα1) hα0).ne', hu0.ne', hu1.ne']

/-- Expectation against `bfryIntervalLaw α z` as an integral on `(0, 1)`. -/
lemma integral_bfryIntervalLaw_eq {α z : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z) (g : ℝ → ℝ) :
    ∫ u, g u ∂(bfryIntervalLaw α z) = ∫ u in Ioo 0 1, g u * bfryIntervalDensity α z u := by
  rw [bfryIntervalLaw_eq_withDensity hα0 hα1 hz]
  exact integral_withDensity_support measurableSet_Ioo (measurable_bfryIntervalDensity hα0 hα1 z)
    (bfryIntervalDensity_nonneg hα0 hα1 z)
    (fun u hu ↦ by rw [bfryIntervalDensity_apply, ite_eq_right_iff.mpr fun h ↦ False.elim (hu h)]) g

/-- Table 2 Row 12 (`simple:stableRatioPower[0,1]`): simple explicit density of
`bfryIntervalLaw α z` on $(0, 1)$. -/
theorem bfryIntervalDensity_eq_simple {α z u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hz : 0 < z)
    (hu : u ∈ Ioo 0 1) : bfryIntervalDensity α z u = bfryIntervalSimpleDensity α z u := by
  have hu0 := hu.1; have hu1 := sub_pos.mpr hu.2
  rw [bfryIntervalDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu)),
    bfryIntervalSimpleDensity_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hu)),
    hασ_one_sub_one hα0 hα1 (mul_pos hz (Real.rpow_pos_of_pos (div_pos hu1 hu0) α)),
    Real.div_rpow hu1.le hu0.le, Real.rpow_sub hu1, Real.rpow_sub hu0, Real.rpow_one,
    Real.rpow_one, rpow_two_mul_eq hu1, rpow_two_mul_eq hu0]
  have huα := (Real.rpow_pos_of_pos hu0 α).ne'
  have hq := bfryQuad_pos hα0 hα1 (z * ((1 - u) ^ α / u ^ α))
  have hd2 : (u ^ α) ^ 2 - 2 * z * (1 - u) ^ α * u ^ α * Real.cos (Real.pi * α) +
      z ^ 2 * ((1 - u) ^ α) ^ 2 ≠ 0 := by
    convert (mul_pos (sq_pos_of_pos (Real.rpow_pos_of_pos hu0 α)) hq).ne' using 1
    field_simp [huα]; ring
  field_simp [hu0.ne', hu1.ne', huα, (Real.rpow_pos_of_pos hu1 α).ne', Real.pi_pos.ne', hα0.ne',
    (sub_pos.mpr hα1).ne', hq.ne', hd2]; ring

private lemma stieltjes_bfryIntervalLaw_reduce {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) : ∫ u, (s + u)⁻¹ ∂(bfryIntervalLaw α z) =
      s⁻¹ - s ^ (-2 : ℝ) * ∫ t, (1 + s⁻¹ + t)⁻¹ ∂(bfryRatioPowerLaw α z) := by
  let _ := isProbabilityMeasure_bfryRatioPowerLaw hα0 hα1 z
  rw [bfryIntervalLaw_apply, integral_map (by fun_prop) (by fun_prop)]
  set r : ℝ := 1 + s⁻¹; have hr : 0 < r := add_pos one_pos (inv_pos.mpr hs)
  have hae := ae_Ioi_of_Iic_zero (bfryRatioPowerLaw_Iic_zero hα0 hα1 hz)
  rw [integral_congr_ae (g := fun t ↦ s⁻¹ - s ^ (-2 : ℝ) * (r + t)⁻¹)
      (hae.mono fun t (ht : 0 < t) ↦ by
        dsimp [r]; rw [Real.rpow_neg hs.le, Real.rpow_two]
        field_simp [hs.ne', (by linarith : 1 + t ≠ 0),
          (add_pos hs (inv_pos.mpr (by linarith))).ne', (add_pos hr ht).ne']; ring),
    integral_sub (integrable_const _) ((integrable_const (s ^ (-2 : ℝ) * r⁻¹)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (hae.mono fun t (ht : 0 < t) ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hr (by linarith)) (by positivity))),
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul, integral_const_mul]

/-- True Stieltjes transform of `bfryIntervalLaw α z` for $z (1 + s)^\alpha \ne s^\alpha$,
correcting `eq:freeBFRYDensityST` and Table 1/2 Row 12 for general $z > 0$. -/
theorem stieltjes_bfryIntervalLaw_of_ne {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (hne : z * (1 + s) ^ α ≠ s ^ α) :
    ∫ u, (s + u)⁻¹ ∂(bfryIntervalLaw α z) = ((1 - α) / α)⁻¹ *
        ((z * (1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - z * (1 + s) ^ α)) +
      (1 - z ^ (-(1 / α))) / ((1 - α) * (1 + (1 - z ^ (-(1 / α))) * s)) := by
  set r : ℝ := 1 + s⁻¹; have hr : 0 < r := add_pos one_pos (inv_pos.mpr hs)
  have hr_eq : r = (1 + s) / s := by dsimp [r]; field_simp [hs.ne']; ring
  have hrp (p : ℝ) : r ^ p = (1 + s) ^ p / s ^ p := by rw [hr_eq, Real.div_rpow (by linarith) hs.le]
  have hne_r : z * r ^ α ≠ 1 := fun h ↦ hne <| by
    have h1 := congrArg (· * s ^ α) h
    rwa [hrp α, mul_div_assoc', div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs α).ne', one_mul] at h1
  rw [stieltjes_bfryIntervalLaw_reduce hα0 hα1 hz hs,
    stieltjes_bfryRatioPowerLaw_of_ne hα0 hα1 hz hr hne_r]
  set γ : ℝ := z ^ (-(1 / α))
  have hr_sub : r - γ ≠ 0 := fun h0 ↦ hne_r <| by
    rw [sub_eq_zero.mp h0]; dsimp [γ]; rw [← Real.rpow_mul hz.le,
      show -(1 / α) * α = -1 by field_simp [hα0.ne'], Real.rpow_neg_one, mul_inv_cancel₀ hz.ne']
  have hden3 : 1 + s - s * γ ≠ 0 := fun h0 ↦ hr_sub <| by
    rw [show r - γ = (1 + s - s * γ) / s by rw [hr_eq]; field_simp [hs.ne'], h0, zero_div]
  rw [show s ^ (-2 : ℝ) = (s ^ 2)⁻¹ by rw [Real.rpow_neg hs.le, Real.rpow_two], hrp α,
    hrp (α - 1), hr_eq, show 1 + (1 - γ) * s = 1 + s - s * γ by ring]
  field_simp [hs.ne', hα0.ne', (sub_pos.mpr hα1).ne', (Real.rpow_pos_of_pos hs α).ne',
    (Real.rpow_pos_of_pos hs (α - 1)).ne', sub_ne_zero.mpr hne_r.symm,
    sub_ne_zero.mpr hne.symm, hr_sub, hden3]
  have hpow (x : ℝ) (hx : 0 < x) : x ^ α = x * x ^ (α - 1) := by
    conv_lhs => rw [show α = 1 + (α - 1) by ring, Real.rpow_add hx, Real.rpow_one]
  rw [hpow s hs, hpow (1 + s) (by linarith)]; ring

/-- True Stieltjes transform of `bfryIntervalLaw α z` at $z (1 + s)^\alpha = s^\alpha$. -/
theorem stieltjes_bfryIntervalLaw_of_eq {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hs : 0 < s) (heq : z * (1 + s) ^ α = s ^ α) :
    ∫ u, (s + u)⁻¹ ∂(bfryIntervalLaw α z) = (2 * s + 1) / (2 * s * (s + 1)) := by
  have heq_r : z * (1 + s⁻¹) ^ α = 1 := by
    rw [show 1 + s⁻¹ = (1 + s) / s by field_simp [hs.ne']; ring,
      Real.div_rpow (by linarith) hs.le, mul_div_assoc', heq,
      div_self (Real.rpow_pos_of_pos hs α).ne']
  rw [stieltjes_bfryIntervalLaw_reduce hα0 hα1 hz hs,
    stieltjes_bfryRatioPowerLaw_of_eq_inv hα0 hα1 hz (add_pos one_pos (inv_pos.mpr hs)) heq_r,
    show s ^ (-2 : ℝ) = (s ^ 2)⁻¹ by rw [Real.rpow_neg hs.le, Real.rpow_two]]
  field_simp [hs.ne', (by linarith : s + 1 ≠ 0)]; ring

/-- Row 13 (`free:mittagRatioPower[0,1]` L693, `simple:mittagRatioPower[0,1]` L804): at $z = 1$,
the paper's Stieltjes formula holds unconditionally for all `0 < α < 1` and `s > 0`. -/
theorem stieltjes_bfryIntervalLaw_one {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ u, (s + u)⁻¹ ∂(bfryIntervalLaw α 1) =
      ((1 - α) / α)⁻¹ * (((1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - (1 + s) ^ α)) := by
  have hne : (1 : ℝ) * (1 + s) ^ α ≠ s ^ α := by
    rw [one_mul]; exact (Real.rpow_lt_rpow hs.le (by linarith) hα0).ne'
  simpa [Real.one_rpow] using stieltjes_bfryIntervalLaw_of_ne hα0 hα1 one_pos hs hne

/-- Row 13 density integral form on `(0, 1)` for `bfryIntervalDensity α 1`. -/
theorem stieltjes_bfryIntervalDensity_one {α s : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hs : 0 < s) :
    ∫ u in Ioo 0 1, (s + u)⁻¹ * bfryIntervalDensity α 1 u =
      ((1 - α) / α)⁻¹ * (((1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - (1 + s) ^ α)) :=
  (integral_bfryIntervalLaw_eq hα0 hα1 one_pos _).symm.trans
    (stieltjes_bfryIntervalLaw_one hα0 hα1 hs)

/-- Discrepancy on Proposition 6 (`eq:freeBFRYDensityST` L1250, Row 12 L685, L797): the paper's
Stieltjes formula for `bfryIntervalLaw α z` fails for every `0 < α < 1`, `0 < z`, `z ≠ 1`,
`0 < s`. -/
theorem bfryIntervalLaw_stieltjes_ne_paper {α z s : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hz : 0 < z) (hz1 : z ≠ 1) (hs : 0 < s) : ∫ u, (s + u)⁻¹ ∂(bfryIntervalLaw α z) ≠
      ((1 - α) / α)⁻¹ * ((z * (1 + s) ^ (α - 1) - s ^ (α - 1)) / (s ^ α - z * (1 + s) ^ α)) := by
  by_cases heq : z * (1 + s) ^ α = s ^ α
  · rw [stieltjes_bfryIntervalLaw_of_eq hα0 hα1 hz hs heq, heq, sub_self, div_zero, mul_zero]
    exact (div_pos (by positivity) (by positivity)).ne'
  · rw [stieltjes_bfryIntervalLaw_of_ne hα0 hα1 hz hs heq]; intro h
    have hnum : 1 - z ^ (-(1 / α)) ≠ 0 := fun h0 ↦ hz1 <| by
      have h1 := congrArg (· ^ (-α)) (sub_eq_zero.mp h0).symm
      rwa [← Real.rpow_mul hz.le, show -(1 / α) * -α = 1 by field_simp [hα0.ne'],
        Real.rpow_one, Real.one_rpow] at h1
    have hden : 1 + (1 - z ^ (-(1 / α))) * s ≠ 0 := fun h0 ↦ heq <| by
      have h1 := congrArg (· ^ α) (show (1 + s) / s = z ^ (-(1 / α)) by
        field_simp [hs.ne']; linarith)
      rw [Real.div_rpow (by linarith) hs.le, ← Real.rpow_mul hz.le,
        show -(1 / α) * α = -1 by field_simp [hα0.ne'], Real.rpow_neg_one] at h1
      have h2 := congrArg (z * ·) h1
      field_simp [hz.ne', (Real.rpow_pos_of_pos hs α).ne'] at h2; linarith
    exact div_ne_zero hnum (mul_ne_zero (sub_pos.mpr hα1).ne' hden) (by linarith)

/-- Concrete sign contradiction for Proposition 6 ($z \neq 1$) at $\alpha = 1/2, z = 2, s = 1$:
the true Stieltjes integral is strictly positive while the paper's formula is strictly negative. -/
theorem bfryIntervalLaw_stieltjes_half_two_one_contra :
    0 < ∫ u, (1 + u)⁻¹ ∂(bfryIntervalLaw (1 / 2) 2) ∧ ((1 - (1 / 2 : ℝ)) / (1 / 2))⁻¹ *
      ((2 * (1 + (1 : ℝ)) ^ ((1 / 2 : ℝ) - 1) - (1 : ℝ) ^ ((1 / 2 : ℝ) - 1)) /
        ((1 : ℝ) ^ (1 / 2 : ℝ) - 2 * (1 + (1 : ℝ)) ^ (1 / 2 : ℝ))) < 0 := by
  have hα0 := (by norm_num : (0 : ℝ) < 1 / 2); have hα1 := (by norm_num : (1 / 2 : ℝ) < 1)
  let _ := isProbabilityMeasure_bfryIntervalLaw hα0 hα1 2
  have hae : ∀ᵐ u ∂(bfryIntervalLaw (1 / 2) 2), u ∈ Ioo (0 : ℝ) 1 :=
    ae_iff.mpr (bfryIntervalLaw_compl_Ioo hα0 hα1 two_pos)
  refine ⟨?_, ?_⟩
  · have hc : ∫ _, (1 / 2 : ℝ) ∂(bfryIntervalLaw (1 / 2) 2) = 1 / 2 := by
      rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    have hm : Measurable (fun u : ℝ ↦ (1 + u)⁻¹) := by fun_prop
    linarith [hc.symm.trans_le <| integral_mono_ae (integrable_const _)
      ((integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (hae.mono fun u hu ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [hu.1]))]
        exact inv_le_one_of_one_le₀ (by linarith [hu.1]))) (hae.mono fun u hu ↦ by
          rw [one_div, inv_le_inv₀ two_pos (by linarith [hu.1])]; linarith [hu.2])]
  · set r : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ); have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
    have hr2 : r ^ 2 = 2 := by
      dsimp [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    rw [Real.one_rpow, Real.one_rpow, show (1 + (1 : ℝ)) = 2 by norm_num,
      show ((1 - (1 / 2 : ℝ)) / (1 / 2))⁻¹ = 1 by norm_num, one_mul,
      show (2 : ℝ) ^ ((1 / 2 : ℝ) - 1) = r⁻¹ by
        dsimp [r]; rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg zero_le_two]]
    change (2 * r⁻¹ - 1) / (1 - 2 * r) < 0
    exact div_neg_of_pos_of_neg (by rw [sub_pos, ← div_eq_mul_inv, lt_div_iff₀ hr]; nlinarith)
      (by nlinarith)

end
end Papers.arxiv_2609_22952
