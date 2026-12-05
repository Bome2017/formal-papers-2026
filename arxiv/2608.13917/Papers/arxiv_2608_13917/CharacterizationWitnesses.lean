module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Lazarev, "A Structural
   Characterization of Entropy Functionals", arXiv:2608.13917 (v1),
   https://arxiv.org/abs/2608.13917v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Admissibility
public import Papers.arxiv_2608_13917.Characterization
public import Papers.arxiv_2608_13917.CharacterizationExtra
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.Postulates

import PaperLib.Analysis.QuasiArithmeticMean.Measure
import PaperLib.Analysis.QuasiArithmeticMean.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2608_13917.EffectiveSupportAndWitnesses
import Papers.arxiv_2608_13917.PowerMeanEntropies

/-!
# Joint Characterization and Postulate 5'-Derivation Non-Vacuity Witnesses

Formalizes joint non-vacuity witnesses showing that Shannon entropy, Rényi entropy (`p > 0, p ≠ 1`),
and Tsallis entropy (`q > 0, q ≠ 1`) jointly satisfy the domain-scoped characterization hypotheses
of `thm:ent-char`, `ex:tsallis`, `rem:summary` / `fig:postulate-tree`, and `prop:derive-5'` from
Daniel Lazarev, *"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* `Papers.arxiv_2608_13917.shannonEntropy_characterization_witness`: Shannon entropy satisfies all
  hypotheses of `thm_ent_char_part4_of_postulate4_5` jointly on `NaturalGHDomain Real.log`.
* `Papers.arxiv_2608_13917.renyiEntropy_characterization_witness`: Rényi entropy (`p > 0, p ≠ 1`)
  satisfies all hypotheses of `thm_ent_char_part3` jointly on
  `NaturalGHDomain (fun t ↦ t ^ (p - 1))`.
* `Papers.arxiv_2608_13917.tsallisEntropy_characterization_witness`: Tsallis entropy
  (`q > 0, q ≠ 1`) satisfies all hypotheses of `tsallisEntropy_of_postulate5_postulate4Q` jointly
  on `NaturalGHDomain (fun t ↦ t ^ (q - 1))`.
* `Papers.arxiv_2608_13917.shannonEntropy_derive_postulate5Prime_witness`: Shannon entropy
  satisfies all hypotheses of `prop_derive_postulate5Prime` jointly on `NaturalGHDomain Real.log`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`): Sections 2–3
(`thm:ent-char`, `ex:tsallis`, `rem:summary`, `fig:postulate-tree`) and Section 5
(`prop:derive-5'`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

section WitnessHelpers

private lemma pas_pos {X : Type*} {m₀ : MeasurableSpace X} (μ : @Measure X m₀)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < @Measure.real X m₀ μ Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _)

private lemma pas_postulate2_of_self_eq_log
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h : ∀ q : ℝ, 0 < q → H (atomicMeasure.{u} q) (atomicMeasure.{u} q) = Real.log q) :
    Postulate2.{u} H := by
  rw [postulate2_def]; intro p hp
  exact ((Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx) p hp).congr
    (fun q hq ↦ h q hq) (h p hp)

private lemma pas_integral_rnDeriv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ψ : ℝ → ℝ) :
    ∫ y, ψ (((μ.map T).rnDeriv (ν.map T) y).toReal) ∂(ν.map T) =
      ∫ x, ψ ((μ.rnDeriv ν x).toReal) ∂ν := by
  rw [integral_map_equiv]
  exact integral_congr_ae ((T.measurableEmbedding.rnDeriv_map μ ν).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx])

private lemma pas_shannonEntropy_self_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν] :
    shannonEntropy ν ν = Real.log (ν.real Set.univ) := by
  simpa using shannonEntropy_smul_self ν one_pos

private lemma pas_effectiveSupport_integral_rnDeriv {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ0 : ψ 0 = 0) :
    ∫ y, ψ ((effectiveMeasure μ ν).rnDeriv (effectiveRefMeasure μ ν) y).toReal
        ∂(effectiveRefMeasure μ ν) = ∫ x, ψ (μ.rnDeriv ν x).toReal ∂ν := by
  have hfin_e := effectiveMeasure_isFinite μ ν; have hfin_r := effectiveRefMeasure_isFinite μ ν
  have h_rn : (fun y ↦ ((effectiveMeasure μ ν).rnDeriv (effectiveRefMeasure μ ν) y).toReal) =ᵐ[
      effectiveRefMeasure μ ν] fun y ↦ (μ.rnDeriv ν y.1).toReal := by
    filter_upwards [effectiveRefMeasure_ac μ ν (normRnDeriv_effective μ ν hμν)] with y hy
    rw [normRnDeriv_def, normRnDeriv_def, effectiveMeasure_real_univ μ ν hμν] at hy
    exact mul_left_cancel₀ (inv_ne_zero (pas_pos μ).ne') hy
  have h_map : (effectiveRefMeasure μ ν).map Subtype.val = ν.restrict (effectiveSupport μ ν) := by
    ext t ht; have hs := measurableSet_effectiveSupport μ ν
    rw [effectiveRefMeasure_def, Measure.map_apply measurable_subtype_coe ht,
      Measure.comap_apply Subtype.val Subtype.val_injective (fun _ hu ↦ hs.subtype_image hu) ν
        (measurable_subtype_coe ht), Subtype.image_preimage_coe, Measure.restrict_apply ht,
      Set.inter_comm]
  rw [integral_congr_ae (h_rn.mono fun _ hx ↦ congrArg ψ hx),
    ← integral_map (f := fun x ↦ ψ (μ.rnDeriv ν x).toReal) measurable_subtype_coe.aemeasurable
      ((hψ.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable),
    h_map, ← integral_indicator (measurableSet_effectiveSupport μ ν)]
  congr 1; ext x; by_cases hx : x ∈ effectiveSupport μ ν
  · rw [Set.indicator_of_mem hx]
  · have hx0 : (μ.rnDeriv ν x).toReal = 0 := le_antisymm
      (not_lt.mp (by rwa [effectiveSupport_def, Set.mem_ofPred_eq] at hx)) ENNReal.toReal_nonneg
    rw [Set.indicator_of_notMem hx, hx0, hψ0]

end WitnessHelpers

private lemma pas_simpleDensityContinuousDom_id
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (h_eval : ∀ {X : Type u} [MeasurableSpace X] (μ : Measure X) [NeZero μ]
      [IsFiniteMeasure μ] (f : X → ℝ), Measurable f → (∀ x, 0 < f x) →
      Integrable (fun x ↦ (f x)⁻¹) μ → D μ (invWeightedRef μ f) →
      H μ (invWeightedRef μ f) =
        (μ.real Set.univ)⁻¹ * ∫ x, (id ∘ atomicScale H) (f x) ∂μ) :
    SimpleDensityContinuousDom.{u} H D id := by
  rw [simpleDensityContinuousDom_def]
  intro X _ μ _ _ f hm hpos hinv hgf hDf fₙ hfₙ hDfₙ hlim
  have hm_pos : 0 < μ.real Set.univ := pas_pos μ
  have hgf_int_n : ∀ n, Integrable (fun x ↦ (id ∘ atomicScale H) (fₙ n x)) μ :=
    fun n ↦ ((fₙ n).map (id ∘ atomicScale H)).integrable_of_isFiniteMeasure
  rw [h_eval μ f hm hpos hinv hDf, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
  rw [h_eval μ (fₙ n) (fₙ n).measurable (hfₙ n) (simpleFunc_pos_integrable_inv (fₙ n) (hfₙ n))
    (hDfₙ n), ← mul_sub, ← integral_sub (hgf_int_n n) hgf, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
  exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hm_pos.le)

/-- **Joint Characterization Witness (Shannon entropy)**: `shannonEntropy` satisfies every
hypothesis of `thm_ent_char_part4_of_postulate4_5` jointly on `NaturalGHDomain Real.log`. -/
theorem shannonEntropy_characterization_witness :
    let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
      NaturalGHDomain.{u} Real.log
    BoundedRnDerivIn.{u} D ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)) ∧
      PostulateADom shannonEntropy.{u} D ∧ Postulate1Dom shannonEntropy.{u} D ∧
      Postulate2.{u} shannonEntropy ∧ Postulate3.{u} shannonEntropy ∧
      Postulate4Dom shannonEntropy.{u} D ∧ Postulate5Dom shannonEntropy.{u} D ∧
      EffectiveSupportInvariantDom shannonEntropy.{u} D ∧
      SimpleDensityContinuousDom shannonEntropy.{u} D id := by
  let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
    NaturalGHDomain.{u} Real.log
  have hD : BoundedRnDerivIn.{u} D :=
    boundedRnDerivIn_naturalGHDomain (Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx)
  have hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) :=
    fun μ ν _ _ _ _ hμν hd ↦ naturalGHDomain_effective μ ν hμν hd
  have hS := shannonEntropy_satisfies_postulate_hierarchy.{u}
  have h1 := postulate1_imp_dom hS.2.1 D
  have hEff := effectiveSupportInvariant_imp_dom hS.2.2.2.2.2.2.2.2 D
  have hSdc : SimpleDensityContinuousDom.{u} shannonEntropy D id := by
    refine pas_simpleDensityContinuousDom_id fun {X} _ μ _ _ f hm hpos hinv hDf ↦ ?_
    have h_at (r : ℝ) (hr : 0 < r) : atomicScale shannonEntropy.{u} r = -Real.log r := by
      have _ := atomicMeasure_neZero.{u} (inv_pos.mpr hr)
      rw [atomicScale_def, pas_shannonEntropy_self_eq,
        atomicMeasure_real_univ (inv_pos.mpr hr).le, Real.log_inv]
    let ν := invWeightedRef μ f
    have _ := invWeightedRef_isFinite hpos hinv
    have _ := invWeightedRef_neZero (μ := μ) hm hpos
    have hμν := ac_invWeightedRef (μ := μ) hm hpos
    have hrn := normRnDeriv_invWeightedRef hm hpos hinv
    have hd_int := (naturalGHDomain_def Real.log μ ν).mp hDf
    rw [shannonEntropy_eq_genGEntropy_log hμν ((integrable_rnDeriv_mul_log_iff hμν).mpr hd_int),
      genGEntropy_def, quasiArithmeticMean_def]
    have h_inv_exp : Real.invOnSet Real.log (Set.Ioi 0)
        ((μ.real Set.univ)⁻¹ * ∫ x, Real.log (normRnDeriv μ ν x) ∂μ) =
        Real.exp ((μ.real Set.univ)⁻¹ * ∫ x, Real.log (normRnDeriv μ ν x) ∂μ) := by
      nth_rw 1 [← Real.log_exp ((μ.real Set.univ)⁻¹ * ∫ x, Real.log (normRnDeriv μ ν x) ∂μ)]
      exact Real.invOnSet_apply_of_injOn Real.log_injOn_pos (Real.exp_pos _)
    rw [h_inv_exp, Real.log_exp, ← mul_neg, ← integral_neg]
    congr 1; exact integral_congr_ae (hrn.mono fun x hx ↦ by
      dsimp only [Function.comp_apply, id_eq]; rw [hx, h_at _ (hpos x)])
  have _ := @thm_ent_char_part4_of_postulate4_5 shannonEntropy.{u} D hD hD_eff hS.1 h1 hS.2.2.1
    hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hEff hSdc
  have _ := fun {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] ↦
    (hierarchy_entropy_classes hD hD_eff hS.1 h1 hS.2.2.1 hEff).1
      ⟨hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hSdc⟩ μ ν
  exact ⟨hD, hD_eff, hS.1, h1, hS.2.2.1, hS.2.2.2.1, hS.2.2.2.2.1, hS.2.2.2.2.2.2.2.1, hEff, hSdc⟩

private lemma pas_renyiEntropy_self_eq {p : ℝ} (hp0 : p ≠ 0) (hp1 : p ≠ 1)
    {Z : Type u} [MeasurableSpace Z] (ν : Measure Z) [NeZero ν] [IsFiniteMeasure ν] :
    renyiEntropy p ν ν = Real.log (ν.real Set.univ) := by
  have h_ae : (fun x ↦ (ν.rnDeriv ν x).toReal ^ p) =ᵐ[ν] fun _ ↦ (1 : ℝ) :=
    ν.rnDeriv_self.mono fun _ hx ↦ by dsimp only; rw [hx, ENNReal.toReal_one, Real.one_rpow]
  rw [renyiEntropy_of_ne hp0 hp1, integral_congr_ae h_ae, integral_const, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pas_pos ν).ne', Real.log_one, mul_zero, add_zero]

private lemma pas_renyi_phi_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1)
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hd : NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1)) μ ν) :
    Real.exp ((1 - p) * renyiEntropy p μ ν) =
      (μ.real Set.univ)⁻¹ * ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ := by
  have hint := (naturalGHDomain_def (fun t ↦ t ^ (p - 1)) μ ν).mp hd
  have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  rw [renyiEntropy_eq_genGEntropy hp0.ne' hp1 hμν hint, genGEntropy_def,
    ← powerMean_eq_quasiArithmeticMean hp1_ne (ae_normRnDeriv_pos hμν) hint,
    powerMean_of_ne_zero hp1_ne]
  let J : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ
  have hpm_pos : 0 < J ^ (p - 1)⁻¹ := by
    change 0 < ((μ.real Set.univ)⁻¹ * ∫ x, normRnDeriv μ ν x ^ (p - 1) ∂μ) ^ (p - 1)⁻¹
    rw [← powerMean_of_ne_zero hp1_ne]
    exact powerMean_pos_of_integrable (p - 1) (ae_normRnDeriv_pos hμν) fun _ ↦ hint
  have hJ_nn : 0 ≤ J := mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
    (integral_nonneg fun x ↦ Real.rpow_nonneg (by
      rw [normRnDeriv_def]; exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg) _)
  have hJ_pos : 0 < J := lt_of_le_of_ne hJ_nn fun h0 ↦ by
    rw [← h0, Real.zero_rpow (inv_ne_zero hp1_ne)] at hpm_pos; exact lt_irrefl 0 hpm_pos
  change Real.exp ((1 - p) * -Real.log (J ^ (p - 1)⁻¹)) = J
  rw [Real.log_rpow hJ_pos,
    show (1 - p) * -((p - 1)⁻¹ * Real.log J) = ((p - 1) * (p - 1)⁻¹) * Real.log J by ring,
    mul_inv_cancel₀ hp1_ne, one_mul, Real.exp_log hJ_pos]

/-- **Joint Characterization Witness (Rényi entropy, `p > 0, p ≠ 1`)**: `renyiEntropy p`
satisfies every hypothesis of `thm_ent_char_part3` jointly on
`NaturalGHDomain (fun t ↦ t ^ (p - 1))` with `I = Set.univ` and `φ(y) = exp ((1 - p) * y)`. -/
theorem renyiEntropy_characterization_witness {p : ℝ} (hp0 : 0 < p) (hp1 : p ≠ 1) :
    let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
      NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))
    let φ : ℝ → ℝ := fun y ↦ Real.exp ((1 - p) * y)
    BoundedRnDerivIn.{u} D ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)) ∧
      PostulateADom (renyiEntropy.{u} p) D ∧ Postulate1Dom (renyiEntropy.{u} p) D ∧
      Postulate2.{u} (renyiEntropy p) ∧ Postulate3.{u} (renyiEntropy p) ∧
      Postulate4Dom (renyiEntropy.{u} p) D ∧
      EffectiveSupportInvariantDom (renyiEntropy.{u} p) D ∧
      Postulate5PrimeOnDom (renyiEntropy.{u} p) D Set.univ φ ∧
      SimpleDensityContinuousDom (renyiEntropy.{u} p) D φ := by
  let g : ℝ → ℝ := fun t ↦ t ^ (p - 1)
  let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
    NaturalGHDomain.{u} g
  let φ : ℝ → ℝ := fun y ↦ Real.exp ((1 - p) * y)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have hD : BoundedRnDerivIn.{u} D := boundedRnDerivIn_naturalGHDomain hg_cont
  have hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) :=
    fun μ ν _ _ _ _ hμν hd ↦ naturalGHDomain_effective μ ν hμν hd
  have hA : PostulateADom (renyiEntropy.{u} p) D := renyiEntropy_postulateA_of_ne_one hp0 hp1
  have h1_full : Postulate1.{u} (renyiEntropy p) := by
    rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ _
    rw [renyiEntropy_of_ne hp0.ne' hp1, renyiEntropy_of_ne hp0.ne' hp1,
      map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ,
      pas_integral_rnDeriv_map_equiv T μ ν fun t ↦ t ^ p]
  have h1 := postulate1_imp_dom h1_full D
  have h2 : Postulate2.{u} (renyiEntropy p) := pas_postulate2_of_self_eq_log fun q hq ↦ by
    have _ := atomicMeasure_neZero.{u} hq
    rw [pas_renyiEntropy_self_eq hp0.ne' hp1, atomicMeasure_real_univ hq.le]
  have h3 : Postulate3.{u} (renyiEntropy p) := by
    rw [postulate3_def, renyiEntropy_of_ne hp0.ne' hp1, uniformTwoPoint_real_univ, Real.log_one,
      zero_add, inv_one, one_mul]
    have h_ae : (fun x ↦ (uniformTwoPoint.{u}.rnDeriv countingTwoPoint.{u} x).toReal ^ p) =ᵐ[
        countingTwoPoint.{u}] fun _ ↦ (1 / 2 : ℝ) ^ p :=
      rnDeriv_uniformTwoPoint_countingTwoPoint.mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]; norm_num
    have h_half_p : (2 : ℝ) * (1 / 2 : ℝ) ^ p = (2 : ℝ) ^ (1 - p) := by
      rw [one_div, Real.inv_rpow two_pos.le, ← Real.rpow_neg two_pos.le]
      nth_rw 1 [← Real.rpow_one 2]
      rw [← Real.rpow_add two_pos, ← sub_eq_add_neg]
    rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, countingTwoPoint_real_univ,
      h_half_p, Real.log_rpow two_pos, ← mul_assoc,
      inv_mul_cancel₀ (sub_ne_zero.mpr hp1.symm), one_mul]
  have h4 : Postulate4Dom (renyiEntropy.{u} p) D := by
    have h4all := renyiEntropy_postulate4Dom.{u} hp0
    simp only [hp1, ↓reduceIte] at h4all
    exact h4all
  have hEff_full : EffectiveSupportInvariant.{u} (renyiEntropy p) := by
    rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
    rw [renyiEntropy_of_ne hp0.ne' hp1, renyiEntropy_of_ne hp0.ne' hp1,
      effectiveMeasure_real_univ μ ν hμν,
      pas_effectiveSupport_integral_rnDeriv hμν (ψ := fun t : ℝ ↦ t ^ p)
        (measurable_id.pow_const p) (Real.zero_rpow hp0.ne')]
  have hEff := effectiveSupportInvariant_imp_dom hEff_full D
  have hφ_cont : ContinuousOn φ Set.univ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hφ_mono : StrictMonoOn φ Set.univ ∨ StrictAntiOn φ Set.univ := by
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · exact Or.inl fun _ _ _ _ h ↦ Real.exp_strictMono (mul_lt_mul_of_pos_left h (sub_pos.mpr hlt))
    · exact Or.inr fun _ _ _ _ h ↦ Real.exp_strictMono (mul_lt_mul_of_neg_left h (sub_neg.mpr hgt))
  have hφ_inj : Set.InjOn φ Set.univ := hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)
  have h5p : Postulate5PrimeOnDom (renyiEntropy.{u} p) D Set.univ φ := by
    rw [postulate5PrimeOnDom_def]
    refine ⟨convex_univ, hφ_cont, hφ_mono, fun _ _ _ _ _ _ _ _ ↦ trivial, ?_⟩
    intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂
    have _ := disjointSum_neZero_left μ₁ μ₂
    have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
    let F : X ⊕ Y → ℝ := fun z ↦
      g (normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z)
    have hF_meas : Measurable F :=
      (measurable_id.pow_const (p - 1)).comp (measurable_normRnDeriv _ _)
    have hint₁ := (naturalGHDomain_def g μ₁ ν₁).mp hd₁
    have hint₂ := (naturalGHDomain_def g μ₂ ν₂).mp hd₂
    have hae₁ : (fun x ↦ F (Sum.inl x)) =ᵐ[μ₁] fun x ↦ g (normRnDeriv μ₁ ν₁ x) :=
      (ae_iff.mpr (h₁ (normRnDeriv_disjointSum_inl μ₁ ν₁ μ₂ ν₂))).mono fun _ h ↦ by
        dsimp only [F]; rw [h]
    have hae₂ : (fun y ↦ F (Sum.inr y)) =ᵐ[μ₂] fun y ↦ g (normRnDeriv μ₂ ν₂ y) :=
      (ae_iff.mpr (h₂ (normRnDeriv_disjointSum_inr μ₁ ν₁ μ₂ ν₂))).mono fun _ h ↦ by
        dsimp only [F]; rw [h]
    have h_int_inl : Integrable F (μ₁.map Sum.inl) :=
      (integrable_map_measure hF_meas.aestronglyMeasurable measurable_inl.aemeasurable).mpr
        (hint₁.congr hae₁.symm)
    have h_int_inr : Integrable F (μ₂.map Sum.inr) :=
      (integrable_map_measure hF_meas.aestronglyMeasurable measurable_inr.aemeasurable).mpr
        (hint₂.congr hae₂.symm)
    have h_int_sum :
        ∫ z, g (normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z)
            ∂(disjointSum μ₁ μ₂) =
          ∫ x, g (normRnDeriv μ₁ ν₁ x) ∂μ₁ + ∫ y, g (normRnDeriv μ₂ ν₂ y) ∂μ₂ := by
      change ∫ z, F z ∂(disjointSum μ₁ μ₂) = _
      rw [congrArg (fun m ↦ ∫ z, F z ∂m) (disjointSum_def μ₁ μ₂),
        integral_add_measure h_int_inl h_int_inr,
        integral_map measurable_inl.aemeasurable hF_meas.aestronglyMeasurable,
        integral_map measurable_inr.aemeasurable hF_meas.aestronglyMeasurable,
        integral_congr_ae hae₁, integral_congr_ae hae₂]
    have hm₁ := pas_pos μ₁; have hm₂ := pas_pos μ₂
    have h_phi_eq :
        φ (renyiEntropy p (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)) =
          (μ₁.real Set.univ * φ (renyiEntropy p μ₁ ν₁) +
            μ₂.real Set.univ * φ (renyiEntropy p μ₂ ν₂)) /
            (μ₁.real Set.univ + μ₂.real Set.univ) := by
      dsimp only [φ]
      rw [pas_renyi_phi_eq hp0 hp1 _ _ (disjointSum_ac h₁ h₂) hd₁₂,
        pas_renyi_phi_eq hp0 hp1 μ₁ ν₁ h₁ hd₁, pas_renyi_phi_eq hp0 hp1 μ₂ ν₂ h₂ hd₂,
        disjointSum_real_univ]
      change ((μ₁.real Set.univ + μ₂.real Set.univ)⁻¹ *
          ∫ z, g (normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z)
            ∂(disjointSum μ₁ μ₂)) = _
      rw [h_int_sum]; dsimp only [g]; field_simp [hm₁.ne', hm₂.ne', (add_pos hm₁ hm₂).ne']
    have h_inv := congrArg (Real.invOnSet φ Set.univ) h_phi_eq
    rwa [Real.invOnSet_apply_of_injOn hφ_inj (Set.mem_univ _)] at h_inv
  have hSdc : SimpleDensityContinuousDom (renyiEntropy.{u} p) D φ := by
    rw [simpleDensityContinuousDom_def]
    intro X _ μ _ _ f hm hpos hinv _ hDf fₙ hfₙ hDfₙ hlim
    have hm_pos : 0 < μ.real Set.univ := pas_pos μ
    have h_comp_eq : ∀ t > 0, (φ ∘ atomicScale (renyiEntropy.{u} p)) t = g t := fun t ht ↦ by
      have _ := atomicMeasure_neZero.{u} (inv_pos.mpr ht)
      dsimp only [Function.comp_apply, φ, g]
      rw [atomicScale_def, pas_renyiEntropy_self_eq hp0.ne' hp1,
        atomicMeasure_real_univ (inv_pos.mpr ht).le, Real.log_inv,
        show (1 - p) * -Real.log t = Real.log t * (p - 1) by ring, ← Real.rpow_def_of_pos ht]
    have h_phi_f : ∀ (k : X → ℝ), Measurable k → (∀ x, 0 < k x) →
        Integrable (fun x ↦ (k x)⁻¹) μ → D μ (invWeightedRef μ k) →
        φ (renyiEntropy p μ (invWeightedRef μ k)) =
          (μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ atomicScale (renyiEntropy.{u} p)) (k x) ∂μ := by
      intro k hk_m hk_p hk_inv hk_D
      have _ := invWeightedRef_isFinite hk_p hk_inv
      have _ := invWeightedRef_neZero (μ := μ) hk_m hk_p
      have hμν := ac_invWeightedRef (μ := μ) hk_m hk_p
      have hrn := normRnDeriv_invWeightedRef hk_m hk_p hk_inv
      dsimp only [φ]
      rw [pas_renyi_phi_eq hp0 hp1 μ (invWeightedRef μ k) hμν hk_D]
      congr 1; exact integral_congr_ae (hrn.mono fun x hx ↦ by
        change normRnDeriv μ (invWeightedRef μ k) x ^ (p - 1) =
          (φ ∘ atomicScale (renyiEntropy.{u} p)) (k x)
        rw [hx, h_comp_eq _ (hk_p x)])
    let uₙ : ℕ → ℝ := fun n ↦
      (μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ atomicScale (renyiEntropy.{u} p)) (fₙ n x) ∂μ
    let u : ℝ := (μ.real Set.univ)⁻¹ * ∫ x, (φ ∘ atomicScale (renyiEntropy.{u} p)) (f x) ∂μ
    have hu_eq : φ (renyiEntropy p μ (invWeightedRef μ f)) = u := h_phi_f f hm hpos hinv hDf
    have huₙ_eq (n : ℕ) : φ (renyiEntropy p μ (invWeightedRef μ (fₙ n))) = uₙ n :=
      h_phi_f (fₙ n) (fₙ n).measurable (hfₙ n) (simpleFunc_pos_integrable_inv (fₙ n) (hfₙ n))
        (hDfₙ n)
    have hgf_int : Integrable (fun x ↦ (φ ∘ atomicScale (renyiEntropy.{u} p)) (f x)) μ := by
      have _ := invWeightedRef_isFinite hpos hinv
      have _ := invWeightedRef_neZero (μ := μ) hm hpos
      have hrn := normRnDeriv_invWeightedRef hm hpos hinv
      have hd_int := (naturalGHDomain_def g μ (invWeightedRef μ f)).mp hDf
      exact hd_int.congr (hrn.mono fun x hx ↦ by
        change g (normRnDeriv μ (invWeightedRef μ f) x) =
          (φ ∘ atomicScale (renyiEntropy.{u} p)) (f x)
        rw [hx, h_comp_eq _ (hpos x)])
    have hgfₙ_int (n : ℕ) :
        Integrable (fun x ↦ (φ ∘ atomicScale (renyiEntropy.{u} p)) (fₙ n x)) μ :=
      ((fₙ n).map (φ ∘ atomicScale (renyiEntropy.{u} p))).integrable_of_isFiniteMeasure
    have hu_lim : Tendsto uₙ atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim
      dsimp only [uₙ, u]
      rw [← mul_sub, ← integral_sub (hgfₙ_int n) hgf_int, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hm_pos.le)
    have h_inv_lim :=
      ((Real.continuousOn_invOnSet convex_univ hφ_cont hφ_mono).continuousWithinAt
        ⟨renyiEntropy p μ (invWeightedRef μ f), Set.mem_univ _, hu_eq⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall fun n ↦
            ⟨renyiEntropy p μ (invWeightedRef μ (fₙ n)), Set.mem_univ _, huₙ_eq n⟩))
    rw [← hu_eq, Real.invOnSet_apply_of_injOn hφ_inj (Set.mem_univ _)] at h_inv_lim
    refine h_inv_lim.congr fun n ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← huₙ_eq n, Real.invOnSet_apply_of_injOn hφ_inj (Set.mem_univ _)]
  have _ := thm_ent_char_part3 hD hD_eff hA h1 h2 h3 h4 hEff h5p hSdc
  have _ := (hierarchy_entropy_classes hD hD_eff hA h1 h2 hEff).2.2.1 h3 h5p hSdc h4
  exact ⟨hD, hD_eff, hA, h1, h2, h3, h4, hEff, h5p, hSdc⟩

private lemma pas_tsallis_atomicScale (q : ℝ) {r : ℝ} (hr : 0 < r) :
    atomicScale (tsallisEntropy.{u} q) r = tsallisScale q r := by
  let ν := atomicMeasure.{u} r⁻¹
  have _ := atomicMeasure_neZero.{u} (inv_pos.mpr hr)
  have hν_mass : ν.real Set.univ = r⁻¹ := atomicMeasure_real_univ (inv_pos.mpr hr).le
  have h_ae : (fun x ↦ (ν.rnDeriv ν x).toReal ^ q) =ᵐ[ν] fun _ ↦ (1 : ℝ) :=
    ν.rnDeriv_self.mono fun _ hx ↦ by dsimp only; rw [hx, ENNReal.toReal_one, Real.one_rpow]
  rw [atomicScale_def, tsallisEntropy_def, tsallisScale_def, integral_congr_ae h_ae,
    integral_const, smul_eq_mul, mul_one, hν_mass, Real.inv_rpow hr.le, inv_inv,
    show r ^ q * r⁻¹ = r ^ (q - 1) by
      rw [← Real.rpow_neg_one r, ← Real.rpow_add hr, ← sub_eq_add_neg]]
  ring

/-- **Joint Characterization Witness (Tsallis entropy, `q > 0, q ≠ 1`)**: `tsallisEntropy q`
jointly satisfies every hypothesis of `tsallisEntropy_of_postulate5_postulate4Q` and the Tsallis
branch of `hierarchy_entropy_classes` on `NaturalGHDomain (fun t ↦ t ^ (q - 1))`. -/
theorem tsallisEntropy_characterization_witness {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) :
    let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
      NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))
    BoundedRnDerivIn.{u} D ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)) ∧
      PostulateADom (tsallisEntropy.{u} q) D ∧ Postulate1Dom (tsallisEntropy.{u} q) D ∧
      Postulate2.{u} (tsallisEntropy q) ∧ Postulate4QDom (tsallisEntropy.{u} q) q D ∧
      Postulate5Dom (tsallisEntropy.{u} q) D ∧
      EffectiveSupportInvariantDom (tsallisEntropy.{u} q) D ∧
      SimpleDensityContinuousDom (tsallisEntropy.{u} q) D id ∧
      atomicScale (tsallisEntropy.{u} q) (1 / 2) = tsallisScale q (1 / 2) := by
  let g : ℝ → ℝ := fun t ↦ t ^ (q - 1)
  let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
    NaturalGHDomain.{u} g
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) :=
    (lt_or_gt_of_ne hq1).elim
      (fun h ↦ Or.inr (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr h)))
      fun h ↦ Or.inl ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr h)).mono
        Set.Ioi_subset_Ici_self)
  have hD : BoundedRnDerivIn.{u} D := boundedRnDerivIn_naturalGHDomain hg_cont
  have hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) :=
    fun μ ν _ _ _ _ hμν hd ↦ naturalGHDomain_effective μ ν hμν hd
  have hA := tsallisEntropy_postulateA.{u} hq0 hq1
  have h1_full : Postulate1.{u} (tsallisEntropy q) := by
    rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ _
    rw [tsallisEntropy_def, tsallisEntropy_def,
      map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ,
      pas_integral_rnDeriv_map_equiv T μ ν fun t ↦ t ^ q]
  have h1 := postulate1_imp_dom h1_full D
  have h2 : Postulate2.{u} (tsallisEntropy q) := by
    rw [postulate2_def]; intro p hp
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ),
        tsallisEntropy.{u} q (atomicMeasure.{u} r) (atomicMeasure.{u} r) =
          tsallisScale q r⁻¹ := fun r hr ↦ by
      rw [← pas_tsallis_atomicScale q (inv_pos.mpr hr), atomicScale_def, inv_inv]
    exact ((tsallisScale_continuousOn q).comp (continuousOn_inv₀.mono fun _ hx ↦ ne_of_gt hx)
      (fun _ hx ↦ inv_pos.mpr hx) p hp).congr hcongr (hcongr p hp)
  have h4q := tsallisEntropy_postulate4Q.{u} hq0.ne' hq1
  have h5 := tsallisEntropy_postulate5Dom.{u} hq0.ne' hq1
  have hEff_full : EffectiveSupportInvariant.{u} (tsallisEntropy q) := by
    rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
    rw [tsallisEntropy_def, tsallisEntropy_def, effectiveMeasure_real_univ μ ν hμν,
      pas_effectiveSupport_integral_rnDeriv hμν (ψ := fun t : ℝ ↦ t ^ q)
        (measurable_id.pow_const q) (Real.zero_rpow hq0.ne')]
  have hEff := effectiveSupportInvariant_imp_dom hEff_full D
  have hSdc : SimpleDensityContinuousDom (tsallisEntropy.{u} q) D id := by
    refine pas_simpleDensityContinuousDom_id fun {X} _ μ _ _ f hm hpos hinv hDf ↦ ?_
    let ν := invWeightedRef μ f
    have _ := invWeightedRef_isFinite hpos hinv
    have _ := invWeightedRef_neZero (μ := μ) hm hpos
    have hμν := ac_invWeightedRef (μ := μ) hm hpos
    have hrn := normRnDeriv_invWeightedRef hm hpos hinv
    have hint := (naturalGHDomain_def g μ ν).mp hDf
    obtain ⟨t, ht, ht_eq⟩ := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (ae_normRnDeriv_pos hμν) hint
    have h_ts_eq : tsallisEntropy q μ ν =
        (1 - (μ.real Set.univ)⁻¹ * ∫ x, g (normRnDeriv μ ν x) ∂μ) / (q - 1) := by
      rw [tsallisEntropy_eq_genGHEntropy hq0.ne' hq1 hμν hint, genGHEntropy_def,
        quasiArithmeticMean_def]
      nth_rw 1 [← ht_eq]
      rw [Real.invOnSet_apply_of_injOn (hg_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) ht]
      change (1 - g t) / (q - 1) = _; rw [ht_eq]
    have hm_pos := pas_pos μ
    have h_one : (1 : ℝ) = (μ.real Set.univ)⁻¹ * ∫ _ : X, (1 : ℝ) ∂μ := by
      rw [integral_const, smul_eq_mul, mul_one, inv_mul_cancel₀ hm_pos.ne']
    rw [h_ts_eq]
    nth_rw 1 [h_one]
    rw [← mul_sub, ← integral_sub (integrable_const 1) hint, div_eq_inv_mul, mul_left_comm,
      ← integral_const_mul]
    congr 1; exact integral_congr_ae (hrn.mono fun x hx ↦ by
      dsimp only [Function.comp_apply, id_eq, g]
      rw [hx, pas_tsallis_atomicScale q (hpos x), tsallisScale_def, div_eq_inv_mul])
  have hhalf := pas_tsallis_atomicScale.{u} q (by norm_num : (0 : ℝ) < 1 / 2)
  have _ := @tsallisEntropy_of_postulate5_postulate4Q (tsallisEntropy.{u} q) D hD hD_eff q hq0 hq1
    hA h1 h2 h4q h5 hEff hSdc hhalf
  have _ := fun {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] ↦
    (hierarchy_entropy_classes hD hD_eff hA h1 h2 hEff).2.2.2.2.2
      hq0 hq1 h4q h5 hSdc hhalf μ ν
  exact ⟨hD, hD_eff, hA, h1, h2, h4q, h5, hEff, hSdc, hhalf⟩

/-- **Joint Postulate 5'-Derivation Witness (Shannon entropy)**: `shannonEntropy` satisfies every
hypothesis of `prop_derive_postulate5Prime` jointly on `NaturalGHDomain Real.log` with
`I = Set.univ`, including `PostulateBDom`, `PostulateCDom`, mass-independent realization, and
continuity and strict coordinate monotonicity of `disjointSumLawDom`. -/
theorem shannonEntropy_derive_postulate5Prime_witness :
    let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
      NaturalGHDomain.{u} Real.log
    (∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
      [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
      [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
      D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)) ∧
      Postulate1Dom shannonEntropy.{u} D ∧ PostulateBDom shannonEntropy.{u} D ∧
      PostulateCDom shannonEntropy.{u} D ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → D μ ν → shannonEntropy μ ν ∈ (Set.univ : Set ℝ)) ∧
      (∀ a > 0, ∀ x ∈ (Set.univ : Set ℝ), ∃ (X : Type u) (_ : MeasurableSpace X)
        (μ ν : Measure X) (_ : NeZero μ) (_ : IsFiniteMeasure μ)
        (_ : NeZero ν) (_ : IsFiniteMeasure ν),
        μ ≪ ν ∧ D μ ν ∧ μ.real Set.univ = a ∧ shannonEntropy μ ν = x) ∧
      (∀ a b : ℝ, 0 < a → 0 < b →
        ContinuousOn (fun p : ℝ × ℝ ↦ disjointSumLawDom shannonEntropy.{u} D a b p.1 p.2)
          (Set.univ ×ˢ Set.univ)) ∧
      (∀ a b : ℝ, 0 < a → 0 < b → ∀ z ∈ (Set.univ : Set ℝ),
        StrictMonoOn (fun x ↦ disjointSumLawDom shannonEntropy.{u} D a b x z) Set.univ ∧
          StrictMonoOn (fun y ↦ disjointSumLawDom shannonEntropy.{u} D a b z y) Set.univ) := by
  let D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop :=
    NaturalGHDomain.{u} Real.log
  have hS := shannonEntropy_satisfies_postulate_hierarchy.{u}
  have hD_sum : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
      [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁] [IsFiniteMeasure ν₁]
      [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ →
      D (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) :=
    fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 ↦
      naturalGHDomain_disjointSum μ₁ ν₁ μ₂ ν₂ h1 h2 hd1 hd2
  have h1 := postulate1_imp_dom hS.2.1 D
  have h5 : Postulate5Dom shannonEntropy.{u} D := hS.2.2.2.2.2.2.2.1
  rw [postulate5Dom_def] at h5
  have hB : PostulateBDom shannonEntropy.{u} D := by
    rw [postulateBDom_def]
    intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂ heq
    rw [h5 μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂, ← heq]
    have hsum : μ₁.real Set.univ + μ₂.real Set.univ ≠ 0 :=
      (add_pos (pas_pos μ₁) (pas_pos μ₂)).ne'
    field_simp [hsum]
  have hC : PostulateCDom shannonEntropy.{u} D := by
    rw [postulateCDom_def]
    intro X₁ Y₁ X₂ Y₂ _ _ _ _ μ₁ ν₁ μ₂ ν₂ μ₁' ν₁' μ₂' ν₂'
      _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₁' h₂' hd₁ hd₂ hd₁' hd₂' hd₁₂ hd₁₂'
      hm₁ hm₂ hx hy
    rw [h5 μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂, h5 μ₁' ν₁' μ₂' ν₂' h₁' h₂' hd₁' hd₂' hd₁₂',
      hm₁, hm₂, hx, hy]
  have h_range : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → shannonEntropy μ ν ∈ (Set.univ : Set ℝ) :=
    fun _ _ _ _ _ _ _ _ ↦ Set.mem_univ _
  have h_realize : ∀ a > 0, ∀ x ∈ (Set.univ : Set ℝ), ∃ (X : Type u) (_ : MeasurableSpace X)
      (μ ν : Measure X) (_ : NeZero μ) (_ : IsFiniteMeasure μ)
      (_ : NeZero ν) (_ : IsFiniteMeasure ν),
      μ ≪ ν ∧ D μ ν ∧ μ.real Set.univ = a ∧ shannonEntropy μ ν = x := by
    intro a ha x _
    let ν : Measure PUnit.{u + 1} := atomicMeasure.{u} (Real.exp x)
    let μ : Measure PUnit.{u + 1} := ENNReal.ofReal (a / Real.exp x) • ν
    have hν_ne : NeZero ν := atomicMeasure_neZero.{u} (Real.exp_pos x)
    have hν_fin : IsFiniteMeasure ν := inferInstance
    have hc_pos : 0 < a / Real.exp x := div_pos ha (Real.exp_pos x)
    have hμ_eq : μ = atomicMeasure.{u} a := by
      dsimp only [μ, ν]; rw [atomicMeasure_def, atomicMeasure_def, smul_smul,
        ← ENNReal.ofReal_mul hc_pos.le, div_mul_cancel₀ _ (Real.exp_pos x).ne']
    have hμ_ne : NeZero μ := hμ_eq ▸ atomicMeasure_neZero.{u} ha
    have hμ_fin : IsFiniteMeasure μ := hμ_eq ▸ inferInstance
    have hμν : μ ≪ ν := Measure.smul_absolutelyContinuous
    have hD_μν : D μ ν := by
      change NaturalGHDomain.{u} Real.log μ ν
      rw [naturalGHDomain_def]
      exact (integrable_const (Real.log (ν.real Set.univ)⁻¹)).congr
        ((normRnDeriv_smul_self_ae ν hc_pos).mono fun _ hx' ↦ by
          dsimp only; rw [hx'])
    have hm_a : μ.real Set.univ = a := by
      rw [hμ_eq, atomicMeasure_real_univ ha.le]
    have hH_x : shannonEntropy μ ν = x := by
      rw [shannonEntropy_smul_self ν hc_pos, atomicMeasure_real_univ (Real.exp_pos x).le,
        Real.log_exp]
    exact ⟨PUnit.{u + 1}, inferInstance, μ, ν, hμ_ne, hμ_fin, hν_ne, hν_fin,
      hμν, hD_μν, hm_a, hH_x⟩
  have hF_eq : ∀ {a b : ℝ}, 0 < a → 0 < b → ∀ x y : ℝ,
      disjointSumLawDom shannonEntropy.{u} D a b x y = (a * x + b * y) / (a + b) := by
    intro a b ha hb x y
    obtain ⟨X, _, μ₁, ν₁, _, _, _, _, h₁, hd₁, hm₁, hx₁⟩ := h_realize a ha x (Set.mem_univ x)
    obtain ⟨Y, _, μ₂, ν₂, _, _, _, _, h₂, hd₂, hm₂, hy₂⟩ := h_realize b hb y (Set.mem_univ y)
    have _ := disjointSum_neZero_left μ₁ μ₂
    have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
    have hd₁₂ := hD_sum μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂
    rw [← hm₁, ← hm₂, ← hx₁, ← hy₂,
      ← disjointSumLawDom_eq_of_postulateCDom hC μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂,
      h5 μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂, hm₁, hm₂, hx₁, hy₂]
  have hF_cont : ∀ a b : ℝ, 0 < a → 0 < b →
      ContinuousOn (fun p : ℝ × ℝ ↦ disjointSumLawDom shannonEntropy.{u} D a b p.1 p.2)
        (Set.univ ×ˢ Set.univ) := by
    intro a b ha hb
    refine Continuous.continuousOn ?_
    have hfun : (fun p : ℝ × ℝ ↦ disjointSumLawDom shannonEntropy.{u} D a b p.1 p.2) =
        fun p : ℝ × ℝ ↦ (a * p.1 + b * p.2) / (a + b) :=
      funext fun p ↦ hF_eq ha hb p.1 p.2
    rw [hfun]
    exact ((continuous_const.mul continuous_fst).add
      (continuous_const.mul continuous_snd)).div_const (a + b)
  have hF_mono : ∀ a b : ℝ, 0 < a → 0 < b → ∀ z ∈ (Set.univ : Set ℝ),
      StrictMonoOn (fun x ↦ disjointSumLawDom shannonEntropy.{u} D a b x z) Set.univ ∧
        StrictMonoOn (fun y ↦ disjointSumLawDom shannonEntropy.{u} D a b z y) Set.univ := by
    intro a b ha hb z _
    have hab : 0 < a + b := add_pos ha hb
    refine ⟨fun x₁ _ x₂ _ hx ↦ ?_, fun y₁ _ y₂ _ hy ↦ ?_⟩
    · dsimp only; rw [hF_eq ha hb x₁ z, hF_eq ha hb x₂ z]
      exact div_lt_div_of_pos_right (by gcongr) hab
    · dsimp only; rw [hF_eq ha hb z y₁, hF_eq ha hb z y₂]
      exact div_lt_div_of_pos_right (by gcongr) hab
  have _ := @prop_derive_postulate5Prime shannonEntropy.{u} D hD_sum h1 hB hC
    Set.univ convex_univ Set.nontrivial_univ h_range h_realize hF_cont hF_mono
  exact ⟨hD_sum, h1, hB, hC, h_range, h_realize, hF_cont, hF_mono⟩

end Papers.arxiv_2608_13917
