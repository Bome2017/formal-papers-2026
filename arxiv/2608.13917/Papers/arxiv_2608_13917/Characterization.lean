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

public import PaperLib.Analysis.QuasiArithmeticMean.Measure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.Topology.ContinuousOn
public import Papers.arxiv_2608_13917.Admissibility
public import Papers.arxiv_2608_13917.CharacterizationExtra
public import Papers.arxiv_2608_13917.Definitions
public import Papers.arxiv_2608_13917.FDivergenceAndProcessing
public import Papers.arxiv_2608_13917.Postulates
public import Papers.arxiv_2608_13917.PowerMeanEntropies

import PaperLib.Analysis.QuasiArithmeticMean.Comparison
import PaperLib.Analysis.QuasiArithmeticMean.Interval
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Entropy Characterization Theorem, Tsallis Branch, and Postulate Hierarchy

Formalizes the four-part Entropy Characterization Theorem (`thm:ent-char`) on bounded-density-closed
natural domains `D`, the Tsallis `4_q` characterization branch (`ex:tsallis`, `0 < q`), and the
summary postulate hierarchy (`rem:summary`, `fig:postulate-tree`) from Daniel Lazarev,
*"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`), building on
`CharacterizationExtra` (`prop:derive-5'`).

## Main declarations

* `Papers.arxiv_2608_13917.thm_ent_char_part1`,
  `Papers.arxiv_2608_13917.atomicScale_half_eq_log_two`,
  `Papers.arxiv_2608_13917.thm_ent_char_part2`, `Papers.arxiv_2608_13917.thm_ent_char_part3`,
  `Papers.arxiv_2608_13917.thm_ent_char_part4_of_postulate4Int`,
  `Papers.arxiv_2608_13917.thm_ent_char_part4_of_postulate4_5`,
  `Papers.arxiv_2608_13917.tsallisScale`, `Papers.arxiv_2608_13917.tsallisScale_def`,
  `Papers.arxiv_2608_13917.tsallisScale_continuousOn`,
  `Papers.arxiv_2608_13917.tsallisScale_strictAntiOn`,
  `Papers.arxiv_2608_13917.tsallisScale_q_additive`,
  `Papers.arxiv_2608_13917.atomicScale_eq_tsallisScale_of_postulate4Q`,
  `Papers.arxiv_2608_13917.tsallisEntropy_of_postulate5_postulate4Q`,
  `Papers.arxiv_2608_13917.tsallisEntropy_postulate5Dom`,
  `Papers.arxiv_2608_13917.shannonEntropy_postulate4Int`,
  `Papers.arxiv_2608_13917.shannonEntropy_postulate4Dom`,
  `Papers.arxiv_2608_13917.renyiEntropy_postulate4Dom`,
  `Papers.arxiv_2608_13917.hierarchy_postulate4_5_imp_postulate4_5Prime`,
  `Papers.arxiv_2608_13917.hierarchy_postulate4_5Prime_imp_postulateA_5Prime_4At`,
  `Papers.arxiv_2608_13917.hierarchy_postulateA_5Prime_4At_imp_postulateA_5Prime`,
  `Papers.arxiv_2608_13917.hierarchy_entropy_classes`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`):
`thm:ent-char` (`L493-538`, proof `L2096-2394`) and `rem:summary`/`fig:postulate-tree`/
`ex:tsallis` (`L563-772`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

section CharHelpers

private lemma char_neZero_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [NeZero μ] [NeZero ν] [IsFiniteMeasure ν] :
    NeZero (μ.prod ν) := ⟨fun h ↦ by
  have h0 : (μ.prod ν) Set.univ = 0 := by rw [h]; rfl
  rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h0
  exact h0.elim (fun hl ↦ NeZero.ne μ (Measure.measure_univ_eq_zero.mp hl))
    fun hr ↦ NeZero.ne ν (Measure.measure_univ_eq_zero.mp hr)⟩

private lemma char_twoPoint_measurable (ψ : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ) :
    Measurable ψ := by
  rw [show ψ = Sum.elim (fun _ ↦ ψ (Sum.inl PUnit.unit)) (fun _ ↦ ψ (Sum.inr PUnit.unit)) from
    funext fun x ↦ by rcases x with ⟨⟩ | ⟨⟩ <;> rfl]
  exact Measurable.sumElim measurable_const measurable_const

private lemma char_twoPoint_integrable
    {μ : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1})} [IsFiniteMeasure μ]
    (φ : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ) : Integrable φ μ :=
  Integrable.of_bound (char_twoPoint_measurable φ).aestronglyMeasurable
    (max ‖φ (Sum.inl PUnit.unit)‖ ‖φ (Sum.inr PUnit.unit)‖)
    (Eventually.of_forall fun x ↦ by
      rcases x with ⟨⟩ | ⟨⟩ <;> [exact le_max_left _ _; exact le_max_right _ _])

private lemma char_twoPointWeightedMeasure_integral {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (φ : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ) :
    ∫ x, φ x ∂(twoPointWeightedMeasure.{u} a b) =
      a * φ (Sum.inl PUnit.unit) + b * φ (Sum.inr PUnit.unit) := by
  have _ : IsFiniteMeasure (ENNReal.ofReal a •
      (Measure.dirac (Sum.inl PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure (ENNReal.ofReal b •
      (Measure.dirac (Sum.inr PUnit.unit) : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}))) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hsm := (char_twoPoint_measurable φ).stronglyMeasurable
  rw [twoPointWeightedMeasure_def,
    integral_add_measure (char_twoPoint_integrable φ) (char_twoPoint_integrable φ),
    integral_smul_measure, integral_smul_measure, integral_dirac' φ _ hsm,
    integral_dirac' φ _ hsm, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

private lemma char_twoPoint_oneTwo_not_const :
    ¬ ∃ c : ℝ, 0 < c ∧
      (Sum.elim (fun _ : PUnit.{u + 1} ↦ (1 : ℝ)) (fun _ ↦ 2)) =ᵐ[twoPointWeightedMeasure.{u}
        (1 / 2) (1 / 2)] fun _ ↦ c := by
  let μ := twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)
  let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  rintro ⟨c, _, hfc⟩; rw [EventuallyEq, ae_iff] at hfc
  have h_pt : ∀ z, 0 < μ {z} → f z = c := fun z hz ↦ by
    by_contra h
    exact (hz.trans_le (measure_mono (show {z} ⊆ {x | ¬f x = c} from
      Set.singleton_subset_iff.mpr h))).ne' hfc
  have hm_inl : MeasurableSet ({Sum.inl (PUnit.unit : PUnit.{u + 1})} :
      Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
    (show ({Sum.inl PUnit.unit} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inl '' Set.univ from by
      ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸ MeasurableSet.univ.inl_image
  have hm_inr : MeasurableSet ({Sum.inr (PUnit.unit : PUnit.{u + 1})} :
      Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
    (show ({Sum.inr PUnit.unit} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inr '' Set.univ from by
      ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸ MeasurableSet.univ.inr_image
  have h_inl := h_pt (Sum.inl PUnit.unit) (by
    dsimp only [μ]
    rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hm_inl, Set.indicator_of_mem rfl, Pi.one_apply, mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) le_self_add)
  have h_inr := h_pt (Sum.inr PUnit.unit) (by
    dsimp only [μ]
    rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' (Sum.inr PUnit.unit) hm_inr, Set.indicator_of_mem rfl, Pi.one_apply,
      mul_one]
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num)) le_add_self)
  norm_num [f] at h_inl h_inr; linarith

private lemma char_twoPoint_oneTwo_powerMean_lt {r s : ℝ} (hrs : r < s) :
    powerMean (twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)) r
        (Sum.elim (fun _ : PUnit.{u + 1} ↦ (1 : ℝ)) (fun _ ↦ 2)) <
      powerMean (twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)) s
        (Sum.elim (fun _ : PUnit.{u + 1} ↦ (1 : ℝ)) (fun _ ↦ 2)) := by
  let μ := twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)
  have _ : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl (by norm_num : (0 : ℝ) < 1 / 2))
  let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
  have hf_pos : ∀ᵐ z ∂μ, 0 < f z :=
    Eventually.of_forall fun z ↦ by rcases z with ⟨⟩ | ⟨⟩ <;> norm_num [f]
  have hr_int : if r = 0 then Integrable (fun z ↦ Real.log (f z)) μ
      else Integrable (fun z ↦ f z ^ r) μ := by split_ifs <;> exact char_twoPoint_integrable _
  have hs_int : if s = 0 then Integrable (fun z ↦ Real.log (f z)) μ
      else Integrable (fun z ↦ f z ^ s) μ := by split_ifs <;> exact char_twoPoint_integrable _
  exact lt_of_le_of_ne (powerMean_mono hrs.le hf_pos hr_int hs_int)
    (mt (powerMean_eq_iff hrs hf_pos hr_int hs_int).mp char_twoPoint_oneTwo_not_const)

private lemma char_shannon_of_log_gen
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    {g : ℝ → ℝ} {a b : ℝ} (ha : a ≠ 0) (hg : ∀ t > 0, g t = a * Real.log t + b)
    (h_rep : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → NaturalGHDomain.{u} g μ ν → D μ ν → H μ ν = genGEntropy g μ ν)
    {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
    [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hD_μν : D μ ν)
    (h_sh_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν) :
    H μ ν = shannonEntropy μ ν := by
  have hg' : ∀ t > 0, g t = if (0 : ℝ) = 0 then a * Real.log t + b else a * t ^ (0 : ℝ) + b :=
    fun t ht ↦ by simp [hg t ht]
  have h_ae : (fun x ↦ g (normRnDeriv μ ν x)) =ᵐ[μ] fun x ↦ a * Real.log (normRnDeriv μ ν x) + b :=
    (ae_normRnDeriv_pos hμν).mono fun x hx ↦ hg _ hx
  have h_dom : NaturalGHDomain.{u} g μ ν := (naturalGHDomain_def g μ ν).mpr
    ((((integrable_rnDeriv_mul_log_iff hμν).mp h_sh_int).const_mul a).add
      (integrable_const b) |>.congr h_ae.symm)
  rw [h_rep μ ν hμν h_dom hD_μν, genGEntropy_def,
    quasiArithmeticMean_eq_powerMean_of_generator ha hg'
      (ae_normRnDeriv_pos hμν) ((naturalGHDomain_def g μ ν).mp h_dom),
    ← (shannonEntropy_eq_neg_log_powerMean_zero hμν h_sh_int).1]

end CharHelpers

/-! ### 1. Entropy Characterization Part (1) (`thm:ent-char`, `L493-528`, `L2096-2306`) -/

/-- **Theorem `thm:ent-char` Part (1)** (`L493-528`, proof `L2096-2306`): on any domain `D`
containing bounded-density pairs (`BoundedRnDerivIn D`) and closed under effective-support
restriction, under Postulates A, 1–2, effective-support invariance, Postulate 5', and
simple-density continuity on `D`, `H` agrees with `genGHEntropy (φ ∘ atomicScale H) (atomicScale H)`
on `NaturalGHDomain ∩ D`, and `φ ∘ atomicScale H` is continuous, strictly monotone, and
admissible (`AdmissibleGen`). -/
theorem thm_ent_char_part1
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (hEff : EffectiveSupportInvariantDom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ)
    (hSdc : SimpleDensityContinuousDom.{u} H D φ) :
    let g := φ ∘ atomicScale H
    ContinuousOn g (Set.Ioi 0) ∧
      (StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) ∧
      AdmissibleGen g ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → NaturalGHDomain.{u} g μ ν → D μ ν →
        H μ ν = genGHEntropy g (atomicScale H) μ ν) := by
  intro g
  obtain ⟨hI_conv, hφ_cont, hφ_mono, h_range, _⟩ := (postulate5PrimeOnDom_def H D I φ).mp h5p
  have hh_cont := continuousOn_atomicScale_of_postulate2 h2
  have hh_anti := strictAntiOn_atomicScale hD hA h1 hEff
  have hh_mem : Set.MapsTo (atomicScale H) (Set.Ioi 0) I := fun r hr ↦ by
    have _ := atomicMeasure_neZero (inv_pos.mpr hr); rw [atomicScale_def]
    exact h_range _ _ .rfl (boundedRnDerivIn_self hD _)
  have hg_cont : ContinuousOn g (Set.Ioi 0) := hφ_cont.comp hh_cont hh_mem
  have hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) :=
    hφ_mono.elim (fun h ↦ Or.inr fun _ ha _ hb hab ↦ h (hh_mem hb) (hh_mem ha) (hh_anti ha hb hab))
      fun h ↦ Or.inl fun _ ha _ hb hab ↦ h (hh_mem hb) (hh_mem ha) (hh_anti ha hb hab)
  have h_rep : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → NaturalGHDomain.{u} g μ ν → D μ ν → H μ ν = genGHEntropy g (atomicScale H) μ ν := by
    intro X _ μ ν _ _ _ _ hμν hdom hD_μν
    let μ' := effectiveMeasure μ ν; let ν' := effectiveRefMeasure μ ν
    have _ := effectiveMeasure_isFinite μ ν; have _ := effectiveRefMeasure_isFinite μ ν
    have _ := effectiveMeasure_neZero μ ν hμν; have _ := effectiveRefMeasure_neZero μ ν hμν
    have hμ'ν' := effectiveMeasure_ac hμν; have hmap := map_subtype_val_effectiveMeasure μ ν hμν
    have hD' : D μ' ν' := hD_eff μ ν hμν hD_μν
    have hdom_nat := (naturalGHDomain_def g μ ν).mp hdom
    have hdom' : Integrable (fun y ↦ g (normRnDeriv μ' ν' y)) μ' :=
      ((integrable_map_measure (by rw [hmap]; exact hdom_nat.aestronglyMeasurable)
        measurable_subtype_coe.aemeasurable).mp (by rw [hmap]; exact hdom_nat)).congr
        ((normRnDeriv_effective μ ν hμν).mono fun y hy ↦ by
          change g (normRnDeriv μ ν y.1) = g (normRnDeriv μ' ν' y); rw [hy])
    let f : effectiveSupport μ ν → ℝ :=
      fun y ↦ if 0 < normRnDeriv μ' ν' y then normRnDeriv μ' ν' y else 1
    have hf_meas : Measurable f := Measurable.ite
      (measurableSet_lt measurable_const (measurable_normRnDeriv μ' ν'))
      (measurable_normRnDeriv μ' ν') measurable_const
    have hf_pos : ∀ y, 0 < f y := fun y ↦ by
      dsimp only [f]; split_ifs with h <;> [exact h; norm_num]
    have hf_ae : f =ᵐ[μ'] normRnDeriv μ' ν' := (ae_normRnDeriv_pos hμ'ν').mono fun y hy ↦ by
      dsimp only [f]; exact ite_eq_left_iff.mpr fun h0 ↦ absurd hy h0
    have hgf_int : Integrable (fun y ↦ g (f y)) μ' :=
      hdom'.congr (hf_ae.symm.mono fun _ hy ↦ by dsimp only; rw [hy])
    have hν'_eq : invWeightedRef μ' f = ν' := by
      have hpos_ν' : ∀ᵐ y ∂ν', 0 < (μ'.rnDeriv ν' y).toReal := by
        filter_upwards [(effectiveRefMeasure_ac μ ν) (Measure.rnDeriv_pos hμ'ν'),
          Measure.rnDeriv_lt_top μ' ν'] with y hy0 hyt
        exact ENNReal.toReal_pos hy0.ne' hyt.ne
      have h_dens : (fun x ↦ ENNReal.ofReal (μ'.real Set.univ * f x)⁻¹) =ᵐ[μ']
          fun x ↦ ENNReal.ofReal (μ'.real Set.univ * normRnDeriv μ' ν' x)⁻¹ :=
        hf_ae.mono fun _ hy ↦ by dsimp only; rw [hy]
      rw [invWeightedRef_def, withDensity_congr_ae h_dens, ← invWeightedRef_def,
        invWeightedRef_normRnDeriv hμ'ν' hpos_ν']
    obtain ⟨rₙ, hrₙ_pos, hrₙ_bnd, hrₙ_l1, _⟩ := exists_simpleFunc_tendsto_l1 μ' hf_meas
      (Eventually.of_forall hf_pos) hg_cont hg_mono hgf_int
    have hm'_pos : 0 < μ'.real Set.univ :=
      ENNReal.toReal_pos (NeZero.ne (μ' Set.univ)) (measure_ne_top μ' _)
    have h_l1_norm : Tendsto (fun n ↦ (μ'.real Set.univ)⁻¹ *
        ∫ y, |g (rₙ n y) - g (f y)| ∂μ') atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hrₙ_l1
    have hD_f : D μ' (invWeightedRef μ' f) := hν'_eq.symm ▸ hD'
    have hD_rn : ∀ n, D μ' (invWeightedRef μ' (rₙ n)) := fun n ↦ by
      obtain ⟨a, b, ha, hab, hmem⟩ := hrₙ_bnd n
      have _ : IsFiniteMeasure (invWeightedRef μ' (rₙ n)) :=
        invWeightedRef_isFinite (hrₙ_pos n) (simpleFunc_pos_integrable_inv (rₙ n) (hrₙ_pos n))
      have _ : NeZero (invWeightedRef μ' (rₙ n)) :=
        invWeightedRef_neZero (rₙ n).measurable (hrₙ_pos n)
      refine ((boundedRnDerivIn_def D).mp hD) ha hab μ' _
        (ac_invWeightedRef (rₙ n).measurable (hrₙ_pos n)) ?_
      filter_upwards [normRnDeriv_invWeightedRef (rₙ n).measurable (hrₙ_pos n)
        (simpleFunc_pos_integrable_inv (rₙ n) (hrₙ_pos n))] with y hy
      rw [hy]; exact hmem y
    have h_sdc := (simpleDensityContinuousDom_def H D φ).mp hSdc μ' f hf_meas hf_pos
      ((integrable_inv_normRnDeriv hμ'ν').congr (hf_ae.symm.mono fun _ hy ↦ by
        dsimp only; rw [hy])) hgf_int hD_f rₙ hrₙ_pos hD_rn h_l1_norm
    rw [hν'_eq] at h_sdc
    have h_int_rn : ∀ n, Integrable (fun y ↦ g (rₙ n y)) μ' :=
      fun n ↦ ((rₙ n).map g).integrable_of_isFiniteMeasure
    let uₙ : ℕ → ℝ := fun n ↦ (μ'.real Set.univ)⁻¹ * ∫ y, g (rₙ n y) ∂μ'
    let u : ℝ := (μ'.real Set.univ)⁻¹ * ∫ y, g (f y) ∂μ'
    have hu_lim : Tendsto uₙ atTop (𝓝 u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h_l1_norm
      dsimp only [uₙ, u]
      rw [← mul_sub, ← integral_sub (h_int_rn n) hgf_int, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr hm'_pos.le)]
      exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (inv_nonneg.mpr hm'_pos.le)
    obtain ⟨t, ht, hgt⟩ := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (Eventually.of_forall hf_pos) hgf_int
    have h_inv_lim :=
      ((Real.continuousOn_invOnSet hI_conv hφ_cont hφ_mono).continuousWithinAt
        ⟨atomicScale H t, hh_mem ht, hgt⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_lim
          (Eventually.of_forall fun n ↦ by
            obtain ⟨s, hs, hgs⟩ := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
              (Eventually.of_forall (hrₙ_pos n)) (h_int_rn n)
            exact ⟨atomicScale H s, hh_mem hs, hgs⟩))
    have h_H'_eq : H μ' ν' = Real.invOnSet φ I u := tendsto_nhds_unique
      (h_sdc.congr fun n ↦ simpleFunc_entropy_eq hD hA h1 h5p μ' (rₙ n) (hrₙ_pos n)) h_inv_lim
    have h_inv_eq : Real.invOnSet φ I u = atomicScale H (Real.invOnSet g (Set.Ioi 0) u) := by
      dsimp only [u]
      rw [← hgt, Real.invOnSet_apply_of_injOn (hg_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) ht]
      exact Real.invOnSet_apply_of_injOn
        (hφ_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) (hh_mem ht)
    have hu_norm : u = (μ'.real Set.univ)⁻¹ * ∫ y, g (normRnDeriv μ' ν' y) ∂μ' := by
      dsimp only [u]; congr 1; exact integral_congr_ae (hf_ae.mono fun _ hy ↦ congrArg g hy)
    rw [((effectiveSupportInvariantDom_def H D).mp hEff) μ ν hμν hD_μν, h_H'_eq, h_inv_eq, hu_norm,
      ← quasiArithmeticMean_def, ← genGHEntropy_def g (atomicScale H) μ' ν',
      ← genGHEntropy_effective g (atomicScale H) μ ν hμν hdom_nat.aestronglyMeasurable]
  refine ⟨hg_cont, hg_mono, ?_, h_rep⟩
  rw [admissibleGen_iff_ite hg_mono]
  refine strictConvex_or_concave_inv_of_twoPoint_dom g hg_cont hg_mono
    fun {a b t} ha hb hab ht0 ht1 ↦ ?_
  let μ := twoPointWeightedMeasure.{u} t (1 - t)
  let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ a⁻¹) (fun _ ↦ b⁻¹)
  have hμ_ne : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl ht0)
  have hf_meas : Measurable f := char_twoPoint_measurable.{u} f
  have hf_pos : ∀ x, 0 < f x := fun x ↦ by
    rcases x with ⟨⟩ | ⟨⟩ <;> exact inv_pos.mpr ‹_›
  have hf_inv : Integrable (fun x ↦ (f x)⁻¹) μ := char_twoPoint_integrable _
  let ν := invWeightedRef μ f
  have _ : IsFiniteMeasure ν := invWeightedRef_isFinite hf_pos hf_inv
  have _ : NeZero ν := invWeightedRef_neZero hf_meas hf_pos
  have hμν : μ ≪ ν := ac_invWeightedRef hf_meas hf_pos
  have hrn := normRnDeriv_invWeightedRef hf_meas hf_pos hf_inv
  have hD_μν : D μ ν := by
    refine ((boundedRnDerivIn_def D).mp hD) (lt_min (inv_pos.mpr ha) (inv_pos.mpr hb)) min_le_max
      μ ν hμν ?_
    filter_upwards [hrn] with x hx; rw [hx]
    rcases x with ⟨⟩ | ⟨⟩ <;>
      [exact ⟨min_le_left _ _, le_max_left _ _⟩; exact ⟨min_le_right _ _, le_max_right _ _⟩]
  have hdom_μν : NaturalGHDomain.{u} g μ ν :=
    (naturalGHDomain_def g μ ν).mpr ((char_twoPoint_integrable _).congr
      (hrn.mono fun _ hx ↦ congrArg g hx.symm))
  have hqam_pos := quasiArithmeticMean_pos hg_cont (Eventually.of_forall hf_pos)
    (char_twoPoint_integrable (μ := μ) _)
  have hpm_pos := powerMean_pos_of_integrable (-1) (Eventually.of_forall hf_pos) fun _ ↦
    hf_inv.congr (Eventually.of_forall fun _ ↦ (Real.rpow_neg_one _).symm)
  have hν_inv : (ν.real Set.univ)⁻¹ = powerMean μ (-1) f := by
    rw [invWeightedRef_real_univ (Eventually.of_forall hf_pos) hf_inv, inv_inv]
  have hH_μν : H μ ν = atomicScale H (quasiArithmeticMean g f μ) := by
    rw [h_rep μ ν hμν hdom_μν hD_μν, genGHEntropy_def, quasiArithmeticMean_congr_ae hrn]
  have hH_νν : H ν ν = atomicScale H (powerMean μ (-1) f) := by
    rw [h_rep ν ν .rfl (naturalGHDomain_self g ν) (boundedRnDerivIn_self hD ν),
      genGHEntropy_self hg_mono ν, hν_inv]
  have h_not_prop : ¬ ∃ c : ℝ, 0 < c ∧ μ = ENNReal.ofReal c • ν := by
    rintro ⟨c, hc, hμc⟩
    have hrn_c := normRnDeriv_smul_self_ae ν hc
    rw [← hμc] at hrn_c
    have h_const : ∀ᵐ x ∂μ, f x = (ν.real Set.univ)⁻¹ :=
      hrn.mp (hrn_c.mono fun _ h2 h1 ↦ h1.symm.trans h2)
    have hm_inl : MeasurableSet ({Sum.inl (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
      (show ({Sum.inl PUnit.unit} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inl '' Set.univ
        from by ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸ MeasurableSet.univ.inl_image
    have hm_inr : MeasurableSet ({Sum.inr (PUnit.unit : PUnit.{u + 1})} :
        Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) :=
      (show ({Sum.inr PUnit.unit} : Set (PUnit.{u + 1} ⊕ PUnit.{u + 1})) = Sum.inr '' Set.univ
        from by ext x; rcases x with ⟨⟩ | ⟨⟩ <;> simp) ▸ MeasurableSet.univ.inr_image
    have hμ_inl_pos : 0 < μ {Sum.inl PUnit.unit} := by
      dsimp only [μ]
      rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hm_inl, Measure.dirac_apply' _ hm_inl]
      simp [ENNReal.ofReal_pos.mpr ht0]
    have hμ_inr_pos : 0 < μ {Sum.inr PUnit.unit} := by
      dsimp only [μ]
      rw [twoPointWeightedMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
        Measure.dirac_apply' _ hm_inr, Measure.dirac_apply' _ hm_inr]
      simp [ENNReal.ofReal_pos.mpr (sub_pos.mpr ht1)]
    have h_pt : ∀ z, 0 < μ {z} → f z = (ν.real Set.univ)⁻¹ := fun z hz ↦ by
      by_contra h
      exact (hz.trans_le (measure_mono (Set.singleton_subset_iff.mpr h))).ne'
        (ae_iff.mp h_const)
    exact inv_injective.ne hab ((h_pt _ hμ_inl_pos).trans (h_pt _ hμ_inr_pos).symm)
  have hA' := (postulateADom_def H D).mp hA
  have hH_lt : H μ ν < H ν ν :=
    lt_of_le_of_ne (hA'.1 μ ν hμν hD_μν).1 (mt (hA'.1 μ ν hμν hD_μν).2.mp h_not_prop)
  rw [hH_μν, hH_νν] at hH_lt
  exact (hh_anti.lt_iff_gt hqam_pos hpm_pos).mp hH_lt

/-! ### 2. Entropy Characterization Parts (2)–(4) (`thm:ent-char`, `L529-538`, `L2308-2394`) -/

/-- Under `PostulateADom` and `Postulate 3` on a `BoundedRnDerivIn` domain `D`,
`atomicScale H (1 / 2) = Real.log 2` (`L2318-2323`). -/
theorem atomicScale_half_eq_log_two
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (hA : PostulateADom.{u} H D) (h3 : Postulate3.{u} H) :
    atomicScale H (1 / 2) = Real.log 2 := by
  have h_unif_eq : uniformTwoPoint.{u} = ENNReal.ofReal (1 / 2) • countingTwoPoint.{u} := by
    rw [uniformTwoPoint_def]; congr 1
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  have _ := atomicMeasure_neZero (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)⁻¹)
  have hD_unif : D uniformTwoPoint.{u} countingTwoPoint.{u} := by
    refine ((boundedRnDerivIn_def D).mp hD) (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
      uniformTwoPoint.{u} countingTwoPoint.{u} uniformTwoPoint_ac_countingTwoPoint ?_
    filter_upwards [normRnDeriv_uniformTwoPoint_countingTwoPoint] with _ hx
    rw [hx]; exact Set.mem_Icc.mpr ⟨le_rfl, le_rfl⟩
  have hA' := (postulateADom_def H D).mp hA
  have h_eq1 := (hA'.1 uniformTwoPoint.{u} countingTwoPoint.{u}
    uniformTwoPoint_ac_countingTwoPoint hD_unif).2.mpr ⟨1 / 2, by norm_num, h_unif_eq⟩
  have h_eq2 := hA'.2 countingTwoPoint.{u} (atomicMeasure.{u} (1 / 2 : ℝ)⁻¹)
    (boundedRnDerivIn_self hD _) (boundedRnDerivIn_self hD _) (by
      rw [countingTwoPoint_real_univ, atomicMeasure_real_univ (by norm_num)]; norm_num)
  rw [atomicScale_def, ← h_eq2, ← h_eq1, ← (postulate3_def H).mp h3]

/-- **Theorem `thm:ent-char` Part (2)** (`L529-531`, proof `L2308-2345`): adding `Postulate 3`
and `Postulate 4_at` fixes `atomicScale H r = -Real.log r` on `(0, ∞)` and identifies `H` with
`genGEntropy (φ ∘ atomicScale H)` on `NaturalGHDomain ∩ D`. -/
theorem thm_ent_char_part2
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (h3 : Postulate3.{u} H) (h4at : Postulate4At H)
    (hEff : EffectiveSupportInvariantDom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ)
    (hSdc : SimpleDensityContinuousDom.{u} H D φ) :
    let g := φ ∘ atomicScale H
    (∀ r > 0, atomicScale H r = -Real.log r) ∧ ContinuousOn g (Set.Ioi 0) ∧
      (StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) ∧ AdmissibleGen g ∧
      (∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
        μ ≪ ν → NaturalGHDomain.{u} g μ ν → D μ ν → H μ ν = genGEntropy g μ ν) := by
  intro g
  have hh_log := atomicScale_eq_neg_log h2 h4at (strictAntiOn_atomicScale hD hA h1 hEff)
    (atomicScale_half_eq_log_two hD hA h3)
  obtain ⟨hg_cont, hg_mono, h_admit, h_rep⟩ :=
    thm_ent_char_part1 hD hD_eff hA h1 h2 hEff h5p hSdc
  refine ⟨hh_log, hg_cont, hg_mono, h_admit, fun μ ν _ _ _ _ hμν hdom hD_μν ↦ ?_⟩
  have hqam_pos := quasiArithmeticMean_pos hg_cont (ae_normRnDeriv_pos hμν)
    ((naturalGHDomain_def g μ ν).mp hdom)
  rw [h_rep μ ν hμν hdom hD_μν, genGHEntropy_def, hh_log _ hqam_pos, ← genGEntropy_def]

private lemma genGEntropy_prod_imp_power_or_log {g : ℝ → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hg_cont : ContinuousOn g (Set.Ioi 0))
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0))
    (h_prod : ∀ {X Y : Type u} [MeasurableSpace X] [MeasurableSpace Y]
      (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [IsFiniteMeasure μ₁] [NeZero ν₁]
      [IsFiniteMeasure ν₁] [NeZero μ₂] [IsFiniteMeasure μ₂] [NeZero ν₂] [IsFiniteMeasure ν₂],
      μ₁ ≪ ν₁ → μ₂ ≪ ν₂ → D μ₁ ν₁ → D μ₂ ν₂ → D (μ₁.prod μ₂) (ν₁.prod ν₂) →
      Integrable (fun x ↦ g (normRnDeriv μ₁ ν₁ x)) μ₁ →
      Integrable (fun y ↦ g (normRnDeriv μ₂ ν₂ y)) μ₂ →
      Integrable (fun z ↦ g (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) z)) (μ₁.prod μ₂) →
      genGEntropy g (μ₁.prod μ₂) (ν₁.prod ν₂) = genGEntropy g μ₁ ν₁ + genGEntropy g μ₂ ν₂) :
    ∃ a b p0 : ℝ, a ≠ 0 ∧
      ∀ t > 0, g t = if p0 = 0 then a * Real.log t + b else a * t ^ p0 + b := by
  have h_bin : ∀ x y lam c : ℝ, 0 < x → 0 < y → 0 < lam → lam < 1 → 0 < c →
      Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) =
        c * Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) := by
    intro x y lam c hx hy hlam0 hlam1 hc
    let μ₁ := twoPointWeightedMeasure.{u} lam (1 - lam)
    have _ : NeZero μ₁ := twoPointWeightedMeasure_neZero (Or.inl hlam0)
    let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ x) (fun _ ↦ y)
    have hf_meas := char_twoPoint_measurable.{u} f
    have hf_pos : ∀ z, 0 < f z := fun z ↦ by rcases z with ⟨⟩ | ⟨⟩ <;> assumption
    have hf_inv := char_twoPoint_integrable (μ := μ₁) (fun z ↦ (f z)⁻¹)
    let ν₁ := invWeightedRef μ₁ f
    have _ : IsFiniteMeasure ν₁ := invWeightedRef_isFinite hf_pos hf_inv
    have _ : NeZero ν₁ := invWeightedRef_neZero hf_meas hf_pos
    have h₁ := ac_invWeightedRef (μ := μ₁) hf_meas hf_pos
    let μ₂ := atomicMeasure.{u} 1; let ν₂ := atomicMeasure.{u} c⁻¹
    have _ := atomicMeasure_neZero one_pos; have _ := atomicMeasure_neZero (inv_pos.mpr hc)
    have hμ₂_smul : μ₂ = ENNReal.ofReal c • ν₂ := by
      dsimp only [μ₂, ν₂]; rw [atomicMeasure_def, atomicMeasure_def, smul_smul,
        ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one]
    have h₂ : μ₂ ≪ ν₂ := hμ₂_smul ▸ Measure.smul_absolutelyContinuous
    have hrn₁ := normRnDeriv_invWeightedRef hf_meas hf_pos hf_inv
    have hrn₂ : normRnDeriv μ₂ ν₂ =ᵐ[μ₂] fun _ ↦ c := by
      have hae := normRnDeriv_smul_self_ae ν₂ hc
      rwa [← hμ₂_smul, atomicMeasure_real_univ (inv_pos.mpr hc).le, inv_inv] at hae
    have hrn₁₂ : normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) =ᵐ[μ₁.prod μ₂] fun z ↦ c * f z.1 := by
      filter_upwards [(h₁.prod h₂) (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂),
        Measure.quasiMeasurePreserving_fst.ae hrn₁,
        Measure.quasiMeasurePreserving_snd.ae hrn₂] with z hz hz1 hz2
      rw [hz, hz1, hz2, mul_comm]
    have hint₁ : Integrable (fun z ↦ g (normRnDeriv μ₁ ν₁ z)) μ₁ :=
      (char_twoPoint_integrable _).congr (hrn₁.mono fun _ h ↦ congrArg g h.symm)
    have hint₂ : Integrable (fun z ↦ g (normRnDeriv μ₂ ν₂ z)) μ₂ :=
      (integrable_const (g c)).congr
        (hrn₂.symm.mono fun _ h ↦ by change g c = g (normRnDeriv μ₂ ν₂ _); exact congrArg g h)
    have hint₁₂ : Integrable (fun z ↦ g (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) z))
        (μ₁.prod μ₂) :=
      (Integrable.of_bound
        ((char_twoPoint_measurable (fun z ↦ g (c * f z))).comp measurable_fst).aestronglyMeasurable
        (max ‖g (c * x)‖ ‖g (c * y)‖) (Eventually.of_forall fun z ↦ by
          rcases z with ⟨⟨⟩ | ⟨⟩, ⟨⟩⟩ <;> [exact le_max_left _ _; exact le_max_right _ _])).congr
        (hrn₁₂.symm.mono fun _ h ↦ congrArg g h)
    have hμ₁_univ : μ₁.real Set.univ = 1 := by
      rw [twoPointWeightedMeasure_real_univ hlam0.le (sub_nonneg.mpr hlam1.le), add_sub_cancel]
    have hq₁ : quasiArithmeticMean g (normRnDeriv μ₁ ν₁) μ₁ =
        Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) := by
      rw [quasiArithmeticMean_congr_ae hrn₁, quasiArithmeticMean_def, hμ₁_univ, inv_one, one_mul,
        char_twoPointWeightedMeasure_integral hlam0.le (sub_nonneg.mpr hlam1.le)]
      simp [f]
    have hq₂ : quasiArithmeticMean g (normRnDeriv μ₂ ν₂) μ₂ = c := by
      rw [quasiArithmeticMean_congr_ae hrn₂, quasiArithmeticMean_const hg_mono hc]
    have hq₁₂ : quasiArithmeticMean g (normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂)) (μ₁.prod μ₂) =
        Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) := by
      rw [quasiArithmeticMean_congr_ae hrn₁₂, quasiArithmeticMean_prod_fst (f := fun w ↦ c * f w),
        quasiArithmeticMean_def, hμ₁_univ, inv_one, one_mul,
        char_twoPointWeightedMeasure_integral hlam0.le (sub_nonneg.mpr hlam1.le)]
      simp [f]
    have hpos₁ : 0 < Real.invOnSet g (Set.Ioi 0) (lam * g x + (1 - lam) * g y) :=
      hq₁ ▸ quasiArithmeticMean_pos hg_cont (ae_normRnDeriv_pos h₁) hint₁
    have _ := char_neZero_prod μ₁ μ₂
    have _ := char_neZero_prod ν₁ ν₂
    have hpos₁₂ : 0 < Real.invOnSet g (Set.Ioi 0) (lam * g (c * x) + (1 - lam) * g (c * y)) :=
      hq₁₂ ▸ quasiArithmeticMean_pos hg_cont (ae_normRnDeriv_pos (h₁.prod h₂)) hint₁₂
    have hD_μ₁ν₁ : D μ₁ ν₁ := by
      refine ((boundedRnDerivIn_def D).mp hD) (lt_min hx hy) min_le_max μ₁ ν₁ h₁ ?_
      filter_upwards [hrn₁] with z hz; rw [hz]
      rcases z with ⟨⟩ | ⟨⟩ <;>
        [exact ⟨min_le_left _ _, le_max_left _ _⟩; exact ⟨min_le_right _ _, le_max_right _ _⟩]
    have hD_μ₂ν₂ : D μ₂ ν₂ := by
      refine ((boundedRnDerivIn_def D).mp hD) hc le_rfl μ₂ ν₂ h₂ ?_
      filter_upwards [hrn₂] with _ hz; rw [hz]; exact ⟨le_rfl, le_rfl⟩
    have hD_prod : D (μ₁.prod μ₂) (ν₁.prod ν₂) := by
      refine ((boundedRnDerivIn_def D).mp hD) (lt_min (mul_pos hc hx) (mul_pos hc hy))
        min_le_max _ _ (h₁.prod h₂) ?_
      filter_upwards [hrn₁₂] with z hz; rw [hz]
      rcases z.1 with ⟨⟩ | ⟨⟩ <;>
        [exact ⟨min_le_left _ _, le_max_left _ _⟩; exact ⟨min_le_right _ _, le_max_right _ _⟩]
    have h_add := h_prod μ₁ ν₁ μ₂ ν₂ h₁ h₂ hD_μ₁ν₁ hD_μ₂ν₂ hD_prod hint₁ hint₂ hint₁₂
    rw [genGEntropy_def, genGEntropy_def, genGEntropy_def, hq₁, hq₂, hq₁₂] at h_add
    exact Real.log_injOn_pos hpos₁₂ (mul_pos hc hpos₁)
      (neg_inj.mp (by rw [Real.log_mul hc.ne' hpos₁.ne']; linarith))
  exact ((quasiArithmeticMean_homogeneous_iff.{u} hg_cont hg_mono).out 2 3).mp h_bin

/-- **Theorem `thm:ent-char` Part (3)** (`L532-533`, proof `L2347-2385`): replacing `Postulate 4_at`
with `Postulate4Dom` on `D` singles out the Rényi entropy family `renyiEntropy p` with `p > 0`
on `D` intersected with the natural `L^p` / Shannon integrability domain. -/
theorem thm_ent_char_part3
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (h3 : Postulate3.{u} H) (h4 : Postulate4Dom.{u} H D)
    (hEff : EffectiveSupportInvariantDom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ)
    (hSdc : SimpleDensityContinuousDom.{u} H D φ) :
    ∃ p : ℝ, 0 < p ∧
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
        (if p = 1 then
            Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
          else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) →
        H μ ν = renyiEntropy p μ ν := by
  obtain ⟨_, hg_cont, hg_mono, h_admit, h_rep⟩ := thm_ent_char_part2 hD hD_eff hA h1 h2 h3
    (postulate4Dom_imp_postulate4At hD h1 h4) hEff h5p hSdc
  let g := φ ∘ atomicScale H
  obtain ⟨a, b, p0, ha, hg_eq⟩ := genGEntropy_prod_imp_power_or_log hD hg_cont hg_mono
    fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂ hint₁ hint₂ hint₁₂ ↦ by
      have _ := char_neZero_prod μ₁ μ₂; have _ := char_neZero_prod ν₁ ν₂
      rw [← h_rep μ₁ ν₁ h₁ ((naturalGHDomain_def g μ₁ ν₁).mpr hint₁) hd₁,
        ← h_rep μ₂ ν₂ h₂ ((naturalGHDomain_def g μ₂ ν₂).mpr hint₂) hd₂,
        ← h_rep (μ₁.prod μ₂) (ν₁.prod ν₂) (h₁.prod h₂)
          ((naturalGHDomain_def g (μ₁.prod μ₂) (ν₁.prod ν₂)).mpr hint₁₂) hd₁₂]
      exact ((postulate4Dom_def H D).mp h4) μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂
  have hp0_gt : -1 < p0 := by
    by_contra hp0_le; push Not at hp0_le
    let μ := twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)
    have _ : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl (by norm_num : (0 : ℝ) < 1 / 2))
    let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
    have hf_pos : ∀ᵐ z ∂μ, 0 < f z :=
      Eventually.of_forall fun z ↦ by rcases z with ⟨⟩ | ⟨⟩ <;> norm_num [f]
    obtain ⟨h_le, h_eq_iff⟩ :=
      ((entAdmit_part_b.{u} g hg_cont hg_mono).mpr ((admissibleGen_iff_ite hg_mono).mp h_admit))
        μ f (char_twoPoint_measurable f) hf_pos (char_twoPoint_integrable _)
        (char_twoPoint_integrable _)
    have h_qam_pm :=
      quasiArithmeticMean_eq_powerMean_of_generator ha hg_eq hf_pos (char_twoPoint_integrable _)
    rcases eq_or_lt_of_le hp0_le with rfl | hp0_lt
    · exact char_twoPoint_oneTwo_not_const (h_eq_iff.mp h_qam_pm)
    · linarith [h_le, h_qam_pm, char_twoPoint_oneTwo_powerMean_lt.{u} hp0_lt]
  let p : ℝ := p0 + 1
  refine ⟨p, by dsimp only [p]; linarith, fun {X} _ μ ν _ _ _ _ hμν hD_μν hp_int ↦ ?_⟩
  by_cases hp1 : p = 1
  · have hp0_zero : p0 = 0 := by dsimp only [p] at hp1; linarith
    subst hp0_zero; rw [ite_eq_left_iff.mpr fun h ↦ absurd hp1 h] at hp_int
    rw [hp1, renyiEntropy_one]
    exact char_shannon_of_log_gen ha (fun t ht ↦ by simpa using hg_eq t ht)
      (fun μ ν _ _ _ _ h1 hd hD' ↦ h_rep μ ν h1 hd hD') μ ν hμν hD_μν hp_int
  · have hp0_ne : p0 ≠ 0 := fun h0 ↦ hp1 (by simp [p, h0])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1] at hp_int
    have h_rpow : Integrable (fun x ↦ normRnDeriv μ ν x ^ p0) μ := by
      simpa only [show p - 1 = p0 by dsimp only [p]; ring] using
        (integrable_rnDeriv_rpow_iff hμν (by dsimp only [p]; linarith)).mp hp_int
    have h_ae : (fun x ↦ g (normRnDeriv μ ν x)) =ᵐ[μ] fun x ↦ a * normRnDeriv μ ν x ^ p0 + b :=
      (ae_normRnDeriv_pos hμν).mono fun x hx ↦ by simpa only [hp0_ne, ↓reduceIte] using hg_eq _ hx
    have h_dom : NaturalGHDomain.{u} g μ ν := (naturalGHDomain_def g μ ν).mpr
      (((h_rpow.const_mul a).add (integrable_const b)).congr h_ae.symm)
    rw [h_rep μ ν hμν h_dom hD_μν, genGEntropy_def,
      quasiArithmeticMean_eq_powerMean_of_generator ha hg_eq (ae_normRnDeriv_pos hμν)
        ((naturalGHDomain_def g μ ν).mp h_dom),
      show p0 = p - 1 by dsimp only [p]; ring,
      ← (renyiEntropy_eq_neg_log_powerMean_of_ne hμν (by dsimp only [p]; linarith) hp1 hp_int).1]

/-- **Theorem `thm:ent-char` Part (4a)** (`L535-537`, `L2386-2392`): under the domain-scoped
assumptions of Part (2) together with `Postulate 4_int` for `φ ∘ atomicScale H`, `H` is Shannon
entropy on `D` intersected with the natural Shannon integrability domain. -/
theorem thm_ent_char_part4_of_postulate4Int
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (h3 : Postulate3.{u} H) (h4at : Postulate4At H)
    (hEff : EffectiveSupportInvariantDom.{u} H D)
    {I : Set ℝ} {φ : ℝ → ℝ} (h5p : Postulate5PrimeOnDom.{u} H D I φ)
    (hSdc : SimpleDensityContinuousDom.{u} H D φ)
    (h4int : Postulate4Int.{u} (φ ∘ atomicScale H)) :
    ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν →
      H μ ν = shannonEntropy μ ν := by
  obtain ⟨_, hg_cont, hg_mono, _, h_rep⟩ :=
    thm_ent_char_part2 hD hD_eff hA h1 h2 h3 h4at hEff h5p hSdc
  let g := φ ∘ atomicScale H
  obtain ⟨a, b, p0, ha, hg_eq⟩ :=
    genGEntropy_prod_imp_power_or_log (boundedRnDerivIn_naturalGHDomain hg_cont) hg_cont hg_mono
      fun μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ _ _ _ hint₁ hint₂ hint₁₂ ↦
        genGEntropy_prod_of_postulate4Int h4int μ₁ ν₁ μ₂ ν₂ h₁ h₂ hint₁ hint₂ hint₁₂
  have hp0_zero : p0 = 0 := by
    by_contra hp0_ne
    let μ := twoPointWeightedMeasure.{u} (1 / 2) (1 / 2)
    have _ : NeZero μ := twoPointWeightedMeasure_neZero (Or.inl (by norm_num : (0 : ℝ) < 1 / 2))
    let f : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 2)
    let f' : PUnit.{u + 1} ⊕ PUnit.{u + 1} → ℝ := Sum.elim (fun _ ↦ 2) (fun _ ↦ 1)
    have hf_pos : ∀ᵐ z ∂μ, 0 < f z :=
      Eventually.of_forall fun z ↦ by rcases z with ⟨⟩ | ⟨⟩ <;> norm_num [f]
    have hf'_pos : ∀ᵐ z ∂μ, 0 < f' z :=
      Eventually.of_forall fun z ↦ by rcases z with ⟨⟩ | ⟨⟩ <;> norm_num [f']
    have hff' : (fun z ↦ f z * f' z) = fun _ ↦ (2 : ℝ) := by
      ext z; rcases z with ⟨⟩ | ⟨⟩ <;> norm_num [f, f']
    have h_add := ((postulate4Int_def.{u} g).mp h4int) μ f f' (char_twoPoint_measurable f)
      (char_twoPoint_measurable f') hf_pos hf'_pos (char_twoPoint_integrable _)
      (char_twoPoint_integrable _) (char_twoPoint_integrable _)
    have h_f_pos := powerMean_pos_of_integrable p0 hf_pos fun _ ↦ char_twoPoint_integrable _
    have h_f'_pos := powerMean_pos_of_integrable p0 hf'_pos fun _ ↦ char_twoPoint_integrable _
    rw [tildeGenGEntropy_def, tildeGenGEntropy_def, tildeGenGEntropy_def,
      show quasiArithmeticMean g (fun z ↦ f z * f' z) μ = 2 from by
        rw [hff', quasiArithmeticMean_const hg_mono two_pos],
      quasiArithmeticMean_eq_powerMean_of_generator ha hg_eq hf_pos (char_twoPoint_integrable _),
      quasiArithmeticMean_eq_powerMean_of_generator ha hg_eq hf'_pos
        (char_twoPoint_integrable _)] at h_add
    have h_symm : powerMean μ p0 f' = powerMean μ p0 f := by
      rw [powerMean_of_ne_zero hp0_ne, powerMean_of_ne_zero hp0_ne,
        char_twoPointWeightedMeasure_integral (by norm_num) (by norm_num),
        char_twoPointWeightedMeasure_integral (by norm_num) (by norm_num)]
      dsimp only [f, f']; simp only [Sum.elim_inl, Sum.elim_inr, add_comm]
    have h_mul_eq : powerMean μ p0 f * powerMean μ p0 f = 2 := by
      have h_mul' : powerMean μ p0 f * powerMean μ p0 f' = 2 :=
        Real.log_injOn_pos (mul_pos h_f_pos h_f'_pos) two_pos
          (by rw [Real.log_mul h_f_pos.ne' h_f'_pos.ne']; linarith)
      rwa [h_symm] at h_mul'
    have h_pm0_sq : powerMean μ 0 f * powerMean μ 0 f = 2 := by
      have hμ_univ : μ.real Set.univ = 1 := by
        rw [twoPointWeightedMeasure_real_univ (by norm_num) (by norm_num)]; norm_num
      have h_log_int : ∫ z, Real.log (f z) ∂μ = (1 / 2 : ℝ) * Real.log 2 := by
        dsimp only [μ]
        rw [char_twoPointWeightedMeasure_integral (by norm_num) (by norm_num)]; simp [f]
      rw [powerMean_zero, average_eq, smul_eq_mul, hμ_univ, inv_one, one_mul, h_log_int,
        ← Real.exp_add,
        show (1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Real.log 2 = Real.log 2 by ring,
        Real.exp_log two_pos]
    rcases lt_or_gt_of_ne hp0_ne with hp0_neg | hp0_pos
    · have h_lt := char_twoPoint_oneTwo_powerMean_lt.{u} hp0_neg
      linarith [mul_lt_mul'' h_lt h_lt h_f_pos.le h_f_pos.le]
    · have h_lt := char_twoPoint_oneTwo_powerMean_lt.{u} hp0_pos
      have h_pm0_pos := powerMean_pos_of_integrable 0 hf_pos fun h ↦ absurd rfl h
      linarith [mul_lt_mul'' h_lt h_lt h_pm0_pos.le h_pm0_pos.le]
  subst hp0_zero
  intro X _ μ ν _ _ _ _ hμν hD_μν h_sh
  exact char_shannon_of_log_gen ha (fun t ht ↦ by simpa using hg_eq t ht)
    (fun μ ν _ _ _ _ h1 hd hD' ↦ h_rep μ ν h1 hd hD') μ ν hμν hD_μν h_sh

/-- **Theorem `thm:ent-char` Part (4b)** (`L535-538`, `L2393`): under domain-scoped Postulates
A, 1–5, effective-support invariance, and simple-density continuity for `id`, `H` is Shannon
entropy on `D` intersected with the natural Shannon integrability domain. -/
theorem thm_ent_char_part4_of_postulate4_5
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (h3 : Postulate3.{u} H) (h4 : Postulate4Dom.{u} H D) (h5 : Postulate5Dom.{u} H D)
    (hEff : EffectiveSupportInvariantDom.{u} H D) (hSdc : SimpleDensityContinuousDom.{u} H D id) :
    ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
      Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν →
      H μ ν = shannonEntropy μ ν := by
  obtain ⟨hh_log, _, _, _, h_rep⟩ := thm_ent_char_part2 hD hD_eff hA h1 h2 h3
    (postulate4Dom_imp_postulate4At hD h1 h4) hEff (postulate5Dom_imp_postulate5PrimeOnDom h5) hSdc
  exact char_shannon_of_log_gen (a := -1) (b := 0) (by norm_num)
    (fun t ht ↦ by dsimp only [Function.comp_apply, id_eq]; rw [hh_log t ht]; ring) h_rep

/-! ### 3. Postulate Hierarchy (`rem:summary`, `fig:postulate-tree`) and Tsallis `4_q` Branch -/

/-- Tsallis atomic entropy scale `h_q(u) = (1 - u ^ (q - 1)) / (q - 1)` (`ex:tsallis`, `L736`). -/
noncomputable def tsallisScale (q u : ℝ) : ℝ :=
  (1 - u ^ (q - 1)) / (q - 1)

/-- Definitional expansion of `tsallisScale`. -/
theorem tsallisScale_def (q u : ℝ) :
    tsallisScale q u = (1 - u ^ (q - 1)) / (q - 1) := by rfl

/-- `tsallisScale q` is continuous on `(0, ∞)`. -/
theorem tsallisScale_continuousOn (q : ℝ) : ContinuousOn (tsallisScale q) (Set.Ioi 0) :=
  (continuousOn_const.sub (continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx))).div_const
    (q - 1)

/-- For `q ≠ 1`, `tsallisScale q` is strictly decreasing on `(0, ∞)`. -/
theorem tsallisScale_strictAntiOn {q : ℝ} (hq1 : q ≠ 1) :
    StrictAntiOn (tsallisScale q) (Set.Ioi 0) := by
  intro a ha b hb hab; rw [tsallisScale_def, tsallisScale_def]
  rcases lt_or_gt_of_ne hq1 with hlt | hgt
  · have hpow := Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr hlt) ha hb hab
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (by linarith) (inv_lt_zero.mpr (sub_neg.mpr hlt))
  · have hpow := Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr hgt) ha.le hb.le hab
    exact div_lt_div_of_pos_right (by linarith) (sub_pos.mpr hgt)

/-- `tsallisScale q` satisfies the atomic `q`-additivity identity for `r, s > 0` (`L758-761`). -/
theorem tsallisScale_q_additive {q : ℝ} (hq1 : q ≠ 1) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    tsallisScale q (r * s) =
      tsallisScale q r + tsallisScale q s + (1 - q) * tsallisScale q r * tsallisScale q s := by
  rw [tsallisScale_def, tsallisScale_def, tsallisScale_def, Real.mul_rpow hr.le hs.le]
  field_simp [sub_ne_zero.mpr hq1]; ring

/-- On the `4_q` branch (`fig:postulate-tree`), `PostulateADom`, `Postulate 2`, `Postulate4QDom`
on a `BoundedRnDerivIn` domain `D`, strict decrease of `atomicScale H`, and normalization at `1 / 2`
fix `atomicScale H r = tsallisScale q r` for all `r > 0`. -/
theorem atomicScale_eq_tsallisScale_of_postulate4Q
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) {q : ℝ} (hq1 : q ≠ 1) (hA : PostulateADom.{u} H D)
    (h2 : Postulate2.{u} H) (h4q : Postulate4QDom.{u} H q D)
    (h_anti : StrictAntiOn (atomicScale H) (Set.Ioi 0))
    (h_half : atomicScale H (1 / 2) = tsallisScale q (1 / 2)) :
    ∀ r > 0, atomicScale H r = tsallisScale q r := by
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
  let Φ : ℝ → ℝ := fun r ↦ 1 + (1 - q) * atomicScale H r
  have hΦ_mul : ∀ r s : ℝ, 0 < r → 0 < s → Φ (r * s) = Φ r * Φ s := by
    intro r s hr hs
    have _ := atomicMeasure_neZero (inv_pos.mpr hr); have _ := atomicMeasure_neZero (inv_pos.mpr hs)
    have _ := atomicMeasure_neZero (inv_pos.mpr (mul_pos hr hs))
    have _ := char_neZero_prod (atomicMeasure.{u} r⁻¹) (atomicMeasure.{u} s⁻¹)
    have huniv : ((atomicMeasure.{u} r⁻¹).prod (atomicMeasure.{u} s⁻¹)).real Set.univ =
        (atomicMeasure.{u} (r * s)⁻¹).real Set.univ := by
      rw [← Set.univ_prod_univ, measureReal_prod_prod, atomicMeasure_real_univ (inv_pos.mpr hr).le,
        atomicMeasure_real_univ (inv_pos.mpr hs).le,
        atomicMeasure_real_univ (inv_pos.mpr (mul_pos hr hs)).le, mul_inv]
    have h_at := (((postulateADom_def H D).mp hA).2 (atomicMeasure.{u} (r * s)⁻¹) _
      (boundedRnDerivIn_self hD _) (boundedRnDerivIn_self hD _) huniv.symm).trans
      (((postulate4QDom_def H q D).mp h4q) (atomicMeasure.{u} r⁻¹) (atomicMeasure.{u} r⁻¹)
        (atomicMeasure.{u} s⁻¹) (atomicMeasure.{u} s⁻¹) .rfl .rfl
        (boundedRnDerivIn_self hD _) (boundedRnDerivIn_self hD _) (boundedRnDerivIn_self hD _))
    rw [← atomicScale_def H, ← atomicScale_def H, ← atomicScale_def H] at h_at
    dsimp only [Φ]; rw [h_at]; ring
  have hΦ_pos : ∀ r > 0, 0 < Φ r := fun r hr ↦ by
    have hnn : 0 ≤ Φ r := by
      rw [← Real.mul_self_sqrt hr.le, hΦ_mul _ _ (Real.sqrt_pos.mpr hr) (Real.sqrt_pos.mpr hr)]
      exact mul_self_nonneg _
    by_contra hle; have hr0 : Φ r = 0 := le_antisymm (not_lt.mp hle) hnn
    have h_eq_Φ : Φ (2 * r) = Φ (3 * r) := by
      rw [hΦ_mul 2 r two_pos hr, hΦ_mul 3 r three_pos hr, hr0, mul_zero, mul_zero]
    dsimp only [Φ] at h_eq_Φ
    exact (h_anti (mul_pos two_pos hr) (mul_pos three_pos hr) (by linarith)).ne
      (mul_left_cancel₀ h1q_ne (by linarith)).symm
  obtain ⟨a, ha⟩ := continuousOn_mul_eq_add_eq_mul_log
    (Real.continuousOn_log.comp (continuousOn_const.add
      (continuousOn_const.mul (continuousOn_atomicScale_of_postulate2 h2)))
      fun r hr ↦ (hΦ_pos r hr).ne')
    fun r s hr hs ↦ by
      simp only [Function.comp_apply]
      change Real.log (Φ (r * s)) = Real.log (Φ r) + Real.log (Φ s)
      rw [hΦ_mul r s hr hs, Real.log_mul (hΦ_pos r hr).ne' (hΦ_pos s hs).ne']
  have ha_eq : a = q - 1 := by
    have hlog := ha (1 / 2) (by norm_num)
    have hΦ_half : Φ (1 / 2) = (1 / 2 : ℝ) ^ (q - 1) := by
      dsimp only [Φ]; rw [h_half, tsallisScale_def]; field_simp [hq1_ne]; ring
    change Real.log (Φ (1 / 2)) = a * Real.log (1 / 2) at hlog
    rw [hΦ_half, Real.log_rpow (by norm_num : (0 : ℝ) < 1 / 2)] at hlog
    exact mul_right_cancel₀ (by
      rw [one_div, Real.log_inv]; exact neg_ne_zero.mpr (Real.log_pos one_lt_two).ne') hlog.symm
  intro r hr
  have hΦ_r : Φ r = r ^ (q - 1) := by
    have hlog := ha r hr; change Real.log (Φ r) = a * Real.log r at hlog
    rw [← Real.exp_log (hΦ_pos r hr), hlog, ha_eq, mul_comm, Real.rpow_def_of_pos hr]
  dsimp only [Φ] at hΦ_r; rw [tsallisScale_def]; field_simp [hq1_ne]; linarith

/-- Combining domain-scoped `Postulate 5` (`φ = id`) and `Postulate 4_q` with the
`thm:ent-char` Part (1) assumptions (`0 < q`, `q ≠ 1`, normalized at `1 / 2`) characterizes
`tsallisEntropy q` on `NaturalGHDomain (fun t ↦ t ^ (q - 1)) ∩ D`. -/
theorem tsallisEntropy_of_postulate5_postulate4Q
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D)
    (h2 : Postulate2.{u} H) (h4q : Postulate4QDom.{u} H q D) (h5 : Postulate5Dom.{u} H D)
    (hEff : EffectiveSupportInvariantDom.{u} H D) (hSdc : SimpleDensityContinuousDom.{u} H D id)
    (h_half : atomicScale H (1 / 2) = tsallisScale q (1 / 2)) :
    ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
      NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1)) μ ν → H μ ν = tsallisEntropy q μ ν := by
  have hh_eq := atomicScale_eq_tsallisScale_of_postulate4Q hD hq1 hA h2 h4q
    (strictAntiOn_atomicScale hD hA h1 hEff) h_half
  obtain ⟨_, _, _, h_rep⟩ :=
    thm_ent_char_part1 hD hD_eff hA h1 h2 hEff (postulate5Dom_imp_postulate5PrimeOnDom h5) hSdc
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hg_eq : ∀ t > 0, (id ∘ atomicScale H) t =
      if q - 1 = 0 then -(q - 1)⁻¹ * Real.log t + (q - 1)⁻¹
      else -(q - 1)⁻¹ * t ^ (q - 1) + (q - 1)⁻¹ := fun t ht ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hq1_ne, Function.comp_apply, id_eq, hh_eq t ht,
      tsallisScale_def]
    field_simp [hq1_ne]; ring
  intro X _ μ ν _ _ _ _ hμν hD_μν hdom
  have hint := (naturalGHDomain_def _ μ ν).mp hdom
  have hdom' : NaturalGHDomain.{u} (id ∘ atomicScale H) μ ν := (naturalGHDomain_def _ μ ν).mpr
    (((hint.const_mul (-(q - 1)⁻¹)).add (integrable_const (q - 1)⁻¹)).congr
      ((ae_normRnDeriv_pos hμν).mono fun x hx ↦ by
        have h := hg_eq (normRnDeriv μ ν x) hx
        rw [ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hq1_ne] at h
        exact h.symm))
  rw [h_rep μ ν hμν hdom' hD_μν, genGHEntropy_def,
    quasiArithmeticMean_eq_powerMean_of_generator (neg_ne_zero.mpr (inv_ne_zero hq1_ne))
      hg_eq (ae_normRnDeriv_pos hμν) ((naturalGHDomain_def _ μ ν).mp hdom'),
    hh_eq _ (powerMean_pos_of_integrable (q - 1) (ae_normRnDeriv_pos hμν) fun _ ↦ hint),
    tsallisScale_def, powerMean_eq_quasiArithmeticMean hq1_ne (ae_normRnDeriv_pos hμν) hint,
    ← genGHEntropy_def (fun t ↦ t ^ (q - 1)) (fun u ↦ (1 - u ^ (q - 1)) / (q - 1)),
    tsallisEntropy_eq_genGHEntropy hq0.ne' hq1 hμν hint]

/-- For `q ≠ 0, 1`, `tsallisEntropy q` satisfies `Postulate5Dom` on
`NaturalGHDomain (fun t ↦ t ^ (q - 1))` (`fig:postulate-tree`). -/
theorem tsallisEntropy_postulate5Dom {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    Postulate5Dom (tsallisEntropy.{u} q) (NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1))) := by
  rw [postulate5Dom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂
  let g : ℝ → ℝ := fun t ↦ t ^ (q - 1)
  have hq1_ne : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.rpow_const fun _ hx ↦ Or.inl (ne_of_gt hx)
  have hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0) :=
    (lt_or_gt_of_ne hq1).elim
      (fun h ↦ Or.inr (Real.strictAntiOn_rpow_Ioi_of_exponent_neg (sub_neg.mpr h)))
      fun h ↦ Or.inl ((Real.strictMonoOn_rpow_Ici_of_exponent_pos (sub_pos.mpr h)).mono
        Set.Ioi_subset_Ici_self)
  have h_ts : ∀ {Z : Type u} [MeasurableSpace Z] (μ ν : Measure Z) [NeZero μ]
      [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν →
      Integrable (fun z ↦ g (normRnDeriv μ ν z)) μ →
      tsallisEntropy q μ ν = (1 - (μ.real Set.univ)⁻¹ * ∫ z, g (normRnDeriv μ ν z) ∂μ) /
        (q - 1) := fun μ ν _ _ _ _ hμν hint ↦ by
    rw [tsallisEntropy_eq_genGHEntropy hq0 hq1 hμν hint, genGHEntropy_def, quasiArithmeticMean_def]
    obtain ⟨t, ht, ht_eq⟩ := integral_div_measure_mem_image (convex_Ioi 0) hg_cont
      (ae_normRnDeriv_pos hμν) hint
    nth_rw 1 [← ht_eq]
    rw [Real.invOnSet_apply_of_injOn (hg_mono.elim (fun h ↦ h.injOn) (fun h ↦ h.injOn)) ht]
    change (1 - g t) / (q - 1) = _; rw [ht_eq]
  have _ := disjointSum_neZero_left μ₁ μ₂; have _ := disjointSumRef_neZero μ₁ ν₁ μ₂ ν₂
  have hint₁ := (naturalGHDomain_def g μ₁ ν₁).mp hd₁
  have hint₂ := (naturalGHDomain_def g μ₂ ν₂).mp hd₂
  have hint₁₂ := (naturalGHDomain_def g _ _).mp hd₁₂
  let F : X ⊕ Y → ℝ := fun z ↦
    g (normRnDeriv (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) z)
  have hF_meas : Measurable F :=
    (measurable_id.pow_const (q - 1)).comp (measurable_normRnDeriv _ _)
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
  have hm₁ : 0 < μ₁.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μ₁ Set.univ)) (measure_ne_top μ₁ _)
  have hm₂ : 0 < μ₂.real Set.univ :=
    ENNReal.toReal_pos (NeZero.ne (μ₂ Set.univ)) (measure_ne_top μ₂ _)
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
  rw [h_ts _ _ (disjointSum_ac h₁ h₂) hint₁₂, h_ts μ₁ ν₁ h₁ hint₁, h_ts μ₂ ν₂ h₂ hint₂,
    disjointSum_real_univ, h_int_sum]
  field_simp [hm₁.ne', hm₂.ne', (add_pos hm₁ hm₂).ne', hq1_ne]; ring

/-- `Real.log` satisfies `Postulate 4_int`. -/
theorem shannonEntropy_postulate4Int : Postulate4Int.{u} Real.log := by
  rw [postulate4Int_def]
  intro X _ μ _ _ f f' _ _ hf_pos hf'_pos hgf hgf' hgff'
  have hlog_add : (fun x ↦ Real.log (f x * f' x)) =ᵐ[μ] fun x ↦ Real.log (f x) + Real.log (f' x) :=
    hf_pos.mp (hf'_pos.mono fun _ h' h ↦ Real.log_mul h.ne' h'.ne')
  have h_pm_eq : powerMean μ 0 (fun x ↦ f x * f' x) = powerMean μ 0 f * powerMean μ 0 f' := by
    rw [powerMean_zero, powerMean_zero, powerMean_zero, average_eq, average_eq, average_eq,
      smul_eq_mul, smul_eq_mul, smul_eq_mul, integral_congr_ae hlog_add, integral_add hgf hgf',
      mul_add, Real.exp_add]
  have h1 := powerMean_pos_of_integrable 0 hf_pos fun h ↦ absurd rfl h
  have h2 := powerMean_pos_of_integrable 0 hf'_pos fun h ↦ absurd rfl h
  rw [tildeGenGEntropy_def, tildeGenGEntropy_def, tildeGenGEntropy_def,
    ← powerMean_zero_eq_quasiArithmeticMean, ← powerMean_zero_eq_quasiArithmeticMean,
    ← powerMean_zero_eq_quasiArithmeticMean, h_pm_eq, Real.log_mul h1.ne' h2.ne']
  ring

/-- `shannonEntropy` satisfies `Postulate4Dom` on `NaturalGHDomain Real.log` (`rem:summary`). -/
theorem shannonEntropy_postulate4Dom :
    Postulate4Dom shannonEntropy.{u} (NaturalGHDomain.{u} Real.log) := by
  rw [postulate4Dom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂
  have h_eq : ∀ {Z : Type u} [MeasurableSpace Z] (μ ν : Measure Z) [NeZero μ] [IsFiniteMeasure μ]
      [IsFiniteMeasure ν], μ ≪ ν → NaturalGHDomain.{u} Real.log μ ν →
      shannonEntropy μ ν = genGEntropy Real.log μ ν := fun μ ν _ _ _ hμν hd ↦
    shannonEntropy_eq_genGEntropy_log hμν
      ((integrable_rnDeriv_mul_log_iff hμν).mpr ((naturalGHDomain_def _ _ _).mp hd))
  have _ := char_neZero_prod μ₁ μ₂; have _ := char_neZero_prod ν₁ ν₂
  rw [h_eq _ _ (h₁.prod h₂) hd₁₂, h_eq _ _ h₁ hd₁, h_eq _ _ h₂ hd₂]
  exact genGEntropy_prod_of_postulate4Int shannonEntropy_postulate4Int μ₁ ν₁ μ₂ ν₂ h₁ h₂
    ((naturalGHDomain_def _ _ _).mp hd₁) ((naturalGHDomain_def _ _ _).mp hd₂)
    ((naturalGHDomain_def _ _ _).mp hd₁₂)

/-- For `p > 0`, `renyiEntropy p` satisfies `Postulate4Dom` on its natural domain
(`rem:summary`). -/
theorem renyiEntropy_postulate4Dom {p : ℝ} (hp : 0 < p) :
    Postulate4Dom (renyiEntropy.{u} p)
      (if p = 1 then NaturalGHDomain.{u} Real.log
      else NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1))) := by
  rw [postulate4Dom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ hd₁₂
  by_cases hp1 : p = 1
  · subst hp1; simp only [↓reduceIte, renyiEntropy_one] at hd₁ hd₂ hd₁₂ ⊢
    exact ((postulate4Dom_def _ _).mp shannonEntropy_postulate4Dom)
      μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂ hd₁₂
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1] at hd₁ hd₂ hd₁₂
    have _ := char_neZero_prod μ₁ μ₂; have _ := char_neZero_prod ν₁ ν₂
    have h₁₂ := h₁.prod h₂; have hp1_ne : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
    have h_pm : ∀ {Z : Type u} [MeasurableSpace Z] (μ ν : Measure Z) [NeZero μ] [IsFiniteMeasure μ]
        [IsFiniteMeasure ν], μ ≪ ν → NaturalGHDomain.{u} (fun t ↦ t ^ (p - 1)) μ ν →
        renyiEntropy p μ ν = -Real.log (powerMean μ (p - 1) (normRnDeriv μ ν)) :=
      fun μ ν _ _ _ hμν hd ↦ by
        rw [renyiEntropy_eq_genGEntropy hp.ne' hp1 hμν ((naturalGHDomain_def _ _ _).mp hd),
          genGEntropy_def, ← powerMean_eq_quasiArithmeticMean hp1_ne (ae_normRnDeriv_pos hμν)
            ((naturalGHDomain_def _ _ _).mp hd)]
    rw [h_pm _ _ h₁₂ hd₁₂, h_pm μ₁ ν₁ h₁ hd₁, h_pm μ₂ ν₂ h₂ hd₂,
      powerMean_congr_ae (p - 1) (h₁₂ (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂)),
      powerMean_prod (p - 1) (normRnDeriv μ₁ ν₁) (normRnDeriv μ₂ ν₂) μ₁ μ₂
        (ae_normRnDeriv_pos h₁) (ae_normRnDeriv_pos h₂)
        (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne]
            exact (naturalGHDomain_def _ _ _).mp hd₁)
        (by rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp1_ne]
            exact (naturalGHDomain_def _ _ _).mp hd₂),
      Real.log_mul (powerMean_pos_of_integrable (p - 1) (ae_normRnDeriv_pos h₁) fun _ ↦
          (naturalGHDomain_def _ μ₁ ν₁).mp hd₁).ne'
        (powerMean_pos_of_integrable (p - 1) (ae_normRnDeriv_pos h₂) fun _ ↦
          (naturalGHDomain_def _ μ₂ ν₂).mp hd₂).ne']
    ring

/-- Hierarchy inclusion `(4 + 5) ⊆ (4 + 5')` on `D` (`rem:summary`, `fig:postulate-tree`). -/
theorem hierarchy_postulate4_5_imp_postulate4_5Prime
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (h4 : Postulate4Dom.{u} H D) (h5 : Postulate5Dom.{u} H D) :
    Postulate4Dom.{u} H D ∧ Postulate5PrimeDom.{u} H D :=
  ⟨h4, postulate5Dom_imp_postulate5PrimeDom h5⟩

/-- Hierarchy inclusion `(4 + 5') ⊆ (A + 5' + 4_at)` on a `BoundedRnDerivIn` domain `D` for
admissible functionals (`rem:summary`, `fig:postulate-tree`). -/
theorem hierarchy_postulate4_5Prime_imp_postulateA_5Prime_4At
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D) (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D)
    (h4 : Postulate4Dom.{u} H D) (h5p : Postulate5PrimeDom.{u} H D) :
    PostulateADom.{u} H D ∧ Postulate5PrimeDom.{u} H D ∧ Postulate4At H :=
  ⟨hA, h5p, postulate4Dom_imp_postulate4At hD h1 h4⟩

/-- Hierarchy inclusion `(A + 5' + 4_at) ⊆ (A + 5')` on `D` (`rem:summary`, `fig:postulate-tree`).
-/
theorem hierarchy_postulateA_5Prime_4At_imp_postulateA_5Prime
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (h : PostulateADom.{u} H D ∧ Postulate5PrimeDom.{u} H D ∧ Postulate4At H) :
    PostulateADom.{u} H D ∧ Postulate5PrimeDom.{u} H D :=
  ⟨h.1, h.2.1⟩

/-- Summary theorem bundling all branches of `rem:summary` and `fig:postulate-tree` on any
`BoundedRnDerivIn` domain `D` closed under effective-support restriction:
`(4 + 5)` and `(4_int + 5')` yield Shannon entropy; `(4 + 5')` yields Rényi entropy (`p > 0`);
`(A + 5' + 4_at)` yields `g`-entropy; `(A + 5')` yields `(g, h)`-entropy; and `(5 + 4_q)` (`0 < q`)
yields Tsallis entropy. `Postulate 3` is scoped to the four logarithmic-scale branches, while the
`(g, h)`-entropy and Tsallis `4_q` branches remain independent of `Postulate 3`. -/
theorem hierarchy_entropy_classes
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    {D : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → Prop}
    (hD : BoundedRnDerivIn.{u} D)
    (hD_eff : ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
      [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν],
      μ ≪ ν → D μ ν → D (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))
    (hA : PostulateADom.{u} H D) (h1 : Postulate1Dom.{u} H D) (h2 : Postulate2.{u} H)
    (hEff : EffectiveSupportInvariantDom.{u} H D) :
    ((Postulate3.{u} H ∧ Postulate4Dom.{u} H D ∧ Postulate5Dom.{u} H D ∧
        SimpleDensityContinuousDom.{u} H D id) →
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν →
        H μ ν = shannonEntropy μ ν) ∧
    (∀ {I : Set ℝ} {φ : ℝ → ℝ}, Postulate3.{u} H → Postulate5PrimeOnDom.{u} H D I φ →
      SimpleDensityContinuousDom.{u} H D φ → Postulate4At H →
      Postulate4Int.{u} (φ ∘ atomicScale H) →
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
        Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν →
        H μ ν = shannonEntropy μ ν) ∧
    (∀ {I : Set ℝ} {φ : ℝ → ℝ}, Postulate3.{u} H → Postulate5PrimeOnDom.{u} H D I φ →
      SimpleDensityContinuousDom.{u} H D φ → Postulate4Dom.{u} H D →
      ∃ p : ℝ, 0 < p ∧ ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
        (if p = 1 then
            Integrable (fun x ↦ (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν
          else Integrable (fun x ↦ (μ.rnDeriv ν x).toReal ^ p) ν) →
        H μ ν = renyiEntropy p μ ν) ∧
    (∀ {I : Set ℝ} {φ : ℝ → ℝ}, Postulate3.{u} H → Postulate5PrimeOnDom.{u} H D I φ →
      SimpleDensityContinuousDom.{u} H D φ → Postulate4At H →
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν →
        NaturalGHDomain.{u} (φ ∘ atomicScale H) μ ν → D μ ν →
        H μ ν = genGEntropy (φ ∘ atomicScale H) μ ν) ∧
    (∀ {I : Set ℝ} {φ : ℝ → ℝ}, Postulate5PrimeOnDom.{u} H D I φ →
      SimpleDensityContinuousDom.{u} H D φ →
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν →
        NaturalGHDomain.{u} (φ ∘ atomicScale H) μ ν → D μ ν →
        H μ ν = genGHEntropy (φ ∘ atomicScale H) (atomicScale H) μ ν) ∧
    (∀ {q : ℝ}, 0 < q → q ≠ 1 → Postulate4QDom.{u} H q D → Postulate5Dom.{u} H D →
      SimpleDensityContinuousDom.{u} H D id → atomicScale H (1 / 2) = tsallisScale q (1 / 2) →
      ∀ {X : Type u} [MeasurableSpace X] (μ ν : Measure X)
        [NeZero μ] [IsFiniteMeasure μ] [NeZero ν] [IsFiniteMeasure ν], μ ≪ ν → D μ ν →
        NaturalGHDomain.{u} (fun t ↦ t ^ (q - 1)) μ ν → H μ ν = tsallisEntropy q μ ν) :=
  ⟨fun ⟨h3, h4, h5, hS⟩ ↦
     thm_ent_char_part4_of_postulate4_5 hD hD_eff hA h1 h2 h3 h4 h5 hEff hS,
   fun h3 h5p hS h4at h4int ↦
     thm_ent_char_part4_of_postulate4Int hD hD_eff hA h1 h2 h3 h4at hEff h5p hS h4int,
   fun h3 h5p hS h4 ↦ thm_ent_char_part3 hD hD_eff hA h1 h2 h3 h4 hEff h5p hS,
   fun h3 h5p hS h4at ↦ (thm_ent_char_part2 hD hD_eff hA h1 h2 h3 h4at hEff h5p hS).2.2.2.2,
   fun h5p hS ↦ (thm_ent_char_part1 hD hD_eff hA h1 h2 hEff h5p hS).2.2.2,
   fun hq0 hq1 h4q h5 hS hh ↦
     tsallisEntropy_of_postulate5_postulate4Q hD hD_eff hq0 hq1 hA h1 h2 h4q h5 hEff hS hh⟩

end Papers.arxiv_2608_13917
