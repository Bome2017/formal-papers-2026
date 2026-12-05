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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Papers.arxiv_2608_13917.Admissibility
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
import Mathlib.Topology.ContinuousOn
import Papers.arxiv_2608_13917.PowerMeanEntropies

/-!
# Effective Support Compatibility, Penalty Counterexample, and Joint Postulate Witnesses

Formalizes the effective-support compatibility remarks, the penalized Shannon counterexample `H_c`,
and the joint postulate witnesses from Section 5 (`The effective support`) and Sections 2–3 of
Daniel Lazarev, *"A Structural Characterization of Entropy Functionals"* (`arXiv:2608.13917v1`).

## Main declarations

* Effective-support compatibility and `H_c` counterexample:
  `Papers.arxiv_2608_13917.effectiveSupport_prod_ae`,
  `Papers.arxiv_2608_13917.effectiveSupport_disjointSum_ae`,
  `Papers.arxiv_2608_13917.genGHEntropy_effectiveSupportInvariant`,
  `Papers.arxiv_2608_13917.genGEntropy_effectiveSupportInvariant`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_def`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_postulateA`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_postulate1`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_postulate2`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_postulate3`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_postulate5`,
  `Papers.arxiv_2608_13917.shannonPenaltyEntropy_not_effectiveSupportInvariant`.
* Joint non-vacuity postulate witnesses:
  `Papers.arxiv_2608_13917.shannonEntropy_satisfies_postulate_hierarchy`,
  `Papers.arxiv_2608_13917.renyiEntropy_two_witness`,
  `Papers.arxiv_2608_13917.arctanEntropy_witness`.

## Source correspondence

Read against `stat-ent-char.tex` (`arXiv:2608.13917v1`): Section 5
`The effective support` (`L2698-2753`) and Sections 2–3 postulate hierarchy non-vacuity examples.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2608_13917

universe u

section SupportHelpers

private lemma pas_pos {X : Type*} {m₀ : MeasurableSpace X} (μ : @Measure X m₀)
    [NeZero μ] [IsFiniteMeasure μ] : 0 < @Measure.real X m₀ μ Set.univ :=
  ENNReal.toReal_pos (NeZero.ne (μ Set.univ)) (measure_ne_top μ _)

private lemma pas_neZero_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [NeZero μ] [NeZero ν] [IsFiniteMeasure ν] :
    NeZero (μ.prod ν) := ⟨fun h ↦ by
  have h0 : (μ.prod ν) Set.univ = 0 := by rw [h]; rfl
  rw [← Set.univ_prod_univ, Measure.prod_prod, mul_eq_zero] at h0
  exact h0.elim (fun l ↦ NeZero.ne μ (Measure.measure_univ_eq_zero.mp l))
    (fun r ↦ NeZero.ne ν (Measure.measure_univ_eq_zero.mp r))⟩

private lemma pas_postulate2_of_self_eq_log
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h : ∀ q : ℝ, 0 < q → H (atomicMeasure.{u} q) (atomicMeasure.{u} q) = Real.log q) :
    Postulate2.{u} H := by
  rw [postulate2_def]; intro p hp
  exact ((Real.continuousOn_log.mono fun _ hx ↦ ne_of_gt hx) p hp).congr
    (fun q hq ↦ h q hq) (h p hp)

private lemma pas_postulate4At_of_self_eq_log
    {H : ∀ {X : Type u} [MeasurableSpace X], Measure X → Measure X → ℝ}
    (h : ∀ q : ℝ, 0 < q → H (atomicMeasure.{u} q) (atomicMeasure.{u} q) = Real.log q) :
    Postulate4At.{u} H := by
  rw [postulate4At_def]; intro r s hr hs
  simp only [atomicScale_def, h _ (inv_pos.mpr (mul_pos hr hs)), h _ (inv_pos.mpr hr),
    h _ (inv_pos.mpr hs), Real.log_inv, Real.log_mul hr.ne' hs.ne']; ring

private lemma pas_punitSum_measurableSingleton :
    MeasurableSingletonClass (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := ⟨fun z ↦ by
  rcases z with ⟨⟩ | ⟨⟩
  · convert MeasurableSet.univ.inl_image; ext w; rcases w with ⟨⟩ | ⟨⟩ <;> simp
  · convert MeasurableSet.univ.inr_image; ext w; rcases w with ⟨⟩ | ⟨⟩ <;> simp⟩

private lemma pas_integral_rnDeriv_map_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (T : X ≃ᵐ Y) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (ψ : ℝ → ℝ) :
    ∫ y, ψ (((μ.map T).rnDeriv (ν.map T) y).toReal) ∂(ν.map T) =
      ∫ x, ψ ((μ.rnDeriv ν x).toReal) ∂ν := by
  rw [integral_map_equiv]
  exact integral_congr_ae ((T.measurableEmbedding.rnDeriv_map μ ν).mono fun _ hx ↦ by
    dsimp only at hx ⊢; rw [hx])

end SupportHelpers

/-! ### 1. Effective-Support Compatibility and Penalty Counterexample `H_c` -/

/-- Effective support commutes with products up to `ν₁ ⊗ ν₂`-null sets. -/
theorem effectiveSupport_prod_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ∀ᵐ z : X × Y ∂(ν₁.prod ν₂),
      z ∈ effectiveSupport (μ₁.prod μ₂) (ν₁.prod ν₂) ↔
        z.1 ∈ effectiveSupport μ₁ ν₁ ∧ z.2 ∈ effectiveSupport μ₂ ν₂ := by
  filter_upwards [rnDeriv_prod μ₁ ν₁ μ₂ ν₂,
    (Measure.quasiMeasurePreserving_fst (μ := ν₁) (ν := ν₂)).ae (Measure.rnDeriv_lt_top μ₁ ν₁),
    (Measure.quasiMeasurePreserving_snd (μ := ν₁) (ν := ν₂)).ae (Measure.rnDeriv_lt_top μ₂ ν₂)]
    with z hz _ _
  simp only [effectiveSupport_def, Set.mem_ofPred_eq, hz, ENNReal.toReal_mul]
  exact ⟨fun h ↦ ⟨pos_of_mul_pos_left h ENNReal.toReal_nonneg,
    pos_of_mul_pos_right h ENNReal.toReal_nonneg⟩, fun ⟨h1, h2⟩ ↦ mul_pos h1 h2⟩

private lemma pas_disjointSum_eff_set_measurable {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) :
    MeasurableSet {z : X ⊕ Y |
      z ∈ effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) ↔
        (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
          (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y)} := by
  let S := effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
  let T : Set (X ⊕ Y) := Sum.inl '' effectiveSupport μ₁ ν₁ ∪ Sum.inr '' effectiveSupport μ₂ ν₂
  have hS := measurableSet_effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
  have hT := (measurableSet_effectiveSupport μ₁ ν₁).inl_image.union
    (measurableSet_effectiveSupport μ₂ ν₂).inr_image
  convert (hS.inter hT).union (hS.compl.inter hT.compl) using 1
  ext z; rcases z with x | y
  · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_image, Sum.inl.injEq, reduceCtorEq, and_false, exists_false, exists_eq_right',
      or_false]
    by_cases h : x ∈ effectiveSupport μ₁ ν₁ <;> simp [h]
  · simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_image, Sum.inr.injEq, reduceCtorEq, and_false, exists_false, exists_eq_right',
      false_or]
    by_cases h : y ∈ effectiveSupport μ₂ ν₂ <;> simp [h]

/-- Effective support commutes with disjoint sums up to `disjointSumRef`-null sets. -/
theorem effectiveSupport_disjointSum_ae {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [NeZero μ₂] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂] :
    ∀ᵐ z : X ⊕ Y ∂(disjointSumRef μ₁ ν₁ μ₂ ν₂),
      z ∈ effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) ↔
        (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
          (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y) := by
  have hm : 0 < (disjointSum μ₁ μ₂).real Set.univ := by
    rw [disjointSum_real_univ]; exact add_pos (pas_pos μ₁) (pas_pos μ₂)
  let c₁ := ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))
  let c₂ := ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ))
  let S := effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
  have h_inl : ∀ᵐ x ∂(c₁ • ν₁), Sum.inl x ∈ S ↔
      (∃ x' ∈ effectiveSupport μ₁ ν₁, (Sum.inl x : X ⊕ Y) = Sum.inl x') ∨
        (∃ y ∈ effectiveSupport μ₂ ν₂, (Sum.inl x : X ⊕ Y) = Sum.inr y) := by
    refine Measure.smul_absolutelyContinuous ?_
    filter_upwards [normRnDeriv_disjointSum_inl μ₁ ν₁ μ₂ ν₂] with x hx
    simp only [S, effectiveSupport_def, Set.mem_ofPred_eq, Sum.inl.injEq, exists_eq_right',
      reduceCtorEq, and_false, exists_false, or_false]
    rw [← mul_pos_iff_of_pos_left (inv_pos.mpr hm), ← normRnDeriv_def, hx, normRnDeriv_def,
      mul_pos_iff_of_pos_left (inv_pos.mpr (pas_pos μ₁))]
  have h_inr : ∀ᵐ y ∂(c₂ • ν₂), Sum.inr y ∈ S ↔
      (∃ x ∈ effectiveSupport μ₁ ν₁, (Sum.inr y : X ⊕ Y) = Sum.inl x) ∨
        (∃ y' ∈ effectiveSupport μ₂ ν₂, (Sum.inr y : X ⊕ Y) = Sum.inr y') := by
    refine Measure.smul_absolutelyContinuous ?_
    filter_upwards [normRnDeriv_disjointSum_inr μ₁ ν₁ μ₂ ν₂] with y hy
    simp only [S, effectiveSupport_def, Set.mem_ofPred_eq, reduceCtorEq, and_false, exists_false,
      Sum.inr.injEq, exists_eq_right', false_or]
    rw [← mul_pos_iff_of_pos_left (inv_pos.mpr hm), ← normRnDeriv_def, hy, normRnDeriv_def,
      mul_pos_iff_of_pos_left (inv_pos.mpr (pas_pos μ₂))]
  have hm_set := pas_disjointSum_eff_set_measurable μ₁ ν₁ μ₂ ν₂
  have hν_eq : disjointSumRef μ₁ ν₁ μ₂ ν₂ = (c₁ • ν₁).map Sum.inl + (c₂ • ν₂).map Sum.inr := by
    rw [disjointSumRef_def, disjointSum_def]
  have h_goal : ∀ᵐ z : X ⊕ Y ∂((c₁ • ν₁).map Sum.inl + (c₂ • ν₂).map Sum.inr),
      z ∈ S ↔ (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
        (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y) :=
    ae_add_measure_iff.mpr ⟨(ae_map_iff measurable_inl.aemeasurable hm_set).mpr h_inl,
      (ae_map_iff measurable_inr.aemeasurable hm_set).mpr h_inr⟩
  exact Eq.mp (congrArg (fun ρ ↦ ∀ᵐ z : X ⊕ Y ∂ρ, z ∈ S ↔
    (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
      (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y)) hν_eq.symm) h_goal

private lemma pas_integral_effectiveMeasure {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν) (φ : ℝ → ℝ) :
    ∫ y, φ (normRnDeriv (effectiveMeasure μ ν) (effectiveRefMeasure μ ν) y)
        ∂(effectiveMeasure μ ν) = ∫ x, φ (normRnDeriv μ ν x) ∂μ := by
  have hfin_e := effectiveMeasure_isFinite μ ν
  rw [integral_congr_ae ((normRnDeriv_effective μ ν hμν).mono fun _ hy ↦ congrArg φ hy)]
  by_cases hm : AEStronglyMeasurable (fun x ↦ φ (normRnDeriv μ ν x)) μ
  · have h_map := map_subtype_val_effectiveMeasure μ ν hμν
    exact (integral_map (f := fun x ↦ φ (normRnDeriv μ ν x)) measurable_subtype_coe.aemeasurable
      (by rwa [h_map])).symm.trans (by rw [h_map])
  · have hm_e : ¬ AEStronglyMeasurable (fun y : effectiveSupport μ ν ↦ φ (normRnDeriv μ ν y.1))
        (effectiveMeasure μ ν) := fun he ↦ hm (by
      have h := (MeasurableEmbedding.subtype_coe
        (measurableSet_effectiveSupport μ ν)).aestronglyMeasurable_map_iff.mpr
        (show AEStronglyMeasurable ((fun x ↦ φ (normRnDeriv μ ν x)) ∘ Subtype.val)
          (effectiveMeasure μ ν) from he)
      rwa [map_subtype_val_effectiveMeasure μ ν hμν] at h)
    rw [integral_undef (mt Integrable.aestronglyMeasurable hm),
      integral_undef (mt Integrable.aestronglyMeasurable hm_e)]

/-- Every generalized `(g, h)`-entropy satisfies `EffectiveSupportInvariant`. -/
theorem genGHEntropy_effectiveSupportInvariant (g h : ℝ → ℝ) :
    EffectiveSupportInvariant.{u} (genGHEntropy g h) := by
  rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
  rw [genGHEntropy_def, genGHEntropy_def, quasiArithmeticMean_def, quasiArithmeticMean_def,
    effectiveMeasure_real_univ μ ν hμν, pas_integral_effectiveMeasure hμν g]

/-- Every generalized `g`-entropy satisfies `EffectiveSupportInvariant`. -/
theorem genGEntropy_effectiveSupportInvariant (g : ℝ → ℝ) :
    EffectiveSupportInvariant.{u} (genGEntropy g) := by
  rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
  rw [genGEntropy_eq_genGHEntropy, genGEntropy_eq_genGHEntropy]
  exact (effectiveSupportInvariant_def _).mp
    (genGHEntropy_effectiveSupportInvariant g (fun u ↦ -Real.log u)) μ ν hμν

/-- Penalized Shannon entropy `H_c(μ, (X, ν)) := S_ν(μ, X) - c * ν({dμ/dν = 0})`. -/
noncomputable def shannonPenaltyEntropy (c : ℝ) {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  shannonEntropy μ ν - c * ν.real (effectiveSupport μ ν)ᶜ

/-- Definitional expansion of `shannonPenaltyEntropy`. -/
theorem shannonPenaltyEntropy_def (c : ℝ) {X : Type*} [MeasurableSpace X] (μ ν : Measure X) :
    shannonPenaltyEntropy c μ ν = shannonEntropy μ ν - c * ν.real (effectiveSupport μ ν)ᶜ := by
  rfl

private lemma pas_effectiveSupport_compl_self_zero {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] : ν.real (effectiveSupport ν ν)ᶜ = 0 := by
  have h0 : ν (effectiveSupport ν ν)ᶜ = 0 := ae_iff.mp (ν.rnDeriv_self.mono fun x hx ↦ by
    rw [effectiveSupport_def, Set.mem_ofPred_eq, hx, ENNReal.toReal_one]; exact zero_lt_one)
  rw [measureReal_def, h0, ENNReal.toReal_zero]

private lemma pas_shannonEntropy_self_eq {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [NeZero ν] [IsFiniteMeasure ν] :
    shannonEntropy ν ν = Real.log (ν.real Set.univ) := by
  simpa using shannonEntropy_smul_self ν one_pos

/-- `shannonPenaltyEntropy c` satisfies Postulate A on `NaturalGHDomain Real.log` for `c > 0`. -/
theorem shannonPenaltyEntropy_postulateA {c : ℝ} (hc : 0 < c) :
    PostulateADom (shannonPenaltyEntropy.{u} c) (NaturalGHDomain.{u} Real.log) := by
  have hS := (postulateADom_def shannonEntropy.{u} (NaturalGHDomain.{u} Real.log)).mp
    shannonEntropy_postulateA
  rw [postulateADom_def]; constructor
  · intro X _ μ ν _ _ _ _ hμν hdom
    obtain ⟨hS_le, hS_eq⟩ := hS.1 μ ν hμν hdom
    have hself : shannonPenaltyEntropy c ν ν = shannonEntropy ν ν := by
      rw [shannonPenaltyEntropy_def, pas_effectiveSupport_compl_self_zero ν, mul_zero, sub_zero]
    have hpen_nn : 0 ≤ c * ν.real (effectiveSupport μ ν)ᶜ :=
      mul_nonneg hc.le ENNReal.toReal_nonneg
    refine ⟨by rw [shannonPenaltyEntropy_def, hself]; linarith, ⟨fun heq ↦ ?_, ?_⟩⟩
    · rw [shannonPenaltyEntropy_def, hself] at heq
      exact hS_eq.mp (le_antisymm hS_le (by linarith))
    · rintro ⟨a, ha, rfl⟩; rw [shannonPenaltyEntropy_def, hself]
      have h0 : ν (effectiveSupport (ENNReal.ofReal a • ν) ν)ᶜ = 0 := ae_iff.mp (by
        filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν ν ENNReal.ofReal_ne_top,
          ν.rnDeriv_self] with x hx1 hx2
        rw [effectiveSupport_def, Set.mem_ofPred_eq, hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one,
          ENNReal.toReal_ofReal ha.le]; exact ha)
      rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero, sub_zero,
        shannonEntropy_smul_self ν ha, pas_shannonEntropy_self_eq ν]
  · intro X Y _ _ ν ξ _ _ _ _ hν hξ hmass
    rw [shannonPenaltyEntropy_def, shannonPenaltyEntropy_def,
      pas_effectiveSupport_compl_self_zero ν, pas_effectiveSupport_compl_self_zero ξ,
      mul_zero, sub_zero, sub_zero]
    exact hS.2 ν ξ hν hξ hmass

private lemma pas_shannonEntropy_postulate1 : Postulate1.{u} shannonEntropy := by
  rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ _
  rw [shannonEntropy_def, shannonEntropy_def, map_measureReal_apply T.measurable MeasurableSet.univ,
    Set.preimage_univ, pas_integral_rnDeriv_map_equiv T μ ν fun t ↦ t * Real.log t]

/-- `shannonPenaltyEntropy c` satisfies Postulate 1 (relabeling invariance). -/
theorem shannonPenaltyEntropy_postulate1 (c : ℝ) :
    Postulate1.{u} (shannonPenaltyEntropy c) := by
  rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ hμν
  have hS := (postulate1_def _).mp pas_shannonEntropy_postulate1 T μ ν hμν
  have h_pre : (T ⁻¹' (effectiveSupport (μ.map T) (ν.map T))ᶜ) =ᵐ[ν]
      ((effectiveSupport μ ν)ᶜ : Set X) := by
    filter_upwards [T.measurableEmbedding.rnDeriv_map μ ν] with x hx
    simp only [Set.mem_preimage, Set.mem_compl_iff, effectiveSupport_def, Set.mem_ofPred_eq, hx]
  rw [shannonPenaltyEntropy_def, shannonPenaltyEntropy_def, hS,
    map_measureReal_apply T.measurable (measurableSet_effectiveSupport _ _).compl,
    measureReal_congr h_pre]

private lemma pas_shannonEntropy_postulate2 : Postulate2.{u} shannonEntropy :=
  pas_postulate2_of_self_eq_log fun q hq ↦ by
    have hne := atomicMeasure_neZero.{u} hq
    rw [pas_shannonEntropy_self_eq, atomicMeasure_real_univ hq.le]

/-- `shannonPenaltyEntropy c` satisfies Postulate 2 (atomic continuity). -/
theorem shannonPenaltyEntropy_postulate2 (c : ℝ) :
    Postulate2.{u} (shannonPenaltyEntropy c) :=
  pas_postulate2_of_self_eq_log fun q hq ↦ by
    rw [shannonPenaltyEntropy_def, pas_effectiveSupport_compl_self_zero, mul_zero, sub_zero]
    have hne := atomicMeasure_neZero.{u} hq
    rw [pas_shannonEntropy_self_eq, atomicMeasure_real_univ hq.le]

private lemma pas_shannonEntropy_postulate3 : Postulate3.{u} shannonEntropy := by
  rw [postulate3_def, shannonEntropy_def, uniformTwoPoint_real_univ, Real.log_one, zero_sub,
    inv_one, one_mul]
  have h_ae : (fun x ↦ (uniformTwoPoint.{u}.rnDeriv countingTwoPoint.{u} x).toReal *
      Real.log (uniformTwoPoint.{u}.rnDeriv countingTwoPoint.{u} x).toReal) =ᵐ[
        countingTwoPoint.{u}] fun _ ↦ (1 / 2 : ℝ) * Real.log (1 / 2) :=
    rnDeriv_uniformTwoPoint_countingTwoPoint.mono fun _ hx ↦ by
      dsimp only at hx ⊢; rw [hx]; norm_num
  rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, countingTwoPoint_real_univ,
    one_div, Real.log_inv]; ring

/-- `shannonPenaltyEntropy c` satisfies Postulate 3 (normalization). -/
theorem shannonPenaltyEntropy_postulate3 (c : ℝ) :
    Postulate3.{u} (shannonPenaltyEntropy c) := by
  rw [postulate3_def, shannonPenaltyEntropy_def]
  have h0 : countingTwoPoint.{u} (effectiveSupport uniformTwoPoint.{u} countingTwoPoint.{u})ᶜ = 0 :=
    ae_iff.mp (rnDeriv_uniformTwoPoint_countingTwoPoint.mono fun _ hx ↦ by
      rw [effectiveSupport_def, Set.mem_ofPred_eq, hx]; norm_num)
  rw [measureReal_def, h0, ENNReal.toReal_zero, mul_zero, sub_zero]
  exact (postulate3_def _).mp pas_shannonEntropy_postulate3

private lemma pas_disjointSumRef_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y) [NeZero μ₁] [NeZero μ₂]
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {φ : X ⊕ Y → ℝ} (hφ : AEStronglyMeasurable φ (disjointSumRef μ₁ ν₁ μ₂ ν₂))
    (h1 : Integrable (fun x ↦ φ (Sum.inl x)) ν₁) (h2 : Integrable (fun y ↦ φ (Sum.inr y)) ν₂) :
    ∫ z, φ z ∂(disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) * ∫ x, φ (Sum.inl x) ∂ν₁ +
        (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) * ∫ y, φ (Sum.inr y) ∂ν₂ := by
  have hm₁ := pas_pos μ₁; have hm₂ := pas_pos μ₂
  let m₁ : Measure (X ⊕ Y) :=
    (ENNReal.ofReal (μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) • ν₁).map Sum.inl
  let m₂ : Measure (X ⊕ Y) :=
    (ENNReal.ofReal (μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)) • ν₂).map Sum.inr
  have hν_eq : disjointSumRef μ₁ ν₁ μ₂ ν₂ = m₁ + m₂ := by rw [disjointSumRef_def, disjointSum_def]
  have h_le1 : m₁ ≤ disjointSumRef μ₁ ν₁ μ₂ ν₂ := hν_eq ▸ Measure.le_add_right le_rfl
  have h_le2 : m₂ ≤ disjointSumRef μ₁ ν₁ μ₂ ν₂ := hν_eq ▸ Measure.le_add_left le_rfl
  rw [congrArg (fun ρ ↦ ∫ z, φ z ∂ρ) hν_eq,
    integral_add_measure ((integrable_map_measure (hφ.mono_measure h_le1)
      measurable_inl.aemeasurable).mpr (h1.smul_measure ENNReal.ofReal_ne_top))
      ((integrable_map_measure (hφ.mono_measure h_le2) measurable_inr.aemeasurable).mpr
        (h2.smul_measure ENNReal.ofReal_ne_top)),
    integral_map measurable_inl.aemeasurable (hφ.mono_measure h_le1),
    integral_map measurable_inr.aemeasurable (hφ.mono_measure h_le2),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (div_pos hm₁ (add_pos hm₁ hm₂)).le,
    ENNReal.toReal_ofReal (div_pos hm₂ (add_pos hm₁ hm₂)).le]

private lemma pas_disjointSum_side_log {Z : Type*} [MeasurableSpace Z]
    {μ ν : Measure Z} [NeZero μ] [IsFiniteMeasure μ] [IsFiniteMeasure ν] (hμν : μ ≪ ν)
    (hd : Integrable (fun z ↦ Real.log (normRnDeriv μ ν z)) μ)
    {M : ℝ} (hM : 0 < M) {R : Z → ℝ} (hr_eq : (fun z ↦ M⁻¹ * R z) =ᵐ[ν] normRnDeriv μ ν) :
    let w := μ.real Set.univ / M
    Integrable (fun z ↦ R z * Real.log (R z)) ν ∧
      w * ∫ z, R z * Real.log (R z) ∂ν =
        Real.log w⁻¹ * μ.real Set.univ +
          ∫ z, (μ.rnDeriv ν z).toReal * Real.log (μ.rnDeriv ν z).toReal ∂ν := by
  intro w; have hm := pas_pos μ; have hw : 0 < w := div_pos hm hM
  have h_rn_int := (integrable_rnDeriv_mul_log_iff hμν).mpr hd
  have h_tot : ∫ z, (μ.rnDeriv ν z).toReal ∂ν = μ.real Set.univ := by
    simpa only [smul_eq_mul, mul_one, integral_const] using
      integral_rnDeriv_smul (E := ℝ) hμν (f := fun _ ↦ (1 : ℝ))
  have h_ae : (fun z ↦ R z * Real.log (R z)) =ᵐ[ν] fun z ↦
      w⁻¹ * (Real.log w⁻¹ * (μ.rnDeriv ν z).toReal +
        (μ.rnDeriv ν z).toReal * Real.log (μ.rnDeriv ν z).toReal) := by
    filter_upwards [hr_eq] with z hz
    have hr : R z = w⁻¹ * (μ.rnDeriv ν z).toReal := by
      rw [normRnDeriv_def] at hz; dsimp only [w]; field_simp [hm.ne', hM.ne'] at hz ⊢; linarith
    rw [hr]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg (a := μ.rnDeriv ν z)) with hr0 | hrpos
    · rw [← hr0]; simp
    · rw [Real.log_mul (inv_ne_zero hw.ne') hrpos.ne']; ring
  refine ⟨((Measure.integrable_toReal_rnDeriv.const_mul (Real.log w⁻¹)).add h_rn_int).const_mul
    w⁻¹ |>.congr h_ae.symm, ?_⟩
  rw [integral_congr_ae h_ae, integral_const_mul,
    integral_add (Measure.integrable_toReal_rnDeriv.const_mul _) h_rn_int, integral_const_mul,
    h_tot, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

private lemma pas_shannonEntropy_disjointSum_eq {X Y : Type u} [MeasurableSpace X]
    [MeasurableSpace Y] (μ₁ ν₁ : Measure X) (μ₂ ν₂ : Measure Y)
    [NeZero μ₁] [IsFiniteMeasure μ₁] [IsFiniteMeasure ν₁]
    [NeZero μ₂] [IsFiniteMeasure μ₂] [IsFiniteMeasure ν₂]
    (h₁ : μ₁ ≪ ν₁) (h₂ : μ₂ ≪ ν₂)
    (hd₁ : NaturalGHDomain Real.log μ₁ ν₁) (hd₂ : NaturalGHDomain Real.log μ₂ ν₂) :
    shannonEntropy (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂) =
      (μ₁.real Set.univ * shannonEntropy μ₁ ν₁ + μ₂.real Set.univ * shannonEntropy μ₂ ν₂) /
        (μ₁.real Set.univ + μ₂.real Set.univ) := by
  let m₁ := μ₁.real Set.univ; let m₂ := μ₂.real Set.univ
  have hm₁ := pas_pos μ₁; have hm₂ := pas_pos μ₂; have hm : 0 < m₁ + m₂ := add_pos hm₁ hm₂
  let μ := disjointSum μ₁ μ₂; let ν := disjointSumRef μ₁ ν₁ μ₂ ν₂
  obtain ⟨hi₁, heq₁⟩ := pas_disjointSum_side_log h₁ ((naturalGHDomain_def _ _ _).mp hd₁) hm
    ((normRnDeriv_disjointSum_inl μ₁ ν₁ μ₂ ν₂).mono fun _ hx ↦ by
      rw [← hx, normRnDeriv_def, disjointSum_real_univ])
  obtain ⟨hi₂, heq₂⟩ := pas_disjointSum_side_log h₂ ((naturalGHDomain_def _ _ _).mp hd₂) hm
    ((normRnDeriv_disjointSum_inr μ₁ ν₁ μ₂ ν₂).mono fun _ hy ↦ by
      rw [← hy, normRnDeriv_def, disjointSum_real_univ])
  have h_aes : AEStronglyMeasurable (fun z ↦ (μ.rnDeriv ν z).toReal *
      Real.log (μ.rnDeriv ν z).toReal) ν :=
    ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.mul
      (Real.measurable_log.comp
        (Measure.measurable_rnDeriv μ ν).ennreal_toReal)).aestronglyMeasurable
  have h_nu_eq := pas_disjointSumRef_integral μ₁ ν₁ μ₂ ν₂ h_aes hi₁ hi₂
  rw [heq₁, heq₂, Real.log_inv, Real.log_inv, Real.log_div hm₁.ne' hm.ne',
    Real.log_div hm₂.ne' hm.ne'] at h_nu_eq
  rw [shannonEntropy_def, shannonEntropy_def, shannonEntropy_def, disjointSum_real_univ, h_nu_eq]
  dsimp only [m₁, m₂] at *; field_simp [hm₁.ne', hm₂.ne', hm.ne']; ring

/-- `shannonPenaltyEntropy c` satisfies Postulate 5 (arithmetic mean value) on
`NaturalGHDomain Real.log`. -/
theorem shannonPenaltyEntropy_postulate5 (c : ℝ) :
    Postulate5Dom (shannonPenaltyEntropy.{u} c) (NaturalGHDomain.{u} Real.log) := by
  rw [postulate5Dom_def]
  intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h₁ h₂ hd₁ hd₂ _
  have hm₁ := pas_pos μ₁; have hm₂ := pas_pos μ₂
  have hm : 0 < μ₁.real Set.univ + μ₂.real Set.univ := add_pos hm₁ hm₂
  let w₁ := μ₁.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)
  let w₂ := μ₂.real Set.univ / (μ₁.real Set.univ + μ₂.real Set.univ)
  let S := effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)
  have hν_eq : disjointSumRef μ₁ ν₁ μ₂ ν₂ =
      (ENNReal.ofReal w₁ • ν₁).map Sum.inl + (ENNReal.ofReal w₂ • ν₂).map Sum.inr := by
    rw [disjointSumRef_def, disjointSum_def]
  have h_ae0 : ∀ᵐ z : X ⊕ Y ∂(disjointSumRef μ₁ ν₁ μ₂ ν₂),
      z ∈ S ↔ (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
        (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y) :=
    effectiveSupport_disjointSum_ae μ₁ ν₁ μ₂ ν₂
  have h_ae : ∀ᵐ z : X ⊕ Y ∂((ENNReal.ofReal w₁ • ν₁).map Sum.inl +
      (ENNReal.ofReal w₂ • ν₂).map Sum.inr),
      z ∈ S ↔ (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
        (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y) :=
    Eq.mp (congrArg (fun ρ ↦ ∀ᵐ z : X ⊕ Y ∂ρ, z ∈ S ↔
      (∃ x ∈ effectiveSupport μ₁ ν₁, z = Sum.inl x) ∨
        (∃ y ∈ effectiveSupport μ₂ ν₂, z = Sum.inr y)) hν_eq) h_ae0
  obtain ⟨h_inl, h_inr⟩ := ae_add_measure_iff.mp h_ae
  have hm_set := pas_disjointSum_eff_set_measurable μ₁ ν₁ μ₂ ν₂
  rw [ae_map_iff measurable_inl.aemeasurable hm_set] at h_inl
  rw [ae_map_iff measurable_inr.aemeasurable hm_set] at h_inr
  have h_pre_inl : (Sum.inl ⁻¹' Sᶜ) =ᵐ[ENNReal.ofReal w₁ • ν₁] (effectiveSupport μ₁ ν₁)ᶜ :=
    h_inl.mono fun x hx ↦ by
      simp only [Set.mem_preimage, Set.mem_compl_iff]; rw [hx]; simp
  have h_pre_inr : (Sum.inr ⁻¹' Sᶜ) =ᵐ[ENNReal.ofReal w₂ • ν₂] (effectiveSupport μ₂ ν₂)ᶜ :=
    h_inr.mono fun y hy ↦ by
      simp only [Set.mem_preimage, Set.mem_compl_iff]; rw [hy]; simp
  have hfin1 := Measure.smul_finite ν₁ (c := ENNReal.ofReal w₁) ENNReal.ofReal_ne_top
  have hfin2 := Measure.smul_finite ν₂ (c := ENNReal.ofReal w₂) ENNReal.ofReal_ne_top
  have h_compl_eq : (disjointSumRef μ₁ ν₁ μ₂ ν₂).real Sᶜ =
      ((ENNReal.ofReal w₁ • ν₁).map Sum.inl +
        (ENNReal.ofReal w₂ • ν₂).map Sum.inr).real Sᶜ :=
    congrArg (fun ρ ↦ ρ.real Sᶜ) hν_eq
  have h_compl : (disjointSumRef μ₁ ν₁ μ₂ ν₂).real Sᶜ =
      w₁ * ν₁.real (effectiveSupport μ₁ ν₁)ᶜ + w₂ * ν₂.real (effectiveSupport μ₂ ν₂)ᶜ := by
    rw [h_compl_eq, measureReal_add_apply,
      map_measureReal_apply measurable_inl
        (measurableSet_effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)).compl,
      map_measureReal_apply measurable_inr
        (measurableSet_effectiveSupport (disjointSum μ₁ μ₂) (disjointSumRef μ₁ ν₁ μ₂ ν₂)).compl,
      measureReal_congr h_pre_inl, measureReal_congr h_pre_inr]
    simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul]; dsimp only [w₁, w₂]
    rw [ENNReal.toReal_ofReal (div_pos hm₁ hm).le, ENNReal.toReal_ofReal (div_pos hm₂ hm).le]
  rw [shannonPenaltyEntropy_def, shannonPenaltyEntropy_def, shannonPenaltyEntropy_def,
    pas_shannonEntropy_disjointSum_eq μ₁ ν₁ μ₂ ν₂ h₁ h₂ hd₁ hd₂, h_compl]
  dsimp only [w₁, w₂]; field_simp [hm.ne']; ring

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

private lemma pas_shannonEntropy_effectiveSupportInvariant :
    EffectiveSupportInvariant.{u} shannonEntropy := by
  rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
  rw [shannonEntropy_def, shannonEntropy_def, effectiveMeasure_real_univ μ ν hμν,
    pas_effectiveSupport_integral_rnDeriv hμν (ψ := fun t : ℝ ↦ t * Real.log t)
      (measurable_id.mul Real.measurable_log) (by simp)]

/-- `shannonPenaltyEntropy c` fails `EffectiveSupportInvariantDom` on `NaturalGHDomain Real.log`
whenever `c > 0`. -/
theorem shannonPenaltyEntropy_not_effectiveSupportInvariant {c : ℝ} (hc : 0 < c) :
    ¬ EffectiveSupportInvariantDom.{u} (shannonPenaltyEntropy c)
        (NaturalGHDomain.{u} Real.log) := by
  rw [effectiveSupportInvariantDom_def]; intro hinv
  let μ : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := Measure.dirac (Sum.inl PUnit.unit)
  let ν : Measure (PUnit.{u + 1} ⊕ PUnit.{u + 1}) := countingTwoPoint.{u}
  have hμν : μ ≪ ν := Measure.absolutelyContinuous_of_le (Measure.le_iff.mpr fun s _ ↦ by
    change μ s ≤ countingTwoPoint.{u} s; rw [countingTwoPoint_def, add_apply]; exact le_self_add)
  have hμ_ne : NeZero μ := ⟨fun h ↦ by simpa [μ] using congrArg (· Set.univ) h⟩
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hm_sing := pas_punitSum_measurableSingleton.{u}
  have hd : NaturalGHDomain.{u} Real.log μ ν := by
    rw [naturalGHDomain_def]
    refine (integrable_const (Real.log (normRnDeriv μ ν (Sum.inl PUnit.unit)))).congr ?_
    have h_ae : ∀ᵐ z ∂μ, z = Sum.inl PUnit.unit := by
      rw [ae_iff]
      have hset : {z : PUnit.{u + 1} ⊕ PUnit.{u + 1} | ¬ z = Sum.inl PUnit.unit} =
          ({Sum.inl PUnit.unit} : Set _)ᶜ := rfl
      rw [hset, Measure.dirac_apply' _ (hm_sing.measurableSet_singleton _).compl]
      simp
    exact h_ae.mono fun z hz ↦ by dsimp only; rw [hz]
  have h_eq := hinv μ ν hμν hd
  have hS_eq := (effectiveSupportInvariant_def _).mp pas_shannonEntropy_effectiveSupportInvariant
    μ ν hμν
  have hν_pt (z : PUnit.{u + 1} ⊕ PUnit.{u + 1}) : ν {z} = 1 := by
    rcases z with ⟨⟩ | ⟨⟩ <;> simp [ν, countingTwoPoint_def,
      Measure.dirac_apply' _ (hm_sing.measurableSet_singleton _)]
  have h_rn_pt (z : PUnit.{u + 1} ⊕ PUnit.{u + 1}) :
      (μ.rnDeriv ν z).toReal = (μ {z}).toReal := by
    have h1 : μ.rnDeriv ν z * ν {z} = μ {z} :=
      (lintegral_singleton (μ.rnDeriv ν) z).symm.trans (Measure.setLIntegral_rnDeriv hμν {z})
    rw [hν_pt z, mul_one] at h1; rw [h1]
  have h_compl_val : ν.real (effectiveSupport μ ν)ᶜ = 1 := by
    have hs : (effectiveSupport μ ν)ᶜ = {Sum.inr PUnit.unit} := by
      ext z; rcases z with ⟨⟩ | ⟨⟩ <;>
        simp [effectiveSupport_def, h_rn_pt, μ,
          Measure.dirac_apply' _ (hm_sing.measurableSet_singleton _)]
    rw [hs, measureReal_def, hν_pt, ENNReal.toReal_one]
  have h_eff_zero : (effectiveRefMeasure μ ν).real
      (effectiveSupport (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))ᶜ = 0 := by
    have hfin_e := effectiveMeasure_isFinite μ ν; have hfin_r := effectiveRefMeasure_isFinite μ ν
    have h0 : (effectiveRefMeasure μ ν)
        (effectiveSupport (effectiveMeasure μ ν) (effectiveRefMeasure μ ν))ᶜ = 0 := ae_iff.mp (by
      filter_upwards [effectiveRefMeasure_ac μ ν (Measure.rnDeriv_pos (effectiveMeasure_ac hμν)),
        effectiveRefMeasure_ac μ ν ((effectiveMeasure_ac hμν)
          (Measure.rnDeriv_lt_top (effectiveMeasure μ ν) (effectiveRefMeasure μ ν)))] with y hy0 hyt
      rw [effectiveSupport_def (effectiveMeasure μ ν) (effectiveRefMeasure μ ν), Set.mem_ofPred_eq]
      exact ENNReal.toReal_pos hy0.ne' hyt.ne)
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [shannonPenaltyEntropy_def, shannonPenaltyEntropy_def, hS_eq, h_compl_val, h_eff_zero] at h_eq
  linarith

/-! ### 2. Joint Non-Vacuity Postulate Witnesses -/

private lemma pas_genGEntropy_postulate1 (g : ℝ → ℝ) : Postulate1.{u} (genGEntropy g) := by
  rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ hμν
  have huniv : (μ.map T).real Set.univ = μ.real Set.univ := by
    rw [map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ]
  have h_ae : ∀ᵐ x ∂μ, normRnDeriv (μ.map T) (ν.map T) (T x) = normRnDeriv μ ν x :=
    hμν (normRnDeriv_map T μ ν)
  have hrn : ∀ᵐ y ∂(μ.map T), normRnDeriv (μ.map T) (ν.map T) y = normRnDeriv μ ν (T.symm y) :=
    (ae_map_iff T.measurable.aemeasurable (measurableSet_eq_fun (measurable_normRnDeriv _ _)
      ((measurable_normRnDeriv _ _).comp T.symm.measurable))).mpr
      (h_ae.mono fun _ hx ↦ by
        simp only [Function.comp_apply, T.symm_apply_apply]; exact hx)
  rw [genGEntropy_def, genGEntropy_def, quasiArithmeticMean_def, quasiArithmeticMean_def, huniv,
    integral_congr_ae (hrn.mono fun _ hy ↦ congrArg g hy), integral_map_equiv]
  simp only [MeasurableEquiv.symm_apply_apply]

private lemma pas_genGEntropy_atomic_self {g : ℝ → ℝ}
    (hg_mono : StrictMonoOn g (Set.Ioi 0) ∨ StrictAntiOn g (Set.Ioi 0)) {q : ℝ} (hq : 0 < q) :
    genGEntropy g (atomicMeasure.{u} q) (atomicMeasure.{u} q) = Real.log q := by
  have hne := atomicMeasure_neZero.{u} hq
  rw [genGEntropy_eq_genGHEntropy, genGHEntropy_self hg_mono, atomicMeasure_real_univ hq.le,
    Real.log_inv, neg_neg]

private lemma pas_shannonEntropy_postulate4Int : Postulate4Int.{u} Real.log := by
  rw [postulate4Int_def]; intro X _ μ _ _ f f' _ _ hf_pos hf'_pos hlf hlf' _
  have hmul : (fun x ↦ Real.log (f x * f' x)) =ᵐ[μ] fun x ↦ Real.log (f x) + Real.log (f' x) := by
    filter_upwards [hf_pos, hf'_pos] with x hx hx'; exact Real.log_mul hx.ne' hx'.ne'
  rw [tildeGenGEntropy_def, tildeGenGEntropy_def, tildeGenGEntropy_def,
    ← powerMean_zero_eq_quasiArithmeticMean, ← powerMean_zero_eq_quasiArithmeticMean,
    ← powerMean_zero_eq_quasiArithmeticMean, powerMean_zero, powerMean_zero, powerMean_zero,
    average_eq, average_eq, average_eq, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    Real.log_exp, Real.log_exp, Real.log_exp, integral_congr_ae hmul, integral_add hlf hlf']; ring

/-- **Joint Postulate Witness (Shannon entropy)**: `shannonEntropy` satisfies Postulates A (on
`NaturalGHDomain Real.log`), 1, 2, 3, `4` (on `NaturalGHDomain Real.log`), `4_at`, `4_int`,
`5` (on `NaturalGHDomain Real.log`), and `EffectiveSupportInvariant`. -/
theorem shannonEntropy_satisfies_postulate_hierarchy :
    PostulateADom shannonEntropy.{u} (NaturalGHDomain.{u} Real.log) ∧
      Postulate1.{u} shannonEntropy ∧ Postulate2.{u} shannonEntropy ∧
      Postulate3.{u} shannonEntropy ∧
      Postulate4Dom shannonEntropy.{u} (NaturalGHDomain.{u} Real.log) ∧
      Postulate4At.{u} shannonEntropy ∧ Postulate4Int.{u} Real.log ∧
      Postulate5Dom shannonEntropy.{u} (NaturalGHDomain.{u} Real.log) ∧
      EffectiveSupportInvariant.{u} shannonEntropy := by
  refine ⟨shannonEntropy_postulateA, pas_shannonEntropy_postulate1, pas_shannonEntropy_postulate2,
    pas_shannonEntropy_postulate3, ?_, ?_, pas_shannonEntropy_postulate4Int,
    (postulate5Dom_def shannonEntropy.{u} (NaturalGHDomain.{u} Real.log)).mpr
      fun {_ _ _ _} μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 _ ↦
        pas_shannonEntropy_disjointSum_eq μ₁ ν₁ μ₂ ν₂ h1 h2 hd1 hd2,
    pas_shannonEntropy_effectiveSupportInvariant⟩
  · rw [postulate4Dom_def]; intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 hd12
    have hneμ := pas_neZero_prod μ₁ μ₂
    rw [shannonEntropy_eq_genGEntropy_log h1 ((integrable_rnDeriv_mul_log_iff h1).mpr
        ((naturalGHDomain_def _ _ _).mp hd1)),
      shannonEntropy_eq_genGEntropy_log h2 ((integrable_rnDeriv_mul_log_iff h2).mpr
        ((naturalGHDomain_def _ _ _).mp hd2)),
      shannonEntropy_eq_genGEntropy_log (h1.prod h2) ((integrable_rnDeriv_mul_log_iff
        (h1.prod h2)).mpr ((naturalGHDomain_def _ _ _).mp hd12))]
    exact genGEntropy_prod_of_postulate4Int pas_shannonEntropy_postulate4Int μ₁ ν₁ μ₂ ν₂ h1 h2
      ((naturalGHDomain_def _ _ _).mp hd1) ((naturalGHDomain_def _ _ _).mp hd2)
      ((naturalGHDomain_def _ _ _).mp hd12)
  · exact pas_postulate4At_of_self_eq_log fun q hq ↦ by
      have hne := atomicMeasure_neZero.{u} hq
      rw [pas_shannonEntropy_self_eq, atomicMeasure_real_univ hq.le]

/-- **Joint Postulate Witness (Rényi `p = 2` entropy)**: `renyiEntropy 2` satisfies Postulates A
(on `NaturalGHDomain (fun t ↦ t ^ ((2 : ℝ) - 1))`), 1, 2, 3, `4` (on that domain), `4_at`, and
`EffectiveSupportInvariant`, while failing `Postulate5Dom` on that same domain. -/
theorem renyiEntropy_two_witness :
    PostulateADom (renyiEntropy.{u} 2) (NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1))) ∧
      Postulate1.{u} (renyiEntropy 2) ∧ Postulate2.{u} (renyiEntropy 2) ∧
      Postulate3.{u} (renyiEntropy 2) ∧
      Postulate4Dom (renyiEntropy.{u} 2) (NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1))) ∧
      Postulate4At.{u} (renyiEntropy 2) ∧ EffectiveSupportInvariant.{u} (renyiEntropy 2) ∧
      ¬ Postulate5Dom.{u} (renyiEntropy 2)
          (NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1))) := by
  have h20 : (2 : ℝ) ≠ 0 := by norm_num
  have h21 : (2 : ℝ) ≠ 1 := by norm_num
  have h2_1_ne : (2 : ℝ) - 1 ≠ 0 := by norm_num
  have h_self {Z : Type u} [MeasurableSpace Z] (ν : Measure Z) [NeZero ν] [IsFiniteMeasure ν] :
      renyiEntropy 2 ν ν = Real.log (ν.real Set.univ) := by
    have h_ae : (fun x ↦ (ν.rnDeriv ν x).toReal ^ (2 : ℝ)) =ᵐ[ν] fun _ ↦ (1 : ℝ) :=
      ν.rnDeriv_self.mono fun _ hx ↦ by dsimp only; rw [hx, ENNReal.toReal_one, Real.one_rpow]
    rw [renyiEntropy_of_ne h20 h21, integral_congr_ae h_ae, integral_const, smul_eq_mul, mul_one,
      inv_mul_cancel₀ (pas_pos ν).ne', Real.log_one, mul_zero, add_zero]
  have h_at (q : ℝ) (hq : 0 < q) :
      renyiEntropy 2 (atomicMeasure.{u} q) (atomicMeasure.{u} q) = Real.log q := by
    have hne := atomicMeasure_neZero.{u} hq; rw [h_self, atomicMeasure_real_univ hq.le]
  refine ⟨renyiEntropy_postulateA_of_ne_one two_pos h21, ?_, pas_postulate2_of_self_eq_log h_at,
    ?_, ?_, pas_postulate4At_of_self_eq_log h_at, ?_, ?_⟩
  · rw [postulate1_def]; intro X Y _ _ T μ ν _ _ _ _ _
    rw [renyiEntropy_of_ne h20 h21, renyiEntropy_of_ne h20 h21,
      map_measureReal_apply T.measurable MeasurableSet.univ, Set.preimage_univ,
      pas_integral_rnDeriv_map_equiv T μ ν fun t ↦ t ^ (2 : ℝ)]
  · rw [postulate3_def, renyiEntropy_of_ne h20 h21, uniformTwoPoint_real_univ, Real.log_one,
      zero_add, inv_one, one_mul]
    have h_ae : (fun x ↦ (uniformTwoPoint.{u}.rnDeriv countingTwoPoint.{u} x).toReal ^ (2 : ℝ)) =ᵐ[
        countingTwoPoint.{u}] fun _ ↦ (1 / 4 : ℝ) :=
      rnDeriv_uniformTwoPoint_countingTwoPoint.mono fun _ hx ↦ by
        dsimp only at hx ⊢; rw [hx]; norm_num
    rw [integral_congr_ae h_ae, integral_const, smul_eq_mul, countingTwoPoint_real_univ,
      show (2 : ℝ) * (1 / 4) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  · rw [postulate4Dom_def]; intro X Y _ _ μ₁ ν₁ μ₂ ν₂ _ _ _ _ _ _ _ _ h1 h2 hd1 hd2 hd12
    have hneμ := pas_neZero_prod μ₁ μ₂
    have h_if1 : (if (2 : ℝ) - 1 = 0 then Integrable (fun x ↦ Real.log (normRnDeriv μ₁ ν₁ x)) μ₁
        else Integrable (fun x ↦ normRnDeriv μ₁ ν₁ x ^ ((2 : ℝ) - 1)) μ₁) := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2_1_ne]; exact (naturalGHDomain_def _ _ _).mp hd1
    have h_if2 : (if (2 : ℝ) - 1 = 0 then Integrable (fun y ↦ Real.log (normRnDeriv μ₂ ν₂ y)) μ₂
        else Integrable (fun y ↦ normRnDeriv μ₂ ν₂ y ^ ((2 : ℝ) - 1)) μ₂) := by
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2_1_ne]; exact (naturalGHDomain_def _ _ _).mp hd2
    have hp1 := powerMean_pos_of_integrable ((2 : ℝ) - 1) (ae_normRnDeriv_pos h1)
      fun _ ↦ (naturalGHDomain_def _ _ _).mp hd1
    have hp2 := powerMean_pos_of_integrable ((2 : ℝ) - 1) (ae_normRnDeriv_pos h2)
      fun _ ↦ (naturalGHDomain_def _ _ _).mp hd2
    rw [(renyiEntropy_eq_neg_log_powerMean_of_ne (h1.prod h2) h20 h21
        ((integrable_rnDeriv_rpow_iff (h1.prod h2) h20).mpr
          ((naturalGHDomain_def _ _ _).mp hd12))).1,
      (renyiEntropy_eq_neg_log_powerMean_of_ne h1 h20 h21 ((integrable_rnDeriv_rpow_iff h1 h20).mpr
        ((naturalGHDomain_def _ _ _).mp hd1))).1,
      (renyiEntropy_eq_neg_log_powerMean_of_ne h2 h20 h21 ((integrable_rnDeriv_rpow_iff h2 h20).mpr
        ((naturalGHDomain_def _ _ _).mp hd2))).1,
      powerMean_congr_ae _ ((h1.prod h2) (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂)),
      powerMean_prod_eq ((2 : ℝ) - 1) _ _ μ₁ μ₂
        ((ae_normRnDeriv_pos h1).mono fun _ h ↦ h.le)
        ((ae_normRnDeriv_pos h2).mono fun _ h ↦ h.le)
        (fun _ ↦ ae_normRnDeriv_pos h1) (fun _ ↦ ae_normRnDeriv_pos h2)
        h_if1 h_if2, Real.log_mul hp1.ne' hp2.ne']; ring
  · rw [effectiveSupportInvariant_def]; intro X _ μ ν _ _ _ _ hμν
    rw [renyiEntropy_of_ne h20 h21, renyiEntropy_of_ne h20 h21, effectiveMeasure_real_univ μ ν hμν,
      pas_effectiveSupport_integral_rnDeriv hμν (ψ := fun t : ℝ ↦ t ^ (2 : ℝ))
        (measurable_id.pow_const 2) (by norm_num)]
  · rw [postulate5Dom_def]; intro h5
    let ν₁ : Measure PUnit.{u + 1} := atomicMeasure.{u} 1
    let ν₂ : Measure PUnit.{u + 1} := atomicMeasure.{u} 2
    have hne1 := atomicMeasure_neZero.{u} one_pos; have hne2 := atomicMeasure_neZero.{u} two_pos
    have hμ₂_smul : ν₁ = ENNReal.ofReal (1 / 2) • ν₂ := by
      dsimp only [ν₁, ν₂]; rw [atomicMeasure_def, atomicMeasure_def, smul_smul,
        ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    have h₂ : ν₁ ≪ ν₂ := by rw [hμ₂_smul]; exact Measure.smul_absolutelyContinuous
    have hm1 : ν₁.real Set.univ = 1 := atomicMeasure_real_univ zero_le_one
    have hν2_mass : ν₂.real Set.univ = 2 := atomicMeasure_real_univ (by norm_num)
    have hrn2 : (fun y ↦ (ν₁.rnDeriv ν₂ y).toReal) =ᵐ[ν₂] fun _ ↦ (1 / 2 : ℝ) := by
      rw [hμ₂_smul]
      filter_upwards [Measure.rnDeriv_smul_left_of_ne_top ν₂ ν₂ ENNReal.ofReal_ne_top,
        ν₂.rnDeriv_self] with x hx1 hx2
      rw [hx1, Pi.smul_apply, hx2, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (by norm_num)]
    have hd1 : NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1)) ν₁ ν₁ := naturalGHDomain_self _ ν₁
    have hd2 : NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1)) ν₁ ν₂ := by
      rw [naturalGHDomain_def]
      refine (integrable_const ((1 / 2 : ℝ) ^ ((2 : ℝ) - 1))).congr ?_
      filter_upwards [h₂ hrn2] with x hx
      rw [normRnDeriv_def, hm1, inv_one, one_mul, hx]
    have hd12 : NaturalGHDomain.{u} (fun t ↦ t ^ ((2 : ℝ) - 1))
        (disjointSum ν₁ ν₁) (disjointSumRef ν₁ ν₁ ν₁ ν₂) :=
      naturalGHDomain_disjointSum ν₁ ν₁ ν₁ ν₂ Measure.AbsolutelyContinuous.rfl h₂ hd1 hd2
    have h_eq := h5 ν₁ ν₁ ν₁ ν₂ Measure.AbsolutelyContinuous.rfl h₂ hd1 hd2 hd12
    have h_ae_2 : (fun x ↦ (ν₁.rnDeriv ν₂ x).toReal ^ (2 : ℝ)) =ᵐ[ν₂] fun _ ↦ (1 / 4 : ℝ) :=
      hrn2.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]; norm_num
    have hH1 : renyiEntropy 2 ν₁ ν₁ = 0 := by rw [h_self ν₁, hm1, Real.log_one]
    have hH2 : renyiEntropy 2 ν₁ ν₂ = Real.log 2 := by
      rw [renyiEntropy_of_ne h20 h21, hm1, Real.log_one, zero_add, inv_one, one_mul,
        integral_congr_ae h_ae_2, integral_const, smul_eq_mul, hν2_mass,
        show (2 : ℝ) * (1 / 4) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
    let μ := disjointSum ν₁ ν₁; let ν := disjointSumRef ν₁ ν₁ ν₁ ν₂
    have hμ_mass : μ.real Set.univ = 2 := by
      dsimp only [μ]; rw [disjointSum_real_univ, hm1]; norm_num
    have h_ae_inl :
        (fun x ↦ (μ.rnDeriv ν (Sum.inl x)).toReal ^ (2 : ℝ)) =ᵐ[ν₁] fun _ ↦ (4 : ℝ) := by
      filter_upwards [normRnDeriv_disjointSum_inl ν₁ ν₁ ν₁ ν₂, ν₁.rnDeriv_self] with x hx1 hx2
      rw [normRnDeriv_def, normRnDeriv_def, hμ_mass, hm1, hx2, ENNReal.toReal_one] at hx1
      have h : (μ.rnDeriv ν (Sum.inl x)).toReal = 2 := by linarith
      rw [h]; norm_num
    have h_ae_inr :
        (fun y ↦ (μ.rnDeriv ν (Sum.inr y)).toReal ^ (2 : ℝ)) =ᵐ[ν₂] fun _ ↦ (1 : ℝ) := by
      filter_upwards [normRnDeriv_disjointSum_inr ν₁ ν₁ ν₁ ν₂, hrn2] with y hy1 hy2
      rw [normRnDeriv_def, normRnDeriv_def, hμ_mass, hm1, hy2] at hy1
      have h : (μ.rnDeriv ν (Sum.inr y)).toReal = 1 := by linarith
      rw [h]; norm_num
    have h_int_sum : ∫ z, (μ.rnDeriv ν z).toReal ^ (2 : ℝ) ∂ν = 3 := by
      have h_aes : AEStronglyMeasurable (fun z ↦ (μ.rnDeriv ν z).toReal ^ (2 : ℝ)) ν :=
        ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.pow_const 2).aestronglyMeasurable
      rw [pas_disjointSumRef_integral ν₁ ν₁ ν₁ ν₂ h_aes
          ((integrable_const _).congr h_ae_inl.symm) ((integrable_const _).congr h_ae_inr.symm),
        hm1, integral_congr_ae h_ae_inl, integral_congr_ae h_ae_inr, integral_const,
        integral_const, smul_eq_mul, smul_eq_mul, hm1, hν2_mass]; norm_num
    have hH_lhs : renyiEntropy 2 μ ν = Real.log (4 / 3) := by
      rw [renyiEntropy_of_ne h20 h21, hμ_mass, h_int_sum, show (1 - (2 : ℝ))⁻¹ = -1 by norm_num,
        neg_one_mul, Real.log_mul (by norm_num) (by norm_num), Real.log_inv,
        Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 * 2 by norm_num,
        Real.log_mul (by norm_num) (by norm_num)]; ring
    rw [hH_lhs, hm1, hH1, hH2] at h_eq
    have h_log_eq : Real.log (16 / 9 : ℝ) = Real.log 2 := by
      calc Real.log (16 / 9 : ℝ) = Real.log ((4 / 3 : ℝ) * (4 / 3)) := by norm_num
        _ = 2 * Real.log (4 / 3) := by rw [Real.log_mul (by norm_num) (by norm_num)]; ring
        _ = Real.log 2 := by linarith
    have hnum : (16 / 9 : ℝ) = 2 := Real.log_injOn_pos (by norm_num) two_pos h_log_eq
    norm_num at hnum

/-- **Joint Postulate Witness (arctangent entropy)**: `genGEntropy Real.arctan` satisfies
Postulates A (on `NaturalGHDomain Real.arctan`), 1, 2, `4_at`, and `EffectiveSupportInvariant`,
while failing `Postulate4Dom` on `NaturalGHDomain Real.arctan`. -/
theorem arctanEntropy_witness :
    PostulateADom (genGEntropy.{u} Real.arctan) (NaturalGHDomain.{u} Real.arctan) ∧
      Postulate1.{u} (genGEntropy Real.arctan) ∧ Postulate2.{u} (genGEntropy Real.arctan) ∧
      Postulate4At.{u} (genGEntropy Real.arctan) ∧
      EffectiveSupportInvariant.{u} (genGEntropy Real.arctan) ∧
      ¬ Postulate4Dom.{u} (genGEntropy Real.arctan) (NaturalGHDomain.{u} Real.arctan) := by
  have harc_cont : ContinuousOn Real.arctan (Set.Ioi 0) := Real.continuous_arctan.continuousOn
  have harc_mono : StrictMonoOn Real.arctan (Set.Ioi 0) := Real.arctan_strictMono.strictMonoOn _
  have harc_disj : StrictMonoOn Real.arctan (Set.Ioi 0) ∨ StrictAntiOn Real.arctan (Set.Ioi 0) :=
    Or.inl harc_mono
  have hA : PostulateADom (genGEntropy.{u} Real.arctan) (NaturalGHDomain.{u} Real.arctan) := by
    have h_cvx : @ite Prop (StrictMonoOn Real.arctan (Set.Ioi 0)) (Classical.propDecidable _)
        (StrictConvexOn ℝ (Set.Ioi 0) (fun u ↦ Real.arctan u⁻¹))
        (StrictConcaveOn ℝ (Set.Ioi 0) (fun u ↦ Real.arctan u⁻¹)) := by
      rw [(@ite_eq_left_iff Prop (StrictMonoOn Real.arctan (Set.Ioi 0))
        (Classical.propDecidable _) _ _).mpr fun h ↦ absurd harc_mono h]
      exact arctan_not_homogeneous_witness.2
    have h_gh := ((thm_ent_admit.{u} Real.arctan (fun u ↦ -Real.log u)
      (fun _ ha _ hb hab ↦ neg_lt_neg (Real.strictMonoOn_log ha hb hab))
      harc_cont harc_disj).out 3 1).mp h_cvx
    have heq : @genGEntropy.{u} Real.arctan =
        @genGHEntropy.{u} Real.arctan (fun u ↦ -Real.log u) := by
      funext X _; ext μ ν; exact genGEntropy_eq_genGHEntropy Real.arctan μ ν
    rwa [heq]
  refine ⟨hA, pas_genGEntropy_postulate1 Real.arctan,
    pas_postulate2_of_self_eq_log (fun _ hq ↦ pas_genGEntropy_atomic_self harc_disj hq),
    pas_postulate4At_of_self_eq_log (fun _ hq ↦ pas_genGEntropy_atomic_self harc_disj hq),
    genGEntropy_effectiveSupportInvariant Real.arctan, ?_⟩
  rw [postulate4Dom_def]; intro h4
  let ν₀ : Measure Bool := (1 / 2 : ℝ≥0∞) • Measure.count
  have hν₀_ne : NeZero ν₀ := ⟨fun h ↦ by
    have h0 := congrArg (· Set.univ) h; rw [smul_apply, Measure.count_univ] at h0; norm_num at h0⟩
  have hν₀_fin : IsFiniteMeasure ν₀ :=
    ⟨by rw [smul_apply, Measure.count_univ]; exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  let T : ULift.{u, 0} Bool ≃ᵐ Bool := MeasurableEquiv.ulift
  let μ₁ : Measure (ULift.{u, 0} Bool) := ν₀.map T.symm
  have hμ₁_ne : NeZero μ₁ := ⟨fun h ↦ by
    have h0 := congrArg (· Set.univ) h
    rw [Measure.map_apply T.symm.measurable MeasurableSet.univ, Set.preimage_univ] at h0
    exact NeZero.ne ν₀ (Measure.measure_univ_eq_zero.mp h0)⟩
  have hμ₁_fin : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ν₀ T.symm
  let f₀ : Bool → ℝ := fun b ↦ if b then (1 / 2 : ℝ) else 1
  let f₁ : ULift.{u, 0} Bool → ℝ := fun b ↦ f₀ (T b)
  have hf₁_meas : Measurable f₁ := (Measurable.of_discrete (f := f₀)).comp T.measurable
  have hf₁_pos (b : ULift.{u, 0} Bool) : 0 < f₁ b := by
    dsimp only [f₁, f₀]; cases hTb : T b <;> norm_num [hTb]
  let ν₁ : Measure (ULift.{u, 0} Bool) := invWeightedRef μ₁ f₁
  have hν₁_fin := invWeightedRef_isFinite (μ := μ₁) hf₁_pos Integrable.of_finite
  have hν₁_ne := invWeightedRef_neZero (μ := μ₁) hf₁_meas hf₁_pos
  have h₁ : μ₁ ≪ ν₁ := ac_invWeightedRef hf₁_meas hf₁_pos
  let μ₂ : Measure PUnit.{u + 1} := atomicMeasure.{u} 1
  let ν₂ : Measure PUnit.{u + 1} := atomicMeasure.{u} (1 / 2)
  have hμ₂_ne := atomicMeasure_neZero.{u} one_pos
  have hν₂_ne := atomicMeasure_neZero.{u} (by norm_num : (0 : ℝ) < 1 / 2)
  have hμ₂_eq : μ₂ = ENNReal.ofReal 2 • ν₂ := by
    dsimp only [μ₂, ν₂]; rw [atomicMeasure_def, atomicMeasure_def, smul_smul,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have h₂ : μ₂ ≪ ν₂ := by rw [hμ₂_eq]; exact Measure.smul_absolutelyContinuous
  have h_prod := h4 μ₁ ν₁ μ₂ ν₂ h₁ h₂
    ((naturalGHDomain_def _ _ _).mpr Integrable.of_finite)
    ((naturalGHDomain_def _ _ _).mpr Integrable.of_finite)
    ((naturalGHDomain_def _ _ _).mpr Integrable.of_finite)
  have h_qam_equiv (φ : Bool → ℝ) :
      quasiArithmeticMean Real.arctan (fun b ↦ φ (T b)) μ₁ =
        quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) φ ν₀ := by
    rw [quasiArithmeticMean_def, ← quasiArithmeticMeanOn_def,
      quasiArithmeticMeanOn_def, quasiArithmeticMeanOn_def,
      map_measureReal_apply T.symm.measurable MeasurableSet.univ, Set.preimage_univ,
      integral_map_equiv]
    simp only [MeasurableEquiv.apply_symm_apply]
  have hrn₁ := normRnDeriv_invWeightedRef (μ := μ₁) hf₁_meas hf₁_pos Integrable.of_finite
  have hrn₂ : normRnDeriv μ₂ ν₂ =ᵐ[μ₂] fun _ ↦ (2 : ℝ) := by
    have h := normRnDeriv_smul_self_ae ν₂ two_pos
    rw [← hμ₂_eq, atomicMeasure_real_univ (by norm_num)] at h
    filter_upwards [h] with _ hx; rw [hx]; norm_num
  have h_prod_ae : normRnDeriv (μ₁.prod μ₂) (ν₁.prod ν₂) =ᵐ[μ₁.prod μ₂] fun z ↦ 2 * f₁ z.1 := by
    filter_upwards [(h₁.prod h₂) (normRnDeriv_prod μ₁ ν₁ μ₂ ν₂),
      Measure.quasiMeasurePreserving_fst.ae hrn₁,
      Measure.quasiMeasurePreserving_snd.ae hrn₂] with z h12z h1z h2z
    rw [h12z, h1z, h2z, mul_comm]
  have hH₁ : genGEntropy Real.arctan μ₁ ν₁ =
      -Real.log (quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) f₀ ν₀) := by
    rw [genGEntropy_def, quasiArithmeticMean_congr_ae hrn₁, h_qam_equiv f₀]
  have hH₂ : genGEntropy Real.arctan μ₂ ν₂ = -Real.log 2 := by
    rw [genGEntropy_def, quasiArithmeticMean_congr_ae hrn₂,
      quasiArithmeticMean_const harc_disj two_pos]
  have hH₁₂ : genGEntropy Real.arctan (μ₁.prod μ₂) (ν₁.prod ν₂) =
      -Real.log (quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) (fun b ↦ 2 * f₀ b) ν₀) := by
    rw [genGEntropy_def, quasiArithmeticMean_congr_ae h_prod_ae,
      quasiArithmeticMean_prod_fst Real.arctan (fun b ↦ 2 * f₁ b) μ₁ μ₂,
      h_qam_equiv (fun b ↦ 2 * f₀ b)]
  rw [hH₁₂, hH₁, hH₂] at h_prod
  have hm1_pos : 0 < quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) f₀ ν₀ :=
    quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) harc_cont
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [f₀]) Integrable.of_finite
  have hm2_pos : 0 < quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) (fun b ↦ 2 * f₀ b) ν₀ :=
    quasiArithmeticMeanOn_mem_of_mem_ae (convex_Ioi 0) harc_cont
      (Eventually.of_forall fun b ↦ by cases b <;> norm_num [f₀]) Integrable.of_finite
  have hlog_eq : Real.log (quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) (fun b ↦ 2 * f₀ b) ν₀) =
      Real.log (2 * quasiArithmeticMeanOn Real.arctan (Set.Ioi 0) f₀ ν₀) := by
    rw [Real.log_mul two_ne_zero hm1_pos.ne']; linarith
  exact arctan_not_homogeneous_witness.1
    (Real.log_injOn_pos hm2_pos (mul_pos two_pos hm1_pos) hlog_eq)

end Papers.arxiv_2608_13917
