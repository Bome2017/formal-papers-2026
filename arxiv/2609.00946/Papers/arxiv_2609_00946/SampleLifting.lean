module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Simnacher, Georg Keilbar, Benjamin
   König, Christoph Lippert, Sonja Greven, "Embedded Conditional Independence Tests for Large
   Language Model Generated Text with an Application to German Parliament Speeches",
   arXiv:2609.00946 (v1), https://arxiv.org/abs/2609.00946. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00946.Disintegration
public import Papers.arxiv_2609_00946.MeanDisintegration
public import PaperLib.Probability.Independence.IIDSample

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Sample-Level Lifting for Conditional Independence and Conditional Mean Independence

Lifting theorems connecting single-observation conditional (mean) independence on
`E_X × E_Y × E_Z` with `n`-fold i.i.d. sample conditional (mean) independence on
`Fin n → E_X × E_Y × E_Z`, together with disintegration on sample spaces and the equivalence
between conditional independence and conditional mean independence for finite categorical `Y`.

## Main declarations

* `Papers.arxiv_2609_00946.SampleCondIndepNullSet`,
  `Papers.arxiv_2609_00946.measurableSet_sampleCondIndepNullSet`,
  `Papers.arxiv_2609_00946.disintCondIndepNull_sample`: sample-level null class $\mathcal{P}_0$,
  measurability, and disintegration on `Fin n → E_A × E_B × E_C`.
* `Papers.arxiv_2609_00946.isIIDSample_condIndep_sample_iff`,
  `Papers.arxiv_2609_00946.pi_mem_sampleCondIndepNullSet_iff`: Lemma 19 (`lem:lift`) for i.i.d.
  samples and `n`-fold product measures `Measure.pi`.
* `Papers.arxiv_2609_00946.isIIDSample_condExpMean_sample_iff`,
  `Papers.arxiv_2609_00946.pi_mem_condExpMeanSampleNullSet_iff`: Lemma 20 (`lem:lifting-mean`)
  for integrable vector-valued `Y` and `n`-fold product measures.
* `Papers.arxiv_2609_00946.mem_condIndepNullSet_fin_iff_condExpMeanNullSet`,
  `Papers.arxiv_2609_00946.pi_mem_sampleCondIndepNullSet_fin_iff_mean`: equivalence of CI and
  conditional mean independence for finite categorical outcomes `Fin (K + 1)`
  (`remark:equivalence_ci_mean_cat_Y`).

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Lemma 19 (`\label{lem:lift}`, L1166-1213):
  sample-level CI lifting.
* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Lemma 20 (`\label{lem:lifting-mean}`, L1215-1241):
  sample-level conditional mean independence lifting.
* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Remark 16 (`\label{remark:equivalence_ci_mean_cat_Y}`,
  L728-739): categorical equivalence on single observations and product measures.

## Formalization Notes

None (the reverse implications of Lemmas 19 and 20 use `[NeZero n]`, matching the standing
sample convention `i = 1, ..., n` in `cit_for_llms.tex` L195, L1166, L1215).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section SampleNullAndMap

/-- Sample-level conditional independence null class on `Fin n → E_A × E_B × E_C`, consisting of
probability measures `Q` satisfying `A^n ⊥ B^n | C^n` under `Q` (without requiring `Q` to be a
product measure). -/
def SampleCondIndepNullSet (n : ℕ) (E_A E_B E_C : Type*)
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C] :
    Set (Measure (Fin n → E_A × E_B × E_C)) :=
  CondIndepProjNullSet
    (fun s : Fin n → E_A × E_B × E_C ↦ fun i ↦ (s i).1)
    (fun s : Fin n → E_A × E_B × E_C ↦ fun i ↦ (s i).2.1)
    (fun s : Fin n → E_A × E_B × E_C ↦ fun i ↦ (s i).2.2)

@[simp]
theorem mem_sampleCondIndepNullSet_iff {n : ℕ} {E_A E_B E_C : Type*}
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    {μ : Measure (Fin n → E_A × E_B × E_C)} :
    μ ∈ SampleCondIndepNullSet n E_A E_B E_C ↔
      IsProbabilityMeasure μ ∧
        SubsigmaCondIndep
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap fun s i ↦ (s i).2.2)
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap fun s i ↦ (s i).1)
          ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_B)).comap fun s i ↦ (s i).2.1)
          μ := by
  simpa only [SampleCondIndepNullSet] using mem_condIndepProjNullSet_iff

/-- Measurability of the sample-level fiber conditional independence locus
`{w : 𝒲 | κ w ∈ SampleCondIndepNullSet n E_A E_B E_C}` for arbitrary `(𝒲, 𝒢)`. -/
theorem measurableSet_sampleCondIndepNullSet
    {n : ℕ} {𝒲 E_A E_B E_C : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_B] [StandardBorelSpace E_C]
    (κ : Kernel 𝒲 (Fin n → E_A × E_B × E_C)) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ SampleCondIndepNullSet n E_A E_B E_C} :=
  measurableSet_condIndepProjNullSet
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))
    κ

/-- Sample-level disintegration of conditional independence (`lem:disintegration-general` on
`Fin n → E_A × E_B × E_C`): `A^n ⊥ B^n | (C^n, W)` under `P` iff `κ w ∈ SampleCondIndepNullSet`
for `(P.map W)`-a.e. `w`. -/
theorem disintCondIndepNull_sample
    {n : ℕ} {Ω 𝒲 E_A E_B E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_B] [StandardBorelSpace E_C]
    {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → Fin n → E_A × E_B × E_C} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 (Fin n → E_A × E_B × E_C)} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P) :
    SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_C)).comap (fun ω i ↦ (V ω i).2.2) ⊔
          m𝒲.comap W)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_A)).comap fun ω i ↦ (V ω i).1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_B)).comap fun ω i ↦ (V ω i).2.1)
        P ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ SampleCondIndepNullSet n E_A E_B E_C :=
  disintCondIndepNull_of_proj
    (measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_fst.comp measurable_snd).comp (measurable_pi_apply i))
    (measurable_pi_iff.mpr fun i ↦
      (measurable_snd.comp measurable_snd).comp (measurable_pi_apply i))
    hV hW hκ

/-- Conditional expectation commutes with pushforward along a measurable map `V`. -/
theorem condExp_comp_eq_condExp_map {Ω E S F : Type*} [mΩ : MeasurableSpace Ω]
    [mE : MeasurableSpace E] [mS : MeasurableSpace S]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} (hV : Measurable V)
    {pS : E → S} (hpS : Measurable pS) {g : E → F}
    (hg_sm : StronglyMeasurable g)
    (hg_int : Integrable (fun ω ↦ g (V ω)) P) :
    P[fun ω ↦ g (V ω) | mS.comap (pS ∘ V)] =ᵐ[P]
      fun ω ↦ ((P.map V)[g | mS.comap pS]) (V ω) := by
  have hm_eq : mS.comap (pS ∘ V) = (mS.comap pS).comap V := MeasurableSpace.comap_comp.symm
  have hm_le : mS.comap (pS ∘ V) ≤ mΩ := (hpS.comp hV).comap_le
  have hg_map_int : Integrable g (P.map V) :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hV.aemeasurable).mpr hg_int
  let Φ : E → F := (P.map V)[g | mS.comap pS]
  have hΦ_sm_E : StronglyMeasurable[mS.comap pS] Φ := stronglyMeasurable_condExp
  have hΦ_sm : StronglyMeasurable[mS.comap (pS ∘ V)] (fun ω ↦ Φ (V ω)) := by
    rw [hm_eq]
    exact hΦ_sm_E.comp_measurable (Measurable.of_comap_le le_rfl)
  have hΦ_int : Integrable (fun ω ↦ Φ (V ω)) P :=
    (integrable_map_measure (integrable_condExp (μ := P.map V)).aestronglyMeasurable
      hV.aemeasurable).mp integrable_condExp
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hg_int (fun _ _ _ ↦ hΦ_int.integrableOn)
    (fun t ht _ ↦ ?_) hΦ_sm.aestronglyMeasurable).symm
  rcases ht with ⟨u, hu, rfl⟩
  have hu_E : MeasurableSet[mS.comap pS] (pS ⁻¹' u) := ⟨u, hu, rfl⟩
  have h_pre : (pS ∘ V) ⁻¹' u = V ⁻¹' (pS ⁻¹' u) := rfl
  rw [h_pre, ← setIntegral_map (hpS hu) (hΦ_sm_E.mono hpS.comap_le).aestronglyMeasurable
      hV.aemeasurable,
    ← setIntegral_map (hpS hu) hg_sm.aestronglyMeasurable hV.aemeasurable]
  exact setIntegral_condExp hpS.comap_le hg_map_int hu_E

/-- Conditional independence of measurable projections under `P` coincides with conditional
independence of the corresponding projections under the pushforward `P.map V`. -/
theorem subsigmaCondIndep_comap_iff_map {Ω E E_A E_B E_C : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B]
    [mC : MeasurableSpace E_C] {P : Measure Ω} [IsFiniteMeasure P]
    {V : Ω → E} (hV : Measurable V)
    {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC) :
    SubsigmaCondIndep (mC.comap (pC ∘ V)) (mA.comap (pA ∘ V)) (mB.comap (pB ∘ V)) P ↔
      SubsigmaCondIndep (mC.comap pC) (mA.comap pA) (mB.comap pB) (P.map V) := by
  have h_map_fin : IsFiniteMeasure (P.map V) := inferInstance
  rw [subsigmaCondIndep_iff, subsigmaCondIndep_iff]
  have h_ind_bdd : ∀ {s : Set E}, MeasurableSet s →
      Integrable (fun ω ↦ s.indicator (fun _ ↦ (1 : ℝ)) (V ω)) P := fun hs ↦
    (integrable_const (1 : ℝ)).indicator (hV hs)
  have h_step : ∀ {sA sB : Set E}, MeasurableSet[mA.comap pA] sA →
      MeasurableSet[mB.comap pB] sB →
      (P[(V ⁻¹' sA ∩ V ⁻¹' sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap (pC ∘ V)] =ᵐ[P]
        P[(V ⁻¹' sA).indicator (fun _ ↦ (1 : ℝ)) | mC.comap (pC ∘ V)] *
        P[(V ⁻¹' sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap (pC ∘ V)] ↔
      (P.map V)[(sA ∩ sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] =ᵐ[P.map V]
        (P.map V)[sA.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] *
        (P.map V)[sB.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC]) := by
    intro sA sB hsA hsB
    have hsAE : MeasurableSet sA := hpA.comap_le _ hsA
    have hsBE : MeasurableSet sB := hpB.comap_le _ hsB
    have hfA : StronglyMeasurable (sA.indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hsAE
    have hfB : StronglyMeasurable (sB.indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hsBE
    have hfAB : StronglyMeasurable ((sA ∩ sB).indicator (fun _ ↦ (1 : ℝ))) :=
      stronglyMeasurable_const.indicator (hsAE.inter hsBE)
    have h1 := condExp_comp_eq_condExp_map hV hpC hfA (h_ind_bdd hsAE)
    have h2 := condExp_comp_eq_condExp_map hV hpC hfB (h_ind_bdd hsBE)
    have h12 := condExp_comp_eq_condExp_map hV hpC hfAB (h_ind_bdd (hsAE.inter hsBE))
    have h_preA : (V ⁻¹' sA).indicator (fun _ : Ω ↦ (1 : ℝ)) =
        fun ω ↦ sA.indicator (fun _ ↦ (1 : ℝ)) (V ω) := rfl
    have h_preB : (V ⁻¹' sB).indicator (fun _ : Ω ↦ (1 : ℝ)) =
        fun ω ↦ sB.indicator (fun _ ↦ (1 : ℝ)) (V ω) := rfl
    have h_preAB : (V ⁻¹' sA ∩ V ⁻¹' sB).indicator (fun _ : Ω ↦ (1 : ℝ)) =
        fun ω ↦ (sA ∩ sB).indicator (fun _ ↦ (1 : ℝ)) (V ω) := rfl
    rw [h_preA, h_preB, h_preAB]
    have h_meas_L :
        Measurable ((P.map V)[(sA ∩ sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC]) :=
      (stronglyMeasurable_condExp.mono hpC.comap_le).measurable
    have h_meas_R : Measurable
        (((P.map V)[sA.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] : E → ℝ) *
          (P.map V)[sB.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC]) :=
      (stronglyMeasurable_condExp.mono hpC.comap_le).measurable.mul
        (stronglyMeasurable_condExp.mono hpC.comap_le).measurable
    have h_ae_eq :
        ((fun ω ↦ (P.map V)[(sA ∩ sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] (V ω)) =ᵐ[P]
          fun ω ↦ ((P.map V)[sA.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] *
            (P.map V)[sB.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC]) (V ω)) ↔
        (P.map V)[(sA ∩ sB).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] =ᵐ[P.map V]
          (P.map V)[sA.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] *
          (P.map V)[sB.indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] :=
      (ae_map_iff hV.aemeasurable (measurableSet_eq_fun h_meas_L h_meas_R)).symm
    rw [← h_ae_eq]
    constructor
    · intro hP
      filter_upwards [hP, h1, h2, h12] with ω hω hω1 hω2 hω12
      simp only [Pi.mul_apply] at hω ⊢
      rw [← hω12, ← hω1, ← hω2]
      exact hω
    · intro hmap
      filter_upwards [hmap, h1, h2, h12] with ω hω hω1 hω2 hω12
      simp only [Pi.mul_apply] at hω ⊢
      rw [hω12, hω1, hω2]
      exact hω
  constructor
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' : MeasurableSet[mA.comap pA] (pA ⁻¹' a) := ⟨a, ha, rfl⟩
    have hb' : MeasurableSet[mB.comap pB] (pB ⁻¹' b) := ⟨b, hb, rfl⟩
    exact (h_step ha' hb').mp (h ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
  · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have ha' : MeasurableSet[mA.comap pA] (pA ⁻¹' a) := ⟨a, ha, rfl⟩
    have hb' : MeasurableSet[mB.comap pB] (pB ⁻¹' b) := ⟨b, hb, rfl⟩
    exact (h_step ha' hb').mpr (h ha' hb')

/-- Conditional mean equality of measurable projections under `P` coincides with conditional mean
equality under the pushforward `P.map V` when the target `F` has `MeasurableEq`. -/
theorem condExp_comap_eq_iff_map {Ω E E_A E_C F : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [mA : MeasurableSpace E_A] [mC : MeasurableSpace E_C]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} (hV : Measurable V)
    {pA : E → E_A} {pB : E → F} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    (hpB_int : Integrable (fun ω ↦ pB (V ω)) P) :
    P[fun ω ↦ pB (V ω) | mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V)] =ᵐ[P]
        P[fun ω ↦ pB (V ω) | mC.comap (pC ∘ V)] ↔
      (P.map V)[pB | mA.comap pA ⊔ mC.comap pC] =ᵐ[P.map V]
        (P.map V)[pB | mC.comap pC] := by
  let pAC : E → E_A × E_C := fun e ↦ (pA e, pC e)
  have hpAC : Measurable pAC := hpA.prodMk hpC
  have h_comap1 : (inferInstance : MeasurableSpace (E_A × E_C)).comap pAC =
      mA.comap pA ⊔ mC.comap pC := MeasurableSpace.comap_prodMk pA pC
  have h_comap2 : (inferInstance : MeasurableSpace (E_A × E_C)).comap (pAC ∘ V) =
      mA.comap (pA ∘ V) ⊔ mC.comap (pC ∘ V) := MeasurableSpace.comap_prodMk (pA ∘ V) (pC ∘ V)
  have h1 := condExp_comp_eq_condExp_map hV hpAC hpB.stronglyMeasurable hpB_int
  have h2 := condExp_comp_eq_condExp_map hV hpC hpB.stronglyMeasurable hpB_int
  rw [h_comap1] at h1
  rw [h_comap2] at h1
  have h_meas1 : Measurable ((P.map V)[pB | mA.comap pA ⊔ mC.comap pC]) :=
    (stronglyMeasurable_condExp.mono (sup_le hpA.comap_le hpC.comap_le)).measurable
  have h_meas2 : Measurable ((P.map V)[pB | mC.comap pC]) :=
    (stronglyMeasurable_condExp.mono hpC.comap_le).measurable
  have h_ae :
      ((fun ω ↦ ((P.map V)[pB | mA.comap pA ⊔ mC.comap pC]) (V ω)) =ᵐ[P]
        fun ω ↦ ((P.map V)[pB | mC.comap pC]) (V ω)) ↔
      (P.map V)[pB | mA.comap pA ⊔ mC.comap pC] =ᵐ[P.map V] (P.map V)[pB | mC.comap pC] :=
    (ae_map_iff hV.aemeasurable (measurableSet_eq_fun h_meas1 h_meas2)).symm
  rw [← h_ae]
  constructor
  · intro hP
    filter_upwards [hP, h1, h2] with ω hω hω1 hω2
    rw [← hω1, ← hω2]
    exact hω
  · intro hmap
    filter_upwards [hmap, h1, h2] with ω hω hω1 hω2
    rw [hω1, hω2]
    exact hω

/-- Independence of σ-algebras implies conditional independence given the trivial σ-algebra `⊥`. -/
theorem subsigmaCondIndep_of_indep {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ)
    (h_indep : Indep m₁ m₂ P) :
    SubsigmaCondIndep ⊥ m₁ m₂ P := by
  rw [subsigmaCondIndep_iff]
  intro t₁ ht₁ t₂ ht₂
  have ht₁Ω : MeasurableSet[mΩ] t₁ := hm₁ _ ht₁
  have ht₂Ω : MeasurableSet[mΩ] t₂ := hm₂ _ ht₂
  have h12 : P[(t₁ ∩ t₂).indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ P.real (t₁ ∩ t₂) := by
    rw [condExp_bot]; funext _
    exact integral_indicator_one (mX := mΩ) (ht₁Ω.inter ht₂Ω)
  have h1 : P[t₁.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ P.real t₁ := by
    rw [condExp_bot]; funext _
    exact integral_indicator_one (mX := mΩ) ht₁Ω
  have h2 : P[t₂.indicator (fun _ ↦ (1 : ℝ)) | ⊥] = fun _ ↦ P.real t₂ := by
    rw [condExp_bot]; funext _
    exact integral_indicator_one (mX := mΩ) ht₂Ω
  rw [h12, h1, h2]
  have hind := (Indep_iff m₁ m₂ P).mp h_indep t₁ t₂ ht₁ ht₂
  have h_real : P.real (t₁ ∩ t₂) = P.real t₁ * P.real t₂ := by
    simp [measureReal_def, hind, ENNReal.toReal_mul]
  exact Eventually.of_forall fun _ ↦ h_real

/-- Independence of random variables implies `SubsigmaCondIndep ⊥ (comap f) (comap g) P`. -/
theorem subsigmaCondIndep_of_indepFun {Ω β γ : Type*} [mΩ : MeasurableSpace Ω]
    [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → β} {g : Ω → γ}
    (hf : Measurable f) (hg : Measurable g) (h_indep : IndepFun f g P) :
    SubsigmaCondIndep ⊥ (mβ.comap f) (mγ.comap g) P :=
  subsigmaCondIndep_of_indep hf.comap_le hg.comap_le ((IndepFun_iff_Indep f g P).mp h_indep)

/-- The canonical coordinate projections on `(Fin n → E, Measure.pi (fun _ ↦ ν))` form an
`IsIIDSample` with common marginal `ν` whenever `ν` is a probability measure. -/
theorem isIIDSample_eval_pi {n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν] :
    IsIIDSample (fun (i : Fin n) (s : Fin n → E) ↦ s i) ν (Measure.pi fun _ ↦ ν) := by
  rw [isIIDSample_iff]
  refine ⟨iIndepFun_pi fun _ ↦ aemeasurable_id, fun i ↦ measurable_pi_apply i, fun i ↦ ?_⟩
  rw [Measure.pi_map_eval]
  simp [measure_univ]

end SampleNullAndMap

section LiftingCI

private lemma condExp_fin_prod_indicator_eq
    {n : ℕ} {Ω E E_Z : Type*} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    [mZ : MeasurableSpace E_Z] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin n → Ω → E} (h_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    {pZ : E → E_Z} (hpZ : Measurable pZ)
    {U : Fin n → Set E} (hU : ∀ i, MeasurableSet (U i)) :
    P[fun ω ↦ ∏ i : Fin n, (U i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω i ↦ pZ (S i ω))]
      =ᵐ[P]
    fun ω ↦ ∏ i : Fin n,
      P[fun ω' ↦ (U i).indicator (fun _ ↦ (1 : ℝ)) (S i ω') | mZ.comap (pZ ∘ S i)] ω := by
  let Z_vec : Ω → Fin n → E_Z := fun ω i ↦ pZ (S i ω)
  have hZ_vec : Measurable Z_vec := measurable_pi_iff.mpr fun i ↦ hpZ.comp (hS_meas i)
  let mZn : MeasurableSpace Ω :=
    (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap Z_vec
  have hmZn_le : mZn ≤ mΩ := hZ_vec.comap_le
  have hmZ_le : ∀ i : Fin n, mZ.comap (pZ ∘ S i) ≤ mZn := fun i ↦
    comap_comp_le (measurable_pi_apply i) Z_vec
  let f : Fin n → Ω → ℝ := fun i ω ↦ (U i).indicator (fun _ ↦ (1 : ℝ)) (S i ω)
  let g : Fin n → Ω → ℝ := fun i ↦ P[f i | mZ.comap (pZ ∘ S i)]
  have hf_meas : ∀ i, Measurable[mΩ] (f i) := fun i ↦
    (measurable_const.indicator (hU i)).comp (hS_meas i)
  have hf_bdd : ∀ i ω, |f i ω| ≤ (1 : ℝ) := fun i ω ↦ by
    by_cases h : S i ω ∈ U i <;> simp [f, h]
  have hf_prod_int : Integrable (fun ω ↦ ∏ i : Fin n, f i ω) P := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ (Eventually.of_forall fun ω ↦ ?_)
    · exact (Finset.measurable_prod (m := mΩ) Finset.univ fun i _ ↦
        hf_meas i).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg (f i ω)) fun i _ ↦ hf_bdd i ω
  have hg_sm : ∀ i, StronglyMeasurable[mZ.comap (pZ ∘ S i)] (g i) := fun _ ↦
    stronglyMeasurable_condExp
  have hg_sm_Zn : ∀ i, StronglyMeasurable[mZn] (g i) := fun i ↦
    (hg_sm i).mono (hmZ_le i)
  have hg_prod_sm_Zn : StronglyMeasurable[mZn] (fun ω ↦ ∏ i : Fin n, g i ω) :=
    Finset.stronglyMeasurable_fun_prod Finset.univ fun i _ ↦ hg_sm_Zn i
  have hg_bdd : ∀ i : Fin n, ∀ᵐ ω ∂P, |g i ω| ≤ (1 : ℝ) := fun i ↦
    ae_bdd_abs_condExp_of_ae_bdd_abs (Eventually.of_forall (hf_bdd i))
  have hg_prod_bdd : ∀ᵐ ω ∂P, ‖∏ i : Fin n, g i ω‖ ≤ (1 : ℝ) := by
    have h_all : ∀ᵐ ω ∂P, ∀ i : Fin n, |g i ω| ≤ (1 : ℝ) := ae_all_iff.mpr hg_bdd
    filter_upwards [h_all] with ω hω
    rw [Real.norm_eq_abs, Finset.abs_prod]
    exact Finset.prod_le_one₀ (fun i _ ↦ abs_nonneg (g i ω)) fun i _ ↦ hω i
  have hg_prod_int : Integrable (fun ω ↦ ∏ i : Fin n, g i ω) P :=
    Integrable.mono' (integrable_const (1 : ℝ)) (hg_prod_sm_Zn.mono hmZn_le).aestronglyMeasurable
      hg_prod_bdd
  have h_rect : ∀ C : Fin n → Set E_Z, (∀ i, MeasurableSet (C i)) →
      ∫ ω in Z_vec ⁻¹' Set.univ.pi C, (∏ i : Fin n, g i ω) ∂P =
        ∫ ω in Z_vec ⁻¹' Set.univ.pi C, (∏ i : Fin n, f i ω) ∂P := by
    intro C hC_meas
    let t_i : Fin n → Set Ω := fun i ↦ (pZ ∘ S i) ⁻¹' C i
    have ht_i_meas_Z : ∀ i, MeasurableSet[mZ.comap (pZ ∘ S i)] (t_i i) := fun i ↦
      ⟨C i, hC_meas i, rfl⟩
    have ht_i_meas_S : ∀ i, MeasurableSet[mE.comap (S i)] (t_i i) := fun i ↦
      comap_comp_le hpZ (S i) (t_i i) (ht_i_meas_Z i)
    have h_pre_eq : Z_vec ⁻¹' (Set.univ.pi C) = ⋂ i : Fin n, t_i i := by
      ext ω; simp [Z_vec, t_i]
    let f_ind : Fin n → Ω → ℝ := fun i ω ↦ (t_i i).indicator (f i) ω
    let g_ind : Fin n → Ω → ℝ := fun i ω ↦ (t_i i).indicator (g i) ω
    have h_lhs_ind : (Z_vec ⁻¹' Set.univ.pi C).indicator (fun ω ↦ ∏ i : Fin n, g i ω) =
        ∏ i : Fin n, g_ind i := by
      ext ω
      by_cases hω : ω ∈ Z_vec ⁻¹' Set.univ.pi C
      · have hωi : ∀ i, ω ∈ t_i i := Set.mem_iInter.mp (h_pre_eq ▸ hω)
        rw [Set.indicator_of_mem hω, Finset.prod_apply]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hωi i) _).symm
      · have hnot : ∃ i, ω ∉ t_i i := by
          by_contra h_all
          push Not at h_all
          exact hω (h_pre_eq ▸ Set.mem_iInter.mpr h_all)
        rcases hnot with ⟨i₀, hi₀⟩
        simp only [Set.indicator_of_notMem hω, Finset.prod_apply]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    have h_rhs_ind : (Z_vec ⁻¹' Set.univ.pi C).indicator (fun ω ↦ ∏ i : Fin n, f i ω) =
        ∏ i : Fin n, f_ind i := by
      ext ω
      by_cases hω : ω ∈ Z_vec ⁻¹' Set.univ.pi C
      · have hωi : ∀ i, ω ∈ t_i i := Set.mem_iInter.mp (h_pre_eq ▸ hω)
        rw [Set.indicator_of_mem hω, Finset.prod_apply]
        exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hωi i) _).symm
      · have hnot : ∃ i, ω ∉ t_i i := by
          by_contra h_all
          push Not at h_all
          exact hω (h_pre_eq ▸ Set.mem_iInter.mpr h_all)
        rcases hnot with ⟨i₀, hi₀⟩
        simp only [Set.indicator_of_notMem hω, Finset.prod_apply]
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
    have hm_S_indep : iIndep (fun i ↦ mE.comap (S i)) P :=
      (iIndepFun_iff_iIndep (fun _ ↦ mE) S P).mp h_indep
    have hm_Z_le_S : ∀ i, mZ.comap (pZ ∘ S i) ≤ mE.comap (S i) := fun i ↦
      comap_comp_le hpZ (S i)
    have hf_ind_meas_S : ∀ i, Measurable[mE.comap (S i)] (f_ind i) := fun i ↦
      Measurable.indicator (m := mE.comap (S i))
        ((measurable_const.indicator (hU i)).comp (Measurable.of_comap_le le_rfl))
        (ht_i_meas_S i)
    have hg_ind_meas_S : ∀ i, Measurable[mE.comap (S i)] (g_ind i) := fun i ↦
      Measurable.indicator (m := mE.comap (S i))
        ((hg_sm i).measurable.mono (hm_Z_le_S i) le_rfl) (ht_i_meas_S i)
    have hf_ind_indep : iIndepFun f_ind P :=
      (iIndepFun_iff_iIndep _ f_ind P).mpr
        (iIndep_of_iIndep_of_le hm_S_indep fun i ↦ (hf_ind_meas_S i).comap_le)
    have hg_ind_indep : iIndepFun g_ind P :=
      (iIndepFun_iff_iIndep _ g_ind P).mpr
        (iIndep_of_iIndep_of_le hm_S_indep fun i ↦ (hg_ind_meas_S i).comap_le)
    have h_Pre_mΩ : MeasurableSet[mΩ] (Z_vec ⁻¹' Set.univ.pi C) :=
      hmZn_le _ ⟨Set.univ.pi C, MeasurableSet.univ_pi hC_meas, rfl⟩
    rw [← integral_indicator (mX := mΩ) h_Pre_mΩ,
      ← integral_indicator (mX := mΩ) h_Pre_mΩ, h_lhs_ind, h_rhs_ind]
    have hf_ind_aem : ∀ i, AEStronglyMeasurable[mΩ] (f_ind i) P := fun i ↦
      ((hf_ind_meas_S i).mono (hS_meas i).comap_le le_rfl).aestronglyMeasurable
    have hg_ind_aem : ∀ i, AEStronglyMeasurable[mΩ] (g_ind i) P := fun i ↦
      ((hg_ind_meas_S i).mono (hS_meas i).comap_le le_rfl).aestronglyMeasurable
    rw [hg_ind_indep.integral_prod_eq_prod_integral hg_ind_aem,
      hf_ind_indep.integral_prod_eq_prod_integral hf_ind_aem]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have ht_i_mΩ : MeasurableSet[mΩ] (t_i i) := (hS_meas i).comap_le _ (ht_i_meas_S i)
    rw [integral_indicator (mX := mΩ) ht_i_mΩ,
      integral_indicator (mX := mΩ) ht_i_mΩ]
    have hf_i_int : Integrable (f i) P :=
      Integrable.mono' (integrable_const (1 : ℝ)) (hf_meas i).aestronglyMeasurable
        (Eventually.of_forall (hf_bdd i))
    exact setIntegral_condExp (hmZn_le.trans' (hmZ_le i)) hf_i_int (ht_i_meas_Z i)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hmZn_le hf_prod_int
    (fun _ _ _ ↦ hg_prod_int.integrableOn) (fun t ht _ ↦ ?_)
    hg_prod_sm_Zn.aestronglyMeasurable).symm
  let C_pi : Set (Set (Fin n → E_Z)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set E_Z | MeasurableSet s}
  have h_gen_pi : MeasurableSpace.generateFrom C_pi =
      (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)) :=
    generateFrom_pi
  have h_pi_pi : IsPiSystem C_pi := isPiSystem_pi
  let Q_pi : Set (Set Ω) := Set.preimage Z_vec '' C_pi
  have h_gen_Q : mZn = MeasurableSpace.generateFrom Q_pi := by
    dsimp only [mZn]
    rw [← h_gen_pi, MeasurableSpace.comap_generateFrom]
  have h_pi_Q : IsPiSystem Q_pi := h_pi_pi.comap Z_vec
  refine MeasurableSpace.induction_on_inter (C := fun u _ ↦
      ∫ x in u, (∏ i : Fin n, g i x) ∂P = ∫ x in u, (∏ i : Fin n, f i x) ∂P)
    h_gen_Q h_pi_Q ?_ ?_ ?_ ?_ t ht
  · simp
  · rintro _ ⟨_, ⟨C, hC, rfl⟩, rfl⟩
    exact h_rect C fun i ↦ hC i (Set.mem_univ i)
  · intro u hu hu_eq
    have huΩ : MeasurableSet[mΩ] u := hmZn_le _ hu
    have h_univ : (Set.univ : Set Ω) = Z_vec ⁻¹' Set.univ.pi (fun _ : Fin n ↦ Set.univ) := by
      ext ω; simp
    have h_all := h_rect (fun _ : Fin n ↦ Set.univ) fun _ ↦ MeasurableSet.univ
    rw [← h_univ, setIntegral_univ, setIntegral_univ] at h_all
    linarith [integral_add_compl₀ (mX := mΩ) huΩ.nullMeasurableSet hg_prod_int,
      integral_add_compl₀ (mX := mΩ) huΩ.nullMeasurableSet hf_prod_int]
  · intro u hu_disj hu_meas hu_eq
    rw [integral_iUnion (mX := mΩ) (fun k ↦ hmZn_le _ (hu_meas k)) hu_disj
        hg_prod_int.integrableOn,
      integral_iUnion (mX := mΩ) (fun k ↦ hmZn_le _ (hu_meas k)) hu_disj
        hf_prod_int.integrableOn]
    exact tsum_congr hu_eq

/-- Forward direction of **Lemma 19 (`lem:lift`)** for independent observations (holds for all
`n : ℕ`): row-wise conditional independence `X_i ⊥ Y_i | Z_i` implies joint sample conditional
independence `X^n ⊥ Y^n | Z^n`. -/
theorem condIndep_implies_sample_condIndep
    {n : ℕ} {Ω E_X E_Y E_Z : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin n → Ω → E_X × E_Y × E_Z}
    (h_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    (h_row : ∀ i : Fin n,
      SubsigmaCondIndep (mZ.comap fun ω ↦ (S i ω).2.2)
        (mX.comap fun ω ↦ (S i ω).1) (mY.comap fun ω ↦ (S i ω).2.1) P) :
    SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω i ↦ (S i ω).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap fun ω i ↦ (S i ω).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap fun ω i ↦ (S i ω).2.1)
      P := by
  let X_vec : Ω → Fin n → E_X := fun ω i ↦ (S i ω).1
  let Y_vec : Ω → Fin n → E_Y := fun ω i ↦ (S i ω).2.1
  let Z_vec : Ω → Fin n → E_Z := fun ω i ↦ (S i ω).2.2
  have hX_vec : Measurable X_vec :=
    measurable_pi_iff.mpr fun i ↦ measurable_fst.comp (hS_meas i)
  have hY_vec : Measurable Y_vec :=
    measurable_pi_iff.mpr fun i ↦ (measurable_fst.comp measurable_snd).comp (hS_meas i)
  have hZ_vec : Measurable Z_vec :=
    measurable_pi_iff.mpr fun i ↦ (measurable_snd.comp measurable_snd).comp (hS_meas i)
  let CX : Set (Set (Fin n → E_X)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set E_X | MeasurableSet s}
  let CY : Set (Set (Fin n → E_Y)) :=
    Set.pi Set.univ '' Set.pi Set.univ fun _ : Fin n ↦ {s : Set E_Y | MeasurableSet s}
  let QX : Set (Set Ω) := Set.preimage X_vec '' CX
  let QY : Set (Set Ω) := Set.preimage Y_vec '' CY
  have hQX_eq : (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap X_vec =
      MeasurableSpace.generateFrom QX := by
    rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
  have hQY_eq : (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap Y_vec =
      MeasurableSpace.generateFrom QY := by
    rw [← generateFrom_pi, MeasurableSpace.comap_generateFrom]
  refine subsigmaCondIndep_of_piSystem hZ_vec.comap_le hX_vec.comap_le hY_vec.comap_le
    hQX_eq (isPiSystem_pi.comap X_vec) hQY_eq (isPiSystem_pi.comap Y_vec) ?_
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩ _ ⟨_, ⟨B, hB, rfl⟩, rfl⟩
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ hA i (Set.mem_univ i)
  have hB_meas : ∀ i, MeasurableSet (B i) := fun i ↦ hB i (Set.mem_univ i)
  let UA : Fin n → Set (E_X × E_Y × E_Z) := fun i ↦ Prod.fst ⁻¹' (A i)
  let UB : Fin n → Set (E_X × E_Y × E_Z) := fun i ↦ (fun v ↦ v.2.1) ⁻¹' (B i)
  let UAB : Fin n → Set (E_X × E_Y × E_Z) := fun i ↦ UA i ∩ UB i
  have hUA_meas : ∀ i, MeasurableSet (UA i) := fun i ↦ measurable_fst (hA_meas i)
  have hUB_meas : ∀ i, MeasurableSet (UB i) := fun i ↦
    (measurable_fst.comp measurable_snd) (hB_meas i)
  have hUAB_meas : ∀ i, MeasurableSet (UAB i) := fun i ↦ (hUA_meas i).inter (hUB_meas i)
  have hpZ_meas : Measurable (fun v : E_X × E_Y × E_Z ↦ v.2.2) :=
    measurable_snd.comp measurable_snd
  have h_ind_A : (X_vec ⁻¹' Set.univ.pi A).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∏ i : Fin n, (UA i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := by
    ext ω
    by_cases hω : ω ∈ X_vec ⁻¹' Set.univ.pi A
    · have hωi : ∀ i, S i ω ∈ UA i := fun i ↦ hω i (Set.mem_univ i)
      rw [Set.indicator_of_mem hω]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hωi i) _
    · have hnot : ∃ i, S i ω ∉ UA i := by
        by_contra h_all
        push Not at h_all
        exact hω fun i _ ↦ h_all i
      rcases hnot with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem hω]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have h_ind_B : (Y_vec ⁻¹' Set.univ.pi B).indicator (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∏ i : Fin n, (UB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := by
    ext ω
    by_cases hω : ω ∈ Y_vec ⁻¹' Set.univ.pi B
    · have hωi : ∀ i, S i ω ∈ UB i := fun i ↦ hω i (Set.mem_univ i)
      rw [Set.indicator_of_mem hω]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hωi i) _
    · have hnot : ∃ i, S i ω ∉ UB i := by
        by_contra h_all
        push Not at h_all
        exact hω fun i _ ↦ h_all i
      rcases hnot with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem hω]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have h_ind_AB : ((X_vec ⁻¹' Set.univ.pi A) ∩ (Y_vec ⁻¹' Set.univ.pi B)).indicator
        (fun _ ↦ (1 : ℝ)) =
      fun ω ↦ ∏ i : Fin n, (UAB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := by
    ext ω
    by_cases hω : ω ∈ (X_vec ⁻¹' Set.univ.pi A) ∩ (Y_vec ⁻¹' Set.univ.pi B)
    · have hωi : ∀ i, S i ω ∈ UAB i := fun i ↦ ⟨hω.1 i (Set.mem_univ i), hω.2 i (Set.mem_univ i)⟩
      rw [Set.indicator_of_mem hω]
      symm
      exact Finset.prod_eq_one fun i _ ↦ Set.indicator_of_mem (hωi i) _
    · have hnot : ∃ i, S i ω ∉ UAB i := by
        by_contra h_all
        push Not at h_all
        exact hω ⟨fun i _ ↦ (h_all i).1, fun i _ ↦ (h_all i).2⟩
      rcases hnot with ⟨i₀, hi₀⟩
      rw [Set.indicator_of_notMem hω]
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  rw [h_ind_AB, h_ind_A, h_ind_B]
  have h12 := condExp_fin_prod_indicator_eq h_indep hS_meas hpZ_meas hUAB_meas
  have h1 := condExp_fin_prod_indicator_eq h_indep hS_meas hpZ_meas hUA_meas
  have h2 := condExp_fin_prod_indicator_eq h_indep hS_meas hpZ_meas hUB_meas
  have h_row_eq : ∀ i : Fin n,
      P[fun ω ↦ (UAB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) |
          mZ.comap fun ω ↦ (S i ω).2.2] =ᵐ[P]
        P[fun ω ↦ (UA i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) |
            mZ.comap fun ω ↦ (S i ω).2.2] *
        P[fun ω ↦ (UB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) |
            mZ.comap fun ω ↦ (S i ω).2.2] := by
    intro i
    have ht1 : MeasurableSet[mX.comap fun ω ↦ (S i ω).1] ((fun ω ↦ (S i ω).1) ⁻¹' A i) :=
      ⟨A i, hA_meas i, rfl⟩
    have ht2 : MeasurableSet[mY.comap fun ω ↦ (S i ω).2.1] ((fun ω ↦ (S i ω).2.1) ⁻¹' B i) :=
      ⟨B i, hB_meas i, rfl⟩
    have h_ci := (h_row i) ht1 ht2
    have h_eqAB : (((fun ω ↦ (S i ω).1) ⁻¹' A i) ∩ ((fun ω ↦ (S i ω).2.1) ⁻¹' B i)).indicator
        (fun _ ↦ (1 : ℝ)) = fun ω ↦ (UAB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := rfl
    have h_eqA : ((fun ω ↦ (S i ω).1) ⁻¹' A i).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ (UA i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := rfl
    have h_eqB : ((fun ω ↦ (S i ω).2.1) ⁻¹' B i).indicator (fun _ ↦ (1 : ℝ)) =
        fun ω ↦ (UB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω) := rfl
    rwa [← h_eqAB, ← h_eqA, ← h_eqB]
  have h_all_rows := ae_all_iff.mpr h_row_eq
  filter_upwards [h12, h1, h2, h_all_rows] with ω hω12 hω1 hω2 hωr
  change P[fun ω' ↦ ∏ i : Fin n, (UAB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω') |
      MeasurableSpace.pi.comap Z_vec] ω =
    P[fun ω' ↦ ∏ i : Fin n, (UA i).indicator (fun _ ↦ (1 : ℝ)) (S i ω') |
      MeasurableSpace.pi.comap Z_vec] ω *
    P[fun ω' ↦ ∏ i : Fin n, (UB i).indicator (fun _ ↦ (1 : ℝ)) (S i ω') |
      MeasurableSpace.pi.comap Z_vec] ω
  rw [hω12, hω1, hω2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact hωr i

private lemma pi_comap_eq_sup_erase {n : ℕ} {Ω E : Type*} [mE : MeasurableSpace E]
    (Z : Fin n → Ω → E) (i : Fin n) :
    (MeasurableSpace.pi : MeasurableSpace (Fin n → E)).comap (fun ω j ↦ Z j ω) =
      mE.comap (Z i) ⊔
        (MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E)).comap
          (fun ω j ↦ Z j.1 ω) := by
  change (⨆ j : Fin n, mE.comap (fun f : Fin n → E ↦ f j)).comap (fun ω j ↦ Z j ω) =
    mE.comap (Z i) ⊔
      (⨆ j : {j : Fin n // j ≠ i},
        mE.comap (fun f : {j : Fin n // j ≠ i} → E ↦ f j)).comap (fun ω j ↦ Z j.1 ω)
  rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup]
  simp only [MeasurableSpace.comap_comp]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    by_cases hj : j = i
    · subst hj; exact le_sup_left
    · exact le_sup_of_le_right (le_iSup (fun k : {j : Fin n // j ≠ i} ↦ mE.comap (Z k.1)) ⟨j, hj⟩)
  · refine sup_le (le_iSup (fun j : Fin n ↦ mE.comap (Z j)) i) ?_
    exact iSup_le fun k ↦ le_iSup (fun j : Fin n ↦ mE.comap (Z j)) k.1

/-- Backward direction of **Lemma 19 (`lem:lift`)** for independent observations: sample-level
conditional independence `X^n ⊥ Y^n | Z^n` implies coordinatewise conditional independence
`X_i ⊥ Y_i | Z_i` for every `i : Fin n`. -/
theorem sample_condIndep_implies_coord
    {n : ℕ} {Ω E_X E_Y E_Z : Type*} [mΩ : MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin n → Ω → E_X × E_Y × E_Z}
    (h_indep : iIndepFun S P) (hS_meas : ∀ i, Measurable (S i))
    (h_samp : SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω i ↦ (S i ω).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap fun ω i ↦ (S i ω).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap fun ω i ↦ (S i ω).2.1)
      P)
    (i : Fin n) :
    SubsigmaCondIndep (mZ.comap fun ω ↦ (S i ω).2.2)
      (mX.comap fun ω ↦ (S i ω).1) (mY.comap fun ω ↦ (S i ω).2.1) P := by
  let X_i : Ω → E_X := fun ω ↦ (S i ω).1
  let Y_i : Ω → E_Y := fun ω ↦ (S i ω).2.1
  let Z_i : Ω → E_Z := fun ω ↦ (S i ω).2.2
  let Z_other : Ω → ({j : Fin n // j ≠ i} → E_Z) := fun ω j ↦ (S j.1 ω).2.2
  have hS_i : Measurable (S i) := hS_meas i
  have hX_i : Measurable X_i := measurable_fst.comp hS_i
  have hY_i : Measurable Y_i := (measurable_fst.comp measurable_snd).comp hS_i
  have hZ_i : Measurable Z_i := (measurable_snd.comp measurable_snd).comp hS_i
  have hZ_other : Measurable Z_other :=
    measurable_pi_iff.mpr fun j ↦ (measurable_snd.comp measurable_snd).comp (hS_meas j.1)
  have h_decomp_X : mX.comap X_i ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ (S j ω).1) :=
    comap_comp_le (measurable_pi_apply i) (fun ω j ↦ (S j ω).1)
  have h_decomp_Y : mY.comap Y_i ≤
      (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap (fun ω j ↦ (S j ω).2.1) :=
    comap_comp_le (measurable_pi_apply i) (fun ω j ↦ (S j ω).2.1)
  have h_samp_coord :
      SubsigmaCondIndep (mZ.comap Z_i ⊔ (MeasurableSpace.pi : MeasurableSpace
          ({j : Fin n // j ≠ i} → E_Z)).comap Z_other)
        (mX.comap X_i) (mY.comap Y_i) P := by
    rw [← pi_comap_eq_sup_erase (fun j ω ↦ (S j ω).2.2) i]
    exact (h_samp.mono_left h_decomp_X).mono_right h_decomp_Y
  have h_disj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) := by simp
  have h_ind_fin := h_indep.indepFun_finset ({i} : Finset (Fin n)) (Finset.univ.erase i)
    h_disj hS_meas
  have h_ind_SZ : IndepFun (S i) Z_other P := by
    have hL : Measurable fun f : ({j : Fin n // j ∈ ({i} : Finset (Fin n))} → E_X × E_Y × E_Z) ↦
        f ⟨i, Finset.mem_singleton_self i⟩ := measurable_pi_apply _
    have hR : Measurable fun (f : {j : Fin n // j ∈ Finset.univ.erase i} → E_X × E_Y × E_Z)
        (k : {j : Fin n // j ≠ i}) ↦
        (f ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩).2.2 :=
      measurable_pi_iff.mpr fun k ↦
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply _)
    exact h_ind_fin.comp hL hR
  have h_ci_SZ : SubsigmaCondIndep ⊥ ((mX.prod (mY.prod mZ)).comap (S i))
      ((MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_Z)).comap Z_other) P :=
    subsigmaCondIndep_of_indepFun hS_i hZ_other h_ind_SZ
  have hZ_i_le_S : mZ.comap Z_i ≤ (mX.prod (mY.prod mZ)).comap (S i) :=
    comap_comp_le (measurable_snd.comp measurable_snd) (S i)
  have hX_i_le_S : mX.comap X_i ≤ (mX.prod (mY.prod mZ)).comap (S i) :=
    comap_comp_le measurable_fst (S i)
  have h_wu := condIndep_weak_union_left (mΩ := mΩ) hS_i hZ_other
    (measurable_snd.comp measurable_snd) bot_le h_ci_SZ
  rw [bot_sup_eq] at h_wu
  have h_other_X :
      SubsigmaCondIndep (mZ.comap Z_i)
        ((MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_Z)).comap Z_other)
        (mX.comap X_i) P :=
    (h_wu.mono_left hX_i_le_S).symm
  have h_YX_Z :
      SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_Z)).comap Z_other ⊔
          mZ.comap Z_i)
        (mY.comap Y_i) (mX.comap X_i) P := by
    rw [sup_comm]
    exact h_samp_coord.symm
  have h_contr := SubsigmaCondIndep.sup_left (mΩ := mΩ) hZ_i.comap_le hZ_other.comap_le
    hY_i.comap_le hX_i.comap_le h_other_X h_YX_Z
  exact (h_contr.mono_left le_sup_right).symm

/-- Forward direction of **Lemma 19 (`lem:lift`)** for i.i.d. samples (holds for all `n : ℕ`):
if `ν ∈ CondIndepNullSet E_X E_Y E_Z`, then `X^n ⊥ Y^n | Z^n`. -/
theorem condIndepNull_implies_isIIDSample
    {n : ℕ} {Ω E_X E_Y E_Z : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (E_X × E_Y × E_Z)}
    {S : Fin n → Ω → E_X × E_Y × E_Z} (h_iid : IsIIDSample S ν P)
    (hν : ν ∈ CondIndepNullSet E_X E_Y E_Z) :
    SubsigmaCondIndep
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω i ↦ (S i ω).2.2)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap fun ω i ↦ (S i ω).1)
      ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap fun ω i ↦ (S i ω).2.1)
      P := by
  rw [mem_condIndepNullSet_iff] at hν
  refine condIndep_implies_sample_condIndep h_iid.iIndepFun h_iid.measurable fun i ↦ ?_
  have hmap := subsigmaCondIndep_comap_iff_map (P := P) (h_iid.measurable i)
    (pA := Prod.fst) (pB := fun v : E_X × E_Y × E_Z ↦ v.2.1)
    (pC := fun v : E_X × E_Y × E_Z ↦ v.2.2) measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)
  exact hmap.mpr (h_iid.map_eq i ▸ hν.2)

/-- **Lemma 19 (`lem:lift`)** for an i.i.d. sample of size `n ≥ 1` (`[NeZero n]`):
`X^n ⊥ Y^n | Z^n` holds under `P` if and only if the single-observation distribution `ν` lies in
`CondIndepNullSet E_X E_Y E_Z`. -/
theorem isIIDSample_condIndep_sample_iff
    {n : ℕ} [NeZero n] {Ω E_X E_Y E_Z : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (E_X × E_Y × E_Z)}
    [IsProbabilityMeasure ν] {S : Fin n → Ω → E_X × E_Y × E_Z} (h_iid : IsIIDSample S ν P) :
    SubsigmaCondIndep
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω i ↦ (S i ω).2.2)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap fun ω i ↦ (S i ω).1)
        ((MeasurableSpace.pi : MeasurableSpace (Fin n → E_Y)).comap fun ω i ↦ (S i ω).2.1)
        P ↔
      ν ∈ CondIndepNullSet E_X E_Y E_Z := by
  constructor
  · intro h_samp
    have h0 := sample_condIndep_implies_coord h_iid.iIndepFun h_iid.measurable h_samp 0
    have hmap := (subsigmaCondIndep_comap_iff_map (P := P) (h_iid.measurable 0)
      (pA := Prod.fst) (pB := fun v : E_X × E_Y × E_Z ↦ v.2.1)
      (pC := fun v : E_X × E_Y × E_Z ↦ v.2.2) measurable_fst
      (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd)).mp h0
    rw [h_iid.map_eq 0] at hmap
    rw [mem_condIndepNullSet_iff]
    exact ⟨inferInstance, hmap⟩
  · exact condIndepNull_implies_isIIDSample h_iid

/-- Forward direction of **Lemma 19 (`lem:lift`)** on product measures (`Measure.pi`, all
`n : ℕ`): `M ∈ CondIndepNullSet` implies `M^{\otimes n} ∈ SampleCondIndepNullSet`. -/
theorem pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet
    {n : ℕ} {E_X E_Y E_Z : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_Z]
    {M : Measure (E_X × E_Y × E_Z)} (hM : M ∈ CondIndepNullSet E_X E_Y E_Z) :
    Measure.pi (fun _ : Fin n ↦ M) ∈ SampleCondIndepNullSet n E_X E_Y E_Z := by
  have hM' := mem_condIndepNullSet_iff.mp hM
  have : IsProbabilityMeasure M := hM'.1
  rw [mem_sampleCondIndepNullSet_iff]
  exact ⟨inferInstance, condIndepNull_implies_isIIDSample (isIIDSample_eval_pi (n := n) M) hM⟩

/-- **Lemma 19 (`lem:lift`)** on `n`-fold product measures (`[NeZero n]`):
`M^{\otimes n} ∈ SampleCondIndepNullSet` iff `M ∈ CondIndepNullSet`. -/
theorem pi_mem_sampleCondIndepNullSet_iff
    {n : ℕ} [NeZero n] {E_X E_Y E_Z : Type*}
    [MeasurableSpace E_X] [MeasurableSpace E_Y] [MeasurableSpace E_Z]
    {M : Measure (E_X × E_Y × E_Z)} [IsProbabilityMeasure M] :
    Measure.pi (fun _ : Fin n ↦ M) ∈ SampleCondIndepNullSet n E_X E_Y E_Z ↔
      M ∈ CondIndepNullSet E_X E_Y E_Z := by
  constructor
  · intro h_samp
    rw [mem_sampleCondIndepNullSet_iff] at h_samp
    exact (isIIDSample_condIndep_sample_iff (isIIDSample_eval_pi (n := n) M)).mp h_samp.2
  · exact pi_mem_sampleCondIndepNullSet_of_mem_condIndepNullSet

end LiftingCI

section LiftingMean

private lemma sup_pi_comap_eq_sup_erase {n : ℕ} {Ω E_X E_Z : Type*}
    [mX : MeasurableSpace E_X] [mZ : MeasurableSpace E_Z]
    (X : Fin n → Ω → E_X) (Z : Fin n → Ω → E_Z) (i : Fin n) :
    (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ X j ω) ⊔
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω j ↦ Z j ω) =
      (MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_X × E_Z)).comap
          (fun ω j ↦ (X j.1 ω, Z j.1 ω)) ⊔
        (mX.comap (X i) ⊔ mZ.comap (Z i)) := by
  have h_eq1 : (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ X j ω) =
      ⨆ j : Fin n, mX.comap (X j) := by
    change (⨆ j : Fin n, mX.comap (fun f : Fin n → E_X ↦ f j)).comap _ = _
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  have h_eq2 : (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω j ↦ Z j ω) =
      ⨆ j : Fin n, mZ.comap (Z j) := by
    change (⨆ j : Fin n, mZ.comap (fun f : Fin n → E_Z ↦ f j)).comap _ = _
    rw [MeasurableSpace.comap_iSup]
    simp only [MeasurableSpace.comap_comp]
    rfl
  have h_eq3 : (MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_X × E_Z)).comap
      (fun ω j ↦ (X j.1 ω, Z j.1 ω)) =
      ⨆ k : {j : Fin n // j ≠ i}, (mX.comap (X k.1) ⊔ mZ.comap (Z k.1)) := by
    change (⨆ k : {j : Fin n // j ≠ i},
      (mX.prod mZ).comap (fun f : {j : Fin n // j ≠ i} → E_X × E_Z ↦ f k)).comap _ = _
    rw [MeasurableSpace.comap_iSup]
    refine iSup_congr fun k ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_prodMk (X k.1) (Z k.1)
  rw [h_eq1, h_eq2, h_eq3]
  refine le_antisymm ?_ ?_
  · refine sup_le (iSup_le fun j ↦ ?_) (iSup_le fun j ↦ ?_)
    · by_cases hj : j = i
      · subst hj; exact le_sup_of_le_right le_sup_left
      · exact le_sup_of_le_left
          (le_iSup_of_le (f := fun k : {j : Fin n // j ≠ i} ↦
            mX.comap (X k.1) ⊔ mZ.comap (Z k.1)) ⟨j, hj⟩ le_sup_left)
    · by_cases hj : j = i
      · subst hj; exact le_sup_of_le_right le_sup_right
      · exact le_sup_of_le_left
          (le_iSup_of_le (f := fun k : {j : Fin n // j ≠ i} ↦
            mX.comap (X k.1) ⊔ mZ.comap (Z k.1)) ⟨j, hj⟩ le_sup_right)
  · refine sup_le (iSup_le fun k ↦ sup_le ?_ ?_) (sup_le ?_ ?_)
    · exact le_sup_of_le_left (le_iSup (fun j : Fin n ↦ mX.comap (X j)) k.1)
    · exact le_sup_of_le_right (le_iSup (fun j : Fin n ↦ mZ.comap (Z j)) k.1)
    · exact le_sup_of_le_left (le_iSup (fun j : Fin n ↦ mX.comap (X j)) i)
    · exact le_sup_of_le_right (le_iSup (fun j : Fin n ↦ mZ.comap (Z j)) i)

/-- Sample-to-coordinate conditional expectation collapse (`eq:lifting-mean-collapse` in Lemma 20):
for independent rows `(X_j, Y_j, Z_j)`, conditioning `g(Y_i)` on `(X^n, Z^n)` agrees a.s. with
conditioning on `(X_i, Z_i)`, and conditioning on `Z^n` agrees a.s. with conditioning on `Z_i`. -/
theorem condExp_sample_eq_coord_of_iIndepFun
    {n : ℕ} {Ω E_X E_Y E_Z F : Type*} [mΩ : MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {S : Fin n → Ω → E_X × E_Y × E_Z} (h_indep : iIndepFun S P) (hS_meas : ∀ j, Measurable (S j))
    {g : E_Y → F} (hg_sm : StronglyMeasurable g)
    (i : Fin n) (hg_int : Integrable (fun ω ↦ g (S i ω).2.1) P) :
    P[fun ω ↦ g (S i ω).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ (S j ω).1) ⊔
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω j ↦ (S j ω).2.2)]
        =ᵐ[P]
      P[fun ω ↦ g (S i ω).2.1 |
        mX.comap (fun ω ↦ (S i ω).1) ⊔ mZ.comap fun ω ↦ (S i ω).2.2] ∧
    P[fun ω ↦ g (S i ω).2.1 |
        (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω j ↦ (S j ω).2.2]
        =ᵐ[P]
      P[fun ω ↦ g (S i ω).2.1 | mZ.comap fun ω ↦ (S i ω).2.2] := by
  let X_i : Ω → E_X := fun ω ↦ (S i ω).1
  let Y_i : Ω → E_Y := fun ω ↦ (S i ω).2.1
  let Z_i : Ω → E_Z := fun ω ↦ (S i ω).2.2
  let XZ_other : Ω → ({j : Fin n // j ≠ i} → E_X × E_Z) := fun ω j ↦ ((S j.1 ω).1, (S j.1 ω).2.2)
  let Z_other : Ω → ({j : Fin n // j ≠ i} → E_Z) := fun ω j ↦ (S j.1 ω).2.2
  have hS_i : Measurable (S i) := hS_meas i
  have hX_i : Measurable X_i := measurable_fst.comp hS_i
  have hY_i : Measurable Y_i := (measurable_fst.comp measurable_snd).comp hS_i
  have hZ_i : Measurable Z_i := (measurable_snd.comp measurable_snd).comp hS_i
  have hXZ_other : Measurable XZ_other := measurable_pi_iff.mpr fun j ↦
    (measurable_fst.comp (hS_meas j.1)).prodMk
      ((measurable_snd.comp measurable_snd).comp (hS_meas j.1))
  have hZ_other : Measurable Z_other := measurable_pi_iff.mpr fun j ↦
    (measurable_snd.comp measurable_snd).comp (hS_meas j.1)
  have h_disj : Disjoint ({i} : Finset (Fin n)) (Finset.univ.erase i) := by simp
  have h_ind_fin := h_indep.indepFun_finset ({i} : Finset (Fin n)) (Finset.univ.erase i)
    h_disj hS_meas
  have h_ind_SXZ : IndepFun (S i) XZ_other P := by
    have hL : Measurable fun f : ({j : Fin n // j ∈ ({i} : Finset (Fin n))} → E_X × E_Y × E_Z) ↦
        f ⟨i, Finset.mem_singleton_self i⟩ := measurable_pi_apply _
    have hR : Measurable fun (f : {j : Fin n // j ∈ Finset.univ.erase i} → E_X × E_Y × E_Z)
        (k : {j : Fin n // j ≠ i}) ↦
        ((f ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩).1,
          (f ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩).2.2) :=
      measurable_pi_iff.mpr fun k ↦
        (measurable_fst.comp (measurable_pi_apply _)).prodMk
          ((measurable_snd.comp measurable_snd).comp (measurable_pi_apply _))
    exact h_ind_fin.comp hL hR
  have h_ind_SZ : IndepFun (S i) Z_other P := by
    have hL : Measurable fun f : ({j : Fin n // j ∈ ({i} : Finset (Fin n))} → E_X × E_Y × E_Z) ↦
        f ⟨i, Finset.mem_singleton_self i⟩ := measurable_pi_apply _
    have hR : Measurable fun (f : {j : Fin n // j ∈ Finset.univ.erase i} → E_X × E_Y × E_Z)
        (k : {j : Fin n // j ≠ i}) ↦
        (f ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ k.1⟩⟩).2.2 :=
      measurable_pi_iff.mpr fun k ↦
        (measurable_snd.comp measurable_snd).comp (measurable_pi_apply _)
    exact h_ind_fin.comp hL hR
  have hY_i_le_S : mY.comap Y_i ≤ (mX.prod (mY.prod mZ)).comap (S i) :=
    comap_comp_le (measurable_fst.comp measurable_snd) (S i)
  have hZ_i_le_S : mZ.comap Z_i ≤ (mX.prod (mY.prod mZ)).comap (S i) :=
    comap_comp_le (measurable_snd.comp measurable_snd) (S i)
  have hg_sm_Y : StronglyMeasurable[mY.comap Y_i] (fun ω ↦ g (Y_i ω)) :=
    hg_sm.comp_measurable (Measurable.of_comap_le le_rfl)
  constructor
  · have h_ci := condIndep_weak_union_left (mΩ := mΩ) hS_i hXZ_other
      (f := fun v : E_X × E_Y × E_Z ↦ (v.1, v.2.2))
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) bot_le
      (subsigmaCondIndep_of_indepFun hS_i hXZ_other h_ind_SXZ)
    rw [bot_sup_eq] at h_ci
    have h_prod_eq : (inferInstance : MeasurableSpace (E_X × E_Z)).comap
        ((fun v : E_X × E_Y × E_Z ↦ (v.1, v.2.2)) ∘ S i) =
        mX.comap X_i ⊔ mZ.comap Z_i := MeasurableSpace.comap_prodMk X_i Z_i
    rw [h_prod_eq] at h_ci
    have h_ci' : SubsigmaCondIndep (mX.comap X_i ⊔ mZ.comap Z_i)
        ((MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_X × E_Z)).comap
          XZ_other)
        (mY.comap Y_i) P :=
      (h_ci.mono_left hY_i_le_S).symm
    rw [sup_pi_comap_eq_sup_erase (fun j ω ↦ (S j ω).1) (fun j ω ↦ (S j ω).2.2) i]
    exact condExp_eq_of_subsigmaCondIndep hg_int (sup_le hX_i.comap_le hZ_i.comap_le)
      hXZ_other.comap_le hY_i.comap_le h_ci' hg_sm_Y
  · have h_ci := condIndep_weak_union_left (mΩ := mΩ) hS_i hZ_other
      (measurable_snd.comp measurable_snd) bot_le
      (subsigmaCondIndep_of_indepFun hS_i hZ_other h_ind_SZ)
    rw [bot_sup_eq] at h_ci
    have h_ci' : SubsigmaCondIndep (mZ.comap Z_i)
        ((MeasurableSpace.pi : MeasurableSpace ({j : Fin n // j ≠ i} → E_Z)).comap Z_other)
        (mY.comap Y_i) P :=
      (h_ci.mono_left hY_i_le_S).symm
    rw [pi_comap_eq_sup_erase (fun j ω ↦ (S j ω).2.2) i, sup_comm]
    exact condExp_eq_of_subsigmaCondIndep hg_int hZ_i.comap_le hZ_other.comap_le hY_i.comap_le
      h_ci' hg_sm_Y

/-- Forward direction of **Lemma 20 (`lem:lifting-mean`)** for i.i.d. samples (holds for all
`n : ℕ`): single-observation conditional mean independence under `ν` implies sample-level
conditional mean independence across all `i : Fin n`. -/
theorem condExpMeanNull_implies_isIIDSample
    {n K : ℕ} {Ω E_X E_Y E_Z : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (E_X × E_Y × E_Z)}
    {S : Fin n → Ω → E_X × E_Y × E_Z} (h_iid : IsIIDSample S ν P)
    {evalY : E_Y → EuclideanSpace ℝ (Fin K)} (heval : Measurable evalY)
    (hν : ν ∈ CondExpMeanNullSet E_X E_Y E_Z K evalY) :
    ∀ i : Fin n,
      P[fun ω ↦ evalY (S i ω).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ (S j ω).1) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω j ↦ (S j ω).2.2)]
        =ᵐ[P]
      P[fun ω ↦ evalY (S i ω).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω j ↦ (S j ω).2.2] := by
  rw [mem_condExpMeanNullSet_iff] at hν
  intro i
  have hS_i := h_iid.measurable i
  have h_int_i : Integrable (fun ω ↦ evalY (S i ω).2.1) P :=
    (integrable_map_measure (heval.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
      hS_i.aemeasurable).mp (h_iid.map_eq i ▸ hν.2.1)
  obtain ⟨h_coll1, h_coll2⟩ := condExp_sample_eq_coord_of_iIndepFun h_iid.iIndepFun
    h_iid.measurable heval.stronglyMeasurable i h_int_i
  have h_map_ce :
      P[fun ω ↦ evalY (S i ω).2.1 |
          mX.comap (fun ω ↦ (S i ω).1) ⊔ mZ.comap fun ω ↦ (S i ω).2.2] =ᵐ[P]
        P[fun ω ↦ evalY (S i ω).2.1 | mZ.comap fun ω ↦ (S i ω).2.2] := by
    have hiff := condExp_comap_eq_iff_map hS_i (pA := Prod.fst)
      (pB := fun v : E_X × E_Y × E_Z ↦ evalY v.2.1)
      (pC := fun v : E_X × E_Y × E_Z ↦ v.2.2) measurable_fst
      (heval.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) h_int_i
    exact hiff.mpr (h_iid.map_eq i ▸ hν.2.2)
  exact h_coll1.trans (h_map_ce.trans h_coll2.symm)

/-- **Lemma 20 (`lem:lifting-mean`)** for an i.i.d. sample of size `n ≥ 1` (`[NeZero n]`):
`∀ i : Fin n, 𝔼[evalY(Y_i) | X^n, Z^n] = 𝔼[evalY(Y_i) | Z^n]` a.s. iff
`ν ∈ CondExpMeanNullSet E_X E_Y E_Z K evalY` (provided `𝔼_ν ‖evalY(Y)‖ < ∞`). -/
theorem isIIDSample_condExpMean_sample_iff
    {n K : ℕ} [NeZero n] {Ω E_X E_Y E_Z : Type*} [MeasurableSpace Ω]
    [mX : MeasurableSpace E_X] [mY : MeasurableSpace E_Y] [mZ : MeasurableSpace E_Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure (E_X × E_Y × E_Z)}
    [IsProbabilityMeasure ν] {S : Fin n → Ω → E_X × E_Y × E_Z} (h_iid : IsIIDSample S ν P)
    {evalY : E_Y → EuclideanSpace ℝ (Fin K)} (heval : Measurable evalY)
    (hν_int : Integrable (fun v : E_X × E_Y × E_Z ↦ evalY v.2.1) ν) :
    (∀ i : Fin n,
      P[fun ω ↦ evalY (S i ω).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_X)).comap (fun ω j ↦ (S j ω).1) ⊔
            (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap (fun ω j ↦ (S j ω).2.2)]
        =ᵐ[P]
      P[fun ω ↦ evalY (S i ω).2.1 |
          (MeasurableSpace.pi : MeasurableSpace (Fin n → E_Z)).comap fun ω j ↦ (S j ω).2.2]) ↔
      ν ∈ CondExpMeanNullSet E_X E_Y E_Z K evalY := by
  constructor
  · intro h_all
    have h0 := h_all 0
    have hS_0 := h_iid.measurable 0
    have h_int_0 : Integrable (fun ω ↦ evalY (S 0 ω).2.1) P :=
      (integrable_map_measure (heval.comp (measurable_fst.comp measurable_snd)).aestronglyMeasurable
        hS_0.aemeasurable).mp (h_iid.map_eq 0 ▸ hν_int)
    obtain ⟨h_coll1, h_coll2⟩ := condExp_sample_eq_coord_of_iIndepFun h_iid.iIndepFun
      h_iid.measurable heval.stronglyMeasurable 0 h_int_0
    have h_coord : P[fun ω ↦ evalY (S 0 ω).2.1 |
        mX.comap (fun ω ↦ (S 0 ω).1) ⊔ mZ.comap fun ω ↦ (S 0 ω).2.2] =ᵐ[P]
      P[fun ω ↦ evalY (S 0 ω).2.1 | mZ.comap fun ω ↦ (S 0 ω).2.2] :=
      h_coll1.symm.trans (h0.trans h_coll2)
    have hmap := (condExp_comap_eq_iff_map hS_0 (pA := Prod.fst)
      (pB := fun v : E_X × E_Y × E_Z ↦ evalY v.2.1)
      (pC := fun v : E_X × E_Y × E_Z ↦ v.2.2) measurable_fst
      (heval.comp (measurable_fst.comp measurable_snd))
      (measurable_snd.comp measurable_snd) h_int_0).mp h_coord
    rw [h_iid.map_eq 0] at hmap
    rw [mem_condExpMeanNullSet_iff]
    exact ⟨inferInstance, hν_int, hmap⟩
  · exact condExpMeanNull_implies_isIIDSample h_iid heval

/-- Forward direction of **Lemma 20 (`lem:lifting-mean`)** on `n`-fold product measures
(`Measure.pi`, all `n : ℕ`): `M ∈ CondExpMeanNullSet ... id` implies
`M^{\otimes n} ∈ CondExpMeanSampleNullSet`. -/
theorem pi_mem_condExpMeanSampleNullSet_of_mem_condExpMeanNullSet
    {n K : ℕ} {E_X E_Z : Type*} [MeasurableSpace E_X] [MeasurableSpace E_Z]
    {M : Measure (E_X × EuclideanSpace ℝ (Fin K) × E_Z)}
    (hM : M ∈ CondExpMeanNullSet E_X (EuclideanSpace ℝ (Fin K)) E_Z K id) :
    Measure.pi (fun _ : Fin n ↦ M) ∈
      CondExpMeanSampleNullSet n E_X (EuclideanSpace ℝ (Fin K)) E_Z := by
  have hM' := mem_condExpMeanNullSet_iff.mp hM
  have : IsProbabilityMeasure M := hM'.1
  have h_iid := isIIDSample_eval_pi (n := n) M
  rw [mem_condExpMeanSampleNullSet_iff]
  refine ⟨inferInstance, fun i ↦ ?_, condExpMeanNull_implies_isIIDSample h_iid measurable_id hM⟩
  have h_int_M : Integrable (fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1)
      (Measure.map (fun s : Fin n → E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ s i)
        (Measure.pi fun _ ↦ M)) := by
    rw [h_iid.map_eq i]
    exact hM'.2.1
  exact (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
    (h_iid.measurable i).aemeasurable).mp h_int_M

/-- **Lemma 20 (`lem:lifting-mean`)** on `n`-fold product measures (`[NeZero n]`):
`M^{\otimes n} ∈ CondExpMeanSampleNullSet` iff `M ∈ CondExpMeanNullSet ... id` (provided
`𝔼_M ‖Y‖ < ∞`). -/
theorem pi_mem_condExpMeanSampleNullSet_iff
    {n K : ℕ} [NeZero n] {E_X E_Z : Type*} [MeasurableSpace E_X] [MeasurableSpace E_Z]
    {M : Measure (E_X × EuclideanSpace ℝ (Fin K) × E_Z)} [IsProbabilityMeasure M]
    (hM_int : Integrable (fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1) M) :
    Measure.pi (fun _ : Fin n ↦ M) ∈
        CondExpMeanSampleNullSet n E_X (EuclideanSpace ℝ (Fin K)) E_Z ↔
      M ∈ CondExpMeanNullSet E_X (EuclideanSpace ℝ (Fin K)) E_Z K id := by
  constructor
  · intro h_samp
    rw [mem_condExpMeanSampleNullSet_iff] at h_samp
    exact (isIIDSample_condExpMean_sample_iff (isIIDSample_eval_pi (n := n) M) measurable_id
      hM_int).mp h_samp.2.2
  · exact pi_mem_condExpMeanSampleNullSet_of_mem_condExpMeanNullSet

end LiftingMean

section CategoricalEquivalence

/-- **Remark 16 (`remark:equivalence_ci_mean_cat_Y`, single observation)**: for a finite
categorical variable `Y` taking values in `Fin (K + 1)`, conditional independence under `M` is
equivalent to conditional mean independence of its reduced indicator vector `catIndicatorVec K`. -/
theorem mem_condIndepNullSet_fin_iff_condExpMeanNullSet
    {K : ℕ} {E_X E_Z : Type*} [mX : MeasurableSpace E_X] [mZ : MeasurableSpace E_Z]
    {M : Measure (E_X × Fin (K + 1) × E_Z)} :
    M ∈ CondIndepNullSet E_X (Fin (K + 1)) E_Z ↔
      M ∈ CondExpMeanNullSet E_X (Fin (K + 1)) E_Z K (catIndicatorVec K) := by
  rw [mem_condIndepNullSet_iff, mem_condExpMeanNullSet_iff]
  refine and_congr_right fun hM_prob ↦ ?_
  have hY : Measurable (fun v : E_X × Fin (K + 1) × E_Z ↦ v.2.1) :=
    measurable_fst.comp measurable_snd
  have h_int : Integrable (fun v : E_X × Fin (K + 1) × E_Z ↦ catIndicatorVec K v.2.1) M :=
    integrable_catIndicatorVec_comp K hY
  rw [and_iff_right h_int]
  exact subsigmaCondIndep_comap_fin_iff_condExp_catIndicatorVec (μ := M) hY
    (measurable_snd.comp measurable_snd).comap_le measurable_fst.comap_le

private lemma map_catEmbed_mem_condExpMeanNullSet_iff
    {K : ℕ} {E_X E_Z : Type*} [MeasurableSpace E_X] [MeasurableSpace E_Z]
    {M : Measure (E_X × Fin (K + 1) × E_Z)} [IsProbabilityMeasure M] :
    M.map (fun v : E_X × Fin (K + 1) × E_Z ↦ (v.1, catIndicatorVec K v.2.1, v.2.2)) ∈
        CondExpMeanNullSet E_X (EuclideanSpace ℝ (Fin K)) E_Z K id ↔
      M ∈ CondExpMeanNullSet E_X (Fin (K + 1)) E_Z K (catIndicatorVec K) := by
  let φ : E_X × Fin (K + 1) × E_Z → E_X × EuclideanSpace ℝ (Fin K) × E_Z :=
    fun v ↦ (v.1, catIndicatorVec K v.2.1, v.2.2)
  have hφ : Measurable φ :=
    measurable_fst.prodMk (((measurable_catIndicatorVec K).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have h_int_M : Integrable (fun v : E_X × Fin (K + 1) × E_Z ↦ catIndicatorVec K v.2.1) M :=
    integrable_catIndicatorVec_comp K (measurable_fst.comp measurable_snd)
  have h_int_map : Integrable (fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1) (M.map φ) :=
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      hφ.aemeasurable).mpr h_int_M
  have h_prob_map : IsProbabilityMeasure (M.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  rw [mem_condExpMeanNullSet_iff, mem_condExpMeanNullSet_iff]
  change (IsProbabilityMeasure (M.map φ) ∧
      Integrable (fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1) (M.map φ) ∧ _) ↔
    (IsProbabilityMeasure M ∧
      Integrable (fun v : E_X × Fin (K + 1) × E_Z ↦ catIndicatorVec K v.2.1) M ∧ _)
  rw [and_iff_right h_prob_map, and_iff_right h_int_map,
    and_iff_right (inferInstance : IsProbabilityMeasure M), and_iff_right h_int_M]
  exact (condExp_comap_eq_iff_map hφ (pA := Prod.fst)
    (pB := fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1)
    (pC := fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.2)
    measurable_fst (measurable_fst.comp measurable_snd)
    (measurable_snd.comp measurable_snd) h_int_M).symm

/-- **Remark 16 (`remark:equivalence_ci_mean_cat_Y`, product measures)**: for `[NeZero n]` and a
categorical outcome `Y : Fin (K + 1)`, the product CI null class coincides with the embedded
product conditional mean null class. -/
theorem pi_mem_sampleCondIndepNullSet_fin_iff_mean
    {n K : ℕ} [NeZero n] {E_X E_Z : Type*} [MeasurableSpace E_X] [MeasurableSpace E_Z]
    {M : Measure (E_X × Fin (K + 1) × E_Z)} [IsProbabilityMeasure M] :
    Measure.pi (fun _ : Fin n ↦ M) ∈ SampleCondIndepNullSet n E_X (Fin (K + 1)) E_Z ↔
      Measure.pi (fun _ : Fin n ↦
          M.map fun v : E_X × Fin (K + 1) × E_Z ↦ (v.1, catIndicatorVec K v.2.1, v.2.2)) ∈
        CondExpMeanSampleNullSet n E_X (EuclideanSpace ℝ (Fin K)) E_Z := by
  let φ : E_X × Fin (K + 1) × E_Z → E_X × EuclideanSpace ℝ (Fin K) × E_Z :=
    fun v ↦ (v.1, catIndicatorVec K v.2.1, v.2.2)
  have hφ : Measurable φ :=
    measurable_fst.prodMk (((measurable_catIndicatorVec K).comp
      (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd))
  have h_int_M : Integrable (fun v : E_X × Fin (K + 1) × E_Z ↦ catIndicatorVec K v.2.1) M :=
    integrable_catIndicatorVec_comp K (measurable_fst.comp measurable_snd)
  have h_int_map : Integrable (fun v : E_X × EuclideanSpace ℝ (Fin K) × E_Z ↦ v.2.1) (M.map φ) :=
    (integrable_map_measure (measurable_fst.comp measurable_snd).aestronglyMeasurable
      hφ.aemeasurable).mpr h_int_M
  have : IsProbabilityMeasure (M.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  rw [pi_mem_sampleCondIndepNullSet_iff, pi_mem_condExpMeanSampleNullSet_iff h_int_map,
    mem_condIndepNullSet_fin_iff_condExpMeanNullSet, map_catEmbed_mem_condExpMeanNullSet_iff]

end CategoricalEquivalence

end Papers.arxiv_2609_00946
