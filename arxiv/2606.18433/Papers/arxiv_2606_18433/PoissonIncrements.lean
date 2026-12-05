module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Elhachemy, "On a class of
   Reflected Mean-Field Stochastic Differential Equations with jumps", arXiv:2606.18433v1,
   https://arxiv.org/abs/2606.18433v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_18433.Defs

import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Metrizable.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Martingale.Basic

/-!
# Compensated Poisson Increment Calculus (`arXiv:2606.18433`)

Develops null-completeness measurability transfer and elementary compensated Poisson increment
calculus (`L²` membership, orthogonal/overlapping interval covariance, adaptedness, and the
martingale property for `simplePoissonGain`) against a Poisson random measure `N` with intensity
`nnvolume.prod lam`.

## Main declarations

* `Papers.«arxiv-2606.18433».stronglyMeasurable_of_ae_eq_of_null_le`: transfers strong
  measurability across `P`-a.e. equality into a null-complete sub-$\sigma$-algebra.
* `Papers.«arxiv-2606.18433».memLp_simplePoissonGain`: `MemLp (simplePoissonGain N lam terms t) 2 P`
  for valid elementary predictable lists.
* `Papers.«arxiv-2606.18433».integral_simplePoissonGain_singleton_mul`: exact pairwise `L²`
  covariance identity for two elementary compensated Poisson terms.
* `Papers.«arxiv-2606.18433».stronglyAdapted_simplePoissonGain`,
  `martingale_simplePoissonGain`: adaptedness and martingale property of `simplePoissonGain`.

## Source correspondence

* `MF_SDEJ_280626.tex`: Section 2 (`\label{sec2}`), compensated
  Poisson martingale measure $\tilde{N}(dr, de) = N(dr, de) - dr\,\lambda(de)$.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2606_18433

/-! ### 1. Null-Completeness Measurability Transfer -/

section NullCompleteness

/-- An ambient-measurable function `P`-a.e. equal to an `mℱ`-strongly measurable function is
`mℱ`-strongly measurable when `mℱ` contains all `P`-null sets. -/
lemma stronglyMeasurable_of_ae_eq_of_null_le {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {mℱ : MeasurableSpace Ω} [TopologicalSpace E] [PseudoMetrizableSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] (hm : mℱ ≤ mΩ)
    (hnull : ∀ s : Set Ω, MeasurableSet[mΩ] s → P s = 0 → MeasurableSet[mℱ] s)
    {f g : Ω → E} (hf : Measurable[mΩ] f) (hg : StronglyMeasurable[mℱ] g) (hfg : f =ᵐ[P] g) :
    StronglyMeasurable[mℱ] f := by
  classical
  have hf_meas : Measurable[mℱ] f := by
    intro u hu
    change MeasurableSet[mℱ] {ω | f ω ∈ u}
    let diff1 := {ω | f ω ∈ u} \ {ω | g ω ∈ u}
    let diff2 := {ω | g ω ∈ u} \ {ω | f ω ∈ u}
    have hdiff1_sub : diff1 ⊆ {ω | f ω ≠ g ω} := fun ω hω heq ↦ hω.2 (by simpa [heq] using hω.1)
    have hdiff2_sub : diff2 ⊆ {ω | f ω ≠ g ω} := fun ω hω heq ↦ hω.2 (by simpa [heq] using hω.1)
    have hgu_mℱ : MeasurableSet[mℱ] {ω | g ω ∈ u} := hg.measurable hu
    have hfu_mΩ : MeasurableSet[mΩ] {ω | f ω ∈ u} := hf hu
    have hgu_mΩ : MeasurableSet[mΩ] {ω | g ω ∈ u} := hm _ hgu_mℱ
    have hd1 : MeasurableSet[mℱ] diff1 :=
      hnull diff1 (hfu_mΩ.diff hgu_mΩ) (measure_mono_null hdiff1_sub hfg)
    have hd2 : MeasurableSet[mℱ] diff2 :=
      hnull diff2 (hgu_mΩ.diff hfu_mΩ) (measure_mono_null hdiff2_sub hfg)
    have heq : {ω | f ω ∈ u} = ({ω | g ω ∈ u} ∪ diff1) \ diff2 := by
      ext ω
      simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, diff1, diff2]
      tauto
    rw [heq]
    exact (hgu_mℱ.union hd1).diff hd2
  exact hf_meas.stronglyMeasurable

end NullCompleteness

/-! ### 2. Elementary Compensated Poisson Increments and Martingale Property -/

section ElementaryIncrements

private def poissonCompCount {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (a b : ℝ≥0) (B : Set (NonZeroEuclidean k)) (ω : Ω) : ℝ :=
  (N ω (Set.Ioc a b ×ˢ B)).toReal - ((b : ℝ) - (a : ℝ)) * (lam B).toReal

private lemma poissonCompCount_self {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    (a : ℝ≥0) (B : Set (NonZeroEuclidean k)) :
    poissonCompCount N lam a a B = 0 := by
  ext ω
  simp [poissonCompCount]

private lemma prod_Ioc_measure {k : ℕ} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    {a b : ℝ≥0} (hab : a ≤ b) {B : Set (NonZeroEuclidean k)} (hlam : lam B < ⊤) :
    (nnvolume.prod lam) (Set.Ioc a b ×ˢ B) < ⊤ ∧
      ((nnvolume.prod lam) (Set.Ioc a b ×ˢ B)).toNNReal = (b - a) * (lam B).toNNReal ∧
      (((nnvolume.prod lam) (Set.Ioc a b ×ˢ B)).toNNReal : ℝ) =
        ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
  have hprod : (nnvolume.prod lam) (Set.Ioc a b ×ˢ B) = ((b - a : ℝ≥0) : ℝ≥0∞) * lam B := by
    rw [Measure.prod_prod, nnvolume_Ioc]
  have hfin : (nnvolume.prod lam) (Set.Ioc a b ×ˢ B) < ⊤ := by
    rw [hprod]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hlam
  have hnn : ((nnvolume.prod lam) (Set.Ioc a b ×ˢ B)).toNNReal = (b - a) * (lam B).toNNReal := by
    rw [hprod, ENNReal.toNNReal_mul, ENNReal.toNNReal_coe]
  have hreal : (((nnvolume.prod lam) (Set.Ioc a b ×ˢ B)).toNNReal : ℝ) =
      ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
    rw [hnn, NNReal.coe_mul, NNReal.coe_sub hab]
    rfl
  exact ⟨hfin, hnn, hreal⟩

private lemma measurable_poissonCompCount {k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (hN : Measurable N)
    (lam : Measure (NonZeroEuclidean k)) {a b : ℝ≥0} {B : Set (NonZeroEuclidean k)}
    (hB : MeasurableSet B) :
    Measurable (poissonCompCount N lam a b B) := by
  unfold poissonCompCount
  exact ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hN).ennreal_toReal.sub
    measurable_const

private lemma measurable_restrict_Ioi_poissonCompCount {k : ℕ} {Ω : Type*}
    (N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)) (lam : Measure (NonZeroEuclidean k))
    {s a b : ℝ≥0} (hsa : s ≤ a) {B : Set (NonZeroEuclidean k)} (hB : MeasurableSet B) :
    Measurable[MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance]
      (poissonCompCount N lam a b B) := by
  have hsub : Set.Ioc a b ×ˢ B ⊆ Set.Ioi s ×ˢ Set.univ := by
    rintro ⟨r, e⟩ ⟨⟨har, _⟩, _⟩
    exact ⟨lt_of_le_of_lt hsa har, Set.mem_univ _⟩
  have heq : poissonCompCount N lam a b B =
      fun ω ↦ (((N ω).restrict (Set.Ioi s ×ˢ Set.univ)) (Set.Ioc a b ×ˢ B)).toReal -
        ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
    ext ω
    simp [poissonCompCount, Measure.restrict_apply (measurableSet_Ioc.prod hB),
      Set.inter_eq_left.mpr hsub]
  rw [heq]
  have hmeas_base : Measurable[MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance]
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) := comap_measurable _
  exact ((Measure.measurable_coe (measurableSet_Ioc.prod hB)).comp hmeas_base).ennreal_toReal.sub
    measurable_const

private lemma hasLaw_poissonCompCount {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    {lam : Measure (NonZeroEuclidean k)} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    {a b : ℝ≥0} (hab : a ≤ b) {B : Set (NonZeroEuclidean k)}
    (hB : MeasurableSet B) (hlam : lam B < ⊤) :
    let r : ℝ≥0 := ((b - a) * (lam B).toNNReal)
    (fun ω ↦ (N ω (Set.Ioc a b ×ˢ B)).toReal) =ᵐ[P]
        (fun ω ↦ (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ)) ∧
      HasLaw (fun ω ↦ (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ)) Po(ℝ, r) P ∧
      MemLp (poissonCompCount N lam a b B) 2 P ∧
      ∫ ω, poissonCompCount N lam a b B ω ∂P = 0 ∧
      ∫ ω, (poissonCompCount N lam a b B ω) ^ 2 ∂P = ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
  have := hN.isProbabilityMeasure
  have hΛ := prod_Ioc_measure lam hab hlam
  have hA : MeasurableSet (Set.Ioc a b ×ˢ B) := measurableSet_Ioc.prod hB
  have hfloor_law := hN.hasLaw_natFloor hA hΛ.1
  rw [hΛ.2.1] at hfloor_law
  have hae_nat : ∀ᵐ ω ∂P,
      (N ω (Set.Ioc a b ×ˢ B)).toReal = (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ) := by
    filter_upwards [hN.ae_natCast_natFloor_eq hA hΛ.1] with ω hω
    rw [← hω]; simp
  have hnat_law : HasLaw (Nat.cast : ℕ → ℝ) Po(ℝ, (b - a) * (lam B).toNNReal)
      (poissonMeasure ((b - a) * (lam B).toNNReal)) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hcast_law : HasLaw (fun ω ↦ (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ))
      Po(ℝ, (b - a) * (lam B).toNNReal) P :=
    hnat_law.comp hfloor_law
  have hint2_nat : Integrable (fun n : ℕ ↦ ((n : ℝ) ^ 2))
      (poissonMeasure ((b - a) * (lam B).toNNReal)) := by
    simpa [Real.rpow_two] using
      integrable_natCast_rpow_poissonMeasure ((b - a) * (lam B).toNNReal) zero_le_two
  have hmemLp_cast : MemLp (fun ω ↦ (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ)) 2 P :=
    (memLp_two_iff_integrable_sq hcast_law.aemeasurable.aestronglyMeasurable).mpr
      (hfloor_law.integrable_comp (f := fun n : ℕ ↦ (n : ℝ) ^ 2) hint2_nat)
  have hmemLp_N : MemLp (fun ω ↦ (N ω (Set.Ioc a b ×ˢ B)).toReal) 2 P :=
    hmemLp_cast.ae_eq (Filter.EventuallyEq.symm hae_nat)
  have hmemLp_comp : MemLp (poissonCompCount N lam a b B) 2 P := by
    have heq : poissonCompCount N lam a b B =
        (fun ω ↦ (N ω (Set.Ioc a b ×ˢ B)).toReal) - fun _ ↦ ((b : ℝ) - (a : ℝ)) * (lam B).toReal :=
      rfl
    rw [heq]
    exact hmemLp_N.sub (memLp_const (((b : ℝ) - (a : ℝ)) * (lam B).toReal))
  have hint_N : ∫ ω, (N ω (Set.Ioc a b ×ˢ B)).toReal ∂P =
      ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
    rw [integral_congr_ae hae_nat, integral_of_hasLaw_map_cast_poissonMeasure hcast_law,
      NNReal.coe_mul, NNReal.coe_sub hab]
    rfl
  have hint_comp : ∫ ω, poissonCompCount N lam a b B ω ∂P = 0 := by
    unfold poissonCompCount
    rw [integral_sub (hmemLp_N.integrable one_le_two) (integrable_const _), hint_N, integral_const]
    simp
  have hvar_comp : ∫ ω, (poissonCompCount N lam a b B ω) ^ 2 ∂P =
      ((b : ℝ) - (a : ℝ)) * (lam B).toReal := by
    have hvar := variance_of_hasLaw_map_cast_poissonMeasure hcast_law
    have hvar_eq : variance (fun ω ↦ (⌊(N ω (Set.Ioc a b ×ˢ B)).toNNReal⌋₊ : ℝ)) P =
        ∫ ω, (poissonCompCount N lam a b B ω) ^ 2 ∂P := by
      rw [variance_eq_integral hcast_law.aemeasurable,
        integral_of_hasLaw_map_cast_poissonMeasure hcast_law]
      refine integral_congr_ae ?_
      filter_upwards [hae_nat] with ω hω
      rw [poissonCompCount, hω, NNReal.coe_mul, NNReal.coe_sub hab]
      rfl
    rw [← hvar_eq, hvar, NNReal.coe_mul, NNReal.coe_sub hab]
    rfl
  exact ⟨hae_nat, hcast_law, hmemLp_comp, hint_comp, hvar_comp⟩

private lemma indepFun_of_indep_measurable {Ω β γ : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [MeasurableSpace β] [MeasurableSpace γ]
    (hind : Indep m₁ m₂ P) {f : Ω → β} {g : Ω → γ}
    (hf : Measurable[m₁] f) (hg : Measurable[m₂] g) : f ⟂ᵢ[P] g :=
  (IndepFun_iff_Indep f g P).mpr
    (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind hg.comap_le) hf.comap_le)

private lemma memLp_two_mul_of_indepFun {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hfg : f ⟂ᵢ[P] g) (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    MemLp (fun ω ↦ f ω * g ω) 2 P := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)).mpr ?_
  have hsq_ind : (fun ω ↦ f ω ^ 2) ⟂ᵢ[P] (fun ω ↦ g ω ^ 2) :=
    hfg.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  have hint_sq : Integrable (fun ω ↦ f ω ^ 2 * g ω ^ 2) P :=
    hsq_ind.integrable_mul ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf)
      ((memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mp hg)
  simpa [mul_pow] using hint_sq

private lemma poissonCompCount_split_time {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    {a c b : ℝ≥0} (hac : a ≤ c) (hcb : c ≤ b)
    {B : Set (NonZeroEuclidean k)} (hB : MeasurableSet B) (hlam : lam B < ⊤) :
    poissonCompCount N lam a b B =ᵐ[P]
      fun ω ↦ poissonCompCount N lam a c B ω + poissonCompCount N lam c b B ω := by
  have hΛ := prod_Ioc_measure lam (hac.trans hcb) hlam
  filter_upwards [hN.ae_lt_top (measurableSet_Ioc.prod hB) hΛ.1] with ω hω
  have hset : Set.Ioc a b ×ˢ B = (Set.Ioc a c ×ˢ B) ∪ (Set.Ioc c b ×ˢ B) := by
    rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc hac hcb]
  have hdisj : Disjoint (Set.Ioc a c ×ˢ B) (Set.Ioc c b ×ˢ B) := by
    rw [Set.disjoint_left]; rintro ⟨r, _⟩ ⟨⟨_, hrc⟩, _⟩ ⟨⟨hcr, _⟩, _⟩
    exact absurd (hcr.trans_le hrc) (lt_irrefl _)
  have hne1 : N ω (Set.Ioc a c ×ˢ B) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (hset ▸ Set.subset_union_left)) hω)
  have hne2 : N ω (Set.Ioc c b ×ˢ B) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (hset ▸ Set.subset_union_right)) hω)
  have hadd : (N ω (Set.Ioc a b ×ˢ B)).toReal =
      (N ω (Set.Ioc a c ×ˢ B)).toReal + (N ω (Set.Ioc c b ×ˢ B)).toReal := by
    rw [hset, measure_union hdisj (measurableSet_Ioc.prod hB), ENNReal.toReal_add hne1 hne2]
  simp only [poissonCompCount, hadd]; ring

private lemma poissonCompCount_split_set {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)}
    (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    {a b : ℝ≥0} (hab : a ≤ b) {B₁ B₂ : Set (NonZeroEuclidean k)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂) (hlam₁ : lam B₁ < ⊤) :
    poissonCompCount N lam a b B₁ =ᵐ[P]
      fun ω ↦ poissonCompCount N lam a b (B₁ \ B₂) ω + poissonCompCount N lam a b (B₁ ∩ B₂) ω := by
  have hΛ := prod_Ioc_measure lam hab hlam₁
  have hlam_diff_lt : lam (B₁ \ B₂) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hlam₁
  have hlam_inter_lt : lam (B₁ ∩ B₂) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_left) hlam₁
  have hlam_add : (lam B₁).toReal = (lam (B₁ \ B₂)).toReal + (lam (B₁ ∩ B₂)).toReal := by
    conv_lhs => rw [(Set.sdiff_union_inter B₁ B₂).symm]
    rw [measure_union (disjoint_sdiff_self_left.mono_right Set.inter_subset_right) (hB₁.inter hB₂),
      ENNReal.toReal_add hlam_diff_lt.ne hlam_inter_lt.ne]
  filter_upwards [hN.ae_lt_top (measurableSet_Ioc.prod hB₁) hΛ.1] with ω hω
  have hunion : Set.Ioc a b ×ˢ B₁ =
      (Set.Ioc a b ×ˢ (B₁ \ B₂)) ∪ (Set.Ioc a b ×ˢ (B₁ ∩ B₂)) := by
    rw [← Set.prod_union, Set.sdiff_union_inter]
  have hdisj : Disjoint (Set.Ioc a b ×ˢ (B₁ \ B₂)) (Set.Ioc a b ×ˢ (B₁ ∩ B₂)) := by
    rw [Set.disjoint_left]; rintro ⟨_, e⟩ ⟨_, _, he2⟩ ⟨_, _, he2'⟩; exact he2 he2'
  have hne1 : N ω (Set.Ioc a b ×ˢ (B₁ \ B₂)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (hunion ▸ Set.subset_union_left)) hω)
  have hne2 : N ω (Set.Ioc a b ×ˢ (B₁ ∩ B₂)) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (hunion ▸ Set.subset_union_right)) hω)
  have hadd : (N ω (Set.Ioc a b ×ˢ B₁)).toReal =
      (N ω (Set.Ioc a b ×ˢ (B₁ \ B₂))).toReal + (N ω (Set.Ioc a b ×ˢ (B₁ ∩ B₂))).toReal := by
    rw [hunion, measure_union hdisj (measurableSet_Ioc.prod (hB₁.inter hB₂)),
      ENNReal.toReal_add hne1 hne2]
  simp only [poissonCompCount, hadd, hlam_add]; ring

private lemma poissonCompCount_ae_measurable_right {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    {a b : ℝ≥0} (hab : a ≤ b) {B : Set (NonZeroEuclidean k)}
    (hB : MeasurableSet B) (hlam : lam B < ⊤) :
    ∃ g : Ω → ℝ, Measurable[ℱ b] g ∧ poissonCompCount N lam a b B =ᵐ[P] g := by
  refine ⟨fun ω ↦ (N ω (Set.Ioc 0 b ×ˢ B)).toReal - (N ω (Set.Ioc 0 a ×ˢ B)).toReal -
      ((b : ℝ) - (a : ℝ)) * (lam B).toReal, ?_, ?_⟩
  · have hb : Measurable[ℱ b] (fun ω ↦ (N ω (Set.Ioc 0 b ×ˢ B)).toReal) :=
      (hN_adapt b B hB).ennreal_toReal
    have ha : Measurable[ℱ b] (fun ω ↦ (N ω (Set.Ioc 0 a ×ˢ B)).toReal) :=
      ((hN_adapt a B hB).mono (ℱ.mono hab) le_rfl).ennreal_toReal
    exact (hb.sub ha).sub measurable_const
  · have hΛ := prod_Ioc_measure lam (show (0 : ℝ≥0) ≤ b from bot_le) hlam
    filter_upwards [hN.ae_lt_top (measurableSet_Ioc.prod hB) hΛ.1] with ω hω
    have hunion : Set.Ioc 0 b ×ˢ B = (Set.Ioc 0 a ×ˢ B) ∪ (Set.Ioc a b ×ˢ B) := by
      rw [← Set.union_prod, Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ a from bot_le) hab]
    have hdisj : Disjoint (Set.Ioc 0 a ×ˢ B) (Set.Ioc a b ×ˢ B) := by
      rw [Set.disjoint_left]; rintro ⟨r, _⟩ ⟨⟨_, hra⟩, _⟩ ⟨⟨har, _⟩, _⟩
      exact absurd (har.trans_le hra) (lt_irrefl _)
    have hne1 : N ω (Set.Ioc 0 a ×ˢ B) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (hunion ▸ Set.subset_union_left)) hω)
    have hne2 : N ω (Set.Ioc a b ×ˢ B) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (hunion ▸ Set.subset_union_right)) hω)
    have hadd : (N ω (Set.Ioc 0 b ×ˢ B)).toReal =
        (N ω (Set.Ioc 0 a ×ˢ B)).toReal + (N ω (Set.Ioc a b ×ˢ B)).toReal := by
      rw [hunion, measure_union hdisj (measurableSet_Ioc.prod hB), ENNReal.toReal_add hne1 hne2]
    simp only [poissonCompCount]; linarith

private lemma integral_termGain_mul_of_le {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {a₁ b₁ a₂ b₂ : ℝ≥0} (h1 : a₁ ≤ b₁) (h12 : b₁ ≤ a₂) (h2 : a₂ ≤ b₂)
    {B₁ B₂ : Set (NonZeroEuclidean k)} (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hlam₁ : lam B₁ < ⊤) (hlam₂ : lam B₂ < ⊤)
    {c₁ c₂ : Ω → ℝ} (hc₁ : StronglyMeasurable[ℱ a₁] c₁) (hc₂ : StronglyMeasurable[ℱ a₂] c₂) :
    ∫ ω, (c₁ ω * poissonCompCount N lam a₁ b₁ B₁ ω) *
        (c₂ ω * poissonCompCount N lam a₂ b₂ B₂ ω) ∂P = 0 := by
  have := hN.isProbabilityMeasure
  rcases poissonCompCount_ae_measurable_right lam hN hN_adapt h1 hB₁ hlam₁ with
    ⟨g₁, hg₁_meas, hg₁_ae⟩
  have h2_law := hasLaw_poissonCompCount hN h2 hB₂ hlam₂
  have hfront_meas : Measurable[ℱ a₂] (fun ω ↦ c₁ ω * g₁ ω * c₂ ω) :=
    ((hc₁.measurable.mono (ℱ.mono (h1.trans h12)) le_rfl).mul
      (hg₁_meas.mono (ℱ.mono h12) le_rfl)).mul hc₂.measurable
  have hfront_ind : (fun ω ↦ c₁ ω * g₁ ω * c₂ ω) ⟂ᵢ[P] poissonCompCount N lam a₂ b₂ B₂ :=
    indepFun_of_indep_measurable (hN_indep a₂).symm hfront_meas
      (measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB₂)
  have hae_eq :
      (fun ω ↦ (c₁ ω * poissonCompCount N lam a₁ b₁ B₁ ω) *
        (c₂ ω * poissonCompCount N lam a₂ b₂ B₂ ω)) =ᵐ[P]
        (fun ω ↦ (c₁ ω * g₁ ω * c₂ ω) * poissonCompCount N lam a₂ b₂ B₂ ω) := by
    filter_upwards [hg₁_ae] with ω hω; rw [hω]; ring
  rw [integral_congr_ae hae_eq]
  change ∫ ω, (fun ω ↦ c₁ ω * g₁ ω * c₂ ω) ω * poissonCompCount N lam a₂ b₂ B₂ ω ∂P = 0
  rw [hfront_ind.integral_fun_mul_eq_mul_integral
    ((hfront_meas.mono (ℱ.le a₂) le_rfl).aestronglyMeasurable)
    ((measurable_poissonCompCount hN.measurable lam hB₂).aestronglyMeasurable),
    h2_law.2.2.2.1, mul_zero]

private lemma integral_poissonCompCount_mul_disjoint {k : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    {a b : ℝ≥0} (hab : a ≤ b) {B₁ B₂ : Set (NonZeroEuclidean k)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hlam₁ : lam B₁ < ⊤) (hlam₂ : lam B₂ < ⊤) (hdisj : Disjoint B₁ B₂) :
    ∫ ω, poissonCompCount N lam a b B₁ ω * poissonCompCount N lam a b B₂ ω ∂P = 0 := by
  have h1 := hasLaw_poissonCompCount hN hab hB₁ hlam₁
  have h2 := hasLaw_poissonCompCount hN hab hB₂ hlam₂
  have hΛ₁ := prod_Ioc_measure lam hab hlam₁
  have hΛ₂ := prod_Ioc_measure lam hab hlam₂
  let A : Fin 2 → Set (ℝ≥0 × NonZeroEuclidean k) := fun i ↦
    if i = 0 then Set.Ioc a b ×ˢ B₁ else Set.Ioc a b ×ˢ B₂
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ by
    fin_cases i <;> simp [A, measurableSet_Ioc.prod hB₁, measurableSet_Ioc.prod hB₂]
  have hfin : ∀ i, (nnvolume.prod lam) (A i) < ∞ := fun i ↦ by
    fin_cases i
    · simpa [A] using hΛ₁.1
    · simpa [A] using hΛ₂.1
  have hA_disj : Pairwise (Disjoint on A) := by
    intro i j hij
    rw [Function.onFun]
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp only [A, Set.disjoint_left]
      rintro ⟨_, e⟩ ⟨_, he₁⟩ ⟨_, he₂⟩; exact hdisj.notMem_of_mem_left he₁ he₂
    · simp only [A, Set.disjoint_left]
      rintro ⟨_, e⟩ ⟨_, he₂⟩ ⟨_, he₁⟩; exact hdisj.notMem_of_mem_left he₁ he₂
    · exact absurd rfl hij
  have hind := (hN.iIndepFun hA hfin hA_disj).indepFun (by decide : (0 : Fin 2) ≠ 1)
  have hind' : poissonCompCount N lam a b B₁ ⟂ᵢ[P] poissonCompCount N lam a b B₂ :=
    hind.comp (measurable_id.ennreal_toReal.sub measurable_const)
      (measurable_id.ennreal_toReal.sub measurable_const)
  rw [hind'.integral_fun_mul_eq_mul_integral
    ((measurable_poissonCompCount hN.measurable lam hB₁).aestronglyMeasurable)
    ((measurable_poissonCompCount hN.measurable lam hB₂).aestronglyMeasurable),
    h1.2.2.2.1, h2.2.2.2.1, mul_zero]

private lemma integral_termGain_mul_same {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {a b : ℝ≥0} (hab : a ≤ b) {B₁ B₂ : Set (NonZeroEuclidean k)}
    (hB₁ : MeasurableSet B₁) (hB₂ : MeasurableSet B₂)
    (hlam₁ : lam B₁ < ⊤) (hlam₂ : lam B₂ < ⊤)
    {c₁ c₂ : Ω → ℝ} (hc₁ : StronglyMeasurable[ℱ a] c₁) (hc₂ : StronglyMeasurable[ℱ a] c₂)
    (hL₁ : MemLp c₁ 2 P) (hL₂ : MemLp c₂ 2 P) :
    ∫ ω, (c₁ ω * poissonCompCount N lam a b B₁ ω) *
        (c₂ ω * poissonCompCount N lam a b B₂ ω) ∂P =
      (∫ ω, c₁ ω * c₂ ω ∂P) * (((b : ℝ) - (a : ℝ)) * (lam (B₁ ∩ B₂)).toReal) := by
  have := hN.isProbabilityMeasure
  have hc_ind : (fun ω ↦ c₁ ω * c₂ ω) ⟂ᵢ[P]
      (fun ω ↦ poissonCompCount N lam a b B₁ ω * poissonCompCount N lam a b B₂ ω) :=
    indepFun_of_indep_measurable (hN_indep a).symm (hc₁.measurable.mul hc₂.measurable)
      ((measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB₁).mul
        (measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB₂))
  have hN_meas : AEStronglyMeasurable
      (fun ω ↦ poissonCompCount N lam a b B₁ ω * poissonCompCount N lam a b B₂ ω) P :=
    ((measurable_poissonCompCount hN.measurable lam hB₁).mul
      (measurable_poissonCompCount hN.measurable lam hB₂)).aestronglyMeasurable
  have hsplit_eq :
      ∫ ω, (c₁ ω * poissonCompCount N lam a b B₁ ω) *
        (c₂ ω * poissonCompCount N lam a b B₂ ω) ∂P =
      ∫ ω, (c₁ ω * c₂ ω) *
        (poissonCompCount N lam a b B₁ ω * poissonCompCount N lam a b B₂ ω) ∂P := by
    congr 1; ext ω; ring
  rw [hsplit_eq, hc_ind.integral_fun_mul_eq_mul_integral
    (hL₁.aestronglyMeasurable.mul hL₂.aestronglyMeasurable) hN_meas]
  congr 1
  have h1_split := poissonCompCount_split_set lam hN hab hB₁ hB₂ hlam₁
  have h2_split := poissonCompCount_split_set lam hN hab hB₂ hB₁ hlam₂
  have hB12 : MeasurableSet (B₁ ∩ B₂) := hB₁.inter hB₂
  have hBd1 : MeasurableSet (B₁ \ B₂) := hB₁.diff hB₂
  have hBd2 : MeasurableSet (B₂ \ B₁) := hB₂.diff hB₁
  have hl12 : lam (B₁ ∩ B₂) < ⊤ := lt_of_le_of_lt (measure_mono Set.inter_subset_left) hlam₁
  have hld1 : lam (B₁ \ B₂) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hlam₁
  have hld2 : lam (B₂ \ B₁) < ⊤ := lt_of_le_of_lt (measure_mono Set.sdiff_subset) hlam₂
  have hL_12 := (hasLaw_poissonCompCount hN hab hB12 hl12).2.2.1
  have hL_d1 := (hasLaw_poissonCompCount hN hab hBd1 hld1).2.2.1
  have hL_d2 := (hasLaw_poissonCompCount hN hab hBd2 hld2).2.2.1
  let f1 := fun ω ↦ poissonCompCount N lam a b (B₁ \ B₂) ω * poissonCompCount N lam a b (B₂ \ B₁) ω
  let f2 := fun ω ↦ poissonCompCount N lam a b (B₁ \ B₂) ω * poissonCompCount N lam a b (B₁ ∩ B₂) ω
  let f3 := fun ω ↦ poissonCompCount N lam a b (B₁ ∩ B₂) ω * poissonCompCount N lam a b (B₂ \ B₁) ω
  let f4 := fun ω ↦ poissonCompCount N lam a b (B₁ ∩ B₂) ω ^ 2
  have hae : (fun ω ↦ poissonCompCount N lam a b B₁ ω * poissonCompCount N lam a b B₂ ω) =ᵐ[P]
      fun ω ↦ (f1 ω + f2 ω) + (f3 ω + f4 ω) := by
    filter_upwards [h1_split, h2_split] with ω h1 h2
    simp only [f1, f2, f3, f4]; rw [h1, h2, Set.inter_comm B₂ B₁]; ring
  rw [integral_congr_ae hae]
  have i1 : Integrable f1 P := hL_d1.integrable_mul hL_d2
  have i2 : Integrable f2 P := hL_d1.integrable_mul hL_12
  have i3 : Integrable f3 P := hL_12.integrable_mul hL_d2
  have i4 : Integrable f4 P := (memLp_two_iff_integrable_sq hL_12.aestronglyMeasurable).mp hL_12
  have hadd1 := integral_add (i1.add i2) (i3.add i4)
  have hadd2 := integral_add i1 i2
  have hadd3 := integral_add i3 i4
  simp only [Pi.add_apply] at hadd1 hadd2 hadd3
  rw [hadd1, hadd2, hadd3]
  have hf1 : ∫ ω, f1 ω ∂P = 0 :=
    integral_poissonCompCount_mul_disjoint lam hN hab hBd1 hBd2 hld1 hld2 disjoint_sdiff_sdiff
  have hf2 : ∫ ω, f2 ω ∂P = 0 :=
    integral_poissonCompCount_mul_disjoint lam hN hab hBd1 hB12 hld1 hl12
      (disjoint_sdiff_self_left.mono_right Set.inter_subset_right)
  have hf3 : ∫ ω, f3 ω ∂P = 0 :=
    integral_poissonCompCount_mul_disjoint lam hN hab hB12 hBd2 hl12 hld2
      (disjoint_sdiff_self_right.mono_left Set.inter_subset_left)
  have hf4 : ∫ ω, f4 ω ∂P = ((b : ℝ) - (a : ℝ)) * (lam (B₁ ∩ B₂)).toReal :=
    (hasLaw_poissonCompCount hN hab hB12 hl12).2.2.2.2
  rw [hf1, hf2, hf3, hf4]; ring

private lemma integral_termGain_mul_eq {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} (lam : Measure (NonZeroEuclidean k)) [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    {t : ℝ≥0} {term₁ term₂ : SimplePoissonTerm k Ω}
    (ht₁ : IsValidSimplePoissonTerm ℱ lam P term₁)
    (ht₂ : IsValidSimplePoissonTerm ℱ lam P term₂) :
    let a₁ := min term₁.tStart t
    let b₁ := min term₁.tEnd t
    let a₂ := min term₂.tStart t
    let b₂ := min term₂.tEnd t
    ∫ ω, (term₁.coeff ω * poissonCompCount N lam a₁ b₁ term₁.setE ω) *
        (term₂.coeff ω * poissonCompCount N lam a₂ b₂ term₂.setE ω) ∂P =
      (∫ ω, term₁.coeff ω * term₂.coeff ω ∂P) *
        (((max (max a₁ a₂) (min b₁ b₂) : ℝ) - (max a₁ a₂ : ℝ)) *
          (lam (term₁.setE ∩ term₂.setE)).toReal) := by
  intro a₁ b₁ a₂ b₂
  rcases isValidSimplePoissonTerm_iff.mp ht₁ with ⟨h1_le, hB₁, hlam₁, hc₁, hL₁⟩
  rcases isValidSimplePoissonTerm_iff.mp ht₂ with ⟨h2_le, hB₂, hlam₂, hc₂, hL₂⟩
  have ha₁b₁ : a₁ ≤ b₁ := min_le_min h1_le le_rfl
  have ha₂b₂ : a₂ ≤ b₂ := min_le_min h2_le le_rfl
  by_cases h1t : t ≤ term₁.tStart
  · have ha1 : a₁ = t := min_eq_right h1t
    have hb1 : b₁ = t := min_eq_right (h1t.trans h1_le)
    simp [ha1, hb1, poissonCompCount_self]
  · by_cases h2t : t ≤ term₂.tStart
    · have ha2 : a₂ = t := min_eq_right h2t
      have hb2 : b₂ = t := min_eq_right (h2t.trans h2_le)
      simp [ha2, hb2, poissonCompCount_self]
    · have ht1_le : term₁.tStart ≤ t := (lt_of_not_ge h1t).le
      have ht2_le : term₂.tStart ≤ t := (lt_of_not_ge h2t).le
      have hc₁_a₁ : StronglyMeasurable[ℱ a₁] term₁.coeff := by
        change StronglyMeasurable[ℱ (min term₁.tStart t)] term₁.coeff
        rwa [min_eq_left ht1_le]
      have hc₂_a₂ : StronglyMeasurable[ℱ a₂] term₂.coeff := by
        change StronglyMeasurable[ℱ (min term₂.tStart t)] term₂.coeff
        rwa [min_eq_left ht2_le]
      by_cases hdisj : b₁ ≤ a₂ ∨ b₂ ≤ a₁
      · have hmax : max (max a₁ a₂) (min b₁ b₂) = max a₁ a₂ := by
          rcases hdisj with h | h
          · exact max_eq_left (le_trans (min_le_left _ _) (le_trans h (le_max_right _ _)))
          · exact max_eq_left (le_trans (min_le_right _ _) (le_trans h (le_max_left _ _)))
        have hmaxR : max (max (a₁ : ℝ) a₂) (min b₁ b₂) = max (a₁ : ℝ) a₂ := by
          exact_mod_cast hmax
        rw [hmaxR, sub_self, zero_mul, mul_zero]
        rcases hdisj with h | h
        · exact integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₁b₁ h ha₂b₂ hB₁ hB₂
            hlam₁ hlam₂ hc₁_a₁ hc₂_a₂
        · rw [integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)]
          exact integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₂b₂ h ha₁b₁ hB₂ hB₁
            hlam₂ hlam₁ hc₂_a₂ hc₁_a₁
      · push Not at hdisj
        let c := max a₁ a₂
        let d := min b₁ b₂
        have ha₁c : a₁ ≤ c := le_max_left _ _
        have ha₂c : a₂ ≤ c := le_max_right _ _
        have hcd_le : c ≤ d := max_le (le_min ha₁b₁ hdisj.2.le) (le_min hdisj.1.le ha₂b₂)
        have hdb₁ : d ≤ b₁ := min_le_left _ _
        have hdb₂ : d ≤ b₂ := min_le_right _ _
        have hmaxR : max (max (a₁ : ℝ) a₂) (min b₁ b₂) = d := by
          exact_mod_cast max_eq_right hcd_le
        rw [hmaxR]
        have h1_s1 := poissonCompCount_split_time lam hN ha₁c (hcd_le.trans hdb₁) hB₁ hlam₁
        have h1_s2 := poissonCompCount_split_time lam hN hcd_le hdb₁ hB₁ hlam₁
        have h2_s1 := poissonCompCount_split_time lam hN ha₂c (hcd_le.trans hdb₂) hB₂ hlam₂
        have h2_s2 := poissonCompCount_split_time lam hN hcd_le hdb₂ hB₂ hlam₂
        let g₁A := fun ω ↦ term₁.coeff ω * poissonCompCount N lam a₁ c term₁.setE ω
        let g₁B := fun ω ↦ term₁.coeff ω * poissonCompCount N lam c d term₁.setE ω
        let g₁C := fun ω ↦ term₁.coeff ω * poissonCompCount N lam d b₁ term₁.setE ω
        let g₂A := fun ω ↦ term₂.coeff ω * poissonCompCount N lam a₂ c term₂.setE ω
        let g₂B := fun ω ↦ term₂.coeff ω * poissonCompCount N lam c d term₂.setE ω
        let g₂C := fun ω ↦ term₂.coeff ω * poissonCompCount N lam d b₂ term₂.setE ω
        have hc₁_c : StronglyMeasurable[ℱ c] term₁.coeff := hc₁_a₁.mono (ℱ.mono ha₁c)
        have hc₂_c : StronglyMeasurable[ℱ c] term₂.coeff := hc₂_a₂.mono (ℱ.mono ha₂c)
        have hc₁_d : StronglyMeasurable[ℱ d] term₁.coeff := hc₁_c.mono (ℱ.mono hcd_le)
        have hc₂_d : StronglyMeasurable[ℱ d] term₂.coeff := hc₂_c.mono (ℱ.mono hcd_le)
        have mkMem : ∀ {u v : ℝ≥0} (huv : u ≤ v) (B : Set (NonZeroEuclidean k))
            (hB : MeasurableSet B) (hlam : lam B < ⊤) (cf : Ω → ℝ)
            (hcf_m : StronglyMeasurable[ℱ u] cf) (hcf_L : MemLp cf 2 P),
            MemLp (fun ω ↦ cf ω * poissonCompCount N lam u v B ω) 2 P :=
          fun huv B hB hlam cf hcf_m hcf_L ↦ memLp_two_mul_of_indepFun
            (indepFun_of_indep_measurable (hN_indep _).symm hcf_m.measurable
              (measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB))
            hcf_L (hasLaw_poissonCompCount hN huv hB hlam).2.2.1
        have hm1A := mkMem ha₁c term₁.setE hB₁ hlam₁ term₁.coeff hc₁_a₁ hL₁
        have hm1B := mkMem hcd_le term₁.setE hB₁ hlam₁ term₁.coeff hc₁_c hL₁
        have hm1C := mkMem hdb₁ term₁.setE hB₁ hlam₁ term₁.coeff hc₁_d hL₁
        have hm2A := mkMem ha₂c term₂.setE hB₂ hlam₂ term₂.coeff hc₂_a₂ hL₂
        have hm2B := mkMem hcd_le term₂.setE hB₂ hlam₂ term₂.coeff hc₂_c hL₂
        have hm2C := mkMem hdb₂ term₂.setE hB₂ hlam₂ term₂.coeff hc₂_d hL₂
        have hae_prod :
            (fun ω ↦ (term₁.coeff ω * poissonCompCount N lam a₁ b₁ term₁.setE ω) *
              (term₂.coeff ω * poissonCompCount N lam a₂ b₂ term₂.setE ω)) =ᵐ[P]
            (fun ω ↦
              ((g₁A ω * g₂A ω + g₁A ω * g₂B ω + g₁A ω * g₂C ω) +
              (g₁B ω * g₂A ω + g₁B ω * g₂B ω + g₁B ω * g₂C ω)) +
              (g₁C ω * g₂A ω + g₁C ω * g₂B ω + g₁C ω * g₂C ω)) := by
          filter_upwards [h1_s1, h1_s2, h2_s1, h2_s2] with ω h11 h12 h21 h22
          simp only [g₁A, g₁B, g₁C, g₂A, g₂B, g₂C]; rw [h11, h12, h21, h22]; ring
        rw [integral_congr_ae hae_prod]
        have iAA : Integrable (fun ω ↦ g₁A ω * g₂A ω) P := hm1A.integrable_mul hm2A
        have iAB : Integrable (fun ω ↦ g₁A ω * g₂B ω) P := hm1A.integrable_mul hm2B
        have iAC : Integrable (fun ω ↦ g₁A ω * g₂C ω) P := hm1A.integrable_mul hm2C
        have iBA : Integrable (fun ω ↦ g₁B ω * g₂A ω) P := hm1B.integrable_mul hm2A
        have iBB : Integrable (fun ω ↦ g₁B ω * g₂B ω) P := hm1B.integrable_mul hm2B
        have iBC : Integrable (fun ω ↦ g₁B ω * g₂C ω) P := hm1B.integrable_mul hm2C
        have iCA : Integrable (fun ω ↦ g₁C ω * g₂A ω) P := hm1C.integrable_mul hm2A
        have iCB : Integrable (fun ω ↦ g₁C ω * g₂B ω) P := hm1C.integrable_mul hm2B
        have iCC : Integrable (fun ω ↦ g₁C ω * g₂C ω) P := hm1C.integrable_mul hm2C
        have s0 := integral_add ((iAA.add iAB |>.add iAC).add (iBA.add iBB |>.add iBC))
          (iCA.add iCB |>.add iCC)
        have s1 := integral_add (iAA.add iAB |>.add iAC) (iBA.add iBB |>.add iBC)
        have s2 := integral_add (iAA.add iAB) iAC
        have s3 := integral_add iAA iAB
        have s4 := integral_add (iBA.add iBB) iBC
        have s5 := integral_add iBA iBB
        have s6 := integral_add (iCA.add iCB) iCC
        have s7 := integral_add iCA iCB
        simp only [Pi.add_apply] at s0 s1 s2 s3 s4 s5 s6 s7
        rw [s0, s1, s2, s3, s4, s5, s6, s7]
        have hAA : ∫ ω, g₁A ω * g₂A ω ∂P = 0 := by
          rcases le_total a₁ a₂ with h | h
          · have hc2 : c = a₂ := max_eq_right h
            simp only [g₂A, hc2, poissonCompCount_self, Pi.zero_apply, mul_zero, integral_zero]
          · have hc1 : c = a₁ := max_eq_left h
            simp only [g₁A, hc1, poissonCompCount_self, Pi.zero_apply, mul_zero, zero_mul,
              integral_zero]
        have hAB := integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₁c le_rfl hcd_le hB₁ hB₂
          hlam₁ hlam₂ hc₁_a₁ hc₂_c
        have hAC := integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₁c hcd_le hdb₂ hB₁ hB₂
          hlam₁ hlam₂ hc₁_a₁ hc₂_d
        have hBA : ∫ ω, g₁B ω * g₂A ω ∂P = 0 := by
          rw [integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)]
          exact integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₂c le_rfl hcd_le hB₂ hB₁
            hlam₂ hlam₁ hc₂_a₂ hc₁_c
        have hBC := integral_termGain_mul_of_le lam hN hN_adapt hN_indep hcd_le le_rfl hdb₂ hB₁ hB₂
          hlam₁ hlam₂ hc₁_c hc₂_d
        have hCA : ∫ ω, g₁C ω * g₂A ω ∂P = 0 := by
          rw [integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)]
          exact integral_termGain_mul_of_le lam hN hN_adapt hN_indep ha₂c hcd_le hdb₁ hB₂ hB₁
            hlam₂ hlam₁ hc₂_a₂ hc₁_d
        have hCB : ∫ ω, g₁C ω * g₂B ω ∂P = 0 := by
          rw [integral_congr_ae (ae_of_all P fun ω ↦ mul_comm _ _)]
          exact integral_termGain_mul_of_le lam hN hN_adapt hN_indep hcd_le le_rfl hdb₁ hB₂ hB₁
            hlam₂ hlam₁ hc₂_c hc₁_d
        have hCC : ∫ ω, g₁C ω * g₂C ω ∂P = 0 := by
          rcases le_total b₁ b₂ with h | h
          · have hd1 : d = b₁ := min_eq_left h
            simp only [g₁C, hd1, poissonCompCount_self, Pi.zero_apply, mul_zero, zero_mul,
              integral_zero]
          · have hd2 : d = b₂ := min_eq_right h
            simp only [g₂C, hd2, poissonCompCount_self, Pi.zero_apply, mul_zero, integral_zero]
        have hBB := integral_termGain_mul_same lam hN hN_indep hcd_le hB₁ hB₂ hlam₁ hlam₂
          hc₁_c hc₂_c hL₁ hL₂
        rw [hAA, hAB, hAC, hBA, hBB, hBC, hCA, hCB, hCC]
        have hcR : (c : ℝ) = max (a₁ : ℝ) (a₂ : ℝ) := by
          exact_mod_cast (rfl : c = max a₁ a₂)
        rw [hcR]
        ring

/-- Every finite list of valid `SimplePoissonTerm`s produces an $L^2(\mathbb{P})$ integral
`simplePoissonGain N lam terms t`. -/
theorem memLp_simplePoissonGain {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    MemLp (simplePoissonGain N lam terms t) 2 P := by
  induction terms with
  | nil =>
    have h0 : simplePoissonGain N lam [] t = fun _ : Ω ↦ (0 : ℝ) := by
      ext ω; simp [simplePoissonGain_def]
    rw [h0]
    exact MemLp.zero'
  | cons hd tl ih =>
    rcases isValidSimplePoissonTerm_iff.mp (ht hd List.mem_cons_self) with
      ⟨hle, hB, hlam, hc, hL⟩
    have heq : simplePoissonGain N lam (hd :: tl) t = fun ω ↦
        (hd.coeff ω * poissonCompCount N lam (min hd.tStart t) (min hd.tEnd t) hd.setE ω) +
          simplePoissonGain N lam tl t ω := by
      ext ω; simp [simplePoissonGain_def, poissonCompCount]
    rw [heq]
    have hterm : MemLp (fun ω ↦
        hd.coeff ω * poissonCompCount N lam (min hd.tStart t) (min hd.tEnd t) hd.setE ω) 2 P := by
      by_cases hts : t ≤ hd.tStart
      · have hzero : (fun ω ↦ hd.coeff ω *
            poissonCompCount N lam (min hd.tStart t) (min hd.tEnd t) hd.setE ω) = 0 := by
          ext ω; simp [min_eq_right hts, min_eq_right (hts.trans hle), poissonCompCount_self]
        rw [hzero]; exact MemLp.zero
      · have hst : hd.tStart ≤ t := (lt_of_not_ge hts).le
        rw [min_eq_left hst]
        exact memLp_two_mul_of_indepFun
          (indepFun_of_indep_measurable (hN_indep hd.tStart).symm hc.measurable
            (measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB))
          hL (hasLaw_poissonCompCount hN (le_min hle hst) hB hlam).2.2.1
    exact hterm.add (ih fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))

/-- Exact pairwise covariance of two singleton `simplePoissonGain` integrals at time `t`. -/
theorem integral_simplePoissonGain_singleton_mul {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (t : ℝ≥0) {term₁ term₂ : SimplePoissonTerm k Ω}
    (ht₁ : IsValidSimplePoissonTerm ℱ lam P term₁)
    (ht₂ : IsValidSimplePoissonTerm ℱ lam P term₂) :
    ∫ ω, simplePoissonGain N lam [term₁] t ω * simplePoissonGain N lam [term₂] t ω ∂P =
      (∫ ω, term₁.coeff ω * term₂.coeff ω ∂P) *
        (((max (max (min term₁.tStart t) (min term₂.tStart t))
            (min (min term₁.tEnd t) (min term₂.tEnd t)) : ℝ) -
          (max (min term₁.tStart t) (min term₂.tStart t) : ℝ)) *
          (lam (term₁.setE ∩ term₂.setE)).toReal) := by
  have heq : (fun ω ↦
        simplePoissonGain N lam [term₁] t ω * simplePoissonGain N lam [term₂] t ω) =
      fun ω ↦ (term₁.coeff ω * poissonCompCount N lam (min term₁.tStart t) (min term₁.tEnd t)
        term₁.setE ω) *
        (term₂.coeff ω * poissonCompCount N lam (min term₂.tStart t) (min term₂.tEnd t)
          term₂.setE ω) := by
    ext ω; simp [simplePoissonGain_def, poissonCompCount]
  rw [heq]
  exact integral_termGain_mul_eq lam hN hN_adapt hN_indep ht₁ ht₂

/-- Filtration adaptedness of `simplePoissonGain N lam terms` under null-completeness of `ℱ`. -/
theorem stronglyAdapted_simplePoissonGain {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    StronglyAdapted ℱ (simplePoissonGain N lam terms) := by
  intro s
  induction terms with
  | nil =>
    have h0 : simplePoissonGain N lam [] s = 0 := by ext ω; simp [simplePoissonGain_def]
    rw [h0]
    exact stronglyMeasurable_zero
  | cons hd tl ih =>
    rcases isValidSimplePoissonTerm_iff.mp (ht hd List.mem_cons_self) with
      ⟨hle, hB, hlam, hc, _⟩
    have heq : simplePoissonGain N lam (hd :: tl) s =
        fun ω ↦ (hd.coeff ω *
            poissonCompCount N lam (min hd.tStart s) (min hd.tEnd s) hd.setE ω) +
          simplePoissonGain N lam tl s ω := by
      ext ω; simp [simplePoissonGain_def, poissonCompCount]
    rw [heq]
    refine StronglyMeasurable.add ?_ (ih fun x hx ↦ ht x (List.mem_cons_of_mem _ hx))
    by_cases hsa : s ≤ hd.tStart
    · have hmin1 : min hd.tStart s = s := min_eq_right hsa
      have hmin2 : min hd.tEnd s = s := min_eq_right (hsa.trans hle)
      rw [hmin1, hmin2, poissonCompCount_self]
      have h0 : (fun ω ↦ hd.coeff ω * (0 : Ω → ℝ) ω) = 0 := by
        ext ω; simp only [Pi.zero_apply, mul_zero]
      rw [h0]
      exact stronglyMeasurable_zero
    · have has : hd.tStart ≤ s := (lt_of_not_ge hsa).le
      have hmin1 : min hd.tStart s = hd.tStart := min_eq_left has
      rw [hmin1]
      rcases poissonCompCount_ae_measurable_right lam hN hN_adapt
          (le_min hle has) hB hlam with ⟨g, hg_meas, hg_ae⟩
      have hmeas_g : StronglyMeasurable[ℱ s] (fun ω ↦ hd.coeff ω * g ω) :=
        ((hc.mono (ℱ.mono has)).measurable.mul
          (hg_meas.mono (ℱ.mono (min_le_right _ _)) le_rfl)).stronglyMeasurable
      have hmeas_f : Measurable (fun ω ↦
          hd.coeff ω * poissonCompCount N lam hd.tStart (min hd.tEnd s) hd.setE ω) :=
        (hc.mono (ℱ.le hd.tStart)).measurable.mul (measurable_poissonCompCount hN.measurable lam hB)
      exact stronglyMeasurable_of_ae_eq_of_null_le (P := P) (ℱ.le s) (hnull s) hmeas_f hmeas_g
        (hg_ae.mono fun ω hω ↦ congr_arg (hd.coeff ω * ·) hω)

/-- Martingale property of `simplePoissonGain N lam terms` wrt `(ℱ, P)`. -/
theorem martingale_simplePoissonGain {k : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {N : Ω → Measure (ℝ≥0 × NonZeroEuclidean k)} {lam : Measure (NonZeroEuclidean k)} [SFinite lam]
    (hN : IsPoissonRandomMeasure P N (nnvolume.prod lam))
    (hN_adapt : ∀ (t : ℝ≥0) (B : Set (NonZeroEuclidean k)), MeasurableSet B →
      Measurable[ℱ t] (fun ω ↦ N ω (Set.Ioc 0 t ×ˢ B)))
    (hN_indep : ∀ s : ℝ≥0, Indep (MeasurableSpace.comap
      (fun ω ↦ (N ω).restrict (Set.Ioi s ×ˢ Set.univ)) inferInstance) (ℱ s) P)
    (hnull : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    (terms : List (SimplePoissonTerm k Ω))
    (ht : ∀ term ∈ terms, IsValidSimplePoissonTerm ℱ lam P term) :
    Martingale (simplePoissonGain N lam terms) ℱ P := by
  have := hN.isProbabilityMeasure
  rw [StronglyAdapted.martingale_iff_setIntegral_eq
    (stronglyAdapted_simplePoissonGain hN hN_adapt hnull terms ht)
    (fun s ↦ (memLp_simplePoissonGain hN hN_indep s terms ht).integrable one_le_two)]
  intro s u hsu A hA
  induction terms with
  | nil => simp [simplePoissonGain_def]
  | cons hd tl ih =>
    have hhd := ht hd List.mem_cons_self
    have htl : ∀ x ∈ tl, IsValidSimplePoissonTerm ℱ lam P x :=
      fun x hx ↦ ht x (List.mem_cons_of_mem _ hx)
    have hms1 : Integrable (simplePoissonGain N lam [hd] s) P :=
      (memLp_simplePoissonGain hN hN_indep s [hd] (by simpa using hhd)).integrable one_le_two
    have hms2 : Integrable (simplePoissonGain N lam tl s) P :=
      (memLp_simplePoissonGain hN hN_indep s tl htl).integrable one_le_two
    have hmu1 : Integrable (simplePoissonGain N lam [hd] u) P :=
      (memLp_simplePoissonGain hN hN_indep u [hd] (by simpa using hhd)).integrable one_le_two
    have hmu2 : Integrable (simplePoissonGain N lam tl u) P :=
      (memLp_simplePoissonGain hN hN_indep u tl htl).integrable one_le_two
    have hs_eq : simplePoissonGain N lam (hd :: tl) s =
        fun ω ↦ simplePoissonGain N lam [hd] s ω + simplePoissonGain N lam tl s ω := by
      ext ω; simp [simplePoissonGain_def]
    have hu_eq : simplePoissonGain N lam (hd :: tl) u =
        fun ω ↦ simplePoissonGain N lam [hd] u ω + simplePoissonGain N lam tl u ω := by
      ext ω; simp [simplePoissonGain_def]
    rw [hs_eq, hu_eq]
    change ∫ ω in A, simplePoissonGain N lam [hd] s ω + simplePoissonGain N lam tl s ω ∂P =
      ∫ ω in A, simplePoissonGain N lam [hd] u ω + simplePoissonGain N lam tl u ω ∂P
    rw [integral_add hms1.integrableOn hms2.integrableOn,
      integral_add hmu1.integrableOn hmu2.integrableOn, ih htl]
    congr 1
    clear ih htl hms2 hmu2
    rcases isValidSimplePoissonTerm_iff.mp hhd with ⟨hle, hB, hlam, hc, _⟩
    by_cases hua : u ≤ hd.tStart
    · have hs1 : min hd.tStart s = s := min_eq_right (hsu.trans hua)
      have hs2 : min hd.tEnd s = s := min_eq_right ((hsu.trans hua).trans hle)
      have hu1 : min hd.tStart u = u := min_eq_right hua
      have hu2 : min hd.tEnd u = u := min_eq_right (hua.trans hle)
      simp only [simplePoissonGain_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, hs1, hs2, hu1, hu2, Set.Ioc_self, Set.empty_prod, measure_empty,
        ENNReal.toReal_zero, sub_self, zero_mul, mul_zero]
    · have hau : hd.tStart ≤ u := (lt_of_not_ge hua).le
      by_cases hbs : hd.tEnd ≤ s
      · have hs1 : min hd.tStart s = hd.tStart := min_eq_left (hle.trans hbs)
        have hs2 : min hd.tEnd s = hd.tEnd := min_eq_left hbs
        have hu1 : min hd.tStart u = hd.tStart := min_eq_left (hle.trans (hbs.trans hsu))
        have hu2 : min hd.tEnd u = hd.tEnd := min_eq_left (hbs.trans hsu)
        simp only [simplePoissonGain_def, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero, hs1, hs2, hu1, hu2]
      · have hsb : s ≤ hd.tEnd := (lt_of_not_ge hbs).le
        let w := max hd.tStart s
        let v := min hd.tEnd u
        have hwa : hd.tStart ≤ w := le_max_left _ _
        have hsw : s ≤ w := le_max_right _ _
        have hwv : w ≤ v := max_le (le_min hle hau) (le_min hsb hsu)
        have hdiff_ae : (fun ω ↦
              simplePoissonGain N lam [hd] u ω - simplePoissonGain N lam [hd] s ω) =ᵐ[P]
            fun ω ↦ hd.coeff ω * poissonCompCount N lam w v hd.setE ω := by
          have hu1 : min hd.tStart u = hd.tStart := min_eq_left hau
          by_cases hsa : s ≤ hd.tStart
          · have hw_eq : w = hd.tStart := max_eq_left hsa
            have hs1 : min hd.tStart s = s := min_eq_right hsa
            have hs2 : min hd.tEnd s = s := min_eq_right (hsa.trans hle)
            filter_upwards with ω
            rw [hw_eq]
            simp only [simplePoissonGain_def, poissonCompCount, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, hs1, hs2, hu1, Set.Ioc_self, Set.empty_prod,
              measure_empty, ENNReal.toReal_zero, sub_self, zero_mul, sub_zero, mul_zero]
            rfl
          · have has : hd.tStart ≤ s := (lt_of_not_ge hsa).le
            have hw_eq : w = s := max_eq_right has
            have hs1 : min hd.tStart s = hd.tStart := min_eq_left has
            have hs2 : min hd.tEnd s = s := min_eq_right hsb
            have hle_split := poissonCompCount_split_time lam hN has (hw_eq ▸ hwv) hB hlam
            filter_upwards [hle_split] with ω hω
            have hg_u : simplePoissonGain N lam [hd] u ω =
                hd.coeff ω * poissonCompCount N lam hd.tStart v hd.setE ω := by
              simp only [simplePoissonGain_def, poissonCompCount, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero, hu1]
              rfl
            have hg_s : simplePoissonGain N lam [hd] s ω =
                hd.coeff ω * poissonCompCount N lam hd.tStart s hd.setE ω := by
              simp only [simplePoissonGain_def, poissonCompCount, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, add_zero, hs1, hs2]
            rw [hg_u, hg_s, hw_eq, hω]; ring
        have hsub_int : ∫ ω in A,
            (simplePoissonGain N lam [hd] u ω - simplePoissonGain N lam [hd] s ω) ∂P = 0 := by
          rw [setIntegral_congr_ae (ℱ.le s A hA) (hdiff_ae.mono fun ω hω _ ↦ hω)]
          have hind : (fun ω ↦ A.indicator hd.coeff ω) ⟂ᵢ[P]
              poissonCompCount N lam w v hd.setE :=
            indepFun_of_indep_measurable (hN_indep w).symm
              ((hc.mono (ℱ.mono hwa)).measurable.indicator (ℱ.mono hsw A hA))
              (measurable_restrict_Ioi_poissonCompCount N lam le_rfl hB)
          have hind_eq :
              (∫ ω in A, hd.coeff ω * poissonCompCount N lam w v hd.setE ω ∂P) =
              ∫ ω, (A.indicator hd.coeff ω) * poissonCompCount N lam w v hd.setE ω ∂P := by
            rw [← integral_indicator (ℱ.le s A hA)]
            congr 1; ext ω; by_cases hω : ω ∈ A <;> simp [hω]
          rw [hind_eq, hind.integral_fun_mul_eq_mul_integral
            ((hc.mono (ℱ.le hd.tStart)).indicator (ℱ.le s A hA)).aestronglyMeasurable
            (measurable_poissonCompCount hN.measurable lam hB).aestronglyMeasurable,
            (hasLaw_poissonCompCount hN hwv hB hlam).2.2.2.1, mul_zero]
        rw [integral_sub hmu1.integrableOn hms1.integrableOn] at hsub_int
        linarith

end ElementaryIncrements

end Papers.arxiv_2606_18433
