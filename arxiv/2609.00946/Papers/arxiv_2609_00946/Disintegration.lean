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

public import Papers.arxiv_2609_00946.CondIndepTools
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Probability.HasCondDistrib
public import Mathlib.Probability.Kernel.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Probability.Process.PartitionFiltration
import TauCeti.MeasureTheory.MeasurableSpace.Finpartition

/-!
# Disintegration of Conditional Independence

Disintegration lemmas for regular conditional distributions `κ : Kernel 𝒲 E` given an arbitrary
`(𝒲, 𝒢)`-valued random variable `W`, using finite-partition martingale convergence
(`countableFiltration` and `tendsto_ae_condExp`) to construct canonical jointly measurable versions
of conditional expectations without Doob--Dynkin null-set ambiguity.

## Main declarations

* `Papers.arxiv_2609_00946.condExpKernelVersion`,
  `Papers.arxiv_2609_00946.condExp_ae_eq_condExpKernelVersion`,
  `Papers.arxiv_2609_00946.condExp_hasCondDistrib_ae_eq_condExpKernelVersion`: jointly measurable
  martingale-limit conditional expectation kernel versions for countably generated conditioning
  projections.
* `Papers.arxiv_2609_00946.CondIndepNullSet`,
  `Papers.arxiv_2609_00946.measurableSet_condIndepNullSet`,
  `Papers.arxiv_2609_00946.disintCondIndepNull`: measurability of the fiber conditional
  independence locus and equivalence `A ⊥ B | (C, W) ↔ κ (W ω) ∈ CondIndepNullSet` a.s.

## Source correspondence

* `cit_for_llms.tex` (`arXiv:2609.00946v1`), Lemma 17 (`\label{lem:disintegration-general}`,
  L1020-1104): disintegration of conditional independence.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2609_00946

section PartitionCondExp

private lemma iSup_comap_countableFiltration {V S : Type*}
    [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (projS : V → S) :
    (⨆ n, (countableFiltration S n).comap projS) = mS.comap projS := by
  calc ⨆ n, (countableFiltration S n).comap projS
      = ⨆ n, MeasurableSpace.generateFrom
          (Set.preimage projS '' MeasurableSpace.countablePartition S n) := by
        refine iSup_congr fun n ↦ ?_
        exact MeasurableSpace.comap_generateFrom
    _ = MeasurableSpace.generateFrom
          (⋃ n, Set.preimage projS '' MeasurableSpace.countablePartition S n) :=
        MeasurableSpace.iSup_generateFrom _
    _ = MeasurableSpace.generateFrom
          (Set.preimage projS '' ⋃ n, MeasurableSpace.countablePartition S n) := by
        rw [← Set.image_iUnion]
    _ = (MeasurableSpace.generateFrom (⋃ n, MeasurableSpace.countablePartition S n)).comap
          projS := MeasurableSpace.comap_generateFrom.symm
    _ = mS.comap projS := by
        rw [MeasurableSpace.generateFrom_iUnion_countablePartition S]

private noncomputable def projFiltration {V S : Type*} [mV : MeasurableSpace V]
    [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    {projS : V → S} (h_proj : Measurable projS) : Filtration ℕ mV where
  seq n := (countableFiltration S n).comap projS
  mono' _ _ hmn := MeasurableSpace.comap_mono ((countableFiltration S).mono hmn)
  le' n := (MeasurableSpace.comap_mono ((countableFiltration S).le n)).trans h_proj.comap_le

private lemma iSup_projFiltration {V S : Type*} [MeasurableSpace V]
    [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    {projS : V → S} (h_proj : Measurable projS) :
    (⨆ n, (projFiltration h_proj n)) = mS.comap projS :=
  iSup_comap_countableFiltration projS

private noncomputable def partCondAvg {𝒲 V S : Type*} [MeasurableSpace 𝒲] [MeasurableSpace V]
    [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) (projS : V → S) (g : V → ℝ) (n : ℕ) (w : 𝒲) (s : S) : ℝ :=
  ∑ p ∈ (Finpartition.countablePartition S n).parts,
    p.indicator (fun _ ↦ (∫ v in projS ⁻¹' p, g v ∂(κ w)) / (κ w (projS ⁻¹' p)).toReal) s

private lemma measurable_uncurry_partCondAvg {𝒲 V S : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace V] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) {projS : V → S} (h_proj : Measurable projS)
    {g : V → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (Function.uncurry (partCondAvg κ projS g n)) := by
  classical
  refine Finset.measurable_sum _ fun p hp ↦ ?_
  have hpS : MeasurableSet p := Finpartition.measurableSet_of_mem_countablePartition S n hp
  have hpre : MeasurableSet (projS ⁻¹' p) := h_proj hpS
  have h_num : Measurable fun w : 𝒲 ↦ ∫ v in projS ⁻¹' p, g v ∂(κ w) := by
    have h_eq : (fun w : 𝒲 ↦ ∫ v in projS ⁻¹' p, g v ∂(κ w)) =
        fun w : 𝒲 ↦ ∫ v, (projS ⁻¹' p).indicator g v ∂(κ w) := by
      ext w; exact (integral_indicator hpre).symm
    rw [h_eq]
    exact ((hg.stronglyMeasurable.indicator hpre).integral_kernel (κ := κ)).measurable
  have h_den : Measurable fun w : 𝒲 ↦ (κ w (projS ⁻¹' p)).toReal :=
    (κ.measurable_coe hpre).ennreal_toReal
  have h_coeff : Measurable fun w : 𝒲 ↦
      (∫ v in projS ⁻¹' p, g v ∂(κ w)) / (κ w (projS ⁻¹' p)).toReal :=
    h_num.div h_den
  have h_piece :
      (fun x : 𝒲 × S ↦ p.indicator
        (fun _ ↦ (∫ v in projS ⁻¹' p, g v ∂(κ x.1)) / (κ x.1 (projS ⁻¹' p)).toReal) x.2) =
        fun x : 𝒲 × S ↦ if x.2 ∈ p then
          (∫ v in projS ⁻¹' p, g v ∂(κ x.1)) / (κ x.1 (projS ⁻¹' p)).toReal else 0 := by
    ext x; simp [Set.indicator_apply]
  change Measurable (fun x : 𝒲 × S ↦ p.indicator
    (fun _ ↦ (∫ v in projS ⁻¹' p, g v ∂(κ x.1)) / (κ x.1 (projS ⁻¹' p)).toReal) x.2)
  rw [h_piece]
  exact Measurable.ite (measurable_snd hpS) (h_coeff.comp measurable_fst) measurable_const

private lemma condExp_projFiltration_ae_eq_partCondAvg {𝒲 V S : Type*} [MeasurableSpace 𝒲]
    [mV : MeasurableSpace V] [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) [IsFiniteKernel κ] {projS : V → S} (h_proj : Measurable projS)
    {g : V → ℝ} (w : 𝒲) (hg_int : Integrable g (κ w)) (n : ℕ) :
    (κ w)[g | projFiltration h_proj n] =ᵐ[κ w]
      fun v ↦ partCondAvg κ projS g n w (projS v) := by
  classical
  let P := Finpartition.countablePartition S n
  let h_fn : V → ℝ := fun v ↦ partCondAvg κ projS g n w (projS v)
  have h_part_meas : ∀ p ∈ P.parts, MeasurableSet[projFiltration h_proj n] (projS ⁻¹' p) := by
    intro p hp
    have hp' : p ∈ MeasurableSpace.countablePartition S n := by
      rw [Finpartition.parts_countablePartition, Finset.mem_erase] at hp
      exact (MeasurableSpace.finite_countablePartition S n).mem_toFinset.mp hp.2
    exact ⟨p, MeasurableSpace.measurableSet_generateFrom hp', rfl⟩
  have h_eq : h_fn = fun v ↦ ∑ p ∈ P.parts,
      (projS ⁻¹' p).indicator
        (fun _ ↦ (∫ u in projS ⁻¹' p, g u ∂(κ w)) / (κ w (projS ⁻¹' p)).toReal) v := by
    ext v
    simp only [h_fn, partCondAvg, P, Set.indicator_apply, Set.mem_preimage]
  have h_sm : StronglyMeasurable[projFiltration h_proj n] h_fn := by
    rw [h_eq]
    refine Finset.stronglyMeasurable_fun_sum _ fun p hp ↦ ?_
    exact stronglyMeasurable_const.indicator (h_part_meas p hp)
  have h_int : Integrable h_fn (κ w) := by
    rw [h_eq]
    refine integrable_finsetSum _ fun p hp ↦ ?_
    exact (integrable_const _).indicator ((projFiltration h_proj).le n _ (h_part_meas p hp))
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((projFiltration h_proj).le n) hg_int
    (fun _ _ _ ↦ h_int.integrableOn) (fun t ht _ ↦ ?_) h_sm.aestronglyMeasurable).symm
  rcases ht with ⟨tS, htS, rfl⟩
  obtain ⟨T, hT_sub, rfl⟩ :=
    (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n tS).1 htS
  let T' : Finset (Set S) := T.erase ∅
  have hT'_sub : T' ⊆ P.parts := by
    intro p hp
    rw [Finset.mem_erase] at hp
    rw [Finpartition.parts_countablePartition, Finset.mem_erase]
    exact ⟨hp.1, (MeasurableSpace.finite_countablePartition S n).mem_toFinset.mpr (hT_sub hp.2)⟩
  have h_pre_eq : projS ⁻¹' (⋃₀ (T : Set (Set S))) = ⋃ p ∈ T', projS ⁻¹' p := by
    ext v
    simp only [Set.mem_preimage, Set.mem_sUnion, Set.mem_iUnion, exists_prop, Finset.mem_coe, T',
      Finset.mem_erase]
    constructor
    · rintro ⟨p, hpT, hvp⟩
      exact ⟨p, ⟨fun hpe ↦ by subst hpe; exact hvp, hpT⟩, hvp⟩
    · rintro ⟨p, ⟨_, hpT⟩, hvp⟩
      exact ⟨p, hpT, hvp⟩
  have h_disj : Set.PairwiseDisjoint (T' : Set (Set S)) fun p ↦ projS ⁻¹' p :=
    fun _ hp _ hq hpq ↦ (P.disjoint (hT'_sub hp) (hT'_sub hq) hpq).preimage projS
  have h_atom : ∀ p ∈ P.parts,
      ∫ v in projS ⁻¹' p, h_fn v ∂(κ w) = ∫ v in projS ⁻¹' p, g v ∂(κ w) := by
    intro p hp
    let c : ℝ := (∫ v in projS ⁻¹' p, g v ∂(κ w)) / (κ w (projS ⁻¹' p)).toReal
    have h_on_p : Set.EqOn h_fn (fun _ ↦ c) (projS ⁻¹' p) := by
      intro v hv
      have hvp : projS v ∈ p := hv
      simp only [h_fn, partCondAvg]
      rw [Finset.sum_eq_single p]
      · simp [Set.indicator_of_mem hvp, c]
      · intro q hq hqp
        have hnot : projS v ∉ q := Set.disjoint_left.mp (P.disjoint hp hq hqp.symm) hvp
        simp [Set.indicator_of_notMem hnot]
      · intro hp'
        exact absurd hp hp'
    have hpre_p : MeasurableSet (projS ⁻¹' p) := (projFiltration h_proj).le n _ (h_part_meas p hp)
    rw [setIntegral_congr_fun hpre_p h_on_p, setIntegral_const, smul_eq_mul, measureReal_def]
    by_cases hμ : (κ w (projS ⁻¹' p)).toReal = 0
    · have hμ0 := hμ
      rw [ENNReal.toReal_eq_zero_iff] at hμ0
      have hμ_zero : κ w (projS ⁻¹' p) = 0 := hμ0.resolve_right (measure_ne_top (κ w) _)
      simp [hμ_zero]
    · simp [c, mul_div_cancel₀ _ hμ]
  rw [h_pre_eq, integral_biUnion_finset T' (fun p hp ↦ (projFiltration h_proj).le n _
      (h_part_meas p (hT'_sub hp))) h_disj (fun _ _ ↦ h_int.integrableOn),
    integral_biUnion_finset T' (fun p hp ↦ (projFiltration h_proj).le n _
      (h_part_meas p (hT'_sub hp))) h_disj (fun _ _ ↦ hg_int.integrableOn)]
  exact Finset.sum_congr rfl fun p hp ↦ h_atom p (hT'_sub hp)

/-- Jointly measurable martingale-limit version of the fiber conditional expectation
`(κ w)[g | mS.comap projS]`. -/
noncomputable def condExpKernelVersion {𝒲 V S : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace V] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) (projS : V → S) (g : V → ℝ) (w : 𝒲) (s : S) : ℝ :=
  (Filter.limsup (fun n ↦ (partCondAvg κ projS g n w s : EReal)) Filter.atTop).toReal

/-- Joint measurability of `Function.uncurry (condExpKernelVersion κ projS g)` on `𝒲 × S`. -/
theorem measurable_uncurry_condExpKernelVersion {𝒲 V S : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace V] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) {projS : V → S} (h_proj : Measurable projS)
    {g : V → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (condExpKernelVersion κ projS g)) := by
  change Measurable fun x : 𝒲 × S ↦
    (Filter.limsup (fun n ↦ (partCondAvg κ projS g n x.1 x.2 : EReal)) Filter.atTop).toReal
  refine Measurable.ereal_toReal ?_
  exact Measurable.limsup fun n ↦
    (measurable_uncurry_partCondAvg κ h_proj hg n).coe_real_ereal

/-- Fiberwise almost-everywhere agreement between `(κ w)[g | mS.comap projS]` and
`condExpKernelVersion κ projS g w ∘ projS`. -/
theorem condExp_ae_eq_condExpKernelVersion {𝒲 V S : Type*} [MeasurableSpace 𝒲]
    [mV : MeasurableSpace V] [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    (κ : Kernel 𝒲 V) [IsFiniteKernel κ] {projS : V → S} (h_proj : Measurable projS)
    {g : V → ℝ} (w : 𝒲) (hg_int : Integrable g (κ w)) :
    (κ w)[g | mS.comap projS] =ᵐ[κ w]
      fun v ↦ condExpKernelVersion κ projS g w (projS v) := by
  have h_levy := MeasureTheory.tendsto_ae_condExp (μ := κ w) (ℱ := projFiltration h_proj) g
  have h_all : ∀ᵐ v ∂(κ w), ∀ n, ((κ w)[g | projFiltration h_proj n]) v =
      partCondAvg κ projS g n w (projS v) :=
    ae_all_iff.mpr fun n ↦ condExp_projFiltration_ae_eq_partCondAvg κ h_proj w hg_int n
  rw [iSup_projFiltration h_proj] at h_levy
  filter_upwards [h_levy, h_all] with v hvt hvn
  have h_lim : Tendsto (fun n ↦ (partCondAvg κ projS g n w (projS v) : EReal))
      atTop (𝓝 (((κ w)[g | mS.comap projS] v : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.continuousAt.tendsto).comp (hvt.congr hvn)
  rw [condExpKernelVersion, h_lim.limsup_eq, EReal.toReal_coe]

/-- Jointly measurable conditional expectation version under a regular conditional distribution
`HasCondDistrib V W κ P`. -/
theorem condExp_hasCondDistrib_ae_eq_condExpKernelVersion
    {Ω 𝒲 E S : Type*} [mΩ : MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mE : MeasurableSpace E] [mS : MeasurableSpace S] [MeasurableSpace.CountablyGenerated S]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 E} [IsFiniteKernel κ]
    {projS : E → S} (h_proj : Measurable projS)
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P)
    {g : E → ℝ} (hg : Measurable g) (hg_int : Integrable (fun ω ↦ g (V ω)) P) :
    P[fun ω ↦ g (V ω) | mS.comap (projS ∘ V) ⊔ m𝒲.comap W] =ᵐ[P]
      fun ω ↦ condExpKernelVersion κ projS g (W ω) (projS (V ω)) := by
  let Φ : 𝒲 × S → ℝ := Function.uncurry (condExpKernelVersion κ projS g)
  have hΦ_meas : Measurable Φ := measurable_uncurry_condExpKernelVersion κ h_proj hg
  have h_map : P.map (fun ω ↦ (W ω, V ω)) = (P.map W) ⊗ₘ κ := hκ.map_eq
  have hg_prod_int : Integrable (fun p : 𝒲 × E ↦ g p.2) ((P.map W) ⊗ₘ κ) := by
    rw [← h_map]
    exact (integrable_map_measure (hg.comp measurable_snd).aestronglyMeasurable
      (hW.prodMk hV).aemeasurable).mpr hg_int
  have h_ae_int : ∀ᵐ w ∂(P.map W), Integrable g (κ w) :=
    ((Measure.integrable_compProd_iff (hg.comp measurable_snd).aestronglyMeasurable).mp
      hg_prod_int).1
  have h_norm_g_int : Integrable (fun w ↦ ∫ v, ‖g v‖ ∂(κ w)) (P.map W) :=
    ((Measure.integrable_compProd_iff (hg.comp measurable_snd).aestronglyMeasurable).mp
      hg_prod_int).2
  let F : 𝒲 × E → ℝ := fun p ↦ Φ (p.1, projS p.2)
  have hF_meas : Measurable F := hΦ_meas.comp (measurable_fst.prodMk (h_proj.comp measurable_snd))
  have hF_ae_eq : ∀ᵐ w ∂(P.map W),
      (fun v ↦ F (w, v)) =ᵐ[κ w] (κ w)[g | mS.comap projS] := by
    filter_upwards [h_ae_int] with w hw
    exact (condExp_ae_eq_condExpKernelVersion κ h_proj w hw).symm
  have hF_ae_int : ∀ᵐ w ∂(P.map W), Integrable (fun v ↦ F (w, v)) (κ w) := by
    filter_upwards [hF_ae_eq] with w hw
    exact integrable_condExp.congr hw.symm
  have hF_norm_meas : AEStronglyMeasurable (fun w ↦ ∫ v, ‖F (w, v)‖ ∂(κ w)) (P.map W) :=
    (hF_meas.norm.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).aestronglyMeasurable
  have hF_norm_le : ∀ᵐ w ∂(P.map W),
      ‖∫ v, ‖F (w, v)‖ ∂(κ w)‖ ≤ ∫ v, ‖g v‖ ∂(κ w) := by
    filter_upwards [hF_ae_eq, h_ae_int] with w hw hgw
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    have h_el : eLpNorm (fun v ↦ F (w, v)) 1 (κ w) ≤ eLpNorm g 1 (κ w) := by
      rw [eLpNorm_congr_ae hw]
      exact eLpNorm_condExp_le_eLpNorm g le_rfl
    have h_int_F : Integrable (fun v ↦ F (w, v)) (κ w) := integrable_condExp.congr hw.symm
    rw [eLpNorm_one_eq_lintegral_eNorm h_int_F.aestronglyMeasurable,
      eLpNorm_one_eq_lintegral_eNorm hgw.aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm h_int_F,
      ← ofReal_integral_norm_eq_lintegral_eNorm hgw] at h_el
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ norm_nonneg _)).mp h_el
  have hF_prod_int : Integrable F ((P.map W) ⊗ₘ κ) :=
    (Measure.integrable_compProd_iff hF_meas.aestronglyMeasurable).mpr
      ⟨hF_ae_int, Integrable.mono' h_norm_g_int hF_norm_meas hF_norm_le⟩
  have hF_P_int : Integrable (fun ω ↦ F (W ω, V ω)) P :=
    (integrable_map_measure hF_meas.aestronglyMeasurable
      (hW.prodMk hV).aemeasurable).mp (h_map ▸ hF_prod_int)
  have hm_eq : mS.comap (projS ∘ V) ⊔ m𝒲.comap W =
      (inferInstance : MeasurableSpace (𝒲 × S)).comap (fun ω ↦ (W ω, projS (V ω))) := by
    rw [sup_comm]
    exact (MeasurableSpace.comap_prodMk W (projS ∘ V)).symm
  have hm_le : mS.comap (projS ∘ V) ⊔ m𝒲.comap W ≤ mΩ :=
    sup_le (h_proj.comp hV).comap_le hW.comap_le
  have hΦ_sm : StronglyMeasurable[mS.comap (projS ∘ V) ⊔ m𝒲.comap W]
      (fun ω ↦ F (W ω, V ω)) := by
    rw [hm_eq]
    exact hΦ_meas.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm_le hg_int (fun _ _ _ ↦ hF_P_int.integrableOn)
    (fun t ht _ ↦ ?_) hΦ_sm.aestronglyMeasurable).symm
  rw [hm_eq] at ht
  rcases ht with ⟨U, hU, rfl⟩
  let T : Set (𝒲 × E) := (Prod.map id projS) ⁻¹' U
  have hT : MeasurableSet T := (measurable_fst.prodMk (h_proj.comp measurable_snd)) hU
  have h_pre : (fun ω ↦ (W ω, projS (V ω))) ⁻¹' U = (fun ω ↦ (W ω, V ω)) ⁻¹' T := rfl
  rw [h_pre]
  have h_lhs : ∫ ω in (fun ω ↦ (W ω, V ω)) ⁻¹' T, F (W ω, V ω) ∂P =
      ∫ w, ∫ v in projS ⁻¹' (Prod.mk w ⁻¹' U), F (w, v) ∂(κ w) ∂(P.map W) := by
    rw [← setIntegral_map hT hF_meas.aestronglyMeasurable (hW.prodMk hV).aemeasurable, h_map,
      ← integral_indicator hT, Measure.integral_compProd (hF_prod_int.indicator hT)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    have h_sec : (fun v ↦ T.indicator F (w, v)) =
        (projS ⁻¹' (Prod.mk w ⁻¹' U)).indicator (fun v ↦ F (w, v)) := by
      ext v; by_cases h : (w, projS v) ∈ U <;> simp [T, h]
    rw [h_sec, integral_indicator (h_proj (measurable_prodMk_left hU))]
  have h_rhs : ∫ ω in (fun ω ↦ (W ω, V ω)) ⁻¹' T, g (V ω) ∂P =
      ∫ w, ∫ v in projS ⁻¹' (Prod.mk w ⁻¹' U), g v ∂(κ w) ∂(P.map W) := by
    have h_map_int : ∫ ω in (fun ω ↦ (W ω, V ω)) ⁻¹' T, g (V ω) ∂P =
        ∫ p in T, (fun p : 𝒲 × E ↦ g p.2) p ∂(P.map (fun ω ↦ (W ω, V ω))) :=
      (setIntegral_map hT (hg.comp measurable_snd).aestronglyMeasurable
        (hW.prodMk hV).aemeasurable).symm
    rw [h_map_int, h_map, ← integral_indicator hT,
      Measure.integral_compProd (hg_prod_int.indicator hT)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    have h_sec : (fun v ↦ T.indicator (fun p : 𝒲 × E ↦ g p.2) (w, v)) =
        (projS ⁻¹' (Prod.mk w ⁻¹' U)).indicator g := by
      ext v; by_cases h : (w, projS v) ∈ U <;> simp [T, h]
    rw [h_sec, integral_indicator (h_proj (measurable_prodMk_left hU))]
  rw [h_lhs, h_rhs]
  refine integral_congr_ae ?_
  filter_upwards [h_ae_int, hF_ae_eq] with w hgw hweq
  have hsec_meas : MeasurableSet[mS.comap projS] (projS ⁻¹' (Prod.mk w ⁻¹' U)) :=
    ⟨Prod.mk w ⁻¹' U, measurable_prodMk_left hU, rfl⟩
  rw [setIntegral_congr_ae (h_proj.comap_le _ hsec_meas) (hweq.mono fun _ hv _ ↦ hv)]
  exact setIntegral_condExp h_proj.comap_le hgw hsec_meas

end PartitionCondExp

section CondIndepDisintegration

/-- Null class of probability measures on an arbitrary measurable space `E` satisfying conditional
independence `pA ⊥ pB | pC` with respect to three measurable projections `pA, pB, pC`. -/
def CondIndepProjNullSet {E E_A E_B E_C : Type*} [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    (pA : E → E_A) (pB : E → E_B) (pC : E → E_C) : Set (Measure E) :=
  {μ | IsProbabilityMeasure μ ∧
    SubsigmaCondIndep (mC.comap pC) (mA.comap pA) (mB.comap pB) μ}

@[simp]
theorem mem_condIndepProjNullSet_iff {E E_A E_B E_C : Type*} [MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    {pA : E → E_A} {pB : E → E_B} {pC : E → E_C} {μ : Measure E} :
    μ ∈ CondIndepProjNullSet pA pB pC ↔
      IsProbabilityMeasure μ ∧
        SubsigmaCondIndep (mC.comap pC) (mA.comap pA) (mB.comap pB) μ :=
  Iff.rfl

/-- Null class $\mathcal{P}_0$ of probability measures on $E_A \times E_B \times E_C$ under which
the first two coordinates are conditionally independent given the third. -/
def CondIndepNullSet (E_A E_B E_C : Type*)
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C] :
    Set (Measure (E_A × E_B × E_C)) :=
  CondIndepProjNullSet Prod.fst (fun v : E_A × E_B × E_C ↦ v.2.1)
    (fun v : E_A × E_B × E_C ↦ v.2.2)

@[simp]
theorem mem_condIndepNullSet_iff {E_A E_B E_C : Type*}
    [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    {μ : Measure (E_A × E_B × E_C)} :
    μ ∈ CondIndepNullSet E_A E_B E_C ↔
      IsProbabilityMeasure μ ∧
        SubsigmaCondIndep (mC.comap fun v : E_A × E_B × E_C ↦ v.2.2)
          (mA.comap Prod.fst) (mB.comap fun v : E_A × E_B × E_C ↦ v.2.1) μ :=
  Iff.rfl

private abbrev CondIndepPiGen.{u} (E_A : Type u) [MeasurableSpace E_A]
    [MeasurableSpace.CountablyGenerated E_A] : Type u :=
  {s : Set E_A // s ∈ generatePiSystem (MeasurableSpace.countableGeneratingSet E_A)}

private lemma countable_condIndepPiGen.{u} (E_A : Type u) [MeasurableSpace E_A]
    [MeasurableSpace.CountablyGenerated E_A] :
    Countable (CondIndepPiGen.{u} E_A) :=
  (countable_generatePiSystem
    (MeasurableSpace.countable_countableGeneratingSet (α := E_A))).to_subtype

private lemma measurableSet_condIndepPiGen {E_A : Type*} [mA : MeasurableSpace E_A]
    [MeasurableSpace.CountablyGenerated E_A] (a : CondIndepPiGen E_A) :
    MeasurableSet (a : Set E_A) := by
  have hgen : MeasurableSpace.generateFrom
      (generatePiSystem (MeasurableSpace.countableGeneratingSet E_A)) = mA := by
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hm : MeasurableSet[MeasurableSpace.generateFrom
      (generatePiSystem (MeasurableSpace.countableGeneratingSet E_A))] (a : Set E_A) :=
    MeasurableSpace.measurableSet_generateFrom a.2
  rwa [hgen] at hm

private noncomputable def condIndepDiffSet {𝒲 E E_A E_B E_C : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace E] [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_B]
    [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) (pA : E → E_A) (pB : E → E_B) (pC : E → E_C)
    (ab : CondIndepPiGen E_A × CondIndepPiGen E_B) : Set (𝒲 × E) :=
  let fA : E → ℝ := (pA ⁻¹' (ab.1 : Set E_A)).indicator (fun _ ↦ 1)
  let fB : E → ℝ := (pB ⁻¹' (ab.2 : Set E_B)).indicator (fun _ ↦ 1)
  let fAB : E → ℝ := ((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator (fun _ ↦ 1)
  {p | Function.uncurry (condExpKernelVersion κ pC fAB) (p.1, pC p.2) ≠
    Function.uncurry (condExpKernelVersion κ pC fA) (p.1, pC p.2) *
      Function.uncurry (condExpKernelVersion κ pC fB) (p.1, pC p.2)}

private lemma measurableSet_condIndepDiffSet
    {𝒲 E E_A E_B E_C : Type*} [MeasurableSpace 𝒲] [MeasurableSpace E]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_B]
    [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    (ab : CondIndepPiGen E_A × CondIndepPiGen E_B) :
    MeasurableSet (condIndepDiffSet κ pA pB pC ab) := by
  have hfA_meas : Measurable ((pA ⁻¹' (ab.1 : Set E_A)).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hpA (measurableSet_condIndepPiGen ab.1))
  have hfB_meas : Measurable ((pB ⁻¹' (ab.2 : Set E_B)).indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (hpB (measurableSet_condIndepPiGen ab.2))
  have hfAB_meas :
      Measurable (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator
        (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator
      ((hpA (measurableSet_condIndepPiGen ab.1)).inter (hpB (measurableSet_condIndepPiGen ab.2)))
  have hL : Measurable fun p : 𝒲 × E ↦
      Function.uncurry (condExpKernelVersion κ pC
        (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator (fun _ ↦ (1 : ℝ))))
        (p.1, pC p.2) :=
    (measurable_uncurry_condExpKernelVersion κ hpC hfAB_meas).comp
      (measurable_fst.prodMk (hpC.comp measurable_snd))
  have hR : Measurable fun p : 𝒲 × E ↦
      Function.uncurry (condExpKernelVersion κ pC
        ((pA ⁻¹' (ab.1 : Set E_A)).indicator (fun _ ↦ (1 : ℝ)))) (p.1, pC p.2) *
      Function.uncurry (condExpKernelVersion κ pC
        ((pB ⁻¹' (ab.2 : Set E_B)).indicator (fun _ ↦ (1 : ℝ)))) (p.1, pC p.2) :=
    ((measurable_uncurry_condExpKernelVersion κ hpC hfA_meas).comp
      (measurable_fst.prodMk (hpC.comp measurable_snd))).mul
      ((measurable_uncurry_condExpKernelVersion κ hpC hfB_meas).comp
        (measurable_fst.prodMk (hpC.comp measurable_snd)))
  exact (measurableSet_eq_fun hL hR).compl

private lemma mem_condIndepProjNullSet_iff_condIndepDiffSet
    {𝒲 E E_A E_B E_C : Type*} [MeasurableSpace 𝒲] [mE : MeasurableSpace E]
    [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_B]
    [MeasurableSpace.CountablyGenerated E_C]
    (κ : Kernel 𝒲 E) [IsMarkovKernel κ] {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC) (w : 𝒲) :
    κ w ∈ CondIndepProjNullSet pA pB pC ↔
      ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
        κ w {v | (w, v) ∈ condIndepDiffSet κ pA pB pC ab} = 0 := by
  let PA : Set (Set E_A) := generatePiSystem (MeasurableSpace.countableGeneratingSet E_A)
  let PB : Set (Set E_B) := generatePiSystem (MeasurableSpace.countableGeneratingSet E_B)
  have hPA_pi : IsPiSystem PA := isPiSystem_generatePiSystem _
  have hPB_pi : IsPiSystem PB := isPiSystem_generatePiSystem _
  have hPA_gen : MeasurableSpace.generateFrom PA = mA := by
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hPB_gen : MeasurableSpace.generateFrom PB = mB := by
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  let QA : Set (Set E) := Set.preimage pA '' PA
  let QB : Set (Set E) := Set.preimage pB '' PB
  have hQA_eq : mA.comap pA = MeasurableSpace.generateFrom QA := by
    conv_lhs => rw [← hPA_gen]
    exact MeasurableSpace.comap_generateFrom
  have hQB_eq : mB.comap pB = MeasurableSpace.generateFrom QB := by
    conv_lhs => rw [← hPB_gen]
    exact MeasurableSpace.comap_generateFrom
  rw [mem_condIndepProjNullSet_iff]
  have hw_prob : IsProbabilityMeasure (κ w) := inferInstance
  rw [and_iff_right hw_prob,
    subsigmaCondIndep_generateFrom_piSystem_iff hpC.comap_le hpA.comap_le hpB.comap_le
      hQA_eq (hPA_pi.comap pA) hQB_eq (hPB_pi.comap pB)]
  have h_bdd : ∀ {h : E → ℝ}, Measurable h → (∀ e, ‖h e‖ ≤ 1) → Integrable h (κ w) :=
    fun hh hbd ↦ Integrable.mono' (integrable_const 1) hh.aestronglyMeasurable
      (Eventually.of_forall hbd)
  have hfA_int : ∀ a : CondIndepPiGen E_A,
      Integrable ((pA ⁻¹' (a : Set E_A)).indicator (fun _ ↦ (1 : ℝ))) (κ w) := fun a ↦
    h_bdd (measurable_const.indicator (hpA (measurableSet_condIndepPiGen a))) fun e ↦ by
      by_cases h : e ∈ pA ⁻¹' (a : Set E_A) <;> simp [h]
  have hfB_int : ∀ b : CondIndepPiGen E_B,
      Integrable ((pB ⁻¹' (b : Set E_B)).indicator (fun _ ↦ (1 : ℝ))) (κ w) := fun b ↦
    h_bdd (measurable_const.indicator (hpB (measurableSet_condIndepPiGen b))) fun e ↦ by
      by_cases h : e ∈ pB ⁻¹' (b : Set E_B) <;> simp [h]
  have hfAB_int : ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
      Integrable (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator
        (fun _ ↦ (1 : ℝ))) (κ w) := fun ab ↦
    h_bdd (measurable_const.indicator ((hpA (measurableSet_condIndepPiGen ab.1)).inter
      (hpB (measurableSet_condIndepPiGen ab.2)))) fun e ↦ by
      by_cases h : e ∈ (pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B)) <;> simp [h]
  constructor
  · intro h ab
    have h_ce := h _ ⟨ab.1.1, ab.1.2, rfl⟩ _ ⟨ab.2.1, ab.2.2, rfl⟩
    have h1 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfA_int ab.1)
    have h2 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfB_int ab.2)
    have h12 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfAB_int ab)
    change (κ w) {v | ¬ _ = _ * _} = 0
    rw [← ae_iff]
    filter_upwards [h_ce, h1, h2, h12] with v hv hv1 hv2 hv12
    change condExpKernelVersion κ pC
        (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator (fun _ ↦ (1 : ℝ)))
        w (pC v) =
      condExpKernelVersion κ pC ((pA ⁻¹' (ab.1 : Set E_A)).indicator (fun _ ↦ (1 : ℝ)))
        w (pC v) *
      condExpKernelVersion κ pC ((pB ⁻¹' (ab.2 : Set E_B)).indicator (fun _ ↦ (1 : ℝ)))
        w (pC v)
    rw [← hv12, ← hv1, ← hv2]; exact hv
  · intro h t₁ ht₁ t₂ ht₂
    rcases ht₁ with ⟨a, ha, rfl⟩
    rcases ht₂ with ⟨b, hb, rfl⟩
    have h0 := h (⟨a, ha⟩, ⟨b, hb⟩)
    change (κ w) {v | ¬ _ = _ * _} = 0 at h0
    rw [← ae_iff] at h0
    have h1 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfA_int ⟨a, ha⟩)
    have h2 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfB_int ⟨b, hb⟩)
    have h12 := condExp_ae_eq_condExpKernelVersion κ hpC w (hfAB_int (⟨a, ha⟩, ⟨b, hb⟩))
    filter_upwards [h0, h1, h2, h12] with v hv hv1 hv2 hv12
    have hv' : condExpKernelVersion κ pC
        (((pA ⁻¹' a) ∩ (pB ⁻¹' b)).indicator (fun _ ↦ (1 : ℝ))) w (pC v) =
      condExpKernelVersion κ pC ((pA ⁻¹' a).indicator (fun _ ↦ (1 : ℝ))) w (pC v) *
      condExpKernelVersion κ pC ((pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ))) w (pC v) := hv
    have heq12 : (κ w)[(pA ⁻¹' a ∩ pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] v =
        condExpKernelVersion κ pC
          (((pA ⁻¹' a) ∩ (pB ⁻¹' b)).indicator (fun _ ↦ (1 : ℝ))) w (pC v) := hv12
    have heq1 : (κ w)[(pA ⁻¹' a).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] v =
        condExpKernelVersion κ pC ((pA ⁻¹' a).indicator (fun _ ↦ (1 : ℝ))) w (pC v) := hv1
    have heq2 : (κ w)[(pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) | mC.comap pC] v =
        condExpKernelVersion κ pC ((pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ))) w (pC v) := hv2
    simp only [Pi.mul_apply, heq12, heq1, heq2, hv']

private lemma subsigmaCondIndep_iff_forall_condIndepDiffSet
    {Ω 𝒲 E E_A E_B E_C : Type*} [mΩ : MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [MeasurableSpace E] [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B]
    [mC : MeasurableSpace E_C] [MeasurableSpace.CountablyGenerated E_A]
    [MeasurableSpace.CountablyGenerated E_B] [MeasurableSpace.CountablyGenerated E_C]
    {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 E} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P) :
    SubsigmaCondIndep (mC.comap (pC ∘ V) ⊔ m𝒲.comap W)
        (mA.comap (pA ∘ V)) (mB.comap (pB ∘ V)) P ↔
      ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
        P {ω | (W ω, V ω) ∈ condIndepDiffSet κ pA pB pC ab} = 0 := by
  let PA : Set (Set E_A) := generatePiSystem (MeasurableSpace.countableGeneratingSet E_A)
  let PB : Set (Set E_B) := generatePiSystem (MeasurableSpace.countableGeneratingSet E_B)
  have hPA_pi : IsPiSystem PA := isPiSystem_generatePiSystem _
  have hPB_pi : IsPiSystem PB := isPiSystem_generatePiSystem _
  have hPA_gen : MeasurableSpace.generateFrom PA = mA := by
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  have hPB_gen : MeasurableSpace.generateFrom PB = mB := by
    rw [generateFrom_generatePiSystem_eq, MeasurableSpace.generateFrom_countableGeneratingSet]
  let QAΩ : Set (Set Ω) := Set.preimage (pA ∘ V) '' PA
  let QBΩ : Set (Set Ω) := Set.preimage (pB ∘ V) '' PB
  have hQAΩ_eq : mA.comap (pA ∘ V) = MeasurableSpace.generateFrom QAΩ := by
    conv_lhs => rw [← hPA_gen]
    exact MeasurableSpace.comap_generateFrom
  have hQBΩ_eq : mB.comap (pB ∘ V) = MeasurableSpace.generateFrom QBΩ := by
    conv_lhs => rw [← hPB_gen]
    exact MeasurableSpace.comap_generateFrom
  have hm_le : mC.comap (pC ∘ V) ⊔ m𝒲.comap W ≤ mΩ :=
    sup_le (hpC.comp hV).comap_le hW.comap_le
  rw [subsigmaCondIndep_generateFrom_piSystem_iff hm_le (hpA.comp hV).comap_le
    (hpB.comp hV).comap_le hQAΩ_eq (hPA_pi.comap (pA ∘ V)) hQBΩ_eq (hPB_pi.comap (pB ∘ V))]
  have h_bddP : ∀ {h : E → ℝ}, Measurable h → (∀ e, ‖h e‖ ≤ 1) →
      Integrable (fun ω ↦ h (V ω)) P :=
    fun hh hbd ↦ Integrable.mono' (integrable_const 1) (hh.comp hV).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ hbd (V ω))
  have hfA_meas : ∀ a : CondIndepPiGen E_A,
      Measurable ((pA ⁻¹' (a : Set E_A)).indicator (fun _ ↦ (1 : ℝ))) := fun a ↦
    measurable_const.indicator (hpA (measurableSet_condIndepPiGen a))
  have hfB_meas : ∀ b : CondIndepPiGen E_B,
      Measurable ((pB ⁻¹' (b : Set E_B)).indicator (fun _ ↦ (1 : ℝ))) := fun b ↦
    measurable_const.indicator (hpB (measurableSet_condIndepPiGen b))
  have hfAB_meas : ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
      Measurable (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator
        (fun _ ↦ (1 : ℝ))) := fun ab ↦
    measurable_const.indicator
      ((hpA (measurableSet_condIndepPiGen ab.1)).inter (hpB (measurableSet_condIndepPiGen ab.2)))
  have hfA_intP : ∀ a : CondIndepPiGen E_A,
      Integrable (fun ω ↦ (pA ⁻¹' (a : Set E_A)).indicator (fun _ ↦ (1 : ℝ)) (V ω)) P := fun a ↦
    h_bddP (hfA_meas a) fun e ↦ by by_cases h : e ∈ pA ⁻¹' (a : Set E_A) <;> simp [h]
  have hfB_intP : ∀ b : CondIndepPiGen E_B,
      Integrable (fun ω ↦ (pB ⁻¹' (b : Set E_B)).indicator (fun _ ↦ (1 : ℝ)) (V ω)) P := fun b ↦
    h_bddP (hfB_meas b) fun e ↦ by by_cases h : e ∈ pB ⁻¹' (b : Set E_B) <;> simp [h]
  have hfAB_intP : ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
      Integrable (fun ω ↦ ((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator
        (fun _ ↦ (1 : ℝ)) (V ω)) P := fun ab ↦
    h_bddP (hfAB_meas ab) fun e ↦ by
      by_cases h : e ∈ (pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B)) <;> simp [h]
  constructor
  · intro h ab
    have h_ce := h _ ⟨ab.1.1, ab.1.2, rfl⟩ _ ⟨ab.2.1, ab.2.2, rfl⟩
    have h1 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfA_meas ab.1) (hfA_intP ab.1)
    have h2 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfB_meas ab.2) (hfB_intP ab.2)
    have h12 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfAB_meas ab) (hfAB_intP ab)
    change P {ω | ¬ _ = _ * _} = 0
    rw [← ae_iff]
    filter_upwards [h_ce, h1, h2, h12] with ω hω hω1 hω2 hω12
    change condExpKernelVersion κ pC
        (((pA ⁻¹' (ab.1 : Set E_A)) ∩ (pB ⁻¹' (ab.2 : Set E_B))).indicator (fun _ ↦ (1 : ℝ)))
        (W ω) (pC (V ω)) =
      condExpKernelVersion κ pC ((pA ⁻¹' (ab.1 : Set E_A)).indicator (fun _ ↦ (1 : ℝ)))
        (W ω) (pC (V ω)) *
      condExpKernelVersion κ pC ((pB ⁻¹' (ab.2 : Set E_B)).indicator (fun _ ↦ (1 : ℝ)))
        (W ω) (pC (V ω))
    rw [← hω12, ← hω1, ← hω2]; exact hω
  · intro h t₁ ht₁ t₂ ht₂
    rcases ht₁ with ⟨a, ha, rfl⟩
    rcases ht₂ with ⟨b, hb, rfl⟩
    have h0 := h (⟨a, ha⟩, ⟨b, hb⟩)
    change P {ω | ¬ _ = _ * _} = 0 at h0
    rw [← ae_iff] at h0
    have h1 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfA_meas ⟨a, ha⟩) (hfA_intP ⟨a, ha⟩)
    have h2 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfB_meas ⟨b, hb⟩) (hfB_intP ⟨b, hb⟩)
    have h12 := condExp_hasCondDistrib_ae_eq_condExpKernelVersion hpC hV hW hκ
      (hfAB_meas (⟨a, ha⟩, ⟨b, hb⟩)) (hfAB_intP (⟨a, ha⟩, ⟨b, hb⟩))
    filter_upwards [h0, h1, h2, h12] with ω hω hω1 hω2 hω12
    have hω' : condExpKernelVersion κ pC
        (((pA ⁻¹' a) ∩ (pB ⁻¹' b)).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) =
      condExpKernelVersion κ pC ((pA ⁻¹' a).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) *
      condExpKernelVersion κ pC ((pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) := hω
    have heq12 : P[((pA ∘ V) ⁻¹' a ∩ (pB ∘ V) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) |
        mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ω =
        condExpKernelVersion κ pC
          (((pA ⁻¹' a) ∩ (pB ⁻¹' b)).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) := hω12
    have heq1 : P[((pA ∘ V) ⁻¹' a).indicator (fun _ ↦ (1 : ℝ)) |
        mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ω =
        condExpKernelVersion κ pC ((pA ⁻¹' a).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) := hω1
    have heq2 : P[((pB ∘ V) ⁻¹' b).indicator (fun _ ↦ (1 : ℝ)) |
        mC.comap (pC ∘ V) ⊔ m𝒲.comap W] ω =
        condExpKernelVersion κ pC ((pB ⁻¹' b).indicator (fun _ ↦ (1 : ℝ))) (W ω) (pC (V ω)) := hω2
    simp only [Pi.mul_apply, heq12, heq1, heq2, hω']

/-- Measurability of the fiber conditional independence locus `{w | κ w ∈ CondIndepProjNullSet}`
for arbitrary `(𝒲, 𝒢)` and countably generated target factors. -/
theorem measurableSet_condIndepProjNullSet
    {𝒲 E E_A E_B E_C : Type*} [MeasurableSpace 𝒲] [MeasurableSpace E]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [MeasurableSpace.CountablyGenerated E_A] [MeasurableSpace.CountablyGenerated E_B]
    [MeasurableSpace.CountablyGenerated E_C]
    {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    (κ : Kernel 𝒲 E) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ CondIndepProjNullSet pA pB pC} := by
  have : Countable (CondIndepPiGen E_A) := countable_condIndepPiGen E_A
  have : Countable (CondIndepPiGen E_B) := countable_condIndepPiGen E_B
  have h_eq : {w : 𝒲 | κ w ∈ CondIndepProjNullSet pA pB pC} =
      ⋂ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
        {w : 𝒲 | κ w {v | (w, v) ∈ condIndepDiffSet κ pA pB pC ab} = 0} := by
    ext w
    rw [Set.mem_ofPred_eq, Set.mem_iInter]
    exact mem_condIndepProjNullSet_iff_condIndepDiffSet κ hpA hpB hpC w
  rw [h_eq]
  exact MeasurableSet.iInter fun ab ↦
    (Kernel.measurable_kernel_prodMk_left
      (measurableSet_condIndepDiffSet κ hpA hpB hpC ab)) (measurableSet_singleton 0)

/-- Projection-general disintegration of conditional independence: for arbitrary `(𝒲, 𝒢)` and
countably generated target factors, `pA ∘ V ⊥ pB ∘ V | (pC ∘ V, W)` holds under `P` if and only if
`κ w ∈ CondIndepProjNullSet pA pB pC` for `(P.map W)`-a.e. `w`. -/
theorem disintCondIndepNull_of_proj
    {Ω 𝒲 E E_A E_B E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [MeasurableSpace E] [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B]
    [mC : MeasurableSpace E_C] [MeasurableSpace.CountablyGenerated E_A]
    [MeasurableSpace.CountablyGenerated E_B] [MeasurableSpace.CountablyGenerated E_C]
    {pA : E → E_A} {pB : E → E_B} {pC : E → E_C}
    (hpA : Measurable pA) (hpB : Measurable pB) (hpC : Measurable pC)
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 E} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P) :
    SubsigmaCondIndep (mC.comap (pC ∘ V) ⊔ m𝒲.comap W)
        (mA.comap (pA ∘ V)) (mB.comap (pB ∘ V)) P ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondIndepProjNullSet pA pB pC := by
  have : Countable (CondIndepPiGen E_A) := countable_condIndepPiGen E_A
  have : Countable (CondIndepPiGen E_B) := countable_condIndepPiGen E_B
  rw [subsigmaCondIndep_iff_forall_condIndepDiffSet hpA hpB hpC hV hW hκ]
  have h_zero_iff : ∀ ab : CondIndepPiGen E_A × CondIndepPiGen E_B,
      P {ω | (W ω, V ω) ∈ condIndepDiffSet κ pA pB pC ab} = 0 ↔
        ∀ᵐ w ∂(P.map W), κ w {v | (w, v) ∈ condIndepDiffSet κ pA pB pC ab} = 0 := fun ab ↦ by
    have hN := measurableSet_condIndepDiffSet κ hpA hpB hpC ab
    have h_meas_eq : P {ω | (W ω, V ω) ∈ condIndepDiffSet κ pA pB pC ab} =
        ∫⁻ w, κ w (Prod.mk w ⁻¹' condIndepDiffSet κ pA pB pC ab) ∂(P.map W) := by
      change P ((fun ω ↦ (W ω, V ω)) ⁻¹' condIndepDiffSet κ pA pB pC ab) = _
      rw [← Measure.map_apply (hW.prodMk hV) hN, hκ.map_eq, Measure.compProd_apply hN]
    change P {ω | (W ω, V ω) ∈ condIndepDiffSet κ pA pB pC ab} = 0 ↔
        ∀ᵐ w ∂(P.map W), κ w (Prod.mk w ⁻¹' condIndepDiffSet κ pA pB pC ab) = 0
    rw [h_meas_eq, lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hN)]
    rfl
  simp_rw [h_zero_iff]
  rw [← ae_all_iff]
  exact eventually_congr (Eventually.of_forall fun w ↦
    (mem_condIndepProjNullSet_iff_condIndepDiffSet κ hpA hpB hpC w).symm)

/-- **Lemma 17 (`lem:disintegration-general`, measurability)**: for standard Borel spaces
`E_A, E_B, E_C` and an arbitrary measurable space `𝒲`, `{w : 𝒲 | κ w ∈ CondIndepNullSet}` is
measurable in `𝒲`. -/
theorem measurableSet_condIndepNullSet
    {𝒲 E_A E_B E_C : Type*} [MeasurableSpace 𝒲]
    [MeasurableSpace E_A] [MeasurableSpace E_B] [MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_B] [StandardBorelSpace E_C]
    (κ : Kernel 𝒲 (E_A × E_B × E_C)) [IsMarkovKernel κ] :
    MeasurableSet {w : 𝒲 | κ w ∈ CondIndepNullSet E_A E_B E_C} :=
  measurableSet_condIndepProjNullSet measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) κ

/-- **Lemma 17 (`lem:disintegration-general`, disintegration)**: for standard Borel spaces
`E_A, E_B, E_C` and an arbitrary measurable space `(𝒲, 𝒢)`, if `κ` is a regular conditional
distribution of `V = (A, B, C)` given `W` under `P`, then `A ⊥ B | (C, W)` under `P` if and only if
`κ w ∈ CondIndepNullSet E_A E_B E_C` for `(P.map W)`-a.e. `w`. -/
theorem disintCondIndepNull
    {Ω 𝒲 E_A E_B E_C : Type*} [MeasurableSpace Ω] [m𝒲 : MeasurableSpace 𝒲]
    [mA : MeasurableSpace E_A] [mB : MeasurableSpace E_B] [mC : MeasurableSpace E_C]
    [StandardBorelSpace E_A] [StandardBorelSpace E_B] [StandardBorelSpace E_C]
    {P : Measure Ω} [IsFiniteMeasure P] {V : Ω → E_A × E_B × E_C} {W : Ω → 𝒲}
    {κ : Kernel 𝒲 (E_A × E_B × E_C)} [IsMarkovKernel κ]
    (hV : Measurable V) (hW : Measurable W) (hκ : HasCondDistrib V W κ P) :
    SubsigmaCondIndep (mC.comap (fun ω ↦ (V ω).2.2) ⊔ m𝒲.comap W)
        (mA.comap (fun ω ↦ (V ω).1)) (mB.comap (fun ω ↦ (V ω).2.1)) P ↔
      ∀ᵐ w ∂(P.map W), κ w ∈ CondIndepNullSet E_A E_B E_C :=
  disintCondIndepNull_of_proj measurable_fst
    (measurable_fst.comp measurable_snd) (measurable_snd.comp measurable_snd) hV hW hκ

end CondIndepDisintegration

end Papers.arxiv_2609_00946

