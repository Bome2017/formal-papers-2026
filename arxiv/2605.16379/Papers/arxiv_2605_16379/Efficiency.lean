module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanyu Li, Zhengqi Sun, Xiaotie Deng, "An
   Information-Theoretic Criterion for Efficient Data Synthesis", arXiv:2605.16379 (v1),
   https://arxiv.org/abs/2605.16379v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_16379.Defs
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Information Injection Efficiency

Formalization of Section 4 (*Information Injection Efficiency*) of Hanyu Li, Zhengqi Sun, and
Xiaotie Deng, *An Information-Theoretic Criterion for Efficient Data Synthesis*
(`arXiv:2605.16379v1`).

## Main declarations

- Quotient factoring: `TaskRelevantPartition.IsCompatibleWith.exists_quotient_eval`,
  `isPiMeasurableSignal_of_comp_quotientRV`.
- Decomposition:
  `condMutualInfoRV_eq_quotient_add_within`, `condMutualInfoRV_quotient_le`,
  `condMutualInfoRV_quotient_ne_top`, `condMutualInfoRV_within_eq_zero_of_isPiMeasurable`,
  `taskRelevantEfficiency_mem_Icc`, `taskRelevantEfficiency_eq_one_iff_within_eq_zero`,
  `taskRelevantEfficiency_eq_one_iff_condIndepFun`, `IsPiMeasurableSignal.condMutualInfoRV_ne_top`,
  `IsPiMeasurableSignal.taskRelevantEfficiency_eq_one`.
- Meta-level: `toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal`,
  `sampleCondMutualInfo_comp_ae_eq_shannonEntropyReal`, `isPiMeasurableSignal_highMetaSignal`,
  `highMetaSignal_taskRelevantEfficiency_eq_one`, `condMutualInfoRV_highMetaSignal_le_log_two`,
  `shannonEntropyReal_le_log_card_finset`, `shannonEntropyReal_uniform_finset`,
  `shannonEntropyRVReal_lowMetaSignal_uniform`, `tendsto_binEntropy_inv_atTop`,
  `lowMetaSignal_within_class_efficiency_eq_zero`.
- Diversity & witnesses: `condMutualInfoRV_quotient_repeated_eq_zero`,
  `condMutualInfoRV_quotient_repeated_eq_zero_of_piMeasurable`,
  `condMutualInfoRV_quotient_fresh_le_shannonEntropy`,
  `condMutualInfoRV_quotient_fresh_le_log_card`, `exists_efficiency_strict_between_witness`,
  `exists_reward_hacking_coarser_partition_witness`,
  `exists_lowMetaSignal_within_class_efficiency_witness`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_16379

section QuotientFactoring

/-- A criterion compatible with `π` (`[Nonempty E]`) factors through `π.quotientIndex`. -/
theorem TaskRelevantPartition.IsCompatibleWith.exists_quotient_eval {𝒴 E : Type*}
    [MeasurableSpace 𝒴] [Nonempty E] {K : ℕ} {π : TaskRelevantPartition 𝒴 K} {eval : 𝒴 → E}
    (hcompat : π.IsCompatibleWith eval) :
    ∃ f : Fin K → E, ∀ y : 𝒴, eval y = f (π.quotientIndex y) := by
  classical
  refine ⟨fun k ↦ if h : ∃ y : 𝒴, y ∈ π.blocks k then eval h.choose else Classical.arbitrary E,
    fun y ↦ ?_⟩
  have hmem : ∃ y' : 𝒴, y' ∈ π.blocks (π.quotientIndex y) := ⟨y, π.mem_block_quotientIndex y⟩
  rw [TaskRelevantPartition.isCompatibleWith_def] at hcompat; dsimp only; split_ifs
  exact hcompat (π.quotientIndex y) y (π.mem_block_quotientIndex y) hmem.choose hmem.choose_spec

/-- A signal factoring measurably through `(Q, [Y]_π)` is `π`-measurable. -/
theorem isPiMeasurableSignal_of_comp_quotientRV {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace 𝒬]
    [MeasurableSpace 𝒴] [MeasurableSpace 𝒮] {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Q : Ω → 𝒬} {Y : Ω → 𝒴} {S : Ω → 𝒮} (g : 𝒬 × Fin K → 𝒮) (hg : Measurable g)
    (hS : ∀ ω : Ω, S ω = g (Q ω, π.quotientRV Y ω)) :
    IsPiMeasurableSignal π Q Y S :=
  (isPiMeasurableSignal_iff π Q Y S).mpr ⟨g, hg, hS⟩

end QuotientFactoring

section InformationDecomposition

variable {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒬]
  [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
  [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]

omit [StandardBorelSpace 𝒴] [Nonempty 𝒴] [StandardBorelSpace 𝒮] [Nonempty 𝒮] in
private lemma aemeasurable_of_isPiMeasurable {K : ℕ} {π : TaskRelevantPartition 𝒴 K}
    {Q : Ω → 𝒬} {Y : Ω → 𝒴} {S : Ω → 𝒮} {P : Measure Ω}
    (hPi : IsPiMeasurableSignal π Q Y S) (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) :
    AEMeasurable S P := by
  obtain ⟨g, hg, hS⟩ := (isPiMeasurableSignal_iff π Q Y S).mp hPi
  rw [show S = fun ω ↦ g (Q ω, π.quotientRV Y ω) from funext hS]
  exact hg.comp_aemeasurable (hQ.prodMk (π.aemeasurable_quotientRV hY))

/-- **Information Decomposition Theorem**:
$I(Y; S \mid Q) = I([Y]_\pi; S \mid Q) + I(Y; S \mid [Y]_\pi, Q)$. -/
theorem condMutualInfoRV_eq_quotient_add_within {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hS : AEMeasurable S P) (hQ : AEMeasurable Q P) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV Y S Q P =
      condMutualInfoRV (π.quotientRV Y) S Q P +
        condMutualInfoRV Y S (fun ω ↦ (π.quotientRV Y ω, Q ω)) P := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  have hqY : AEMeasurable (π.quotientRV Y) P := π.aemeasurable_quotientRV hY
  have hpair : condMutualInfoRV Y S Q P =
      condMutualInfoRV (fun ω ↦ (π.quotientRV Y ω, Y ω)) S Q P := by
    refine le_antisymm ?_ ?_
    · simpa using condMutualInfoRV_comp_left_le (hqY.prodMk hY) hS hQ
        (measurable_snd.comp measurable_fst)
    · simpa [TaskRelevantPartition.quotientRV_apply] using condMutualInfoRV_comp_left_le hY hS hQ
        ((π.measurable_quotientIndex.comp measurable_fst).prodMk measurable_fst)
  rw [hpair, condMutualInfoRV_comm (hqY.prodMk hY) hS hQ,
    condMutualInfoRV_prod_right_eq_add hS hqY hY hQ,
    condMutualInfoRV_comm hS hqY hQ, condMutualInfoRV_comm hS hY (hqY.prodMk hQ)]

/-- Data-processing upper bound: $I([Y]_\pi; S \mid Q) \le I(Y; S \mid Q)$. -/
theorem condMutualInfoRV_quotient_le {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hS : AEMeasurable S P) (hQ : AEMeasurable Q P) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) S Q P ≤ condMutualInfoRV Y S Q P := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  simpa [TaskRelevantPartition.quotientRV_def, Function.comp_def] using
    condMutualInfoRV_comp_left_le hY hS hQ (π.measurable_quotientIndex.comp measurable_fst)

omit [StandardBorelSpace 𝒴] in
/-- Task-relevant conditional mutual information $I([Y]_\pi; S \mid Q)$ is always finite. -/
theorem condMutualInfoRV_quotient_ne_top {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hS : AEMeasurable S P) (hQ : AEMeasurable Q P) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) S Q P ≠ ∞ := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩; dsimp only
  rw [condMutualInfoRV_comm (π.aemeasurable_quotientRV hY) hS hQ]
  exact condMutualInfoRV_ne_top_of_finite_right S (π.quotientRV Y) Q P

/-- For any `π`-measurable signal `S`, within-class CMI $I(Y; S \mid [Y]_\pi, Q)$ vanishes. -/
theorem condMutualInfoRV_within_eq_zero_of_isPiMeasurable {K : ℕ} {π : TaskRelevantPartition 𝒴 K}
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsFiniteMeasure P]
    (hPi : IsPiMeasurableSignal π Q Y S) (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) :
    condMutualInfoRV Y S (fun ω ↦ (π.quotientRV Y ω, Q ω)) P = 0 := by
  obtain ⟨g, hg, hS⟩ := (isPiMeasurableSignal_iff π Q Y S).mp hPi
  let φ : Bool × (Fin K × 𝒬) → 𝒮 := fun p ↦ g (p.2.2, p.2.1)
  have hφ : Measurable φ := hg.comp (measurable_snd.snd.prodMk measurable_snd.fst)
  have hle := condMutualInfoRV_comp_right_le hY (aemeasurable_const (b := true))
    ((π.aemeasurable_quotientRV hY).prodMk hQ) hφ
  have hSeq : (fun ω ↦ φ (true, (π.quotientRV Y ω, Q ω))) = S := funext fun ω ↦ (hS ω).symm
  rw [hSeq, condMutualInfoRV_const_right (true : Bool) hY
    ((π.aemeasurable_quotientRV hY).prodMk hQ)] at hle
  exact le_zero_iff.mp hle

/-- **Decomposition Theorem, Part (i)**: whenever $0 < I(Y; S \mid Q) < \infty$,
$\eta_\pi(S) \in [0, 1]$. -/
theorem taskRelevantEfficiency_mem_Icc {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hS : AEMeasurable S P) (hQ : AEMeasurable Q P)
    (hpos : 0 < condMutualInfoRV Y S Q P) (hfin : condMutualInfoRV Y S Q P ≠ ∞) :
    0 ≤ taskRelevantEfficiency π Y S Q P ∧ taskRelevantEfficiency π Y S Q P ≤ 1 := by
  have hden_pos : 0 < (condMutualInfoRV Y S Q P).toReal := ENNReal.toReal_pos hpos.ne' hfin
  rw [taskRelevantEfficiency_def]
  exact ⟨div_nonneg ENNReal.toReal_nonneg hden_pos.le,
    div_le_one_of_le₀ (ENNReal.toReal_mono hfin (condMutualInfoRV_quotient_le π hY hS hQ))
      hden_pos.le⟩

/-- Under $I(Y; S \mid Q) > 0$, $\eta_\pi(S) = 1 \iff I(Y; S \mid [Y]_\pi, Q) = 0$. -/
theorem taskRelevantEfficiency_eq_one_iff_within_eq_zero {K : ℕ} (π : TaskRelevantPartition 𝒴 K)
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hS : AEMeasurable S P) (hQ : AEMeasurable Q P)
    (hpos : 0 < condMutualInfoRV Y S Q P) :
    taskRelevantEfficiency π Y S Q P = 1 ↔
      condMutualInfoRV Y S (fun ω ↦ (π.quotientRV Y ω, Q ω)) P = 0 := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  have hdecomp := condMutualInfoRV_eq_quotient_add_within π hY hS hQ; dsimp only at hdecomp
  have hqfin := condMutualInfoRV_quotient_ne_top π hY hS hQ; rw [taskRelevantEfficiency_def]
  by_cases htop : condMutualInfoRV Y S Q P = ∞
  · refine iff_of_false (by simp [htop]) fun hz ↦ ?_
    rw [hz, add_zero] at hdecomp; exact hqfin (hdecomp.symm.trans htop)
  · have hwfin : condMutualInfoRV Y S (fun ω ↦ (π.quotientRV Y ω, Q ω)) P ≠ ∞ :=
      ne_top_of_le_ne_top htop (hdecomp ▸ le_add_self)
    have hreal : (condMutualInfoRV Y S Q P).toReal =
        (condMutualInfoRV (π.quotientRV Y) S Q P).toReal +
          (condMutualInfoRV Y S (fun ω ↦ (π.quotientRV Y ω, Q ω)) P).toReal :=
      by rw [hdecomp, ENNReal.toReal_add hqfin hwfin]
    rw [div_eq_one_iff_eq (ENNReal.toReal_pos hpos.ne' htop).ne', hreal, eq_comm, add_eq_left,
      ENNReal.toReal_eq_zero_iff, or_iff_left hwfin]

/-- **Decomposition Theorem, Part (ii)**:
$\eta_\pi(S) = 1 \iff Y \perp\!\!\!\perp S \mid ([Y]_\pi, Q)$. -/
theorem taskRelevantEfficiency_eq_one_iff_condIndepFun [StandardBorelSpace Ω] {K : ℕ}
    (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : Measurable Y) (hS : Measurable S) (hQ : Measurable Q)
    (hpos : 0 < condMutualInfoRV Y S Q P) :
    taskRelevantEfficiency π Y S Q P = 1 ↔
      Y ⟂ᵢ[(fun ω ↦ (π.quotientRV Y ω, Q ω)), (π.measurable_quotientRV hY).prodMk hQ; P] S := by
  rw [taskRelevantEfficiency_eq_one_iff_within_eq_zero π hY.aemeasurable hS.aemeasurable
    hQ.aemeasurable hpos]
  exact condMutualInfoRV_eq_zero_iff_condIndepFun hY hS ((π.measurable_quotientRV hY).prodMk hQ)

/-- Every `π`-measurable signal `S` has finite total conditional mutual information. -/
theorem IsPiMeasurableSignal.condMutualInfoRV_ne_top {K : ℕ} {π : TaskRelevantPartition 𝒴 K}
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hPi : IsPiMeasurableSignal π Q Y S) (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) :
    condMutualInfoRV Y S Q P ≠ ∞ := by
  have hS := aemeasurable_of_isPiMeasurable hPi hY hQ
  have hdecomp := condMutualInfoRV_eq_quotient_add_within π hY hS hQ; dsimp only at hdecomp
  rw [hdecomp, condMutualInfoRV_within_eq_zero_of_isPiMeasurable hPi hY hQ, add_zero]
  exact condMutualInfoRV_quotient_ne_top π hY hS hQ

/-- **Decomposition Theorem, Part (iii)**: every `π`-measurable signal with $I(Y;S \mid Q) > 0$
achieves $\eta_\pi(S) = 1$. -/
theorem IsPiMeasurableSignal.taskRelevantEfficiency_eq_one {K : ℕ} {π : TaskRelevantPartition 𝒴 K}
    {Y : Ω → 𝒴} {S : Ω → 𝒮} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hPi : IsPiMeasurableSignal π Q Y S) (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P)
    (hpos : 0 < condMutualInfoRV Y S Q P) :
    taskRelevantEfficiency π Y S Q P = 1 :=
  (taskRelevantEfficiency_eq_one_iff_within_eq_zero π hY (aemeasurable_of_isPiMeasurable hPi hY hQ)
    hQ hpos).mpr (condMutualInfoRV_within_eq_zero_of_isPiMeasurable hPi hY hQ)

end InformationDecomposition

section MetaLevelComparison

/-- For a deterministic measurable function `f : 𝒴 → 𝒮` on finite discrete spaces,
$I(Y; f(Y)) = H(f(Y))$. -/
theorem toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal {𝒴 𝒮 : Type*}
    [Finite 𝒴] [MeasurableSpace 𝒴] [MeasurableSingletonClass 𝒴]
    [Fintype 𝒮] [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮]
    (μ : Measure 𝒴) [IsProbabilityMeasure μ] {f : 𝒴 → 𝒮} (hf : Measurable f) :
    (mutualInfoRV id f μ).toReal = shannonEntropyRVReal f μ := by
  have := Fintype.ofFinite 𝒴
  have hzero : condEntropyRVReal f id μ = 0 :=
    condEntropyRVReal_comp_self hf measurable_id.aemeasurable
  rw [mutualInfoRV_comm measurable_id.aemeasurable hf.aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal hf.aemeasurable measurable_id.aemeasurable,
    hzero, sub_zero]

private lemma condDistrib_comp_pair_ae_eq {Ω 𝒬 𝒴 α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    {Y : Ω → 𝒴} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) (F : 𝒬 × 𝒴 → α) (hF : Measurable F) :
    condDistrib (fun ω ↦ F (Q ω, Y ω)) Q P =ᵐ[P.map Q]
      fun q ↦ (condDistrib Y Q P q).map (fun y ↦ F (q, y)) := by
  let φ : 𝒬 × 𝒴 → 𝒬 × α := fun p ↦ (p.1, F p)
  have hφ : Measurable φ := measurable_fst.prodMk hF
  have hsec : ∀ q : 𝒬, Measurable (fun y : 𝒴 ↦ F (q, y)) :=
    fun q ↦ hF.comp (measurable_const.prodMk measurable_id)
  let κ : Kernel 𝒬 α :=
    { toFun := fun q ↦ (condDistrib Y Q P q).map (fun y ↦ F (q, y))
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        have heq : (fun q ↦ ((condDistrib Y Q P q).map (fun y ↦ F (q, y))) s) =
            fun q ↦ condDistrib Y Q P q {y : 𝒴 | (q, F (q, y)) ∈ Set.univ ×ˢ s} := by
          ext q; rw [Measure.map_apply (hsec q) hs]; congr 1; ext y; simp
        rw [heq]; exact Kernel.measurable_kernel_prodMk_left (hφ (MeasurableSet.univ.prod hs)) }
  have hinst : IsMarkovKernel κ := ⟨fun q ↦ ⟨by
    dsimp [κ]
    rw [Measure.map_apply (hsec q) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  have hcomp : P.map (fun ω ↦ (Q ω, F (Q ω, Y ω))) = (P.map Q) ⊗ₘ κ := by
    have hmap : P.map (fun ω ↦ (Q ω, F (Q ω, Y ω))) = (P.map (fun ω ↦ (Q ω, Y ω))).map φ := by
      rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hQ.prodMk hY)]; rfl
    rw [hmap, ← compProd_map_condDistrib hQ hY]; ext s hs
    rw [Measure.map_apply hφ hs, Measure.compProd_apply hs, Measure.compProd_apply (hφ hs)]
    refine lintegral_congr fun q ↦ ?_
    dsimp [κ]; rw [Measure.map_apply (hsec q) (measurable_prodMk_left hs)]; rfl
  exact condDistrib_ae_eq_of_measure_eq_compProd hQ (hF.comp_aemeasurable (hQ.prodMk hY)) hcomp

/-- Conditional deterministic mutual information equals conditional Shannon entropy
`P.map Q`-a.e.: for $S = g(Q, Y)$, $I_P(Y; S \mid Q = q) = H(S \mid Q = q)$. -/
theorem sampleCondMutualInfo_comp_ae_eq_shannonEntropyReal {Ω 𝒬 𝒴 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴]
    [Nonempty 𝒴] [Fintype 𝒮] [MeasurableSpace 𝒮] [MeasurableSingletonClass 𝒮] [Nonempty 𝒮]
    {Y : Ω → 𝒴} {Q : Ω → 𝒬} {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) (g : 𝒬 × 𝒴 → 𝒮) (hg : Measurable g) :
    ∀ᵐ q ∂(P.map Q),
      (sampleCondMutualInfo Y (fun ω ↦ g (Q ω, Y ω)) Q P q).toReal =
        shannonEntropyReal (condDistrib (fun ω ↦ g (Q ω, Y ω)) Q P q) := by
  have hae₁ := condDistrib_comp_pair_ae_eq hY hQ (fun p : 𝒬 × 𝒴 ↦ (p.2, g p))
    (measurable_snd.prodMk hg)
  filter_upwards [hae₁, condDistrib_comp_pair_ae_eq hY hQ g hg] with q hq₁ hq₂
  rw [sampleCondMutualInfo_def, hq₁, hq₂]
  set ν : Measure 𝒴 := condDistrib Y Q P q
  let h : 𝒴 → 𝒮 := fun y ↦ g (q, y)
  have hh : Measurable h := hg.comp (measurable_const.prodMk measurable_id)
  have hlow : mutualInfoRV h h ν ≤ mutualInfoRV id h ν :=
    mutualInfoRV_comp_le measurable_id.aemeasurable hh.aemeasurable hh measurable_id
  have hlow_eq : mutualInfoRV h h ν = ENNReal.ofReal (shannonEntropyRVReal h ν) := by
    have hself : condEntropyRVReal h h ν = 0 :=
      condEntropyRVReal_comp_self (g := id) measurable_id hh.aemeasurable
    have htr : (mutualInfoRV h h ν).toReal = shannonEntropyRVReal h ν := by
      rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hh.aemeasurable hh.aemeasurable,
        hself, sub_zero]
    rw [← htr, ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype h h ν)]
  have hhigh : mutualInfoRV id h ν ≤ ENNReal.ofReal (shannonEntropyRVReal h ν) := by
    rw [mutualInfoRV_comm measurable_id.aemeasurable hh.aemeasurable,
      ← condMutualInfoRV_const_cond (γ := Unit) () hh.aemeasurable measurable_id.aemeasurable]
    exact condMutualInfoRV_le_ofReal_shannonEntropyRVReal hh.aemeasurable
      measurable_id.aemeasurable aemeasurable_const
  simp_rw [mutualInfoRV_def] at hlow hlow_eq hhigh
  rw [show mutualInfo (ν.map fun y ↦ (y, h y)) = ENNReal.ofReal (shannonEntropyRVReal h ν) from
      le_antisymm hhigh (hlow_eq ▸ hlow),
    shannonEntropyRVReal_def, ENNReal.toReal_ofReal (shannonEntropyReal_nonneg (ν.map h))]

/-- `highMetaSignal 𝒜 ∘ Y` is `π`-measurable for `acceptRejectPartition 𝒜 h𝒜`. -/
theorem isPiMeasurableSignal_highMetaSignal {Ω 𝒬 𝒴 : Type*} [MeasurableSpace 𝒬]
    [MeasurableSpace 𝒴] {𝒜 : Set 𝒴} (h𝒜 : MeasurableSet 𝒜) (Q : Ω → 𝒬) (Y : Ω → 𝒴) :
    IsPiMeasurableSignal (acceptRejectPartition 𝒜 h𝒜) Q Y (fun ω ↦ highMetaSignal 𝒜 (Y ω)) := by
  refine isPiMeasurableSignal_of_comp_quotientRV (acceptRejectPartition 𝒜 h𝒜)
    (fun p : 𝒬 × Fin 2 ↦ decide (p.2 = 0))
    ((Measurable.of_discrete : Measurable fun k : Fin 2 ↦ decide (k = 0)).comp measurable_snd)
    fun ω ↦ ?_
  rw [Bool.eq_iff_iff, highMetaSignal_eq_true]; dsimp only
  rw [decide_eq_true_eq, TaskRelevantPartition.quotientRV_apply,
    TaskRelevantPartition.quotientIndex_eq_iff, acceptRejectPartition_blocks_zero]

/-- Positive-information `highMetaSignal 𝒜 ∘ Y` has task-relevant efficiency `1`. -/
theorem highMetaSignal_taskRelevantEfficiency_eq_one {Ω 𝒬 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    {𝒜 : Set 𝒴} (h𝒜 : MeasurableSet 𝒜) {Y : Ω → 𝒴} {Q : Ω → 𝒬} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P)
    (hpos : 0 < condMutualInfoRV Y (fun ω ↦ highMetaSignal 𝒜 (Y ω)) Q P) :
    taskRelevantEfficiency (acceptRejectPartition 𝒜 h𝒜) Y
      (fun ω ↦ highMetaSignal 𝒜 (Y ω)) Q P = 1 :=
  (isPiMeasurableSignal_highMetaSignal h𝒜 Q Y).taskRelevantEfficiency_eq_one hY hQ hpos

/-- Binary `highMetaSignal 𝒜 ∘ Y` injects at most $\log 2$ nats (1 bit) of information. -/
theorem condMutualInfoRV_highMetaSignal_le_log_two {Ω 𝒬 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    (𝒜 : Set 𝒴) (Y : Ω → 𝒴) (Q : Ω → 𝒬) (P : Measure Ω) [IsProbabilityMeasure P] :
    condMutualInfoRV Y (fun ω ↦ highMetaSignal 𝒜 (Y ω)) Q P ≤ ENNReal.ofReal (Real.log 2) := by
  simpa [Fintype.card_bool] using
    condMutualInfoRV_le_log_card Y (fun ω ↦ highMetaSignal 𝒜 (Y ω)) Q P

private lemma finset_nonempty_of_measure_eq_zero {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] {μ : Measure 𝒴} [IsProbabilityMeasure μ] {A : Finset 𝒴}
    (hout : ∀ y ∉ A, μ {y} = 0) : A.Nonempty := by
  have := Fintype.ofFinite 𝒴
  by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
  exact one_ne_zero <| (measure_univ (μ := μ)).symm.trans <| by
    rw [← Finset.coe_univ, ← sum_measure_singleton (μ := μ) (s := Finset.univ)]
    exact Finset.sum_eq_zero fun y _ ↦ hout y (hne ▸ Finset.notMem_empty y)

/-- **Within-class entropy upper bound**: a measure supported on `A ⊆ 𝒴` has entropy `≤ log |A|`. -/
theorem shannonEntropyReal_le_log_card_finset {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (μ : Measure 𝒴) [IsProbabilityMeasure μ] (A : Finset 𝒴)
    (hout : ∀ y ∉ A, μ {y} = 0) :
    shannonEntropyReal μ ≤ Real.log A.card := by
  classical
  have hcard_pos : (0 : ℝ) < A.card :=
    Nat.cast_pos.mpr (finset_nonempty_of_measure_eq_zero hout).card_pos
  let p : 𝒴 → ℝ := fun y ↦ μ.real {y}
  let q : 𝒴 → ℝ := fun y ↦ if y ∈ A then (A.card : ℝ)⁻¹ else 0
  have hp₁ : ∑ y : 𝒴, p y = 1 := by
    rw [sum_measureReal_singleton Finset.univ, Finset.coe_univ, probReal_univ]
  have hq₁ : ∑ y : 𝒴, q y = 1 := by
    simp_rw [q, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hsupp : ∀ y, q y = 0 → p y = 0 := fun y hy ↦ by
    simp [p, Measure.real, hout y fun hm ↦ inv_ne_zero hcard_pos.ne'
      ((ite_eq_left_iff.mpr fun h ↦ (h hm).elim : q y = _).symm.trans hy)]
  have hkl : 0 ≤ discreteKLDiv p q := discreteKLDiv_nonneg
    (fun _ ↦ measureReal_nonneg) (fun y ↦ by dsimp [q]; split_ifs <;> positivity) hp₁ hq₁ hsupp
  rw [discreteKLDiv_eq_sum] at hkl
  have hdecomp : (∑ y : 𝒴, p y * Real.log (p y / q y)) =
      -shannonEntropyReal μ + (∑ y : 𝒴, p y) * Real.log A.card := by
    rw [shannonEntropyReal_def, Finset.sum_mul, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hyA : y ∈ A
    · rw [show q y = (A.card : ℝ)⁻¹ from ite_eq_left_iff.mpr fun h ↦ (h hyA).elim]
      by_cases hpy : p y = 0
      · simp [p, hpy]
      · rw [div_inv_eq_mul, Real.log_mul hpy hcard_pos.ne', Real.negMulLog]; dsimp only [p]; ring
    · simp [p, Measure.real, hout y hyA]
  rw [hdecomp, hp₁, one_mul] at hkl; linarith

/-- **Uniform within-class entropy**: a uniform distribution on `A` has entropy `= log |A|`. -/
theorem shannonEntropyReal_uniform_finset {𝒴 : Type*} [Fintype 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (μ : Measure 𝒴) [IsProbabilityMeasure μ] (A : Finset 𝒴)
    (hunif : ∀ y ∈ A, μ {y} = (A.card : ℝ≥0∞)⁻¹) (hout : ∀ y ∉ A, μ {y} = 0) :
    shannonEntropyReal μ = Real.log A.card := by
  have hcard_pos : (0 : ℝ) < A.card :=
    Nat.cast_pos.mpr (finset_nonempty_of_measure_eq_zero hout).card_pos
  have hterm : ∀ y ∈ A, Real.negMulLog (μ.real {y}) = (A.card : ℝ)⁻¹ * Real.log A.card :=
    fun y hy ↦ by
      rw [Measure.real, hunif y hy, ENNReal.toReal_inv, ENNReal.toReal_natCast, Real.negMulLog,
        Real.log_inv]; ring
  rw [shannonEntropyReal_def, ← Finset.sum_subset (Finset.subset_univ A) fun y _ hyA ↦ by
      simp [Measure.real, hout y hyA],
    Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hcard_pos.ne', one_mul]

/-- **Low meta-level signal entropy**: under uniform acceptability on `A` (`yStar ∈ A`),
`lowMetaSignal yStar` fires with probability `|A|⁻¹` and entropy/MI `Real.binEntropy (|A|⁻¹)`. -/
theorem shannonEntropyRVReal_lowMetaSignal_uniform {𝒴 : Type*} [Finite 𝒴] [MeasurableSpace 𝒴]
    [MeasurableSingletonClass 𝒴] (μ : Measure 𝒴) [IsProbabilityMeasure μ]
    (A : Finset 𝒴) (yStar : 𝒴) (hy : yStar ∈ A)
    (hunif : ∀ y ∈ A, μ {y} = (A.card : ℝ≥0∞)⁻¹) :
    μ.real {y : 𝒴 | lowMetaSignal yStar y = true} = (A.card : ℝ)⁻¹ ∧
      shannonEntropyRVReal (lowMetaSignal yStar) μ = Real.binEntropy ((A.card : ℝ)⁻¹) ∧
      (mutualInfoRV id (lowMetaSignal yStar) μ).toReal = Real.binEntropy ((A.card : ℝ)⁻¹) := by
  have hm : Measurable (lowMetaSignal yStar) := measurable_lowMetaSignal yStar
  have hpre : (lowMetaSignal yStar) ⁻¹' {true} = {yStar} := by ext y; simp
  have hstar : μ.real {yStar} = (A.card : ℝ)⁻¹ := by
    rw [Measure.real, hunif yStar hy, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have htrue : μ.real {y : 𝒴 | lowMetaSignal yStar y = true} = (A.card : ℝ)⁻¹ := by
    rwa [show {y : 𝒴 | lowMetaSignal yStar y = true} = {yStar} from hpre]
  have hmap_true : (μ.map (lowMetaSignal yStar)).real {true} = (A.card : ℝ)⁻¹ := by
    rw [Measure.real, Measure.map_apply hm (measurableSet_singleton true), hpre]; exact hstar
  have hmap_prob : IsProbabilityMeasure (μ.map (lowMetaSignal yStar)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  have hsum : (μ.map (lowMetaSignal yStar)).real {true} +
      (μ.map (lowMetaSignal yStar)).real {false} = 1 := by
    have htot := sum_measureReal_singleton (μ := μ.map (lowMetaSignal yStar)) Finset.univ
    rw [Finset.coe_univ, probReal_univ, Fintype.sum_bool] at htot; exact htot
  have hent : shannonEntropyRVReal (lowMetaSignal yStar) μ = Real.binEntropy ((A.card : ℝ)⁻¹) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool, hmap_true,
      show (μ.map (lowMetaSignal yStar)).real {false} = 1 - (A.card : ℝ)⁻¹ by linarith,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  exact ⟨htrue, hent, (toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal μ hm).trans hent⟩

/-- Instance-level information per sample decays to zero: $h_2(1/M) \to 0$ as $M \to \infty$. -/
theorem tendsto_binEntropy_inv_atTop :
    Filter.Tendsto (fun M : ℕ ↦ Real.binEntropy ((M : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
  (by simpa [Real.binEntropy_zero] using Real.binEntropy_continuous.tendsto 0 :
    Filter.Tendsto Real.binEntropy (nhds 0) (nhds 0)).comp
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)

/-- When outputs lie a.s. inside `𝒜`, `lowMetaSignal yStar` spends all its information within `𝒜`,
yielding $\eta_\pi(S_{\mathrm{low}}) = 0$. -/
theorem lowMetaSignal_within_class_efficiency_eq_zero {Ω 𝒬 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [StandardBorelSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSingletonClass 𝒴] {𝒜 : Set 𝒴} (h𝒜 : MeasurableSet 𝒜) (yStar : 𝒴)
    {Y : Ω → 𝒴} {Q : Ω → 𝒬} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) (hmem : ∀ᵐ ω ∂P, Y ω ∈ 𝒜) :
    taskRelevantEfficiency (acceptRejectPartition 𝒜 h𝒜) Y
      (fun ω ↦ lowMetaSignal yStar (Y ω)) Q P = 0 := by
  have hmap : P.map (fun ω ↦ (Q ω, ((acceptRejectPartition 𝒜 h𝒜).quotientRV Y ω,
      lowMetaSignal yStar (Y ω)))) =
      P.map (fun ω ↦ (Q ω, ((0 : Fin 2), lowMetaSignal yStar (Y ω)))) :=
    Measure.map_congr <| by
      filter_upwards [hmem] with ω hω
      rw [show (acceptRejectPartition 𝒜 h𝒜).quotientRV Y ω = (0 : Fin 2) by
        rw [TaskRelevantPartition.quotientRV_apply, TaskRelevantPartition.quotientIndex_eq_iff,
          acceptRejectPartition_blocks_zero]; exact hω]
  have hS : AEMeasurable (fun ω ↦ lowMetaSignal yStar (Y ω)) P :=
    (measurable_lowMetaSignal yStar).comp_aemeasurable hY
  have hcmi : condMutualInfoRV ((acceptRejectPartition 𝒜 h𝒜).quotientRV Y)
      (fun ω ↦ lowMetaSignal yStar (Y ω)) Q P = 0 := by
    simpa only [condMutualInfoRV_def, hmap] using condMutualInfoRV_const_left (0 : Fin 2) hS hQ
  simp [taskRelevantEfficiency_def, hcmi]

end MetaLevelComparison

section DiversityVsVolume

/-- **Repeated observations give zero new gain**: if `S j ω = S 0 ω` for all `j`, then
$I([Y]_\pi; S^{(\ell+1)} \mid S^{(0)}, \dots, S^{(\ell)}, Q) = 0$. -/
theorem condMutualInfoRV_quotient_repeated_eq_zero {Ω 𝒬 𝒴 𝒮 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {Q : Ω → 𝒬}
    {S : ℕ → Ω → 𝒮} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P) (hS0 : AEMeasurable (S 0) P)
    (hrep : ∀ j : ℕ, ∀ ω : Ω, S j ω = S 0 ω) (ℓ : ℕ) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) (S (ℓ + 1))
      (fun ω ↦ (fun j : Fin (ℓ + 1) ↦ S j ω, Q ω)) P = 0 := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  have hvec : AEMeasurable (fun ω (j : Fin (ℓ + 1)) ↦ S j ω) P :=
    AEMeasurable.of_eval fun j ↦ (funext (hrep j) : S j = S 0) ▸ hS0
  let φ : Bool × ((Fin (ℓ + 1) → 𝒮) × 𝒬) → 𝒮 := fun p ↦ p.2.1 0
  have hφ : Measurable φ :=
    (measurable_pi_apply (0 : Fin (ℓ + 1))).comp (measurable_fst.comp measurable_snd)
  have hle := condMutualInfoRV_comp_right_le (π.aemeasurable_quotientRV hY)
    (aemeasurable_const (b := true)) (hvec.prodMk hQ) hφ
  have hSeq : (fun ω ↦ φ (true, (fun j : Fin (ℓ + 1) ↦ S j ω, Q ω))) = S (ℓ + 1) :=
    funext fun ω ↦ (hrep (ℓ + 1) ω).symm
  rw [hSeq, condMutualInfoRV_const_right (true : Bool) (π.aemeasurable_quotientRV hY)
    (hvec.prodMk hQ)] at hle
  exact le_zero_iff.mp hle

/-- Specialization of `condMutualInfoRV_quotient_repeated_eq_zero` to `S j ω = g (Q ω, [Y]_π)`. -/
theorem condMutualInfoRV_quotient_repeated_eq_zero_of_piMeasurable {Ω 𝒬 𝒴 𝒮 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮] [StandardBorelSpace 𝒮] [Nonempty 𝒮]
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {Q : Ω → 𝒬}
    {S : ℕ → Ω → 𝒮} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hQ : AEMeasurable Q P)
    (g : 𝒬 × Fin K → 𝒮) (hg : Measurable g)
    (hS : ∀ j : ℕ, ∀ ω : Ω, S j ω = g (Q ω, π.quotientRV Y ω)) (ℓ : ℕ) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) (S (ℓ + 1))
      (fun ω ↦ (fun j : Fin (ℓ + 1) ↦ S j ω, Q ω)) P = 0 := by
  have hS0 : AEMeasurable (S 0) P := by
    rw [show S 0 = fun ω ↦ g (Q ω, π.quotientRV Y ω) from funext (hS 0)]
    exact hg.comp_aemeasurable (hQ.prodMk (π.aemeasurable_quotientRV hY))
  exact condMutualInfoRV_quotient_repeated_eq_zero π hY hQ hS0
    (fun j ω ↦ (hS j ω).trans (hS 0 ω).symm) ℓ

/-- Any fresh signal `S'` contributes at most $H([Y]_\pi)$ bits of task-relevant information. -/
theorem condMutualInfoRV_quotient_fresh_le_shannonEntropy {Ω 𝒬 𝒴 𝒮' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒬] [StandardBorelSpace 𝒬] [Nonempty 𝒬]
    [MeasurableSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮'] [StandardBorelSpace 𝒮'] [Nonempty 𝒮']
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {S' : Ω → 𝒮'} {Q : Ω → 𝒬}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hS' : AEMeasurable S' P) (hQ : AEMeasurable Q P) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) S' Q P ≤
      ENNReal.ofReal (shannonEntropyRVReal (π.quotientRV Y) P) := by
  have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  exact condMutualInfoRV_le_ofReal_shannonEntropyRVReal (π.aemeasurable_quotientRV hY) hS' hQ

/-- Any fresh signal `S'` contributes at most $\log K$ bits across a `K`-block partition `π`. -/
theorem condMutualInfoRV_quotient_fresh_le_log_card {Ω 𝒬 𝒴 𝒮' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒬] [MeasurableSpace 𝒴] [Nonempty 𝒴]
    [MeasurableSpace 𝒮'] [StandardBorelSpace 𝒮'] [Nonempty 𝒮']
    {K : ℕ} (π : TaskRelevantPartition 𝒴 K) {Y : Ω → 𝒴} {S' : Ω → 𝒮'} {Q : Ω → 𝒬}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (hY : AEMeasurable Y P) (hS' : AEMeasurable S' P) (hQ : AEMeasurable Q P) :
    let : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
    condMutualInfoRV (π.quotientRV Y) S' Q P ≤ ENNReal.ofReal (Real.log K) := by
  dsimp only; have hK : Nonempty (Fin K) := ⟨π.quotientIndex (Classical.arbitrary 𝒴)⟩
  rw [condMutualInfoRV_comm (π.aemeasurable_quotientRV hY) hS' hQ]
  simpa [Fintype.card_fin] using condMutualInfoRV_le_log_card S' (π.quotientRV Y) Q P

end DiversityVsVolume

section Witnesses

private lemma shannonEntropyReal_uniformBool : shannonEntropyReal uniformBoolMeasure = Real.log 2 :=
  by simpa [Fintype.card_bool] using
    (shannonEntropyReal_eq_log_card_iff uniformBoolMeasure).mpr uniformBoolMeasure_singleton

private lemma quotientRV_acceptReject_eq {α : Type*} [MeasurableSpace α]
    (p : α → Bool) (hp : MeasurableSet {q : α | p q = true}) (x : α) :
    (acceptRejectPartition {q : α | p q = true} hp).quotientRV id x =
      if p x then (0 : Fin 2) else 1 := by
  by_cases hx : p x <;> simp [hx, TaskRelevantPartition.quotientIndex_eq_iff]

private def boolFin2Equiv : Bool ≃ᵐ Fin 2 where
  toEquiv := ⟨fun b ↦ if b then 0 else 1, fun k ↦ decide (k = 0),
    fun b ↦ by cases b <;> rfl, fun k ↦ by fin_cases k <;> rfl⟩
  measurable_toFun := Measurable.of_discrete
  measurable_invFun := Measurable.of_discrete

/-- **Intermediate efficiency witness**: fair coin flips on `Bool × Bool` with `Y = S = id` and
first-coordinate partition yield $0 < I(Y; S \mid Q) < \infty$ and $\eta_\pi(S) = 1/2 \in (0,1)$. -/
theorem exists_efficiency_strict_between_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (π : TaskRelevantPartition (Bool × Bool) 2)
      (Y S : Bool × Bool → Bool × Bool) (Q : Bool × Bool → Unit),
      Measurable Y ∧ Measurable S ∧ Measurable Q ∧
        0 < condMutualInfoRV Y S Q P ∧ condMutualInfoRV Y S Q P ≠ ∞ ∧
        0 < taskRelevantEfficiency π Y S Q P ∧ taskRelevantEfficiency π Y S Q P < 1 := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let π := acceptRejectPartition {p : Bool × Bool | p.1 = true} MeasurableSet.of_discrete
  let Q : Bool × Bool → Unit := fun _ ↦ ()
  have hm : AEMeasurable (id : Bool × Bool → Bool × Bool) P := measurable_id.aemeasurable
  have hqm := π.aemeasurable_quotientRV hm
  have htot_toReal : (condMutualInfoRV id id Q P).toReal = 2 * Real.log 2 := by
    rw [condMutualInfoRV_const_cond () hm hm,
      toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal P measurable_id, shannonEntropyRVReal_def,
      Measure.map_id, show P = uniformBoolMeasure.prod uniformBoolMeasure from rfl,
      shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod, condEntropyReal_prod,
      shannonEntropyReal_uniformBool]; ring
  have htot_ne_top : condMutualInfoRV id id Q P ≠ ∞ := by
    rw [condMutualInfoRV_const_cond () hm hm]; exact mutualInfoRV_ne_top_of_fintype id id P
  have htot_pos : 0 < condMutualInfoRV id id Q P := by
    rw [← ENNReal.ofReal_toReal htot_ne_top, htot_toReal, ENNReal.ofReal_pos]
    exact mul_pos two_pos (Real.log_pos one_lt_two)
  have hquot_toReal : (condMutualInfoRV (π.quotientRV id) id Q P).toReal = Real.log 2 := by
    rw [condMutualInfoRV_const_cond () hqm hm, mutualInfoRV_comm hqm hm,
      toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal P (π.measurable_quotientRV measurable_id),
      show π.quotientRV id = boolFin2Equiv ∘ Prod.fst from
        funext (quotientRV_acceptReject_eq Prod.fst MeasurableSet.of_discrete),
      shannonEntropyRVReal_comp_equiv boolFin2Equiv measurable_fst.aemeasurable,
      shannonEntropyRVReal_def, Measure.map_fst_prod, measure_univ, one_smul,
      shannonEntropyReal_uniformBool]
  have heff : taskRelevantEfficiency π id id Q P = 2⁻¹ := by
    have hne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
    rw [taskRelevantEfficiency_def, hquot_toReal, htot_toReal]; field_simp
  exact ⟨P, inferInstance, π, id, id, Q, measurable_id, measurable_id, measurable_const,
    htot_pos, htot_ne_top, by rw [heff]; norm_num, by rw [heff]; norm_num⟩

/-- **Reward-hacking witness**: on `Bool × Bool`, `S = Prod.snd` achieves $\eta = 1$ on the
spurious partition `π_spurious` while achieving $\eta = 0$ on the intended partition `π_task`. -/
theorem exists_reward_hacking_coarser_partition_witness :
    ∃ (P : Measure (Bool × Bool)) (_hP : IsProbabilityMeasure P)
      (π_task π_spurious : TaskRelevantPartition (Bool × Bool) 2)
      (Y : Bool × Bool → Bool × Bool) (S : Bool × Bool → Bool) (Q : Bool × Bool → Unit),
      Measurable Y ∧ Measurable S ∧ Measurable Q ∧
        0 < condMutualInfoRV Y S Q P ∧ condMutualInfoRV Y S Q P ≠ ∞ ∧
        taskRelevantEfficiency π_spurious Y S Q P = 1 ∧
        taskRelevantEfficiency π_task Y S Q P = 0 := by
  let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
  let π_task := acceptRejectPartition {p : Bool × Bool | p.1 = true} MeasurableSet.of_discrete
  let π_spurious := acceptRejectPartition {p : Bool × Bool | p.2 = true} MeasurableSet.of_discrete
  let Q : Bool × Bool → Unit := fun _ ↦ ()
  have hqm := π_task.aemeasurable_quotientRV (measurable_id.aemeasurable (μ := P))
  have htot_ne_top : condMutualInfoRV id Prod.snd Q P ≠ ∞ := by
    rw [condMutualInfoRV_const_cond () measurable_id.aemeasurable measurable_snd.aemeasurable]
    exact mutualInfoRV_ne_top_of_fintype id Prod.snd P
  have htot_pos : 0 < condMutualInfoRV id Prod.snd Q P := by
    have htr : (condMutualInfoRV id Prod.snd Q P).toReal = Real.log 2 := by
      rw [condMutualInfoRV_const_cond () measurable_id.aemeasurable measurable_snd.aemeasurable,
        toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal P measurable_snd, shannonEntropyRVReal_def,
        Measure.map_snd_prod, measure_univ, one_smul, shannonEntropyReal_uniformBool]
    rw [← ENNReal.ofReal_toReal htot_ne_top, htr, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  have hpi_spur : IsPiMeasurableSignal π_spurious Q id Prod.snd := by
    refine isPiMeasurableSignal_of_comp_quotientRV π_spurious
      (fun p : Unit × Fin 2 ↦ decide (p.2 = 0))
      ((Measurable.of_discrete : Measurable fun k : Fin 2 ↦ decide (k = 0)).comp measurable_snd)
      fun ω ↦ ?_
    dsimp only; rw [quotientRV_acceptReject_eq Prod.snd MeasurableSet.of_discrete]
    cases ω.2 <;> rfl
  have hind_fst_snd : (Prod.fst : Bool × Bool → Bool) ⟂ᵢ[P] Prod.snd :=
    (indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable).mpr <| by
      rw [show (fun ω : Bool × Bool ↦ (ω.1, ω.2)) = id from rfl, Measure.map_id,
        Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  have hcmi_task : condMutualInfoRV (π_task.quotientRV id) Prod.snd Q P = 0 := by
    rw [condMutualInfoRV_const_cond () hqm measurable_snd.aemeasurable,
      mutualInfoRV_eq_zero_iff_indepFun hqm measurable_snd.aemeasurable,
      show π_task.quotientRV id = (fun b : Bool ↦ if b then (0 : Fin 2) else 1) ∘ Prod.fst from
        funext (quotientRV_acceptReject_eq Prod.fst MeasurableSet.of_discrete)]
    exact hind_fst_snd.comp Measurable.of_discrete measurable_id
  exact ⟨P, inferInstance, π_task, π_spurious, id, Prod.snd, Q,
    measurable_id, measurable_snd, measurable_const, htot_pos, htot_ne_top,
    hpi_spur.taskRelevantEfficiency_eq_one measurable_id.aemeasurable measurable_const.aemeasurable
      htot_pos,
    by simp [taskRelevantEfficiency_def, hcmi_task]⟩

/-- **Low meta-level within-class collapse witness**: on `Fin 3` with `𝒜 = {0, 1}`, `yStar = 0`,
and uniform `Y ∈ 𝒜`, `0 < I(Y; S_low | Q) < ∞` holds while $\eta_\pi(S_{\mathrm{low}}) = 0$. -/
theorem exists_lowMetaSignal_within_class_efficiency_witness :
    ∃ (P : Measure (Fin 3)) (_hP : IsProbabilityMeasure P) (𝒜 : Set (Fin 3))
      (h𝒜 : MeasurableSet 𝒜) (yStar : Fin 3) (Q : Fin 3 → Unit),
      Measurable Q ∧ yStar ∈ 𝒜 ∧ (∀ᵐ y ∂P, y ∈ 𝒜) ∧
        0 < condMutualInfoRV id (lowMetaSignal yStar) Q P ∧
        condMutualInfoRV id (lowMetaSignal yStar) Q P ≠ ∞ ∧
        taskRelevantEfficiency (acceptRejectPartition 𝒜 h𝒜) id
          (lowMetaSignal yStar) Q P = 0 := by
  let f : Bool → Fin 3 := fun b ↦ if b then 0 else 1
  let P : Measure (Fin 3) := uniformBoolMeasure.map f
  have hf : Measurable f := Measurable.of_discrete
  have : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    inferInstance
  let 𝒜 : Set (Fin 3) := {0, 1}
  have h𝒜 : MeasurableSet 𝒜 := MeasurableSet.of_discrete
  let Q : Fin 3 → Unit := fun _ ↦ ()
  have hmem : ∀ᵐ y ∂P, y ∈ 𝒜 := by
    rw [ae_iff, show P {y : Fin 3 | y ∉ 𝒜} = uniformBoolMeasure (f ⁻¹' 𝒜ᶜ) from
      Measure.map_apply hf h𝒜.compl]
    have hpre : f ⁻¹' 𝒜ᶜ = ∅ := by
      ext b; cases b <;> simp [f, 𝒜]
    simp [hpre]
  have hcomp : lowMetaSignal (0 : Fin 3) ∘ f = id := by
    ext b; cases b
    · exact Bool.eq_false_iff.mpr (by simp [f])
    · simp [f]
  have hmapS : P.map (lowMetaSignal (0 : Fin 3)) = uniformBoolMeasure := by
    rw [show P = uniformBoolMeasure.map f from rfl,
      Measure.map_map (measurable_lowMetaSignal 0) hf, hcomp, Measure.map_id]
  have hne_top : condMutualInfoRV id (lowMetaSignal (0 : Fin 3)) Q P ≠ ∞ := by
    rw [condMutualInfoRV_const_cond () measurable_id.aemeasurable
      (measurable_lowMetaSignal 0).aemeasurable]
    exact mutualInfoRV_ne_top_of_fintype id (lowMetaSignal (0 : Fin 3)) P
  have hpos : 0 < condMutualInfoRV id (lowMetaSignal (0 : Fin 3)) Q P := by
    have htr : (condMutualInfoRV id (lowMetaSignal (0 : Fin 3)) Q P).toReal = Real.log 2 := by
      rw [condMutualInfoRV_const_cond () measurable_id.aemeasurable
          (measurable_lowMetaSignal 0).aemeasurable,
        toReal_mutualInfoRV_comp_eq_shannonEntropyRVReal P (measurable_lowMetaSignal 0),
        shannonEntropyRVReal_def, hmapS, shannonEntropyReal_uniformBool]
    rw [← ENNReal.ofReal_toReal hne_top, htr, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  exact ⟨P, inferInstance, 𝒜, h𝒜, 0, Q, measurable_const, by simp [𝒜], hmem, hpos, hne_top,
    lowMetaSignal_within_class_efficiency_eq_zero h𝒜 0 measurable_id.aemeasurable
      measurable_const.aemeasurable hmem⟩

end Witnesses

end Papers.arxiv_2605_16379

end
