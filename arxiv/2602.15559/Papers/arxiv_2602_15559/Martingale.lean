module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Saco, "Fixed-Horizon
   Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
   Propensities", arXiv:2602.15559 (v1), https://arxiv.org/abs/2602.15559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15559.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.MeasurableSpace.Prod
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.MeasurableSpace.Sup

/-!
# Martingale Difference Structure, Identification, and Moment Bounds

This module formalizes the forward cross-fitting predictability lemma, doubly robust
identification under logged propensities and predictable nuisances, uniform `L⁴` moment bounds,
martingale difference sequence structure, and finite-sample unbiasedness from Section 3
(`sec:estimation`) and Section 4.1 (`sec:martingale`) of Gabriel Saco, *Fixed-Horizon
Self-Normalized Inference for Adaptive Experiments via Martingale AIPW/DML with Logged
Propensities* (`arXiv:2602.15559v1`), under standard Lean axioms.

## Main declarations

* `IsForwardPartition`, `isPredictableNuis_of_forwardCrossFit`: forward cross-fitting partitions
  and operational predictability (`def:forward`, `lem:operational_pred`).
* `oracleReg_comp_ae_eq_condExp`, `oracleCate_comp_ae_eq_condExp`,
  `integral_oracleCate_comp_eq_targetATE`, `condExp_oracleCate_comp_pred_ae_eq`,
  `condIndep_preTreatSigma_of_pi_le`: superpopulation regression, CATE, and exogeneity helpers.
* `drScore_oracle_eq`, `integrable_drScore_of_loggingIntegrity`,
  `condExp_drScore_preTreatSigma_ae_eq`, `integral_drScore_eq_targetATE`: oracle decomposition,
  `L¹` integrability without overlap, and doubly robust identification (`prop:identification`).
* `memLp_four_scoredOutcome`, `integral_abs_pow_four_scoredOutcome_le`,
  `uniform_fourth_moment_bound`, `uniform_fourth_moment_bound_zeroPadded`: uniform `L⁴` moment
  bounds (`lem:moment_bounds`).
* `condExp_scoredOutcome_pred_ae_eq`, `isMartingaleDiffArray_centeredScore`,
  `isMartingaleDiffArray_centeredScore_dataFiltration`, `integral_ateEst_eq_targetATE`:
  martingale difference structure and finite-sample unbiasedness (`lem:mds`, `cor:unbiased`).

## Source correspondence

Formalizes `manuscript3.tex` (`arXiv:2602.15559v1`):
* `\label{def:forward}`, `\label{lem:operational_pred}`: `IsForwardPartition`,
  `isPredictableNuis_of_forwardCrossFit`.
* `\eqref{eq:phi_oracle}`, `\label{prop:identification}`, `\eqref{eq:phi_ident}`:
  `drScore_oracle_eq`, `integrable_drScore_of_loggingIntegrity`,
  `condExp_drScore_preTreatSigma_ae_eq`, `integral_drScore_eq_targetATE`.
* `\label{lem:moment_bounds}`: `memLp_four_scoredOutcome`,
  `integral_abs_pow_four_scoredOutcome_le`, `uniform_fourth_moment_bound`,
  `uniform_fourth_moment_bound_zeroPadded`.
* `\label{lem:mds}`, `\eqref{eq:mds}`, `\label{cor:unbiased}`:
  `condExp_scoredOutcome_pred_ae_eq`, `isMartingaleDiffArray_centeredScore`,
  `isMartingaleDiffArray_centeredScore_dataFiltration`, `integral_ateEst_eq_targetATE`.

## Formalization notes

None for the results in this module.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_15559

/-! ### Forward Cross-Fitting and Operational Predictability -/

section ForwardCrossFitting

/-- **Forward cross-fitting partition** (Definition `def:forward`): deterministic blocks
`I : Fin K → Finset ℕ` partitioning `{1, ..., n}` in strictly increasing time order. -/
def IsForwardPartition {K : ℕ} (I : Fin K → Finset ℕ) (n : ℕ) : Prop :=
  Finset.univ.biUnion I = Finset.Icc 1 n ∧
    ∀ j k : Fin K, j < k → ∀ s ∈ I j, ∀ t ∈ I k, s < t

theorem isForwardPartition_def {K : ℕ} (I : Fin K → Finset ℕ) (n : ℕ) :
    IsForwardPartition I n = (Finset.univ.biUnion I = Finset.Icc 1 n ∧
      ∀ j k : Fin K, j < k → ∀ s ∈ I j, ∀ t ∈ I k, s < t) := by rfl

@[simp, grind =]
theorem isForwardPartition_iff {K : ℕ} (I : Fin K → Finset ℕ) (n : ℕ) :
    IsForwardPartition I n ↔ Finset.univ.biUnion I = Finset.Icc 1 n ∧
      ∀ j k : Fin K, j < k → ∀ s ∈ I j, ∀ t ∈ I k, s < t := by rfl

theorem IsForwardPartition.pairwiseDisjoint {K : ℕ} {I : Fin K → Finset ℕ} {n : ℕ}
    (hI : IsForwardPartition I n) : Set.univ.PairwiseDisjoint I := by
  intro j _ k _ hjk
  rw [Function.onFun, Finset.disjoint_left]
  intro s hsj hsk
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact Nat.lt_irrefl s (hI.2 j k hlt s hsj s hsk)
  · exact Nat.lt_irrefl s (hI.2 k j hgt s hsk s hsj)

theorem IsForwardPartition.exists_mem {K : ℕ} {I : Fin K → Finset ℕ} {n : ℕ}
    (hI : IsForwardPartition I n) {t : ℕ} (ht : t ∈ Finset.Icc 1 n) : ∃ k : Fin K, t ∈ I k := by
  rw [← hI.1, Finset.mem_biUnion] at ht
  rcases ht with ⟨k, _, htk⟩; exact ⟨k, htk⟩

private lemma prod_measurableSpace_mono_left {Ω 𝒳 : Type*} {m₁ m₂ : MeasurableSpace Ω}
    {m𝒳 : MeasurableSpace 𝒳} (h : m₁ ≤ m₂) : m₁.prod m𝒳 ≤ m₂.prod m𝒳 :=
  sup_le_sup (MeasurableSpace.comap_mono h) le_rfl

/-- **Operational predictability of forward cross-fitting** (Lemma `lem:operational_pred`):
block-wise nuisance fits trained strictly on prior blocks `⋃_{j < k} I_j` and held constant
within each block `I_k` satisfy `IsPredictableNuis`. -/
theorem isPredictableNuis_of_forwardCrossFit {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {hX : ∀ t, Measurable (X t)} {hA : ∀ t, Measurable (A t)}
    {hY : ∀ t, Measurable (Y t)} {hpi : ∀ t, Measurable (pi t)}
    {K : ℕ} {I : Fin K → Finset ℕ} {n : ℕ}
    {m0_blk m1_blk : Fin K → Ω → 𝒳 → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {Tset : Finset ℕ}
    (hI : IsForwardPartition I n) (hT : Tset ⊆ Finset.Icc 1 n)
    (hblk : ∀ k : Fin K,
      StronglyMeasurable[(⨆ s ∈ (Finset.univ.filter (· < k)).biUnion I,
        MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance).prod inferInstance]
        (Function.uncurry (m0_blk k)) ∧
      StronglyMeasurable[(⨆ s ∈ (Finset.univ.filter (· < k)).biUnion I,
        MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance).prod inferInstance]
        (Function.uncurry (m1_blk k)))
    (hm0 : ∀ k : Fin K, ∀ t ∈ I k, m0 t = m0_blk k)
    (hm1 : ∀ k : Fin K, ∀ t ∈ I k, m1 t = m1_blk k) :
    IsPredictableNuis (dataFiltration X A Y pi hX hA hY hpi) m0 m1 Tset := by
  rw [isPredictableNuis_iff]
  intro t ht
  obtain ⟨k, htk⟩ := hI.exists_mem (hT ht)
  have hle :
      (⨆ s ∈ (Finset.univ.filter (· < k)).biUnion I,
        MeasurableSpace.comap (dataRecord X A Y pi s) inferInstance) ≤
        dataFiltration X A Y pi hX hA hY hpi (t - 1) := by
    refine iSup₂_le fun s hs ↦ ?_
    rcases Finset.mem_biUnion.mp hs with ⟨j, hj, hsj⟩
    have hs_in : s ∈ Finset.Icc 1 n := hI.1 ▸ Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hsj⟩
    exact dataRecord_comap_le_dataFiltration X A Y pi hX hA hY hpi
      (Finset.mem_Icc.mp hs_in).1
      (by have := hI.2 j k (Finset.mem_filter.mp hj).2 s hsj t htk; omega)
  rw [hm0 k t htk, hm1 k t htk]
  exact ⟨(hblk k).1.mono (prod_measurableSpace_mono_left hle),
    (hblk k).2.mono (prod_measurableSpace_mono_left hle)⟩

/-- Evaluating a predictable nuisance `m : Ω → 𝒳 → ℝ` at `X` yields an `m₂`-strongly
measurable random variable whenever `m₁ ≤ m₂` and `X` is `m₂`-measurable. -/
theorem stronglyMeasurable_nuis_comp {Ω 𝒳 : Type*} {m₁ m₂ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] {m : Ω → 𝒳 → ℝ} {X : Ω → 𝒳} (hm : m₁ ≤ m₂)
    (hX : Measurable[m₂] X)
    (hm_sm : StronglyMeasurable[m₁.prod inferInstance] (Function.uncurry m)) :
    StronglyMeasurable[m₂] (fun ω ↦ m ω (X ω)) :=
  hm_sm.comp_measurable ((measurable_id.mono hm le_rfl).prodMk hX)

theorem stronglyMeasurable_nuis_comp_preTreatSigma {Ω 𝒳 : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace 𝒳] (ℱ : Filtration ℕ mΩ) (X : ℕ → Ω → 𝒳) (pi : ℕ → Ω → ℝ) (t : ℕ)
    {m : Ω → 𝒳 → ℝ}
    (hm_sm : StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry m)) :
    StronglyMeasurable[preTreatSigma ℱ X pi t] (fun ω ↦ m ω (X t ω)) :=
  stronglyMeasurable_nuis_comp (filtration_pred_le_preTreatSigma ℱ X pi t)
    ((comap_measurable (X t)).mono (comap_X_le_preTreatSigma ℱ X pi t) le_rfl) hm_sm

end ForwardCrossFitting

/-! ### Superpopulation Regressions, CATE, and Exogeneity Helpers -/

section SuperpopulationHelpers

private lemma condIndep_sup_of_indep_sup {Ω : Type*} {mF mX mY : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hmF : mF ≤ mΩ) (hmX : mX ≤ mΩ) (hmY : mY ≤ mΩ) (h_ind : Indep mF (mX ⊔ mY) P) :
    CondIndep mX mY (mF ⊔ mX) hmX P := by
  classical
  apply CondIndep.symm
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq (sup_le hmF hmX) hmX hmY ?_
  intro H hH
  rw [sup_assoc, sup_idem]
  let f : Ω → ℝ := H.indicator (fun _ ↦ (1 : ℝ))
  let g : Ω → ℝ := P[f | mX]
  have hf_mY : Measurable[mY] f := measurable_const.indicator hH
  have hf_int : Integrable f P := (integrable_const 1).indicator (hmY _ hH)
  have hg_mX : Measurable[mX] g := stronglyMeasurable_condExp.measurable
  have hg_sm : StronglyMeasurable[mF ⊔ mX] g :=
    (stronglyMeasurable_condExp : StronglyMeasurable[mX] g).mono le_sup_right
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sup_le hmF hmX) hf_int
    (fun _ _ _ ↦ integrable_condExp.integrableOn) ?_ hg_sm.aestronglyMeasurable).symm
  intro S hS _
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ ∫ ω in S, g ω ∂P = ∫ ω in S, f ω ∂P)
    (MeasurableSpace.sup_eq_generateFrom_inter_measurableSet mF mX)
    (MeasurableSpace.isPiSystem_inter_measurableSet mF mX) (by simp) ?_ ?_ ?_ S hS
  · rintro _ ⟨A, B, hA, hB, rfl⟩
    let indA : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
    let indB : Ω → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
    have hindA_mF : Measurable[mF] indA := measurable_const.indicator hA
    have hindB_mX : Measurable[mX] indB := measurable_const.indicator hB
    have hBf_mXY : Measurable[mX ⊔ mY] (fun ω ↦ indB ω * f ω) :=
      (hindB_mX.mono le_sup_left le_rfl).mul (hf_mY.mono le_sup_right le_rfl)
    have hBg_mXY : Measurable[mX ⊔ mY] (fun ω ↦ indB ω * g ω) :=
      (hindB_mX.mono le_sup_left le_rfl).mul (hg_mX.mono le_sup_left le_rfl)
    have hind_Bf : indA ⟂ᵢ[P] (fun ω ↦ indB ω * f ω) := by
      rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le h_ind hindA_mF.comap_le hBf_mXY.comap_le
    have hind_Bg : indA ⟂ᵢ[P] (fun ω ↦ indB ω * g ω) := by
      rw [IndepFun_iff_Indep]; exact indep_of_indep_of_le h_ind hindA_mF.comap_le hBg_mXY.comap_le
    have hAB_rew (u : Ω → ℝ) : ∫ ω in A ∩ B, u ω ∂P = ∫ ω, indA ω * (indB ω * u ω) ∂P := by
      rw [← integral_indicator ((hmF _ hA).inter (hmX _ hB))]
      congr 1; ext ω; by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [indA, indB, hωA, hωB]
    have hB_rew (u : Ω → ℝ) : ∫ ω, indB ω * u ω ∂P = ∫ ω in B, u ω ∂P := by
      rw [← integral_indicator (hmX _ hB)]
      congr 1; ext ω; by_cases hωB : ω ∈ B <;> simp [indB, hωB]
    rw [hAB_rew g, hAB_rew f,
      hind_Bg.integral_fun_mul_eq_mul_integral (hindA_mF.mono hmF le_rfl).aestronglyMeasurable
        ((hindB_mX.mono hmX le_rfl).mul (hg_mX.mono hmX le_rfl)).aestronglyMeasurable,
      hind_Bf.integral_fun_mul_eq_mul_integral (hindA_mF.mono hmF le_rfl).aestronglyMeasurable
        ((hindB_mX.mono hmX le_rfl).mul (hf_mY.mono hmY le_rfl)).aestronglyMeasurable,
      hB_rew g, hB_rew f, setIntegral_condExp hmX hf_int hB]
  · intro U hU hU_eq
    have hmU := sup_le hmF hmX _ hU
    have h1 := integral_add_compl hmU (integrable_condExp (m := mX) (f := f) (μ := P))
    have h2 := integral_add_compl hmU hf_int
    rw [hU_eq, integral_condExp hmX] at h1; linarith
  · intro U hd hUm hU_eq
    exact (hasSum_integral_iUnion (fun i ↦ sup_le hmF hmX _ (hUm i)) hd
      integrable_condExp.integrableOn).unique ((funext hU_eq : (fun i ↦ ∫ ω in U i, g ω ∂P) =
      fun i ↦ ∫ ω in U i, f ω ∂P) ▸ hasSum_integral_iUnion
      (fun i ↦ sup_le hmF hmX _ (hUm i)) hd hf_int.integrableOn)

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma identDistrib_X_Ypot_arm {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ}
    {P : Measure Ω} {t : ℕ} (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) :
    IdentDistrib (fun ω ↦ (X t ω, Ypot t a ω)) (fun ω ↦ (X 1 ω, Ypot 1 a ω)) P P := by
  cases a
  · exact h_ident.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · exact h_ident.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))

/-- `oracleReg X Ypot P a (X t ω)` is Bochner integrable whenever `(X t, Ypot t 0, Ypot t 1)`
has the superpopulation distribution. -/
theorem integrable_oracleReg_comp {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ}
    {P : Measure Ω} {t : ℕ} (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P) :
    Integrable (fun ω ↦ oracleReg X Ypot P a (X t ω)) P := by
  have hint1 : Integrable (fun ω ↦ oracleReg X Ypot P a (X 1 ω)) P := by
    rw [← oracleReg_comp_eq X Ypot P a]; exact integrable_condExp
  exact (((identDistrib_X_Ypot_arm a h_ident).comp measurable_fst).comp
    (measurable_oracleReg X Ypot P a)).symm.integrable_snd hint1

/-- Under identical arrivals, `E[Y_t(a) | σ(X_t)] = m_a^\star(X_t)` almost surely. -/
theorem oracleReg_comp_ae_eq_condExp {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {t : ℕ} (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hY1_int : Integrable (Ypot 1 a) P) (hX1 : Measurable (X 1)) (hXt : Measurable (X t))
    (_hY1 : Measurable (Ypot 1 a)) (_hYt : Measurable (Ypot t a)) :
    P[Ypot t a | MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ oracleReg X Ypot P a (X t ω) := by
  let g := oracleReg X Ypot P a
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap (X t) inferInstance]
      (fun ω ↦ g (X t ω)) :=
    (stronglyMeasurable_oracleReg X Ypot P a).comp_measurable (comap_measurable (X t))
  have hpair := identDistrib_X_Ypot_arm a h_ident
  have hYt_int : Integrable (Ypot t a) P :=
    (hpair.comp measurable_snd).symm.integrable_snd hY1_int
  refine (ae_eq_condExp_of_forall_setIntegral_eq hXt.comap_le hYt_int
    (fun _ _ _ ↦ (integrable_oracleReg_comp a h_ident).integrableOn) ?_
    hg_sm.aestronglyMeasurable).symm
  rintro _ ⟨B, hB, rfl⟩ _
  have h1 : ∫ ω in X t ⁻¹' B, g (X t ω) ∂P = ∫ ω in X 1 ⁻¹' B, g (X 1 ω) ∂P := by
    rw [← integral_indicator (hXt hB), ← integral_indicator (hX1 hB)]
    have hcomp (s : ℕ) : (X s ⁻¹' B).indicator (fun ω ↦ g (X s ω)) =
        fun ω ↦ (B.indicator g) (X s ω) := by ext ω; by_cases hω : X s ω ∈ B <;> simp [hω]
    rw [hcomp t, hcomp 1]
    exact ((hpair.comp measurable_fst).comp
      ((measurable_oracleReg X Ypot P a).indicator hB)).integral_eq
  have h2 : ∫ ω in X 1 ⁻¹' B, g (X 1 ω) ∂P = ∫ ω in X 1 ⁻¹' B, Ypot 1 a ω ∂P := by
    simpa only [oracleReg_comp_eq X Ypot P a] using setIntegral_condExp hX1.comap_le hY1_int
      (⟨B, hB, rfl⟩ : MeasurableSet[MeasurableSpace.comap (X 1) inferInstance] (X 1 ⁻¹' B))
  have h3 : ∫ ω in X 1 ⁻¹' B, Ypot 1 a ω ∂P = ∫ ω in X t ⁻¹' B, Ypot t a ω ∂P := by
    rw [← integral_indicator (hX1 hB), ← integral_indicator (hXt hB)]
    let v : 𝒳 × ℝ → ℝ := (B ×ˢ Set.univ).indicator Prod.snd
    have hcomp (s : ℕ) : (X s ⁻¹' B).indicator (Ypot s a) = fun ω ↦ v (X s ω, Ypot s a ω) := by
      ext ω; by_cases hω : X s ω ∈ B <;> simp [v, hω]
    rw [hcomp 1, hcomp t]
    exact (hpair.comp (measurable_snd.indicator (hB.prod MeasurableSet.univ))).integral_eq.symm
  exact h1.trans (h2.trans h3)

/-- Under identical arrivals, `E[Y_t(1) - Y_t(0) | σ(X_t)] = τ(X_t)` almost surely. -/
theorem oracleCate_comp_ae_eq_condExp {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {t : ℕ}
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hX1 : Measurable (X 1)) (hXt : Measurable (X t))
    (hY1_false : Measurable (Ypot 1 false)) (hY1_true : Measurable (Ypot 1 true))
    (hYt_false : Measurable (Ypot t false)) (hYt_true : Measurable (Ypot t true)) :
    P[fun ω ↦ Ypot t true ω - Ypot t false ω | MeasurableSpace.comap (X t) inferInstance] =ᵐ[P]
      fun ω ↦ oracleCate X Ypot P (X t ω) := by
  have hYt_int (a : Bool) (h : Integrable (Ypot 1 a) P) : Integrable (Ypot t a) P :=
    ((identDistrib_X_Ypot_arm a h_ident).comp measurable_snd).symm.integrable_snd h
  refine (condExp_sub (hYt_int true hY1_int_true) (hYt_int false hY1_int_false) _).trans ?_
  filter_upwards [oracleReg_comp_ae_eq_condExp true h_ident hY1_int_true hX1 hXt hY1_true hYt_true,
    oracleReg_comp_ae_eq_condExp false h_ident hY1_int_false hX1 hXt hY1_false hYt_false]
    with ω hω1 hω0
  simp [oracleCate_apply, hω1, hω0]

/-- Under identical arrivals, `E[τ(X_t)] = θ_0`. -/
theorem integral_oracleCate_comp_eq_targetATE {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ}
    {P : Measure Ω} [IsFiniteMeasure P] {t : ℕ}
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hX1 : Measurable (X 1)) (hXt : Measurable (X t))
    (hY1_false : Measurable (Ypot 1 false)) (hY1_true : Measurable (Ypot 1 true))
    (hYt_false : Measurable (Ypot t false)) (hYt_true : Measurable (Ypot t true)) :
    ∫ ω, oracleCate X Ypot P (X t ω) ∂P = targetATE Ypot P := by
  have hYt_int (a : Bool) (h : Integrable (Ypot 1 a) P) : Integrable (Ypot t a) P :=
    ((identDistrib_X_Ypot_arm a h_ident).comp measurable_snd).symm.integrable_snd h
  have heq (a : Bool) : ∫ ω, Ypot t a ω ∂P = ∫ ω, Ypot 1 a ω ∂P :=
    ((identDistrib_X_Ypot_arm a h_ident).comp measurable_snd).integral_eq
  rw [← integral_congr_ae (oracleCate_comp_ae_eq_condExp h_ident hY1_int_false hY1_int_true
      hX1 hXt hY1_false hY1_true hYt_false hYt_true),
    integral_condExp hXt.comap_le, integral_sub (hYt_int true hY1_int_true)
      (hYt_int false hY1_int_false), heq true, heq false,
    targetATE_def, avgTreatmentEffect_eq_sub hY1_int_false hY1_int_true]

/-- Under i.i.d. arrivals, `E[τ(X_t) | ℱ_{t-1}] = θ_0` almost surely. -/
theorem condExp_oracleCate_comp_pred_ae_eq (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳}
    {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {t : ℕ}
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (h_indep : Indep
      (MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance)
      (ℱ (t - 1)) P)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hX1 : Measurable (X 1)) (hXt : Measurable (X t))
    (hY1_false : Measurable (Ypot 1 false)) (hY1_true : Measurable (Ypot 1 true))
    (hYt_false : Measurable (Ypot t false)) (hYt_true : Measurable (Ypot t true)) :
    P[fun ω ↦ oracleCate X Ypot P (X t ω) | ℱ (t - 1)] =ᵐ[P] fun _ ↦ targetATE Ypot P := by
  have hX_le : MeasurableSpace.comap (X t) inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance := by
    rw [show X t = Prod.fst ∘ (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono measurable_fst.comap_le
  have hint := integral_oracleCate_comp_eq_targetATE h_ident hY1_int_false hY1_int_true
    hX1 hXt hY1_false hY1_true hYt_false hYt_true
  exact (condExp_indep_eq hXt.comap_le (ℱ.le (t - 1))
    ((stronglyMeasurable_oracleCate X Ypot P).comp_measurable (comap_measurable (X t)))
    (indep_of_indep_of_le_left h_indep hX_le)).trans (EventuallyEq.of_eq (funext fun _ ↦ hint))

/-- **Pre-treatment exogeneity from `σ(ℱ_{t-1}, X_t)`-measurability of `π_t`**
(Definition `def:propensity`): if `π_t` is `σ(ℱ_{t-1}, X_t)`-measurable and `(X_t, Y_t(0), Y_t(1))`
is independent of `ℱ_{t-1}`, then `(Y_t(0), Y_t(1))` is conditionally independent of `𝒢_t` given
`X_t`. -/
theorem condIndep_preTreatSigma_of_pi_le [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    (X : ℕ → Ω → 𝒳) (Ypot : ℕ → Bool → Ω → ℝ) (pi : ℕ → Ω → ℝ) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ t, Measurable (X t)) {t : ℕ}
    (hYt0 : Measurable (Ypot t false)) (hYt1 : Measurable (Ypot t true))
    (hpi_le : Measurable[ℱ (t - 1) ⊔ MeasurableSpace.comap (X t) inferInstance] (pi t))
    (h_indep : Indep
      (MeasurableSpace.comap (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω)) inferInstance)
      (ℱ (t - 1)) P) :
    CondIndep (MeasurableSpace.comap (X t) inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance)
      (preTreatSigma ℱ X pi t) (hX t).comap_le P := by
  have h_ind : Indep (ℱ (t - 1)) (MeasurableSpace.comap (X t) inferInstance ⊔
      MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance) P := by
    rw [← MeasurableSpace.comap_prodMk (X t) (fun ω ↦ (Ypot t false ω, Ypot t true ω))]
    exact h_indep.symm
  rw [preTreatSigma_def, sup_eq_left.mpr hpi_le.comap_le]
  exact condIndep_sup_of_indep_sup (ℱ.le (t - 1)) (hX t).comap_le (hYt0.prodMk hYt1).comap_le h_ind

end SuperpopulationHelpers

/-! ### Doubly Robust Identification (`prop:identification`) -/

section Identification

private lemma condExp_eq_of_condIndep_and_measurable {Ω : Type*} {𝒢 mY mX : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hG : 𝒢 ≤ mΩ) (hmY : mY ≤ mΩ) (hmX : mX ≤ 𝒢)
    (hCI : CondIndep mX mY 𝒢 (hmX.trans hG) P) {f : Ω → ℝ} (hf_mY : Measurable[mY] f)
    (hf_int : Integrable f P) :
    P[f | 𝒢] =ᵐ[P] P[f | mX] := by
  have hdrop : ∀ H, MeasurableSet[mY] H →
      P[H.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P] P[H.indicator (fun _ ↦ (1 : ℝ)) | mX] := by
    intro H hH
    have h := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hG (hmX.trans hG) hmY
      hCI.symm hH
    rwa [sup_eq_left.mpr hmX] at h
  refine MemLp.induction_stronglyMeasurable hmY ENNReal.one_ne_top
    (fun g ↦ P[g | 𝒢] =ᵐ[P] P[g | mX]) ?_ ?_ ?_ ?_
    (memLp_one_iff_integrable.mpr hf_int) hf_mY.stronglyMeasurable.aestronglyMeasurable
  · intro c s hs _
    have hrew : (s.indicator fun _ ↦ c) = c • s.indicator (fun _ ↦ (1 : ℝ)) := by
      ext ω; by_cases hω : ω ∈ s <;> simp [hω]
    rw [hrew]
    refine (condExp_smul c _ 𝒢).trans (EventuallyEq.trans ?_ (condExp_smul c _ mX).symm)
    filter_upwards [hdrop s hs] with ω hω; simp [hω]
  · intro u v _ hu_mem hv_mem _ _ hu hv
    have hu_int : Integrable u P := memLp_one_iff_integrable.mp hu_mem
    have hv_int : Integrable v P := memLp_one_iff_integrable.mp hv_mem
    exact (condExp_add hu_int hv_int 𝒢).trans
      ((EventuallyEq.add hu hv).trans (condExp_add hu_int hv_int mX).symm)
  · refine IsSeqClosed.isClosed fun u x hu hx ↦ ?_
    have h_tendsto :
        Tendsto (fun n ↦ eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P) atTop (𝓝 0) := by
      have ht :=
        (ENNReal.continuous_ofReal.tendsto 0).comp (tendsto_iff_norm_sub_tendsto_zero.mp hx)
      simp only [ENNReal.ofReal_zero] at ht
      refine ht.congr fun n ↦ ?_
      dsimp only [Function.comp_apply]
      rw [norm_sub_rev]
      change ENNReal.ofReal ‖(x : Ω →₁[P] ℝ) - (u n : Ω →₁[P] ℝ)‖ = _
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub (x : Ω →₁[P] ℝ) (u n : Ω →₁[P] ℝ))
    have hbound (n : ℕ) : eLpNorm (P[(x : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) | mX]) 1 P ≤
        eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P + eLpNorm ((x : Ω → ℝ) - (u n : Ω → ℝ)) 1 P := by
      have hx_int : Integrable (x : Ω → ℝ) P :=
        memLp_one_iff_integrable.mp (Lp.memLp (x : Ω →₁[P] ℝ))
      have hun_int : Integrable (u n : Ω → ℝ) P :=
        memLp_one_iff_integrable.mp (Lp.memLp (u n : Ω →₁[P] ℝ))
      have hdiff : P[(x : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) | mX] =ᵐ[P]
          P[(x : Ω → ℝ) - (u n : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) - (u n : Ω → ℝ) | mX] := by
        filter_upwards [condExp_sub hx_int hun_int 𝒢,
          condExp_sub hx_int hun_int mX, hu n] with ω h1 h2 h3
        simp [Pi.sub_apply, h1, h2, h3]
      rw [eLpNorm_congr_ae hdiff]
      exact (eLpNorm_sub_le le_rfl).trans
        (add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl) (eLpNorm_condExp_le_eLpNorm _ le_rfl))
    have hzero : eLpNorm (P[(x : Ω → ℝ) | 𝒢] - P[(x : Ω → ℝ) | mX]) 1 P = 0 :=
      le_antisymm (by simpa using ge_of_tendsto' (h_tendsto.add h_tendsto) hbound) bot_le
    filter_upwards [(eLpNorm_eq_zero_iff one_ne_zero).mp hzero] with ω hω
    exact sub_eq_zero.mp hω
  · intro u v huv _ hu
    exact (condExp_congr_ae huv.symm).trans (hu.trans (condExp_congr_ae huv))

private lemma integrable_arm_ipw_pot_of_loggingIntegrity {Ω : Type*} {𝒢 mY : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hG : 𝒢 ≤ mΩ) (hmY : mY ≤ mΩ) {A : Ω → Bool} {w Z : Ω → ℝ} (b : Bool) (hA : Measurable A)
    (hw_sm : StronglyMeasurable[𝒢] w) (hw_pos : ∀ᵐ ω ∂P, 0 < w ω)
    (hw_eq : P[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P] w)
    (hCI : CondIndep 𝒢 (MeasurableSpace.comap A inferInstance) mY hG P)
    (hZ_mY : Measurable[mY] Z) (hZ_int : Integrable Z P) :
    Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * Z ω) P := by
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hindb_meas : Measurable indb := measurable_const.indicator (hA (measurableSet_singleton b))
  have hindb_bd : ∀ᵐ ω ∂P, ‖indb ω‖ ≤ 1 := Eventually.of_forall fun ω ↦ by
    simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω
  have hZ_meas : Measurable Z := hZ_mY.mono hmY le_rfl
  have hprod_int : Integrable (fun ω ↦ indb ω * |Z ω|) P :=
    hZ_int.abs.bdd_mul hindb_meas.aestronglyMeasurable hindb_bd
  have hfact : P[fun ω ↦ indb ω * |Z ω| | 𝒢] =ᵐ[P] fun ω ↦ w ω * P[fun ω' ↦ |Z ω'| | 𝒢] ω := by
    have hproj := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmY hG hA.comap_le
      hCI.symm ⟨{b}, measurableSet_singleton b, rfl⟩
    have hZ_sm : StronglyMeasurable[mY ⊔ 𝒢] (fun ω ↦ |Z ω|) :=
      ((continuous_abs.measurable.comp hZ_mY).mono (le_sup_left : mY ≤ mY ⊔ 𝒢)
        le_rfl).stronglyMeasurable
    have hmid := (condExp_mul_of_stronglyMeasurable_right hZ_sm hprod_int
      ((integrable_const 1).indicator (hA (measurableSet_singleton b)))).trans
      (EventuallyEq.mul hproj EventuallyEq.rfl)
    have heZ_int := hZ_int.abs.bdd_mul (stronglyMeasurable_condExp.mono hG).aestronglyMeasurable
      (ae_bdd_norm_condExp_of_ae_bdd_norm (m := 𝒢) hindb_bd)
    exact (condExp_condExp_of_le le_sup_right (sup_le hmY hG)).symm.trans
      ((condExp_congr_ae hmid).trans ((condExp_mul_of_stronglyMeasurable_left
        stronglyMeasurable_condExp heZ_int hZ_int.abs).trans
        (EventuallyEq.mul hw_eq EventuallyEq.rfl)))
  let gn : ℕ → Ω → ℝ := fun n ω ↦ min (max (w ω)⁻¹ 0) (n : ℝ)
  have hgn_sm (n : ℕ) : StronglyMeasurable[𝒢] (gn n) :=
    (((measurable_inv.comp hw_sm.measurable).max measurable_const).min
      measurable_const).stronglyMeasurable
  have hgn_nn (n : ℕ) (ω : Ω) : 0 ≤ gn n ω := le_min (le_max_right _ _) (Nat.cast_nonneg n)
  have hgn_bd (n : ℕ) : ∀ᵐ ω ∂P, ‖gn n ω‖ ≤ n := Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (hgn_nn n ω)]; exact min_le_right _ _
  have h_step (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (gn n ω * (indb ω * |Z ω|)) ∂P ≤ ENNReal.ofReal (∫ ω, |Z ω| ∂P) := by
    have hnn_n : ∀ᵐ ω ∂P, 0 ≤ gn n ω * (indb ω * |Z ω|) := Eventually.of_forall fun ω ↦
      mul_nonneg (hgn_nn n ω)
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (abs_nonneg _))
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hprod_int.bdd_mul ((hgn_sm n).mono hG).aestronglyMeasurable (hgn_bd n)) hnn_n]
    refine ENNReal.ofReal_le_ofReal ?_
    have hce_pull : P[fun ω ↦ gn n ω * (indb ω * |Z ω|) | 𝒢] =ᵐ[P]
        fun ω ↦ gn n ω * P[fun ω' ↦ indb ω' * |Z ω'| | 𝒢] ω :=
      condExp_stronglyMeasurable_mul_of_bound hG (hgn_sm n) hprod_int (n : ℝ) (hgn_bd n)
    rw [← integral_condExp hG]
    calc ∫ ω, (P[fun ω' ↦ gn n ω' * (indb ω' * |Z ω'|) | 𝒢]) ω ∂P
        = ∫ ω, gn n ω * P[fun ω' ↦ indb ω' * |Z ω'| | 𝒢] ω ∂P := integral_congr_ae hce_pull
      _ = ∫ ω, gn n ω * (w ω * P[fun ω' ↦ |Z ω'| | 𝒢] ω) ∂P :=
          integral_congr_ae (hfact.mono fun ω hω ↦ by dsimp; rw [hω])
      _ ≤ ∫ ω, P[fun ω' ↦ |Z ω'| | 𝒢] ω ∂P := by
          refine integral_mono_ae
            (integrable_condExp.congr (hce_pull.trans (EventuallyEq.mul EventuallyEq.rfl hfact)))
            integrable_condExp ?_
          filter_upwards [hw_pos,
            condExp_nonneg (m := 𝒢) (Eventually.of_forall fun ω ↦ abs_nonneg (Z ω))]
            with ω hwω hce_nn
          have hgn_w : gn n ω * w ω ≤ 1 :=
            (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans_eq
              (max_eq_left (inv_nonneg.mpr hwω.le))) hwω.le).trans_eq (inv_mul_cancel₀ hwω.ne')
          calc gn n ω * (w ω * P[fun ω' ↦ |Z ω'| | 𝒢] ω)
              = (gn n ω * w ω) * P[fun ω' ↦ |Z ω'| | 𝒢] ω := by ring
            _ ≤ 1 * P[fun ω' ↦ |Z ω'| | 𝒢] ω := mul_le_mul_of_nonneg_right hgn_w hce_nn
            _ = P[fun ω' ↦ |Z ω'| | 𝒢] ω := one_mul _
      _ = ∫ ω, |Z ω| ∂P := integral_condExp hG
  have hsup_ae : (fun ω ↦ ⨆ n : ℕ, ENNReal.ofReal (gn n ω * (indb ω * |Z ω|))) =ᵐ[P]
      fun ω ↦ ‖indb ω / w ω * Z ω‖ₑ := by
    filter_upwards [hw_pos] with ω hwω
    have hind_nn : 0 ≤ indb ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
    have hnorm : ‖indb ω / w ω * Z ω‖ₑ = ENNReal.ofReal ((w ω)⁻¹ * (indb ω * |Z ω|)) := by
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_div, abs_of_nonneg hind_nn, abs_of_pos hwω,
        div_eq_inv_mul]; ring_nf
    rw [hnorm]
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans_eq (max_eq_left (inv_nonneg.mpr hwω.le)))
      (mul_nonneg hind_nn (abs_nonneg _))))
      (le_iSup_of_le ⌈(w ω)⁻¹⌉₊ (ENNReal.ofReal_le_ofReal ?_))
    simp only [gn, max_eq_left (inv_nonneg.mpr hwω.le), min_eq_left (Nat.le_ceil (w ω)⁻¹), le_rfl]
  refine ⟨((hindb_meas.div (hw_sm.measurable.mono hG le_rfl)).mul hZ_meas).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← lintegral_congr_ae hsup_ae,
    lintegral_iSup (f := fun n ω ↦ ENNReal.ofReal (gn n ω * (indb ω * |Z ω|)))
      (fun n ↦ ENNReal.measurable_ofReal.comp (((hgn_sm n).measurable.mono hG le_rfl).mul
        (hindb_meas.mul (continuous_abs.measurable.comp hZ_meas))))
      (fun m n hmn ω ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (Nat.cast_le.mpr hmn))
        (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω) (abs_nonneg _))))]
  exact lt_of_le_of_lt (iSup_le h_step) ENNReal.ofReal_lt_top

private lemma integrable_arm_ipw_nuis_of_loggingIntegrity {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hG : 𝒢 ≤ mΩ) {A : Ω → Bool} {w M : Ω → ℝ} (b : Bool) (hA : Measurable A)
    (hw_sm : StronglyMeasurable[𝒢] w) (hw_pos : ∀ᵐ ω ∂P, 0 < w ω)
    (hw_eq : P[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P] w)
    (hM_sm : StronglyMeasurable[𝒢] M) (hM_int : Integrable M P) :
    Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * M ω) P :=
  integrable_arm_ipw_pot_of_loggingIntegrity hG hG b hA hw_sm hw_pos hw_eq
    (TauCeti.Probability.condIndep_of_indicator_condExp_eq hG hG hA.comap_le
      (fun _ _ ↦ by rw [sup_idem])).symm hM_sm.measurable hM_int

private lemma condExp_arm_ipw_resid_ae_eq {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {A : Ω → Bool} {w Y Z M : Ω → ℝ} (b : Bool) (hA : Measurable A)
    (hw_sm : StronglyMeasurable[𝒢] w) (hw_pos : ∀ᵐ ω ∂P, 0 < w ω)
    (hw_eq : P[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P] w)
    (hM_sm : StronglyMeasurable[𝒢] M)
    (hprod_int : Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω) P)
    (hipwY_int : Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * Y ω) P)
    (hipwM_int : Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * M ω) P)
    (hfact : P[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω * Y ω | 𝒢] =ᵐ[P]
      fun ω ↦ w ω * P[Z | 𝒢] ω) :
    P[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω * (Y ω - M ω) | 𝒢] =ᵐ[P]
      fun ω ↦ P[Z | 𝒢] ω - M ω := by
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hinv_sm : StronglyMeasurable[𝒢] (fun ω ↦ (w ω)⁻¹) :=
    (measurable_inv.comp hw_sm.measurable).stronglyMeasurable
  have ht1_int : Integrable (fun ω ↦ (w ω)⁻¹ * (indb ω * Y ω)) P :=
    hipwY_int.congr (Eventually.of_forall fun ω ↦ by simp only [indb, div_eq_inv_mul]; ring)
  have hm1_int : Integrable (fun ω ↦ ((w ω)⁻¹ * M ω) * indb ω) P :=
    hipwM_int.congr (Eventually.of_forall fun ω ↦ by simp only [indb, div_eq_inv_mul]; ring)
  have hce1 : P[fun ω ↦ (w ω)⁻¹ * (indb ω * Y ω) | 𝒢] =ᵐ[P] P[Z | 𝒢] := by
    refine (condExp_mul_of_stronglyMeasurable_left hinv_sm ht1_int hprod_int).trans ?_
    filter_upwards [hfact, hw_pos] with ω hf1 hwω
    simp only [Pi.mul_apply]; rw [hf1, inv_mul_cancel_left₀ hwω.ne']
  have hce2 : P[fun ω ↦ ((w ω)⁻¹ * M ω) * indb ω | 𝒢] =ᵐ[P] M := by
    refine (condExp_mul_of_stronglyMeasurable_left (hinv_sm.mul hM_sm) hm1_int
      ((integrable_const 1).indicator (hA (measurableSet_singleton b)))).trans ?_
    filter_upwards [hw_eq, hw_pos] with ω hwe hwω
    simp only [Pi.mul_apply, indb]; rw [hwe, mul_right_comm, inv_mul_cancel₀ hwω.ne', one_mul]
  rw [show (fun ω ↦ indb ω / w ω * (Y ω - M ω)) =
    (fun ω ↦ (w ω)⁻¹ * (indb ω * Y ω)) - (fun ω ↦ ((w ω)⁻¹ * M ω) * indb ω) by
    ext ω; simp only [Pi.sub_apply, div_eq_inv_mul]; ring]
  refine (condExp_sub ht1_int hm1_int 𝒢).trans ?_
  filter_upwards [hce1, hce2] with ω h1 h2; simp [Pi.sub_apply, h1, h2]

private lemma drScore_arm_integrable_and_condExp {Ω 𝒳 : Type*} {𝒢 : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hG : 𝒢 ≤ mΩ)
    {A : Ω → Bool} {X : Ω → 𝒳} {w : Ω → ℝ} {Ypot : Bool → Ω → ℝ} {mb : Ω → 𝒳 → ℝ}
    (b : Bool) (hA : Measurable A) (hw_sm : StronglyMeasurable[𝒢] w)
    (hw_pos : ∀ᵐ ω ∂P, 0 < w ω)
    (hw_eq : P[{ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) | 𝒢] =ᵐ[P] w)
    (hY0 : Measurable (Ypot false)) (hY1 : Measurable (Ypot true))
    (hCI : CondIndep 𝒢 (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap (fun ω ↦ (Ypot false ω, Ypot true ω)) inferInstance) hG P)
    (hYb_int : Integrable (Ypot b) P)
    (hMb_sm : StronglyMeasurable[𝒢] (fun ω ↦ mb ω (X ω)))
    (hMb_int : Integrable (fun ω ↦ mb ω (X ω)) P) :
    Integrable (fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω *
      (realizedOutcome A Ypot ω - mb ω (X ω))) P ∧
    P[fun ω ↦ {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ)) ω / w ω *
      (realizedOutcome A Ypot ω - mb ω (X ω)) | 𝒢] =ᵐ[P]
      fun ω ↦ P[Ypot b | 𝒢] ω - mb ω (X ω) := by
  have hmY : MeasurableSpace.comap (fun ω ↦ (Ypot false ω, Ypot true ω)) inferInstance ≤ mΩ :=
    (hY0.prodMk hY1).comap_le
  have hYb_mY : Measurable[MeasurableSpace.comap (fun ω ↦ (Ypot false ω, Ypot true ω))
      inferInstance] (Ypot b) := by
    cases b
    · exact measurable_fst.comp (comap_measurable (fun ω ↦ (Ypot false ω, Ypot true ω)))
    · exact measurable_snd.comp (comap_measurable (fun ω ↦ (Ypot false ω, Ypot true ω)))
  let indb : Ω → ℝ := {ω' | A ω' = b}.indicator (fun _ ↦ (1 : ℝ))
  have hprod_int : Integrable (fun ω ↦ indb ω * realizedOutcome A Ypot ω) P := by
    refine (hYb_int.bdd_mul
      (measurable_const.indicator (hA (measurableSet_singleton b))).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simpa only [norm_one] using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)).congr
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : A ω = b <;> simp [indb, h]
  have htb_int : Integrable (fun ω ↦ indb ω / w ω * realizedOutcome A Ypot ω) P := by
    refine (integrable_arm_ipw_pot_of_loggingIntegrity hG hmY b hA hw_sm hw_pos hw_eq hCI
      hYb_mY hYb_int).congr (Eventually.of_forall fun ω ↦ ?_)
    by_cases h : A ω = b <;> simp [indb, h]
  have hmb_ipw : Integrable (fun ω ↦ indb ω / w ω * mb ω (X ω)) P :=
    integrable_arm_ipw_nuis_of_loggingIntegrity hG b hA hw_sm hw_pos hw_eq hMb_sm hMb_int
  have hres_int : Integrable (fun ω ↦ indb ω / w ω * (realizedOutcome A Ypot ω - mb ω (X ω))) P :=
    (htb_int.sub hmb_ipw).congr (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply]; ring)
  have hfact : P[fun ω ↦ indb ω * realizedOutcome A Ypot ω | 𝒢] =ᵐ[P]
      fun ω ↦ w ω * P[Ypot b | 𝒢] ω := by
    cases b
    · refine (condExp_indicator_false_mul_realizedOutcome_ae_eq hG hA hY0 hY1 hYb_int
        (isUnconfounded_iff.mpr hCI)).trans ?_
      filter_upwards [hw_eq, condExp_indicator_false_ae_eq_one_sub_propensityScore hG hA]
        with ω hwe h1e
      rw [show 1 - propensityScore A 𝒢 P ω = w ω from h1e.symm.trans hwe]
    · refine (condExp_indicator_true_mul_realizedOutcome_ae_eq hG hA hY0 hY1 hYb_int
        (isUnconfounded_iff.mpr hCI)).trans ?_
      filter_upwards [hw_eq] with ω hwe; rw [propensityScore_def, hwe]
  exact ⟨hres_int, condExp_arm_ipw_resid_ae_eq b hA hw_sm hw_pos hw_eq hMb_sm
    hprod_int htb_int hmb_ipw hfact⟩

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]

/-- **Oracle AIPW score expansion** (`\eqref{eq:phi_oracle}`): when `Y_t = Y_t(A_t)`, evaluating
`drScore` at the superpopulation regression pair `m^\star` decomposes into `τ(X_t)` plus two
mean-zero orthogonal residual terms. -/
theorem drScore_oracle_eq {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω} {t : ℕ} {ω : Ω}
    (hY : Y t ω = realizedOutcome (A t) (Ypot t) ω) :
    drScore (A t) (X t) (Y t) (fun _ ↦ oracleReg X Ypot P false)
      (fun _ ↦ oracleReg X Ypot P true) (pi t) ω =
      oracleCate X Ypot P (X t ω) +
        trtIndReal (A t) ω / pi t ω * (Ypot t true ω - oracleReg X Ypot P true (X t ω)) -
        (1 - trtIndReal (A t) ω) / (1 - pi t ω) *
          (Ypot t false ω - oracleReg X Ypot P false (X t ω)) := by
  rw [drScore_apply, hY, realizedOutcome_apply, oracleCate_apply, trtIndReal_apply]
  cases hA : A t ω <;> simp only [hA, Set.mem_ofPred_eq, Bool.false_eq_true, Bool.true_eq_false,
    not_false_eq_true, Set.indicator_of_mem, Set.indicator_of_notMem, zero_div, zero_mul, sub_zero,
    add_zero] <;> ring

/-- **Integrability of `drScore` under logging integrity alone (without overlap)**:
under SUTVA, logging integrity, sequential randomization, and `L¹` integrability of potential
outcomes and predictable nuisance evaluations, `drScore` is Bochner integrable. -/
theorem integrable_drScore_of_loggingIntegrity [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hXt : Measurable (X t)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYt0 : Measurable (Ypot t false))
    (hYt1 : Measurable (Ypot t true)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset)
    (hm0_sm : StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry m0))
    (hm1_sm : StronglyMeasurable[(ℱ (t - 1)).prod inferInstance] (Function.uncurry m1))
    (hYt0_int : Integrable (Ypot t false) P) (hYt1_int : Integrable (Ypot t true) P)
    (hm0_int : Integrable (fun ω ↦ m0 ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 ω (X t ω)) P) :
    Integrable (drScore (A t) (X t) (Y t) m0 m1 (pi t)) P := by
  have hG_t : preTreatSigma ℱ X pi t ≤ mΩ := preTreatSigma_le ℱ hXt hpit
  rw [isLoggingIntegrity_iff] at hLog; obtain ⟨_, hpi_open, hprop⟩ := hLog t ht
  rw [isSeqRandomized_iff] at hSeq; have hCI := isUnconfounded_iff.mp (hSeq t ht)
  have hpi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (pi t) :=
    ((comap_measurable (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl).stronglyMeasurable
  have hprop0 : P[{ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) |
      preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ 1 - pi t ω :=
    (condExp_indicator_false_ae_eq_one_sub_propensityScore hG_t hAt).trans
      (EventuallyEq.sub EventuallyEq.rfl hprop)
  have h1 := (drScore_arm_integrable_and_condExp hG_t true hAt hpi_sm
    (hpi_open.mono fun _ h ↦ h.1) hprop hYt0 hYt1 hCI hYt1_int
    (stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm1_sm) hm1_int).1
  have h0 := (drScore_arm_integrable_and_condExp hG_t false hAt
    (stronglyMeasurable_const.sub hpi_sm) (hpi_open.mono fun _ h ↦ sub_pos.mpr h.2) hprop0
    hYt0 hYt1 hCI hYt0_int (stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm0_sm) hm0_int).1
  refine (((h1.sub h0).add hm1_int).sub hm0_int).congr ?_
  rw [isSUTVA_iff] at hSUTVA
  filter_upwards [hSUTVA t ht] with ω hYω
  simp only [Pi.sub_apply, Pi.add_apply, drScore_apply, hYω]

/-- **Conditional doubly robust identification** (Proposition `prop:identification`,
`\eqref{eq:phi_ident}`): under SUTVA, i.i.d. arrivals, logging integrity, pre-treatment
exogeneity, sequential randomization, outcome moments, and predictable nuisances,
`E[φ_t(m_{t-1}) | 𝒢_t] = τ(X_t)` almost surely (assuming only `L¹` integrability of outcomes).
-/
theorem condExp_drScore_preTreatSigma_ae_eq_of_integrable [StandardBorelSpace Ω]
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {Tset : Finset ℕ} {t : ℕ} (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t))
    (hYpot1 : ∀ a, Measurable (Ypot 1 a)) (hYpott : ∀ a, Measurable (Ypot t a))
    (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    P[drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) | preTreatSigma ℱ X pi t] =ᵐ[P]
      fun ω ↦ oracleCate X Ypot P (X t ω) := by
  have hG_t : preTreatSigma ℱ X pi t ≤ mΩ := preTreatSigma_le ℱ (hX t) hpit
  have hmY_t : MeasurableSpace.comap
      (fun ω ↦ (Ypot t false ω, Ypot t true ω)) inferInstance ≤ mΩ :=
    ((hYpott false).prodMk (hYpott true)).comap_le
  obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp hIID t ht
  obtain ⟨_, hpi_open, hprop⟩ := (isLoggingIntegrity_iff ..).mp hLog t ht
  obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp hPred t ht
  have hCI := isUnconfounded_iff.mp ((isSeqRandomized_iff ..).mp hSeq t ht)
  have hExog_t := (isExogenousPropensity_iff ..).mp hExog t ht
  have hYt0_int : Integrable (Ypot t false) P :=
    ((identDistrib_X_Ypot_arm false h_ident).comp measurable_snd).symm.integrable_snd hY1_int_false
  have hYt1_int : Integrable (Ypot t true) P :=
    ((identDistrib_X_Ypot_arm true h_ident).comp measurable_snd).symm.integrable_snd hY1_int_true
  have hY1_mY : Measurable[MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω))
      inferInstance] (Ypot t true) :=
    measurable_snd.comp (comap_measurable (fun ω ↦ (Ypot t false ω, Ypot t true ω)))
  have hY0_mY : Measurable[MeasurableSpace.comap (fun ω ↦ (Ypot t false ω, Ypot t true ω))
      inferInstance] (Ypot t false) :=
    measurable_fst.comp (comap_measurable (fun ω ↦ (Ypot t false ω, Ypot t true ω)))
  have hY1_ce := (condExp_eq_of_condIndep_and_measurable hG_t hmY_t
    (comap_X_le_preTreatSigma ℱ X pi t) hExog_t hY1_mY hYt1_int).trans
    (oracleReg_comp_ae_eq_condExp true h_ident hY1_int_true (hX 1) (hX t)
      (hYpot1 true) (hYpott true))
  have hY0_ce := (condExp_eq_of_condIndep_and_measurable hG_t hmY_t
    (comap_X_le_preTreatSigma ℱ X pi t) hExog_t hY0_mY hYt0_int).trans
    (oracleReg_comp_ae_eq_condExp false h_ident hY1_int_false (hX 1) (hX t)
      (hYpot1 false) (hYpott false))
  have hpi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (pi t) :=
    ((comap_measurable (pi t)).mono (comap_pi_le_preTreatSigma ℱ X pi t) le_rfl).stronglyMeasurable
  have h1pi_sm : StronglyMeasurable[preTreatSigma ℱ X pi t] (fun ω ↦ 1 - pi t ω) :=
    stronglyMeasurable_const.sub hpi_sm
  have hM0_sm := stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm0_sm
  have hM1_sm := stronglyMeasurable_nuis_comp_preTreatSigma ℱ X pi t hm1_sm
  have hprop0 : P[{ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) |
      preTreatSigma ℱ X pi t] =ᵐ[P] fun ω ↦ 1 - pi t ω :=
    (condExp_indicator_false_ae_eq_one_sub_propensityScore hG_t hAt).trans
      (EventuallyEq.sub EventuallyEq.rfl hprop)
  obtain ⟨hterm1_int, hce1⟩ := drScore_arm_integrable_and_condExp hG_t true hAt hpi_sm
    (hpi_open.mono fun _ h ↦ h.1) hprop (hYpott false) (hYpott true) hCI hYt1_int hM1_sm hm1_int
  obtain ⟨hterm0_int, hce0⟩ := drScore_arm_integrable_and_condExp hG_t false hAt h1pi_sm
    (hpi_open.mono fun _ h ↦ sub_pos.mpr h.2) hprop0 (hYpott false) (hYpott true) hCI hYt0_int
    hM0_sm hm0_int
  have hscore_ae : drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) =ᵐ[P]
      ((fun ω ↦ {ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi t ω *
          (realizedOutcome (A t) (Ypot t) ω - m1 t ω (X t ω))) -
        (fun ω ↦ {ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi t ω) *
          (realizedOutcome (A t) (Ypot t) ω - m0 t ω (X t ω)))) +
      (fun ω ↦ m1 t ω (X t ω)) - (fun ω ↦ m0 t ω (X t ω)) := by
    rw [isSUTVA_iff] at hSUTVA
    filter_upwards [hSUTVA t ht] with ω hYω
    simp only [Pi.sub_apply, Pi.add_apply, drScore_apply, hYω]
  refine (condExp_congr_ae hscore_ae).trans
    ((condExp_sub ((hterm1_int.sub hterm0_int).add hm1_int) hm0_int _).trans
      ((EventuallyEq.sub ((condExp_add (hterm1_int.sub hterm0_int) hm1_int _).trans
        (EventuallyEq.add (condExp_sub hterm1_int hterm0_int _)
          (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG_t hM1_sm hm1_int))))
        (EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG_t hM0_sm hm0_int))).trans ?_))
  filter_upwards [hce1, hce0, hY1_ce, hY0_ce] with ω h1 h0 hy1 hy0
  simp only [Pi.sub_apply, Pi.add_apply, h1, h0, hy1, hy0, oracleCate_apply]; ring

/-- **Conditional doubly robust identification** (Proposition `prop:identification`,
`\eqref{eq:phi_ident}`) under `HasOutcomeMoments`. -/
theorem condExp_drScore_preTreatSigma_ae_eq [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    P[drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) | preTreatSigma ℱ X pi t] =ᵐ[P]
      fun ω ↦ oracleCate X Ypot P (X t ω) := by
  rw [hasOutcomeMoments_iff] at hMom
  exact condExp_drScore_preTreatSigma_ae_eq_of_integrable ℱ ht hX hAt hpit hYpot1 hYpott hG
    hSUTVA hIID hLog hExog hSeq ((hMom false).integrable (by norm_num))
    ((hMom true).integrable (by norm_num)) hPred hm0_int hm1_int

/-- **Marginal doubly robust identification** (Proposition `prop:identification`):
`E[φ_t(m_{t-1})] = θ_0` (under `L¹` outcome integrability). -/
theorem integral_drScore_eq_targetATE_of_integrable [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    ∫ ω, drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω ∂P = targetATE Ypot P := by
  have hIID' := hIID; rw [isIIDArrivals_iff] at hIID'; obtain ⟨h_ident, _⟩ := hIID' t ht
  rw [← integral_condExp (preTreatSigma_le ℱ (hX t) hpit),
    integral_congr_ae (condExp_drScore_preTreatSigma_ae_eq_of_integrable ℱ ht hX hAt hpit
      hYpot1 hYpott hG hSUTVA hIID hLog hExog hSeq hY1_int_false hY1_int_true
      hPred hm0_int hm1_int)]
  exact integral_oracleCate_comp_eq_targetATE h_ident hY1_int_false hY1_int_true
    (hX 1) (hX t) (hYpot1 false) (hYpot1 true) (hYpott false) (hYpott true)

/-- **Marginal doubly robust identification** (Proposition `prop:identification`):
`E[φ_t(m_{t-1})] = θ_0`. -/
theorem integral_drScore_eq_targetATE [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    ∫ ω, drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω ∂P = targetATE Ypot P := by
  rw [hasOutcomeMoments_iff] at hMom
  exact integral_drScore_eq_targetATE_of_integrable ℱ ht hX hAt hpit hYpot1 hYpott hG
    hSUTVA hIID hLog hExog hSeq ((hMom false).integrable (by norm_num))
    ((hMom true).integrable (by norm_num)) hPred hm0_int hm1_int

end Identification

/-! ### Uniform `L⁴` Moment Bounds (`lem:moment_bounds`) -/

section MomentBounds

private lemma scoredOutcome_eq_drScore {Ω 𝒳 : Type*} (A : ℕ → Ω → Bool) (X : ℕ → Ω → 𝒳)
    (Y : ℕ → Ω → ℝ) (m0 m1 : ℕ → Ω → 𝒳 → ℝ) (pi : ℕ → Ω → ℝ) (t : ℕ) :
    scoredOutcome A X Y m0 m1 pi t = drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) :=
  funext fun ω ↦ scoredOutcome_apply A X Y m0 m1 pi t ω

private lemma centeredScore_eq_sub {Ω : Type*} (φ : ℕ → Ω → ℝ) (θ0 : ℝ) (t : ℕ) :
    centeredScore φ θ0 t = φ t - fun _ ↦ θ0 :=
  funext fun ω ↦ centeredScore_apply φ θ0 t ω

private lemma memLp_abs_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : Ω → ℝ} {p : ℝ≥0∞} (hf : MemLp f p P) : MemLp (fun ω ↦ |f ω|) p P :=
  hf.of_le (continuous_abs.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by simp)

private lemma pow_four_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h2 (u v : ℝ) : (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by nlinarith [sq_nonneg (u - v)]
  have h1 := pow_le_pow_left₀ (sq_nonneg _) (h2 x y) 2
  have h3 := h2 (x ^ 2) (y ^ 2)
  linarith [show (x + y) ^ 4 = ((x + y) ^ 2) ^ 2 by ring,
    show (2 * (x ^ 2 + y ^ 2)) ^ 2 = 4 * (x ^ 2 + y ^ 2) ^ 2 by ring,
    show 4 * (2 * ((x ^ 2) ^ 2 + (y ^ 2) ^ 2)) = 8 * (x ^ 4 + y ^ 4) by ring]

private lemma pow_four_sub_le (x y : ℝ) : (x - y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h := pow_four_add_le x (-y)
  linarith [show (x - y) ^ 4 = (x + -y) ^ 4 by ring, show (-y) ^ 4 = y ^ 4 by ring]

private lemma pow_four_add_four_le (a b c d : ℝ) :
    (a + b + c + d) ^ 4 ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := by
  have h1 := pow_four_add_le (a + b) (c + d)
  linarith [pow_four_add_le a b, pow_four_add_le c d,
    show (a + b + c + d) ^ 4 = ((a + b) + (c + d)) ^ 4 by ring]

private lemma integrable_abs_pow_four_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → ℝ} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ |f ω| ^ (4 : ℕ)) P := by
  have h1 : eLpNorm (fun ω ↦ ‖f ω‖ ^ (4 : ℝ)) 1 P < ∞ := by
    rw [eLpNorm_norm_rpow f hf.aestronglyMeasurable (by norm_num),
      show (1 : ℝ≥0∞) * ENNReal.ofReal 4 = 4 by norm_num]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_of_lt hf.eLpNorm_lt_top)
  rw [← memLp_one_iff_integrable, MemLp]
  exact lt_of_le_of_lt (le_of_eq (eLpNorm_congr_ae (Eventually.of_forall fun ω ↦ by simp))) h1

private lemma abs_one_sub_one_div_le_inv {ε u : ℝ} (hε : 0 < ε) (hu1 : ε ≤ u) (hu2 : u ≤ 1) :
    |1 - 1 / u| ≤ ε⁻¹ := by
  have hu_pos : 0 < u := hε.trans_le hu1
  rw [show 1 - 1 / u = -((1 - u) / u) by field_simp [hu_pos.ne']; ring,
    abs_neg, abs_div, abs_of_nonneg (sub_nonneg.mpr hu2), abs_of_pos hu_pos]
  calc (1 - u) / u ≤ 1 / u := div_le_div_of_nonneg_right (by linarith) hu_pos.le
    _ ≤ 1 / ε := div_le_div_of_nonneg_left zero_le_one hε hu1
    _ = ε⁻¹ := one_div ε

private lemma drScore_four_term_ae_bound {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω]
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} {Tset : Finset ℕ}
    {t : ℕ} {ε : ℝ} (ht : t ∈ Tset) (hSUTVA : IsSUTVA A Y Ypot P Tset)
    (hOverlap : HasOverlap pi P Tset ε) :
    (∀ᵐ ω ∂P, |drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω| ≤
      ε⁻¹ * |Ypot t true ω| + ε⁻¹ * |Ypot t false ω| +
        ε⁻¹ * |m1 t ω (X t ω)| + ε⁻¹ * |m0 t ω (X t ω)|) ∧
    (∀ᵐ ω ∂P, |drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω| ^ (4 : ℕ) ≤
      64 * (ε⁻¹) ^ 4 * (|Ypot t true ω| ^ (4 : ℕ) + |Ypot t false ω| ^ (4 : ℕ) +
        |m1 t ω (X t ω)| ^ (4 : ℕ) + |m0 t ω (X t ω)| ^ (4 : ℕ))) := by
  by_cases hP : P = 0
  · subst hP; simp
  have : NeZero P := ⟨hP⟩
  obtain ⟨hε, hoverlap_t⟩ := (hasOverlap_iff ..).mp hOverlap
  obtain ⟨_, hω₀⟩ := (hoverlap_t t ht).exists
  have hone_le_inv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr (by linarith [hω₀.1, hω₀.2])
  refine Filter.eventually_and.mp ?_
  filter_upwards [(isSUTVA_iff ..).mp hSUTVA t ht, hoverlap_t t ht] with ω hYω hω
  let ind1 : ℝ := {ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω
  let ind0 : ℝ := {ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω
  let a : ℝ := ind1 / pi t ω * Ypot t true ω
  let b : ℝ := -(ind0 / (1 - pi t ω) * Ypot t false ω)
  let c : ℝ := (1 - ind1 / pi t ω) * m1 t ω (X t ω)
  let d : ℝ := -((1 - ind0 / (1 - pi t ω)) * m0 t ω (X t ω))
  have hscore_eq : drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω = a + b + c + d := by
    simp only [drScore_apply, hYω, realizedOutcome_apply, a, b, c, d, ind1, ind0]
    cases hAω : A t ω <;> simp [hAω] <;> ring
  have ha_le : |a| ≤ ε⁻¹ * |Ypot t true ω| := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases hAω : A t ω
    · simp [ind1, hAω, inv_nonneg.mpr hε.le]
    · simp only [ind1, hAω, Set.mem_ofPred_eq, Set.indicator_of_mem, one_div, abs_inv,
        abs_of_pos (hε.trans_le hω.1)]; exact inv_anti₀ hε hω.1
  have hb_le : |b| ≤ ε⁻¹ * |Ypot t false ω| := by
    rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases hAω : A t ω
    · have h1pi : ε ≤ 1 - pi t ω := by linarith [hω.2]
      simp only [ind0, hAω, Set.mem_ofPred_eq, Set.indicator_of_mem, one_div, abs_inv,
        abs_of_pos (hε.trans_le h1pi)]; exact inv_anti₀ hε h1pi
    · simp [ind0, hAω, inv_nonneg.mpr hε.le]
  have hc_le : |c| ≤ ε⁻¹ * |m1 t ω (X t ω)| := by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases hAω : A t ω
    · simpa [ind1, hAω] using hone_le_inv
    · simp only [ind1, hAω, Set.mem_ofPred_eq, Set.indicator_of_mem]
      exact abs_one_sub_one_div_le_inv hε hω.1 (by linarith [hω.2])
  have hd_le : |d| ≤ ε⁻¹ * |m0 t ω (X t ω)| := by
    rw [abs_neg, abs_mul]; refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    cases hAω : A t ω
    · simp only [ind0, hAω, Set.mem_ofPred_eq, Set.indicator_of_mem]
      exact abs_one_sub_one_div_le_inv hε (by linarith [hω.2]) (by linarith [hω.1])
    · simpa [ind0, hAω] using hone_le_inv
  have hpow (x : ℝ) : |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  rw [hscore_eq]
  refine ⟨by linarith [abs_add_le (a + b + c) d, abs_add_le (a + b) c, abs_add_le a b], ?_⟩
  calc |a + b + c + d| ^ (4 : ℕ) = (a + b + c + d) ^ 4 := hpow _
    _ ≤ 64 * (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) := pow_four_add_four_le a b c d
    _ = 64 * (|a| ^ 4 + |b| ^ 4 + |c| ^ 4 + |d| ^ 4) := by
        rw [← hpow a, ← hpow b, ← hpow c, ← hpow d]
    _ ≤ 64 * ((ε⁻¹ * |Ypot t true ω|) ^ 4 + (ε⁻¹ * |Ypot t false ω|) ^ 4 +
          (ε⁻¹ * |m1 t ω (X t ω)|) ^ 4 + (ε⁻¹ * |m0 t ω (X t ω)|) ^ 4) := by gcongr
    _ = 64 * (ε⁻¹) ^ 4 * (|Ypot t true ω| ^ 4 + |Ypot t false ω| ^ 4 +
          |m1 t ω (X t ω)| ^ 4 + |m0 t ω (X t ω)| ^ 4) := by ring

/-- `oracleReg X Ypot P a (X t ω)` belongs to `Lᵖ(P)` (`1 ≤ p`) whenever `Ypot 1 a ∈ Lᵖ(P)`. -/
theorem memLp_oracleReg_comp {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {X : ℕ → Ω → 𝒳} {Ypot : ℕ → Bool → Ω → ℝ} {P : Measure Ω} {t : ℕ} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (a : Bool)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hY1_mem : MemLp (Ypot 1 a) p P) :
    MemLp (fun ω ↦ oracleReg X Ypot P a (X t ω)) p P := by
  have hmem1 : MemLp (fun ω ↦ oracleReg X Ypot P a (X 1 ω)) p P := by
    rw [← oracleReg_comp_eq X Ypot P a]; exact hY1_mem.condExp hp
  exact (((identDistrib_X_Ypot_arm a h_ident).comp measurable_fst).comp
    (measurable_oracleReg X Ypot P a)).symm.memLp_snd hmem1

/-- Under SUTVA, identical arrivals, fourth outcome moments, overlap, and `L⁴` nuisance
evaluations, the scored pseudo-outcome `scoredOutcome A X Y m0 m1 pi t` belongs to `L⁴(P)`. -/
theorem memLp_four_scoredOutcome {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} {Tset : Finset ℕ} {t : ℕ} {ε : ℝ}
    (ht : t ∈ Tset) (hAt : Measurable (A t)) (hpit : AEStronglyMeasurable (pi t) P)
    (hSUTVA : IsSUTVA A Y Ypot P Tset)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hMom : HasOutcomeMoments Ypot P) (hOverlap : HasOverlap pi P Tset ε)
    (hm0 : MemLp (fun ω ↦ m0 t ω (X t ω)) 4 P) (hm1 : MemLp (fun ω ↦ m1 t ω (X t ω)) 4 P) :
    MemLp (scoredOutcome A X Y m0 m1 pi t) 4 P := by
  have hYt_mem (a : Bool) : MemLp (Ypot t a) 4 P :=
    ((identDistrib_X_Ypot_arm a h_ident).comp measurable_snd).symm.memLp_snd
      ((hasOutcomeMoments_iff ..).mp hMom a)
  have hdiv1_aesm : AEStronglyMeasurable
      (fun ω ↦ {ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi t ω) P :=
    ((measurable_const.indicator (hAt (measurableSet_singleton true))).aestronglyMeasurable.mul
      (measurable_inv.comp_aemeasurable hpit.aemeasurable).aestronglyMeasurable).congr
      (Eventually.of_forall fun ω ↦ (div_eq_mul_inv _ _).symm)
  have hdiv0_aesm : AEStronglyMeasurable
      (fun ω ↦ {ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi t ω)) P :=
    ((measurable_const.indicator (hAt (measurableSet_singleton false))).aestronglyMeasurable.mul
      (measurable_inv.comp_aemeasurable
        (aestronglyMeasurable_const.sub hpit).aemeasurable).aestronglyMeasurable).congr
      (Eventually.of_forall fun ω ↦ (div_eq_mul_inv _ _).symm)
  let f : Ω → ℝ := fun ω ↦
    ({ω' | A t ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω / pi t ω) *
      (Ypot t true ω - m1 t ω (X t ω)) -
    ({ω' | A t ω' = false}.indicator (fun _ ↦ (1 : ℝ)) ω / (1 - pi t ω)) *
      (Ypot t false ω - m0 t ω (X t ω)) + m1 t ω (X t ω) - m0 t ω (X t ω)
  have hf_aesm : AEStronglyMeasurable f P :=
    (((hdiv1_aesm.mul ((hYt_mem true).aestronglyMeasurable.sub hm1.aestronglyMeasurable)).sub
      (hdiv0_aesm.mul ((hYt_mem false).aestronglyMeasurable.sub hm0.aestronglyMeasurable))).add
      hm1.aestronglyMeasurable).sub hm0.aestronglyMeasurable
  have hf_ae : f =ᵐ[P] drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) := by
    filter_upwards [(isSUTVA_iff ..).mp hSUTVA t ht] with ω hYω
    cases hAω : A t ω <;> simp [f, drScore_apply, hYω, hAω]
  have hrhs : MemLp (fun ω ↦ ε⁻¹ * |Ypot t true ω| + ε⁻¹ * |Ypot t false ω| +
      ε⁻¹ * |m1 t ω (X t ω)| + ε⁻¹ * |m0 t ω (X t ω)|) 4 P :=
    ((((memLp_abs_of_memLp (hYt_mem true)).const_mul ε⁻¹).add
      ((memLp_abs_of_memLp (hYt_mem false)).const_mul ε⁻¹)).add
      ((memLp_abs_of_memLp hm1).const_mul ε⁻¹)).add ((memLp_abs_of_memLp hm0).const_mul ε⁻¹)
  rw [scoredOutcome_eq_drScore]
  refine (hrhs.of_le hf_aesm ?_).ae_eq hf_ae
  filter_upwards [(drScore_four_term_ae_bound ht hSUTVA hOverlap).1, hf_ae] with ω hbd hfe
  rw [hfe, Real.norm_eq_abs, Real.norm_eq_abs]; exact hbd.trans (le_abs_self _)

/-- Explicit `L⁴` moment bound for `scoredOutcome` (Lemma `lem:moment_bounds`). -/
theorem integral_abs_pow_four_scoredOutcome_le {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace 𝒳] {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω}
    {Tset : Finset ℕ} {t : ℕ} {ε C_nuis : ℝ} (ht : t ∈ Tset) (hAt : Measurable (A t))
    (hpit : AEStronglyMeasurable (pi t) P) (hSUTVA : IsSUTVA A Y Ypot P Tset)
    (h_ident : IdentDistrib (fun ω ↦ (X t ω, Ypot t false ω, Ypot t true ω))
      (fun ω ↦ (X 1 ω, Ypot 1 false ω, Ypot 1 true ω)) P P)
    (hMom : HasOutcomeMoments Ypot P) (hOverlap : HasOverlap pi P Tset ε)
    (hm0 : MemLp (fun ω ↦ m0 t ω (X t ω)) 4 P) (hm1 : MemLp (fun ω ↦ m1 t ω (X t ω)) 4 P)
    (hm0_bd : ∫ ω, |m0 t ω (X t ω)| ^ (4 : ℕ) ∂P ≤ C_nuis)
    (hm1_bd : ∫ ω, |m1 t ω (X t ω)| ^ (4 : ℕ) ∂P ≤ C_nuis) :
    ∫ ω, |scoredOutcome A X Y m0 m1 pi t ω| ^ (4 : ℕ) ∂P ≤
      64 * (ε⁻¹) ^ 4 * ((∫ ω, |Ypot 1 true ω| ^ (4 : ℕ) ∂P) +
        (∫ ω, |Ypot 1 false ω| ^ (4 : ℕ) ∂P) + 2 * C_nuis) := by
  have hYt_mem (a : Bool) : MemLp (Ypot t a) 4 P :=
    ((identDistrib_X_Ypot_arm a h_ident).comp measurable_snd).symm.memLp_snd
      ((hasOutcomeMoments_iff ..).mp hMom a)
  have hscore_mem : MemLp (drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t)) 4 P := by
    rw [← scoredOutcome_eq_drScore]
    exact memLp_four_scoredOutcome ht hAt hpit hSUTVA h_ident hMom hOverlap hm0 hm1
  have hint_Yt1 := integrable_abs_pow_four_of_memLp (hYt_mem true)
  have hint_Yt0 := integrable_abs_pow_four_of_memLp (hYt_mem false)
  have hint_m1 := integrable_abs_pow_four_of_memLp hm1
  have hint_m0 := integrable_abs_pow_four_of_memLp hm0
  have heq_Yt (a : Bool) :
      ∫ ω, |Ypot t a ω| ^ (4 : ℕ) ∂P = ∫ ω, |Ypot 1 a ω| ^ (4 : ℕ) ∂P := by
    have h1 := ((identDistrib_X_Ypot_arm a h_ident).comp
      (measurable_snd : Measurable (Prod.snd : 𝒳 × ℝ → ℝ))).norm.pow (n := 4)
    simpa only [Function.comp_apply, Real.norm_eq_abs] using h1.integral_eq
  have hsum_int : ∫ ω, (|Ypot t true ω| ^ (4 : ℕ) + |Ypot t false ω| ^ (4 : ℕ) +
      |m1 t ω (X t ω)| ^ (4 : ℕ) + |m0 t ω (X t ω)| ^ (4 : ℕ)) ∂P =
      (∫ ω, |Ypot t true ω| ^ (4 : ℕ) ∂P) + (∫ ω, |Ypot t false ω| ^ (4 : ℕ) ∂P) +
        (∫ ω, |m1 t ω (X t ω)| ^ (4 : ℕ) ∂P) + ∫ ω, |m0 t ω (X t ω)| ^ (4 : ℕ) ∂P := by
    rw [integral_add (f := fun ω ↦ |Ypot t true ω| ^ (4 : ℕ) + |Ypot t false ω| ^ (4 : ℕ) +
        |m1 t ω (X t ω)| ^ (4 : ℕ)) ((hint_Yt1.add hint_Yt0).add hint_m1) hint_m0,
      integral_add (f := fun ω ↦ |Ypot t true ω| ^ (4 : ℕ) + |Ypot t false ω| ^ (4 : ℕ))
        (hint_Yt1.add hint_Yt0) hint_m1, integral_add hint_Yt1 hint_Yt0]
  simp only [scoredOutcome_apply]
  calc ∫ ω, |drScore (A t) (X t) (Y t) (m0 t) (m1 t) (pi t) ω| ^ (4 : ℕ) ∂P
      ≤ ∫ ω, 64 * (ε⁻¹) ^ 4 * (|Ypot t true ω| ^ (4 : ℕ) + |Ypot t false ω| ^ (4 : ℕ) +
          |m1 t ω (X t ω)| ^ (4 : ℕ) + |m0 t ω (X t ω)| ^ (4 : ℕ)) ∂P :=
        integral_mono_ae (integrable_abs_pow_four_of_memLp hscore_mem)
          ((((hint_Yt1.add hint_Yt0).add hint_m1).add hint_m0).const_mul _)
          (drScore_four_term_ae_bound ht hSUTVA hOverlap).2
    _ = 64 * (ε⁻¹) ^ 4 * ((∫ ω, |Ypot t true ω| ^ (4 : ℕ) ∂P) +
          (∫ ω, |Ypot t false ω| ^ (4 : ℕ) ∂P) + (∫ ω, |m1 t ω (X t ω)| ^ (4 : ℕ) ∂P) +
          (∫ ω, |m0 t ω (X t ω)| ^ (4 : ℕ) ∂P)) := by rw [integral_const_mul, hsum_int]
    _ ≤ 64 * (ε⁻¹) ^ 4 * ((∫ ω, |Ypot 1 true ω| ^ (4 : ℕ) ∂P) +
          (∫ ω, |Ypot 1 false ω| ^ (4 : ℕ) ∂P) + 2 * C_nuis) := by
        rw [heq_Yt true, heq_Yt false]; have hpos : 0 ≤ 64 * (ε⁻¹) ^ 4 := by positivity
        nlinarith [hm0_bd, hm1_bd]

/-- **Triangular-array uniform `L⁴` moment bound** (Lemma `lem:moment_bounds`): under uniform
overlap, uniform fourth outcome moments, and nuisance stability, both `scoredOutcome` and
`centeredScore` have uniformly bounded `L⁴` norms across all horizons `n` and scored indices
`t ∈ Tn n`. -/
theorem uniform_fourth_moment_bound {Ωs : ℕ → Type*} {𝒳 : Type*}
    [∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {ε C_nuis M_Y : ℝ}
    (hAn : ∀ n, ∀ t ∈ Tn n, Measurable (An n t))
    (hpin : ∀ n, ∀ t ∈ Tn n, AEStronglyMeasurable (pin n t) (Pn n))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIdent : ∀ n, ∀ t ∈ Tn n, IdentDistrib
      (fun ω ↦ (Xn n t ω, Ypotn n t false ω, Ypotn n t true ω))
      (fun ω ↦ (Xn n 1 ω, Ypotn n 1 false ω, Ypotn n 1 true ω)) (Pn n) (Pn n))
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ n, ∀ t ∈ Tn n,
        MemLp (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n) t) 4 (Pn n) ∧
        ∫ ω, |scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n) t ω| ^ (4 : ℕ)
          ∂Pn n ≤ C) ∧
      (∀ n, ∀ t ∈ Tn n,
        MemLp (centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) t) 4 (Pn n) ∧
        ∫ ω, |centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) t ω| ^ (4 : ℕ) ∂Pn n ≤ C) := by
  obtain ⟨hC_nuis, hNuis_t⟩ := (hasNuisStability_iff ..).mp hNuis
  let φn (n : ℕ) := scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
  let θn (n : ℕ) := targetATE (Ypotn n) (Pn n)
  let C_raw : ℝ := 64 * (ε⁻¹) ^ 4 * (2 * M_Y + 2 * C_nuis)
  let B_θ : ℝ := 2 * (1 + M_Y)
  let C : ℝ := max C_raw (8 * (C_raw + B_θ ^ 4))
  have hε : 0 < ε := ((hasOverlap_iff ..).mp (hOverlap 0)).1
  have h_raw (n t : ℕ) (ht : t ∈ Tn n) :
      MemLp (φn n t) 4 (Pn n) ∧ ∫ ω, |φn n t ω| ^ (4 : ℕ) ∂Pn n ≤ C_raw := by
    obtain ⟨⟨hm0, hm0_bd⟩, ⟨hm1, hm1_bd⟩⟩ := hNuis_t n t ht
    refine ⟨memLp_four_scoredOutcome ht (hAn n t ht) (hpin n t ht) (hSUTVA n)
      (hIdent n t ht) (hMom n) (hOverlap n) hm0 hm1, ?_⟩
    exact (integral_abs_pow_four_scoredOutcome_le ht (hAn n t ht) (hpin n t ht)
      (hSUTVA n) (hIdent n t ht) (hMom n) (hOverlap n) hm0 hm1 hm0_bd hm1_bd).trans
      (mul_le_mul_of_nonneg_left (by linarith [hMY n true, hMY n false]) (by positivity))
  refine ⟨C, le_max_of_le_left (by positivity),
    fun n t ht ↦ ⟨(h_raw n t ht).1, (h_raw n t ht).2.trans (le_max_left _ _)⟩, fun n t ht ↦ ?_⟩
  obtain ⟨hmem, hbd⟩ := h_raw n t ht
  have hmem_cent : MemLp (centeredScore (φn n) (θn n) t) 4 (Pn n) := by
    rw [centeredScore_eq_sub]; exact hmem.sub (memLp_const _)
  have hMom_n := (hasOutcomeMoments_iff ..).mp (hMom n)
  have hθ_bd : |θn n| ≤ B_θ := by
    have harm (a : Bool) : ∫ ω, |Ypotn n 1 a ω| ∂Pn n ≤ 1 + M_Y := by
      have ha4_int := integrable_abs_pow_four_of_memLp (hMom_n a)
      calc ∫ ω, |Ypotn n 1 a ω| ∂Pn n
          ≤ ∫ ω, (1 + |Ypotn n 1 a ω| ^ (4 : ℕ)) ∂Pn n := by
            refine integral_mono ((hMom_n a).integrable (by norm_num)).abs
              ((integrable_const 1).add ha4_int) fun ω ↦ ?_
            by_cases hx1 : |Ypotn n 1 a ω| ≤ 1
            · linarith [pow_nonneg (abs_nonneg (Ypotn n 1 a ω)) 4]
            · push Not at hx1
              linarith [(pow_one |Ypotn n 1 a ω|).symm.trans_le
                (pow_le_pow_right₀ hx1.le (by norm_num : 1 ≤ 4))]
        _ = 1 + ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n := by
            rw [integral_add (integrable_const 1) ha4_int, integral_const, probReal_univ, one_smul]
        _ ≤ 1 + M_Y := by linarith [hMY n a]
    rw [show θn n = avgTreatmentEffect (Ypotn n 1) (Pn n) from targetATE_def (Ypotn n) (Pn n),
      avgTreatmentEffect_eq_sub ((hMom_n false).integrable (by norm_num))
        ((hMom_n true).integrable (by norm_num))]
    calc |(∫ ω, Ypotn n 1 true ω ∂Pn n) - ∫ ω, Ypotn n 1 false ω ∂Pn n|
        ≤ |∫ ω, Ypotn n 1 true ω ∂Pn n| + |∫ ω, Ypotn n 1 false ω ∂Pn n| := abs_sub _ _
      _ ≤ (∫ ω, |Ypotn n 1 true ω| ∂Pn n) + ∫ ω, |Ypotn n 1 false ω| ∂Pn n :=
          add_le_add abs_integral_le_integral_abs abs_integral_le_integral_abs
      _ ≤ (1 + M_Y) + (1 + M_Y) := add_le_add (harm true) (harm false)
      _ = B_θ := by ring
  have hint_score := integrable_abs_pow_four_of_memLp hmem
  refine ⟨hmem_cent, ?_⟩
  calc ∫ ω, |centeredScore (φn n) (θn n) t ω| ^ (4 : ℕ) ∂Pn n
      ≤ ∫ ω, 8 * (|φn n t ω| ^ (4 : ℕ) + B_θ ^ 4) ∂Pn n := by
        refine integral_mono (integrable_abs_pow_four_of_memLp hmem_cent)
          ((hint_score.add (integrable_const _)).const_mul 8) fun ω ↦ ?_
        have hpow (x : ℝ) : |x| ^ (4 : ℕ) = x ^ (4 : ℕ) := by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
        rw [centeredScore_apply, hpow, hpow]
        have hθ4 : (θn n) ^ 4 ≤ B_θ ^ 4 := by
          rw [← hpow]; exact pow_le_pow_left₀ (abs_nonneg _) hθ_bd 4
        linarith [pow_four_sub_le (φn n t ω) (θn n)]
    _ = 8 * ((∫ ω, |φn n t ω| ^ (4 : ℕ) ∂Pn n) + B_θ ^ 4) := by
        rw [integral_const_mul, integral_add hint_score (integrable_const _),
          integral_const, probReal_univ, one_smul]
    _ ≤ 8 * (C_raw + B_θ ^ 4) := by linarith
    _ ≤ C := le_max_right _ _

/-- **Zero-padded triangular-array uniform `L⁴` bound** (Lemma `lem:moment_bounds`): extends
`uniform_fourth_moment_bound` to the zero-padded triangular array
`ξ_{n,j} = 1_{j + 1 ∈ 𝒯_n} (φ̂_{n, j + 1} - θ_{0,n})` for all `n, j : ℕ`. -/
theorem uniform_fourth_moment_bound_zeroPadded {Ωs : ℕ → Type*} {𝒳 : Type*}
    [∀ n, MeasurableSpace (Ωs n)] [MeasurableSpace 𝒳]
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsProbabilityMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {ε C_nuis M_Y : ℝ}
    (hAn : ∀ n, ∀ t ∈ Tn n, Measurable (An n t))
    (hpin : ∀ n, ∀ t ∈ Tn n, AEStronglyMeasurable (pin n t) (Pn n))
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIdent : ∀ n, ∀ t ∈ Tn n, IdentDistrib
      (fun ω ↦ (Xn n t ω, Ypotn n t false ω, Ypotn n t true ω))
      (fun ω ↦ (Xn n 1 ω, Ypotn n 1 false ω, Ypotn n 1 true ω)) (Pn n) (Pn n))
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hMY_nn : 0 ≤ M_Y) (hMY : ∀ n a, ∫ ω, |Ypotn n 1 a ω| ^ (4 : ℕ) ∂Pn n ≤ M_Y)
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ n j : ℕ,
        MemLp (fun ω ↦ if j + 1 ∈ Tn n then
          centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
            (targetATE (Ypotn n) (Pn n)) (j + 1) ω else 0) 4 (Pn n) ∧
        ∫ ω, |(fun ω ↦ if j + 1 ∈ Tn n then
          centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
            (targetATE (Ypotn n) (Pn n)) (j + 1) ω else 0) ω| ^ (4 : ℕ) ∂Pn n ≤ C := by
  obtain ⟨C, hC_nn, _, hcent⟩ := uniform_fourth_moment_bound hAn hpin hSUTVA hIdent hMom
    hMY_nn hMY hOverlap hNuis
  refine ⟨C, hC_nn, fun n j ↦ ?_⟩
  by_cases hjT : j + 1 ∈ Tn n
  · simpa only [hjT, ↓reduceIte] using hcent n (j + 1) hjT
  · simp [hjT, hC_nn]

end MomentBounds

/-! ### Martingale Difference Structure and Finite-Sample Unbiasedness (`lem:mds`, `cor:unbiased`)
-/

section MartingaleStructure

variable {Ω 𝒳 : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝒳]

private lemma integrable_scoredOutcome_of_standing [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hXt : Measurable (X t)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYt0 : Measurable (Ypot t false))
    (hYt1 : Measurable (Ypot t true)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    Integrable (scoredOutcome A X Y m0 m1 pi t) P := by
  rw [isIIDArrivals_iff] at hIID; obtain ⟨h_ident, _⟩ := hIID t ht
  rw [isPredictableNuis_iff] at hPred; obtain ⟨hm0_sm, hm1_sm⟩ := hPred t ht
  rw [hasOutcomeMoments_iff] at hMom
  rw [scoredOutcome_eq_drScore]
  exact integrable_drScore_of_loggingIntegrity ℱ ht hXt hAt hpit hYt0 hYt1 hG hSUTVA hLog hSeq
    hm0_sm hm1_sm
    (((identDistrib_X_Ypot_arm false h_ident).comp measurable_snd).symm.integrable_snd
      ((hMom false).integrable (by norm_num)))
    (((identDistrib_X_Ypot_arm true h_ident).comp measurable_snd).symm.integrable_snd
      ((hMom true).integrable (by norm_num))) hm0_int hm1_int

/-- **Martingale difference property of scored outcomes** (Lemma `lem:mds`, `\eqref{eq:mds}`):
`E[φ̂_t | ℱ_{t-1}] = θ_0` almost surely (under `L¹` outcome integrability). -/
theorem condExp_scoredOutcome_pred_ae_eq_of_integrable [StandardBorelSpace Ω]
    (ℱ : Filtration ℕ mΩ) {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ}
    {Ypot : ℕ → Bool → Ω → ℝ} {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    {Tset : Finset ℕ} {t : ℕ} (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s))
    (hAt : Measurable (A t)) (hpit : Measurable (pi t))
    (hYpot1 : ∀ a, Measurable (Ypot 1 a)) (hYpott : ∀ a, Measurable (Ypot t a))
    (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset)
    (hY1_int_false : Integrable (Ypot 1 false) P) (hY1_int_true : Integrable (Ypot 1 true) P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    P[scoredOutcome A X Y m0 m1 pi t | ℱ (t - 1)] =ᵐ[P] fun _ ↦ targetATE Ypot P := by
  have hIID' := hIID; rw [isIIDArrivals_iff] at hIID'; obtain ⟨h_ident, h_indep⟩ := hIID' t ht
  rw [scoredOutcome_eq_drScore]
  exact (condExp_condExp_of_le (filtration_pred_le_preTreatSigma ℱ X pi t)
    (preTreatSigma_le ℱ (hX t) hpit)).symm.trans
    ((condExp_congr_ae (condExp_drScore_preTreatSigma_ae_eq_of_integrable ℱ ht hX hAt hpit
      hYpot1 hYpott hG hSUTVA hIID hLog hExog hSeq hY1_int_false hY1_int_true
      hPred hm0_int hm1_int)).trans
      (condExp_oracleCate_comp_pred_ae_eq ℱ h_ident h_indep hY1_int_false hY1_int_true
        (hX 1) (hX t) (hYpot1 false) (hYpot1 true) (hYpott false) (hYpott true)))

/-- **Martingale difference property of scored outcomes** (Lemma `lem:mds`, `\eqref{eq:mds}`):
`E[φ̂_t | ℱ_{t-1}] = θ_0` almost surely. -/
theorem condExp_scoredOutcome_pred_ae_eq [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    P[scoredOutcome A X Y m0 m1 pi t | ℱ (t - 1)] =ᵐ[P] fun _ ↦ targetATE Ypot P := by
  rw [hasOutcomeMoments_iff] at hMom
  exact condExp_scoredOutcome_pred_ae_eq_of_integrable ℱ ht hX hAt hpit hYpot1 hYpott hG
    hSUTVA hIID hLog hExog hSeq ((hMom false).integrable (by norm_num))
    ((hMom true).integrable (by norm_num)) hPred hm0_int hm1_int

/-- **Centered score martingale difference property** (Lemma `lem:mds`):
`E[φ̂_t - θ_0 | ℱ_{t-1}] = 0` almost surely. -/
theorem condExp_centeredScore_pred_ae_eq [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ} {t : ℕ}
    (ht : t ∈ Tset) (hX : ∀ s, Measurable (X s)) (hAt : Measurable (A t))
    (hpit : Measurable (pi t)) (hYpot1 : ∀ a, Measurable (Ypot 1 a))
    (hYpott : ∀ a, Measurable (Ypot t a)) (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset) (hm0_int : Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    P[centeredScore (scoredOutcome A X Y m0 m1 pi) (targetATE Ypot P) t | ℱ (t - 1)] =ᵐ[P] 0 := by
  rw [centeredScore_eq_sub]
  refine (condExp_sub (integrable_scoredOutcome_of_standing ℱ ht (hX t) hAt hpit
    (hYpott false) (hYpott true) hG hSUTVA hIID hLog hSeq hMom hPred hm0_int hm1_int)
    (integrable_const _) (ℱ (t - 1))).trans ?_
  rw [condExp_const (ℱ.le (t - 1))]
  filter_upwards [condExp_scoredOutcome_pred_ae_eq ℱ ht hX hAt hpit hYpot1 hYpott hG
    hSUTVA hIID hLog hExog hSeq hMom hPred hm0_int hm1_int] with ω hω
  simp [Pi.sub_apply, hω]

/-- `dataFiltration` automatically satisfies time-`t` adaptedness of `(X_t, A_t, Y_t, π_t)`
for every `t ∈ Tn n ⊆ {1, ..., hn n}`. -/
theorem adapted_dataFiltration_of_isDeterministicScoredSet {Ωs : ℕ → Type*}
    [∀ n, MeasurableSpace (Ωs n)] {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳}
    {An : (n : ℕ) → ℕ → Ωs n → Bool} {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYn : ∀ n s, Measurable (Yn n s)) (hpin : ∀ n s, Measurable (pin n s))
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} (hDet : IsDeterministicScoredSet Tn hn) :
    ∀ n, ∀ t ∈ Tn n,
      Measurable[dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n) t] (Xn n t) ∧
      Measurable[dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n) t] (An n t) ∧
      Measurable[dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n) t] (Yn n t) ∧
      Measurable[dataFiltration (Xn n) (An n) (Yn n) (pin n)
        (hXn n) (hAn n) (hYn n) (hpin n) t] (pin n t) := by
  rw [isDeterministicScoredSet_iff] at hDet; intro n t ht
  have ht1 : 1 ≤ t := (Finset.mem_Icc.mp (hDet n ht)).1
  exact ⟨measurable_X_dataFiltration _ _ _ _ (hXn n) (hAn n) (hYn n) (hpin n) ht1 le_rfl,
    measurable_A_dataFiltration _ _ _ _ (hXn n) (hAn n) (hYn n) (hpin n) ht1 le_rfl,
    measurable_Y_dataFiltration _ _ _ _ (hXn n) (hAn n) (hYn n) (hpin n) ht1 le_rfl,
    measurable_pi_dataFiltration _ _ _ _ (hXn n) (hAn n) (hYn n) (hpin n) ht1 le_rfl⟩

/-- **Martingale difference triangular array** (Lemma `lem:mds`): under the standing causal,
logging, predictability, overlap, moment, and stability assumptions, the zero-padded centered
AIPW/DML score increments form a square-integrable martingale difference array. -/
theorem isMartingaleDiffArray_centeredScore {Ωs : ℕ → Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)]
    {ℱn : (n : ℕ) → Filtration ℕ (mΩs n)}
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsFiniteMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε C_nuis : ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYpotn : ∀ n s a, Measurable (Ypotn n s a)) (hpin : ∀ n s, Measurable (pin n s))
    (hGn : ∀ n s, preTreatSigma (ℱn n) (Xn n) (pin n) s ≤ mΩs n)
    (_hDet : IsDeterministicScoredSet Tn hn)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (ℱn n) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (ℱn n) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (ℱn n) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (ℱn n) (Xn n) (An n) (Ypotn n) (pin n) (Pn n) (hGn n) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hPred : ∀ n, IsPredictableNuis (ℱn n) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis)
    (hAdapt : ∀ n, ∀ t ∈ Tn n,
      Measurable[ℱn n t] (Xn n t) ∧ Measurable[ℱn n t] (An n t) ∧
      Measurable[ℱn n t] (Yn n t) ∧ Measurable[ℱn n t] (pin n t)) :
    IsMartingaleDiffArray
      (fun n j ω ↦ if j + 1 ∈ Tn n then
        centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) (j + 1) ω else 0)
      ℱn hn Pn := by
  rw [isMartingaleDiffArray_iff]
  intro n j _
  let φn := scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n)
  let θn := targetATE (Ypotn n) (Pn n)
  let ξ : Ωs n → ℝ := fun ω ↦ if j + 1 ∈ Tn n then centeredScore φn θn (j + 1) ω else 0
  change StronglyMeasurable[ℱn n (j + 1)] ξ ∧ MemLp ξ 2 (Pn n) ∧
    Integrable ξ (Pn n) ∧ (Pn n)[ξ | ℱn n j] =ᵐ[Pn n] 0
  by_cases hjT : j + 1 ∈ Tn n
  · rw [show ξ = centeredScore φn θn (j + 1) by ext ω; simp [ξ, hjT]]
    obtain ⟨hXt_m, hAt_m, hYt_m, hpit_m⟩ := hAdapt n (j + 1) hjT
    obtain ⟨hm0_sm, hm1_sm⟩ := (isPredictableNuis_iff ..).mp (hPred n) (j + 1) hjT
    obtain ⟨⟨hm0_mem, _⟩, ⟨hm1_mem, _⟩⟩ := ((hasNuisStability_iff ..).mp hNuis).2 n (j + 1) hjT
    obtain ⟨h_ident, _⟩ := (isIIDArrivals_iff ..).mp (hIID n) (j + 1) hjT
    have hM0_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le (j + 1) 1)) hXt_m hm0_sm
    have hM1_sm := stronglyMeasurable_nuis_comp ((ℱn n).mono (Nat.sub_le (j + 1) 1)) hXt_m hm1_sm
    have hsm : StronglyMeasurable[ℱn n (j + 1)] (centeredScore φn θn (j + 1)) := by
      have hind (b : Bool) : StronglyMeasurable[ℱn n (j + 1)]
          ({ω | An n (j + 1) ω = b}.indicator (fun _ ↦ (1 : ℝ))) :=
        stronglyMeasurable_const.indicator (hAt_m (measurableSet_singleton b))
      rw [centeredScore_eq_sub]
      refine StronglyMeasurable.sub ?_ stronglyMeasurable_const
      dsimp only [φn]; rw [scoredOutcome_eq_drScore, drScore_def]
      exact ((((hind true).measurable.div hpit_m).stronglyMeasurable.mul
        (hYt_m.stronglyMeasurable.sub hM1_sm)).sub
        (((hind false).measurable.div (measurable_const.sub hpit_m)).stronglyMeasurable.mul
          (hYt_m.stronglyMeasurable.sub hM0_sm))).add hM1_sm |>.sub hM0_sm
    have hmem2 : MemLp (centeredScore φn θn (j + 1)) 2 (Pn n) := by
      rw [centeredScore_eq_sub]
      exact ((memLp_four_scoredOutcome hjT (hAn n (j + 1)) (hpin n (j + 1)).aestronglyMeasurable
        (hSUTVA n) h_ident (hMom n) (hOverlap n) hm0_mem hm1_mem).sub
        (memLp_const _)).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)
    have hce := condExp_centeredScore_pred_ae_eq (ℱn n) hjT (hXn n) (hAn n (j + 1))
      (hpin n (j + 1)) (hYpotn n 1) (hYpotn n (j + 1)) (hGn n) (hSUTVA n) (hIID n)
      (hLog n) (hExog n) (hSeq n) (hMom n) (hPred n)
      (hm0_mem.integrable (by norm_num)) (hm1_mem.integrable (by norm_num))
    simp only [Nat.add_sub_cancel] at hce
    exact ⟨hsm, hmem2, hmem2.integrable one_le_two, hce⟩
  · rw [show ξ = 0 by ext ω; simp [ξ, hjT]]
    exact ⟨stronglyMeasurable_const, MemLp.zero, integrable_zero _ _ _, by rw [condExp_zero]⟩

/-- **Martingale difference triangular array for `dataFiltration`** (Lemma `lem:mds`):
specializes `isMartingaleDiffArray_centeredScore` to the canonical data filtration `ℱ_{n,t}`,
discharging `preTreatSigma` bounds and time-`t` adaptedness automatically. -/
theorem isMartingaleDiffArray_centeredScore_dataFiltration {Ωs : ℕ → Type*}
    [mΩs : ∀ n, MeasurableSpace (Ωs n)] [∀ n, StandardBorelSpace (Ωs n)]
    {Xn : (n : ℕ) → ℕ → Ωs n → 𝒳} {An : (n : ℕ) → ℕ → Ωs n → Bool}
    {Yn pin : (n : ℕ) → ℕ → Ωs n → ℝ} {Ypotn : (n : ℕ) → ℕ → Bool → Ωs n → ℝ}
    {m0n m1n : (n : ℕ) → ℕ → Ωs n → 𝒳 → ℝ}
    {Pn : (n : ℕ) → Measure (Ωs n)} [∀ n, IsFiniteMeasure (Pn n)]
    {Tn : ℕ → Finset ℕ} {hn : ℕ → ℕ} {ε C_nuis : ℝ}
    (hXn : ∀ n s, Measurable (Xn n s)) (hAn : ∀ n s, Measurable (An n s))
    (hYn : ∀ n s, Measurable (Yn n s)) (hYpotn : ∀ n s a, Measurable (Ypotn n s a))
    (hpin : ∀ n s, Measurable (pin n s)) (hDet : IsDeterministicScoredSet Tn hn)
    (hSUTVA : ∀ n, IsSUTVA (An n) (Yn n) (Ypotn n) (Pn n) (Tn n))
    (hIID : ∀ n, IsIIDArrivals (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) (Pn n) (Tn n))
    (hLog : ∀ n, IsLoggingIntegrity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (pin n) (Pn n) (Tn n))
    (hExog : ∀ n, IsExogenousPropensity (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (Ypotn n) (pin n) (Pn n) (hXn n) (Tn n))
    (hSeq : ∀ n, IsSeqRandomized (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (Xn n) (An n) (Ypotn n) (pin n) (Pn n)
      (fun s ↦ preTreatSigma_le _ (hXn n s) (hpin n s)) (Tn n))
    (hOverlap : ∀ n, HasOverlap (pin n) (Pn n) (Tn n) ε)
    (hMom : ∀ n, HasOutcomeMoments (Ypotn n) (Pn n))
    (hPred : ∀ n, IsPredictableNuis (dataFiltration (Xn n) (An n) (Yn n) (pin n)
      (hXn n) (hAn n) (hYn n) (hpin n)) (m0n n) (m1n n) (Tn n))
    (hNuis : HasNuisStability Xn m0n m1n Pn Tn C_nuis) :
    IsMartingaleDiffArray
      (fun n j ω ↦ if j + 1 ∈ Tn n then
        centeredScore (scoredOutcome (An n) (Xn n) (Yn n) (m0n n) (m1n n) (pin n))
          (targetATE (Ypotn n) (Pn n)) (j + 1) ω else 0)
      (fun n ↦ dataFiltration (Xn n) (An n) (Yn n) (pin n) (hXn n) (hAn n) (hYn n) (hpin n))
      hn Pn :=
  isMartingaleDiffArray_centeredScore hXn hAn hYpotn hpin
    (fun n s ↦ preTreatSigma_le _ (hXn n s) (hpin n s)) hDet hSUTVA hIID hLog hExog hSeq
    hOverlap hMom hPred hNuis
    (adapted_dataFiltration_of_isDeterministicScoredSet hXn hAn hYn hpin hDet)

/-- **Finite-sample unbiasedness of the predictable AIPW/DML estimator**
(Corollary `cor:unbiased`): for any nonempty deterministic scored set `𝒯`, `E[θ̂] = θ_0`. -/
theorem integral_ateEst_eq_targetATE [StandardBorelSpace Ω] (ℱ : Filtration ℕ mΩ)
    {X : ℕ → Ω → 𝒳} {A : ℕ → Ω → Bool} {Y pi : ℕ → Ω → ℝ} {Ypot : ℕ → Bool → Ω → ℝ}
    {m0 m1 : ℕ → Ω → 𝒳 → ℝ} {P : Measure Ω} [IsFiniteMeasure P] {Tset : Finset ℕ}
    (hT : Tset.Nonempty) (hX : ∀ s, Measurable (X s)) (hA : ∀ s, Measurable (A s))
    (hpi : ∀ s, Measurable (pi s)) (hYpot : ∀ s a, Measurable (Ypot s a))
    (hG : ∀ s, preTreatSigma ℱ X pi s ≤ mΩ)
    (hSUTVA : IsSUTVA A Y Ypot P Tset) (hIID : IsIIDArrivals ℱ X Ypot P Tset)
    (hLog : IsLoggingIntegrity ℱ X A pi P Tset)
    (hExog : IsExogenousPropensity ℱ X Ypot pi P hX Tset)
    (hSeq : IsSeqRandomized ℱ X A Ypot pi P hG Tset) (hMom : HasOutcomeMoments Ypot P)
    (hPred : IsPredictableNuis ℱ m0 m1 Tset)
    (hm0_int : ∀ t ∈ Tset, Integrable (fun ω ↦ m0 t ω (X t ω)) P)
    (hm1_int : ∀ t ∈ Tset, Integrable (fun ω ↦ m1 t ω (X t ω)) P) :
    ∫ ω, ateEst Tset (scoredOutcome A X Y m0 m1 pi) ω ∂P = targetATE Ypot P := by
  rw [ateEst_def, integral_const_mul, integral_finsetSum Tset fun t ht ↦
    integrable_scoredOutcome_of_standing ℱ ht (hX t) (hA t) (hpi t)
      (hYpot t false) (hYpot t true) hG hSUTVA hIID hLog hSeq hMom hPred
      (hm0_int t ht) (hm1_int t ht)]
  have hsum : ∑ t ∈ Tset, ∫ ω, scoredOutcome A X Y m0 m1 pi t ω ∂P =
      ∑ _t ∈ Tset, targetATE Ypot P := by
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    simp only [scoredOutcome_apply]
    exact integral_drScore_eq_targetATE ℱ ht hX (hA t) (hpi t) (hYpot 1) (hYpot t) hG
      hSUTVA hIID hLog hExog hSeq hMom hPred (hm0_int t ht) (hm1_int t ht)
  rw [hsum, Finset.sum_const, nsmul_eq_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hT.card_pos.ne')]

end MartingaleStructure

end Papers.arxiv_2602_15559

end
