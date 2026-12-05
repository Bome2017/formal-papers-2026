module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2609_28336.CausalModel

import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Causal ATE Minimax Lower Bounds and Sensitivity Reductions

This module formalizes the causal minimax lower-bound reductions and sensitivity analysis
connections from Section 4 and Appendix G of Ma, Verchand, Gao, and Samworth (`arXiv:2609.28336v1`),
building on `Papers.arxiv_2609_28336.CausalModel`:

- Randomized and deterministic minimax lower-bound reductions `prop_ATE_lower_bound_rand` and
  `prop_ATE_lower_bound` (`prop:ATE-lower-bound`).
- Connection to Tan's marginal sensitivity model: `bonviniModel`, `marginalSensitivityConst`,
  `SatisfiesMarginalSensitivity`, `marginal_sensitivity_of_mem_bonviniModel`, and
  `marginal_sensitivity` (`Lemma:MaringalSensitivity`).
- Bijective encoding `bonviniPsi` (`bonviniPsi_measurableEmbedding`) and model equivalence
  `bonvini2022_model_equiv` and `bonvini2022_inverse` with Bonvini and Kennedy (2022).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-! ### Causal Lower Bound Reduction (`prop:ATE-lower-bound`) -/

section CausalLowerBound

private def combine0 (z₀ y₁ : RStar) : RStar × RStar :=
  if z₀.isReal then (z₀, RStar.star) else (RStar.star, y₁)

private lemma measurable_combine0 : Measurable (fun p : RStar × RStar ↦ combine0 p.1 p.2) :=
  Measurable.ite ((RStar.measurable_isReal.comp measurable_fst) (MeasurableSet.singleton true))
    (measurable_fst.prodMk measurable_const) (measurable_const.prodMk measurable_snd)

private lemma combine0_lift_mem {P₀ P₁ : Measure ℝ} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P₁] {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    {M₀' : Measure RStar} (hM₀' : M₀' ∈ realisableModel P₀ ((1 - η) * q) η) :
    (M₀'.prod (P₁.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2) ∈
      causalRealisableModel (P₀.prod P₁) q η := by
  rw [realisableModel_def] at hM₀'; rcases hM₀' with ⟨-, -, -, Q₀, hQ₀, rfl⟩
  rw [mnar_def] at hQ₀; rcases hQ₀ with ⟨γ₀, hγ₀, hγ₀_fst, rfl⟩
  have : IsProbabilityMeasure γ₀ := hγ₀
  have : IsProbabilityMeasure (P₁.map RStar.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P₀.map RStar.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (γ₀.map (fun p : ℝ × Bool ↦ ostar p.1 p.2)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_ostar_uncurry.aemeasurable).mpr hγ₀
  have hm_γ : Measurable (fun p : (ℝ × Bool) × ℝ ↦ ((p.1.1, p.2), !p.1.2)) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
      ((measurable_of_countable (fun b : Bool ↦ !b)).comp (measurable_snd.comp measurable_fst))
  let γ : Measure ((ℝ × ℝ) × Bool) := (γ₀.prod P₁).map (fun p ↦ ((p.1.1, p.2), !p.1.2))
  have hγ_prob : IsProbabilityMeasure γ :=
    (Measure.isProbabilityMeasure_map_iff hm_γ.aemeasurable).mpr inferInstance
  have hγ_fst : γ.map Prod.fst = P₀.prod P₁ := by
    dsimp [γ]; rw [Measure.map_map measurable_fst hm_γ]
    change (γ₀.prod P₁).map (Prod.map Prod.fst id) = _
    rw [← Measure.map_prod_map γ₀ P₁ measurable_fst measurable_id, hγ₀_fst, Measure.map_id]
  have hQ_eq : ((γ₀.map (fun p : ℝ × Bool ↦ ostar p.1 p.2)).prod (P₁.map RStar.ofReal)).map
      (fun p : RStar × RStar ↦ combine0 p.1 p.2) = γ.map causalMask := by
    rw [Measure.map_prod_map γ₀ P₁ measurable_ostar_uncurry RStar.measurable_ofReal,
      Measure.map_map measurable_combine0
        (measurable_ostar_uncurry.prodMap RStar.measurable_ofReal)]
    dsimp [γ]; rw [Measure.map_map measurable_causalMask hm_γ]
    congr 1; ext ⟨⟨x₀, b⟩, x₁⟩ <;> cases b <;> simp [combine0]
  have h1_eq : ((P₀.map RStar.ofReal).prod (P₁.map RStar.ofReal)).map
      (fun p : RStar × RStar ↦ combine0 p.1 p.2) =
      (P₀.map RStar.ofReal).prod (Measure.dirac RStar.star) := by
    rw [Measure.map_prod_map P₀ P₁ RStar.measurable_ofReal RStar.measurable_ofReal,
      Measure.map_map measurable_combine0 (RStar.measurable_ofReal.prodMap RStar.measurable_ofReal),
      show ((fun p : RStar × RStar ↦ combine0 p.1 p.2) ∘ Prod.map RStar.ofReal RStar.ofReal) =
        Prod.map RStar.ofReal (fun _ : ℝ ↦ RStar.star) from
          funext fun ⟨_, _⟩ ↦ by simp [combine0],
      ← Measure.map_prod_map P₀ P₁ RStar.measurable_ofReal measurable_const,
      Measure.map_const, measure_univ, one_smul]
  have h2_eq : ((Measure.dirac RStar.star).prod (P₁.map RStar.ofReal)).map
      (fun p : RStar × RStar ↦ combine0 p.1 p.2) =
      (Measure.dirac RStar.star).prod (P₁.map RStar.ofReal) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_combine0 hS, Measure.prod_apply (measurable_combine0 hS),
      Measure.prod_apply hS,
      lintegral_dirac' RStar.star (measurable_measure_prodMk_left (measurable_combine0 hS)),
      lintegral_dirac' RStar.star (measurable_measure_prodMk_left hS)]; rfl
  rw [mem_causalRealisableModel_iff]
  refine ⟨hq0, hq1, hη0, hη1, γ.map causalMask,
    mem_causalMnar_iff.mpr ⟨γ, hγ_prob, hγ_fst, rfl⟩, ?_⟩
  rw [Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  simp only [Measure.add_prod, Measure.prod_smul_left,
    Measure.map_add _ _ measurable_combine0, Measure.map_smul _ measurable_combine0.aemeasurable,
    h1_eq, h2_eq, hQ_eq, smul_add, smul_smul]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul (by linarith)]
  congr 2; congr 2; ring

private lemma pi_prod_map_combine0 {n : ℕ} (M₀ M₁ : Measure RStar) [IsProbabilityMeasure M₀]
    [IsProbabilityMeasure M₁] :
    ((Measure.pi fun _ : Fin n ↦ M₀).prod (Measure.pi fun _ : Fin n ↦ M₁)).map
      (fun p : (Fin n → RStar) × (Fin n → RStar) ↦ fun i : Fin n ↦ combine0 (p.1 i) (p.2 i)) =
    Measure.pi fun _ : Fin n ↦ (M₀.prod M₁).map (fun p : RStar × RStar ↦ combine0 p.1 p.2) := by
  let M := (M₀.prod M₁).map (fun p : RStar × RStar ↦ combine0 p.1 p.2)
  have hmp := (measurePreserving_arrowProdEquivProdArrow RStar RStar (Fin n)
    (fun _ ↦ M₀) (fun _ ↦ M₁)).symm
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_combine0.aemeasurable).mpr inferInstance
  have _ : ∀ _ : Fin n, SigmaFinite M := fun _ ↦ inferInstance
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ M₀.prod M₁)
    (f := fun _ (p : RStar × RStar) ↦ combine0 p.1 p.2) (fun _ ↦ measurable_combine0.aemeasurable)
  have hmap_comp : Measurable
      (fun (z : Fin n → RStar × RStar) (i : Fin n) ↦ combine0 (z i).1 (z i).2) :=
    measurable_pi_iff.mpr fun i ↦ measurable_combine0.comp (measurable_pi_apply i)
  rw [← hpi, ← hmp.map_eq, Measure.map_map hmap_comp
    (MeasurableEquiv.arrowProdEquivProdArrow RStar RStar (Fin n)).symm.measurable]; rfl

private lemma mem_intervalSet_sub_shift_iff {l u : EReal} {θ₁ θ₀ : ℝ} :
    θ₀ ∈ intervalSet ((θ₁ : EReal) - u) ((θ₁ : EReal) - l) ↔ (θ₁ - θ₀) ∈ intervalSet l u := by
  have hlo : (θ₁ : EReal) - u ≤ (θ₀ : EReal) ↔ ((θ₁ - θ₀ : ℝ) : EReal) ≤ u := by
    induction u using EReal.rec with
    | bot => rw [EReal.sub_bot (EReal.coe_ne_bot θ₁)]
             simp only [top_le_iff, le_bot_iff, EReal.coe_ne_top, EReal.coe_ne_bot]
    | coe b =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
    | top => rw [EReal.sub_top]; simp only [bot_le, le_top]
  have hhi : (θ₀ : EReal) ≤ (θ₁ : EReal) - l ↔ l ≤ ((θ₁ - θ₀ : ℝ) : EReal) := by
    induction l using EReal.rec with
    | bot => rw [EReal.sub_bot (EReal.coe_ne_bot θ₁)]; simp only [le_top, bot_le]
    | coe a =>
      simp only [← EReal.coe_sub, EReal.coe_le_coe_iff]; constructor <;> intro h <;> linarith
    | top => rw [EReal.sub_top]
             simp only [le_bot_iff, top_le_iff, EReal.coe_ne_bot, EReal.coe_ne_top]
  simp only [mem_intervalSet_iff, hlo, hhi, and_comm]

private lemma intervalLength_sub_shift (θ₁ : ℝ) (l u : EReal) :
    intervalLength ((θ₁ : EReal) - u) ((θ₁ : EReal) - l) = intervalLength l u := by
  have himg : intervalSet ((θ₁ : EReal) - u) ((θ₁ : EReal) - l) =
      (fun x : ℝ ↦ θ₁ - x) '' intervalSet l u := by
    ext x; exact ⟨fun hx ↦ ⟨θ₁ - x, mem_intervalSet_sub_shift_iff.mp hx, by ring⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mem_intervalSet_sub_shift_iff.mpr (by simpa)⟩
  have hiso : Isometry (fun x : ℝ ↦ θ₁ - x) := Isometry.of_dist_eq fun x y ↦ by
    rw [Real.dist_eq, Real.dist_eq, show θ₁ - x - (θ₁ - y) = -(x - y) by ring, abs_neg]
  rw [intervalLength_def, intervalLength_def, himg, hiso.ediam_image]

private lemma mem_intervalSet_neg_iff {l u : EReal} {x : ℝ} :
    x ∈ intervalSet (-u) (-l) ↔ (-x) ∈ intervalSet l u := by
  simp only [mem_intervalSet_iff, EReal.neg_le, EReal.le_neg, EReal.coe_neg, and_comm]

private lemma intervalLength_neg (l u : EReal) : intervalLength (-u) (-l) = intervalLength l u := by
  have himg : intervalSet (-u) (-l) = (fun x : ℝ ↦ -x) '' intervalSet l u := by
    ext x; exact ⟨fun hx ↦ ⟨-x, mem_intervalSet_neg_iff.mp hx, by ring⟩,
      fun ⟨y, hy, hyx⟩ ↦ hyx ▸ mem_intervalSet_neg_iff.mpr (by simpa)⟩
  have hiso : Isometry (fun x : ℝ ↦ -x) := Isometry.of_dist_eq fun x y ↦ by simp [Real.dist_eq]
  rw [intervalLength_def, intervalLength_def, himg, hiso.ediam_image]

private lemma exists_causalParam_fst {n : ℕ} {ε₁ ε₂ : ℝ} (hε : (ε₁, ε₂) ∈ epsPrimeSet n) :
    ∃ q η, (q, η) ∈ causalParamSet n ∧ (1 - η) * q = ε₁ ∧ η = ε₂ := by
  rw [mem_epsPrimeSet_iff] at hε; rcases hε with ⟨h1, h2, h12⟩
  have hnn : (0 : ℝ) ≤ 1 / (2 * (n : ℝ)) := by positivity
  by_cases h2eq : ε₂ = 1
  · have hzero : 1 / (2 * (n : ℝ)) = 0 := by linarith
    refine ⟨0, 1, ?_, by linarith, h2eq.symm⟩
    rw [mem_causalParamSet_iff, hzero]; norm_num
  · have h2lt : ε₂ < 1 := lt_of_le_of_ne (by linarith) h2eq
    have hden : 0 < 1 - ε₂ := sub_pos.mpr h2lt
    refine ⟨ε₁ / (1 - ε₂), ε₂, ?_, by field_simp [hden.ne'], rfl⟩
    rw [mem_causalParamSet_iff]
    refine ⟨div_nonneg h1 hden.le, (div_le_one hden).mpr (by linarith), h2, h2lt.le,
      (min_le_left _ _).trans ?_⟩
    rw [mul_div_cancel₀ ε₁ hden.ne']; exact h12

private lemma measurable_induceMap {n : ℕ} {Aux : Type} [MeasurableSpace Aux] :
    Measurable (fun q : (Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
      (q.1.1, fun i : Fin n ↦ combine0 (q.2 i) (q.1.2 i))) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i ↦ ?_)
  change Measurable (fun q : (Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
    (fun p : RStar × RStar ↦ combine0 p.1 p.2) (q.2 i, q.1.2 i))
  exact measurable_combine0.comp (((measurable_pi_apply i).comp measurable_snd).prodMk
    ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst)))

private def induceRandCI0 {n : ℕ} (ciATE : RandCausalConfidenceInterval n)
    (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] : RandConfidenceInterval n where
  Aux := ciATE.Aux × (Fin n → RStar)
  instMeas := inferInstance
  auxMeasure := ciATE.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ P₁.map RStar.ofReal)
  isProb := by
    have : IsProbabilityMeasure (P₁.map RStar.ofReal) :=
      (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
    infer_instance
  lower p z₀ := ((∫ x, x ∂P₁ : ℝ) : EReal) - ciATE.upper p.1 (fun i ↦ combine0 (z₀ i) (p.2 i))
  upper p z₀ := ((∫ x, x ∂P₁ : ℝ) : EReal) - ciATE.lower p.1 (fun i ↦ combine0 (z₀ i) (p.2 i))
  measurable_lower := measurable_const.sub (ciATE.measurable_upper.comp measurable_induceMap)
  measurable_upper := measurable_const.sub (ciATE.measurable_lower.comp measurable_induceMap)

private lemma induceRandCI0_joint_map {n : ℕ} (ciATE : RandCausalConfidenceInterval n)
    (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] (M₀' : Measure RStar) [IsProbabilityMeasure M₀'] :
    let M : Measure (RStar × RStar) :=
      (M₀'.prod (P₁.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2)
    ((ciATE.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ P₁.map RStar.ofReal)).prod
        (Measure.pi fun _ : Fin n ↦ M₀')).map
      (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
        (q.1.1, fun i : Fin n ↦ combine0 (q.2 i) (q.1.2 i))) = ciATE.jointMeasure M := by
  intro M
  have : IsProbabilityMeasure (P₁.map RStar.ofReal) :=
    (Measure.isProbabilityMeasure_map_iff RStar.measurable_ofReal.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure M :=
    (Measure.isProbabilityMeasure_map_iff measurable_combine0.aemeasurable).mpr inferInstance
  let μ₁ := Measure.pi fun _ : Fin n ↦ P₁.map RStar.ofReal
  let μ₀ := Measure.pi fun _ : Fin n ↦ M₀'
  have hperm_meas : Measurable (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
      (q.1.1, (q.2, q.1.2))) :=
    (measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
  have h1 : ((ciATE.auxMeasure.prod μ₁).prod μ₀).map
      (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦ (q.1.1, (q.2, q.1.2))) =
      ciATE.auxMeasure.prod (μ₀.prod μ₁) := by
    have hcomp : (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
        (q.1.1, (q.2, q.1.2))) = Prod.map id Prod.swap ∘ MeasurableEquiv.prodAssoc := rfl
    rw [hcomp, ← Measure.map_map (measurable_id.prodMap measurable_swap)
        MeasurableEquiv.prodAssoc.measurable,
      (measurePreserving_prodAssoc ciATE.auxMeasure μ₁ μ₀).map_eq,
      ← Measure.map_prod_map ciATE.auxMeasure (μ₁.prod μ₀) measurable_id measurable_swap,
      Measure.map_id, Measure.prod_swap]
  let g : (Fin n → RStar) × (Fin n → RStar) → Fin n → RStar × RStar :=
    fun p i ↦ combine0 (p.1 i) (p.2 i)
  have hcomb_meas : Measurable g := measurable_pi_iff.mpr fun i ↦ by
    change Measurable (fun p : (Fin n → RStar) × (Fin n → RStar) ↦
      (fun q : RStar × RStar ↦ combine0 q.1 q.2) (p.1 i, p.2 i))
    exact measurable_combine0.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  rw [RandCausalConfidenceInterval.jointMeasure_def,
    show (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦
        (q.1.1, fun i : Fin n ↦ combine0 (q.2 i) (q.1.2 i))) = Prod.map id g ∘
      (fun q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) ↦ (q.1.1, (q.2, q.1.2))) from rfl,
    ← Measure.map_map (measurable_id.prodMap hcomb_meas) hperm_meas, h1,
    ← Measure.map_prod_map ciATE.auxMeasure (μ₀.prod μ₁) measurable_id hcomb_meas,
    Measure.map_id, pi_prod_map_combine0 M₀' (P₁.map RStar.ofReal)]

private lemma induceRandCI0_covProb {n : ℕ} (ciATE : RandCausalConfidenceInterval n)
    (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] (M₀' : Measure RStar) [IsProbabilityMeasure M₀']
    (θ₀ : ℝ) :
    (induceRandCI0 ciATE P₁).jointMeasure M₀'
        {p | θ₀ ∈ (induceRandCI0 ciATE P₁).set p.1 p.2} =
      ciATE.jointMeasure
        ((M₀'.prod (P₁.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2))
        {p | (∫ x, x ∂P₁) - θ₀ ∈ ciATE.set p.1 p.2} := by
  let θ₁ := ∫ x, x ∂P₁
  let f : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) →
      ciATE.Aux × (Fin n → RStar × RStar) :=
    fun q ↦ (q.1.1, fun i ↦ combine0 (q.2 i) (q.1.2 i))
  have hpre : {q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) |
        θ₀ ∈ intervalSet ((θ₁ : EReal) - ciATE.upper (f q).1 (f q).2)
          ((θ₁ : EReal) - ciATE.lower (f q).1 (f q).2)} =
      f ⁻¹' {p | θ₁ - θ₀ ∈ ciATE.set p.1 p.2} := by
    ext ⟨⟨ω, y₁⟩, z₀⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, RandCausalConfidenceInterval.set_def, f]
    exact mem_intervalSet_sub_shift_iff
  have hlhs : (induceRandCI0 ciATE P₁).jointMeasure M₀'
      {p | θ₀ ∈ (induceRandCI0 ciATE P₁).set p.1 p.2} =
      ((ciATE.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ P₁.map RStar.ofReal)).prod
        (Measure.pi fun _ : Fin n ↦ M₀'))
        {q | θ₀ ∈ intervalSet ((θ₁ : EReal) - ciATE.upper (f q).1 (f q).2)
          ((θ₁ : EReal) - ciATE.lower (f q).1 (f q).2)} := by
    rw [RandConfidenceInterval.jointMeasure_def]; simp_rw [RandConfidenceInterval.set_def]; rfl
  rw [hlhs, hpre, ← Measure.map_apply measurable_induceMap (ciATE.measurableSet_mem_prod _),
    induceRandCI0_joint_map ciATE P₁ M₀']

private lemma induceRandCI0_lenGeProb {n : ℕ} (ciATE : RandCausalConfidenceInterval n)
    (P₁ : Measure ℝ) [IsProbabilityMeasure P₁] (M₀' : Measure RStar) [IsProbabilityMeasure M₀']
    (r : ℝ) :
    (induceRandCI0 ciATE P₁).jointMeasure M₀'
        {p | ENNReal.ofReal r ≤ (induceRandCI0 ciATE P₁).length p.1 p.2} =
      ciATE.jointMeasure
        ((M₀'.prod (P₁.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2))
        {p | ENNReal.ofReal r ≤ ciATE.length p.1 p.2} := by
  let θ₁ := ∫ x, x ∂P₁
  let f : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) →
      ciATE.Aux × (Fin n → RStar × RStar) :=
    fun q ↦ (q.1.1, fun i ↦ combine0 (q.2 i) (q.1.2 i))
  have hpre : {q : (ciATE.Aux × (Fin n → RStar)) × (Fin n → RStar) |
        ENNReal.ofReal r ≤ intervalLength ((θ₁ : EReal) - ciATE.upper (f q).1 (f q).2)
          ((θ₁ : EReal) - ciATE.lower (f q).1 (f q).2)} =
      f ⁻¹' {p | ENNReal.ofReal r ≤ ciATE.length p.1 p.2} := by
    ext ⟨⟨ω, y₁⟩, z₀⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, RandCausalConfidenceInterval.length_def, f]
    rw [intervalLength_sub_shift]
  have hlhs : (induceRandCI0 ciATE P₁).jointMeasure M₀'
      {p | ENNReal.ofReal r ≤ (induceRandCI0 ciATE P₁).length p.1 p.2} =
      ((ciATE.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ P₁.map RStar.ofReal)).prod
        (Measure.pi fun _ : Fin n ↦ M₀'))
        {q | ENNReal.ofReal r ≤ intervalLength ((θ₁ : EReal) - ciATE.upper (f q).1 (f q).2)
          ((θ₁ : EReal) - ciATE.lower (f q).1 (f q).2)} := by
    rw [RandConfidenceInterval.jointMeasure_def]; simp_rw [RandConfidenceInterval.length_def]; rfl
  rw [hlhs, hpre, ← Measure.map_apply measurable_induceMap (ciATE.measurableSet_length_ge_prod r),
    induceRandCI0_joint_map ciATE P₁ M₀']

private lemma isProb_of_map_fst {P : Measure (ℝ × ℝ)}
    (h : IsProbabilityMeasure (P.map Prod.fst)) : IsProbabilityMeasure P := ⟨by
  have h1 := Measure.map_apply measurable_fst MeasurableSet.univ (μ := P)
  rw [Set.preimage_univ, measure_univ] at h1; exact h1.symm⟩

private lemma isProb_of_map_snd {P : Measure (ℝ × ℝ)}
    (h : IsProbabilityMeasure (P.map Prod.snd)) : IsProbabilityMeasure P := ⟨by
  have h1 := Measure.map_apply measurable_snd MeasurableSet.univ (μ := P)
  rw [Set.preimage_univ, measure_univ] at h1; exact h1.symm⟩

private lemma minimaxLengthNonparamRand_eq_zero_of_no_prob {n : ℕ} {α : ℝ}
    {PSet : Set (Measure ℝ)} {E : Set (ℝ × ℝ)} {ε₁ ε₂ : ℝ}
    (hempty : ∀ P ∈ PSet, ¬ IsProbabilityMeasure P) :
    minimaxLengthNonparamRand n α PSet (ciClassNonparamRand n α PSet E) ε₁ ε₂ = 0 := by
  let ciUniv : RandConfidenceInterval n :=
    { Aux := Unit, instMeas := inferInstance, auxMeasure := Measure.dirac (),
      isProb := inferInstance, lower := fun _ _ ↦ ⊥, upper := fun _ _ ↦ ⊤,
      measurable_lower := measurable_const, measurable_upper := measurable_const }
  have hmem : ciUniv ∈ ciClassNonparamRand n α PSet E := fun P hP hPprob ↦ (hempty P hP hPprob).elim
  rw [minimaxLengthNonparamRand_def]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]
  refine (iInf₂_le (ε : ℝ) ⟨NNReal.coe_pos.mpr hε, (iInf₂_le ciUniv hmem).trans ?_⟩).trans
    (by simp)
  exact iSup₂_le fun P hP ↦ iSup_le fun hPprob ↦ (hempty P hP hPprob).elim

private lemma prop_ATE_lower_bound_rand_fst {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    (hprod : ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) ''
        {P ∈ PSet | IsProbabilityMeasure P},
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P},
        P₀.prod P₁ ∈ PSet)
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
      (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
        (epsPrimeSet n))
      ((1 - η) * q) η ≤
      minimaxLengthATERand n α PSet (ciClassATERand n α PSet (causalParamSet n)) q η := by
  let PSet₀ := (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet
  let PSetProb := {P ∈ PSet | IsProbabilityMeasure P}
  by_cases hne : ∃ P ∈ PSet, IsProbabilityMeasure P
  · rcases hne with ⟨P_ref, hPref_mem, hPref_prob⟩
    let P₁_ref : Measure ℝ := P_ref.map Prod.snd
    have : IsProbabilityMeasure P₁_ref :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hPref_prob
    have hP1ref_mem : P₁_ref ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSetProb :=
      ⟨P_ref, ⟨hPref_mem, hPref_prob⟩, rfl⟩
    rw [minimaxLengthNonparamRand_def, minimaxLengthATERand_def]
    refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, le_trans ?_ hinf⟩
    refine le_iInf₂ fun ciATE hciATE ↦ ?_
    have hci₀_mem : induceRandCI0 ciATE P₁_ref ∈ ciClassNonparamRand n α PSet₀ (epsPrimeSet n) := by
      rw [mem_ciClassNonparamRand_iff]
      rintro P₀ ⟨P', hP', rfl⟩ hP₀prob ε₁ ε₂ hε M₀' hM₀'
      have : IsProbabilityMeasure M₀' := realisableModel.isProbabilityMeasure hM₀'
      have hP'prob : IsProbabilityMeasure P' := isProb_of_map_fst hP₀prob
      obtain ⟨q', η', hq'η', hmul, rfl⟩ := exists_causalParam_fst hε
      rw [mem_causalParamSet_iff] at hq'η'
      let M := (M₀'.prod (P₁_ref.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2)
      have hcov := (mem_ciClassATERand_iff.mp hciATE) ((P'.map Prod.fst).prod P₁_ref)
        (hprod _ ⟨P', ⟨hP', hP'prob⟩, rfl⟩ P₁_ref hP1ref_mem) inferInstance q' η'
        (mem_causalParamSet_iff.mpr hq'η') M
        (combine0_lift_mem hq'η'.1 hq'η'.2.1 hq'η'.2.2.1 hq'η'.2.2.2.1 (by rwa [hmul]))
      rwa [ate_prod (P'.map Prod.fst) P₁_ref, ← induceRandCI0_covProb ciATE P₁_ref M₀' _] at hcov
    refine (iInf₂_le (induceRandCI0 ciATE P₁_ref) hci₀_mem).trans
      (iSup₂_le fun P₀ hP₀ ↦ iSup_le fun hP₀prob ↦ iSup₂_le fun M₀' hM₀' ↦ ?_)
    rcases hP₀ with ⟨P', hP', rfl⟩
    have hP'prob : IsProbabilityMeasure P' := isProb_of_map_fst hP₀prob
    have : IsProbabilityMeasure M₀' := realisableModel.isProbabilityMeasure hM₀'
    let M := (M₀'.prod (P₁_ref.map RStar.ofReal)).map (fun p : RStar × RStar ↦ combine0 p.1 p.2)
    rw [induceRandCI0_lenGeProb ciATE P₁_ref M₀' r]
    exact le_iSup_of_le ((P'.map Prod.fst).prod P₁_ref) <|
      le_iSup_of_le (hprod _ ⟨P', ⟨hP', hP'prob⟩, rfl⟩ P₁_ref hP1ref_mem) <|
      le_iSup_of_le inferInstance <| le_iSup_of_le M <|
      le_iSup_of_le (combine0_lift_mem hq0 hq1 hη0 hη1 hM₀') le_rfl
  · push Not at hne
    refine (minimaxLengthNonparamRand_eq_zero_of_no_prob ?_).symm ▸ zero_le
    rintro P₀ ⟨P, hP, rfl⟩ hP0prob; exact hne P hP (isProb_of_map_fst hP0prob)

private lemma measurable_swapJoint {n : ℕ} {Aux : Type} [MeasurableSpace Aux] :
    Measurable (fun q : Aux × (Fin n → RStar × RStar) ↦ (q.1, fun i : Fin n ↦ (q.2 i).swap)) :=
  measurable_fst.prodMk (measurable_pi_iff.mpr fun i ↦
    measurable_swap.comp ((measurable_pi_apply i).comp measurable_snd))

private def swapNegRandCI {n : ℕ} (ci : RandCausalConfidenceInterval n) :
    RandCausalConfidenceInterval n where
  Aux := ci.Aux; instMeas := ci.instMeas; auxMeasure := ci.auxMeasure; isProb := ci.isProb
  lower ω z := -ci.upper ω (fun i ↦ (z i).swap)
  upper ω z := -ci.lower ω (fun i ↦ (z i).swap)
  measurable_lower := (ci.measurable_upper.comp measurable_swapJoint).neg
  measurable_upper := (ci.measurable_lower.comp measurable_swapJoint).neg

private lemma swapNegRandCI_joint_map {n : ℕ} (ci : RandCausalConfidenceInterval n)
    (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] :
    (ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M)).map
      (fun q : ci.Aux × (Fin n → RStar × RStar) ↦ (q.1, fun i : Fin n ↦ (q.2 i).swap)) =
      ci.jointMeasure (M.map Prod.swap) := by
  have : IsProbabilityMeasure (M.map Prod.swap) :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance
  have _ : ∀ _ : Fin n, SigmaFinite (M.map Prod.swap) := fun _ ↦ inferInstance
  have hswap_pi : Measurable (fun z : Fin n → RStar × RStar ↦ fun i : Fin n ↦ (z i).swap) :=
    measurable_pi_iff.mpr fun i ↦ measurable_swap.comp (measurable_pi_apply i)
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin n ↦ M) (f := fun _ ↦ Prod.swap)
    (fun _ ↦ measurable_swap.aemeasurable)
  rw [RandCausalConfidenceInterval.jointMeasure_def]
  change (ci.auxMeasure.prod (Measure.pi fun _ ↦ M)).map
    (Prod.map id (fun z : Fin n → RStar × RStar ↦ fun i : Fin n ↦ (z i).swap)) = _
  rw [← Measure.map_prod_map ci.auxMeasure (Measure.pi fun _ ↦ M) measurable_id hswap_pi,
    Measure.map_id, hpi]

private lemma swapNegRandCI_covProb {n : ℕ} (ci : RandCausalConfidenceInterval n)
    (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] (θ : ℝ) :
    (swapNegRandCI ci).jointMeasure M {p | -θ ∈ (swapNegRandCI ci).set p.1 p.2} =
      ci.jointMeasure (M.map Prod.swap) {p | θ ∈ ci.set p.1 p.2} := by
  let f : ci.Aux × (Fin n → RStar × RStar) → ci.Aux × (Fin n → RStar × RStar) :=
    fun q ↦ (q.1, fun i ↦ (q.2 i).swap)
  have hpre : {q | -θ ∈ intervalSet (-ci.upper (f q).1 (f q).2) (-ci.lower (f q).1 (f q).2)} =
      f ⁻¹' {p | θ ∈ ci.set p.1 p.2} := by
    ext ⟨ω, z⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, RandCausalConfidenceInterval.set_def, f]
    rw [mem_intervalSet_neg_iff, neg_neg]
  have hlhs : (swapNegRandCI ci).jointMeasure M {p | -θ ∈ (swapNegRandCI ci).set p.1 p.2} =
      (ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M))
        {q | -θ ∈ intervalSet (-ci.upper (f q).1 (f q).2) (-ci.lower (f q).1 (f q).2)} := by
    rw [RandCausalConfidenceInterval.jointMeasure_def]
    simp_rw [RandCausalConfidenceInterval.set_def]; rfl
  rw [hlhs, hpre, ← Measure.map_apply measurable_swapJoint (ci.measurableSet_mem_prod θ),
    swapNegRandCI_joint_map]

private lemma swapNegRandCI_lenGeProb {n : ℕ} (ci : RandCausalConfidenceInterval n)
    (M : Measure (RStar × RStar)) [IsProbabilityMeasure M] (r : ℝ) :
    (swapNegRandCI ci).jointMeasure M {p | ENNReal.ofReal r ≤ (swapNegRandCI ci).length p.1 p.2} =
      ci.jointMeasure (M.map Prod.swap) {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
  let f : ci.Aux × (Fin n → RStar × RStar) → ci.Aux × (Fin n → RStar × RStar) :=
    fun q ↦ (q.1, fun i ↦ (q.2 i).swap)
  have hpre : {q | ENNReal.ofReal r ≤ intervalLength
        (-ci.upper (f q).1 (f q).2) (-ci.lower (f q).1 (f q).2)} =
      f ⁻¹' {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
    ext ⟨ω, z⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, RandCausalConfidenceInterval.length_def, f]
    rw [intervalLength_neg]
  have hlhs : (swapNegRandCI ci).jointMeasure M
      {p | ENNReal.ofReal r ≤ (swapNegRandCI ci).length p.1 p.2} =
      (ci.auxMeasure.prod (Measure.pi fun _ : Fin n ↦ M))
        {q | ENNReal.ofReal r ≤ intervalLength
          (-ci.upper (f q).1 (f q).2) (-ci.lower (f q).1 (f q).2)} := by
    rw [RandCausalConfidenceInterval.jointMeasure_def]
    simp_rw [RandCausalConfidenceInterval.length_def]; rfl
  rw [hlhs, hpre, ← Measure.map_apply measurable_swapJoint (ci.measurableSet_length_ge_prod r),
    swapNegRandCI_joint_map]

private lemma minimaxLengthATERand_swap {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    (q η : ℝ) :
    let PSet' := (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.swap) '' {P ∈ PSet | IsProbabilityMeasure P}
    minimaxLengthATERand n α PSet' (ciClassATERand n α PSet' (causalParamSet n)) (1 - q) η ≤
      minimaxLengthATERand n α PSet (ciClassATERand n α PSet (causalParamSet n)) q η := by
  intro PSet'
  rw [minimaxLengthATERand_def, minimaxLengthATERand_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, le_trans ?_ hinf⟩
  refine le_iInf₂ fun ci hci ↦ ?_
  have hci'_mem : swapNegRandCI ci ∈ ciClassATERand n α PSet' (causalParamSet n) := by
    rw [mem_ciClassATERand_iff]
    rintro P' ⟨P, ⟨hP, hPprob⟩, rfl⟩ _ q' η' hq'η' M' hM'
    have hM'prob : IsProbabilityMeasure M' := causalRealisableModel.isProbabilityMeasure hM'
    have hparam : (1 - q', η') ∈ causalParamSet n := by
      rw [mem_causalParamSet_iff] at hq'η' ⊢
      refine ⟨by linarith, by linarith, hq'η'.2.2.1, hq'η'.2.2.2.1, ?_⟩
      rw [sub_sub_cancel, min_comm]; exact hq'η'.2.2.2.2
    rw [ate_swap P, swapNegRandCI_covProb ci M' (ate P)]
    exact (mem_ciClassATERand_iff.mp hci) P hP hPprob (1 - q') η' hparam
      (M'.map Prod.swap) (causalRealisableModel_map_swap (by rwa [sub_sub_cancel]))
  refine (iInf₂_le (swapNegRandCI ci) hci'_mem).trans
    (iSup₂_le fun P' hP' ↦ iSup_le fun _ ↦ iSup₂_le fun M' hM' ↦ ?_)
  rcases hP' with ⟨P, ⟨hP, hPprob⟩, rfl⟩
  have hM'prob : IsProbabilityMeasure M' := causalRealisableModel.isProbabilityMeasure hM'
  rw [swapNegRandCI_lenGeProb ci M' r]
  exact le_iSup_of_le P <| le_iSup_of_le hP <| le_iSup_of_le hPprob <|
    le_iSup_of_le (M'.map Prod.swap) <| le_iSup_of_le (causalRealisableModel_map_swap hM') le_rfl

private lemma minimaxLengthNonparamRand_congr_prob {n : ℕ} {α : ℝ}
    {S₁ S₂ : Set (Measure ℝ)} (h : ∀ P, (P ∈ S₁ ∧ IsProbabilityMeasure P) ↔
      (P ∈ S₂ ∧ IsProbabilityMeasure P)) (E : Set (ℝ × ℝ)) (ε₁ ε₂ : ℝ) :
    minimaxLengthNonparamRand n α S₁ (ciClassNonparamRand n α S₁ E) ε₁ ε₂ =
      minimaxLengthNonparamRand n α S₂ (ciClassNonparamRand n α S₂ E) ε₁ ε₂ := by
  have hC : ciClassNonparamRand n α S₁ E = ciClassNonparamRand n α S₂ E := by
    ext ci; simp only [mem_ciClassNonparamRand_iff]
    exact ⟨fun hc P hP2 hPp ↦ hc P ((h P).mpr ⟨hP2, hPp⟩).1 hPp,
           fun hc P hP1 hPp ↦ hc P ((h P).mp ⟨hP1, hPp⟩).1 hPp⟩
  have hsup : ∀ r : ℝ,
      (⨅ ci ∈ ciClassNonparamRand n α S₂ E, ⨆ P ∈ S₁, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) =
      (⨅ ci ∈ ciClassNonparamRand n α S₂ E, ⨆ P ∈ S₂, ⨆ (_ : IsProbabilityMeasure P),
        ⨆ M ∈ realisableModel P ε₁ ε₂,
          ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}) :=
    fun r ↦ iInf_congr fun ci ↦ iInf_congr fun _ ↦ le_antisymm
      (iSup₂_le fun P hP1 ↦ iSup_le fun hPp ↦ le_iSup_of_le P <|
        le_iSup_of_le ((h P).mp ⟨hP1, hPp⟩).1 <| le_iSup_of_le hPp le_rfl)
      (iSup₂_le fun P hP2 ↦ iSup_le fun hPp ↦ le_iSup_of_le P <|
        le_iSup_of_le ((h P).mpr ⟨hP2, hPp⟩).1 <| le_iSup_of_le hPp le_rfl)
  rw [minimaxLengthNonparamRand_def, minimaxLengthNonparamRand_def]; simp_rw [hC, hsup]

/-- Randomized Proposition `prop:ATE-lower-bound`. -/
theorem prop_ATE_lower_bound_rand {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    (hprod : ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet,
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet, P₀.prod P₁ ∈ PSet)
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    max
      (minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
        (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
          (epsPrimeSet n))
        ((1 - η) * q) η)
      (minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
        (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
          (epsPrimeSet n))
        ((1 - η) * (1 - q)) η) ≤
      minimaxLengthATERand n α PSet (ciClassATERand n α PSet (causalParamSet n)) q η := by
  have hprodProb :
      ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' {P ∈ PSet | IsProbabilityMeasure P},
        ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P},
          P₀.prod P₁ ∈ PSet := by
    rintro P₀ ⟨P, ⟨hP, -⟩, rfl⟩ P₁ ⟨Q, ⟨hQ, -⟩, rfl⟩; exact hprod _ ⟨P, hP, rfl⟩ _ ⟨Q, hQ, rfl⟩
  refine max_le (prop_ATE_lower_bound_rand_fst hprodProb hq0 hq1 hη0 hη1) ?_
  let PSet' := (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.swap) '' {P ∈ PSet | IsProbabilityMeasure P}
  have hfst' : (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet' =
      (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P} := by
    ext μ; constructor
    · rintro ⟨_, ⟨P, hP, rfl⟩, rfl⟩
      dsimp only; rw [Measure.map_map measurable_fst measurable_swap]; exact ⟨P, hP, rfl⟩
    · rintro ⟨P, hP, rfl⟩; refine ⟨P.map Prod.swap, ⟨P, hP, rfl⟩, ?_⟩
      dsimp only; rw [Measure.map_map measurable_fst measurable_swap]; rfl
  have hprod' :
      ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' {P ∈ PSet' | IsProbabilityMeasure P},
        ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet' | IsProbabilityMeasure P},
          P₀.prod P₁ ∈ PSet' := by
    rintro P₀ ⟨P', hP'mem, hP0eq⟩ P₁ ⟨Q', hQ'mem, hP1eq⟩
    rcases hP'mem.1 with ⟨P, ⟨hP, hPprob⟩, rfl⟩; rcases hQ'mem.1 with ⟨Q, ⟨hQ, hQprob⟩, rfl⟩
    subst hP0eq; subst hP1eq
    have : IsProbabilityMeasure (P.map Prod.snd) :=
      (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr hPprob
    have : IsProbabilityMeasure (Q.map Prod.fst) :=
      (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hQprob
    dsimp only; rw [Measure.map_map measurable_fst measurable_swap,
      Measure.map_map measurable_snd measurable_swap]
    exact ⟨(Q.map Prod.fst).prod (P.map Prod.snd),
      ⟨hprod _ ⟨Q, hQ, rfl⟩ _ ⟨P, hP, rfl⟩, inferInstance⟩, Measure.prod_swap⟩
  have h1 := prop_ATE_lower_bound_rand_fst (n := n) (α := α) (PSet := PSet') hprod'
    (q := 1 - q) (η := η) (by linarith) (by linarith) hη0 hη1
  rw [hfst'] at h1
  have hcongr : minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
      (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
        (epsPrimeSet n)) ((1 - η) * (1 - q)) η =
      minimaxLengthNonparamRand n α
        ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P})
        (ciClassNonparamRand n α
          ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' {P ∈ PSet | IsProbabilityMeasure P})
          (epsPrimeSet n)) ((1 - η) * (1 - q)) η := by
    refine minimaxLengthNonparamRand_congr_prob (fun μ ↦ ⟨?_, ?_⟩) _ _ _
    · rintro ⟨⟨P, hP, rfl⟩, hμp⟩; exact ⟨⟨P, ⟨hP, isProb_of_map_snd hμp⟩, rfl⟩, hμp⟩
    · rintro ⟨⟨P, ⟨hP, -⟩, rfl⟩, hμp⟩; exact ⟨⟨P, hP, rfl⟩, hμp⟩
  rw [hcongr]; exact h1.trans (minimaxLengthATERand_swap q η)

/-- Proposition `prop:ATE-lower-bound` for deterministic causal confidence intervals. -/
theorem prop_ATE_lower_bound {n : ℕ} {α : ℝ} {PSet : Set (Measure (ℝ × ℝ))}
    (hprod : ∀ P₀ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet,
      ∀ P₁ ∈ (fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet, P₀.prod P₁ ∈ PSet)
    {q η : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    max
      (minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
        (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.fst) '' PSet)
          (epsPrimeSet n))
        ((1 - η) * q) η)
      (minimaxLengthNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
        (ciClassNonparamRand n α ((fun P : Measure (ℝ × ℝ) ↦ P.map Prod.snd) '' PSet)
          (epsPrimeSet n))
        ((1 - η) * (1 - q)) η) ≤
      minimaxLengthATE n α PSet (ciClassATE n α PSet (causalParamSet n)) q η :=
  (prop_ATE_lower_bound_rand hprod hq0 hq1 hη0 hη1).trans (minimaxLengthATERand_le q η)

end CausalLowerBound

/-! ### Relation to Sensitivity Analysis (Section 4.1) -/

section SensitivityAnalysis

/-- Counterfactual mixture model of Bonvini and Kennedy (2022) on `(ℝ × ℝ) × Bool`. -/
def bonviniModel (P : Measure (ℝ × ℝ)) (q η : ℝ) : Set (Measure ((ℝ × ℝ) × Bool)) :=
  {Γ : Measure ((ℝ × ℝ) × Bool) | 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
    ∃ Q₁ : Measure ((ℝ × ℝ) × Bool), IsProbabilityMeasure Q₁ ∧ Q₁.map Prod.fst = P ∧
      Γ = ENNReal.ofReal (1 - η) •
            P.prod (ENNReal.ofReal (1 - q) • Measure.dirac false +
              ENNReal.ofReal q • Measure.dirac true) +
          ENNReal.ofReal η • Q₁}

lemma bonviniModel_def (P : Measure (ℝ × ℝ)) (q η : ℝ) :
    bonviniModel P q η =
      {Γ : Measure ((ℝ × ℝ) × Bool) | 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
        ∃ Q₁ : Measure ((ℝ × ℝ) × Bool), IsProbabilityMeasure Q₁ ∧ Q₁.map Prod.fst = P ∧
          Γ = ENNReal.ofReal (1 - η) •
                P.prod (ENNReal.ofReal (1 - q) • Measure.dirac false +
                  ENNReal.ofReal q • Measure.dirac true) +
              ENNReal.ofReal η • Q₁} := by rfl

lemma mem_bonviniModel_iff {P : Measure (ℝ × ℝ)} {q η : ℝ} {Γ : Measure ((ℝ × ℝ) × Bool)} :
    Γ ∈ bonviniModel P q η ↔ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ η ∧ η ≤ 1 ∧
      ∃ Q₁ : Measure ((ℝ × ℝ) × Bool), IsProbabilityMeasure Q₁ ∧ Q₁.map Prod.fst = P ∧
        Γ = ENNReal.ofReal (1 - η) •
              P.prod (ENNReal.ofReal (1 - q) • Measure.dirac false +
                ENNReal.ofReal q • Measure.dirac true) +
            ENNReal.ofReal η • Q₁ := by rfl

private lemma isProb_bernoulli (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure
      (ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true) :=
  ⟨by simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hq0, show 1 - q + q = 1 by ring, ENNReal.ofReal_one]⟩

lemma bonviniModel.isProbabilityMeasure {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {Γ : Measure ((ℝ × ℝ) × Bool)} (hΓ : Γ ∈ bonviniModel P q η) :
    IsProbabilityMeasure Γ := by
  rcases hΓ with ⟨hq0, hq1, hη0, _, Q₁, hQ₁, -, rfl⟩
  have := hQ₁; have := isProb_bernoulli q hq0 hq1
  refine ⟨by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) hη0, show 1 - η + η = 1 by ring, ENNReal.ofReal_one]⟩

lemma bonviniModel.map_fst {P : Measure (ℝ × ℝ)}
    {q η : ℝ} {Γ : Measure ((ℝ × ℝ) × Bool)} (hΓ : Γ ∈ bonviniModel P q η) :
    Γ.map Prod.fst = P := by
  rcases hΓ with ⟨hq0, hq1, hη0, _, Q₁, _, hQ₁fst, rfl⟩
  have := isProb_bernoulli q hq0 hq1
  simp only [Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_fst_prod, measure_univ, one_smul, hQ₁fst]
  rw [← add_smul, ← ENNReal.ofReal_add (by linarith) hη0, show 1 - η + η = 1 by ring,
    ENNReal.ofReal_one, one_smul]

private lemma prod_bernoulli_map_causalMask (P : Measure (ℝ × ℝ)) [IsProbabilityMeasure P] (q : ℝ) :
    (P.prod (ENNReal.ofReal (1 - q) • Measure.dirac false +
        ENNReal.ofReal q • Measure.dirac true)).map causalMask =
      ENNReal.ofReal (1 - q) •
          ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) +
        ENNReal.ofReal q •
          (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal) := by
  have := isProb_ofReal_fst P; have := isProb_ofReal_snd P
  simp only [Measure.prod_add, Measure.prod_smul_right, Measure.map_add _ _ measurable_causalMask,
    Measure.map_smul _ measurable_causalMask.aemeasurable]
  have hf : (P.prod (Measure.dirac false)).map causalMask =
      ((P.map Prod.fst).map RStar.ofReal).prod (Measure.dirac RStar.star) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_causalMask hS,
      Measure.prod_apply_symm (measurable_causalMask hS),
      lintegral_dirac' false (measurable_measure_prodMk_right (measurable_causalMask hS))]
    have hpre : {x : ℝ × ℝ | causalMask (x, false) ∈ S} =
        (fun x : ℝ × ℝ ↦ (RStar.ofReal x.1, RStar.star)) ⁻¹' S := by ext ⟨_, _⟩; simp
    change P {x : ℝ × ℝ | causalMask (x, false) ∈ S} = _
    rw [hpre, Measure.prod_apply_symm hS,
      lintegral_dirac' RStar.star (measurable_measure_prodMk_right hS),
      Measure.map_apply RStar.measurable_ofReal (measurable_prodMk_right hS),
      Measure.map_apply measurable_fst (RStar.measurable_ofReal (measurable_prodMk_right hS))]; rfl
  have ht : (P.prod (Measure.dirac true)).map causalMask =
      (Measure.dirac RStar.star).prod ((P.map Prod.snd).map RStar.ofReal) := by
    refine Measure.ext fun S hS ↦ ?_
    rw [Measure.map_apply measurable_causalMask hS,
      Measure.prod_apply_symm (measurable_causalMask hS),
      lintegral_dirac' true (measurable_measure_prodMk_right (measurable_causalMask hS))]
    have hpre : {x : ℝ × ℝ | causalMask (x, true) ∈ S} =
        (fun x : ℝ × ℝ ↦ (RStar.star, RStar.ofReal x.2)) ⁻¹' S := by ext ⟨_, _⟩; simp
    change P {x : ℝ × ℝ | causalMask (x, true) ∈ S} = _
    rw [hpre, Measure.prod_apply hS,
      lintegral_dirac' RStar.star (measurable_measure_prodMk_left hS),
      Measure.map_apply RStar.measurable_ofReal (measurable_prodMk_left hS),
      Measure.map_apply measurable_snd (RStar.measurable_ofReal (measurable_prodMk_left hS))]; rfl
  rw [hf, ht]

/-- Sensitivity constant
$\Lambda = (1 + \frac{\eta}{(1-\eta)(1-q)})(1 + \frac{\eta}{(1-\eta)q})$. -/
def marginalSensitivityConst (q η : ℝ) : ℝ :=
  (1 + η / ((1 - η) * (1 - q))) * (1 + η / ((1 - η) * q))

lemma marginalSensitivityConst_def (q η : ℝ) :
    marginalSensitivityConst q η =
      (1 + η / ((1 - η) * (1 - q))) * (1 + η / ((1 - η) * q)) := by rfl

/-- Tan's marginal sensitivity condition (`eq:marginal-sensitivity`). -/
def SatisfiesMarginalSensitivity (Γ : Measure ((ℝ × ℝ) × Bool)) (Λ : ℝ) : Prop :=
  let ν₀₁ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = true}]).map (fun p ↦ p.1.1)
  let ν₀₀ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = false}]).map (fun p ↦ p.1.1)
  let ν₁₁ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = true}]).map (fun p ↦ p.1.2)
  let ν₁₀ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = false}]).map (fun p ↦ p.1.2)
  1 ≤ Λ ∧
    ν₀₁ ≪ ν₀₀ ∧ (∀ᵐ y ∂ν₀₀, ENNReal.ofReal (1 / Λ) ≤ ν₀₁.rnDeriv ν₀₀ y ∧
      ν₀₁.rnDeriv ν₀₀ y ≤ ENNReal.ofReal Λ) ∧
    ν₁₁ ≪ ν₁₀ ∧ (∀ᵐ y ∂ν₁₀, ENNReal.ofReal (1 / Λ) ≤ ν₁₁.rnDeriv ν₁₀ y ∧
      ν₁₁.rnDeriv ν₁₀ y ≤ ENNReal.ofReal Λ)

lemma satisfiesMarginalSensitivity_def (Γ : Measure ((ℝ × ℝ) × Bool)) (Λ : ℝ) :
    SatisfiesMarginalSensitivity Γ Λ =
      let ν₀₁ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = true}]).map (fun p ↦ p.1.1)
      let ν₀₀ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = false}]).map (fun p ↦ p.1.1)
      let ν₁₁ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = true}]).map (fun p ↦ p.1.2)
      let ν₁₀ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = false}]).map (fun p ↦ p.1.2)
      (1 ≤ Λ ∧
        ν₀₁ ≪ ν₀₀ ∧ (∀ᵐ y ∂ν₀₀, ENNReal.ofReal (1 / Λ) ≤ ν₀₁.rnDeriv ν₀₀ y ∧
          ν₀₁.rnDeriv ν₀₀ y ≤ ENNReal.ofReal Λ) ∧
        ν₁₁ ≪ ν₁₀ ∧ (∀ᵐ y ∂ν₁₀, ENNReal.ofReal (1 / Λ) ≤ ν₁₁.rnDeriv ν₁₀ y ∧
          ν₁₁.rnDeriv ν₁₀ y ≤ ENNReal.ofReal Λ)) := by rfl

private lemma rnDeriv_bounds_of_measure_bounds (ν₁ ν₀ : Measure ℝ) [IsFiniteMeasure ν₁]
    [IsFiniteMeasure ν₀] {Λ : ℝ}
    (hbounds : ∀ B : Set ℝ, MeasurableSet B →
      ENNReal.ofReal (1 / Λ) * ν₀ B ≤ ν₁ B ∧ ν₁ B ≤ ENNReal.ofReal Λ * ν₀ B) :
    ν₁ ≪ ν₀ ∧ ∀ᵐ y ∂ν₀, ENNReal.ofReal (1 / Λ) ≤ ν₁.rnDeriv ν₀ y ∧
      ν₁.rnDeriv ν₀ y ≤ ENNReal.ofReal Λ := by
  have hac : ν₁ ≪ ν₀ := fun B hB0 ↦ by
    have hle := (hbounds (toMeasurable ν₀ B) (measurableSet_toMeasurable ν₀ B)).2
    rw [measure_toMeasurable, hB0, mul_zero] at hle
    exact le_antisymm ((measure_mono (subset_toMeasurable ν₀ B)).trans hle) zero_le
  refine ⟨hac, Filter.Eventually.and ?_ ?_⟩
  · refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite measurable_const fun B hB _ ↦ ?_
    rw [setLIntegral_const, ← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq ν₁ ν₀ hac]
    exact (hbounds B hB).1
  · refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv ν₁ ν₀)
      fun B hB _ ↦ ?_
    rw [setLIntegral_const, ← withDensity_apply _ hB, Measure.withDensity_rnDeriv_eq ν₁ ν₀ hac]
    exact (hbounds B hB).2

private lemma cond_ratio_bounds {Γ' : Measure ((ℝ × ℝ) × Bool)} [IsFiniteMeasure Γ']
    {Pj : Measure ℝ} {S : Set ((ℝ × ℝ) × Bool)} (hS : MeasurableSet S)
    {f : (ℝ × ℝ) × Bool → ℝ} (hf : Measurable f) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hB : ∀ B : Set ℝ, MeasurableSet B →
      ENNReal.ofReal a * Pj B ≤ Γ' (S ∩ f ⁻¹' B) ∧ Γ' (S ∩ f ⁻¹' B) ≤ ENNReal.ofReal b * Pj B)
    (huniv : ENNReal.ofReal a ≤ Γ' S ∧ Γ' S ≤ ENNReal.ofReal b) :
    IsFiniteMeasure ((Γ'[| S]).map f) ∧ ∀ B : Set ℝ, MeasurableSet B →
      ENNReal.ofReal (a / b) * Pj B ≤ ((Γ'[| S]).map f) B ∧
        ((Γ'[| S]).map f) B ≤ ENNReal.ofReal (b / a) * Pj B := by
  have hpos : 0 < Γ' S := (ENNReal.ofReal_pos.mpr ha).trans_le huniv.1
  have : IsProbabilityMeasure (Γ'[| S]) := ProbabilityTheory.cond_isProbabilityMeasure hpos.ne'
  refine ⟨Measure.isFiniteMeasure_map _ f, fun B hBmeas ↦ ?_⟩
  rw [Measure.map_apply hf hBmeas, ProbabilityTheory.cond_apply hS]
  have hinv_hi : (Γ' S)⁻¹ ≤ (ENNReal.ofReal a)⁻¹ := ENNReal.inv_le_inv.mpr huniv.1
  have hinv_lo : (ENNReal.ofReal b)⁻¹ ≤ (Γ' S)⁻¹ := ENNReal.inv_le_inv.mpr huniv.2
  have hBm := hB B hBmeas
  refine ⟨?_, ?_⟩
  · calc ENNReal.ofReal (a / b) * Pj B = (ENNReal.ofReal b)⁻¹ * (ENNReal.ofReal a * Pj B) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal b)⁻¹, ← div_eq_mul_inv,
            ← ENNReal.ofReal_div_of_pos hb]
      _ ≤ (Γ' S)⁻¹ * Γ' (S ∩ f ⁻¹' B) := by gcongr; exact hBm.1
  · calc (Γ' S)⁻¹ * Γ' (S ∩ f ⁻¹' B) ≤ (ENNReal.ofReal a)⁻¹ * (ENNReal.ofReal b * Pj B) := by
          gcongr; exact hBm.2
      _ = ENNReal.ofReal (b / a) * Pj B := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal a)⁻¹, ← div_eq_mul_inv,
            ← ENNReal.ofReal_div_of_pos ha]

private lemma bonvini_coord_cond_bounds {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    {Γ : Measure ((ℝ × ℝ) × Bool)} (hΓ : Γ ∈ bonviniModel P q η)
    {proj : ℝ × ℝ → ℝ} (hproj : Measurable proj) :
    let ν₁ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = true}]).map (fun p ↦ proj p.1)
    let ν₀ := (Γ[| {p : (ℝ × ℝ) × Bool | p.2 = false}]).map (fun p ↦ proj p.1)
    ν₁ ≪ ν₀ ∧ ∀ᵐ y ∂ν₀, ENNReal.ofReal (1 / marginalSensitivityConst q η) ≤ ν₁.rnDeriv ν₀ y ∧
      ν₁.rnDeriv ν₀ y ≤ ENNReal.ofReal (marginalSensitivityConst q η) := by
  intro ν₁ ν₀
  have hΓprob : IsProbabilityMeasure Γ := bonviniModel.isProbabilityMeasure hΓ
  rcases hΓ with ⟨-, -, -, -, Q₁, hQ₁, hQ₁fst, hΓeq⟩
  have : IsProbabilityMeasure Q₁ := hQ₁
  let β : Measure Bool :=
    ENNReal.ofReal (1 - q) • Measure.dirac false + ENNReal.ofReal q • Measure.dirac true
  have : IsProbabilityMeasure β := isProb_bernoulli q hq0.le hq1.le
  let Γ' : Measure ((ℝ × ℝ) × Bool) := ENNReal.ofReal (1 - η) • P.prod β + ENNReal.ofReal η • Q₁
  have hΓ'eq : Γ = Γ' := hΓeq
  have : IsFiniteMeasure Γ' := by rw [← hΓ'eq]; infer_instance
  let S₁ : Set ((ℝ × ℝ) × Bool) := {p | p.2 = true}
  let S₀ : Set ((ℝ × ℝ) × Bool) := {p | p.2 = false}
  have hS₁ : MeasurableSet S₁ := measurable_snd (MeasurableSet.singleton true)
  have hS₀ : MeasurableSet S₀ := measurable_snd (MeasurableSet.singleton false)
  have hproj' : Measurable (fun p : (ℝ × ℝ) × Bool ↦ proj p.1) := hproj.comp measurable_fst
  let Pj : Measure ℝ := P.map proj
  have : IsProbabilityMeasure Pj :=
    (Measure.isProbabilityMeasure_map_iff hproj.aemeasurable).mpr inferInstance
  have hQ1_le : ∀ S : Set ((ℝ × ℝ) × Bool), ∀ B : Set ℝ, MeasurableSet B →
      Q₁ (S ∩ (fun p ↦ proj p.1) ⁻¹' B) ≤ Pj B := fun S B hB ↦ by
    refine (measure_mono Set.inter_subset_right).trans (le_of_eq ?_)
    rw [← Measure.map_apply hproj' hB]
    change (Q₁.map (proj ∘ Prod.fst)) B = _
    rw [← Measure.map_map hproj measurable_fst, hQ₁fst]
  have hbound : ∀ (bval : Bool) (r : ℝ), 0 ≤ r → r ≤ 1 → β {bval} = ENNReal.ofReal r →
      ∀ B : Set ℝ, MeasurableSet B →
        ENNReal.ofReal ((1 - η) * r) * Pj B ≤
          Γ' ({p | p.2 = bval} ∩ (fun p ↦ proj p.1) ⁻¹' B) ∧
        Γ' ({p | p.2 = bval} ∩ (fun p ↦ proj p.1) ⁻¹' B) ≤
          ENNReal.ofReal ((1 - η) * r + η) * Pj B := by
    intro bval r hr0 hr1 hβval B hB
    have hset : ({p : (ℝ × ℝ) × Bool | p.2 = bval} ∩ (fun p ↦ proj p.1) ⁻¹' B) =
        (proj ⁻¹' B) ×ˢ {bval} := by ext ⟨x, b⟩; simp [and_comm]
    simp only [Γ', FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hset, Measure.prod_prod, (Measure.map_apply hproj hB).symm, hβval, ← hset,
      mul_comm (Pj B), ← mul_assoc, ← ENNReal.ofReal_mul (by linarith)]
    refine ⟨le_add_of_nonneg_right zero_le, ?_⟩
    calc ENNReal.ofReal ((1 - η) * r) * Pj B +
            ENNReal.ofReal η * Q₁ ({p | p.2 = bval} ∩ (fun p ↦ proj p.1) ⁻¹' B)
        ≤ ENNReal.ofReal ((1 - η) * r) * Pj B + ENNReal.ofReal η * Pj B := by
          gcongr; exact hQ1_le _ B hB
      _ = ENNReal.ofReal ((1 - η) * r + η) * Pj B := by
          rw [← add_mul, ← ENNReal.ofReal_add (by nlinarith) hη0]
  have hb1 := hbound true q hq0.le hq1.le (by simp [β])
  have hb0 := hbound false (1 - q) (by linarith) (by linarith) (by simp [β])
  have hu1 := hb1 Set.univ MeasurableSet.univ; have hu0 := hb0 Set.univ MeasurableSet.univ
  simp only [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at hu1 hu0
  have ha1_pos : 0 < (1 - η) * q := by nlinarith
  have ha0_pos : 0 < (1 - η) * (1 - q) := by nlinarith
  have hb1_pos : 0 < (1 - η) * q + η := by linarith
  have hb0_pos : 0 < (1 - η) * (1 - q) + η := by linarith
  obtain ⟨hfin1, hν1⟩ := cond_ratio_bounds hS₁ hproj' ha1_pos hb1_pos hb1 hu1
  obtain ⟨hfin0, hν0⟩ := cond_ratio_bounds hS₀ hproj' ha0_pos hb0_pos hb0 hu0
  have hΛ_eq : marginalSensitivityConst q η = (((1 - η) * (1 - q) + η) / ((1 - η) * (1 - q))) *
      (((1 - η) * q + η) / ((1 - η) * q)) := by
    rw [marginalSensitivityConst_def]; field_simp [ha1_pos.ne', ha0_pos.ne']
  have hΛ_pos : 0 < marginalSensitivityConst q η := by rw [hΛ_eq]; positivity
  dsimp only [ν₁, ν₀]; rw [hΓ'eq]; have := hfin1; have := hfin0
  refine rnDeriv_bounds_of_measure_bounds
    ((Γ'[| S₁]).map (fun p ↦ proj p.1)) ((Γ'[| S₀]).map (fun p ↦ proj p.1)) fun B hB ↦ ⟨?_, ?_⟩
  · have hmul : ENNReal.ofReal (1 / marginalSensitivityConst q η) * ENNReal.ofReal
        (((1 - η) * (1 - q) + η) / ((1 - η) * (1 - q))) =
        ENNReal.ofReal (((1 - η) * q) / ((1 - η) * q + η)) := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; rw [hΛ_eq]
      field_simp [ha1_pos.ne', ha0_pos.ne', hb1_pos.ne', hb0_pos.ne']
    calc ENNReal.ofReal (1 / marginalSensitivityConst q η) * ((Γ'[| S₀]).map (fun p ↦ proj p.1)) B
        ≤ ENNReal.ofReal (1 / marginalSensitivityConst q η) * (ENNReal.ofReal
            (((1 - η) * (1 - q) + η) / ((1 - η) * (1 - q))) * Pj B) := by gcongr; exact (hν0 B hB).2
      _ = ENNReal.ofReal (((1 - η) * q) / ((1 - η) * q + η)) * Pj B := by rw [← mul_assoc, hmul]
      _ ≤ ((Γ'[| S₁]).map (fun p ↦ proj p.1)) B := (hν1 B hB).1
  · have hmul : ENNReal.ofReal (marginalSensitivityConst q η) * ENNReal.ofReal
        (((1 - η) * (1 - q)) / ((1 - η) * (1 - q) + η)) =
        ENNReal.ofReal (((1 - η) * q + η) / ((1 - η) * q)) := by
      rw [← ENNReal.ofReal_mul hΛ_pos.le]; congr 1; rw [hΛ_eq]
      field_simp [ha1_pos.ne', ha0_pos.ne', hb1_pos.ne', hb0_pos.ne']
    calc ((Γ'[| S₁]).map (fun p ↦ proj p.1)) B
        ≤ ENNReal.ofReal (((1 - η) * q + η) / ((1 - η) * q)) * Pj B := (hν1 B hB).2
      _ = ENNReal.ofReal (marginalSensitivityConst q η) * (ENNReal.ofReal
            (((1 - η) * (1 - q)) / ((1 - η) * (1 - q) + η)) * Pj B) := by rw [← mul_assoc, hmul]
      _ ≤ ENNReal.ofReal (marginalSensitivityConst q η) *
            ((Γ'[| S₀]).map (fun p ↦ proj p.1)) B := by gcongr; exact (hν0 B hB).1

/-- Every counterfactual distribution in `bonviniModel P q η` satisfies Tan's marginal sensitivity
condition with `marginalSensitivityConst q η`. -/
theorem marginal_sensitivity_of_mem_bonviniModel {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη0 : 0 ≤ η) (hη1 : η < 1)
    {Γ : Measure ((ℝ × ℝ) × Bool)} (hΓ : Γ ∈ bonviniModel P q η) :
    SatisfiesMarginalSensitivity Γ (marginalSensitivityConst q η) := by
  have hΛ_ge1 : 1 ≤ marginalSensitivityConst q η := by
    rw [marginalSensitivityConst_def]
    have ha1 : 0 < (1 - η) * q := by nlinarith
    have ha0 : 0 < (1 - η) * (1 - q) := by nlinarith
    have _ := div_nonneg hη0 ha0.le; have _ := div_nonneg hη0 ha1.le; nlinarith
  have h0 := bonvini_coord_cond_bounds hq0 hq1 hη0 hη1 hΓ measurable_fst
  have h1 := bonvini_coord_cond_bounds hq0 hq1 hη0 hη1 hΓ measurable_snd
  rw [satisfiesMarginalSensitivity_def]; exact ⟨hΛ_ge1, h0.1, h0.2, h1.1, h1.2⟩

/-- Lemma `Lemma:MaringalSensitivity`. -/
theorem marginal_sensitivity {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hη1 : η < 1)
    {M : Measure (RStar × RStar)} (hM : M ∈ causalRealisableModel P q η) :
    ∃ Γ ∈ bonviniModel P q η, Γ.map causalMask = M ∧
      SatisfiesMarginalSensitivity Γ (marginalSensitivityConst q η) := by
  rw [mem_causalRealisableModel_iff] at hM; rcases hM with ⟨-, -, hη0, -, Q, hQ, rfl⟩
  rw [mem_causalMnar_iff] at hQ; rcases hQ with ⟨Q₁, hQ₁prob, hQ₁fst, rfl⟩
  let Γ : Measure ((ℝ × ℝ) × Bool) :=
    ENNReal.ofReal (1 - η) • P.prod (ENNReal.ofReal (1 - q) • Measure.dirac false +
      ENNReal.ofReal q • Measure.dirac true) + ENNReal.ofReal η • Q₁
  have hΓ_mem : Γ ∈ bonviniModel P q η := ⟨hq0.le, hq1.le, hη0, hη1.le, Q₁, hQ₁prob, hQ₁fst, rfl⟩
  refine ⟨Γ, hΓ_mem, ?_, marginal_sensitivity_of_mem_bonviniModel hq0 hq1 hη0 hη1 hΓ_mem⟩
  simp only [Γ, Measure.map_add _ _ measurable_causalMask,
    Measure.map_smul _ measurable_causalMask.aemeasurable, prod_bernoulli_map_causalMask P q]

/-- Observed-data map `(Y₀, Y₁, A) ↦ ((1 - A) Y₀ + A Y₁, A)` in Bonvini and Kennedy (2022). -/
def obsOutcome (p : (ℝ × ℝ) × Bool) : ℝ × Bool := (if p.2 then p.1.2 else p.1.1, p.2)

lemma obsOutcome_def (p : (ℝ × ℝ) × Bool) :
    obsOutcome p = (if p.2 then p.1.2 else p.1.1, p.2) := by rfl

lemma measurable_obsOutcome : Measurable obsOutcome :=
  (Measurable.ite (measurable_snd (MeasurableSet.singleton true))
    (measurable_snd.comp measurable_fst) (measurable_fst.comp measurable_fst)).prodMk
    measurable_snd

/-- Bijective encoding $\psi(Y, A) = ((1 - A) \ostar Y, A \ostar Y)$ (`main.tex:850`). -/
def bonviniPsi (y : ℝ) (a : Bool) : RStar × RStar := (ostar y (!a), ostar y a)

lemma bonviniPsi_def (y : ℝ) (a : Bool) : bonviniPsi y a = (ostar y (!a), ostar y a) := by rfl

/-- Measurable inverse $\psi^{-1}$ of `bonviniPsi` on `bonviniRange`. -/
def bonviniPsiInv (z : RStar × RStar) : ℝ × Bool :=
  if z.2.isReal then (z.2.toReal, true) else (z.1.toReal, false)

lemma bonviniPsiInv_def (z : RStar × RStar) :
    bonviniPsiInv z = if z.2.isReal then (z.2.toReal, true) else (z.1.toReal, false) := by rfl

/-- Exact range $(\mathbb{R} \times \{\star\}) \cup (\{\star\} \times \mathbb{R})$ of
`bonviniPsi`. -/
def bonviniRange : Set (RStar × RStar) :=
  {z : RStar × RStar | (z.1.isReal ∧ z.2 = RStar.star) ∨ (z.1 = RStar.star ∧ z.2.isReal)}

lemma bonviniRange_def :
    bonviniRange = {z : RStar × RStar |
      (z.1.isReal ∧ z.2 = RStar.star) ∨ (z.1 = RStar.star ∧ z.2.isReal)} := by rfl

lemma measurable_bonviniPsi : Measurable (Function.uncurry bonviniPsi) :=
  (measurable_ostar_uncurry.comp (measurable_fst.prodMk
    ((measurable_of_countable (fun b : Bool ↦ !b)).comp measurable_snd))).prodMk
    measurable_ostar_uncurry

lemma measurable_bonviniPsiInv : Measurable bonviniPsiInv :=
  Measurable.ite ((RStar.measurable_isReal.comp measurable_snd) (MeasurableSet.singleton true))
    ((RStar.measurable_toReal.comp measurable_snd).prodMk measurable_const)
    ((RStar.measurable_toReal.comp measurable_fst).prodMk measurable_const)

lemma bonviniPsiInv_comp_bonviniPsi (p : ℝ × Bool) :
    bonviniPsiInv (Function.uncurry bonviniPsi p) = p := by
  rcases p with ⟨y, a⟩; cases a <;> simp [bonviniPsi, bonviniPsiInv]

lemma bonviniPsi_comp_bonviniPsiInv {z : RStar × RStar} (hz : z ∈ bonviniRange) :
    Function.uncurry bonviniPsi (bonviniPsiInv z) = z := by
  rcases z with ⟨z₀, z₁⟩; rcases hz with ⟨h0, rfl⟩ | ⟨rfl, h1⟩
  · cases z₀ <;> simp_all [bonviniPsi, bonviniPsiInv]
  · cases z₁ <;> simp_all [bonviniPsi, bonviniPsiInv]

lemma bonviniPsi_injective : Function.Injective (Function.uncurry bonviniPsi) := fun p q h ↦ by
  simpa [bonviniPsiInv_comp_bonviniPsi] using congrArg bonviniPsiInv h

lemma bonviniPsi_range : Set.range (Function.uncurry bonviniPsi) = bonviniRange := by
  ext z; refine ⟨?_, fun hz ↦ ⟨bonviniPsiInv z, bonviniPsi_comp_bonviniPsiInv hz⟩⟩
  rintro ⟨⟨y, a⟩, rfl⟩; cases a <;> simp [bonviniPsi, bonviniRange]

lemma measurableSet_bonviniRange : MeasurableSet bonviniRange :=
  (((RStar.measurable_isReal.comp measurable_fst) (MeasurableSet.singleton true)).inter
    (measurable_snd RStar.measurableSet_singleton_star)).union
    ((measurable_fst RStar.measurableSet_singleton_star).inter
      ((RStar.measurable_isReal.comp measurable_snd) (MeasurableSet.singleton true)))

lemma bonviniPsi_measurableEmbedding : MeasurableEmbedding (Function.uncurry bonviniPsi) := by
  refine ⟨bonviniPsi_injective, measurable_bonviniPsi, fun {s} hs ↦ ?_⟩
  have heq : Function.uncurry bonviniPsi '' s = bonviniRange ∩ bonviniPsiInv ⁻¹' s := by
    ext z; exact ⟨fun ⟨p, hp, hpz⟩ ↦ ⟨bonviniPsi_range ▸ ⟨p, hpz⟩,
        by subst hpz; simpa [bonviniPsiInv_comp_bonviniPsi]⟩,
      fun ⟨hz, hinv⟩ ↦ ⟨bonviniPsiInv z, hinv, bonviniPsi_comp_bonviniPsiInv hz⟩⟩
  rw [heq]; exact measurableSet_bonviniRange.inter (measurable_bonviniPsiInv hs)

lemma bonviniPsi_obsOutcome (p : (ℝ × ℝ) × Bool) :
    Function.uncurry bonviniPsi (obsOutcome p) = causalMask p := by
  rcases p with ⟨⟨y₀, y₁⟩, a⟩; cases a <;> simp [bonviniPsi, obsOutcome]

/-- Model equivalence with Bonvini and Kennedy (2022) (`main.tex:843–853`). -/
theorem bonvini2022_model_equiv {P : Measure (ℝ × ℝ)} [IsProbabilityMeasure P]
    {q η : ℝ} {M : Measure (RStar × RStar)} :
    M ∈ causalRealisableModel P q η ↔
      ∃ Γ ∈ bonviniModel P q η,
        M = (Γ.map obsOutcome).map (Function.uncurry bonviniPsi) := by
  have hmap_eq : ∀ Γ : Measure ((ℝ × ℝ) × Bool),
      (Γ.map obsOutcome).map (Function.uncurry bonviniPsi) = Γ.map causalMask := fun Γ ↦ by
    rw [Measure.map_map measurable_bonviniPsi measurable_obsOutcome,
      show Function.uncurry bonviniPsi ∘ obsOutcome = causalMask from funext bonviniPsi_obsOutcome]
  constructor
  · intro hM; rw [mem_causalRealisableModel_iff] at hM
    rcases hM with ⟨hq0, hq1, hη0, hη1, Q, hQ, rfl⟩
    rw [mem_causalMnar_iff] at hQ; rcases hQ with ⟨Q₁, hQ₁prob, hQ₁fst, rfl⟩
    refine ⟨_, ⟨hq0, hq1, hη0, hη1, Q₁, hQ₁prob, hQ₁fst, rfl⟩, ?_⟩
    simp only [hmap_eq, Measure.map_add _ _ measurable_causalMask,
      Measure.map_smul _ measurable_causalMask.aemeasurable, prod_bernoulli_map_causalMask P q]
  · rintro ⟨Γ, hΓ, rfl⟩; rw [bonviniModel_def] at hΓ
    rcases hΓ with ⟨hq0, hq1, hη0, hη1, Q₁, hQ₁prob, hQ₁fst, rfl⟩
    rw [mem_causalRealisableModel_iff]
    refine ⟨hq0, hq1, hη0, hη1, Q₁.map causalMask,
      mem_causalMnar_iff.mpr ⟨Q₁, hQ₁prob, hQ₁fst, rfl⟩, ?_⟩
    simp only [hmap_eq, Measure.map_add _ _ measurable_causalMask,
      Measure.map_smul _ measurable_causalMask.aemeasurable, prod_bernoulli_map_causalMask P q]

/-- Converse recovery via $\psi^{-1}$. -/
theorem bonvini2022_inverse {Γ : Measure ((ℝ × ℝ) × Bool)} {M : Measure (RStar × RStar)}
    (hM : M = (Γ.map obsOutcome).map (Function.uncurry bonviniPsi)) :
    M.map bonviniPsiInv = Γ.map obsOutcome := by
  rw [hM, Measure.map_map measurable_bonviniPsiInv measurable_bonviniPsi,
    show bonviniPsiInv ∘ Function.uncurry bonviniPsi = id from
      funext bonviniPsiInv_comp_bonviniPsi, Measure.map_id]

end SensitivityAnalysis

end Papers.arxiv_2609_28336
