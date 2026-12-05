module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep
public import Papers.arxiv_2607_03351.RieszAdaptedRep
public import Papers.arxiv_2607_03351.Examples

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# ASE Counterexample for Riesz-Adapted Representations

Formalizes Example 6 from Appendix A.1 (`L1376-1400`) of
*Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`), using only standard
Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal Topology

namespace Papers.arxiv_2607_03351

section AseCounterexample

/-- Outcome $Y = W \cdot \mathbf{1}_{(U > K)}$ for Example 6. -/
def aseCounterexampleOutcome (K : ℝ) (x : ℝ × ℝ) : ℝ :=
  x.2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) x.1

theorem aseCounterexampleOutcome_def (K : ℝ) : aseCounterexampleOutcome K =
    fun x : ℝ × ℝ ↦ x.2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) x.1 := by rfl
@[simp, grind =] theorem aseCounterexampleOutcome_apply (K : ℝ) (x : ℝ × ℝ) :
    aseCounterexampleOutcome K x =
      x.2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) x.1 := by rfl
@[fun_prop] theorem measurable_aseCounterexampleOutcome (K : ℝ) :
    Measurable (aseCounterexampleOutcome K) := by
  rw [aseCounterexampleOutcome_def]
  exact measurable_snd.mul ((measurable_const.indicator measurableSet_Ioi).comp measurable_fst)

/-- Joint law of $((U, W), Y)$ for Example 6: $W \sim
\mathcal{N}(0, 1)$, $U \sim \exp(1)$ independent of $W$, and $Y = W \mathbf{1}_{(U > K)}$. -/
def aseCounterexampleLaw (K : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ((expMeasure 1).prod (gaussianReal 0 1)).map
    (fun x : ℝ × ℝ ↦ (x, aseCounterexampleOutcome K x))

theorem aseCounterexampleLaw_def (K : ℝ) : aseCounterexampleLaw K =
    ((expMeasure 1).prod (gaussianReal 0 1)).map
      (fun x : ℝ × ℝ ↦ (x, aseCounterexampleOutcome K x)) := by rfl

private lemma measurable_aseMap (K : ℝ) :
    Measurable (fun x : ℝ × ℝ ↦ (x, aseCounterexampleOutcome K x)) :=
  measurable_id.prodMk (measurable_aseCounterexampleOutcome K)

instance instIsProbabilityMeasureAseCounterexampleLaw (K : ℝ) :
    IsProbabilityMeasure (aseCounterexampleLaw K) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [aseCounterexampleLaw_def]; infer_instance

theorem marginalX_aseCounterexampleLaw (K : ℝ) :
    marginalX (aseCounterexampleLaw K) = (expMeasure 1).prod (gaussianReal 0 1) := by
  rw [marginalX_def, aseCounterexampleLaw_def,
    Measure.map_map measurable_fst (measurable_aseMap K)]
  exact Measure.map_id

theorem marginalW_aseCounterexampleLaw (K : ℝ) :
    marginalW (aseCounterexampleLaw K) = gaussianReal 0 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [marginalW_def, marginalX_aseCounterexampleLaw, Measure.map_snd_prod, measure_univ, one_smul]

private lemma memLp_aseCounterexampleOutcome (K : ℝ) :
    MemLp (aseCounterexampleOutcome K) 2 (marginalX (aseCounterexampleLaw K)) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [marginalX_aseCounterexampleLaw]
  have hW_lp : MemLp Prod.snd 2 ((expMeasure 1).prod (gaussianReal 0 1)) :=
    (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      (measurePreserving_snd (μ := expMeasure 1) (ν := gaussianReal 0 1))
  refine hW_lp.mono (measurable_aseCounterexampleOutcome K).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [aseCounterexampleOutcome_apply, Real.norm_eq_abs, abs_mul]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  by_cases hx : x.1 ∈ Set.Ioi K <;> simp [hx]

/-- **Example 6, part 1**: `aseCounterexampleLaw K` belongs to `l2OutcomeModel (ℝ × ℝ)`. -/
theorem aseCounterexampleLaw_mem_l2OutcomeModel (K : ℝ) :
    aseCounterexampleLaw K ∈ l2OutcomeModel (ℝ × ℝ) := by
  have hY_lp := memLp_aseCounterexampleOutcome K
  rw [marginalX_aseCounterexampleLaw] at hY_lp
  refine ⟨inferInstance, ?_⟩
  rw [aseCounterexampleLaw_def]
  exact (memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    (measurable_aseMap K).aemeasurable).mpr hY_lp

/-- Conditional Lebesgue density $f_P(u \mid w) = e^{-u} \mathbf{1}_{u \ge 0}$ of $U$ given
$W = w$ under `aseCounterexampleLaw K`. -/
def aseCounterexampleDensity (u _ : ℝ) : ℝ := if 0 ≤ u then Real.exp (-u) else 0

theorem aseCounterexampleDensity_def : aseCounterexampleDensity =
    fun u _ : ℝ ↦ if 0 ≤ u then Real.exp (-u) else 0 := by rfl
@[simp, grind =] theorem aseCounterexampleDensity_apply (u w : ℝ) :
    aseCounterexampleDensity u w = if 0 ≤ u then Real.exp (-u) else 0 := by rfl

theorem aseCounterexample_hasCondDensity (K : ℝ) :
    HasCondDensity (aseCounterexampleLaw K) volume aseCounterexampleDensity := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hm : Measurable (Function.uncurry aseCounterexampleDensity) :=
    Measurable.ite (measurableSet_Ici.preimage measurable_fst)
      measurable_fst.neg.exp measurable_const
  have hnn : ∀ u w, 0 ≤ aseCounterexampleDensity u w := fun u w ↦ by
    dsimp only [aseCounterexampleDensity]; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
  have h1 : ∀ w, ∫⁻ u, ENNReal.ofReal (aseCounterexampleDensity u w) ∂volume = 1 := fun w ↦ by
    have heq : (fun u ↦ ENNReal.ofReal (aseCounterexampleDensity u w)) = exponentialPDF 1 :=
      funext fun u ↦ by rw [exponentialPDF_eq]; simp [aseCounterexampleDensity]
    rw [heq, lintegral_exponentialPDF_eq_one zero_lt_one]
  refine hasCondDensity_iff.mpr ⟨hm, hnn, h1, fun {s} hs ↦ ?_⟩
  rw [← marginalW_def, marginalW_aseCounterexampleLaw, marginalX_aseCounterexampleLaw,
    Measure.prod_apply_symm hs, expMeasure_eq_withDensity 1]
  refine lintegral_congr fun w ↦ ?_
  let t : Set ℝ := (fun x : ℝ ↦ (x, w)) ⁻¹' s
  have hts : MeasurableSet t := hs.preimage (measurable_id.prodMk measurable_const)
  change (volume.withDensity (exponentialPDF 1)) t = _
  rw [withDensity_apply _ hts, ← lintegral_indicator hts]
  refine lintegral_congr fun u ↦ ?_
  by_cases hmem : (u, w) ∈ s <;>
    simp [t, Set.mem_preimage, hmem, exponentialPDF_eq, aseCounterexampleDensity]

private lemma aseCounterexampleDensity_shift_bound (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (∀ᵐ q ∂((marginalW (aseCounterexampleLaw K)).prod volume),
      aseCounterexampleDensity q.2 q.1 = 0 → aseCounterexampleDensity (q.2 - δ) q.1 = 0) ∧
    (∀ᵐ q ∂((marginalW (aseCounterexampleLaw K)).prod volume),
      |aseCounterexampleDensity (q.2 - δ) q.1 - aseCounterexampleDensity q.2 q.1| ≤
        Real.exp δ * aseCounterexampleDensity q.2 q.1) := by
  refine ⟨Filter.Eventually.of_forall fun q h0 ↦ ?_, Filter.Eventually.of_forall fun q ↦ ?_⟩
  · have hneg : q.2 < 0 := by
      by_contra hle; push Not at hle
      simp only [aseCounterexampleDensity_apply, hle, ↓reduceIte] at h0
      exact (Real.exp_pos _).ne' h0
    have hnot : ¬(0 ≤ q.2 - δ) := by linarith
    simp only [aseCounterexampleDensity_apply, hnot, ↓reduceIte]
  · by_cases h0 : 0 ≤ q.2
    · by_cases hδq : δ ≤ q.2
      · have hsub : 0 ≤ q.2 - δ := by linarith
        simp only [aseCounterexampleDensity_apply, h0, hsub, ↓reduceIte]
        rw [show -(q.2 - δ) = δ + (-q.2) by ring, Real.exp_add,
          show Real.exp δ * Real.exp (-q.2) - Real.exp (-q.2) =
            (Real.exp δ - 1) * Real.exp (-q.2) by ring, abs_mul,
          abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ.le)), abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      · have hnot : ¬(0 ≤ q.2 - δ) := by linarith
        simp only [aseCounterexampleDensity_apply, h0, hnot, ↓reduceIte]
        rw [zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
        exact le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hδ.le)
    · have hnot : ¬(0 ≤ q.2 - δ) := by linarith
      simp only [aseCounterexampleDensity_apply, h0, hnot, ↓reduceIte, sub_zero, abs_zero,
        mul_zero, le_rfl]

/-- **Example 6, part 2**: `aseOp δ` is an AutoDML operator on `{aseCounterexampleLaw K}` for
`0 < δ`, with Riesz representer $u \mapsto e^\delta \mathbf{1}_{u \ge \delta} - 1$ $P_X$-a.e. -/
theorem aseCounterexample_isAutoDMLOperator {K δ : ℝ} (hδ : 0 < δ) :
    IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ) :=
  ase_isAutoDMLOperator δ {aseCounterexampleLaw K} (fun _ ↦ aseCounterexampleDensity)
    (by rintro P rfl; infer_instance) (by rintro P rfl; exact aseCounterexample_hasCondDensity K)
    (by rintro P rfl; exact ⟨Real.exp δ, Real.exp_pos δ, aseCounterexampleDensity_shift_bound K hδ⟩)

theorem aseCounterexample_rieszRep {K δ : ℝ} (hδ : 0 < δ)
    [IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ)] :
    rieszRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) =ᵐ[marginalX (aseCounterexampleLaw K)]
      fun x : ℝ × ℝ ↦ (if δ ≤ x.1 then Real.exp δ else 0) - 1 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hr := ase_rieszRep (calP := {aseCounterexampleLaw K}) (fun _ ↦ aseCounterexampleDensity)
    (Set.mem_singleton (aseCounterexampleLaw K)) (aseCounterexampleLaw_mem_l2OutcomeModel K).2
    (aseCounterexample_hasCondDensity K) (Real.exp_pos δ)
    (aseCounterexampleDensity_shift_bound K hδ)
  have hpos : ∀ᵐ x ∂(marginalX (aseCounterexampleLaw K)), 0 < x.1 := by
    rw [marginalX_aseCounterexampleLaw]
    exact Measure.quasiMeasurePreserving_fst.ae (ae_pos_expMeasure 1)
  filter_upwards [hr, hpos] with x hx hxp
  rw [hx]
  by_cases hδx : δ ≤ x.1
  · have hsub : 0 ≤ x.1 - δ := by linarith
    have hexp : Real.exp (-(x.1 - δ)) = Real.exp δ * Real.exp (-x.1) := by
      rw [← Real.exp_add]; congr 1; ring
    simp only [aseCounterexampleDensity_apply, hxp.le, hsub, hδx, ↓reduceIte, hexp]
    have hne : Real.exp (-x.1) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hne]
  · simp [aseCounterexampleDensity_apply, hxp.le, show ¬(0 ≤ x.1 - δ) by linarith, hδx]

/-- Reduced operator $M_h(\eta)(u) = \eta(u + \delta) - \eta(u)$ on `ℝ → ℝ` for the
projection $h(u, w) = u$. -/
def aseReducedOp (δ : ℝ) (η : ℝ → ℝ) (u : ℝ) : ℝ := η (u + δ) - η u

theorem aseReducedOp_def (δ : ℝ) (η : ℝ → ℝ) :
    aseReducedOp δ η = fun u : ℝ ↦ η (u + δ) - η u := by rfl
@[simp, grind =] theorem aseReducedOp_apply (δ : ℝ) (η : ℝ → ℝ) (u : ℝ) :
    aseReducedOp δ η u = η (u + δ) - η u := by rfl
@[fun_prop] theorem measurable_aseReducedOp (δ : ℝ) {η : ℝ → ℝ} (hη : Measurable η) :
    Measurable (aseReducedOp δ η) := (hη.comp (measurable_id.add measurable_const)).sub hη

theorem aseReducedOp_permissible (δ : ℝ) :
    IsPermissibleRep (aseOp (𝒲 := ℝ) δ) (Prod.fst : ℝ × ℝ → ℝ) (aseReducedOp δ) :=
  isPermissibleRep_iff.mpr ⟨measurable_fst, fun _ hη ↦ measurable_aseReducedOp δ hη,
    fun _ _ _ ↦ by simp [aseReducedOp_apply, aseOp_apply]⟩

private lemma ae_snd_eq_aseCounterexampleOutcome (K : ℝ) :
    (fun p : (ℝ × ℝ) × ℝ ↦ p.2) =ᵐ[aseCounterexampleLaw K]
      fun p ↦ aseCounterexampleOutcome K p.1 := by
  rw [aseCounterexampleLaw_def]
  exact (ae_map_iff (measurable_aseMap K).aemeasurable
    (measurableSet_eq_fun measurable_snd
      ((measurable_aseCounterexampleOutcome K).comp measurable_fst))).mpr
    (Filter.Eventually.of_forall fun _ ↦ rfl)

theorem regressionFn_aseCounterexampleLaw (K : ℝ) :
    regressionFn (aseCounterexampleLaw K) =ᵐ[marginalX (aseCounterexampleLaw K)]
      aseCounterexampleOutcome K := by
  have hmF : (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
      (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ≤ Prod.instMeasurableSpace :=
    @Measurable.comap_le _ _ Prod.instMeasurableSpace inferInstance _ measurable_fst
  have hY := (aseCounterexampleLaw_mem_l2OutcomeModel K).2
  have hY_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst]
      (fun p : (ℝ × ℝ) × ℝ ↦ aseCounterexampleOutcome K p.1) :=
    (measurable_aseCounterexampleOutcome K).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)
  have hY_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ aseCounterexampleOutcome K p.1)
      (aseCounterexampleLaw K) :=
    (hY.integrable one_le_two).congr (ae_snd_eq_aseCounterexampleOutcome K)
  have hce : (aseCounterexampleLaw K)[Prod.snd |
        (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst]
      =ᵐ[aseCounterexampleLaw K] fun p : (ℝ × ℝ) × ℝ ↦ aseCounterexampleOutcome K p.1 :=
    (condExp_congr_ae (ae_snd_eq_aseCounterexampleOutcome K)).trans
      (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmF hY_sm hY_int))
  have hP := (condExp_snd_ae_eq_regressionFn (aseCounterexampleLaw K)
    (hY.integrable one_le_two)).symm.trans hce
  rw [marginalX_def]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
    (measurable_regressionFn (aseCounterexampleLaw K))
    (measurable_aseCounterexampleOutcome K))).mpr hP

theorem gammaRep_aseCounterexampleLaw (K : ℝ) :
    gammaRep (aseCounterexampleLaw K) (Prod.fst : ℝ × ℝ → ℝ)
      =ᵐ[marginalX (pushMeasure Prod.fst (aseCounterexampleLaw K))] 0 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hmU : (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ≤
      Prod.instMeasurableSpace :=
    @Measurable.comap_le _ _ Prod.instMeasurableSpace inferInstance _
      (measurable_fst.comp measurable_fst)
  have hY := (aseCounterexampleLaw_mem_l2OutcomeModel K).2
  have hce0 : (aseCounterexampleLaw K)[Prod.snd |
      (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)] =ᵐ[
      aseCounterexampleLaw K] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hmU (hY.integrable one_le_two)
      (fun _ _ _ ↦ integrableOn_zero) (fun s ⟨t, ht, hs⟩ _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    subst hs
    rw [integral_zero, aseCounterexampleLaw_def,
      setIntegral_map (show MeasurableSet ((fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ⁻¹' t) from
          ht.preimage (measurable_fst.comp measurable_fst))
        measurable_snd.aestronglyMeasurable (measurable_aseMap K).aemeasurable]
    change 0 = ∫ x in Prod.fst ⁻¹' t, aseCounterexampleOutcome K x ∂((expMeasure 1).prod
      (gaussianReal 0 1))
    rw [eq_comm, show (Prod.fst ⁻¹' t : Set (ℝ × ℝ)) = t ×ˢ Set.univ from by ext x; simp,
      show (fun x : ℝ × ℝ ↦ aseCounterexampleOutcome K x) =
        fun x ↦ Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) x.1 * x.2 from
        funext fun x ↦ by rw [aseCounterexampleOutcome_apply, mul_comm],
      setIntegral_prod_mul _ (fun y : ℝ ↦ y), setIntegral_univ, integral_id_gaussianReal, mul_zero]
  have hP := (condExp_snd_ae_eq_gammaRep (P := aseCounterexampleLaw K)
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)) (hY.integrable one_le_two)).symm.trans hce0
  rw [marginalX_pushMeasure measurable_fst, marginalX_def, Measure.map_map measurable_fst
    measurable_fst]
  exact (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
    (measurableSet_eq_fun (measurable_gammaRep _ _) measurable_const)).mpr hP

theorem alphaRep_aseCounterexampleLaw {K δ : ℝ} (hδ : 0 < δ)
    [IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ)] :
    alphaRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) (Prod.fst : ℝ × ℝ → ℝ)
      =ᵐ[marginalX (pushMeasure Prod.fst (aseCounterexampleLaw K))]
        fun u : ℝ ↦ (if δ ≤ u then Real.exp δ else 0) - 1 := by
  let P := aseCounterexampleLaw K
  let α₀ : ℝ → ℝ := fun u ↦ (if δ ≤ u then Real.exp δ else 0) - 1
  have hα₀_m : Measurable α₀ :=
    (Measurable.ite measurableSet_Ici measurable_const measurable_const).sub measurable_const
  let mU := (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)
  have hmU : mU ≤ Prod.instMeasurableSpace :=
    @Measurable.comap_le _ _ Prod.instMeasurableSpace inferInstance _
      (measurable_fst.comp measurable_fst)
  have hα_ae : (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
      (instIsProbabilityMeasureAseCounterexampleLaw K) p.1) =ᵐ[P] fun p ↦ α₀ p.1.1 :=
    ae_of_ae_map measurable_fst.aemeasurable (aseCounterexample_rieszRep hδ)
  have hα₀_sm : StronglyMeasurable[mU] (fun p : (ℝ × ℝ) × ℝ ↦ α₀ p.1.1) :=
    hα₀_m.stronglyMeasurable.comp_measurable
      (comap_measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1))
  have hα₀_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ α₀ p.1.1) P :=
    (MemLp.of_bound (hα₀_m.comp (measurable_fst.comp measurable_fst)).aestronglyMeasurable
      (Real.exp δ + 1) (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]; simp only [Function.comp_apply, α₀]; split_ifs
        · exact (abs_sub _ _).trans (by rw [abs_of_pos (Real.exp_pos δ), abs_one])
        · norm_num; exact (Real.exp_pos δ).le)).integrable one_le_two
  have hce : P[fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
      (instIsProbabilityMeasureAseCounterexampleLaw K) p.1 | mU] =ᵐ[P] fun p ↦ α₀ p.1.1 :=
    (condExp_congr_ae hα_ae).trans
      (Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hmU hα₀_sm hα₀_int))
  have hP := (condExp_rieszRep_ae_eq_alphaRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
    (instIsProbabilityMeasureAseCounterexampleLaw K)
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))).symm.trans hce
  rw [marginalX_pushMeasure measurable_fst, marginalX_def, Measure.map_map measurable_fst
    measurable_fst]
  exact (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
    (measurableSet_eq_fun (measurable_alphaRep _ _ _ _) hα₀_m)).mpr hP

/-- **Example 6, part 3**: exact formula for `asymptoticVar` on `aseCounterexampleLaw K`. -/
theorem aseCounterexample_asymptoticVar {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδK : δ < K)
    [IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ)] :
    asymptoticVar (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) =
      Real.exp (-K) * (Real.exp δ - 1) := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P := aseCounterexampleLaw K
  have hY := (aseCounterexampleLaw_mem_l2OutcomeModel K).2
  have hγ_ae : (fun p : (ℝ × ℝ) × ℝ ↦ p.2 - regressionFn P p.1) =ᵐ[P] 0 := by
    have h1 := ae_of_ae_map measurable_fst.aemeasurable (regressionFn_aseCounterexampleLaw K)
    filter_upwards [ae_snd_eq_aseCounterexampleOutcome K, h1] with p hp1 hp2
    rw [hp1, hp2, sub_self]; rfl
  have hprod : MemLp (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
      (instIsProbabilityMeasureAseCounterexampleLaw K) p.1 * (p.2 - regressionFn P p.1)) 2 P :=
    (MemLp.zero (p := 2) (μ := P)).ae_eq (hγ_ae.mono fun p hp ↦ by
      simp only [Pi.zero_apply] at hp ⊢; rw [hp, mul_zero])
  have hdec := (asymptoticVar_eq_variance_add (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P) hY hprod).1
  have hres0 : ∫ p : (ℝ × ℝ) × ℝ, rieszRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
      (instIsProbabilityMeasureAseCounterexampleLaw K) p.1 ^ 2 *
      (p.2 - regressionFn P p.1) ^ 2 ∂P = 0 :=
    integral_eq_zero_of_ae (hγ_ae.mono fun p hp ↦ by
      simp only [Pi.zero_apply] at hp ⊢; rw [hp]; ring)
  have hMγ : aseOp (𝒲 := ℝ) δ (regressionFn P) =ᵐ[marginalX P]
      aseOp (𝒲 := ℝ) δ (aseCounterexampleOutcome K) :=
    (inferInstance : IsAutoDMLOperator {P} (aseOp (𝒲 := ℝ) δ)).ae_eq_congr (Set.mem_singleton P)
      (measurable_regressionFn P) (memLp_regressionFn hY)
      (measurable_aseCounterexampleOutcome K) (memLp_aseCounterexampleOutcome K)
      (regressionFn_aseCounterexampleLaw K)
  have h_eq : (fun x : ℝ × ℝ ↦ aseOp (𝒲 := ℝ) δ (aseCounterexampleOutcome K) x) =
      fun x ↦ x.2 * Set.indicator (Set.Ioc (K - δ) K) (fun _ ↦ (1 : ℝ)) x.1 := by
    ext ⟨u, w⟩; simp only [aseOp_apply, aseCounterexampleOutcome_apply]
    by_cases h1 : u + δ ∈ Set.Ioi K <;> by_cases h2 : u ∈ Set.Ioi K
    · simp only [Set.mem_Ioi] at h2 ⊢
      have : u ∉ Set.Ioc (K - δ) K := fun h ↦ absurd h.2 (not_le.mpr h2)
      simp [h1, h2, this]
    · simp only [Set.mem_Ioi, not_lt] at h1 h2
      have : u ∈ Set.Ioc (K - δ) K := ⟨by linarith, h2⟩
      simp [Set.mem_Ioi.mpr h1, Set.mem_Ioi.not.mpr (not_lt.mpr h2), this]
    · simp only [Set.mem_Ioi] at h1 h2; exact absurd (lt_trans h2 (by linarith)) h1
    · simp only [Set.mem_Ioi, not_lt] at h1 h2
      have : u ∉ Set.Ioc (K - δ) K := fun h ↦ absurd h.1 (not_lt.mpr (by linarith))
      simp [Set.mem_Ioi.not.mpr (not_lt.mpr h1), Set.mem_Ioi.not.mpr (not_lt.mpr h2), this]
  let G : ℝ × ℝ → ℝ := fun x ↦ x.2 * Set.indicator (Set.Ioc (K - δ) K) (fun _ ↦ (1 : ℝ)) x.1
  have hGm : Measurable G :=
    measurable_snd.mul ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst)
  have hP_eq : (fun p : (ℝ × ℝ) × ℝ ↦ aseOp (𝒲 := ℝ) δ (regressionFn P) p.1) =ᵐ[P]
      fun p ↦ G p.1 := by
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hMγ] with p hp
    rw [hp, congr_fun h_eq p.1]
  have hE0 : ∫ p : (ℝ × ℝ) × ℝ, G p.1 ∂P = 0 := by
    rw [show ∫ p : (ℝ × ℝ) × ℝ, G p.1 ∂P = ∫ x : ℝ × ℝ, G x ∂(marginalX P) from
      (integral_map measurable_fst.aemeasurable hGm.aestronglyMeasurable).symm,
      marginalX_aseCounterexampleLaw, show (fun x : ℝ × ℝ ↦ G x) =
        fun x ↦ Set.indicator (Set.Ioc (K - δ) K) (fun _ ↦ (1 : ℝ)) x.1 * x.2 from
        funext fun _ ↦ mul_comm _ _,
      integral_prod_mul _ (fun y : ℝ ↦ y), integral_id_gaussianReal, mul_zero]
  rw [hdec, hres0, add_zero, variance_congr hP_eq,
    variance_of_integral_eq_zero (X := fun p : (ℝ × ℝ) × ℝ ↦ G p.1)
      (hGm.comp measurable_fst : Measurable fun p : (ℝ × ℝ) × ℝ ↦ G p.1).aemeasurable hE0]
  rw [show ∫ p : (ℝ × ℝ) × ℝ, G p.1 ^ 2 ∂P = ∫ x : ℝ × ℝ, G x ^ 2 ∂(marginalX P) from
      (integral_map measurable_fst.aemeasurable (hGm.pow_const 2).aestronglyMeasurable).symm,
    marginalX_aseCounterexampleLaw]
  have hG2 : (fun x : ℝ × ℝ ↦ G x ^ 2) =
      fun x ↦ Set.indicator (Set.Ioc (K - δ) K) (fun _ ↦ (1 : ℝ)) x.1 * x.2 ^ 2 := by
    ext ⟨u, w⟩; dsimp only [G]; by_cases hu : u ∈ Set.Ioc (K - δ) K <;> simp [hu]
  rw [hG2, integral_prod_mul _ (fun y : ℝ ↦ y ^ 2), integral_sq_gaussianReal 0 1, NNReal.coe_one,
    zero_pow two_ne_zero, add_zero, mul_one, integral_indicator measurableSet_Ioc,
    setIntegral_const, smul_eq_mul, mul_one,
    show Set.Ioc (K - δ) K = Set.Ioi (K - δ) \ Set.Ioi K from by ext u; simp,
    measureReal_sdiff (Set.Ioi_subset_Ioi (by linarith)) measurableSet_Ioi,
    measureReal_Ioi_expMeasure zero_lt_one, measureReal_Ioi_expMeasure zero_lt_one]
  simp only [show 0 ≤ K - δ by linarith, hK.le, ↓reduceIte, one_mul]
  rw [show -(K - δ) = -K + δ by ring, Real.exp_add]; ring

/-- **Example 6, part 4**: exact formula for `asymptoticVarRep` and strict improvement criterion
$V_{h,P} < V_P \iff \delta < \log 2$. -/
theorem aseCounterexample_asymptoticVarRep {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδK : δ < K)
    [IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ)] :
    asymptoticVarRep (aseOp (𝒲 := ℝ) δ) (aseReducedOp δ) (Prod.fst : ℝ × ℝ → ℝ)
        (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) =
      Real.exp (-K) * (Real.exp δ - 1) ^ 2 := by
  have _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let P := aseCounterexampleLaw K
  let PZ := pushMeasure (Prod.fst : ℝ × ℝ → ℝ) P
  let _ := prop_rep_functional_operator (aseOp (𝒲 := ℝ) δ) (aseReducedOp δ) Prod.fst
    (aseReducedOp_permissible δ) (calP := {P})
  have hγ_ae := gammaRep_aseCounterexampleLaw K
  have hMγ_ae : aseReducedOp δ (gammaRep P Prod.fst) =ᵐ[marginalX PZ] 0 := by
    have h0 := (inferInstance : IsAutoDMLOperator (pushModel Prod.fst {P})
      (aseReducedOp δ)).ae_eq_congr (pushMeasure_mem_pushModel (Set.mem_singleton P))
      (measurable_gammaRep P Prod.fst)
      (memLp_gammaRep measurable_fst (aseCounterexampleLaw_mem_l2OutcomeModel K).2)
      measurable_const (memLp_const 0) hγ_ae
    refine h0.trans (Filter.Eventually.of_forall fun u ↦ ?_)
    simp [aseReducedOp_apply]
  have hψ0 : repFunctional (aseReducedOp δ) (Prod.fst : ℝ × ℝ → ℝ) P = 0 := by
    rw [repFunctional_def, autoDMLFunctional_eq_integral_marginalX (aseReducedOp δ)
      (calP := pushModel Prod.fst {P}), ← gammaRep_def P Prod.fst]
    exact integral_eq_zero_of_ae hMγ_ae
  have hα_ae := alphaRep_aseCounterexampleLaw (K := K) hδ
  have hPZ_eq : marginalX PZ = P.map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := by
    rw [marginalX_pushMeasure measurable_fst, marginalX_def,
      Measure.map_map measurable_fst measurable_fst]; rfl
  rw [hPZ_eq] at hMγ_ae hγ_ae hα_ae
  have hφ_ae : (fun p : (ℝ × ℝ) × ℝ ↦ (estimatingFn (aseReducedOp δ) (gammaRep P Prod.fst)
      (alphaRep (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton P)
        (instIsProbabilityMeasureAseCounterexampleLaw K) Prod.fst)
      (repFunctional (aseReducedOp δ) Prod.fst P) (p.1.1, p.2)) ^ 2) =ᵐ[P]
      fun p ↦ ((Real.exp δ - 1) ^ 2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) p.1.1) *
        p.1.2 ^ 2 := by
    have hmU : AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) P :=
      (measurable_fst.comp measurable_fst).aemeasurable
    filter_upwards [ae_of_ae_map hmU hMγ_ae, ae_of_ae_map hmU hγ_ae,
      ae_of_ae_map hmU hα_ae, ae_snd_eq_aseCounterexampleOutcome K] with p hMp hγp hαp hp2
    simp only [Pi.zero_apply] at hMp hγp
    simp only [estimatingFn_apply]
    rw [hMp, hγp, hαp, hψ0, hp2, aseCounterexampleOutcome_apply]
    by_cases hu : p.1.1 ∈ Set.Ioi K
    · have hδu : δ ≤ p.1.1 := le_of_lt (lt_trans hδK (Set.mem_Ioi.mp hu))
      simp [hu, hδu]; ring
    · simp [hu]
  rw [asymptoticVarRep_def, integral_congr_ae hφ_ae,
    show ∫ p : (ℝ × ℝ) × ℝ,
        ((Real.exp δ - 1) ^ 2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) p.1.1) *
          p.1.2 ^ 2 ∂P =
      ∫ x : ℝ × ℝ,
        ((Real.exp δ - 1) ^ 2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) x.1) * x.2 ^ 2
        ∂(marginalX P) from by
      rw [marginalX_def]
      exact (integral_map measurable_fst.aemeasurable
        (((measurable_const.mul (measurable_const.indicator measurableSet_Ioi)).comp
          measurable_fst).mul (measurable_snd.pow_const 2)).aestronglyMeasurable).symm,
    marginalX_aseCounterexampleLaw, integral_prod_mul
      (fun u : ℝ ↦ (Real.exp δ - 1) ^ 2 * Set.indicator (Set.Ioi K) (fun _ ↦ (1 : ℝ)) u)
      (fun y : ℝ ↦ y ^ 2),
    integral_sq_gaussianReal 0 1, NNReal.coe_one, zero_pow two_ne_zero, add_zero, mul_one,
    integral_const_mul, integral_indicator measurableSet_Ioi, setIntegral_const, smul_eq_mul,
    mul_one, measureReal_Ioi_expMeasure zero_lt_one]
  simp only [hK.le, ↓reduceIte, one_mul]; ring

theorem aseCounterexample_var_lt_iff {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδK : δ < K)
    [IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ)] :
    asymptoticVarRep (aseOp (𝒲 := ℝ) δ) (aseReducedOp δ) (Prod.fst : ℝ × ℝ → ℝ)
        (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) <
      asymptoticVar (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) ↔ δ < Real.log 2 := by
  rw [aseCounterexample_asymptoticVarRep hK hδ hδK, aseCounterexample_asymptoticVar hK hδ hδK]
  have hpos : 0 < Real.exp (-K) * (Real.exp δ - 1) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ))
  rw [show Real.exp (-K) * (Real.exp δ - 1) ^ 2 < Real.exp (-K) * (Real.exp δ - 1) ↔
      (Real.exp (-K) * (Real.exp δ - 1)) * (Real.exp δ - 1) <
        (Real.exp (-K) * (Real.exp δ - 1)) * 1 from by rw [mul_one, sq, ← mul_assoc],
    mul_lt_mul_iff_right₀ hpos, sub_lt_iff_lt_add, one_add_one_eq_two,
    ← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.exp_lt_exp, Real.log_exp]

/-- **Example 6**: joint witness for $0 < \delta < K$ showing
that `aseCounterexampleLaw K` is in `l2OutcomeModel`, `aseOp δ` is an AutoDML operator, `Prod.fst`
is permissible with `aseReducedOp δ`, the conditional variance assumption of Theorem 1 fails, and
$V_{h,P} < V_P \iff \delta < \log 2$ (so $V_P < V_{h,P}$ for $\delta > \log 2$). -/
theorem ex_counterexample_ase {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) (hδK : δ < K) :
    aseCounterexampleLaw K ∈ l2OutcomeModel (ℝ × ℝ) ∧
    IsAutoDMLOperator {aseCounterexampleLaw K} (aseOp (𝒲 := ℝ) δ) ∧
    IsPermissibleRep (aseOp (𝒲 := ℝ) δ) (Prod.fst : ℝ × ℝ → ℝ) (aseReducedOp δ) ∧
    let _ := aseCounterexample_isAutoDMLOperator (K := K) hδ
    asymptoticVar (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) = Real.exp (-K) * (Real.exp δ - 1) ∧
    asymptoticVarRep (aseOp (𝒲 := ℝ) δ) (aseReducedOp δ) (Prod.fst : ℝ × ℝ → ℝ)
        (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) = Real.exp (-K) * (Real.exp δ - 1) ^ 2 ∧
    (asymptoticVarRep (aseOp (𝒲 := ℝ) δ) (aseReducedOp δ) (Prod.fst : ℝ × ℝ → ℝ)
        (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) <
      asymptoticVar (aseOp (𝒲 := ℝ) δ) (Set.mem_singleton (aseCounterexampleLaw K))
        (instIsProbabilityMeasureAseCounterexampleLaw K) ↔ δ < Real.log 2) := by
  let _ := aseCounterexample_isAutoDMLOperator (K := K) hδ
  exact ⟨aseCounterexampleLaw_mem_l2OutcomeModel K, inferInstance, aseReducedOp_permissible δ,
    aseCounterexample_asymptoticVar hK hδ hδK, aseCounterexample_asymptoticVarRep hK hδ hδK,
    aseCounterexample_var_lt_iff hK hδ hδK⟩

end AseCounterexample

end Papers.arxiv_2607_03351
