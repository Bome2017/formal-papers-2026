module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asger Waagepetersen, Asbjørn Risom, Niels
   Richard Hansen, Anton Rask Lundborg, "Outcome-adapted Automatic Debiased Machine Learning",
   arXiv:2607.03351 (v1), https://arxiv.org/abs/2607.03351v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2607_03351.Basic
public import Papers.arxiv_2607_03351.CovariateRep
public import Papers.arxiv_2607_03351.RieszAdaptedRep
public import Papers.arxiv_2607_03351.Examples
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Analytical Toy Example for Outcome-Adapted AutoDML

Formalizes Example 7 (`\label{ex:toy_example}`, Section 6.1 `L1073-1082` and Appendix A.4
`L1740-1786`) of *Outcome-adapted Automatic Debiased Machine Learning* (`arXiv:2607.03351v1`),
providing a concrete joint non-vacuity witness for all hypotheses of Theorem 1
(`thm_delete_overadjust`) together with exact formulas for $V_P$ and $V_{h,P}$, using only
standard Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2607_03351

section ToyExample

/-- Logistic propensity $\pi_\beta(w) = (1 + e^{-\beta w})^{-1}$. -/
def logisticPropensity (β w : ℝ) : ℝ := (1 + Real.exp (-β * w))⁻¹

theorem logisticPropensity_def (β : ℝ) :
    logisticPropensity β = fun w : ℝ ↦ (1 + Real.exp (-β * w))⁻¹ := by rfl
@[simp, grind =] theorem logisticPropensity_apply (β w : ℝ) :
    logisticPropensity β w = (1 + Real.exp (-β * w))⁻¹ := by rfl
@[fun_prop] theorem measurable_logisticPropensity (β : ℝ) :
    Measurable (logisticPropensity β) := by
  rw [logisticPropensity_def]
  exact (measurable_const.add (measurable_const.mul measurable_id).exp).inv

theorem logisticPropensity_pos (β w : ℝ) : 0 < logisticPropensity β w :=
  inv_pos.mpr (by linarith [Real.exp_pos (-β * w)])

theorem logisticPropensity_lt_one (β w : ℝ) : logisticPropensity β w < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-β * w)])

theorem one_sub_logisticPropensity (β w : ℝ) :
    1 - logisticPropensity β w = logisticPropensity β (-w) := by
  have h1 : 0 < 1 + Real.exp (-(β * w)) := by linarith [Real.exp_pos (-(β * w))]
  have h2 : 0 < 1 + Real.exp (β * w) := by linarith [Real.exp_pos (β * w)]
  have hmul : Real.exp (-(β * w)) * Real.exp (β * w) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [logisticPropensity_apply, logisticPropensity_apply, show -β * w = -(β * w) by ring,
    show -β * (-w) = β * w by ring]
  field_simp [h1.ne', h2.ne']; linear_combination hmul

theorem logisticPropensity_overlap (β : ℝ) {w : ℝ} (hw : w ∈ Set.Ioc (-1) 1) :
    (1 + Real.exp |β|)⁻¹ ≤ logisticPropensity β w ∧
      logisticPropensity β w ≤ 1 - (1 + Real.exp |β|)⁻¹ := by
  have habs : |w| ≤ 1 := abs_le.mpr ⟨hw.1.le, hw.2⟩
  have hbound : ∀ u : ℝ, |u| ≤ 1 → (1 + Real.exp |β|)⁻¹ ≤ logisticPropensity β u := fun u hu ↦ by
    have hle : -β * u ≤ |β| := (le_abs_self _).trans (by
      rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg β) hu)
    rw [logisticPropensity_apply]
    exact inv_anti₀ (by linarith [Real.exp_pos (-β * u)]) (by linarith [Real.exp_le_exp.mpr hle])
  refine ⟨hbound w habs, ?_⟩
  linarith [one_sub_logisticPropensity β w, hbound (-w) (by simpa only [abs_neg] using habs)]

private lemma unifProb : IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num)

private def logisticUnit (β w : ℝ) : I :=
  ⟨logisticPropensity β w, (logisticPropensity_pos β w).le, (logisticPropensity_lt_one β w).le⟩

private lemma coe_toNNReal_eq_ofReal (p : I) :
    (unitInterval.toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) :=
  (ENNReal.ofReal_eq_coe_nnreal p.2.1).symm

/-- Bernoulli treatment Markov kernel $U \mid W = w \sim \mathrm{Ber}(\pi_\beta(w))$. -/
def toyBernoulliKernel (β : ℝ) : Kernel ℝ ℝ where
  toFun w := bernoulliMeasure (1 : ℝ) 0 (logisticUnit β w)
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have hfun : (fun w ↦ bernoulliMeasure (1 : ℝ) 0 (logisticUnit β w) s) = fun w ↦
        if (1 : ℝ) ∈ s then
          if (0 : ℝ) ∈ s then (1 : ℝ≥0∞) else ENNReal.ofReal (logisticPropensity β w)
        else if (0 : ℝ) ∈ s then ENNReal.ofReal (1 - logisticPropensity β w) else 0 := by
      ext w; rw [bernoulliMeasure_apply _ hs]
      by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
        simp only [h1, h0, ↓reduceIte, coe_toNNReal_eq_ofReal, unitInterval.coe_symm_eq] <;> rfl
    rw [hfun]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp only [h1, h0, ↓reduceIte]
    exacts [measurable_const, (measurable_logisticPropensity β).ennreal_ofReal,
      (measurable_const.sub (measurable_logisticPropensity β)).ennreal_ofReal, measurable_const]

theorem toyBernoulliKernel_apply (β w : ℝ) :
    toyBernoulliKernel β w = bernoulliMeasure (1 : ℝ) 0
      ⟨logisticPropensity β w, (logisticPropensity_pos β w).le,
        (logisticPropensity_lt_one β w).le⟩ := by rfl

instance instIsMarkovKernelToyBernoulliKernel (β : ℝ) : IsMarkovKernel (toyBernoulliKernel β) :=
  ⟨fun w ↦ by rw [toyBernoulliKernel_apply]; infer_instance⟩

/-- Marginal law of $(U, W)$ for Example 7:
$W \sim \mathcal{U}(-1, 1)$ and $U \mid W = w \sim \mathrm{Ber}(\pi_\beta(w))$. -/
def toyCovariateLaw (β : ℝ) : Measure (ℝ × ℝ) :=
  ((uniformMeasure (-1) 1) ⊗ₘ toyBernoulliKernel β).map Prod.swap

theorem toyCovariateLaw_def (β : ℝ) : toyCovariateLaw β =
    ((uniformMeasure (-1) 1) ⊗ₘ toyBernoulliKernel β).map Prod.swap := by rfl

instance instIsProbabilityMeasureToyCovariateLaw (β : ℝ) :
    IsProbabilityMeasure (toyCovariateLaw β) := by
  have _ := unifProb; rw [toyCovariateLaw_def]; infer_instance

/-- Joint law of $((U, W), Y)$ for Example 7: $W \sim
\mathcal{U}(-1, 1)$, $U \mid W = w \sim \mathrm{Ber}(\pi_\beta(w))$, and
$Y \mid (U, W) = (u, w) \sim \mathcal{N}(u, 1)$. -/
def toyExampleLaw (β : ℝ) : Measure ((ℝ × ℝ) × ℝ) :=
  ((toyCovariateLaw β).prod (gaussianReal 0 1)).map
    (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2))

theorem toyExampleLaw_def (β : ℝ) : toyExampleLaw β =
    ((toyCovariateLaw β).prod (gaussianReal 0 1)).map
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) := by rfl

private lemma measurable_toyMap : Measurable (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_fst).add measurable_snd)

instance instIsProbabilityMeasureToyExampleLaw (β : ℝ) :
    IsProbabilityMeasure (toyExampleLaw β) := by rw [toyExampleLaw_def]; infer_instance

theorem marginalX_toyExampleLaw (β : ℝ) :
    marginalX (toyExampleLaw β) = toyCovariateLaw β := by
  rw [marginalX_def, toyExampleLaw_def, Measure.map_map measurable_fst measurable_toyMap]
  change ((toyCovariateLaw β).prod (gaussianReal 0 1)).map Prod.fst = toyCovariateLaw β
  rw [Measure.map_fst_prod, measure_univ, one_smul]

theorem marginalW_toyExampleLaw (β : ℝ) :
    marginalW (toyExampleLaw β) = uniformMeasure (-1) 1 := by
  have _ := unifProb
  rw [marginalW_def, marginalX_toyExampleLaw, toyCovariateLaw_def,
    Measure.map_map measurable_snd measurable_swap]
  exact Measure.fst_compProd _ _

theorem condDistrib_snd_toyExampleLaw (β : ℝ) :
    condDistrib Prod.snd Prod.fst (toyExampleLaw β) =ᵐ[marginalX (toyExampleLaw β)]
      fun x : ℝ × ℝ ↦ gaussianReal x.1 1 := by
  have hgauss : ∀ (u : ℝ) {s : Set ℝ}, MeasurableSet s →
      gaussianReal u 1 s = ∫⁻ ε, s.indicator 1 (u + ε) ∂gaussianReal 0 1 := fun u s hs ↦ by
    rw [← zero_add u, ← gaussianReal_map_const_add (μ := 0) (v := 1) u,
      Measure.map_apply (measurable_const_add u) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_const_add u))]
    exact lintegral_congr fun ε ↦ by by_cases hmem : u + ε ∈ s <;> simp [hmem]
  let K : Kernel (ℝ × ℝ) ℝ :=
    { toFun := fun x ↦ gaussianReal x.1 1
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [hgauss _ hs]
        exact Measurable.lintegral_prod_right' (((measurable_const (a := (1 : ℝ≥0∞))).indicator
          hs).comp ((measurable_fst.comp measurable_fst).add measurable_snd)) }
  have _ : IsMarkovKernel K := ⟨fun _ ↦ by dsimp [K]; infer_instance⟩
  have hcomp : (toyExampleLaw β).map (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, p.2)) =
      (toyExampleLaw β).map Prod.fst ⊗ₘ K := by
    rw [show (fun p : (ℝ × ℝ) × ℝ ↦ (p.1, p.2)) = id from rfl, Measure.map_id,
      ← marginalX_def, marginalX_toyExampleLaw]
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hmp : MeasurableSet ((fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (A ×ˢ B)) :=
      (hA.prod hB).preimage measurable_toyMap
    rw [toyExampleLaw_def, Measure.map_apply measurable_toyMap (hA.prod hB),
      Measure.compProd_apply_prod hA hB, ← lintegral_indicator_one hmp, lintegral_prod
        (f := ((fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (A ×ˢ B)).indicator 1)
        (measurable_const.indicator hmp).aemeasurable, ← lintegral_indicator hA]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ A
    · simp only [Set.indicator_of_mem hx, K, Kernel.coe_mk, hgauss x.1 hB]
      refine lintegral_congr fun ε ↦ ?_
      by_cases hε : x.1 + ε ∈ B
      · rw [Set.indicator_of_mem hε, Set.indicator_of_mem (show (x, ε) ∈
          (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (A ×ˢ B) from ⟨hx, hε⟩)]; rfl
      · rw [Set.indicator_of_notMem hε, Set.indicator_of_notMem (show (x, ε) ∉
          (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (A ×ˢ B) from fun h ↦ hε h.2)]
    · simp only [Set.indicator_of_notMem hx]
      exact (lintegral_congr fun ε ↦ Set.indicator_of_notMem (f := 1) (show (x, ε) ∉
        (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (A ×ˢ B)
        from fun h ↦ hx h.1)).trans lintegral_zero
  simpa [marginalX_def, K] using condDistrib_ae_eq_of_measure_eq_compProd
    measurable_fst.aemeasurable measurable_snd.aemeasurable hcomp

private lemma ae_binary_toyExampleLaw (β : ℝ) :
    ∀ᵐ x ∂(marginalX (toyExampleLaw β)), x.1 = 0 ∨ x.1 = 1 := by
  have _ := unifProb; rw [marginalX_toyExampleLaw, toyCovariateLaw_def]
  refine (ae_map_iff measurable_swap.aemeasurable (((measurableSet_singleton 0).union
    (measurableSet_singleton 1)).preimage measurable_fst)).mpr ?_
  rw [show (fun x : ℝ × ℝ ↦ (Prod.swap x).1 ∈ ({0} ∪ {1} : Set ℝ)) =
      fun x ↦ x.2 ∈ ({0} ∪ {1} : Set ℝ) from rfl, Measure.ae_compProd_iff
    (((measurableSet_singleton 0).union (measurableSet_singleton 1)).preimage measurable_snd)]
  refine Filter.Eventually.of_forall fun w ↦ ?_
  rw [ae_iff, toyBernoulliKernel_apply,
    show {u : ℝ | u ∉ ({0} ∪ {1} : Set ℝ)} = ({0, 1} : Set ℝ)ᶜ from by
      ext u; simp [Set.mem_insert_iff, or_comm], bernoulliMeasure_def]; simp

private lemma propensityFn_toyExampleLaw (β : ℝ) :
    propensityFn (toyExampleLaw β) =ᵐ[marginalW (toyExampleLaw β)] logisticPropensity β := by
  have _ := unifProb
  have hmU : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hmW : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hmap : (toyExampleLaw β).map (fun p ↦ (p.1.2, p.1.1)) =
      (toyExampleLaw β).map (fun p ↦ p.1.2) ⊗ₘ toyBernoulliKernel β := by
    rw [← marginalW_eq_map, marginalW_toyExampleLaw,
      show (fun p : (ℝ × ℝ) × ℝ ↦ (p.1.2, p.1.1)) = Prod.swap ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_swap measurable_fst, ← marginalX_def,
      marginalX_toyExampleLaw, toyCovariateLaw_def,
      Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]
  have hcd := condDistrib_ae_eq_of_measure_eq_compProd hmW.aemeasurable hmU.aemeasurable hmap
  rw [← marginalW_eq_map] at hcd
  filter_upwards [hcd] with w hw
  rw [propensityFn_apply, hw, toyBernoulliKernel_apply,
    bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton 1) rfl (by norm_num)]

private lemma toyExampleLaw_overlap (β : ℝ) :
    ∃ ε > (0 : ℝ), ∀ᵐ w ∂(marginalW (toyExampleLaw β)),
      ε ≤ propensityFn (toyExampleLaw β) w ∧ propensityFn (toyExampleLaw β) w ≤ 1 - ε := by
  refine ⟨(1 + Real.exp |β|)⁻¹, inv_pos.mpr (by linarith [Real.exp_pos |β|]), ?_⟩
  filter_upwards [propensityFn_toyExampleLaw β, (by rw [marginalW_toyExampleLaw]; exact
    ae_mem_Ioc_uniformMeasure : ∀ᵐ w ∂(marginalW (toyExampleLaw β)), w ∈ Set.Ioc (-1) 1)]
    with w hpw hw
  rw [hpw]; exact logisticPropensity_overlap β hw

private lemma memLp_fst_toyCovariateLaw (β : ℝ) :
    MemLp (fun x : ℝ × ℝ ↦ x.1) 2 (toyCovariateLaw β) := by
  refine MemLp.of_bound measurable_fst.aestronglyMeasurable 1 ?_
  filter_upwards [(by have h := ae_binary_toyExampleLaw β; rwa [marginalX_toyExampleLaw] at h :
    ∀ᵐ x ∂(toyCovariateLaw β), x.1 = 0 ∨ x.1 = 1)] with x hx
  rw [Real.norm_eq_abs]; rcases hx with h | h <;> simp [h]

/-- `toyExampleLaw β` belongs to `l2OutcomeModel (ℝ × ℝ)`. -/
theorem toyExampleLaw_mem_l2OutcomeModel (β : ℝ) :
    toyExampleLaw β ∈ l2OutcomeModel (ℝ × ℝ) := by
  refine ⟨inferInstance, ?_⟩
  rw [toyExampleLaw_def, memLp_map_measure_iff measurable_snd.aestronglyMeasurable
    measurable_toyMap.aemeasurable]
  exact ((memLp_fst_toyCovariateLaw β).comp_measurePreserving
    (measurePreserving_fst (μ := toyCovariateLaw β) (ν := gaussianReal 0 1))).add
    ((memLp_id_gaussianReal' (μ := 0) (v := 1) 2 ENNReal.ofNat_ne_top).comp_measurePreserving
      (measurePreserving_snd (μ := toyCovariateLaw β) (ν := gaussianReal 0 1)))

/-- `ateOp` is an AutoDML operator on `{toyExampleLaw β}`. -/
theorem toyExample_isAutoDMLOperator (β : ℝ) :
    IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ)) :=
  ate_isAutoDMLOperator {toyExampleLaw β} (by rintro P rfl; infer_instance)
    (by rintro P rfl; exact ae_binary_toyExampleLaw β)
    (by rintro P rfl; exact toyExampleLaw_overlap β)

/-- Exact Riesz representer for `toyExampleLaw β`. -/
theorem toyExample_rieszRep (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
        (instIsProbabilityMeasureToyExampleLaw β) =ᵐ[marginalX (toyExampleLaw β)]
      fun x : ℝ × ℝ ↦ x.1 / logisticPropensity β x.2 -
        (1 - x.1) / (1 - logisticPropensity β x.2) := by
  have hr := ate_rieszRep (calP := {toyExampleLaw β}) (Set.mem_singleton (toyExampleLaw β))
    (toyExampleLaw_mem_l2OutcomeModel β).2 (ae_binary_toyExampleLaw β)
    (toyExampleLaw_overlap β)
  filter_upwards [hr, ae_of_ae_map measurable_snd.aemeasurable (by
    rw [← marginalW_def]; exact propensityFn_toyExampleLaw β :
    ∀ᵐ w ∂((marginalX (toyExampleLaw β)).map Prod.snd),
      propensityFn (toyExampleLaw β) w = logisticPropensity β w)] with x hrx hwx
  rw [hrx, ateRieszCandidate_apply, hwx]

/-- Reduced ATE operator $M_h(\eta)(z) = \eta(1) - \eta(0)$ for $h(u, w) = u$. -/
def ateReducedOp (η : ℝ → ℝ) (_ : ℝ) : ℝ := η 1 - η 0

theorem ateReducedOp_def (η : ℝ → ℝ) : ateReducedOp η = fun _ : ℝ ↦ η 1 - η 0 := by rfl
@[simp, grind =] theorem ateReducedOp_apply (η : ℝ → ℝ) (z : ℝ) :
    ateReducedOp η z = η 1 - η 0 := by rfl
@[fun_prop] theorem measurable_ateReducedOp (η : ℝ → ℝ) : Measurable (ateReducedOp η) := by
  rw [ateReducedOp_def]; exact measurable_const

theorem ateReducedOp_permissible :
    IsPermissibleRep (ateOp (𝒲 := ℝ)) (Prod.fst : ℝ × ℝ → ℝ) ateReducedOp :=
  isPermissibleRep_iff.mpr ⟨measurable_fst, fun η _ ↦ measurable_ateReducedOp η,
    fun _ _ _ ↦ by simp [ateReducedOp_apply, ateOp_apply]⟩

private lemma memLp_fst_fst_toyExampleLaw (β : ℝ) :
    MemLp (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) 2 (toyExampleLaw β) :=
  (memLp_fst_toyCovariateLaw β).comp_measurePreserving
    (by rw [← marginalX_toyExampleLaw β, marginalX_def]; exact ⟨measurable_fst, rfl⟩)

private lemma setIntegral_toyExampleLaw (β : ℝ) {f : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) {t : Set (ℝ × ℝ)} (ht : MeasurableSet t) :
    ∫ p in Prod.fst ⁻¹' t, f p.1 * g (p.2 - p.1.1) ∂(toyExampleLaw β) =
      (∫ x in t, f x ∂(toyCovariateLaw β)) * ∫ y, g y ∂(gaussianReal 0 1) := by
  rw [toyExampleLaw_def, setIntegral_map (f := fun p : (ℝ × ℝ) × ℝ ↦ f p.1 * g (p.2 - p.1.1))
      (ht.preimage measurable_fst) ((hf.comp measurable_fst).mul (hg.comp (measurable_snd.sub
        (measurable_fst.comp measurable_fst)))).aestronglyMeasurable
      measurable_toyMap.aemeasurable,
    show (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.1.1 + q.2)) ⁻¹' (Prod.fst ⁻¹' t) = t ×ˢ Set.univ
      from by ext q; simp]
  simp only [add_sub_cancel_left]; rw [setIntegral_prod_mul f g, setIntegral_univ]

private lemma mFst_le_prod : (inferInstance : MeasurableSpace (ℝ × ℝ)).comap
    (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ) ≤ Prod.instMeasurableSpace :=
  @Measurable.comap_le _ _ Prod.instMeasurableSpace inferInstance _ measurable_fst

private lemma condExp_snd_mFst_toyExampleLaw (β : ℝ) :
    (toyExampleLaw β)[Prod.snd | (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst]
      =ᵐ[toyExampleLaw β] fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := by
  have hU_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst]
      (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) :=
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)
  have h1i : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) (toyExampleLaw β) :=
    (memLp_fst_fst_toyExampleLaw β).integrable one_le_two
  have hres_i : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ p.2 - p.1.1) (toyExampleLaw β) :=
    ((toyExampleLaw_mem_l2OutcomeModel β).2.sub (memLp_fst_fst_toyExampleLaw β)).integrable
      one_le_two
  refine (ae_eq_condExp_of_forall_setIntegral_eq mFst_le_prod
    ((toyExampleLaw_mem_l2OutcomeModel β).2.integrable one_le_two)
    (fun _ _ _ ↦ h1i.integrableOn) (fun s ⟨t, ht, hs⟩ _ ↦ ?_)
    hU_sm.aestronglyMeasurable).symm
  subst hs
  change ∫ p in Prod.fst ⁻¹' t, p.1.1 ∂(toyExampleLaw β) =
    ∫ p in Prod.fst ⁻¹' t, Prod.snd p ∂(toyExampleLaw β)
  rw [show (Prod.snd : (ℝ × ℝ) × ℝ → ℝ) = fun p ↦ p.1.1 + (1 : ℝ) * (p.2 - p.1.1)
      from funext fun p ↦ by ring,
    integral_add h1i.integrableOn (hres_i.const_mul 1).integrableOn,
    setIntegral_toyExampleLaw β measurable_const (g := fun y : ℝ ↦ y) measurable_id ht,
    integral_id_gaussianReal, mul_zero, add_zero]

private lemma mCov_le_mFst_toy :
    (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) ≤
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst := by
  rw [show (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) = (Prod.fst : ℝ × ℝ → ℝ) ∘ Prod.fst from rfl,
    ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ)).comap_le

private lemma condExp_snd_mCov_toyExampleLaw (β : ℝ) :
    (toyExampleLaw β)[Prod.snd |
      (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)] =ᵐ[toyExampleLaw β]
      fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := by
  have hU_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).comap
      (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)] (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) :=
    measurable_id.stronglyMeasurable.comp_measurable (comap_measurable _)
  exact (condExp_condExp_of_le mCov_le_mFst_toy mFst_le_prod).symm.trans
    ((condExp_congr_ae (condExp_snd_mFst_toyExampleLaw β)).trans (Filter.EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (mCov_le_mFst_toy.trans mFst_le_prod) hU_sm
        ((memLp_fst_fst_toyExampleLaw β).integrable one_le_two))))

theorem regressionFn_toyExampleLaw (β : ℝ) :
    regressionFn (toyExampleLaw β) =ᵐ[marginalX (toyExampleLaw β)] Prod.fst := by
  have hP := (condExp_snd_ae_eq_regressionFn (toyExampleLaw β)
    ((toyExampleLaw_mem_l2OutcomeModel β).2.integrable one_le_two)).symm.trans
    (condExp_snd_mFst_toyExampleLaw β)
  rw [marginalX_def]
  exact (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun
    (measurable_regressionFn (toyExampleLaw β)) measurable_fst)).mpr hP

theorem gammaRep_toyExampleLaw (β : ℝ) :
    gammaRep (toyExampleLaw β) (Prod.fst : ℝ × ℝ → ℝ) =ᵐ[
      marginalX (pushMeasure Prod.fst (toyExampleLaw β))] id := by
  have hP := (condExp_snd_ae_eq_gammaRep (P := toyExampleLaw β)
    (measurable_fst : Measurable (Prod.fst : ℝ × ℝ → ℝ))
    ((toyExampleLaw_mem_l2OutcomeModel β).2.integrable one_le_two)).symm.trans
    (condExp_snd_mCov_toyExampleLaw β)
  rw [marginalX_pushMeasure measurable_fst, marginalX_def, Measure.map_map measurable_fst
    measurable_fst]
  exact (ae_map_iff (measurable_fst.comp measurable_fst).aemeasurable
    (measurableSet_eq_fun (measurable_gammaRep _ _) measurable_id)).mpr hP

private lemma condExp_res_sq_mFst_toyExampleLaw (β : ℝ) :
    (toyExampleLaw β)[fun p : (ℝ × ℝ) × ℝ ↦ (p.2 - p.1.1) ^ 2 |
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst] =ᵐ[toyExampleLaw β]
      fun _ ↦ (1 : ℝ) := by
  have hres_int : Integrable (fun p : (ℝ × ℝ) × ℝ ↦ (p.2 - p.1.1) ^ 2) (toyExampleLaw β) :=
    ((toyExampleLaw_mem_l2OutcomeModel β).2.sub (memLp_fst_fst_toyExampleLaw β)).integrable_sq
  refine (ae_eq_condExp_of_forall_setIntegral_eq mFst_le_prod hres_int
    (fun _ _ _ ↦ integrableOn_const) (fun s ⟨t, ht, hs⟩ _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  subst hs
  rw [setIntegral_const, smul_eq_mul, mul_one,
    show (toyExampleLaw β).real (Prod.fst ⁻¹' t) = (toyCovariateLaw β).real t by
      rw [← marginalX_toyExampleLaw β, marginalX_def]
      simp only [measureReal_def, Measure.map_apply measurable_fst ht],
    show (fun p : (ℝ × ℝ) × ℝ ↦ (p.2 - p.1.1) ^ 2) = fun p ↦ (1 : ℝ) * (p.2 - p.1.1) ^ 2
      from funext fun _ ↦ (one_mul _).symm,
    setIntegral_toyExampleLaw β measurable_const (g := fun y : ℝ ↦ y ^ 2)
      (measurable_id.pow_const 2) ht,
    setIntegral_const, smul_eq_mul, mul_one, integral_sq_gaussianReal 0 1, NNReal.coe_one,
    zero_pow two_ne_zero, add_zero, mul_one]

theorem condVar_mFst_toyExampleLaw (β : ℝ) :
    Var[Prod.snd; toyExampleLaw β |
      (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst] =ᵐ[toyExampleLaw β]
      fun _ ↦ (1 : ℝ) := by
  rw [condVar]
  exact (condExp_congr_ae ((condExp_snd_mFst_toyExampleLaw β).mono fun p hp ↦ by
    simp only [Pi.pow_apply, Pi.sub_apply]; rw [hp])).trans (condExp_res_sq_mFst_toyExampleLaw β)

theorem condVar_mCov_toyExampleLaw (β : ℝ) :
    Var[Prod.snd; toyExampleLaw β |
      (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)] =ᵐ[
      toyExampleLaw β] fun _ ↦ (1 : ℝ) := by
  rw [condVar]
  refine (condExp_congr_ae ((condExp_snd_mCov_toyExampleLaw β).mono fun p hp ↦ by
    simp only [Pi.pow_apply, Pi.sub_apply]; rw [hp])).trans
    ((condExp_condExp_of_le mCov_le_mFst_toy mFst_le_prod).symm.trans ?_)
  exact (condExp_congr_ae (m := (inferInstance : MeasurableSpace ℝ).comap
    (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)) (condExp_res_sq_mFst_toyExampleLaw β)).trans
    (Filter.EventuallyEq.of_eq (condExp_const (mCov_le_mFst_toy.trans mFst_le_prod) (1 : ℝ)))

private lemma ae_rieszRep_bound_toyExampleLaw (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    ∀ᵐ x ∂(marginalX (toyExampleLaw β)),
      |rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
        (instIsProbabilityMeasureToyExampleLaw β) x| ≤ 1 + Real.exp |β| := by
  have hIoc : ∀ᵐ x ∂(marginalX (toyExampleLaw β)), x.2 ∈ Set.Ioc (-1) 1 :=
    ae_of_ae_map measurable_snd.aemeasurable (by
      rw [← marginalW_def, marginalW_toyExampleLaw]; exact ae_mem_Ioc_uniformMeasure)
  filter_upwards [toyExample_rieszRep β, ae_binary_toyExampleLaw β, hIoc] with x hx hb hw
  rw [hx]; have hov := logisticPropensity_overlap β hw
  have hε : 0 < (1 + Real.exp |β|)⁻¹ := inv_pos.mpr (by linarith [Real.exp_pos |β|])
  rcases hb with h0 | h1
  · rw [h0, zero_div, zero_sub, abs_neg, sub_zero, one_div,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr (logisticPropensity_lt_one β x.2))),
      ← inv_inv (1 + Real.exp |β|)]
    exact inv_anti₀ hε (by linarith [hov.2])
  · rw [h1, sub_self, zero_div, sub_zero, one_div,
      abs_of_pos (inv_pos.mpr (logisticPropensity_pos β x.2)), ← inv_inv (1 + Real.exp |β|)]
    exact inv_anti₀ hε hov.1

private lemma memLp_riesz_mul_res_toyExampleLaw (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    MemLp (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
        (instIsProbabilityMeasureToyExampleLaw β) p.1 *
        (p.2 - regressionFn (toyExampleLaw β) p.1)) 2 (toyExampleLaw β) := by
  have hres : MemLp (fun p : (ℝ × ℝ) × ℝ ↦ p.2 - regressionFn (toyExampleLaw β) p.1) 2
      (toyExampleLaw β) :=
    (toyExampleLaw_mem_l2OutcomeModel β).2.sub
      ((memLp_regressionFn (toyExampleLaw_mem_l2OutcomeModel β).2).comp_measurePreserving
        (by rw [marginalX_def]; exact ⟨measurable_fst, rfl⟩))
  refine (hres.const_mul (1 + Real.exp |β|)).mono
    (((measurable_rieszRep _ _ _).comp measurable_fst).mul
      (measurable_snd.sub ((measurable_regressionFn _).comp measurable_fst))).aestronglyMeasurable
    (Filter.Eventually.mono (ae_of_ae_map measurable_fst.aemeasurable
      (ae_rieszRep_bound_toyExampleLaw β)) fun p hp ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 1 + Real.exp |β|)]
  exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)

private lemma integral_logisticPropensity (β : ℝ) :
    ∫ w, logisticPropensity β w ∂(uniformMeasure (-1) 1) = 1 / 2 := by
  have hc : Continuous (logisticPropensity β) := by
    rw [logisticPropensity_def]
    exact Continuous.inv₀ (continuous_const.add (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))) fun w ↦ (by linarith [Real.exp_pos (-β * w)])
  have hneg : ∫ w in (-1 : ℝ)..1, logisticPropensity β (-w) =
      ∫ w in (-1 : ℝ)..1, logisticPropensity β w := by
    simpa only [neg_neg] using intervalIntegral.integral_comp_neg (logisticPropensity β)
      (a := -1) (b := 1)
  have hsub : ∫ w in (-1 : ℝ)..1, logisticPropensity β (-w) =
      (∫ _ in (-1 : ℝ)..1, (1 : ℝ)) - ∫ w in (-1 : ℝ)..1, logisticPropensity β w := by
    rw [show (fun w ↦ logisticPropensity β (-w)) = fun w ↦ 1 - logisticPropensity β w from
      funext fun w ↦ (one_sub_logisticPropensity β w).symm]
    exact intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable (-1) 1)
  have hconst : ∫ _ in (-1 : ℝ)..1, (1 : ℝ) = 2 := by norm_num
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul,
    show ∫ w in (-1 : ℝ)..1, logisticPropensity β w = 1 by linarith]; norm_num

private lemma marginalX_pushMeasure_toyExampleLaw (β : ℝ) :
    marginalX (pushMeasure (Prod.fst : ℝ × ℝ → ℝ) (toyExampleLaw β)) =
      bernoulliMeasure (1 : ℝ) 0 ⟨1 / 2, by norm_num⟩ := by
  have _ := unifProb
  have hi1 : Integrable (logisticPropensity β) (uniformMeasure (-1) 1) :=
    (MemLp.of_bound (measurable_logisticPropensity β).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (logisticPropensity_pos β w)]
        exact (logisticPropensity_lt_one β w).le)).integrable one_le_two
  have hlint1 : ∫⁻ w, ENNReal.ofReal (logisticPropensity β w) ∂(uniformMeasure (-1) 1) =
      ENNReal.ofReal (1 / 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi1
      (Filter.Eventually.of_forall fun w ↦ (logisticPropensity_pos β w).le),
      integral_logisticPropensity β]
  have hlint0 : ∫⁻ w, ENNReal.ofReal (1 - logisticPropensity β w) ∂(uniformMeasure (-1) 1) =
      ENNReal.ofReal (1 / 2) := by
    have hi0 : Integrable (fun w ↦ 1 - logisticPropensity β w) (uniformMeasure (-1) 1) :=
      (integrable_const 1).sub hi1
    rw [← ofReal_integral_eq_lintegral_ofReal hi0 (Filter.Eventually.of_forall fun w ↦
        sub_nonneg.mpr (logisticPropensity_lt_one β w).le), integral_sub (integrable_const 1) hi1,
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_logisticPropensity β]; norm_num
  refine Measure.ext fun s hs ↦ ?_; classical
  rw [marginalX_pushMeasure measurable_fst, marginalX_toyExampleLaw, toyCovariateLaw_def,
    Measure.map_map measurable_fst measurable_swap,
    show (Prod.fst : ℝ × ℝ → ℝ) ∘ Prod.swap = Prod.snd from rfl,
    Measure.map_apply measurable_snd hs, Measure.compProd_apply (hs.preimage measurable_snd)]
  have hker : ∀ w, toyBernoulliKernel β w (Prod.mk w ⁻¹' (Prod.snd ⁻¹' s)) =
      (if (1 : ℝ) ∈ s then ENNReal.ofReal (logisticPropensity β w) else 0) +
      (if (0 : ℝ) ∈ s then ENNReal.ofReal (1 - logisticPropensity β w) else 0) := fun w ↦ by
    change toyBernoulliKernel β w s = _; rw [toyBernoulliKernel_apply, bernoulliMeasure_apply _ hs]
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp only [h1, h0, ↓reduceIte, add_zero, zero_add, coe_toNNReal_eq_ofReal,
        unitInterval.coe_symm_eq]
    rw [← ENNReal.ofReal_add (logisticPropensity_pos β w).le
      (sub_nonneg.mpr (logisticPropensity_lt_one β w).le), add_sub_cancel, ENNReal.ofReal_one]
  simp_rw [hker]
  rw [lintegral_add_left (by by_cases h1 : (1 : ℝ) ∈ s <;> simp only [h1, ↓reduceIte]; exacts
      [(measurable_logisticPropensity β).ennreal_ofReal, measurable_const]),
    bernoulliMeasure_apply _ hs]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
    simp only [h1, h0, ↓reduceIte, lintegral_zero, add_zero, zero_add, hlint1, hlint0,
      coe_toNNReal_eq_ofReal, unitInterval.coe_symm_eq]
  · rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  · norm_num

private lemma alphaRep_toyExampleLaw (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    alphaRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
        (instIsProbabilityMeasureToyExampleLaw β) (Prod.fst : ℝ × ℝ → ℝ)
      =ᵐ[marginalX (pushMeasure Prod.fst (toyExampleLaw β))]
        fun u : ℝ ↦ if u = 1 then (2 : ℝ) else if u = 0 then -2 else 0 := by
  let P := toyExampleLaw β; let PZ := pushMeasure (Prod.fst : ℝ × ℝ → ℝ) P
  let _ := prop_rep_functional_operator (ateOp (𝒲 := ℝ)) ateReducedOp Prod.fst
    ateReducedOp_permissible (calP := {P})
  let α : ℝ → ℝ := fun u ↦ if u = 1 then 2 else if u = 0 then -2 else 0
  have hαm : Measurable α := Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const)
  have hα_lp : MemLp α 2 (marginalX PZ) := MemLp.of_bound hαm.aestronglyMeasurable 2
    (Filter.Eventually.of_forall fun u ↦ by
      rw [Real.norm_eq_abs]; dsimp [α]; split_ifs <;> norm_num)
  refine (prop_rep_functional_rieszRep (ateOp (𝒲 := ℝ)) ateReducedOp Prod.fst
    ateReducedOp_permissible (Set.mem_singleton P) (toyExampleLaw_mem_l2OutcomeModel β)
    (pushMeasure_mem_pushModel (Set.mem_singleton P)) inferInstance).symm.trans
    ((rieszRep_ae_eq_of_spec ateReducedOp (pushMeasure_mem_pushModel (Set.mem_singleton P))
      (pushMeasure_mem_l2OutcomeModel measurable_fst (toyExampleLaw_mem_l2OutcomeModel β))
      hαm hα_lp fun η hηm _ ↦ ?_).symm)
  rw [show ∫ q : ℝ × ℝ, ateReducedOp η q.1 ∂PZ = ∫ u, ateReducedOp η u ∂(marginalX PZ) from by
      rw [marginalX_def]; exact (integral_map measurable_fst.aemeasurable
        (measurable_ateReducedOp η).aestronglyMeasurable).symm,
    show ∫ q : ℝ × ℝ, α q.1 * η q.1 ∂PZ = ∫ u, α u * η u ∂(marginalX PZ) from by
      rw [marginalX_def]; exact (integral_map measurable_fst.aemeasurable
        (hαm.mul hηm).aestronglyMeasurable).symm, marginalX_pushMeasure_toyExampleLaw β]
  simp only [ateReducedOp_apply, integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_bernoulliMeasure, α]; norm_num; ring

private lemma integral_toyExampleLaw_fst_mul_res_sq (β : ℝ) {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    ∫ p : (ℝ × ℝ) × ℝ, f p.1 * (p.2 - p.1.1) ^ 2 ∂(toyExampleLaw β) =
      ∫ x : ℝ × ℝ, f x ∂(toyCovariateLaw β) := by
  rw [← setIntegral_univ, ← Set.preimage_univ (f := (Prod.fst : (ℝ × ℝ) × ℝ → ℝ × ℝ)),
    setIntegral_toyExampleLaw β hf (g := fun y : ℝ ↦ y ^ 2) (measurable_id.pow_const 2)
      MeasurableSet.univ, setIntegral_univ, integral_sq_gaussianReal 0 1, NNReal.coe_one,
    zero_pow two_ne_zero, add_zero, mul_one]

/-- Exact reduced asymptotic variance $V_{h,P} = 4$. -/
theorem toyExample_asymptoticVarRep (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    asymptoticVarRep (ateOp (𝒲 := ℝ)) ateReducedOp (Prod.fst : ℝ × ℝ → ℝ)
        (Set.mem_singleton (toyExampleLaw β)) (instIsProbabilityMeasureToyExampleLaw β) = 4 := by
  let P := toyExampleLaw β
  let _ := prop_rep_functional_operator (ateOp (𝒲 := ℝ)) ateReducedOp Prod.fst
    ateReducedOp_permissible (calP := {P})
  have hPZ : marginalX (pushMeasure Prod.fst P) = P.map (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) := by
    rw [marginalX_pushMeasure measurable_fst, marginalX_def,
      Measure.map_map measurable_fst measurable_fst]; rfl
  have hmU : AEMeasurable (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) P :=
    (measurable_fst.comp measurable_fst).aemeasurable
  have hg := gammaRep_toyExampleLaw β; rw [hPZ] at hg
  have hγ_ae : (fun p : (ℝ × ℝ) × ℝ ↦ gammaRep P (Prod.fst : ℝ × ℝ → ℝ) p.1.1) =ᵐ[P]
      fun p ↦ p.1.1 := ae_of_ae_map hmU hg
  have hMγ_x : ateReducedOp (gammaRep P Prod.fst) =ᵐ[marginalX (pushMeasure Prod.fst P)]
      fun _ ↦ (1 : ℝ) :=
    ((inferInstance : IsAutoDMLOperator (pushModel Prod.fst {P}) ateReducedOp).ae_eq_congr
      (pushMeasure_mem_pushModel (Set.mem_singleton P)) (measurable_gammaRep P Prod.fst)
      (memLp_gammaRep measurable_fst (toyExampleLaw_mem_l2OutcomeModel β).2) measurable_id (by
        rw [marginalX_pushMeasure_toyExampleLaw β]
        exact MemLp.of_bound measurable_id.aestronglyMeasurable 1
          (by rw [ae_iff, bernoulliMeasure_def]; simp))
      (gammaRep_toyExampleLaw β)).trans (Filter.Eventually.of_forall fun _ ↦ by
        simp [ateReducedOp_apply])
  have hψ1 : repFunctional ateReducedOp (Prod.fst : ℝ × ℝ → ℝ) P = 1 := by
    rw [repFunctional_def, autoDMLFunctional_eq_integral_marginalX ateReducedOp
      (calP := pushModel Prod.fst {P}), ← gammaRep_def P Prod.fst, integral_congr_ae hMγ_x,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hPZ] at hMγ_x
  have hMγ_ae : (fun p : (ℝ × ℝ) × ℝ ↦ ateReducedOp (gammaRep P Prod.fst) p.1.1) =ᵐ[P]
      fun _ ↦ (1 : ℝ) := ae_of_ae_map hmU hMγ_x
  have hα_map := alphaRep_toyExampleLaw β; rw [hPZ] at hα_map
  have hα2 : (fun p : (ℝ × ℝ) × ℝ ↦ alphaRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton P)
      (instIsProbabilityMeasureToyExampleLaw β) Prod.fst p.1.1 ^ 2) =ᵐ[P] fun _ ↦ (4 : ℝ) := by
    filter_upwards [ae_of_ae_map hmU hα_map,
      ae_of_ae_map measurable_fst.aemeasurable (ae_binary_toyExampleLaw β)] with p hp hb
    rw [hp]; rcases hb with h | h <;> (simp [h]; norm_num)
  have hφ_ae : (fun p : (ℝ × ℝ) × ℝ ↦ (estimatingFn ateReducedOp (gammaRep P Prod.fst)
      (alphaRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton P)
        (instIsProbabilityMeasureToyExampleLaw β) Prod.fst)
      (repFunctional ateReducedOp Prod.fst P) (p.1.1, p.2)) ^ 2) =ᵐ[P]
      fun p ↦ 4 * (p.2 - p.1.1) ^ 2 := by
    filter_upwards [hMγ_ae, hγ_ae, hα2] with p hMp hγp hαp
    simp only [estimatingFn_apply]; rw [hMp, hγp, hψ1, add_sub_cancel_left, mul_pow, hαp]
  rw [asymptoticVarRep_def, integral_congr_ae hφ_ae,
    integral_toyExampleLaw_fst_mul_res_sq β measurable_const, integral_const, probReal_univ,
    smul_eq_mul, one_mul]

/-- Exact full-covariate asymptotic variance $V_P$: $V_P = 4$ when
$\beta = 0$ and $V_P = 2 + \frac{e^\beta - e^{-\beta}}{\beta}$ when $\beta \neq 0$. -/
theorem toyExample_asymptoticVar (β : ℝ)
    [IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ))] :
    asymptoticVar (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
        (instIsProbabilityMeasureToyExampleLaw β) =
      if β = 0 then 4 else 2 + (Real.exp β - Real.exp (-β)) / β := by
  let P := toyExampleLaw β; let μ := uniformMeasure (-1) 1
  have hY := (toyExampleLaw_mem_l2OutcomeModel β).2; have _ := unifProb
  have hdec := (asymptoticVar_eq_variance_add (ateOp (𝒲 := ℝ)) (Set.mem_singleton P) hY
    (memLp_riesz_mul_res_toyExampleLaw β)).1
  have hMγ_x : ateOp (regressionFn P) =ᵐ[marginalX P] fun _ ↦ (1 : ℝ) :=
    ((inferInstance : IsAutoDMLOperator {P} (ateOp (𝒲 := ℝ))).ae_eq_congr (Set.mem_singleton P)
      (measurable_regressionFn P) (memLp_regressionFn hY) measurable_fst (by
        rw [marginalX_toyExampleLaw]; exact memLp_fst_toyCovariateLaw β)
      (regressionFn_toyExampleLaw β)).trans (Filter.Eventually.of_forall fun _ ↦ by
        simp [ateOp_apply])
  have hMγ : (fun p : (ℝ × ℝ) × ℝ ↦ ateOp (regressionFn P) p.1) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
    ae_of_ae_map measurable_fst.aemeasurable hMγ_x
  have hvar0 : Var[fun p : (ℝ × ℝ) × ℝ ↦ ateOp (regressionFn P) p.1; P] = 0 := by
    rw [variance_congr hMγ, variance_eq_sub (memLp_const (1 : ℝ))]; simp
  let α : ℝ × ℝ → ℝ := fun x ↦
    x.1 / logisticPropensity β x.2 - (1 - x.1) / (1 - logisticPropensity β x.2)
  have hαm : Measurable α := (measurable_fst.div ((measurable_logisticPropensity β).comp
    measurable_snd)).sub ((measurable_const.sub measurable_fst).div (measurable_const.sub
    ((measurable_logisticPropensity β).comp measurable_snd)))
  have hα2_int : Integrable (fun q : ℝ × ℝ ↦ α q.swap ^ 2) (μ ⊗ₘ toyBernoulliKernel β) := by
    have hlp : Integrable (fun x : ℝ × ℝ ↦ α x ^ 2) (toyCovariateLaw β) :=
      (MemLp.of_bound (hαm.pow_const 2).aestronglyMeasurable ((1 + Real.exp |β|) ^ 2) (by
        have hr := toyExample_rieszRep β; have hb := ae_rieszRep_bound_toyExampleLaw β
        rw [marginalX_toyExampleLaw] at hr hb
        filter_upwards [hr, hb] with x hrx hbx
        dsimp only [α]; rw [Real.norm_eq_abs, abs_pow, ← hrx]
        exact pow_le_pow_left₀ (abs_nonneg _) hbx 2)).integrable one_le_two
    rw [toyCovariateLaw_def] at hlp
    exact (integrable_map_measure (hαm.pow_const 2).aestronglyMeasurable
      measurable_swap.aemeasurable).mp hlp
  have hcomp : ∫ x : ℝ × ℝ, α x ^ 2 ∂(toyCovariateLaw β) =
      ∫ w : ℝ, 2 + Real.exp (-β * w) + Real.exp (β * w) ∂μ := by
    rw [toyCovariateLaw_def, integral_map measurable_swap.aemeasurable
      (hαm.pow_const 2).aestronglyMeasurable, Measure.integral_compProd hα2_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only; rw [toyBernoulliKernel_apply, integral_bernoulliMeasure]
    have hp := logisticPropensity_pos β w; have hq := sub_pos.mpr (logisticPropensity_lt_one β w)
    simp only [Prod.swap_prod_mk, α, smul_eq_mul]
    rw [show logisticPropensity β w * (1 / logisticPropensity β w -
        (1 - 1) / (1 - logisticPropensity β w)) ^ 2 +
      (1 - logisticPropensity β w) * (0 / logisticPropensity β w -
        (1 - 0) / (1 - logisticPropensity β w)) ^ 2 =
      (logisticPropensity β w)⁻¹ + (1 - logisticPropensity β w)⁻¹ from by
      field_simp [hp.ne', hq.ne']; ring,
      one_sub_logisticPropensity, logisticPropensity_apply, logisticPropensity_apply, inv_inv,
      inv_inv, show -β * (-w) = β * w by ring]; ring
  rw [hdec, hvar0, zero_add, integral_congr_ae (by
      exact (ae_of_ae_map measurable_fst.aemeasurable (regressionFn_toyExampleLaw β)).mono
        fun p hp ↦ by dsimp only at hp ⊢; rw [hp] :
      (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton P)
        (instIsProbabilityMeasureToyExampleLaw β) p.1 ^ 2 * (p.2 - regressionFn P p.1) ^ 2) =ᵐ[P]
        fun p ↦ rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton P)
          (instIsProbabilityMeasureToyExampleLaw β) p.1 ^ 2 * (p.2 - p.1.1) ^ 2),
    integral_toyExampleLaw_fst_mul_res_sq β ((measurable_rieszRep _ _ _).pow_const 2),
    integral_congr_ae (by
      have hr := toyExample_rieszRep β; rw [marginalX_toyExampleLaw] at hr
      exact hr.mono fun x hx ↦ by dsimp only [α] at hx ⊢; rw [hx] :
      (fun x : ℝ × ℝ ↦ rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton P)
        (instIsProbabilityMeasureToyExampleLaw β) x ^ 2) =ᵐ[toyCovariateLaw β] fun x ↦ α x ^ 2),
    hcomp]
  by_cases hβ : β = 0
  · subst hβ; simp [μ, integral_const, probReal_univ]; norm_num
  · simp only [hβ, ↓reduceIte]
    have hi1 : Integrable (fun w ↦ Real.exp (-β * w)) μ := integrable_exp_mul_id_uniformMeasure
    have hi2 : Integrable (fun w ↦ Real.exp (β * w)) μ := integrable_exp_mul_id_uniformMeasure
    have hmgf : ∀ t ≠ (0 : ℝ), ∫ w, Real.exp (t * w) ∂μ = (Real.exp t - Real.exp (-t)) / (2 * t) :=
      fun t ht ↦ by
        have h := mgf_id_uniformMeasure (a := -1) (b := 1) (t := t) (by norm_num) ht
        rw [mgf] at h; simp only [id_eq] at h; rw [h]; field_simp [ht]; ring
    rw [integral_add (f := fun w ↦ 2 + Real.exp (-β * w)) ((integrable_const 2).add hi1) hi2,
      integral_add (f := fun _ : ℝ ↦ (2 : ℝ)) (integrable_const 2) hi1, integral_const,
      probReal_univ, smul_eq_mul, one_mul, hmgf (-β) (neg_ne_zero.mpr hβ), hmgf β hβ, neg_neg]
    field_simp [hβ]; ring

/-- **Example 7**: joint non-vacuity witness showing that for every
$\beta \in \mathbb{R}$, `toyExampleLaw β` satisfies all hypotheses of Theorem 1
(`thm_delete_overadjust`) with $Z = h(U, W) = U$, and attains $V_{h,P} = 4$ and
$V_P = 2 + \frac{e^\beta - e^{-\beta}}{\beta}$ ($\beta \neq 0$, $4$ at $\beta = 0$). -/
theorem ex_toy_example (β : ℝ) :
    toyExampleLaw β ∈ l2OutcomeModel (ℝ × ℝ) ∧
    IsAutoDMLOperator {toyExampleLaw β} (ateOp (𝒲 := ℝ)) ∧
    IsPermissibleRep (ateOp (𝒲 := ℝ)) (Prod.fst : ℝ × ℝ → ℝ) ateReducedOp ∧
    let _ := toyExample_isAutoDMLOperator β
    MemLp (fun p : (ℝ × ℝ) × ℝ ↦ rieszRep (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
      (instIsProbabilityMeasureToyExampleLaw β) p.1 *
      (p.2 - regressionFn (toyExampleLaw β) p.1)) 2 (toyExampleLaw β) ∧
    ((fun p : (ℝ × ℝ) × ℝ ↦ gammaRep (toyExampleLaw β) (Prod.fst : ℝ × ℝ → ℝ) p.1.1)
      =ᵐ[toyExampleLaw β] fun p ↦ regressionFn (toyExampleLaw β) p.1) ∧
    (Var[Prod.snd; toyExampleLaw β |
        (inferInstance : MeasurableSpace ℝ).comap (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1)]
      =ᵐ[toyExampleLaw β]
      Var[Prod.snd; toyExampleLaw β |
        (inferInstance : MeasurableSpace (ℝ × ℝ)).comap Prod.fst]) ∧
    asymptoticVarRep (ateOp (𝒲 := ℝ)) ateReducedOp (Prod.fst : ℝ × ℝ → ℝ)
      (Set.mem_singleton (toyExampleLaw β)) (instIsProbabilityMeasureToyExampleLaw β) = 4 ∧
    asymptoticVar (ateOp (𝒲 := ℝ)) (Set.mem_singleton (toyExampleLaw β))
      (instIsProbabilityMeasureToyExampleLaw β) =
      (if β = 0 then 4 else 2 + (Real.exp β - Real.exp (-β)) / β) := by
  let _ := toyExample_isAutoDMLOperator β
  have hg := gammaRep_toyExampleLaw β
  rw [marginalX_pushMeasure measurable_fst, marginalX_def,
    Measure.map_map measurable_fst measurable_fst] at hg
  refine ⟨toyExampleLaw_mem_l2OutcomeModel β, inferInstance, ateReducedOp_permissible,
    memLp_riesz_mul_res_toyExampleLaw β, ?_,
    (condVar_mCov_toyExampleLaw β).trans (condVar_mFst_toyExampleLaw β).symm,
    toyExample_asymptoticVarRep β, toyExample_asymptoticVar β⟩
  filter_upwards [ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable hg,
    ae_of_ae_map measurable_fst.aemeasurable (regressionFn_toyExampleLaw β)] with p h1 h2
  dsimp only [Function.comp_apply, id_eq] at h1; rw [h1, h2]

end ToyExample

end Papers.arxiv_2607_03351
