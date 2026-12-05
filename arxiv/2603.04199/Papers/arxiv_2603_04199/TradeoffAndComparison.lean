module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Bell, Timothy Johnston, Antoine
   Luciano, Christian P Robert, "Bayesian Adversarial Privacy", arXiv:2603.04199 (v2),
   https://arxiv.org/abs/2603.04199. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.Indistinguishability
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2603_04199.CoinTossLP

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Posterior

/-!
# Bayesian Adversarial Privacy: Trade-off Geometry, Misalignment, DP, and SDC

This module formalizes the theoretical remarks and framework comparisons of `arXiv:2603.04199v2`
under standard Lean axioms:

- Section 3.1 (Multiple Bobs or Eves): linear risk additivity and a `min` counterexample.
- Section 3.2 (Misaligned agents): worst-case privacy guarantee and ranking-reversal witness.
- Section 3.3 (R--U geometry & Bob-invariance): coordinates, slope $1/\lambda$, Blackwell and corner
  bounds, Bob-invariance, and corner attainment (`optimalDecisionRelease_attains_corner`).
- Section 4 (Coin-toss tie-ins): randomized-response rules, optimal posteriors, corner gap.
- Section 3.4 & 4.2 (DP & SDC): `ENNReal` DP bridge, $\epsilon$-DP bounds & calibrations
  (`satisfiesEpsilonDP_coinRandKernel_opt`/`_half`), tagged mixtures, convexity of
  `attainableRiskRegion` (`convex_attainableRiskRegion`), and Slater duality
  (`exists_lagrange_multiplier_of_sdc_optimal`).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2603_04199

/-! ### Private Helpers -/

section PrivateHelpers

private lemma bool_measure_apply (μ : Measure Bool) (s : Set Bool) :
    μ s = s.indicator (fun _ ↦ 1) false * μ {false} +
      s.indicator (fun _ ↦ 1) true * μ {true} := by
  rw [← setLIntegral_one, ← lintegral_indicator MeasurableSet.of_discrete, lintegral_fintype,
    Fintype.sum_bool, add_comm]
private lemma bool_measure_ext_singleton {μ ν : Measure Bool}
    (h0 : μ {false} = ν {false}) (h1 : μ {true} = ν {true}) : μ = ν :=
  Measure.ext fun s _ ↦ by rw [bool_measure_apply μ s, bool_measure_apply ν s, h0, h1]
private lemma finite_ae_eq_eval {α β : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → β}
    (hae : f =ᵐ[μ] g) {a : α} (ha : μ {a} ≠ 0) : f a = g a := by_contra fun hne ↦ ha
  (measure_mono_null (fun y hy ↦ by rw [Set.mem_singleton_iff] at hy; subst hy; exact hne) hae)
private lemma fintype_measure_eq_sum {γ : Type*} [Fintype γ] [MeasurableSpace γ]
    [DiscreteMeasurableSpace γ] (μ : Measure γ) (u : Set γ) :
    μ u = ∑ x : γ, u.indicator (fun _ ↦ (1 : ℝ≥0∞)) x * μ {x} := by
  rw [← setLIntegral_one, ← lintegral_indicator MeasurableSet.of_discrete, lintegral_fintype]
private lemma fintype_kernel_sum {γ δ : Type*} [Fintype γ] [Fintype δ] [MeasurableSpace γ]
    [MeasurableSpace δ] [DiscreteMeasurableSpace δ] (k : Kernel γ δ) (μ : Measure γ)
    (u : Set γ) (v : Set δ) : (∑ x : γ, u.indicator (fun x ↦ k x v) x * μ {x}) =
      ∑ x : γ, ∑ y : δ, u.indicator (fun _ ↦ 1) x * v.indicator (fun _ ↦ 1) y *
        (μ {x} * k x {y}) := Finset.sum_congr rfl fun x _ ↦ by
  rw [show u.indicator (fun x ↦ k x v) x = u.indicator (fun _ ↦ 1) x * k x v by
      classical by_cases hx : x ∈ u <;> simp [hx],
    fintype_measure_eq_sum (k x) v, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun y _ ↦ by ring
private lemma finite_posterior_singleton {α β : Type*} [Finite α] [Finite β]
    [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [StandardBorelSpace α] [Nonempty α] {κ : Kernel α β}
    {η : Kernel β α} [IsMarkovKernel κ] [IsMarkovKernel η] (π : Measure α)
    [IsProbabilityMeasure π] (hsingle : ∀ b a, (κ ∘ₘ π) {b} * η b {a} = π {a} * κ a {b}) :
    η =ᵐ[κ ∘ₘ π] κ†π := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β
  refine ae_eq_posterior_of_compProd_eq (Measure.ext_prod fun {s t} hs ht ↦ ?_)
  rw [Measure.compProd_apply_prod hs ht, Measure.map_apply measurable_swap (hs.prod ht),
    Set.preimage_swap_prod, Measure.compProd_apply_prod ht hs, ← lintegral_indicator hs,
    ← lintegral_indicator ht, lintegral_fintype, lintegral_fintype,
    fintype_kernel_sum η (κ ∘ₘ π) s t, fintype_kernel_sum κ π t s, Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hsingle b a]; ring
private lemma bernoulliBool_apply_true (p : unitInterval) :
    bernoulliMeasure true false p {true} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton true) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
private lemma bernoulliBool_apply_false (p : unitInterval) :
    bernoulliMeasure true false p {false} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton false) (by decide) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl
private lemma bernoulliBool_rev_apply_false (p : unitInterval) :
    bernoulliMeasure false true p {false} = ENNReal.ofReal (p : ℝ) := by
  rw [bernoulliMeasure_apply_of_mem_of_notMem p (measurableSet_singleton false) rfl (by decide),
    ENNReal.ofReal_eq_coe_nnreal p.2.1]; rfl
private lemma bernoulliBool_rev_apply_true (p : unitInterval) :
    bernoulliMeasure false true p {true} = ENNReal.ofReal (1 - (p : ℝ)) := by
  rw [bernoulliMeasure_apply_of_notMem_of_mem p (measurableSet_singleton true) (by decide) rfl,
    ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.2.2)]; rfl
private lemma ofReal_integral_bool (μ : Measure Bool) [IsProbabilityMeasure μ] {f : Bool → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∫⁻ x, ENNReal.ofReal (f x) ∂μ = ENNReal.ofReal (∫ x, f x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (ae_of_all _ hf)).symm
private lemma nullRelease_comp_prob {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] : nullRelease α ∘ₘ μ = Measure.dirac () := by
  rw [nullRelease_def]; ext s hs; simp
private lemma posterior_nullRelease_bool (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ((nullRelease Bool)†μ) () = μ := by
  have hcomp := nullRelease_comp_prob μ
  exact (finite_ae_eq_eval (finite_posterior_singleton (η := Kernel.const Unit μ) μ fun u x ↦ by
    cases u; simp [hcomp, nullRelease_apply]) (a := ()) (by rw [hcomp]; simp)).symm
private lemma avgRisk_deterministic_eq {Ω H D : Type*}
    [MeasurableSpace Ω] [MeasurableSpace H] [MeasurableSpace D] (ℓ : Ω → D → ℝ≥0∞)
    (κ : Kernel Ω H) (μ : Measure Ω) {δ : H → D} (hδ : Measurable δ) (hℓ : Measurable (uncurry ℓ)) :
    avgRisk ℓ κ (Kernel.deterministic δ hδ) μ = ∫⁻ ω, ∫⁻ y, ℓ ω (δ y) ∂(κ ω) ∂μ := by
  rw [avgRisk]; refine lintegral_congr fun ω ↦ ?_
  have hℓω : Measurable (fun y ↦ ℓ ω y) := hℓ.comp measurable_prodMk_left
  rw [Kernel.lintegral_comp _ κ ω hℓω]; simp_rw [Kernel.lintegral_deterministic' hδ hℓω]
private lemma lintegral_finset_sum_priv {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, Measurable (f i)) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with | empty => simp | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]; rw [lintegral_add_left (hf a (Finset.mem_insert_self a t)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
private lemma lintegral_ofReal_sum_mul {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) (w : ι → ℝ) (g : ι → α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hg_nn : ∀ i x, 0 ≤ g i x) (hg_meas : ∀ i, Measurable (g i)) :
    ∫⁻ x, ENNReal.ofReal (∑ i, w i * g i x) ∂μ =
      ∑ i, ENNReal.ofReal (w i) * ∫⁻ x, ENNReal.ofReal (g i x) ∂μ := by
  have hpt : (fun x ↦ ENNReal.ofReal (∑ i, w i * g i x)) =
      fun x ↦ ∑ i, ENNReal.ofReal (w i) * ENNReal.ofReal (g i x) := funext fun x ↦ by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hw i) (hg_nn i x)]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (hw i)
  rw [hpt, lintegral_finset_sum_priv _ fun i _ ↦ (hg_meas i).ennreal_ofReal.const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ lintegral_const_mul _ (hg_meas i).ennreal_ofReal
private lemma integral_finset_sum_priv {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧ ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical induction s using Finset.induction_on with | empty => simp | @insert a t ha ih =>
    have ⟨hi, hs⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]; exact ⟨(hf a (Finset.mem_insert_self a t)).add hi,
      by rw [integral_add (hf a (Finset.mem_insert_self a t)) hi, hs]⟩
private lemma isArgminEstimator_congr_measure {Ω H D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace D] [StandardBorelSpace Ω] [Nonempty Ω]
    {ℓ : Ω → D → ℝ≥0∞} {κ : Kernel Ω H} [IsFiniteKernel κ] {μ₁ μ₂ : Measure Ω}
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] {f : H → D} (hμ : μ₁ = μ₂)
    (h : IsArgminEstimator ℓ κ μ₁ f) : IsArgminEstimator ℓ κ μ₂ f := hμ ▸ h
private lemma posterior_congr_kernel {Ω H : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [StandardBorelSpace Ω] [Nonempty Ω] {κ₁ κ₂ : Kernel Ω H} [IsFiniteKernel κ₁]
    [IsFiniteKernel κ₂] (μ : Measure Ω) [IsFiniteMeasure μ] (hκ : κ₁ = κ₂) (y : H) :
    (κ₁†μ) y = (κ₂†μ) y := by subst hκ; rfl
private lemma one_sub_inv_one_add_exp (eps : ℝ) :
    1 - (1 + Real.exp eps)⁻¹ = (1 + Real.exp (-eps))⁻¹ := by
  rw [Real.exp_neg]; field_simp [(Real.exp_pos eps).ne',
    (by positivity : 0 < 1 + Real.exp eps).ne', (by positivity : 0 < 1 + (Real.exp eps)⁻¹).ne']
  ring

end PrivateHelpers

/-! ### 1. Section 3.1: Multiple Bobs or Eves (`sections/agents_v5.tex:66-72`) -/

section MultipleAgents

/-- Linearly weighted sum loss $L(\omega, \delta) = \sum_i w_i L^{(i)}(\omega, \delta^{(i)})$. -/
def weightedSumLoss {ι Ω : Type*} {D : ι → Type*} [Fintype ι]
    (w : ι → ℝ) (L : ∀ i, Ω → D i → ℝ) (ω : Ω) (δ : ∀ i, D i) : ℝ :=
  ∑ i, w i * L i ω (δ i)
lemma weightedSumLoss_def {ι Ω : Type*} {D : ι → Type*} [Fintype ι]
    (w : ι → ℝ) (L : ∀ i, Ω → D i → ℝ) :
    weightedSumLoss w L = fun ω δ ↦ ∑ i, w i * L i ω (δ i) := by rfl
@[simp] lemma weightedSumLoss_apply {ι Ω : Type*} {D : ι → Type*} [Fintype ι]
    (w : ι → ℝ) (L : ∀ i, Ω → D i → ℝ) (ω : Ω) (δ : ∀ i, D i) :
    weightedSumLoss w L ω δ = ∑ i, w i * L i ω (δ i) := by rfl
lemma weightedSumLoss_nonneg {ι Ω : Type*} {D : ι → Type*} [Fintype ι]
    {w : ι → ℝ} {L : ∀ i, Ω → D i → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hL : ∀ i ω d, 0 ≤ L i ω d) (ω : Ω) (δ : ∀ i, D i) :
    0 ≤ weightedSumLoss w L ω δ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hL i ω (δ i))

/-- Componentwise Bayes-optimal rules assemble into a Bayes-optimal vector rule for any
nonnegatively weighted linear combination of losses. -/
theorem isArgminEstimator_weightedSumLoss {ι Ω H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace H] [∀ i, MeasurableSpace (D i)]
    [StandardBorelSpace Ω] [Nonempty Ω] {w : ι → ℝ} {L : ∀ i, Ω → D i → ℝ}
    (κ : Kernel Ω H) [IsFiniteKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {δ : ∀ i, H → D i} (hw : ∀ i, 0 ≤ w i) (hL_nn : ∀ i ω d, 0 ≤ L i ω d)
    (hL_meas : ∀ i d, Measurable (fun ω ↦ L i ω d))
    (hδ : ∀ i, IsArgminEstimator (fun ω d ↦ ENNReal.ofReal (L i ω d)) κ μ (δ i)) :
    IsArgminEstimator (fun ω d ↦ ENNReal.ofReal (weightedSumLoss w L ω d)) κ μ
      (fun y i ↦ δ i y) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ (hδ i).measurable, ?_⟩
  filter_upwards [ae_all_iff.mpr fun i ↦ (hδ i).property] with y hy
  refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ (fun i ↦ δ i y))
  have hsplit : ∀ f : ∀ i, D i,
      ∫⁻ ω, ENNReal.ofReal (weightedSumLoss w L ω f) ∂((κ†μ) y) =
        ∑ i, ENNReal.ofReal (w i) * ∫⁻ ω, ENNReal.ofReal (L i ω (f i)) ∂((κ†μ) y) := fun f ↦ by
    simp_rw [weightedSumLoss_apply]
    exact lintegral_ofReal_sum_mul _ w (fun i ω ↦ L i ω (f i)) hw (fun i ω ↦ hL_nn i ω (f i))
      fun i ↦ hL_meas i (f i)
  rw [hsplit (fun i ↦ δ i y), hsplit d]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by rw [hy i]; exact iInf_le _ (d i))
    (by positivity)

/-- Posterior risk for Eve decomposes linearly over weighted sums of losses. -/
theorem evePostRisk_weightedSumLoss {ι Θ X H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [StandardBorelSpace X] [Nonempty X]
    (w : ι → ℝ) (L : ∀ i, X → D i → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q] (η : H) (d : ∀ i, D i)
    (hInt : ∀ i, Integrable (fun x ↦ L i x (d i)) (dataPosterior p q π η)) :
    evePostRisk (weightedSumLoss w L) p q π η d = ∑ i, w i * evePostRisk (L i) p q π η (d i) := by
  simp only [evePostRisk_def, weightedSumLoss_apply]
  rw [(integral_finset_sum_priv _ fun i _ ↦ (hInt i).const_mul (w i)).2]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _

/-- Posterior risk for Bob decomposes linearly over weighted sums of losses. -/
theorem bobPostRisk_weightedSumLoss {ι Θ X H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [StandardBorelSpace Θ] [Nonempty Θ]
    (w : ι → ℝ) (L : ∀ i, Θ → D i → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q] (η : H) (d : ∀ i, D i)
    (hInt : ∀ i, Integrable (fun θ ↦ L i θ (d i)) (paramPosterior p q π η)) :
    bobPostRisk (weightedSumLoss w L) p q π η d = ∑ i, w i * bobPostRisk (L i) p q π η (d i) := by
  simp only [bobPostRisk_def, weightedSumLoss_apply]
  rw [(integral_finset_sum_priv _ fun i _ ↦ (hInt i).const_mul (w i)).2]
  exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul (w i) _

private lemma bayesRisk_weightedSumLoss_ennreal {ι Ω H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Ω] [MeasurableSpace H] [∀ i, MeasurableSpace (D i)]
    [StandardBorelSpace Ω] [Nonempty Ω] {w : ι → ℝ} {L : ∀ i, Ω → D i → ℝ}
    (κ : Kernel Ω H) [IsFiniteKernel κ] (μ : Measure Ω) [IsFiniteMeasure μ]
    {δ : ∀ i, H → D i} (hw : ∀ i, 0 ≤ w i) (hL_nn : ∀ i ω d, 0 ≤ L i ω d)
    (hL_meas : ∀ i, Measurable (uncurry (L i)))
    (hδ : ∀ i, IsArgminEstimator (fun ω d ↦ ENNReal.ofReal (L i ω d)) κ μ (δ i)) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (weightedSumLoss w L ω d)) κ μ =
      ∑ i, ENNReal.ofReal (w i) * bayesRisk (fun ω d ↦ ENNReal.ofReal (L i ω d)) κ μ := by
  have hmeas_sum : Measurable (uncurry (weightedSumLoss w L)) := Finset.measurable_sum _ fun i _ ↦
    ((hL_meas i).comp (measurable_fst.prodMk
      ((measurable_pi_apply i).comp measurable_snd))).const_mul _
  have harg := isArgminEstimator_weightedSumLoss κ μ hw hL_nn
    (fun i d ↦ (hL_meas i).comp (measurable_id.prodMk measurable_const)) hδ
  have hL' : Measurable (uncurry fun ω d ↦ ENNReal.ofReal (weightedSumLoss w L ω d)) :=
    hmeas_sum.ennreal_ofReal
  rw [← harg.isBayesEstimator hL', avgRisk_deterministic_eq _ κ μ harg.measurable hL']
  have hinner : ∀ ω, ∫⁻ y, ENNReal.ofReal (weightedSumLoss w L ω (fun i ↦ δ i y)) ∂(κ ω) =
      ∑ i, ENNReal.ofReal (w i) * ∫⁻ y, ENNReal.ofReal (L i ω (δ i y)) ∂(κ ω) := fun ω ↦ by
    simp_rw [weightedSumLoss_apply]
    exact lintegral_ofReal_sum_mul (κ ω) w (fun i y ↦ L i ω (δ i y)) hw (fun i y ↦ hL_nn i ω _)
      fun i ↦ (hL_meas i).comp (measurable_const.prodMk (hδ i).measurable)
  have hm : ∀ i, Measurable (fun ω ↦ ∫⁻ y, ENNReal.ofReal (L i ω (δ i y)) ∂(κ ω)) := fun i ↦
    ((hL_meas i).comp (measurable_fst.prodMk
      ((hδ i).measurable.comp measurable_snd))).ennreal_ofReal.lintegral_kernel_prod_right
  have hLi : ∀ i, Measurable (uncurry fun ω d ↦ ENNReal.ofReal (L i ω d)) :=
    fun i ↦ (hL_meas i).ennreal_ofReal
  simp_rw [hinner]; rw [lintegral_finset_sum_priv _ fun i _ ↦ (hm i).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [lintegral_const_mul _ (hm i),
    ← avgRisk_deterministic_eq _ κ μ (hδ i).measurable (hLi i), (hδ i).isBayesEstimator (hLi i)]

/-- Eve's Bayes risk decomposes linearly over weighted sums of losses. -/
theorem eveBayesRiskReal_weightedSumLoss {ι Θ X H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [∀ i, MeasurableSpace (D i)]
    [StandardBorelSpace X] [Nonempty X] {w : ι → ℝ} {L : ∀ i, X → D i → ℝ}
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q] {δ : ∀ i, H → D i}
    (hw : ∀ i, 0 ≤ w i) (hL_nn : ∀ i x d, 0 ≤ L i x d) (hL_meas : ∀ i, Measurable (uncurry (L i)))
    (hδ : ∀ i, IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L i x d)) q (p ∘ₘ π) (δ i))
    (hfin : ∀ i, bayesRisk (fun x d ↦ ENNReal.ofReal (L i x d)) q (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal (weightedSumLoss w L) p q π = ∑ i, w i * eveBayesRiskReal (L i) p q π := by
  rw [eveBayesRiskReal_def, bayesRisk_weightedSumLoss_ennreal q (p ∘ₘ π) hw hL_nn hL_meas hδ,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i), eveBayesRiskReal_def]

/-- Bob's Bayes risk decomposes linearly over weighted sums of losses. -/
theorem bobBayesRiskReal_weightedSumLoss {ι Θ X H : Type*} {D : ι → Type*} [Fintype ι]
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [∀ i, MeasurableSpace (D i)]
    [StandardBorelSpace Θ] [Nonempty Θ] {w : ι → ℝ} {L : ∀ i, Θ → D i → ℝ}
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsFiniteKernel p] [IsFiniteKernel q] {δ : ∀ i, H → D i}
    (hw : ∀ i, 0 ≤ w i) (hL_nn : ∀ i θ d, 0 ≤ L i θ d) (hL_meas : ∀ i, Measurable (uncurry (L i)))
    (hδ : ∀ i, IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L i θ d)) (q ∘ₖ p) π (δ i))
    (hfin : ∀ i, bayesRisk (fun θ d ↦ ENNReal.ofReal (L i θ d)) (q ∘ₖ p) π ≠ ⊤) :
    bobBayesRiskReal (weightedSumLoss w L) p q π = ∑ i, w i * bobBayesRiskReal (L i) p q π := by
  rw [bobBayesRiskReal_def, bayesRisk_weightedSumLoss_ennreal (q ∘ₖ p) π hw hL_nn hL_meas hδ,
    ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin i)]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hw i), bobBayesRiskReal_def]

/-- Counterexample for nonlinear (`min`) aggregation under a uniform prior on `Bool` and null
release: `(true, true)` is not Bayes-optimal for $\min(L_1, L_2)$. -/
theorem not_isArgminEstimator_min_zeroOne :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    IsArgminEstimator (fun x d ↦ ENNReal.ofReal (binaryZeroOneLoss x d))
        (nullRelease Bool) μ (fun _ : Unit ↦ true) ∧
      ¬ IsArgminEstimator (fun x (d : Bool × Bool) ↦
          ENNReal.ofReal (min (binaryZeroOneLoss x d.1) (binaryZeroOneLoss x d.2)))
        (nullRelease Bool) μ (fun _ : Unit ↦ (true, true)) := by
  intro μ
  have hpost := posterior_nullRelease_bool μ; have hcomp := nullRelease_comp_prob μ
  have hμt : μ.real {true} = 1 / 2 := by
    rw [measureReal_def, bernoulliBool_apply_true, ENNReal.toReal_ofReal (by norm_num)]
  refine ⟨⟨Measurable.of_discrete, ae_of_all _ fun u ↦ by
    cases u; rw [hpost]; refine le_antisymm (le_iInf fun d ↦ ?_) (iInf_le _ true)
    rw [ofReal_integral_bool μ (fun x ↦ binaryZeroOneLoss_nonneg x true),
      ofReal_integral_bool μ (fun x ↦ binaryZeroOneLoss_nonneg x d),
      integral_binaryZeroOneLoss_eq μ true, integral_binaryZeroOneLoss_eq μ d, hμt]
    cases d <;> (refine ENNReal.ofReal_le_ofReal ?_; norm_num)⟩, fun harg ↦ ?_⟩
  let L2 := fun x (d : Bool × Bool) ↦ min (binaryZeroOneLoss x d.1) (binaryZeroOneLoss x d.2)
  have hle : ∫⁻ x, ENNReal.ofReal (L2 x (true, true)) ∂μ ≤
      ∫⁻ x, ENNReal.ofReal (L2 x (false, true)) ∂μ := by
    have heq := finite_ae_eq_eval harg.property (a := ()) (by rw [hcomp]; simp)
    rw [hpost] at heq; rw [heq]; exact iInf_le _ (false, true)
  have hRHS : ∫⁻ x, ENNReal.ofReal (L2 x (false, true)) ∂μ = 0 := by
    simp [show ∀ x : Bool, ENNReal.ofReal (L2 x (false, true)) = 0 from fun x ↦ by
      cases x <;> simp [L2, binaryZeroOneLoss_def]]
  have hLHS : ∫⁻ x, ENNReal.ofReal (L2 x (true, true)) ∂μ = ENNReal.ofReal (1 / 2) := by
    simp_rw [L2, min_self]; rw [ofReal_integral_bool μ (fun x ↦ binaryZeroOneLoss_nonneg x true),
      integral_binaryZeroOneLoss_eq μ true, hμt]; norm_num
  rw [hLHS, hRHS] at hle; exact not_lt_of_ge hle (by positivity)

end MultipleAgents

/-! ### 2. Section 3.2: Misaligned Agents (`sections/agents_v5.tex:217-226`) -/

section MisalignedAgents

/-- Worst-case privacy inequality:
for any measurable rule $\tilde{\delta}$ with integrable loss under $(p \circ_m \pi) \otimes_m q$,
$R_E(\pi, q) \le R_E(\pi, q; \tilde{\delta})$. -/
theorem eveBayesRiskReal_le_eveIntegratedRisk {Θ X H D_E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace D_E]
    (L_E : X → D_E → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q] {δ_tilde : H → D_E}
    (hδ : Measurable δ_tilde) (hL_meas : Measurable (uncurry L_E)) (hL_nn : ∀ x d, 0 ≤ L_E x d)
    (hInt : Integrable (fun z : X × H ↦ L_E z.1 (δ_tilde z.2)) ((p ∘ₘ π) ⊗ₘ q)) :
    eveBayesRiskReal L_E p q π ≤ eveIntegratedRisk L_E p q δ_tilde π := by
  have hinner_ae := ((Measure.integrable_compProd_iff hInt.aestronglyMeasurable).mp hInt).1
  have houter : Integrable (fun x ↦ ∫ η, L_E x (δ_tilde η) ∂(q x)) (p ∘ₘ π) :=
    hInt.integral_compProd
  have havg_eq : avgRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q
      (Kernel.deterministic δ_tilde hδ) (p ∘ₘ π) =
      ENNReal.ofReal (eveIntegratedRisk L_E p q δ_tilde π) := by
    rw [avgRisk_deterministic_eq (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) hδ
        (hL_meas.ennreal_ofReal : Measurable (uncurry fun x d ↦ ENNReal.ofReal (L_E x d))),
      eveIntegratedRisk_def, ofReal_integral_eq_lintegral_ofReal houter
        (ae_of_all _ fun x ↦ integral_nonneg fun η ↦ hL_nn x (δ_tilde η))]
    refine lintegral_congr_ae ?_; filter_upwards [hinner_ae] with x hx
    exact (ofReal_integral_eq_lintegral_ofReal hx (ae_of_all _ fun η ↦ hL_nn x _)).symm
  have hnn : 0 ≤ eveIntegratedRisk L_E p q δ_tilde π := by
    rw [eveIntegratedRisk_def]; exact integral_nonneg fun x ↦ integral_nonneg fun η ↦ hL_nn x _
  rw [eveBayesRiskReal_def, ← ENNReal.toReal_ofReal hnn, ← havg_eq]
  exact ENNReal.toReal_mono (havg_eq ▸ ENNReal.ofReal_ne_top)
    (bayesRisk_le_avgRisk _ q (Kernel.deterministic δ_tilde hδ) (p ∘ₘ π))

/-- Any adversary playing a Bayes-optimal rule for a misaligned prior `p_E` or misaligned loss
`L_tilde_E` still incurs at least Alice's aligned privacy risk $R_E(\pi, q)$ under $L_E$. -/
theorem eveBayesRiskReal_le_eveIntegratedRisk_of_misaligned {Θ X H D_E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace D_E]
    [StandardBorelSpace X] [Nonempty X] (L_E L_tilde_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) (p_E : Measure X)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q] [IsFiniteMeasure p_E]
    {δ_tilde : H → D_E}
    (hδ_opt : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_tilde_E x d)) q p_E δ_tilde)
    (hL_meas : Measurable (uncurry L_E)) (hL_nn : ∀ x d, 0 ≤ L_E x d)
    (hInt : Integrable (fun z : X × H ↦ L_E z.1 (δ_tilde z.2)) ((p ∘ₘ π) ⊗ₘ q)) :
    eveBayesRiskReal L_E p q π ≤ eveIntegratedRisk L_E p q δ_tilde π :=
  eveBayesRiskReal_le_eveIntegratedRisk L_E p q π hδ_opt.measurable hL_meas hL_nn hInt

/-- Mechanism ranking-reversal witness:
$R_E(\pi, q_1) < R_E(\pi, q_2)$ under $L_E$, yet
$R_E(\pi, q_2; \tilde{\delta}_2) < R_E(\pi, q_1; \tilde{\delta}_1)$ for $\tilde{L}_E$-optimal rules.
-/
theorem misaligned_agent_ranking_reversal :
    ∃ (π : Measure Bool) (_ : IsProbabilityMeasure π)
      (p : Kernel Bool Bool) (_ : IsMarkovKernel p)
      (q₁ q₂ : Kernel Bool Bool) (_ : IsMarkovKernel q₁) (_ : IsMarkovKernel q₂)
      (L_E L_tilde_E : Bool → Bool → ℝ) (δ_tilde₁ δ_tilde₂ : Bool → Bool),
      IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_tilde_E x d)) q₁ (p ∘ₘ π) δ_tilde₁ ∧
      IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L_tilde_E x d)) q₂ (p ∘ₘ π) δ_tilde₂ ∧
      eveBayesRiskReal L_E p q₁ π < eveBayesRiskReal L_E p q₂ π ∧
      eveIntegratedRisk L_E p q₂ δ_tilde₂ π < eveIntegratedRisk L_E p q₁ δ_tilde₁ π := by
  let π : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let p : Kernel Bool Bool := Kernel.id
  let q₁ : Kernel Bool Bool := coinRandKernel (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
  let q₂ : Kernel Bool Bool := Kernel.boolKernel (Measure.dirac false)
    (bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩)
  let L_E : Bool → Bool → ℝ := binaryZeroOneLoss
  let L_tilde_E : Bool → Bool → ℝ := fun x d ↦ if x = d then 0 else if x then 1 else 10
  let δ_tilde₁ : Bool → Bool := fun _ ↦ false; let δ_tilde₂ : Bool → Bool := id
  have hpπ : p ∘ₘ π = π := by simp [p]
  have hπ_f : π {false} = ENNReal.ofReal (1 / 2) := by rw [bernoulliBool_apply_false]; norm_num
  have hπ_t : π {true} = ENNReal.ofReal (1 / 2) := bernoulliBool_apply_true _
  have hbind : ∀ (q : Kernel Bool Bool) (b : Bool),
      (q ∘ₘ π) {b} = ENNReal.ofReal (1 / 2) * q false {b} +
        ENNReal.ofReal (1 / 2) * q true {b} := fun q b ↦ by
    rw [Measure.bind_apply (measurableSet_singleton b) q.aemeasurable, lintegral_fintype,
      Fintype.sum_bool, hπ_f, hπ_t]; ring
  have hm₁ : q₁ ∘ₘ π = π := bool_measure_ext_singleton (by
    rw [hbind, hπ_f]; simp only [q₁, coinRandKernel_apply, Bool.not_true, Bool.not_false,
      bernoulliBool_apply_false, bernoulliBool_rev_apply_false]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num) (by
    rw [hbind, hπ_t]; simp only [q₁, coinRandKernel_apply, Bool.not_true, Bool.not_false,
      bernoulliBool_apply_true, bernoulliBool_rev_apply_true]
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)
  have hpost₁ : ∀ η : Bool, (q₁†π) η = q₁ η := fun η ↦ (finite_ae_eq_eval
    (finite_posterior_singleton π fun a b ↦ by
      rw [hm₁]; cases a <;> cases b <;> simp only [q₁, coinRandKernel_apply, Bool.not_true,
        Bool.not_false, hπ_f, hπ_t, bernoulliBool_apply_true, bernoulliBool_rev_apply_false])
    (a := η) (by rw [hm₁]; cases η <;> [rw [hπ_f]; rw [hπ_t]] <;> positivity)).symm
  let post₂ : Kernel Bool Bool := Kernel.boolKernel
    (bernoulliMeasure true false ⟨2 / 5, by norm_num, by norm_num⟩) (Measure.dirac true)
  have hm₂_f : (q₂ ∘ₘ π) {false} = ENNReal.ofReal (5 / 6) := by
    rw [hbind]; simp only [q₂, Kernel.boolKernel_apply, ↓reduceIte, Bool.false_eq_true,
      bernoulliBool_apply_false, Measure.dirac_apply_of_mem (Set.mem_singleton false)]
    rw [mul_one, ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have hm₂_t : (q₂ ∘ₘ π) {true} = ENNReal.ofReal (1 / 6) := by
    rw [hbind]; simp only [q₂, Kernel.boolKernel_apply, ↓reduceIte, Bool.false_eq_true,
      Measure.dirac_apply, Set.indicator_of_notMem (by decide : false ∉ ({true} : Set Bool)),
      mul_zero, zero_add, bernoulliBool_apply_true]
    rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hpost₂ : ∀ η : Bool, (q₂†π) η = post₂ η := fun η ↦ (finite_ae_eq_eval
    (finite_posterior_singleton (η := post₂) π fun a b ↦ by
      cases a <;> cases b
      · rw [hm₂_f, hπ_f]; simp only [post₂, q₂, Kernel.boolKernel_apply, Bool.false_eq_true,
          ↓reduceIte, bernoulliBool_apply_false, Measure.dirac_apply_of_mem (Set.mem_singleton _),
          mul_one]; rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · rw [hm₂_f, hπ_t]; simp only [post₂, q₂, Kernel.boolKernel_apply, Bool.false_eq_true,
          ↓reduceIte, bernoulliBool_apply_true, bernoulliBool_apply_false]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · rw [hm₂_t, hπ_f]; simp [post₂, q₂]
      · rw [hm₂_t, hπ_t]; simp only [post₂, q₂, Kernel.boolKernel_apply, ↓reduceIte,
          bernoulliBool_apply_true, Measure.dirac_apply_of_mem (Set.mem_singleton _), mul_one]
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
    (a := η) (by cases η <;> [rw [hm₂_f]; rw [hm₂_t]] <;> positivity)).symm
  have hLt_nn : ∀ x d, 0 ≤ L_tilde_E x d := fun x d ↦ by
    cases x <;> cases d <;> norm_num [L_tilde_E]
  have hLe_meas : Measurable (uncurry L_E) := Measurable.of_discrete
  have mkArg : ∀ {q : Kernel Bool Bool} [IsMarkovKernel q] {L : Bool → Bool → ℝ} {δ : Bool → Bool},
      (∀ x d, 0 ≤ L x d) → (∀ η d, ∫ x, L x (δ η) ∂((q†π) η) ≤ ∫ x, L x d ∂((q†π) η)) →
      IsArgminEstimator (fun x d ↦ ENNReal.ofReal (L x d)) q (p ∘ₘ π) δ :=
    fun {q} _ {L} {δ} hnn hmin ↦ isArgminEstimator_congr_measure hpπ.symm
      ⟨Measurable.of_discrete, ae_of_all _ fun η ↦ le_antisymm (le_iInf fun d ↦ by
        rw [ofReal_integral_bool _ (fun x ↦ hnn x (δ η)), ofReal_integral_bool _ (fun x ↦ hnn x d)]
        exact ENNReal.ofReal_le_ofReal (hmin η d)) (iInf_le _ (δ η))⟩
  have harg_t1 := mkArg (q := q₁) (L := L_tilde_E) (δ := δ_tilde₁) hLt_nn fun η d ↦ by
    rw [hpost₁ η]; cases η <;> cases d <;> simp [q₁, coinRandKernel_apply, δ_tilde₁, L_tilde_E,
      integral_bernoulliMeasure] <;> norm_num
  have harg_t2 := mkArg (q := q₂) (L := L_tilde_E) (δ := δ_tilde₂) hLt_nn fun η d ↦ by
    rw [hpost₂ η]; cases η <;> cases d <;> simp [post₂, δ_tilde₂, L_tilde_E,
      integral_bernoulliMeasure]; norm_num
  have harg_e1 := mkArg (q := q₁) (L := L_E) (δ := id) binaryZeroOneLoss_nonneg fun η d ↦ by
    rw [hpost₁ η]; cases η <;> cases d <;> simp [q₁, coinRandKernel_apply, L_E,
      binaryZeroOneLoss_def, integral_bernoulliMeasure] <;> norm_num
  have harg_e2 := mkArg (q := q₂) (L := L_E) (δ := id) binaryZeroOneLoss_nonneg fun η d ↦ by
    rw [hpost₂ η]; cases η <;> cases d <;> simp [post₂, L_E, binaryZeroOneLoss_def,
      integral_bernoulliMeasure]; norm_num
  have hR1 : eveBayesRiskReal L_E p q₁ π = 1 / 4 := by
    rw [eveBayesRiskReal_def, ← harg_e1.isBayesEstimator hLe_meas.ennreal_ofReal,
      ← eveIntegratedRisk_eq_toReal_avgRisk L_E p q₁ π harg_e1.measurable hLe_meas
        binaryZeroOneLoss_nonneg binaryZeroOneLoss_le_one, eveIntegratedRisk_def, hpπ]
    simp [π, q₁, coinRandKernel_apply, L_E, binaryZeroOneLoss_def, integral_bernoulliMeasure]
  have hR2 : eveBayesRiskReal L_E p q₂ π = 1 / 3 := by
    rw [eveBayesRiskReal_def, ← harg_e2.isBayesEstimator hLe_meas.ennreal_ofReal,
      ← eveIntegratedRisk_eq_toReal_avgRisk L_E p q₂ π harg_e2.measurable hLe_meas
        binaryZeroOneLoss_nonneg binaryZeroOneLoss_le_one, eveIntegratedRisk_def, hpπ]
    simp [π, q₂, L_E, binaryZeroOneLoss_def, integral_bernoulliMeasure]; norm_num
  have hInt1 : eveIntegratedRisk L_E p q₁ δ_tilde₁ π = 1 / 2 := by
    rw [eveIntegratedRisk_def, hpπ]; simp [π, q₁, coinRandKernel_apply, δ_tilde₁, L_E,
      binaryZeroOneLoss_def, integral_bernoulliMeasure]
  have hInt2 : eveIntegratedRisk L_E p q₂ δ_tilde₂ π = 1 / 3 := by
    rw [eveIntegratedRisk_def, hpπ]; simp [π, q₂, δ_tilde₂, L_E, binaryZeroOneLoss_def,
      integral_bernoulliMeasure]; norm_num
  exact ⟨π, inferInstance, p, inferInstance, q₁, q₂, inferInstance, inferInstance, L_E, L_tilde_E,
    δ_tilde₁, δ_tilde₂, harg_t1, harg_t2, by rw [hR1, hR2]; norm_num,
    by rw [hInt1, hInt2]; norm_num⟩

end MisalignedAgents

/-! ### 3. Section 3.3: Privacy–Utility Trade-off Geometry and Bob-Invariance -/

section RiskUtilityMap

variable {Θ X H H' D_B D_E : Type*}
  [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace H']
  [MeasurableSpace D_B] [MeasurableSpace D_E]

/-- R–U map coordinates $(U, R) = (-R_B(\pi, q), -R_E(\pi, q))$. -/
def ruPoint (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) : ℝ × ℝ :=
  (-bobBayesRiskReal L_B p q π, -eveBayesRiskReal L_E p q π)
lemma ruPoint_def (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) :
    ruPoint L_B L_E p q π = (-bobBayesRiskReal L_B p q π, -eveBayesRiskReal L_E p q π) := by rfl
@[simp] lemma ruPoint_fst (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) :
    (ruPoint L_B L_E p q π).1 = -bobBayesRiskReal L_B p q π := by rfl
@[simp] lemma ruPoint_snd (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) :
    (ruPoint L_B L_E p q π).2 = -eveBayesRiskReal L_E p q π := by rfl

/-- Alice's Bayes risk in R–U coordinates: $R_A = -(U - \lambda R)$. -/
theorem aliceBayesRiskReal_eq_ruPoint (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) (lam : ℝ) (π : Measure Θ) :
    aliceBayesRiskReal L_B L_E p q lam π =
      -((ruPoint L_B L_E p q π).1 - lam * (ruPoint L_B L_E p q π).2) := by
  rw [aliceBayesRiskReal_def, ruPoint_fst, ruPoint_snd]; ring

/-- Indifference lines of $R_A$ in the $(U, R)$ plane have slope $1 / \lambda$. -/
theorem ruPoint_indifference_slope (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q₁ : Kernel X H) (q₂ : Kernel X H') (lam : ℝ) (π : Measure Θ)
    (hlam : lam ≠ 0)
    (heq : aliceBayesRiskReal L_B L_E p q₁ lam π = aliceBayesRiskReal L_B L_E p q₂ lam π) :
    (ruPoint L_B L_E p q₂ π).2 - (ruPoint L_B L_E p q₁ π).2 =
      (1 / lam) * ((ruPoint L_B L_E p q₂ π).1 - (ruPoint L_B L_E p q₁ π).1) := by
  rw [aliceBayesRiskReal_eq_ruPoint, aliceBayesRiskReal_eq_ruPoint] at heq
  field_simp [hlam]; linarith

/-- Under `calibrationLambda`, full and null releases share an indifference line of slope
$1 / \lambda$. -/
theorem ruPoint_calibration_indifference (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (π : Measure Θ)
    (hneE : eveBayesRiskReal L_E p (nullRelease X) π -
      eveBayesRiskReal L_E p (fullRelease X) π ≠ 0)
    (hneB : bobBayesRiskReal L_B p (nullRelease X) π -
      bobBayesRiskReal L_B p (fullRelease X) π ≠ 0) :
    (ruPoint L_B L_E p (nullRelease X) π).2 - (ruPoint L_B L_E p (fullRelease X) π).2 =
      (1 / calibrationLambda L_B L_E p π) *
        ((ruPoint L_B L_E p (nullRelease X) π).1 - (ruPoint L_B L_E p (fullRelease X) π).1) :=
  ruPoint_indifference_slope L_B L_E p (fullRelease X) (nullRelease X)
    (calibrationLambda L_B L_E p π) π (by rw [calibrationLambda_def]; exact div_ne_zero hneB hneE)
    (aliceRisk_full_eq_null_of_calibrationLambda L_B L_E p π hneE)

/-- Full disclosure minimizes Bob's Bayes risk among all Markov mechanisms. -/
theorem bobBayesRiskReal_full_le_of_markov (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (h_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤) :
    bobBayesRiskReal L_B p (fullRelease X) π ≤ bobBayesRiskReal L_B p q π := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def, fullRelease_def, Kernel.id_comp]
  exact ENNReal.toReal_mono h_ne_top (bayesRisk_le_bayesRisk_comp _ p π q)

/-- Null disclosure maximizes Eve's privacy risk among all Markov mechanisms. -/
theorem eveBayesRiskReal_le_null_of_markov (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (h_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (nullRelease X) (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal L_E p q π ≤ eveBayesRiskReal L_E p (nullRelease X) π := by
  rw [eveBayesRiskReal_def, eveBayesRiskReal_def, nullRelease_def]; rw [nullRelease_def] at h_ne_top
  exact ENNReal.toReal_mono h_ne_top
    ((isBlackwellSufficient_const_right q (Measure.dirac ())).bayesRisk_le _ (p ∘ₘ π))

/-- Null disclosure maximizes Bob's inference risk among all Markov mechanisms. -/
theorem bobBayesRiskReal_le_null_of_markov (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    [IsMarkovKernel p] (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (h_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (nullRelease X ∘ₖ p) π ≠ ⊤) :
    bobBayesRiskReal L_B p q π ≤ bobBayesRiskReal L_B p (nullRelease X) π := by
  rw [bobBayesRiskReal_def, bobBayesRiskReal_def]
  have hB : IsBlackwellSufficient (q ∘ₖ p) (nullRelease X ∘ₖ p) := by
    rw [show nullRelease X ∘ₖ p = Kernel.const Θ (Measure.dirac ()) by
      rw [nullRelease_def]; ext θ s hs; simp]
    exact isBlackwellSufficient_const_right (q ∘ₖ p) (Measure.dirac ())
  exact ENNReal.toReal_mono h_ne_top (hB.bayesRisk_le _ π)

/-- Universal corner bound: $R_B^{\mathrm{full}} - \lambda R_E^\dagger \le R_A(\pi, q)$. -/
theorem corner_lower_bound (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hB_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (nullRelease X) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (fullRelease X) π - lam * eveBayesRiskReal L_E p (nullRelease X) π ≤
      aliceBayesRiskReal L_B L_E p q lam π := by
  rw [aliceBayesRiskReal_def]
  linarith [bobBayesRiskReal_full_le_of_markov L_B p q π hB_ne_top,
    mul_le_mul_of_nonneg_left (eveBayesRiskReal_le_null_of_markov L_E p q π hE_ne_top) hlam]

/-- Characterization of attaining the universal corner. -/
theorem corner_lower_bound_eq_iff (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ) {lam : ℝ} (hlam : 0 < lam)
    (hB_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (nullRelease X) (p ∘ₘ π) ≠ ⊤) :
    bobBayesRiskReal L_B p (fullRelease X) π - lam * eveBayesRiskReal L_E p (nullRelease X) π =
        aliceBayesRiskReal L_B L_E p q lam π ↔
      bobBayesRiskReal L_B p q π = bobBayesRiskReal L_B p (fullRelease X) π ∧
        eveBayesRiskReal L_E p q π = eveBayesRiskReal L_E p (nullRelease X) π := by
  rw [aliceBayesRiskReal_def]
  have hB := bobBayesRiskReal_full_le_of_markov L_B p q π hB_ne_top
  have hE := eveBayesRiskReal_le_null_of_markov L_E p q π hE_ne_top
  refine ⟨fun heq ↦ ⟨by linarith [mul_nonneg hlam.le (sub_nonneg.mpr hE)], ?_⟩,
    fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  linarith [(mul_eq_zero.mp (by linarith [mul_nonneg hlam.le (sub_nonneg.mpr hE)] :
    lam * (eveBayesRiskReal L_E p (nullRelease X) π -
      eveBayesRiskReal L_E p q π) = 0)).resolve_left hlam.ne']

private lemma calibrated_corner_val (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ)
    (hne : eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p (fullRelease X) π ≠ 0)
    (hE_full : eveBayesRiskReal L_E p (fullRelease X) π = 0) :
    bobBayesRiskReal L_B p (fullRelease X) π -
      calibrationLambda L_B L_E p π * eveBayesRiskReal L_E p (nullRelease X) π =
      2 * bobBayesRiskReal L_B p (fullRelease X) π - bobBayesRiskReal L_B p (nullRelease X) π := by
  rw [calibrationLambda_def, hE_full, sub_zero]
  field_simp [show eveBayesRiskReal L_E p (nullRelease X) π ≠ 0 by simpa [hE_full] using hne]; ring

/-- Calibrated corner bound: $2 R_B^{\mathrm{full}} - R_B^\dagger \le R_A(\pi, q)$. -/
theorem corner_lower_bound_calibrated (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (hne : eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p (fullRelease X) π ≠ 0)
    (hE_full : eveBayesRiskReal L_E p (fullRelease X) π = 0)
    (hlam_nn : 0 ≤ calibrationLambda L_B L_E p π)
    (hB_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (nullRelease X) (p ∘ₘ π) ≠ ⊤) :
    2 * bobBayesRiskReal L_B p (fullRelease X) π - bobBayesRiskReal L_B p (nullRelease X) π ≤
      aliceBayesRiskReal L_B L_E p q (calibrationLambda L_B L_E p π) π := by
  rw [← calibrated_corner_val L_B L_E p π hne hE_full]
  exact corner_lower_bound L_B L_E p q π hlam_nn hB_ne_top hE_ne_top

/-- Equality characterization for the calibrated corner bound when `0 < calibrationLambda`. -/
theorem corner_lower_bound_calibrated_eq_iff (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ)
    (hne : eveBayesRiskReal L_E p (nullRelease X) π - eveBayesRiskReal L_E p (fullRelease X) π ≠ 0)
    (hE_full : eveBayesRiskReal L_E p (fullRelease X) π = 0)
    (hlam_pos : 0 < calibrationLambda L_B L_E p π)
    (hB_ne_top : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) (nullRelease X) (p ∘ₘ π) ≠ ⊤) :
    2 * bobBayesRiskReal L_B p (fullRelease X) π - bobBayesRiskReal L_B p (nullRelease X) π =
        aliceBayesRiskReal L_B L_E p q (calibrationLambda L_B L_E p π) π ↔
      bobBayesRiskReal L_B p q π = bobBayesRiskReal L_B p (fullRelease X) π ∧
        eveBayesRiskReal L_E p q π = eveBayesRiskReal L_E p (nullRelease X) π := by
  rw [← calibrated_corner_val L_B L_E p π hne hE_full]
  exact corner_lower_bound_eq_iff L_B L_E p q π hlam_pos hB_ne_top hE_ne_top

/-- **Bob-invariance**: $R_B(\pi, q) = R_B(\pi, q^{\mathrm{full}})$. -/
def IsBobInvariant (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) : Prop :=
  bobBayesRiskReal L_B p q π = bobBayesRiskReal L_B p (fullRelease X) π
lemma isBobInvariant_def (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H) (π : Measure Θ) :
    IsBobInvariant L_B p q π =
      (bobBayesRiskReal L_B p q π = bobBayesRiskReal L_B p (fullRelease X) π) := by rfl
@[simp] lemma isBobInvariant_iff (L_B : Θ → D_B → ℝ) (p : Kernel Θ X) (q : Kernel X H)
    (π : Measure Θ) :
    IsBobInvariant L_B p q π ↔
      bobBayesRiskReal L_B p q π = bobBayesRiskReal L_B p (fullRelease X) π := Iff.rfl

/-- Bob-invariance corresponds to a vertical displacement from full release on the R–U map. -/
theorem isBobInvariant_ruPoint_fst (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (q : Kernel X H) (π : Measure Θ) (hinv : IsBobInvariant L_B p q π) :
    (ruPoint L_B L_E p q π).1 = (ruPoint L_B L_E p (fullRelease X) π).1 := by
  rw [ruPoint_fst, ruPoint_fst, (isBobInvariant_iff L_B p q π).mp hinv]

/-- Decision preservation implies Bob-invariance. -/
theorem isBobInvariant_of_ae_eq_optimal_decision (L_B : Θ → D_B → ℝ) (p : Kernel Θ X)
    [IsFiniteKernel p] (q : Kernel X H) [IsMarkovKernel q] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ] {δ_full : X → D_B} {δ_B : H → D_B}
    (hB_meas : Measurable (uncurry L_B)) (hδ_B : Measurable δ_B)
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    (hae : (fun z : X × H ↦ δ_B z.2) =ᵐ[(p ∘ₘ π) ⊗ₘ q] (fun z : X × H ↦ δ_full z.1)) :
    IsBobInvariant L_B p q π := by
  obtain ⟨s, hs_sub, hs_meas, hs_zero⟩ :=
    exists_measurable_superset_of_null (Measure.ae_ae_of_ae_compProd hae)
  have hae_θ : ∀ᵐ θ ∂π, ∀ᵐ x ∂(p θ), ∀ᵐ η ∂(q x), δ_B η = δ_full x :=
    ((lintegral_eq_zero_iff (p.measurable_coe hs_meas)).mp
      (by rwa [← Measure.bind_apply hs_meas p.aemeasurable])).mono fun _ hθ ↦
        measure_mono_null hs_sub hθ
  have havg_eq : avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p)
      (Kernel.deterministic δ_B hδ_B) π =
      avgRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p
        (Kernel.deterministic δ_full hδ_full.measurable) π := by
    have hL' : Measurable (uncurry fun θ d ↦ ENNReal.ofReal (L_B θ d)) := hB_meas.ennreal_ofReal
    rw [avgRisk_deterministic_eq _ (q ∘ₖ p) π hδ_B hL',
      avgRisk_deterministic_eq _ p π hδ_full.measurable hL']
    refine lintegral_congr_ae ?_; filter_upwards [hae_θ] with θ hθ
    rw [Kernel.lintegral_comp q p θ (g := fun y ↦ ENNReal.ofReal (L_B θ (δ_B y)))
      ((hB_meas.comp (measurable_const.prodMk hδ_B)).ennreal_ofReal)]
    refine lintegral_congr_ae ?_; filter_upwards [hθ] with x hx
    exact (lintegral_congr_ae (hx.mono fun _ h ↦
      congrArg (fun d ↦ ENNReal.ofReal (L_B θ d)) h)).trans (by simp)
  have hB_le₁ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≤
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π := by
    rw [← hδ_full.isBayesEstimator hB_meas.ennreal_ofReal, ← havg_eq]
    exact bayesRisk_le_avgRisk _ (q ∘ₖ p) (Kernel.deterministic δ_B hδ_B) π
  rw [isBobInvariant_iff, bobBayesRiskReal_def, bobBayesRiskReal_def, fullRelease_def,
    Kernel.id_comp]
  exact congrArg ENNReal.toReal (le_antisymm hB_le₁ (bayesRisk_le_bayesRisk_comp _ p π q))

/-- Releasing Bob's optimal full-data decision $\eta = \delta_B(x, q^{\mathrm{full}})$ is
Bob-invariant and weakly dominates full release. -/
theorem isBobInvariant_optimalDecisionRelease (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ] {δ_full : X → D_B}
    (hB_meas : Measurable (uncurry L_B))
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    {lam : ℝ} (hlam : 0 ≤ lam)
    (hE_ne_top : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d))
      (Kernel.deterministic δ_full hδ_full.measurable) (p ∘ₘ π) ≠ ⊤) :
    IsBobInvariant L_B p (Kernel.deterministic δ_full hδ_full.measurable) π ∧
      aliceBayesRiskReal L_B L_E p (Kernel.deterministic δ_full hδ_full.measurable) lam π ≤
        aliceBayesRiskReal L_B L_E p (fullRelease X) lam π :=
  optimalDecisionRelease_weak_dominance L_B L_E p π hB_meas hδ_full hlam hE_ne_top

/-- Corner attainment (`sections/agents_v5.tex:282-283`): whenever releasing Bob's optimal
full-data decision leaves Eve at her null-release risk $R_E^\dagger$ (with
$R_E^{\mathrm{full}} = 0$ and calibrated $\lambda$), it attains the universal corner
$2 R_B^{\mathrm{full}} - R_B^\dagger$. -/
theorem optimalDecisionRelease_attains_corner (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    [StandardBorelSpace Θ] [Nonempty Θ] {δ_full : X → D_B}
    (hB_meas : Measurable (uncurry L_B))
    (hδ_full : IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (L_B θ d)) p π δ_full)
    (hne : eveBayesRiskReal L_E p (nullRelease X) π -
      eveBayesRiskReal L_E p (fullRelease X) π ≠ 0)
    (hE_full : eveBayesRiskReal L_E p (fullRelease X) π = 0)
    (hE_null : eveBayesRiskReal L_E p (Kernel.deterministic δ_full hδ_full.measurable) π =
      eveBayesRiskReal L_E p (nullRelease X) π) :
    aliceBayesRiskReal L_B L_E p (Kernel.deterministic δ_full hδ_full.measurable)
        (calibrationLambda L_B L_E p π) π =
      2 * bobBayesRiskReal L_B p (fullRelease X) π - bobBayesRiskReal L_B p (nullRelease X) π := by
  have hB_eq : bobBayesRiskReal L_B p (Kernel.deterministic δ_full hδ_full.measurable) π =
      bobBayesRiskReal L_B p (fullRelease X) π := by
    rw [bobBayesRiskReal_def, bobBayesRiskReal_def, fullRelease_def, Kernel.id_comp]
    refine congrArg ENNReal.toReal (le_antisymm ?_ (by
      rw [Kernel.deterministic_comp_eq_map hδ_full.measurable]
      exact bayesRisk_le_bayesRisk_map _ p π hδ_full.measurable))
    rw [← hδ_full.isBayesEstimator hB_meas.ennreal_ofReal]
    refine (bayesRisk_le_avgRisk _ _ (Kernel.deterministic id measurable_id) π).trans_eq ?_
    simp only [avgRisk, ← Kernel.comp_assoc,
      Kernel.deterministic_comp_deterministic hδ_full.measurable measurable_id]; rfl
  rw [aliceBayesRiskReal_def, hB_eq, hE_null]; exact calibrated_corner_val L_B L_E p π hne hE_full

end RiskUtilityMap

/-! ### 4. Section 4: Coin-Toss Model Tie-Ins -/

section CoinTossTieIns

/-- For $\omega < 1/2$, Bob's randomised-response decision rule follows $\eta$. -/
theorem coinRandBobRule_eq_id_of_lt_half {ω : ℝ} (hω : ω < 1 / 2) (η : Bool) :
    coinRandBobRule ω η = η := by
  rw [coinRandBobRule_apply]; have hω' : ω < 2⁻¹ := by linarith
  cases η <;> [simp [not_le.mpr hω']; simp [hω']]

/-- On $\omega \in [0, 1/2]$, $\delta_B(\eta) = \eta$ is Bayes-optimal for Bob. -/
theorem isArgminEstimator_coinRandBob_id_of_le_half {ω : ℝ} (hω0 : 0 ≤ ω) (hω1 : ω ≤ 1 / 2) :
    IsArgminEstimator (fun θ d ↦ ENNReal.ofReal (coinBobLoss θ d))
      (coinRandKernel hω0 (by linarith) ∘ₖ coinLikelihood) coinPrior id := by
  refine ⟨Measurable.of_discrete, ae_of_all _ fun η ↦ le_antisymm (le_iInf fun d ↦ ?_)
    (iInf_le _ (id η))⟩
  have hle : bobPostRisk coinBobLoss coinLikelihood (coinRandKernel hω0 (by linarith))
      coinPrior η η ≤
      bobPostRisk coinBobLoss coinLikelihood (coinRandKernel hω0 (by linarith)) coinPrior η d := by
    cases η <;> cases d <;> try exact le_rfl
    · rw [bobPostRisk_coinRand_false, bobPostRisk_coinRand_false]; simp only [Bool.false_eq_true,
        ↓reduceIte]; rw [div_le_div_iff_of_pos_right (by linarith : 0 < 3 - 2 * ω)]; linarith
    · rw [bobPostRisk_coinRand_true, bobPostRisk_coinRand_true]; simp only [Bool.false_eq_true,
        ↓reduceIte]; rw [div_le_div_iff_of_pos_right (by linarith : 0 < 1 + 2 * ω)]; linarith
  rw [bobPostRisk_def] at hle; dsimp only at hle; rw [paramPosterior_apply] at hle
  rw [id_eq, ofReal_integral_bool _ (fun θ ↦ coinBobLoss_nonneg θ η),
    ofReal_integral_bool _ (fun θ ↦ coinBobLoss_nonneg θ d)]
  exact ENNReal.ofReal_le_ofReal hle

/-- For $\omega \le 1/2$, Eve's randomised-response rule equals the analytical formula. -/
theorem coinRandEveRule_eq_of_le_half {ω : ℝ} (hω : ω ≤ 1 / 2) (η : Bool) :
    coinRandEveRule ω η = decide (¬(η = false ∧ ω < 3 / 13)) := by
  rw [coinRandEveRule_apply]; have h10 : ω ≤ 10 / 13 := by linarith
  cases η <;> simp [not_lt, h10]

private lemma coinOpt_marginal_apply (ij : Bool × Bool) :
    (coinOptMechanism ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {ij} =
      if ij = (false, true) then ENNReal.ofReal (33 / 40)
      else if ij = (true, true) then ENNReal.ofReal (7 / 40) else 0 := by
  rw [Measure.bind_apply (measurableSet_singleton ij) coinOptMechanism.aemeasurable,
    lintegral_fintype, Fintype.sum_bool, coinMarginal_singleton_false, coinMarginal_singleton_true,
    coinOptMechanism_def, coinDirectMechanism_singleton_false isFeasibleCoinLP_coinOptLPTable ij,
    coinDirectMechanism_singleton_true isFeasibleCoinLP_coinOptLPTable ij]
  rcases ij with ⟨i, j⟩; cases j
  · cases i <;> simp
  · cases i
    · simp only [coinOptLPTable_ft_f, coinOptLPTable_ft_t, ↓reduceIte]
      rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · simp only [coinOptLPTable_tt_f, coinOptLPTable_tt_t, Prod.mk.injEq, Bool.true_eq_false,
        and_true, ↓reduceIte, mul_zero, ENNReal.ofReal_zero, zero_mul, add_zero]
      rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
private def coinOptDataPost : Kernel (Bool × Bool) Bool :=
  ⟨fun ij ↦ if ij = (false, true)
    then bernoulliMeasure true false ⟨1 / 11, by norm_num, by norm_num⟩ else Measure.dirac true,
    Measurable.of_discrete⟩
private instance : IsMarkovKernel coinOptDataPost := ⟨fun ij ↦ by
  change IsProbabilityMeasure (if ij = (false, true) then _ else _); split_ifs <;> infer_instance⟩
private lemma dataPosterior_coinOptMechanism_eq (ij : Bool × Bool)
    (hij : ij = (false, true) ∨ ij = (true, true)) :
    dataPosterior coinLikelihood coinOptMechanism coinPrior ij = coinOptDataPost ij := by
  have hae : coinOptDataPost =ᵐ[coinOptMechanism ∘ₘ (coinLikelihood ∘ₘ coinPrior)]
      coinOptMechanism†(coinLikelihood ∘ₘ coinPrior) := by
    refine finite_posterior_singleton (coinLikelihood ∘ₘ coinPrior) fun ab k ↦ ?_
    rw [coinOpt_marginal_apply ab, coinOptMechanism_def]; rcases ab with ⟨a, b⟩; cases b
    · cases k
      · cases a <;> simp [coinDirectMechanism_singleton_false isFeasibleCoinLP_coinOptLPTable]
      · cases a <;> simp [coinDirectMechanism_singleton_true isFeasibleCoinLP_coinOptLPTable]
    · cases a <;> cases k
      · simp only [coinOptDataPost, Kernel.coe_mk, ↓reduceIte, bernoulliBool_apply_false,
          coinMarginal_singleton_false, coinOptLPTable_ft_f,
          coinDirectMechanism_singleton_false isFeasibleCoinLP_coinOptLPTable]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · simp only [coinOptDataPost, Kernel.coe_mk, ↓reduceIte, bernoulliBool_apply_true,
          coinMarginal_singleton_true, coinOptLPTable_ft_t,
          coinDirectMechanism_singleton_true isFeasibleCoinLP_coinOptLPTable]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      · simp [coinOptDataPost, coinDirectMechanism_singleton_false isFeasibleCoinLP_coinOptLPTable]
      · simp only [coinOptDataPost, Kernel.coe_mk, Prod.mk.injEq, Bool.true_eq_false, and_true,
          ↓reduceIte, Measure.dirac_apply_of_mem (Set.mem_singleton true), mul_one,
          coinMarginal_singleton_true, coinOptLPTable_tt_t,
          coinDirectMechanism_singleton_true isFeasibleCoinLP_coinOptLPTable]
        rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hpos : (coinOptMechanism ∘ₘ (coinLikelihood ∘ₘ coinPrior)) {ij} ≠ 0 := by
    rw [coinOpt_marginal_apply ij]; rcases hij with rfl | rfl <;> simp
  rw [dataPosterior_apply]; exact (finite_ae_eq_eval hae (a := ij) hpos).symm

/-- Conditional on $\eta = (0, 1)$, Eve's posterior probability of $X = 0$ is $10 / 11$. -/
theorem dataPosterior_coinOptMechanism_ft_real_false :
    (dataPosterior coinLikelihood coinOptMechanism coinPrior (false, true)).real {false} =
      10 / 11 := by
  rw [dataPosterior_coinOptMechanism_eq _ (Or.inl rfl)]
  change (bernoulliMeasure true false ⟨1 / 11, by norm_num, by norm_num⟩).real {false} = 10 / 11
  rw [measureReal_def, bernoulliBool_apply_false, ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Conditional on $\eta = (0, 1)$, Eve is indifferent between both actions, each with risk
$10 / 11$. -/
theorem evePostRisk_coinOptMechanism_ft_indifferent :
    evePostRisk coinEveLoss coinLikelihood coinOptMechanism coinPrior (false, true) false =
        10 / 11 ∧
      evePostRisk coinEveLoss coinLikelihood coinOptMechanism coinPrior (false, true) true =
        10 / 11 := by
  have hpost : dataPosterior coinLikelihood coinOptMechanism coinPrior (false, true) =
      bernoulliMeasure true false ⟨1 / 11, by norm_num, by norm_num⟩ :=
    dataPosterior_coinOptMechanism_eq (false, true) (Or.inl rfl)
  constructor <;>
    (rw [evePostRisk_def]; dsimp only; rw [hpost, integral_bernoulliMeasure]
     simp [coinEveLoss_apply, smul_eq_mul]; norm_num)

/-- Conditional on $\eta = (1/2, 1)$, Eve's data posterior is $\delta_1$. -/
theorem dataPosterior_coinOptMechanism_tt :
    dataPosterior coinLikelihood coinOptMechanism coinPrior (true, true) = Measure.dirac true :=
  dataPosterior_coinOptMechanism_eq _ (Or.inr rfl)

private lemma coinLikelihood_posterior (x : Bool) :
    (coinLikelihood†coinPrior) x = if x then Measure.dirac true
      else bernoulliMeasure true false ⟨1 / 3, by norm_num, by norm_num⟩ := by
  rw [← posterior_congr_kernel coinPrior
    (show fullRelease Bool ∘ₖ coinLikelihood = coinLikelihood by
      rw [fullRelease_def, Kernel.id_comp]) x, ← paramPosterior_apply]
  cases x <;> [exact paramPosterior_coin_full_false; exact paramPosterior_coin_full_true]

/-- Conditional on $\eta = (0, 1)$, Bob's posterior probability of $\theta = 0$ is $20 / 33$. -/
theorem paramPosterior_coinOptMechanism_ft_real_false :
    (paramPosterior coinLikelihood coinOptMechanism coinPrior (false, true)).real {false} =
      20 / 33 := by
  rw [finite_ae_eq_eval (paramPosterior_ae_eq_comp coinLikelihood coinOptMechanism coinPrior)
      (a := (false, true)) (by rw [coinOpt_marginal_apply]; simp),
    Kernel.comp_apply, dataPosterior_coinOptMechanism_eq (false, true) (Or.inl rfl),
    measureReal_def, Measure.bind_apply (measurableSet_singleton false)
      (coinLikelihood†coinPrior).aemeasurable, lintegral_fintype, Fintype.sum_bool,
    coinLikelihood_posterior false, coinLikelihood_posterior true]
  simp only [coinOptDataPost, Kernel.coe_mk, ↓reduceIte, Bool.false_eq_true,
    bernoulliBool_apply_false, bernoulliBool_apply_true, Measure.dirac_apply,
    Set.indicator_of_notMem (by decide : true ∉ ({false} : Set Bool)), zero_mul, zero_add]
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.toReal_ofReal (by norm_num)]; norm_num

/-- Conditional on $\eta = (1/2, 1)$, Bob's parameter posterior is $\delta_{1/2}$. -/
theorem paramPosterior_coinOptMechanism_tt :
    paramPosterior coinLikelihood coinOptMechanism coinPrior (true, true) = Measure.dirac true := by
  rw [finite_ae_eq_eval (paramPosterior_ae_eq_comp coinLikelihood coinOptMechanism coinPrior)
      (a := (true, true)) (by rw [coinOpt_marginal_apply]; simp),
    Kernel.comp_apply, dataPosterior_coinOptMechanism_tt, Measure.dirac_bind (Kernel.measurable _),
    coinLikelihood_posterior true]; simp only [↓reduceIte]

/-- Under $\lambda = 1/3$, the coin-toss calibrated corner risk is $2(1/4) - 1/2 = 0$. -/
theorem coin_corner_risk_eq_zero :
    2 * bobBayesRiskReal coinBobLoss coinLikelihood (fullRelease Bool) coinPrior -
      bobBayesRiskReal coinBobLoss coinLikelihood (nullRelease Bool) coinPrior = 0 := by
  rw [bobBayesRiskReal_coin_full, bobBayesRiskReal_coin_null]; norm_num

/-- The coin-toss calibrated corner $R_A^\star = 0$ is strictly unreachable: the global LP minimum
at $\lambda = 1/3$ is $3 / 40 > 0$. -/
theorem coin_corner_strictly_unreachable :
    0 < coinLPMinRisk (1 / 3) ∧
      ∀ {H : Type*} [MeasurableSpace H] (q : Kernel Bool H) [IsMarkovKernel q],
        0 < aliceBayesRiskReal coinBobLoss coinEveLoss coinLikelihood q (1 / 3) coinPrior := by
  have hpos : 0 < coinLPMinRisk (1 / 3) := by rw [coinLPMinRisk_apply]; norm_num
  exact ⟨hpos, fun q _ ↦ lt_of_lt_of_le hpos (coinLPMinRisk_le_aliceBayesRiskReal q (1 / 3))⟩

end CoinTossTieIns

/-! ### 5. Section 3.4: Differential Privacy and Statistical Disclosure Control -/

section DPAndSDC

/-- Exact `ENNReal` characterization of `InformationTheory.IsDifferentiallyPrivate`. -/
theorem isDifferentiallyPrivate_iff_ennreal {n : ℕ} {Z H : Type*}
    [MeasurableSpace (Fin n → Z)] [MeasurableSpace H]
    (q : Kernel (Fin n → Z) H) [IsFiniteKernel q] (eps : ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    (∀ ⦃S S' : Fin n → Z⦄, InformationTheory.AdjacentDatasets S S' →
        ∀ ⦃A : Set H⦄, MeasurableSet A →
          q S A ≤ ENNReal.ofReal (Real.exp eps) * q S' A + ENNReal.ofReal delta) ↔
      InformationTheory.IsDifferentiallyPrivate (fun S ↦ q S) eps delta := by
  rw [InformationTheory.isDifferentiallyPrivate_iff]
  have hreal_iff : ∀ (S S' : Fin n → Z) (A : Set H),
      q S A ≤ ENNReal.ofReal (Real.exp eps) * q S' A + ENNReal.ofReal delta ↔
        (q S).real A ≤ Real.exp eps * (q S').real A + delta := fun S S' A ↦ by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (q S) A),
      ← ENNReal.ofReal_toReal (measure_ne_top (q S') A),
      ← ENNReal.ofReal_mul (Real.exp_nonneg eps), ← ENNReal.ofReal_add (by positivity) hdelta]
    exact ENNReal.ofReal_le_ofReal_iff (by positivity)
  refine ⟨fun h S S' hadj ↦ ?_, fun h S S' hadj A hA ↦ (hreal_iff S S' A).mpr
    ((InformationTheory.isApproxIndistinguishable_iff_forall eps delta (q S) (q S')).mp
      (h S S' hadj) A hA).le_exp_mul_add_left⟩
  rw [InformationTheory.isApproxIndistinguishable_iff_forall]
  intro A hA; rw [InformationTheory.approxIndistinguishableReal_iff]
  exact ⟨(hreal_iff S S' A).mp (h hadj hA), (hreal_iff S' S A).mp (h hadj.symm hA)⟩

/-- Equivalence of `SatisfiesEpsilonDP` and `InformationTheory.IsDifferentiallyPrivate _ eps 0`. -/
theorem satisfiesEpsilonDP_iff_isDifferentiallyPrivate {n : ℕ} {Z H : Type*}
    [MeasurableSpace (Fin n → Z)] [MeasurableSpace H]
    (q : Kernel (Fin n → Z) H) [IsFiniteKernel q] (eps : ℝ) :
    SatisfiesEpsilonDP InformationTheory.AdjacentDatasets q eps ↔
      InformationTheory.IsDifferentiallyPrivate (fun S ↦ q S) eps 0 := by
  rw [satisfiesEpsilonDP_iff, ← isDifferentiallyPrivate_iff_ennreal q eps le_rfl]; simp

/-- Equivalence of `SatisfiesApproxDP` and `InformationTheory.IsDifferentiallyPrivate` for
`delta ≥ 0`. -/
theorem satisfiesApproxDP_iff_isDifferentiallyPrivate {n : ℕ} {Z H : Type*}
    [MeasurableSpace (Fin n → Z)] [MeasurableSpace H]
    (q : Kernel (Fin n → Z) H) [IsFiniteKernel q] (eps : ℝ) {delta : ℝ} (hdelta : 0 ≤ delta) :
    SatisfiesApproxDP InformationTheory.AdjacentDatasets q eps delta ↔
      InformationTheory.IsDifferentiallyPrivate (fun S ↦ q S) eps delta := by
  rw [satisfiesApproxDP_iff, isDifferentiallyPrivate_iff_ennreal q eps hdelta]

/-- Two-point uniform $\epsilon$-DP posterior bounds. -/
theorem epsDP_bool_posterior_bounds_ae {H : Type*} [MeasurableSpace H]
    (q : Kernel Bool H) [IsMarkovKernel q] {eps : ℝ}
    (hDP : SatisfiesEpsilonDP (fun _ _ ↦ True) q eps) :
    let unif : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    ∀ᵐ η ∂(q ∘ₘ unif),
      (1 + Real.exp eps)⁻¹ ≤ ((q†unif) η).real {true} ∧
        ((q†unif) η).real {true} ≤ (1 + Real.exp (-eps))⁻¹ := by
  intro unif
  have hDP' := satisfiesEpsilonDP_iff.mp hDP
  have hunif_f : unif {false} = ENNReal.ofReal (1 / 2) := by
    rw [bernoulliBool_apply_false]; norm_num
  have hunif_t : unif {true} = ENNReal.ofReal (1 / 2) := bernoulliBool_apply_true _
  have hmeas : ∀ b : Bool, Measurable (fun η ↦ ((q†unif) η).real {b}) := fun b ↦
    ((q†unif).measurable_coe (measurableSet_singleton b)).ennreal_toReal
  have hInt : ∀ b A, Integrable (fun η ↦ ((q†unif) η).real {b}) ((q ∘ₘ unif).restrict A) :=
    fun b _ ↦ (Integrable.of_bound (hmeas b).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)).integrableOn
  have hpost_set : ∀ (b : Bool) (A : Set H), MeasurableSet A →
      ∫ η in A, ((q†unif) η).real {b} ∂(q ∘ₘ unif) = (1 / 2) * (q b).real A := fun b A hA ↦ by
    have hlint : ∫⁻ η in A, (q†unif) η {b} ∂(q ∘ₘ unif) = ENNReal.ofReal (1 / 2) * q b A := by
      rw [← Measure.compProd_apply_prod hA (measurableSet_singleton b),
        compProd_posterior_eq_map_swap, Measure.map_apply measurable_swap
          (hA.prod (measurableSet_singleton b)), Set.preimage_swap_prod,
        Measure.compProd_apply_prod (measurableSet_singleton b) hA, lintegral_singleton]
      cases b <;> [rw [hunif_f]; rw [hunif_t]] <;> ring
    have hofReal : ENNReal.ofReal (∫ η in A, ((q†unif) η).real {b} ∂(q ∘ₘ unif)) =
        ∫⁻ η in A, (q†unif) η {b} ∂(q ∘ₘ unif) :=
      (ofReal_integral_eq_lintegral_ofReal (hInt b A)
        (ae_of_all _ fun _ ↦ measureReal_nonneg)).trans
        (lintegral_congr fun η ↦ ENNReal.ofReal_toReal (measure_ne_top _ _))
    rw [← ENNReal.toReal_ofReal (setIntegral_nonneg hA fun _ _ ↦ measureReal_nonneg),
      hofReal, hlint, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num), measureReal_def]
  have hcomp_real : ∀ A : Set H, MeasurableSet A →
      (q ∘ₘ unif).real A = (1 / 2) * (q false).real A + (1 / 2) * (q true).real A := fun A hA ↦ by
    have h1 : (q ∘ₘ unif) A =
        ENNReal.ofReal (1 / 2) * q false A + ENNReal.ofReal (1 / 2) * q true A := by
      rw [Measure.bind_apply hA q.aemeasurable, lintegral_fintype, Fintype.sum_bool,
        hunif_f, hunif_t, add_comm]; ring
    rw [measureReal_def, h1, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
      measureReal_def, measureReal_def]
  have hlower_b : ∀ b : Bool, ∀ᵐ η ∂(q ∘ₘ unif),
      (1 + Real.exp eps)⁻¹ ≤ ((q†unif) η).real {b} := fun b ↦ by
    let c : ℝ := (1 + Real.exp eps)⁻¹
    let A : Set H := {η | ((q†unif) η).real {b} < c}
    have hA : MeasurableSet A := measurableSet_lt (hmeas b) measurable_const
    have hDP_real : (q (!b)).real A ≤ Real.exp eps * (q b).real A := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
        (hDP' trivial hA (x := !b) (x' := b))
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_nonneg eps)] at h1
    have hcomp_le : (q ∘ₘ unif).real A ≤ (1 + Real.exp eps) * ((1 / 2) * (q b).real A) := by
      rw [hcomp_real A hA]; cases b <;> simp only [Bool.not_false, Bool.not_true] at hDP_real <;>
        linarith
    have hc_le : c * (q ∘ₘ unif).real A ≤ ∫ η in A, ((q†unif) η).real {b} ∂(q ∘ₘ unif) := by
      rw [hpost_set b A hA]; refine (mul_le_mul_of_nonneg_left hcomp_le (by positivity)).trans_eq ?_
      dsimp only [c]; field_simp [ne_of_gt (by positivity : 0 < 1 + Real.exp eps)]
    have hdiff_nonpos : ∫ η in A, (c - ((q†unif) η).real {b}) ∂(q ∘ₘ unif) ≤ 0 := by
      rw [integral_sub (integrable_const c) (hInt b A), setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    have hdiff_ae : ∀ᵐ η ∂((q ∘ₘ unif).restrict A), 0 ≤ c - ((q†unif) η).real {b} :=
      (ae_restrict_iff' hA).mpr (ae_of_all _ fun η hη ↦ sub_nonneg.mpr (le_of_lt hη))
    have hzero : ∀ᵐ η ∂((q ∘ₘ unif).restrict A), c - ((q†unif) η).real {b} = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae hdiff_ae ((integrable_const c).sub (hInt b A))).mp
        (le_antisymm hdiff_nonpos (integral_nonneg_of_ae hdiff_ae))
    rw [ae_restrict_iff' hA] at hzero; filter_upwards [hzero] with η hη
    by_contra hlt; have hmem : η ∈ A := not_le.mp hlt; linarith [hη hmem, show _ < c from hmem]
  filter_upwards [hlower_b true, hlower_b false] with η ht hf
  have hsum : ((q†unif) η).real {false} + ((q†unif) η).real {true} = 1 := by
    have h := measureReal_union (μ := (q†unif) η) (s₁ := {false}) (s₂ := {true})
      (by simp) (measurableSet_singleton true)
    rwa [show ({false} : Set Bool) ∪ {true} = Set.univ by ext x; cases x <;> simp,
      probReal_univ, eq_comm] at h
  exact ⟨ht, by linarith [one_sub_inv_one_add_exp eps]⟩

/-- Two-point uniform $\epsilon$-DP risk lower bound: $(1 + e^{\epsilon})^{-1} \le R_E(\pi, q)$. -/
theorem epsDP_bool_eveBayesRiskReal_ge {Θ H : Type*} [MeasurableSpace Θ] [MeasurableSpace H]
    (p : Kernel Θ Bool) (q : Kernel Bool H) (π : Measure Θ)
    [IsFiniteMeasure π] [IsMarkovKernel p] [IsMarkovKernel q] {eps : ℝ}
    (hunif : p ∘ₘ π = bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
    (hDP : SatisfiesEpsilonDP (fun _ _ ↦ True) q eps) :
    (1 + Real.exp eps)⁻¹ ≤ eveBayesRiskReal binaryZeroOneLoss p q π := by
  let unif : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hf_meas : Measurable (fun η ↦ ((q†unif) η).real {true}) :=
    ((q†unif).measurable_coe (measurableSet_singleton true)).ennreal_toReal
  let δ_E : H → Bool := fun η ↦ binaryMajorityRule (((q†unif) η).real {true})
  have hδ_meas : Measurable δ_E := by
    classical
    rw [show δ_E = fun η ↦ if (1 / 2 : ℝ) < ((q†unif) η).real {true} then true else false from
      funext fun η ↦ Bool.eq_iff_iff.mpr (by simp [δ_E, binaryMajorityRule_def])]
    exact Measurable.ite (measurableSet_lt measurable_const hf_meas)
      measurable_const measurable_const
  have harg : IsArgminEstimator (fun x d ↦ ENNReal.ofReal (binaryZeroOneLoss x d)) q (p ∘ₘ π) δ_E :=
    isArgminEstimator_congr_measure hunif.symm ⟨hδ_meas, ae_of_all _ fun η ↦
      le_antisymm (le_iInf fun d ↦ by
        rw [ofReal_integral_bool _ (fun x ↦ binaryZeroOneLoss_nonneg x (δ_E η)),
          ofReal_integral_bool _ (fun x ↦ binaryZeroOneLoss_nonneg x d)]
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [δ_E]; rw [integral_binaryZeroOneLoss_majority]
        exact binaryBayesRiskFun_le_integral_binaryZeroOneLoss ((q†unif) η) d)
        (iInf_le _ (δ_E η))⟩
  have hL_meas : Measurable (uncurry binaryZeroOneLoss) := Measurable.of_discrete
  have hInt_cp :
      Integrable (fun z : Bool × H ↦ binaryZeroOneLoss z.1 (δ_E z.2)) ((p ∘ₘ π) ⊗ₘ q) :=
    Integrable.of_bound
      (hL_meas.comp (measurable_fst.prodMk (hδ_meas.comp measurable_snd))).aestronglyMeasurable 1
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (binaryZeroOneLoss_nonneg _ _)]; exact binaryZeroOneLoss_le_one _ _)
  have hrisk_eq : eveBayesRiskReal binaryZeroOneLoss p q π =
      ∫ η, binaryBayesRiskFun (((q†unif) η).real {true}) ∂(q ∘ₘ unif) := by
    rw [eveBayesRiskReal_def, ← harg.isBayesEstimator hL_meas.ennreal_ofReal,
      ← eveIntegratedRisk_eq_toReal_avgRisk binaryZeroOneLoss p q π hδ_meas hL_meas
        binaryZeroOneLoss_nonneg binaryZeroOneLoss_le_one,
      eveIntegratedRisk_eq_postRisk binaryZeroOneLoss p q π δ_E hInt_cp]
    simp only [evePostRisk_def, dataPosterior_apply, hunif]
    exact integral_congr_ae (ae_of_all _ fun η ↦ integral_binaryZeroOneLoss_majority ((q†unif) η))
  have hfun_int :
      Integrable (fun η ↦ binaryBayesRiskFun (((q†unif) η).real {true})) (q ∘ₘ unif) :=
    Integrable.of_bound (show Measurable (fun η ↦ binaryBayesRiskFun (((q†unif) η).real {true}))
      by simp_rw [binaryBayesRiskFun_def]
         exact hf_meas.min (measurable_const.sub hf_meas)).aestronglyMeasurable 1
      (ae_of_all _ fun η ↦ by
        rw [Real.norm_of_nonneg (binaryBayesRiskFun_nonneg measureReal_nonneg measureReal_le_one)]
        linarith [binaryBayesRiskFun_le_half (((q†unif) η).real {true})])
  have hle_ae : ∀ᵐ η ∂(q ∘ₘ unif),
      (1 + Real.exp eps)⁻¹ ≤ binaryBayesRiskFun (((q†unif) η).real {true}) := by
    filter_upwards [epsDP_bool_posterior_bounds_ae q hDP] with η ⟨h1, h2⟩
    rw [binaryBayesRiskFun_def]; have halg := one_sub_inv_one_add_exp (-eps); rw [neg_neg] at halg
    exact le_min h1 (by linarith)
  rw [hrisk_eq]; simpa using integral_mono_ae (integrable_const _) hfun_int hle_ae

/-- Coin-toss randomised response satisfies $\log((1 - \omega) / \omega)$-DP for
$\omega \in (0, 1/2]$. -/
theorem satisfiesEpsilonDP_coinRandKernel {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1 / 2) :
    SatisfiesEpsilonDP (fun _ _ ↦ True) (coinRandKernel (le_of_lt hω0) (by linarith))
      (Real.log ((1 - ω) / ω)) := by
  rw [satisfiesEpsilonDP_iff]; intro x x' _ A _
  have hpos : 0 < (1 - ω) / ω := div_pos (by linarith) hω0
  rw [Real.exp_log hpos, bool_measure_apply _ A, bool_measure_apply _ A, mul_add]
  have hpt : ∀ b : Bool, coinRandKernel (le_of_lt hω0) (by linarith) x {b} ≤
      ENNReal.ofReal ((1 - ω) / ω) *
        coinRandKernel (le_of_lt hω0) (by linarith) x' {b} := fun b ↦ by
    have hval : ∀ y : Bool, coinRandKernel (le_of_lt hω0) (by linarith) y {b} =
        ENNReal.ofReal (if b = y then 1 - ω else ω) := fun y ↦ by
      rw [coinRandKernel_apply]; cases y <;> cases b <;> simp only [Bool.not_true, Bool.not_false,
        ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
      exacts [bernoulliBool_apply_false _, bernoulliBool_apply_true _,
        bernoulliBool_rev_apply_false _, bernoulliBool_rev_apply_true _]
    rw [hval x, hval x', ← ENNReal.ofReal_mul hpos.le]; refine ENNReal.ofReal_le_ofReal ?_
    have hge1 : 1 ≤ (1 - ω) / ω := (one_le_div hω0).mpr (by linarith)
    split_ifs <;> try nlinarith
    field_simp [hω0.ne']; rfl
  refine add_le_add ?_ ?_ <;>
    (rw [← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]; gcongr; exact hpt _)

/-- At $\omega^\star = 3 / 13$, randomised response satisfies $\log(10 / 3)$-DP
(`sections/coin_toss_v6.tex:76-82`). -/
theorem satisfiesEpsilonDP_coinRandKernel_opt :
    SatisfiesEpsilonDP (fun _ _ ↦ True)
      (coinRandKernel (ω := 3 / 13) (by norm_num) (by norm_num)) (Real.log (10 / 3)) := by
  simpa only [show (1 - (3 / 13 : ℝ)) / (3 / 13) = 10 / 3 by norm_num] using
    satisfiesEpsilonDP_coinRandKernel (ω := 3 / 13) (by norm_num) (by norm_num)

/-- At $\omega = 1 / 2$, randomised response satisfies $0$-DP
(`sections/coin_toss_v6.tex:76-82`). -/
theorem satisfiesEpsilonDP_coinRandKernel_half :
    SatisfiesEpsilonDP (fun _ _ ↦ True)
      (coinRandKernel (ω := 1 / 2) (by norm_num) (by norm_num)) 0 := by
  simpa only [show Real.log ((1 - (1 / 2 : ℝ)) / (1 / 2)) = 0 by norm_num] using
    satisfiesEpsilonDP_coinRandKernel (ω := 1 / 2) (by norm_num) (by norm_num)

/-- Statistical disclosure control (SDC) feasibility: $R_E(\pi, q) \ge \varepsilon$. -/
def IsSDCFeasible {Θ X H D_E : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace D_E] (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) (eps_cap : ℝ) (q : Kernel X H) : Prop :=
  eps_cap ≤ eveBayesRiskReal L_E p q π
lemma isSDCFeasible_def {Θ X H D_E : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace D_E] (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) (eps_cap : ℝ) (q : Kernel X H) :
    IsSDCFeasible L_E p π eps_cap q = (eps_cap ≤ eveBayesRiskReal L_E p q π) := by rfl
@[simp] lemma isSDCFeasible_iff {Θ X H D_E : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace H] [MeasurableSpace D_E] (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) (eps_cap : ℝ) (q : Kernel X H) :
    IsSDCFeasible L_E p π eps_cap q ↔ eps_cap ≤ eveBayesRiskReal L_E p q π := Iff.rfl

/-- Tagged mixture kernel combining $q_0, q_1$ with weight $\alpha \in [0, 1]$ by releasing the
branch indicator alongside the output. -/
def taggedMixtureKernel {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    (q₀ q₁ : Kernel X H) {α : ℝ} (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) : Kernel X (Bool × H) where
  toFun x := ENNReal.ofReal (1 - α) • (q₀ x).map (Prod.mk false) +
    ENNReal.ofReal α • (q₁ x).map (Prod.mk true)
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.map_apply measurable_prodMk_left hs]
    exact ((q₀.measurable_coe (measurable_prodMk_left hs)).const_mul _).add
      ((q₁.measurable_coe (measurable_prodMk_left hs)).const_mul _)
lemma taggedMixtureKernel_apply {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    (q₀ q₁ : Kernel X H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (x : X) :
    taggedMixtureKernel q₀ q₁ hα0 hα1 x =
      ENNReal.ofReal (1 - α) • (q₀ x).map (Prod.mk false) +
        ENNReal.ofReal α • (q₁ x).map (Prod.mk true) := by rfl
instance instIsMarkovKernelTaggedMixture {X H : Type*} [MeasurableSpace X] [MeasurableSpace H]
    (q₀ q₁ : Kernel X H) [IsMarkovKernel q₀] [IsMarkovKernel q₁]
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    IsMarkovKernel (taggedMixtureKernel q₀ q₁ hα0 hα1) := ⟨fun x ↦ ⟨by
  simp only [taggedMixtureKernel_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left MeasurableSet.univ, Set.preimage_univ, measure_univ,
    mul_one]
  rw [← ENNReal.ofReal_add (sub_nonneg.mpr hα1) hα0]; norm_num⟩⟩

private lemma taggedMixtureKernel_comp {Θ X H : Type*} [MeasurableSpace Θ] [MeasurableSpace X]
    [MeasurableSpace H] (p : Kernel Θ X) (q₀ q₁ : Kernel X H) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    taggedMixtureKernel q₀ q₁ hα0 hα1 ∘ₖ p =
      taggedMixtureKernel (q₀ ∘ₖ p) (q₁ ∘ₖ p) hα0 hα1 := by
  ext θ s hs; rw [Kernel.comp_apply' _ _ _ hs, taggedMixtureKernel_apply]
  simp only [add_apply, smul_apply, smul_eq_mul, Measure.map_apply measurable_prodMk_left hs,
    Kernel.comp_apply' _ _ _ (measurable_prodMk_left hs)]
  simp_rw [taggedMixtureKernel_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply measurable_prodMk_left hs]
  rw [lintegral_add_left ((q₀.measurable_coe (measurable_prodMk_left hs)).const_mul _),
    lintegral_const_mul _ (q₀.measurable_coe (measurable_prodMk_left hs)),
    lintegral_const_mul _ (q₁.measurable_coe (measurable_prodMk_left hs))]
private def branchKernel {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (δ₀ δ₁ : Kernel H D) : Kernel (Bool × H) D where
  toFun bh := if bh.1 then δ₁ bh.2 else δ₀ bh.2
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    rw [show (fun bh : Bool × H ↦ (if bh.1 then δ₁ bh.2 else δ₀ bh.2) s) =
      fun bh ↦ if bh.1 = true then δ₁ bh.2 s else δ₀ bh.2 s from
        funext fun ⟨b, _⟩ ↦ by cases b <;> rfl]
    exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      ((δ₁.measurable_coe hs).comp measurable_snd) ((δ₀.measurable_coe hs).comp measurable_snd)
private instance {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (δ₀ δ₁ : Kernel H D) [IsMarkovKernel δ₀] [IsMarkovKernel δ₁] :
    IsMarkovKernel (branchKernel δ₀ δ₁) := ⟨fun ⟨b, _⟩ ↦ by
  dsimp only [branchKernel, Kernel.coe_mk]; cases b <;> infer_instance⟩
private lemma branchKernel_comp_det {H D : Type*} [MeasurableSpace H] [MeasurableSpace D]
    (δ₀ δ₁ : Kernel H D) (b : Bool) :
    branchKernel δ₀ δ₁ ∘ₖ Kernel.deterministic (Prod.mk b) measurable_prodMk_left =
      if b then δ₁ else δ₀ := by
  ext η s hs; rw [Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
    lintegral_dirac' _ ((branchKernel δ₀ δ₁).measurable_coe hs)]; cases b <;> rfl
private lemma avgRisk_taggedMixture {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] (ℓ : Ω → D → ℝ≥0∞) (hℓ : Measurable (uncurry ℓ))
    (κ₀ κ₁ : Kernel Ω H) [IsSFiniteKernel κ₀] [IsSFiniteKernel κ₁] (μ : Measure Ω)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (δ : Kernel (Bool × H) D) [IsMarkovKernel δ] :
    avgRisk ℓ (taggedMixtureKernel κ₀ κ₁ hα0 hα1) δ μ =
      ENNReal.ofReal (1 - α) *
          avgRisk ℓ κ₀ (δ ∘ₖ Kernel.deterministic (Prod.mk false) measurable_prodMk_left) μ +
        ENNReal.ofReal α *
          avgRisk ℓ κ₁ (δ ∘ₖ Kernel.deterministic (Prod.mk true) measurable_prodMk_left) μ := by
  let δ₀ := δ ∘ₖ Kernel.deterministic (Prod.mk false) measurable_prodMk_left
  let δ₁ := δ ∘ₖ Kernel.deterministic (Prod.mk true) measurable_prodMk_left
  have hcomp_ω : ∀ ω, (δ ∘ₖ taggedMixtureKernel κ₀ κ₁ hα0 hα1) ω =
      ENNReal.ofReal (1 - α) • (δ₀ ∘ₖ κ₀) ω + ENNReal.ofReal α • (δ₁ ∘ₖ κ₁) ω := fun ω ↦ by
    ext s hs
    rw [Kernel.comp_apply' _ _ _ hs, taggedMixtureKernel_apply, lintegral_add_measure,
      lintegral_smul_measure, lintegral_smul_measure, lintegral_map (δ.measurable_coe hs)
        measurable_prodMk_left, lintegral_map (δ.measurable_coe hs) measurable_prodMk_left]
    simp only [add_apply, smul_apply, smul_eq_mul, Kernel.comp_apply' _ _ _ hs]
    congr 2 <;> exact lintegral_congr fun η ↦ by
      simp [δ₀, δ₁, Kernel.comp_apply' _ _ _ hs, Kernel.deterministic_apply,
        lintegral_dirac' _ (δ.measurable_coe hs)]
  simp only [avgRisk]; simp_rw [hcomp_ω, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
  rw [lintegral_add_left (hℓ.lintegral_kernel_prod_right.const_mul _),
    lintegral_const_mul _ hℓ.lintegral_kernel_prod_right,
    lintegral_const_mul _ hℓ.lintegral_kernel_prod_right]

private lemma bayesRisk_taggedMixture_ennreal {Ω H D : Type*} [MeasurableSpace Ω]
    [MeasurableSpace H] [MeasurableSpace D] [Nonempty D] (ℓ : Ω → D → ℝ≥0∞)
    (hℓ : Measurable (uncurry ℓ)) (κ₀ κ₁ : Kernel Ω H) [IsSFiniteKernel κ₀] [IsSFiniteKernel κ₁]
    (μ : Measure Ω) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    bayesRisk ℓ (taggedMixtureKernel κ₀ κ₁ hα0 hα1) μ =
      ENNReal.ofReal (1 - α) * bayesRisk ℓ κ₀ μ + ENNReal.ofReal α * bayesRisk ℓ κ₁ μ := by
  refine le_antisymm ?_ (le_iInf fun δ ↦ le_iInf fun hδ ↦ by
    rw [avgRisk_taggedMixture ℓ hℓ κ₀ κ₁ μ hα0 hα1 δ]
    exact add_le_add (mul_le_mul_of_nonneg_left (bayesRisk_le_avgRisk _ _ _ _) zero_le)
      (mul_le_mul_of_nonneg_left (bayesRisk_le_avgRisk _ _ _ _) zero_le))
  have : Nonempty {δ : Kernel H D // IsMarkovKernel δ} :=
    ⟨⟨Kernel.const H (Measure.dirac (Classical.arbitrary D)), inferInstance⟩⟩
  have hle : ∀ (δ₀ δ₁ : Kernel H D) [IsMarkovKernel δ₀] [IsMarkovKernel δ₁],
      bayesRisk ℓ (taggedMixtureKernel κ₀ κ₁ hα0 hα1) μ ≤
        ENNReal.ofReal (1 - α) * avgRisk ℓ κ₀ δ₀ μ + ENNReal.ofReal α * avgRisk ℓ κ₁ δ₁ μ :=
    fun δ₀ δ₁ _ _ ↦ (bayesRisk_le_avgRisk _ _ (branchKernel δ₀ δ₁) _).trans_eq <| by
      rw [avgRisk_taggedMixture ℓ hℓ κ₀ κ₁ μ hα0 hα1 (branchKernel δ₀ δ₁),
        branchKernel_comp_det δ₀ δ₁ false, branchKernel_comp_det δ₀ δ₁ true]; rfl
  by_cases h0 : α = 0
  · subst h0; simp only [sub_zero, ENNReal.ofReal_one, one_mul, ENNReal.ofReal_zero, zero_mul,
      add_zero]; exact le_iInf fun δ₀ ↦ le_iInf fun hδ₀ ↦ by simpa using @hle δ₀ δ₀ hδ₀ hδ₀
  · by_cases h1 : α = 1
    · subst h1; simp only [sub_self, ENNReal.ofReal_zero, zero_mul, ENNReal.ofReal_one, one_mul,
        zero_add]; exact le_iInf fun δ₁ ↦ le_iInf fun hδ₁ ↦ by simpa using @hle δ₁ δ₁ hδ₁ hδ₁
    · have hne0 : ENNReal.ofReal (1 - α) ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_of_le_of_ne hα1 h1))).ne'
      have hne1 : ENNReal.ofReal α ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (lt_of_le_of_ne hα0 (Ne.symm h0))).ne'
      have hbr : ∀ κ : Kernel Ω H,
          bayesRisk ℓ κ μ = ⨅ δ : {δ : Kernel H D // IsMarkovKernel δ}, avgRisk ℓ κ δ.1 μ :=
        fun κ ↦ by simp only [bayesRisk, iInf_subtype']
      rw [hbr κ₁, ENNReal.mul_iInf_of_ne hne1 ENNReal.ofReal_ne_top, ENNReal.add_iInf]
      refine le_iInf fun ⟨δ₁, hδ₁⟩ ↦ ?_
      rw [hbr κ₀, ENNReal.mul_iInf_of_ne hne0 ENNReal.ofReal_ne_top, ENNReal.iInf_add]
      exact le_iInf fun ⟨δ₀, hδ₀⟩ ↦ @hle δ₀ δ₁ hδ₀ hδ₁

/-- Exact affine identity for Bob's Bayes risk under a tagged mixture. -/
theorem bobBayesRiskReal_taggedMixture {Θ X H D_B : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace D_B]
    [Nonempty D_B] (L_B : Θ → D_B → ℝ) (hB_meas : Measurable (uncurry L_B))
    (p : Kernel Θ X) [IsSFiniteKernel p] (q₀ q₁ : Kernel X H) [IsSFiniteKernel q₀]
    [IsSFiniteKernel q₁] (π : Measure Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfin₀ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₀ ∘ₖ p) π ≠ ⊤)
    (hfin₁ : bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q₁ ∘ₖ p) π ≠ ⊤) :
    bobBayesRiskReal L_B p (taggedMixtureKernel q₀ q₁ hα0 hα1) π =
      (1 - α) * bobBayesRiskReal L_B p q₀ π + α * bobBayesRiskReal L_B p q₁ π := by
  rw [bobBayesRiskReal_def, taggedMixtureKernel_comp,
    bayesRisk_taggedMixture_ennreal _ hB_meas.ennreal_ofReal (q₀ ∘ₖ p) (q₁ ∘ₖ p) π hα0 hα1,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0,
    bobBayesRiskReal_def, bobBayesRiskReal_def]

/-- Exact affine identity for Eve's Bayes risk under a tagged mixture. -/
theorem eveBayesRiskReal_taggedMixture {Θ X H D_E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H] [MeasurableSpace D_E]
    [Nonempty D_E] (L_E : X → D_E → ℝ) (hE_meas : Measurable (uncurry L_E)) (p : Kernel Θ X)
    (q₀ q₁ : Kernel X H) [IsSFiniteKernel q₀] [IsSFiniteKernel q₁]
    (π : Measure Θ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hfin₀ : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q₀ (p ∘ₘ π) ≠ ⊤)
    (hfin₁ : bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q₁ (p ∘ₘ π) ≠ ⊤) :
    eveBayesRiskReal L_E p (taggedMixtureKernel q₀ q₁ hα0 hα1) π =
      (1 - α) * eveBayesRiskReal L_E p q₀ π + α * eveBayesRiskReal L_E p q₁ π := by
  rw [eveBayesRiskReal_def,
    bayesRisk_taggedMixture_ennreal _ hE_meas.ennreal_ofReal q₀ q₁ (p ∘ₘ π) hα0 hα1,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hα1), ENNReal.toReal_ofReal hα0,
    eveBayesRiskReal_def, eveBayesRiskReal_def]

/-- Forward Lagrangian–SDC theorem: any minimizer $q^\star$ of
$R_B - \lambda R_E$ ($\lambda \ge 0$) over $\mathcal{Q}$ minimizes $R_B$ subject to
$R_E(\pi, q) \ge R_E(\pi, q^\star)$. -/
theorem sdc_optimal_of_alice_optimal {Θ X H D_B D_E : Type*}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace H]
    [MeasurableSpace D_B] [MeasurableSpace D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (p : Kernel Θ X) (π : Measure Θ) (Q : Set (Kernel X H)) {q_opt : Kernel X H} {lam : ℝ}
    (hlam : 0 ≤ lam) (hopt : ∀ q ∈ Q, aliceBayesRiskReal L_B L_E p q_opt lam π ≤
      aliceBayesRiskReal L_B L_E p q lam π) :
    ∀ q ∈ Q, IsSDCFeasible L_E p π (eveBayesRiskReal L_E p q_opt π) q →
      bobBayesRiskReal L_B p q_opt π ≤ bobBayesRiskReal L_B p q π := by
  intro q hq hfeas; have h1 := hopt q hq; rw [aliceBayesRiskReal_def, aliceBayesRiskReal_def] at h1
  rw [isSDCFeasible_iff] at hfeas; linarith [mul_le_mul_of_nonneg_left hfeas hlam]

private lemma bayesRisk_map_retract {Ω A C D : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSpace C] [MeasurableSpace D] [Nonempty D] (ℓ : Ω → D → ℝ≥0∞)
    (κ : Kernel Ω A) (μ : Measure Ω) {f : A → C} (hf : Measurable f)
    (hret : Nonempty A → ∃ g : C → A, Measurable g ∧ g ∘ f = id) :
    bayesRisk ℓ (κ.map f) μ = bayesRisk ℓ κ μ := by
  refine le_antisymm ?_ (bayesRisk_le_bayesRisk_map ℓ κ μ hf)
  rcases isEmpty_or_nonempty A with hA | hA
  · refine (bayesRisk_le_avgRisk _ _ (Kernel.const C (Measure.dirac (Classical.arbitrary D))) _)
      |>.trans_eq ?_
    rw [avgRisk]; simp_rw [Kernel.comp_apply, Kernel.map_apply _ hf,
      Measure.eq_zero_of_isEmpty (κ _), Measure.map_zero]; simp
  · obtain ⟨g, hg, hgf⟩ := hret hA
    have hcomp : (κ.map f).map g = κ := by
      rw [← Kernel.deterministic_comp_eq_map hg, ← Kernel.deterministic_comp_eq_map hf,
        ← Kernel.comp_assoc, Kernel.deterministic_comp_deterministic hf hg,
        show Kernel.deterministic (g ∘ f) (hg.comp hf) = Kernel.id by
          simpa [Kernel.id] using Kernel.deterministic_congr hgf, Kernel.id_comp]
    simpa only [hcomp] using bayesRisk_le_bayesRisk_map ℓ (κ.map f) μ hg

private lemma bayesRisk_ne_top_of_le {Ω H D : Type*} [MeasurableSpace Ω] [MeasurableSpace H]
    [MeasurableSpace D] [Nonempty D] (L : Ω → D → ℝ) (κ : Kernel Ω H) [IsFiniteKernel κ]
    (μ : Measure Ω) [IsFiniteMeasure μ] {C : ℝ} (hL_bd : ∀ ω d, L ω d ≤ C) :
    bayesRisk (fun ω d ↦ ENNReal.ofReal (L ω d)) κ μ ≠ ⊤ := by
  let δ : Kernel H D := Kernel.const H (Measure.dirac (Classical.arbitrary D))
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Kernel.bound_ne_top _)) (measure_ne_top μ _)) <| (bayesRisk_le_avgRisk _ κ δ μ).trans <|
    (lintegral_mono fun ω ↦ ((lintegral_mono fun d ↦ ENNReal.ofReal_le_ofReal (hL_bd ω d))
      |>.trans_eq (lintegral_const _)).trans (mul_le_mul_of_nonneg_left
      (Kernel.measure_le_bound _ _ _) zero_le)).trans_eq (lintegral_const _)

/-- Attainable Bayes-risk region $\{(R_B(\pi, q), R_E(\pi, q))\}$ over measurable release spaces
$\mathcal{H} : \mathrm{Type}\,u$ and Markov kernels $q$ with finite risks
(`sections/agents_v5.tex:297-300`). -/
def attainableRiskRegion.{u, u₁, u₂, u₃, u₄} {Θ : Type u₁} {X : Type u₂} {D_B : Type u₃}
    {D_E : Type u₄} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace D_B]
    [MeasurableSpace D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) : Set (ℝ × ℝ) :=
  {z | ∃ (H : Type u) (_ : MeasurableSpace H) (q : Kernel X H) (_ : IsMarkovKernel q),
    bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤ ∧
    bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) ≠ ⊤ ∧
    z = (bobBayesRiskReal L_B p q π, eveBayesRiskReal L_E p q π)}
lemma attainableRiskRegion_def.{u, u₁, u₂, u₃, u₄} {Θ : Type u₁} {X : Type u₂} {D_B : Type u₃}
    {D_E : Type u₄} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace D_B]
    [MeasurableSpace D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) :
    attainableRiskRegion.{u, u₁, u₂, u₃, u₄} L_B L_E p π =
      {z | ∃ (H : Type u) (_ : MeasurableSpace H) (q : Kernel X H) (_ : IsMarkovKernel q),
        bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤ ∧
        bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) ≠ ⊤ ∧
        z = (bobBayesRiskReal L_B p q π, eveBayesRiskReal L_E p q π)} := by rfl
@[simp] lemma attainableRiskRegion_mem_iff.{u, u₁, u₂, u₃, u₄} {Θ : Type u₁} {X : Type u₂}
    {D_B : Type u₃} {D_E : Type u₄} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace D_B]
    [MeasurableSpace D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ) (p : Kernel Θ X)
    (π : Measure Θ) (z : ℝ × ℝ) :
    z ∈ attainableRiskRegion.{u, u₁, u₂, u₃, u₄} L_B L_E p π ↔
      ∃ (H : Type u) (_ : MeasurableSpace H) (q : Kernel X H) (_ : IsMarkovKernel q),
        bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π ≠ ⊤ ∧
        bayesRisk (fun x d ↦ ENNReal.ofReal (L_E x d)) q (p ∘ₘ π) ≠ ⊤ ∧
        z = (bobBayesRiskReal L_B p q π, eveBayesRiskReal L_E p q π) := Iff.rfl

/-- Convexity of `attainableRiskRegion` via `taggedMixtureKernel` on
$\mathcal{H}_0 \oplus \mathcal{H}_1 : \mathrm{Type}\,u$ (`sections/agents_v5.tex:300`). -/
theorem convex_attainableRiskRegion.{u, u₁, u₂, u₃, u₄}
    {Θ : Type u₁} {X : Type u₂} {D_B : Type u₃} {D_E : Type u₄}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace D_B] [MeasurableSpace D_E]
    [Nonempty D_B] [Nonempty D_E] (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (hB_meas : Measurable (uncurry L_B)) (hE_meas : Measurable (uncurry L_E))
    (p : Kernel Θ X) [IsSFiniteKernel p] (π : Measure Θ) :
    Convex ℝ (attainableRiskRegion.{u, u₁, u₂, u₃, u₄} L_B L_E p π) := by
  rintro z₀ ⟨H₀, m₀, q₀, hq₀, hB₀, hE₀, rfl⟩ z₁ ⟨H₁, m₁, q₁, hq₁, hB₁, hE₁, rfl⟩ a b ha hb hab
  let q₀' : Kernel X (H₀ ⊕ H₁) := q₀.map Sum.inl; let q₁' : Kernel X (H₀ ⊕ H₁) := q₁.map Sum.inr
  have : IsMarkovKernel q₀' := Kernel.IsMarkovKernel.map q₀ measurable_inl
  have : IsMarkovKernel q₁' := Kernel.IsMarkovKernel.map q₁ measurable_inr
  have hretL : Nonempty H₀ → ∃ g : H₀ ⊕ H₁ → H₀, Measurable g ∧ g ∘ Sum.inl = id :=
    fun ⟨x⟩ ↦ ⟨Sum.elim id (fun _ ↦ x), measurable_id.sumElim measurable_const, rfl⟩
  have hretR : Nonempty H₁ → ∃ g : H₀ ⊕ H₁ → H₁, Measurable g ∧ g ∘ Sum.inr = id :=
    fun ⟨x⟩ ↦ ⟨Sum.elim (fun _ ↦ x) id, measurable_const.sumElim measurable_id, rfl⟩
  have hB_map : ∀ {A : Type u} [MeasurableSpace A] (q : Kernel X A) {f : A → H₀ ⊕ H₁},
      Measurable f → (Nonempty A → ∃ g : H₀ ⊕ H₁ → A, Measurable g ∧ g ∘ f = id) →
      bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q.map f ∘ₖ p) π =
        bayesRisk (fun θ d ↦ ENNReal.ofReal (L_B θ d)) (q ∘ₖ p) π := fun {A} _ q {f} hf hr ↦ by
    rw [← Kernel.deterministic_comp_eq_map hf q, Kernel.comp_assoc,
      Kernel.deterministic_comp_eq_map hf (q ∘ₖ p)]
    exact bayesRisk_map_retract _ (q ∘ₖ p) π hf hr
  let ℓ_E := fun x d ↦ ENNReal.ofReal (L_E x d)
  have hB₀' := hB_map q₀ measurable_inl hretL; have hB₁' := hB_map q₁ measurable_inr hretR
  have hE₀' := bayesRisk_map_retract ℓ_E q₀ (p ∘ₘ π) measurable_inl hretL
  have hE₁' := bayesRisk_map_retract ℓ_E q₁ (p ∘ₘ π) measurable_inr hretR
  refine ⟨Bool × (H₀ ⊕ H₁), inferInstance, taggedMixtureKernel q₀' q₁' hb (by linarith),
    inferInstance, ?_, ?_, ?_⟩
  · rw [taggedMixtureKernel_comp,
      bayesRisk_taggedMixture_ennreal _ hB_meas.ennreal_ofReal _ _ π hb (by linarith)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hB₀' ▸ hB₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hB₁' ▸ hB₁)⟩
  · rw [bayesRisk_taggedMixture_ennreal _ hE_meas.ennreal_ofReal _ _ (p ∘ₘ π) hb (by linarith)]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE₀' ▸ hE₀),
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hE₁' ▸ hE₁)⟩
  · have ha' : a = 1 - b := by linarith
    refine Prod.ext ?_ ?_
    · rw [bobBayesRiskReal_taggedMixture L_B hB_meas p q₀' q₁' π hb (by linarith)
        (hB₀' ▸ hB₀) (hB₁' ▸ hB₁)]
      simp only [bobBayesRiskReal_def, Prod.fst_add, Prod.smul_fst, smul_eq_mul,
        q₀', q₁', hB₀', hB₁', ha']
    · rw [eveBayesRiskReal_taggedMixture L_E hE_meas p q₀' q₁' π hb (by linarith)
        (hE₀' ▸ hE₀) (hE₁' ▸ hE₁)]; dsimp only [ℓ_E] at hE₀' hE₁'
      simp only [eveBayesRiskReal_def, Prod.snd_add, Prod.smul_snd, smul_eq_mul,
        q₀', q₁', hE₀', hE₁', ha']

private lemma exists_lagrange_multiplier_of_convex_sdc {S : Set (ℝ × ℝ)} (hconv : Convex ℝ S)
    {rB_opt rE_opt eps_cap : ℝ} (hopt_mem : (rB_opt, rE_opt) ∈ S) (hfeas : eps_cap ≤ rE_opt)
    (hmin : ∀ z ∈ S, eps_cap ≤ z.2 → rB_opt ≤ z.1) (hslater : ∃ s ∈ S, eps_cap < s.2) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * (rE_opt - eps_cap) = 0 ∧
      ∀ z ∈ S, rB_opt - lam * rE_opt ≤ z.1 - lam * z.2 := by
  by_cases hstrict : eps_cap < rE_opt
  · refine ⟨0, le_rfl, by ring, fun z hz ↦ ?_⟩
    simp only [zero_mul, sub_zero]; by_contra hlt; push Not at hlt
    rcases le_or_gt eps_cap z.2 with hz_feas | hz_feas
    · exact not_lt_of_ge (hmin z hz hz_feas) hlt
    · let t : ℝ := (rE_opt - eps_cap) / (rE_opt - z.2)
      have hden : 0 < rE_opt - z.2 := by linarith
      have hmem := hconv hopt_mem hz (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
        (div_pos (by linarith) hden).le (by ring : (1 - t) + t = 1)
      have h1 := hmin _ hmem (le_of_eq <| Eq.symm <| by
        simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hden.ne']; ring)
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
      nlinarith [div_pos (by linarith : 0 < rE_opt - eps_cap) hden]
  · have heq : rE_opt = eps_cap := le_antisymm (not_lt.mp hstrict) hfeas
    let B : Set ℝ := {u | ∃ q ∈ S, eps_cap < q.2 ∧ u = (q.1 - rB_opt) / (q.2 - eps_cap)}
    have hB_ne : B.Nonempty := let ⟨s, hs, hs2⟩ := hslater; ⟨_, s, hs, hs2, rfl⟩
    have hB_nn : ∀ u ∈ B, 0 ≤ u := fun u ⟨q, hq, hq2, hu⟩ ↦ by
      rw [hu]; exact div_nonneg (sub_nonneg.mpr (hmin q hq hq2.le)) (by linarith)
    refine ⟨sInf B, le_csInf hB_ne hB_nn, by rw [heq, sub_self, mul_zero], fun z hz ↦ ?_⟩
    rw [heq]; rcases lt_trichotomy z.2 eps_cap with hlt | heqz | hgt
    · have hle_all : ∀ u ∈ B, (rB_opt - z.1) / (eps_cap - z.2) ≤ u := by
        rintro u ⟨q, hq, hq2, rfl⟩
        have hden : 0 < q.2 - z.2 := by linarith
        let θ : ℝ := (eps_cap - z.2) / (q.2 - z.2)
        have hmem := hconv hz hq (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
          (div_pos (by linarith) hden).le (by ring : (1 - θ) + θ = 1)
        have h1 := hmin _ hmem (le_of_eq <| Eq.symm <| by
          simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; field_simp [hden.ne']; ring)
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at h1
        have hsimp : (q.2 - z.2) * ((1 - θ) * z.1 + θ * q.1) =
            (q.2 - eps_cap) * z.1 + (eps_cap - z.2) * q.1 := by
          dsimp only [θ]; field_simp [hden.ne']; ring
        exact (div_le_div_iff₀ (by linarith) (by linarith)).mpr
          (by nlinarith [mul_le_mul_of_nonneg_left h1 hden.le])
      linarith [(div_le_iff₀ (by linarith)).mp (le_csInf hB_ne hle_all)]
    · rw [heqz]; linarith [hmin z hz (by rw [heqz])]
    · linarith [(le_div_iff₀ (by linarith)).mp (csInf_le ⟨0, hB_nn⟩ ⟨z, hz, hgt, rfl⟩)]

/-- Mechanism-level converse Lagrangian duality for SDC (`sections/agents_v5.tex:297-300`):
under bounded measurable losses and Slater strict feasibility, an SDC-optimal kernel $q^\star$
minimizes $R_A(\pi, q; \lambda)$ over all Markov kernels $q$ for some $\lambda \ge 0$ with
$\lambda (R_E(\pi, q^\star) - \varepsilon) = 0$. -/
theorem exists_lagrange_multiplier_of_sdc_optimal.{u, u₁, u₂, u₃, u₄}
    {Θ : Type u₁} {X : Type u₂} {D_B : Type u₃} {D_E : Type u₄}
    {H_opt H_strict : Type u}
    [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace D_B] [MeasurableSpace D_E]
    [MeasurableSpace H_opt] [MeasurableSpace H_strict] [Nonempty D_B] [Nonempty D_E]
    (L_B : Θ → D_B → ℝ) (L_E : X → D_E → ℝ)
    (hB_meas : Measurable (uncurry L_B)) (hE_meas : Measurable (uncurry L_E))
    {C_B C_E : ℝ} (hB_bd : ∀ θ d, L_B θ d ≤ C_B) (hE_bd : ∀ x d, L_E x d ≤ C_E)
    (p : Kernel Θ X) [IsFiniteKernel p] (π : Measure Θ) [IsFiniteMeasure π]
    (q_opt : Kernel X H_opt) [IsMarkovKernel q_opt]
    (q_strict : Kernel X H_strict) [IsMarkovKernel q_strict] {eps_cap : ℝ}
    (h_opt_feas : IsSDCFeasible L_E p π eps_cap q_opt)
    (h_opt_min : ∀ (H : Type u) [MeasurableSpace H] (q : Kernel X H) [IsMarkovKernel q],
      IsSDCFeasible L_E p π eps_cap q → bobBayesRiskReal L_B p q_opt π ≤ bobBayesRiskReal L_B p q π)
    (hslater : eps_cap < eveBayesRiskReal L_E p q_strict π) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam * (eveBayesRiskReal L_E p q_opt π - eps_cap) = 0 ∧
      ∀ (H : Type u) [MeasurableSpace H] (q : Kernel X H) [IsMarkovKernel q],
        aliceBayesRiskReal L_B L_E p q_opt lam π ≤ aliceBayesRiskReal L_B L_E p q lam π := by
  have hmem : ∀ {H : Type u} [MeasurableSpace H] (q : Kernel X H) [IsMarkovKernel q],
      (bobBayesRiskReal L_B p q π, eveBayesRiskReal L_E p q π) ∈
        attainableRiskRegion.{u, u₁, u₂, u₃, u₄} L_B L_E p π := fun {H} _ q _ ↦
    ⟨H, inferInstance, q, inferInstance, bayesRisk_ne_top_of_le L_B (q ∘ₖ p) π hB_bd,
      bayesRisk_ne_top_of_le L_E q (p ∘ₘ π) hE_bd, rfl⟩
  obtain ⟨lam, hlam, hcomp, hmin_S⟩ := exists_lagrange_multiplier_of_convex_sdc
    (convex_attainableRiskRegion.{u, u₁, u₂, u₃, u₄} L_B L_E hB_meas hE_meas p π)
    (hmem q_opt) ((isSDCFeasible_iff L_E p π eps_cap q_opt).mp h_opt_feas)
    (by rintro z ⟨H, _, q, _, _, _, rfl⟩ hz
        exact h_opt_min H q ((isSDCFeasible_iff L_E p π eps_cap q).mpr hz))
    ⟨_, hmem q_strict, hslater⟩
  refine ⟨lam, hlam, hcomp, fun H _ q _ ↦ ?_⟩
  simpa only [aliceBayesRiskReal_def] using hmin_S _ (hmem q)

end DPAndSDC

end Papers.arxiv_2603_04199
