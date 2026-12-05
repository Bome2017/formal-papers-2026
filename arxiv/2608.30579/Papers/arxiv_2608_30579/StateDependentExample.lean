module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang,
"A Finite-Entropy Criterion for the Entropic Conditional Central Limit Theorem",
arXiv:2608.30579 (v1), https://arxiv.org/abs/2608.30579.
Original paper copyright (c) 2026 Tong Ye, Liu-Quan Yao, Shuai Yuan, Guanghui Wang, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by or affiliation with the original
authors or copyright holders is implied. See Papers/arxiv-2608.30579/README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2608_30579.ConditionalKernels
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi

/-!
# State-Dependent Non-Gaussian Noise Example

Explicit construction and verification of the state-dependent non-Gaussian noise model in
Example 2.4 (`\label{ex:state-dependent-noise}`) of `arXiv:2608.30579v1` on canonical `Mathlib`
and `TauCeti` distribution carriers:

- Single-step state $\eta_i \sim \mathrm{Bernoulli}(1/2)$ via Mathlib's
  `ProbabilityTheory.bernoulliMeasure false true ⟨1 / 2, by norm_num⟩`.
- Conditional noise kernel `stateNoiseKernel : Kernel Bool ℝ` sending `false` (`0`) to
  `TauCeti.Probability.uniformMeasure (-1) 1` and `true` (`1`) to
  `TauCeti.Probability.uniformMeasure (-2) 2`.
- Infinite i.i.d. sequence space `StateNoiseOmega := ℕ → Bool × ℝ` equipped with product
  probability law
  `stateNoiseProb := Measure.infinitePi (fun _ ↦ stateNoiseStepMeasure)`.
- Exact computations of conditional distributions, absolute continuity, second-moment
  integrability, conditional variances $\mathrm{Var}(\xi \mid \eta = 0) = 1/3$,
  $\mathrm{Var}(\xi \mid \eta = 1) = 4/3$,
  $\sigma^2 = \mathbb{E}\mathrm{Var}(\xi \mid \eta) = 5/6$, and conditional differential
  entropies $h(\xi \mid \eta = 0) = \log 2$, $h(\xi \mid \eta = 1) = \log 4$, and
  $h_1 = \mathbb{E}h(\xi \mid \eta) = \frac{3}{2}\log 2 > -\infty$ under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2608.30579».stateNoiseKernel`,
  `Papers.«arxiv-2608.30579».stateNoiseStepMeasure`, `Papers.«arxiv-2608.30579».StateNoiseOmega`,
  `Papers.«arxiv-2608.30579».stateNoiseProb`, `Papers.«arxiv-2608.30579».stateNoiseEta`,
  `Papers.«arxiv-2608.30579».stateNoiseXi`.
- `Papers.«arxiv-2608.30579».isProbabilityMeasure_stateNoiseProb`,
  `Papers.«arxiv-2608.30579».iIndepFun_stateNoise`,
  `Papers.«arxiv-2608.30579».map_stateNoise_eq`,
  `Papers.«arxiv-2608.30579».condDistrib_stateNoise_ae`.
- `Papers.«arxiv-2608.30579».stateNoiseKernel_absolutelyContinuous`,
  `Papers.«arxiv-2608.30579».memLp_id_two_stateNoiseKernel`,
  `Papers.«arxiv-2608.30579».variance_stateNoiseKernel_false`,
  `Papers.«arxiv-2608.30579».variance_stateNoiseKernel_true`,
  `Papers.«arxiv-2608.30579».condVarianceRV_stateNoise`.
- `Papers.«arxiv-2608.30579».diffEntropy_stateNoiseKernel_false`,
  `Papers.«arxiv-2608.30579».diffEntropy_stateNoiseKernel_true`,
  `Papers.«arxiv-2608.30579».condDiffEntropyRV_stateNoise`,
  `Papers.«arxiv-2608.30579».bot_lt_condDiffEntropyRV_stateNoise`.

## Source correspondence

- `finite_entropy_cclt_arxiv.tex` (`arXiv:2608.30579v1`):
  - Section 2, Example 2.4 (`\label{ex:state-dependent-noise}`), lines 197–225.
-/

public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2608_30579

/-! ### State-dependent noise model definitions -/

section ModelDefinitions

/-- Conditional noise kernel `stateNoiseKernel : Kernel Bool ℝ` sending `false` (`0`) to
`TauCeti.Probability.uniformMeasure (-1) 1` and `true` (`1`) to
`TauCeti.Probability.uniformMeasure (-2) 2`. -/
@[expose] noncomputable def stateNoiseKernel : Kernel Bool ℝ where
  toFun b := bif b then TauCeti.Probability.uniformMeasure (-2) 2
    else TauCeti.Probability.uniformMeasure (-1) 1
  measurable' := measurable_of_countable _

/-- Evaluation of `stateNoiseKernel` at `false` (`0`): `Unif(-1, 1)`. -/
@[simp]
lemma stateNoiseKernel_false :
    stateNoiseKernel false = TauCeti.Probability.uniformMeasure (-1) 1 :=
  rfl

/-- Evaluation of `stateNoiseKernel` at `true` (`1`): `Unif(-2, 2)`. -/
@[simp]
lemma stateNoiseKernel_true :
    stateNoiseKernel true = TauCeti.Probability.uniformMeasure (-2) 2 :=
  rfl

/-- `stateNoiseKernel` is a Markov kernel. -/
instance isMarkovKernel_stateNoiseKernel : IsMarkovKernel stateNoiseKernel where
  isProbabilityMeasure b := by
    cases b
    · rw [stateNoiseKernel_false]
      exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
    · rw [stateNoiseKernel_true]
      exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)

/-- Single-step joint distribution
`bernoulliMeasure false true ⟨1 / 2, _⟩ ⊗ₘ stateNoiseKernel` on `Bool × ℝ`. -/
@[expose] noncomputable def stateNoiseStepMeasure : Measure (Bool × ℝ) :=
  bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ ⊗ₘ stateNoiseKernel

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».stateNoiseStepMeasure`. -/
lemma stateNoiseStepMeasure_def :
    stateNoiseStepMeasure =
      bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ ⊗ₘ stateNoiseKernel :=
  rfl

/-- `stateNoiseStepMeasure` is a probability measure on `Bool × ℝ`. -/
instance isProbabilityMeasure_stateNoiseStepMeasure :
    IsProbabilityMeasure stateNoiseStepMeasure := by
  rw [stateNoiseStepMeasure_def]
  infer_instance

/-- Sample space `ℕ → Bool × ℝ` for the i.i.d. state-dependent noise sequence. -/
abbrev StateNoiseOmega : Type := ℕ → Bool × ℝ

/-- Infinite i.i.d. product probability measure on `StateNoiseOmega`. -/
@[expose] noncomputable def stateNoiseProb : Measure StateNoiseOmega :=
  Measure.infinitePi (fun _ : ℕ ↦ stateNoiseStepMeasure)

/-- Definitional unfolding of `Papers.«arxiv-2608.30579».stateNoiseProb`. -/
lemma stateNoiseProb_def :
    stateNoiseProb = Measure.infinitePi (fun _ : ℕ ↦ stateNoiseStepMeasure) :=
  rfl

/-- `i`-th state variable `η_i : StateNoiseOmega → Bool`. -/
@[expose] def stateNoiseEta (i : ℕ) (ω : StateNoiseOmega) : Bool := (ω i).1

/-- `i`-th noise variable `ξ_i : StateNoiseOmega → ℝ`. -/
@[expose] def stateNoiseXi (i : ℕ) (ω : StateNoiseOmega) : ℝ := (ω i).2

/-- Definitional evaluation of `stateNoiseEta`. -/
@[simp]
lemma stateNoiseEta_apply (i : ℕ) (ω : StateNoiseOmega) : stateNoiseEta i ω = (ω i).1 := rfl

/-- Definitional evaluation of `stateNoiseXi`. -/
@[simp]
lemma stateNoiseXi_apply (i : ℕ) (ω : StateNoiseOmega) : stateNoiseXi i ω = (ω i).2 := rfl

end ModelDefinitions

/-! ### Independence, stationarity, and conditional distribution -/

section JointAndConditionalLaws

/-- `stateNoiseProb` is a probability measure on `StateNoiseOmega`. -/
instance isProbabilityMeasure_stateNoiseProb : IsProbabilityMeasure stateNoiseProb := by
  rw [stateNoiseProb_def]
  infer_instance

private lemma measurable_stateNoiseEta (i : ℕ) : Measurable (stateNoiseEta i) :=
  measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_stateNoiseXi (i : ℕ) : Measurable (stateNoiseXi i) :=
  measurable_snd.comp (measurable_pi_apply i)

/-- The sequence `(ξ_i, η_i)_{i ∈ ℕ}` is mutually independent under `stateNoiseProb`. -/
theorem iIndepFun_stateNoise :
    iIndepFun (fun i ω ↦ (stateNoiseXi i ω, stateNoiseEta i ω)) stateNoiseProb := by
  rw [stateNoiseProb_def]
  exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ stateNoiseStepMeasure)
    (X := fun _ (p : Bool × ℝ) ↦ (p.2, p.1))
    (fun _ ↦ measurable_snd.prodMk measurable_fst)

/-- Each `(ξ_i, η_i)` has the same joint law as `(ξ_0, η_0)` under `stateNoiseProb`. -/
theorem map_stateNoise_eq (i : ℕ) :
    stateNoiseProb.map (fun ω ↦ (stateNoiseXi i ω, stateNoiseEta i ω)) =
      stateNoiseProb.map (fun ω ↦ (stateNoiseXi 0 ω, stateNoiseEta 0 ω)) := by
  have hstep (k : ℕ) :
      stateNoiseProb.map (fun ω ↦ (stateNoiseXi k ω, stateNoiseEta k ω)) =
        stateNoiseStepMeasure.map Prod.swap := by
    have heval : MeasurePreserving (fun ω : StateNoiseOmega ↦ ω k)
        stateNoiseProb stateNoiseStepMeasure :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stateNoiseStepMeasure) k
    have hcomp :
        (fun ω : StateNoiseOmega ↦ (stateNoiseXi k ω, stateNoiseEta k ω)) =
          Prod.swap ∘ (fun ω : StateNoiseOmega ↦ ω k) :=
      rfl
    rw [hcomp, ← Measure.map_map measurable_swap (measurable_pi_apply k), heval.map_eq]
  rw [hstep i, hstep 0]

private lemma toNNReal_fairHalf_nnreal :
    unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ = (1 / 2 : ℝ≥0) :=
  NNReal.coe_injective (by norm_num [unitInterval.coe_toNNReal])

private lemma toNNReal_symm_fairHalf_nnreal :
    unitInterval.toNNReal (σ ⟨1 / 2, by norm_num⟩) = (1 / 2 : ℝ≥0) :=
  NNReal.coe_injective (by norm_num [unitInterval.coe_toNNReal, unitInterval.coe_symm_eq])

private lemma toNNReal_fairHalf :
    ((unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  rw [toNNReal_fairHalf_nnreal, ENNReal.coe_div (by norm_num), ENNReal.coe_one, ENNReal.coe_two]

private lemma toNNReal_symm_fairHalf :
    ((unitInterval.toNNReal (σ ⟨1 / 2, by norm_num⟩) : ℝ≥0) : ℝ≥0∞) = (1 / 2 : ℝ≥0∞) := by
  rw [toNNReal_symm_fairHalf_nnreal, ENNReal.coe_div (by norm_num), ENNReal.coe_one,
    ENNReal.coe_two]

private lemma fairHalf_smul (x : ℝ≥0∞) :
    unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ • x = (1 / 2 : ℝ≥0∞) * x := by
  change ((unitInterval.toNNReal ⟨1 / 2, by norm_num⟩ : ℝ≥0) : ℝ≥0∞) * x = _
  rw [toNNReal_fairHalf]

private lemma symm_fairHalf_smul (x : ℝ≥0∞) :
    unitInterval.toNNReal (σ ⟨1 / 2, by norm_num⟩) • x = (1 / 2 : ℝ≥0∞) * x := by
  change ((unitInterval.toNNReal (σ ⟨1 / 2, by norm_num⟩) : ℝ≥0) : ℝ≥0∞) * x = _
  rw [toNNReal_symm_fairHalf]

private lemma map_stateNoiseEta_zero :
    stateNoiseProb.map (stateNoiseEta 0) =
      bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ := by
  have heval : MeasurePreserving (fun ω : StateNoiseOmega ↦ ω 0)
      stateNoiseProb stateNoiseStepMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stateNoiseStepMeasure) 0
  have hcomp : stateNoiseEta 0 = Prod.fst ∘ (fun ω : StateNoiseOmega ↦ ω 0) := rfl
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0), heval.map_eq,
    stateNoiseStepMeasure_def, ← Measure.fst]
  exact Measure.fst_compProd _ stateNoiseKernel

private lemma map_stateNoiseEtaXi_zero :
    stateNoiseProb.map (fun ω ↦ (stateNoiseEta 0 ω, stateNoiseXi 0 ω)) =
      bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ ⊗ₘ stateNoiseKernel := by
  have heval : MeasurePreserving (fun ω : StateNoiseOmega ↦ ω 0)
      stateNoiseProb stateNoiseStepMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stateNoiseStepMeasure) 0
  exact heval.map_eq

private lemma bernoulliMeasure_fair_singleton (b : Bool) :
    bernoulliMeasure false true ⟨1 / 2, by norm_num⟩ {b} = 1 / 2 := by
  cases b
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (measurableSet_singleton false)
        (mem_singleton false) (by decide), toNNReal_fairHalf]
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (measurableSet_singleton true)
        (by decide) (mem_singleton true), toNNReal_symm_fairHalf]

private lemma condDistrib_stateNoise_eq :
    condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb = stateNoiseKernel := by
  refine Kernel.ext fun b ↦ Measure.ext fun s hs ↦ ?_
  have hne : stateNoiseProb.map (stateNoiseEta 0) {b} ≠ 0 := by
    rw [map_stateNoiseEta_zero, bernoulliMeasure_fair_singleton]
    norm_num
  rw [condDistrib_apply_of_ne_zero (measurable_stateNoiseEta 0) (measurable_stateNoiseXi 0) b hne s,
    map_stateNoiseEta_zero, bernoulliMeasure_fair_singleton, map_stateNoiseEtaXi_zero,
    Measure.compProd_apply ((measurableSet_singleton b).prod hs)]
  have hlint :
      ∫⁻ y, stateNoiseKernel y (Prod.mk y ⁻¹' ({b} ×ˢ s))
          ∂(bernoulliMeasure false true ⟨1 / 2, by norm_num⟩) =
        (1 / 2 : ℝ≥0∞) * stateNoiseKernel b s := by
    rw [bernoulliMeasure_def, lintegral_add_measure, lintegral_smul_measure,
      lintegral_smul_measure, lintegral_dirac, lintegral_dirac, fairHalf_smul,
      symm_fairHalf_smul]
    cases b <;> simp
  rw [hlint, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-- The regular conditional distribution of `ξ_0` given `η_0` under `stateNoiseProb` is
`(stateNoiseProb.map η_0)`-almost everywhere equal to `stateNoiseKernel`. -/
theorem condDistrib_stateNoise_ae :
    condDistrib (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb =ᵐ[
      stateNoiseProb.map (stateNoiseEta 0)] stateNoiseKernel :=
  EventuallyEq.of_eq (congrArg DFunLike.coe condDistrib_stateNoise_eq)

end JointAndConditionalLaws

/-! ### Conditional regularity, variances, and differential entropies -/

section MomentsAndEntropy

private lemma diffEntropy_uniformMeasure {a b : ℝ} (hab : a < b) :
    diffEntropy (TauCeti.Probability.uniformMeasure a b) = ((Real.log (b - a) : ℝ) : EReal) := by
  have hac : TauCeti.Probability.uniformMeasure a b ≪ volume := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]
    exact Measure.restrict_le_self.absolutelyContinuous.smul_left _
  have hba : 0 < b - a := sub_pos.mpr hab
  have hae_integrand :
      (fun x ↦ ((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal *
        Real.log ((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal) =ᵐ[volume]
      Set.indicator (Set.Ioc a b) (fun _ ↦ (b - a)⁻¹ * Real.log ((b - a)⁻¹)) := by
    filter_upwards [TauCeti.Probability.rnDeriv_uniformMeasure] with x hx
    rw [hx, TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal]
    by_cases hmem : x ∈ Set.Ioc a b
    · rw [ENNReal.toReal_ofReal (by
          rw [TauCeti.Probability.uniformPDFReal_of_mem hmem]; positivity),
        TauCeti.Probability.uniformPDFReal_of_mem hmem, Set.indicator_of_mem hmem]
    · rw [TauCeti.Probability.uniformPDFReal_of_notMem hmem, ENNReal.ofReal_zero,
        ENNReal.toReal_zero, zero_mul, Set.indicator_of_notMem hmem]
  have hint_ind : Integrable
      (Set.indicator (Set.Ioc a b) (fun _ ↦ (b - a)⁻¹ * Real.log ((b - a)⁻¹))) volume :=
    (integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc
  have hint : Integrable
      (fun x ↦ ((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal *
        Real.log ((TauCeti.Probability.uniformMeasure a b).rnDeriv volume x).toReal) volume :=
    hint_ind.congr hae_integrand.symm
  rw [diffEntropy_def, relDiffEntropy_of_integrable hac hint, EReal.coe_eq_coe_iff,
    integral_congr_ae hae_integrand, integral_indicator measurableSet_Ioc, setIntegral_const,
    smul_eq_mul, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal hba.le, Real.log_inv]
  field_simp [hba.ne']

/-- For every state `b : Bool`, `stateNoiseKernel b` is absolutely continuous with respect to
Lebesgue measure. -/
theorem stateNoiseKernel_absolutelyContinuous (b : Bool) : stateNoiseKernel b ≪ volume := by
  cases b
  · rw [stateNoiseKernel_false, TauCeti.Probability.uniformMeasure_eq_smul]
    exact Measure.restrict_le_self.absolutelyContinuous.smul_left _
  · rw [stateNoiseKernel_true, TauCeti.Probability.uniformMeasure_eq_smul]
    exact Measure.restrict_le_self.absolutelyContinuous.smul_left _

/-- For every state `b : Bool`, `id` belongs to `L²(stateNoiseKernel b)`. -/
theorem memLp_id_two_stateNoiseKernel (b : Bool) : MemLp id 2 (stateNoiseKernel b) := by
  cases b
  · rw [stateNoiseKernel_false]
    refine MemLp.of_bound aestronglyMeasurable_id 1
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2⟩
  · rw [stateNoiseKernel_true]
    refine MemLp.of_bound aestronglyMeasurable_id 2
      (TauCeti.Probability.ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs, abs_le]
    exact ⟨hx.1.le, hx.2⟩

/-- Conditional variance in state `false` (`0`): $\mathrm{Var}(\xi \mid \eta = 0) = 1/3$. -/
theorem variance_stateNoiseKernel_false : Var[id; stateNoiseKernel false] = 1 / 3 := by
  rw [stateNoiseKernel_false, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
  norm_num

/-- Conditional variance in state `true` (`1`): $\mathrm{Var}(\xi \mid \eta = 1) = 4/3$. -/
theorem variance_stateNoiseKernel_true : Var[id; stateNoiseKernel true] = 4 / 3 := by
  rw [stateNoiseKernel_true, TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]
  norm_num

/-- Expected conditional variance $\sigma^2 = \mathbb{E}\mathrm{Var}(\xi \mid \eta) = 5/6$. -/
theorem condVarianceRV_stateNoise :
    condVarianceRV (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb = 5 / 6 := by
  rw [condVarianceRV_def, condDistrib_stateNoise_eq, map_stateNoiseEta_zero, condVariance_def,
    integral_bernoulliMeasure, variance_stateNoiseKernel_false, variance_stateNoiseKernel_true]
  norm_num

/-- Conditional differential entropy in state `false` (`0`): $h(\xi \mid \eta = 0) = \log 2$. -/
theorem diffEntropy_stateNoiseKernel_false :
    diffEntropy (stateNoiseKernel false) = ((Real.log 2 : ℝ) : EReal) := by
  rw [stateNoiseKernel_false, diffEntropy_uniformMeasure (by norm_num)]
  norm_num

/-- Conditional differential entropy in state `true` (`1`): $h(\xi \mid \eta = 1) = \log 4$. -/
theorem diffEntropy_stateNoiseKernel_true :
    diffEntropy (stateNoiseKernel true) = ((Real.log 4 : ℝ) : EReal) := by
  rw [stateNoiseKernel_true, diffEntropy_uniformMeasure (by norm_num)]
  norm_num

/-- Expected conditional differential entropy
$h_1 = \mathbb{E}h(\xi \mid \eta) = \frac{3}{2} \log 2$. -/
theorem condDiffEntropyRV_stateNoise :
    condDiffEntropyRV (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb =
      ((3 / 2 * Real.log 2 : ℝ) : EReal) := by
  rw [condDiffEntropyRV_def, condDistrib_stateNoise_eq, map_stateNoiseEta_zero,
    condDiffEntropy_def, erealExpect_def, bernoulliMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac,
    diffEntropy_stateNoiseKernel_false, diffEntropy_stateNoiseKernel_true]
  simp_rw [fairHalf_smul, symm_fairHalf_smul]
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hneg2 : (-(Real.log 2 : EReal)).toENNReal = 0 :=
    EReal.toENNReal_eq_zero_iff.mpr (by exact_mod_cast neg_nonpos.mpr hlog2_nn)
  have hneg4 : (-(Real.log 4 : EReal)).toENNReal = 0 :=
    EReal.toENNReal_eq_zero_iff.mpr (by exact_mod_cast neg_nonpos.mpr hlog4_nn)
  have hpos2 : ((Real.log 2 : ℝ) : EReal).toENNReal = ENNReal.ofReal (Real.log 2) := by
    rw [← Real.coe_toNNReal (Real.log 2) hlog2_nn, ← EReal.coe_nnreal_eq_coe_real,
      EReal.toENNReal_coe, ENNReal.ofReal_coe_nnreal]
  have hpos4 : ((Real.log 4 : ℝ) : EReal).toENNReal = ENNReal.ofReal (Real.log 4) := by
    rw [← Real.coe_toNNReal (Real.log 4) hlog4_nn, ← EReal.coe_nnreal_eq_coe_real,
      EReal.toENNReal_coe, ENNReal.ofReal_coe_nnreal]
  simp only [hneg2, hneg4, hpos2, hpos4, mul_zero, add_zero, EReal.coe_ennreal_zero, sub_zero]
  rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by simp [ENNReal.ofReal_inv_of_pos],
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    EReal.coe_ennreal_ofReal, max_eq_left (by positivity)]
  congr 1
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Finite-entropy condition $h_1 = \mathbb{E}h(\xi \mid \eta) > -\infty$ holds for the
state-dependent noise model. -/
theorem bot_lt_condDiffEntropyRV_stateNoise :
    ⊥ < condDiffEntropyRV (stateNoiseXi 0) (stateNoiseEta 0) stateNoiseProb := by
  rw [condDiffEntropyRV_stateNoise]
  exact EReal.bot_lt_coe _

end MomentsAndEntropy

end Papers.arxiv_2608_30579
