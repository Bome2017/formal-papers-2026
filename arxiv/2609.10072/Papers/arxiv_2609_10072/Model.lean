module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, Ayanava Dasgupta, Naqueeb
   Ahmad Warsi, "Haar-Bayesian Pure-State Prediction under Relative-Entropy Loss:
   Arbitrary-Effect Reduction and Global Optimality", arXiv:2609.10072 (v1),
   https://arxiv.org/abs/2609.10072v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import Mathlib.MeasureTheory.VectorMeasure.Defs
public import Mathlib.Probability.Kernel.Posterior
public import Papers.arxiv_2609_10072.UnitaryHaar

import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.VectorMeasure.Basic
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# General POVMs, Bayesian Kernels, and Input/Output/Joint Averaging

Formalizes general operator-valued measurements (`POVM`) on arbitrary measurable outcome spaces,
conditional outcome kernels, Bayesian posterior kernels, joint input-output laws, frequentist and
Haar-Bayes prediction risks, and the input-fixed / output-fixed / joint averaging identities for
`arXiv:2609.10072v1` (Section 2, Subsections 2.1 and 2.2), under standard Lean axioms.

## Main declarations

- `POVM`, `pushforwardPOVM`, `POVM.ofFinite`, `outcomeMeasure`, `outcomeKernel`, `frequentistRisk`,
  `priorOutcomeMeasure`, `posteriorKernel`, `jointLaw`, `bayesRisk`: general operator-valued
  measurements, Bayesian posteriors, disintegration, and prediction risks.
- `inputFixedAvg`, `outputFixedAvg`, `jointAvg`, `lem_input_output_average_identity`,
  `cor_constant_conditional_values_joint_average`: input-first and output-first averaging
  identities and constant-conditional-value corollaries (`lem:input_output_average_identity`,
  `cor:constant_conditional_values_joint_average`).
- `rePerformance`, `fidelityPerformance`: the relative-entropy and state-fidelity performance
  functions (`eq:procedure_relative_entropy_performance_function`,
  `eq:procedure_fidelity_performance_function`, `eq:procedure_fidelity_pure_output_form`).

## Source correspondence

- `main.tex`: Subsection `subsec:general_model` (L228-279) and
  Subsection `subsec:input_output_joint_averages` (L280-444).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. General POVMs, outcome/posterior kernels, joint law, and prediction risks -/

section POVMModel

/-- A general positive operator-valued measure (POVM) on a measurable space `𝓧` acting on
`Matrix m m ℂ`, defined as a `VectorMeasure` with positive-semidefinite values normalized to `1`
on `Set.univ`. -/
@[ext]
structure POVM (𝓧 : Type*) [MeasurableSpace 𝓧] (m : Type*) [Fintype m] [DecidableEq m] where
  /-- Underlying `Matrix m m ℂ`-valued vector measure. -/
  toVectorMeasure : VectorMeasure 𝓧 (Matrix m m ℂ)
  /-- Positive semidefiniteness on every measurable event. -/
  posSemidef' : ∀ ⦃B : Set 𝓧⦄, MeasurableSet B → (toVectorMeasure B).PosSemidef
  /-- Normalization `M(𝓧) = I`. -/
  univ_eq_one' : toVectorMeasure Set.univ = 1

section BasicPOVM

variable {𝓧 𝓨 m : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [Fintype m] [DecidableEq m]

/-- Coercion of a `POVM` to a set function `Set 𝓧 → Matrix m m ℂ`. -/
instance instCoeFunPOVM : CoeFun (POVM 𝓧 m) (fun _ ↦ Set 𝓧 → Matrix m m ℂ) where
  coe M B := M.toVectorMeasure B

theorem coe_toVectorMeasure (M : POVM 𝓧 m) (B : Set 𝓧) : M.toVectorMeasure B = M B := by rfl

theorem povm_empty (M : POVM 𝓧 m) : M ∅ = 0 := M.toVectorMeasure.empty

@[simp]
theorem povm_univ (M : POVM 𝓧 m) : M Set.univ = 1 := M.univ_eq_one'

theorem povm_posSemidef (M : POVM 𝓧 m) {B : Set 𝓧} (hB : MeasurableSet B) :
    (M B).PosSemidef := M.posSemidef' hB

theorem povm_isHermitian (M : POVM 𝓧 m) {B : Set 𝓧} (hB : MeasurableSet B) :
    (M B).IsHermitian := (povm_posSemidef M hB).isHermitian

theorem povm_not_measurableSet (M : POVM 𝓧 m) {B : Set 𝓧} (hB : ¬MeasurableSet B) :
    M B = 0 := M.toVectorMeasure.not_measurable' hB

theorem povm_m_iUnion (M : POVM 𝓧 m) {f : ℕ → Set 𝓧} (hf : ∀ k, MeasurableSet (f k))
    (hd : Pairwise (Disjoint on f)) : HasSum (fun k ↦ M (f k)) (M (⋃ k, f k)) :=
  M.toVectorMeasure.m_iUnion hf hd

/-- Push-forward `M_T(B) = M(T⁻¹(B))` of a `POVM` along a measurable map `T : 𝓧 → 𝓨`. -/
def pushforwardPOVM (M : POVM 𝓧 m) (T : 𝓧 → 𝓨) (hT : Measurable T) : POVM 𝓨 m where
  toVectorMeasure := M.toVectorMeasure.map T
  posSemidef' _ hB := by
    rw [VectorMeasure.map_apply M.toVectorMeasure hT hB]
    exact M.posSemidef' (hT hB)
  univ_eq_one' := by
    rw [VectorMeasure.map_apply M.toVectorMeasure hT MeasurableSet.univ, Set.preimage_univ,
      M.univ_eq_one']

@[simp]
theorem pushforwardPOVM_apply (M : POVM 𝓧 m) (T : 𝓧 → 𝓨) (hT : Measurable T)
    {B : Set 𝓨} (hB : MeasurableSet B) :
    pushforwardPOVM M T hT B = M (T ⁻¹' B) :=
  VectorMeasure.map_apply M.toVectorMeasure hT hB

/-- Bridge turning a finite-outcome `Matrix.IsPOVM` family `P : κ → Matrix m m ℂ` into a `POVM`
on `κ` equipped with a measurable space in which singletons are measurable. -/
def POVM.ofFinite {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (P : κ → Matrix m m ℂ) (hP : Matrix.IsPOVM P) : POVM κ m where
  toVectorMeasure :=
    { measureOf' := fun B ↦ ∑ k : κ, Set.indicator B (fun _ ↦ P k) k
      empty' := by simp
      not_measurable' := fun B hB ↦ absurd B.toFinite.measurableSet hB
      m_iUnion' := fun f _ hd ↦ by
        refine hasSum_sum fun k _ ↦ ?_
        by_cases hmem : k ∈ ⋃ i, f i
        · obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp hmem
          have hsingle : ∀ i ≠ i₀, Set.indicator (f i) (fun _ ↦ P k) k = 0 := fun i hi ↦
            Set.indicator_of_notMem (Set.disjoint_left.mp (hd hi.symm) hi₀) _
          convert hasSum_single i₀ hsingle using 1
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hi₀]
        · have hzero : ∀ i : ℕ, Set.indicator (f i) (fun _ ↦ P k) k = 0 := fun i ↦
            Set.indicator_of_notMem (fun hi ↦ hmem (Set.mem_iUnion.mpr ⟨i, hi⟩)) _
          simp only [Set.indicator_of_notMem hmem, hzero]
          exact hasSum_zero }
  posSemidef' B _ := by
    refine posSemidef_sum _ fun k _ ↦ ?_
    by_cases hk : k ∈ B
    · rw [Set.indicator_of_mem hk]
      exact (Matrix.isPOVM_iff.mp hP).1 k
    · rw [Set.indicator_of_notMem hk]
      exact Matrix.PosSemidef.zero
  univ_eq_one' := by
    simpa [Set.indicator_univ] using (Matrix.isPOVM_iff.mp hP).2

@[simp]
theorem POVM.ofFinite_apply {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (P : κ → Matrix m m ℂ) (hP : Matrix.IsPOVM P) (B : Set κ) :
    POVM.ofFinite P hP B = ∑ k : κ, Set.indicator B (fun _ ↦ P k) k := by rfl

/-- Born-rule probability measure `B ↦ Tr[ρ M(B)]` induced by a `POVM` `M` and a positive
semidefinite state `ρ`. -/
def outcomeMeasure (M : POVM 𝓧 m) (ρ : Matrix m m ℂ) (hρ : ρ.PosSemidef) : Measure 𝓧 :=
  Measure.ofMeasurable
    (fun B _ ↦ ENNReal.ofReal (RCLike.re (ρ * M B).trace))
    (by simp)
    (fun f hf hd ↦ by
      have hhas := povm_m_iUnion M hf hd
      let L : Matrix m m ℂ →+ ℝ :=
        { toFun := fun A ↦ RCLike.re (ρ * A).trace
          map_zero' := by simp
          map_add' := fun A B ↦ by simp [mul_add, Matrix.trace_add] }
      have hL_cont : Continuous L :=
        Complex.continuous_re.comp (Continuous.matrix_trace (continuous_const.mul continuous_id))
      have hsumR : HasSum (fun k ↦ RCLike.re (ρ * M (f k)).trace)
          (RCLike.re (ρ * M (⋃ k, f k)).trace) :=
        hhas.map L hL_cont
      have hnn : ∀ k, 0 ≤ RCLike.re (ρ * M (f k)).trace :=
        fun k ↦ re_trace_mul_posSemidef_nonneg hρ (povm_posSemidef M (hf k))
      rw [← hsumR.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hnn hsumR.summable])

@[simp]
theorem outcomeMeasure_apply (M : POVM 𝓧 m) (ρ : Matrix m m ℂ) (hρ : ρ.PosSemidef)
    {B : Set 𝓧} (hB : MeasurableSet B) :
    outcomeMeasure M ρ hρ B = ENNReal.ofReal (RCLike.re (ρ * M B).trace) :=
  Measure.ofMeasurable_apply _ hB

theorem isProbabilityMeasure_outcomeMeasure (M : POVM 𝓧 m) {ρ : Matrix m m ℂ}
    (hρ : ρ.IsDensityMatrix) : IsProbabilityMeasure (outcomeMeasure M ρ hρ.posSemidef) where
  measure_univ := by
    rw [outcomeMeasure_apply M ρ hρ.posSemidef MeasurableSet.univ, povm_univ, mul_one,
      hρ.re_trace, ENNReal.ofReal_one]

theorem outcomeMeasure_pushforwardPOVM (M : POVM 𝓧 m) (T : 𝓧 → 𝓨) (hT : Measurable T)
    (ρ : Matrix m m ℂ) (hρ : ρ.PosSemidef) :
    outcomeMeasure (pushforwardPOVM M T hT) ρ hρ = (outcomeMeasure M ρ hρ).map T := by
  ext B hB
  rw [outcomeMeasure_apply _ _ _ hB, Measure.map_apply hT hB,
    outcomeMeasure_apply _ _ _ (hT hB), pushforwardPOVM_apply M T hT hB]

end BasicPOVM

section PureStateBayesianModel

variable {ι 𝓧 𝓨 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧] [MeasurableSpace 𝓨]

/-- Conditional outcome Markov kernel `p_M(· | φ)` on `𝓧` induced by measuring `n` copies of
`ρ_φ` with `M : POVM 𝓧 (Fin n → ι)`. -/
def outcomeKernel (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Kernel (ℙ ℂ (ι → ℂ)) 𝓧 where
  toFun φ := outcomeMeasure M (nCopyPureState n φ) (nCopyPureState_posSemidef n φ)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB ↦ ?_
    simp only [outcomeMeasure_apply M _ _ hB]
    refine ENNReal.measurable_ofReal.comp ?_
    refine Complex.continuous_re.measurable.comp ?_
    exact (Continuous.matrix_trace ((continuous_nCopyPureState n).mul continuous_const)).measurable

theorem outcomeKernel_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (φ : ℙ ℂ (ι → ℂ)) :
    outcomeKernel n M φ =
      outcomeMeasure M (nCopyPureState n φ) (nCopyPureState_posSemidef n φ) := by rfl

@[simp]
theorem outcomeKernel_apply_set (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (φ : ℙ ℂ (ι → ℂ))
    {B : Set 𝓧} (hB : MeasurableSet B) :
    outcomeKernel n M φ B = ENNReal.ofReal (RCLike.re (nCopyPureState n φ * M B).trace) :=
  outcomeMeasure_apply M (nCopyPureState n φ) (nCopyPureState_posSemidef n φ) hB

scoped instance isMarkovKernel_outcomeKernel (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    IsMarkovKernel (outcomeKernel n M) where
  isProbabilityMeasure φ :=
    isProbabilityMeasure_outcomeMeasure M (nCopyPureState_isDensityMatrix n φ)

theorem outcomeKernel_pushforwardPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (T : 𝓧 → 𝓨)
    (hT : Measurable T) :
    outcomeKernel n (pushforwardPOVM M T hT) = (outcomeKernel n M).map T := by
  ext φ B hB
  rw [Kernel.map_apply' _ hT _ hB, outcomeKernel_def, outcomeKernel_def,
    outcomeMeasure_pushforwardPOVM M T hT _ _, Measure.map_apply hT hB]

/-- Frequentist relative-entropy prediction risk `R_φ(M, σ) : ℝ≥0∞` at true pure ray `φ`. -/
def frequentistRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (σ : 𝓧 → DensityState ι)
    (φ : ℙ ℂ (ι → ℂ)) : ℝ≥0∞ :=
  ∫⁻ x, reLoss φ (σ x) ∂outcomeKernel n M φ

theorem frequentistRisk_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (σ : 𝓧 → DensityState ι)
    (φ : ℙ ℂ (ι → ℂ)) :
    frequentistRisk n M σ φ = ∫⁻ x, reLoss φ (σ x) ∂outcomeKernel n M φ := by rfl

theorem measurable_frequentistRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {σ : 𝓧 → DensityState ι}
    (hσ : Measurable σ) : Measurable (frequentistRisk n M σ) := by
  have hf : Measurable (fun p : ℙ ℂ (ι → ℂ) × 𝓧 ↦ reLoss p.1 (σ p.2)) :=
    measurable_reLoss.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  exact hf.lintegral_kernel_prod_right'

variable [Nonempty ι]

/-- Prior-predictive marginal outcome distribution `p_M = (outcomeKernel n M) ∘ₘ ν` on `𝓧`. -/
def priorOutcomeMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Measure 𝓧 :=
  outcomeKernel n M ∘ₘ haarPureStateMeasure (ι := ι)

theorem priorOutcomeMeasure_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    priorOutcomeMeasure n M = outcomeKernel n M ∘ₘ haarPureStateMeasure (ι := ι) := by rfl

scoped instance isProbabilityMeasure_priorOutcomeMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    IsProbabilityMeasure (priorOutcomeMeasure n M) := by
  rw [priorOutcomeMeasure_def]
  infer_instance

theorem priorOutcomeMeasure_apply (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) {B : Set 𝓧}
    (hB : MeasurableSet B) :
    priorOutcomeMeasure n M B =
      ∫⁻ φ, outcomeKernel n M φ B ∂haarPureStateMeasure (ι := ι) := by
  rw [priorOutcomeMeasure_def, Measure.bind_apply hB (Kernel.measurable _).aemeasurable]

theorem priorOutcomeMeasure_pushforwardPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (T : 𝓧 → 𝓨)
    (hT : Measurable T) :
    priorOutcomeMeasure n (pushforwardPOVM M T hT) = (priorOutcomeMeasure n M).map T := by
  rw [priorOutcomeMeasure_def, priorOutcomeMeasure_def, outcomeKernel_pushforwardPOVM,
    Measure.map_comp _ _ hT]

/-- Bayesian posterior Markov kernel `π_M = (outcomeKernel n M)†ν : Kernel 𝓧 (ℙ ℂ (ι → ℂ))`. -/
def posteriorKernel (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Kernel 𝓧 (ℙ ℂ (ι → ℂ)) :=
  (outcomeKernel n M)†(haarPureStateMeasure (ι := ι))

theorem posteriorKernel_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    posteriorKernel n M = (outcomeKernel n M)†(haarPureStateMeasure (ι := ι)) := by rfl

scoped instance isMarkovKernel_posteriorKernel (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    IsMarkovKernel (posteriorKernel n M) := by
  rw [posteriorKernel_def]
  infer_instance

/-- Joint input-output probability measure `J_M = ν ⊗ₘ p_M(· | φ)` on `ℙ ℂ (ι → ℂ) × 𝓧`. -/
def jointLaw (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) : Measure (ℙ ℂ (ι → ℂ) × 𝓧) :=
  haarPureStateMeasure (ι := ι) ⊗ₘ outcomeKernel n M

theorem jointLaw_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    jointLaw n M = haarPureStateMeasure (ι := ι) ⊗ₘ outcomeKernel n M := by rfl

scoped instance isProbabilityMeasure_jointLaw (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    IsProbabilityMeasure (jointLaw n M) := by
  rw [jointLaw_def]
  infer_instance

/-- Disintegration identity `(p_M ⊗ₘ π_M) = (J_M).map Prod.swap`. -/
theorem compProd_priorOutcomeMeasure_posteriorKernel (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) :
    priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M = (jointLaw n M).map Prod.swap := by
  rw [priorOutcomeMeasure_def, posteriorKernel_def, jointLaw_def, compProd_posterior_eq_map_swap]

/-- Tonelli disintegration for nonnegative measurable integrands on `ℙ ℂ (ι → ℂ) × 𝓧`. -/
theorem lintegral_jointLaw_eq_output_first (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {f : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ z, f z ∂jointLaw n M =
      ∫⁻ x, ∫⁻ φ, f (φ, x) ∂posteriorKernel n M x ∂priorOutcomeMeasure n M := by
  have hswap : ∫⁻ w, f w.swap ∂(jointLaw n M).map Prod.swap = ∫⁻ z, f z ∂jointLaw n M := by
    simpa using lintegral_map (f := fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ f w.swap)
      (hf.comp measurable_swap) measurable_swap
  rw [← hswap, ← compProd_priorOutcomeMeasure_posteriorKernel,
    Measure.lintegral_compProd (f := fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ f w.swap)
      (hf.comp measurable_swap)]
  rfl

/-- Haar-Bayes relative-entropy prediction risk `R(M, σ) : ℝ≥0∞`. -/
def bayesRisk (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (σ : 𝓧 → DensityState ι) : ℝ≥0∞ :=
  ∫⁻ φ, frequentistRisk n M σ φ ∂haarPureStateMeasure (ι := ι)

theorem bayesRisk_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (σ : 𝓧 → DensityState ι) :
    bayesRisk n M σ = ∫⁻ φ, frequentistRisk n M σ φ ∂haarPureStateMeasure (ι := ι) := by rfl

/-- Joint-law representation of `bayesRisk`. -/
theorem bayesRisk_eq_lintegral_jointLaw (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    bayesRisk n M σ = ∫⁻ z, reLoss z.1 (σ z.2) ∂jointLaw n M := by
  have hf : Measurable (fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ reLoss z.1 (σ z.2)) :=
    measurable_reLoss.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  rw [bayesRisk_def, jointLaw_def, Measure.lintegral_compProd hf]
  rfl

/-- Posterior disintegration representation of `bayesRisk` (`main.tex` L270-277). -/
theorem bayesRisk_eq_lintegral_priorOutcomeMeasure (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    bayesRisk n M σ =
      ∫⁻ x, ∫⁻ φ, reLoss φ (σ x) ∂posteriorKernel n M x ∂priorOutcomeMeasure n M := by
  have hf : Measurable (fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ reLoss z.1 (σ z.2)) :=
    measurable_reLoss.comp (measurable_fst.prodMk (hσ.comp measurable_snd))
  rw [bayesRisk_eq_lintegral_jointLaw n M hσ, lintegral_jointLaw_eq_output_first n M hf]

end PureStateBayesianModel

end POVMModel

/-! ### 2. Input-fixed, output-fixed, and joint averages (Subsection 2.2) -/

section InputOutputJointAverages

section Averages

variable {ι 𝓧 : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧]

/-- Input-fixed conditional average `H_P^{in}(φ) = ∫ h(φ, y) Q_P(dy | φ)`
(`main.tex` eq. `eq:procedure_input_fixed_value`, L328). -/
def inputFixedAvg (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ)
    (φ : ℙ ℂ (ι → ℂ)) : ℝ :=
  ∫ y, h (φ, y) ∂outcomeKernel n M φ

theorem inputFixedAvg_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ)
    (φ : ℙ ℂ (ι → ℂ)) :
    inputFixedAvg n M h φ = ∫ y, h (φ, y) ∂outcomeKernel n M φ := by rfl

variable [Nonempty ι]

/-- Output-fixed posterior conditional average `H_P^{out}(y) = ∫ h(φ, y) π_P(dφ | y)`
(`main.tex` eq. `eq:procedure_output_fixed_value`, L335). -/
def outputFixedAvg (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ) (y : 𝓧) : ℝ :=
  ∫ φ, h (φ, y) ∂posteriorKernel n M y

theorem outputFixedAvg_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ)
    (y : 𝓧) :
    outputFixedAvg n M h y = ∫ φ, h (φ, y) ∂posteriorKernel n M y := by rfl

/-- Joint average `H_P^{joint} = ∬ h(φ, y) J_P(dφ, dy)`
(`main.tex` eq. `eq:procedure_joint_average_value`, L342). -/
def jointAvg (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ) : ℝ :=
  ∫ z, h z ∂jointLaw n M

theorem jointAvg_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ) :
    jointAvg n M h = ∫ z, h z ∂jointLaw n M := by rfl

/-- **Lemma (Input-first and output-first averaging)** (`lem:input_output_average_identity`,
`main.tex` L351-378): for every `J_M`-integrable real function `h`, the joint average equals both
the Haar average of `inputFixedAvg` and the outcome-marginal average of `outputFixedAvg`. -/
theorem lem_input_output_average_identity (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ} (hh : Integrable h (jointLaw n M)) :
    jointAvg n M h = ∫ φ, inputFixedAvg n M h φ ∂haarPureStateMeasure (ι := ι) ∧
      jointAvg n M h = ∫ y, outputFixedAvg n M h y ∂priorOutcomeMeasure n M := by
  constructor
  · rw [jointAvg_def, jointLaw_def]
    have hh' : Integrable h (haarPureStateMeasure (ι := ι) ⊗ₘ outcomeKernel n M) := by
      rwa [← jointLaw_def]
    exact Measure.integral_compProd hh'
  · have hswap_eq : Measure.map MeasurableEquiv.prodComm (jointLaw n M) =
        priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M := by
      change (jointLaw n M).map Prod.swap = _
      exact (compProd_priorOutcomeMeasure_posteriorKernel n M).symm
    have hswap_int : Integrable (fun w : 𝓧 × ℙ ℂ (ι → ℂ) ↦ h w.swap)
        (priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M) := by
      rw [← hswap_eq, integrable_map_equiv]
      exact hh
    have hswap_val : ∫ w, h w.swap ∂(priorOutcomeMeasure n M ⊗ₘ posteriorKernel n M) =
        jointAvg n M h := by
      rw [← hswap_eq, integral_map_equiv, jointAvg_def]
      rfl
    rw [← hswap_val, Measure.integral_compProd hswap_int]
    rfl

/-- Expanded Fubini disintegration identity (`eq:input_first_output_first_expanded`,
`main.tex` L366-375). -/
theorem input_first_eq_output_first (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ} (hh : Integrable h (jointLaw n M)) :
    ∫ φ, (∫ y, h (φ, y) ∂outcomeKernel n M φ) ∂haarPureStateMeasure (ι := ι) =
      ∫ y, (∫ φ, h (φ, y) ∂posteriorKernel n M y) ∂priorOutcomeMeasure n M := by
  obtain ⟨h1, h2⟩ := lem_input_output_average_identity n M hh
  exact h1.symm.trans h2

/-- Input-constant branch of Corollary `cor:constant_conditional_values_joint_average`
(`main.tex` L390-391). -/
theorem jointAvg_eq_of_inputFixedAvg_const (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ} (hh : Integrable h (jointLaw n M)) {c : ℝ}
    (hc : ∀ φ, inputFixedAvg n M h φ = c) :
    jointAvg n M h = c := by
  rw [(lem_input_output_average_identity n M hh).1]
  simp [hc]

/-- Output-constant branch of Corollary `cor:constant_conditional_values_joint_average`
(`main.tex` L391-393). -/
theorem jointAvg_eq_of_outputFixedAvg_const (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ} (hh : Integrable h (jointLaw n M)) {c : ℝ}
    (hc : ∀ᵐ y ∂priorOutcomeMeasure n M, outputFixedAvg n M h y = c) :
    jointAvg n M h = c := by
  rw [(lem_input_output_average_identity n M hh).2, integral_congr_ae hc]
  simp

/-- **Corollary (Constant conditional values)** (`cor:constant_conditional_values_joint_average`,
`main.tex` L388-403): when `inputFixedAvg` and `outputFixedAvg` are constant, both common values
coincide with `jointAvg`. -/
theorem cor_constant_conditional_values_joint_average (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    {h : ℙ ℂ (ι → ℂ) × 𝓧 → ℝ} (hh : Integrable h (jointLaw n M)) {cIn cOut : ℝ}
    (hIn : ∀ φ, inputFixedAvg n M h φ = cIn) (hOut : ∀ y, outputFixedAvg n M h y = cOut) :
    cIn = jointAvg n M h ∧ jointAvg n M h = cOut :=
  ⟨(jointAvg_eq_of_inputFixedAvg_const n M hh hIn).symm,
    jointAvg_eq_of_outputFixedAvg_const n M hh (Filter.Eventually.of_forall hOut)⟩

end Averages

section PerformanceFunctions

variable {ι 𝓧 : Type*} [Fintype ι]

/-- Relative-entropy performance function `h_P^{RE}(φ, y) = D(ρ_φ ‖ σ(y))`
(`main.tex` eq. `eq:procedure_relative_entropy_performance_function`, L420). -/
def rePerformance [DecidableEq ι] (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) : ℝ≥0∞ :=
  reLoss z.1 (σ z.2)

theorem rePerformance_def [DecidableEq ι] (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) :
    rePerformance σ z = reLoss z.1 (σ z.2) := by rfl

/-- Fidelity performance function `h_P^{fid}(φ, y) = Tr[ρ_φ σ(y)]`
(`main.tex` eq. `eq:procedure_fidelity_performance_function`, L427). -/
def fidelityPerformance (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) : ℝ :=
  RCLike.re (pureState z.1 * (σ z.2 : Matrix ι ι ℂ)).trace

theorem fidelityPerformance_def (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) :
    fidelityPerformance σ z = RCLike.re (pureState z.1 * (σ z.2 : Matrix ι ι ℂ)).trace := by rfl

/-- Pure-output specialization `h_P^{fid}(φ, y) = f(φ, ψ(y)) = |⟨ψ(y) | φ⟩|²`
(`main.tex` eq. `eq:procedure_fidelity_pure_output_form`, L435). -/
theorem fidelityPerformance_pureDensityState (ψ : 𝓧 → ℙ ℂ (ι → ℂ)) (φ : ℙ ℂ (ι → ℂ)) (y : 𝓧) :
    fidelityPerformance (fun y' ↦ pureDensityState (ψ y')) (φ, y) = pureFidelity φ (ψ y) := by
  rw [fidelityPerformance_def, coe_pureDensityState, pureFidelity_def]

theorem fidelityPerformance_nonneg (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) :
    0 ≤ fidelityPerformance σ z :=
  re_trace_mul_posSemidef_nonneg (pureState_posSemidef z.1) (σ z.2).2.posSemidef

theorem fidelityPerformance_le_one (σ : 𝓧 → DensityState ι) (z : ℙ ℂ (ι → ℂ) × 𝓧) :
    fidelityPerformance σ z ≤ 1 := by
  classical
  let Q : Matrix ι ι ℂ := 1 - pureState z.1
  have hQ_psd : Q.PosSemidef := by
    have hEq : Qᴴ * Q = Q := by
      simp [Q, (pureState_isHermitian z.1).eq, mul_sub, sub_mul, pureState_mul_self]
    rw [← hEq]
    exact Matrix.posSemidef_conjTranspose_mul_self Q
  have hnn := re_trace_mul_posSemidef_nonneg hQ_psd (σ z.2).2.posSemidef
  have htr : RCLike.re (Q * (σ z.2 : Matrix ι ι ℂ)).trace = 1 - fidelityPerformance σ z := by
    simp [Q, sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm (pureState z.1),
      fidelityPerformance_def, (σ z.2).2.trace]
  linarith

theorem measurable_fidelityPerformance [MeasurableSpace 𝓧] {σ : 𝓧 → DensityState ι}
    (hσ : Measurable σ) : Measurable (fidelityPerformance σ) := by
  have heq : fidelityPerformance σ =
      fun z : ℙ ℂ (ι → ℂ) × 𝓧 ↦ RCLike.re (pureState z.1 * (σ z.2 : Matrix ι ι ℂ)).trace :=
    funext (fidelityPerformance_def σ)
  rw [heq]
  have htr : Measurable (fun A : Matrix ι ι ℂ ↦ RCLike.re A.trace) :=
    (Complex.continuous_re.comp (Continuous.matrix_trace continuous_id)).measurable
  exact htr.comp ((measurable_pureState.comp measurable_fst).mul
    (measurable_subtype_coe.comp (hσ.comp measurable_snd)))

theorem integrable_fidelityPerformance [MeasurableSpace 𝓧] {μ : Measure (ℙ ℂ (ι → ℂ) × 𝓧)}
    [IsFiniteMeasure μ] {σ : 𝓧 → DensityState ι} (hσ : Measurable σ) :
    Integrable (fidelityPerformance σ) μ := by
  refine Integrable.of_bound (measurable_fidelityPerformance hσ).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (fidelityPerformance_nonneg σ z)]
  exact fidelityPerformance_le_one σ z

end PerformanceFunctions

end InputOutputJointAverages

end Papers.arxiv_2609_10072
