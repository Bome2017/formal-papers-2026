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

public import PaperLib.InformationTheory.QuantumEntropy.Bipartite
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2609_10072.PosteriorBayes

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Data.Matrix.PEquiv
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Covariant Decision Reduction, Expected-State Depolarization, and Coarse-Graining

Formalizes the Hunt--Stein covariant decision-POVM reduction (Subsection 3.2), the depolarizing
representation of expected covariant decisions, and coarse-graining risk increase and purity loss
(Subsection 3.3) for `arXiv:2609.10072v1`, under standard Lean axioms.

## Main declarations

- `DecisionPOVM`, `pushforwardDecisionPOVM`, `decisionFrequentistRisk`, `decisionBayesRisk`,
  `decisionWorstCaseRisk`, `IsCovariantDecisionPOVM`, `rotatedDecisionPOVM`,
  `haarAveragedDecisionPOVM`, `thm_covariant_reduction`: covariant decision POVMs, Haar averaging,
  constant-risk property, and Bayes/minimax reduction (`thm:covariant_reduction`).

## Source correspondence

- `main.tex`: Subsection `subsec:covariant_povm_reduction`
  (L655-895) and Subsection `subsec:covariant_expected_decision` (L899-1227).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Matrix MeasureTheory ProbabilityTheory Topology Filter
open scoped ENNReal Kronecker ComplexOrder InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2609_10072

/-! ### 1. Hunt--Stein reduction to covariant decision procedures (Subsection 3.2) -/

section CovariantDecisionReduction

section BasicDecisionPOVM

/-- A decision POVM on the single-copy density-state space `DensityState ι` (`main.tex` L699). -/
abbrev DecisionPOVM (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] :=
  POVM (DensityState ι) (Fin n → ι)

variable {𝓧 ι : Type*} [MeasurableSpace 𝓧] [Fintype ι] [DecidableEq ι]

/-- Push-forward `N(B) = M(σ⁻¹(B))` turning a measurement `M` and measurable rule `σ` into a
`DecisionPOVM` (`main.tex` L702-707). -/
def pushforwardDecisionPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι)) (σ : 𝓧 → DensityState ι)
    (hσ : Measurable σ) : DecisionPOVM n ι :=
  pushforwardPOVM M σ hσ

theorem pushforwardDecisionPOVM_def (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) :
    pushforwardDecisionPOVM n M σ hσ = pushforwardPOVM M σ hσ := by rfl

@[simp]
theorem pushforwardDecisionPOVM_apply (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) {B : Set (DensityState ι)}
    (hB : MeasurableSet B) :
    pushforwardDecisionPOVM n M σ hσ B = M (σ ⁻¹' B) :=
  pushforwardPOVM_apply M σ hσ hB

/-- Frequentist relative-entropy risk `R_φ(N)` of a decision POVM `N` (`main.tex` L711-720). -/
def decisionFrequentistRisk (n : ℕ) (N : DecisionPOVM n ι) (φ : ℙ ℂ (ι → ℂ)) : ℝ≥0∞ :=
  frequentistRisk n N id φ

theorem decisionFrequentistRisk_def (n : ℕ) (N : DecisionPOVM n ι) (φ : ℙ ℂ (ι → ℂ)) :
    decisionFrequentistRisk n N φ = frequentistRisk n N id φ := by rfl

theorem frequentistRisk_pushforwardDecisionPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) (φ : ℙ ℂ (ι → ℂ)) :
    frequentistRisk n (pushforwardDecisionPOVM n M σ hσ) id φ = frequentistRisk n M σ φ := by
  rw [frequentistRisk_def, frequentistRisk_def, pushforwardDecisionPOVM_def,
    outcomeKernel_pushforwardPOVM, Kernel.map_apply _ hσ]
  have hmeas : Measurable (fun ω : DensityState ι ↦ reLoss φ ω) :=
    measurable_reLoss.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ x, reLoss φ x ∂((outcomeKernel n M φ).map σ) = _
  rw [lintegral_map hmeas hσ]

theorem decisionFrequentistRisk_pushforwardDecisionPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) (φ : ℙ ℂ (ι → ℂ)) :
    decisionFrequentistRisk n (pushforwardDecisionPOVM n M σ hσ) φ =
      frequentistRisk n M σ φ :=
  frequentistRisk_pushforwardDecisionPOVM n M σ hσ φ

/-- Worst-case frequentist risk `R_max(N) = sup_φ R_φ(N)` (`main.tex` L727). -/
def decisionWorstCaseRisk (n : ℕ) (N : DecisionPOVM n ι) : ℝ≥0∞ :=
  ⨆ φ : ℙ ℂ (ι → ℂ), decisionFrequentistRisk n N φ

theorem decisionWorstCaseRisk_def (n : ℕ) (N : DecisionPOVM n ι) :
    decisionWorstCaseRisk n N = ⨆ φ : ℙ ℂ (ι → ℂ), decisionFrequentistRisk n N φ := by rfl

theorem decisionFrequentistRisk_le_decisionWorstCaseRisk (n : ℕ) (N : DecisionPOVM n ι)
    (φ : ℙ ℂ (ι → ℂ)) :
    decisionFrequentistRisk n N φ ≤ decisionWorstCaseRisk n N :=
  le_iSup (fun ψ ↦ decisionFrequentistRisk n N ψ) φ

variable [Nonempty ι]

/-- Haar-Bayes risk `R_{μ_Θ}(N)` of a decision POVM `N` (`main.tex` L722-725). -/
def decisionBayesRisk (n : ℕ) (N : DecisionPOVM n ι) : ℝ≥0∞ :=
  bayesRisk n N id

theorem decisionBayesRisk_def (n : ℕ) (N : DecisionPOVM n ι) :
    decisionBayesRisk n N = bayesRisk n N id := by rfl

theorem bayesRisk_pushforwardDecisionPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) :
    bayesRisk n (pushforwardDecisionPOVM n M σ hσ) id = bayesRisk n M σ := by
  simp only [bayesRisk_def, frequentistRisk_pushforwardDecisionPOVM]

theorem decisionBayesRisk_pushforwardDecisionPOVM (n : ℕ) (M : POVM 𝓧 (Fin n → ι))
    (σ : 𝓧 → DensityState ι) (hσ : Measurable σ) :
    decisionBayesRisk n (pushforwardDecisionPOVM n M σ hσ) = bayesRisk n M σ :=
  bayesRisk_pushforwardDecisionPOVM n M σ hσ

theorem decisionBayesRisk_le_decisionWorstCaseRisk (n : ℕ) (N : DecisionPOVM n ι) :
    decisionBayesRisk n N ≤ decisionWorstCaseRisk n N := by
  rw [decisionBayesRisk_def, bayesRisk_def]
  calc
    ∫⁻ φ, frequentistRisk n N id φ ∂haarPureStateMeasure (ι := ι)
      ≤ ∫⁻ _, decisionWorstCaseRisk n N ∂haarPureStateMeasure (ι := ι) :=
          lintegral_mono fun φ ↦ decisionFrequentistRisk_le_decisionWorstCaseRisk n N φ
    _ = decisionWorstCaseRisk n N := by simp [measure_univ]

end BasicDecisionPOVM

section CovarianceAndHaarAveraging

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma piKronecker_unitary_mul_conjTranspose (n : ℕ) (g : Matrix.unitaryGroup ι ℂ) :
    Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) *
        (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ = 1 := by
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have h1 : (fun _ : Fin n ↦ (g : Matrix ι ι ℂ) * (g : Matrix ι ι ℂ)ᴴ) =
      fun _ : Fin n ↦ (1 : Matrix ι ι ℂ) := by
    ext k a b
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun (Unitary.coe_mul_star_self g) a) b
  rw [h1, Matrix.piKronecker_one]

private lemma piKronecker_unitary_conjTranspose_mul (n : ℕ) (g : Matrix.unitaryGroup ι ℂ) :
    (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
        Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) = 1 := by
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
  have h1 : (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)ᴴ * (g : Matrix ι ι ℂ)) =
      fun _ : Fin n ↦ (1 : Matrix ι ι ℂ) := by
    ext k a b
    simpa [Matrix.star_eq_conjTranspose] using congrFun (congrFun (Unitary.coe_star_mul_self g) a) b
  rw [h1, Matrix.piKronecker_one]

private lemma unitaryDensitySmul_image_eq_preimage (g : Matrix.unitaryGroup ι ℂ)
    (B : Set (DensityState ι)) :
    unitaryDensitySmul g '' B = unitaryDensitySmul g⁻¹ ⁻¹' B := by
  ext σ
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    simpa using hτ
  · intro hσ
    exact ⟨unitaryDensitySmul g⁻¹ σ, hσ, by simp⟩

/-- Covariance condition `N(g B) = U_g^{\otimes n} N(B) U_g^{\otimes n \dagger}` for a
`DecisionPOVM` (`main.tex` L729-736). -/
def IsCovariantDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι) : Prop :=
  ∀ (g : Matrix.unitaryGroup ι ℂ) {B : Set (DensityState ι)}, MeasurableSet B →
    N (unitaryDensitySmul g '' B) =
      Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) * N B *
        (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ

theorem isCovariantDecisionPOVM_def (n : ℕ) (N : DecisionPOVM n ι) :
    IsCovariantDecisionPOVM n N ↔
      ∀ (g : Matrix.unitaryGroup ι ℂ) {B : Set (DensityState ι)}, MeasurableSet B →
        N (unitaryDensitySmul g '' B) =
          Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) * N B *
            (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ := by rfl

theorem isCovariantDecisionPOVM_iff_preimage (n : ℕ) (N : DecisionPOVM n ι) :
    IsCovariantDecisionPOVM n N ↔
      ∀ (g : Matrix.unitaryGroup ι ℂ) {B : Set (DensityState ι)}, MeasurableSet B →
        N (unitaryDensitySmul g ⁻¹' B) =
          (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ * N B *
            Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) := by
  constructor
  · intro hcov g B hB
    have hg := hcov g⁻¹ hB
    rw [unitaryDensitySmul_image_eq_preimage, inv_inv] at hg
    have hcoe : ((g⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (g : Matrix ι ι ℂ)ᴴ := rfl
    simpa only [hcoe, Matrix.piKronecker_conjTranspose, conjTranspose_conjTranspose] using hg
  · intro hpre g B hB
    have hg := hpre g⁻¹ hB
    have hcoe : ((g⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = (g : Matrix ι ι ℂ)ᴴ := rfl
    rw [unitaryDensitySmul_image_eq_preimage]
    simpa only [hcoe, Matrix.piKronecker_conjTranspose, conjTranspose_conjTranspose] using hg

/-- Rotated decision POVM `N_g(B) = U_g^{\otimes n \dagger} N(g B) U_g^{\otimes n}`
(`main.tex` eq. `eq:rotated_decision_povm_def`, L780-785). -/
def rotatedDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι)
    (g : Matrix.unitaryGroup ι ℂ) : DecisionPOVM n ι where
  toVectorMeasure :=
    let Ug := Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))
    { measureOf' := fun B ↦ Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B) * Ug
      empty' := by simp
      not_measurable' := fun B hB ↦ by
        have hnot : ¬MeasurableSet (unitaryDensitySmul g⁻¹ ⁻¹' B) := by
          intro hm
          have heq : unitaryDensitySmul g ⁻¹' (unitaryDensitySmul g⁻¹ ⁻¹' B) = B := by
            ext σ; simp
          exact hB (heq ▸ measurable_unitaryDensitySmul_const g hm)
        change Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B) * Ug = 0
        rw [povm_not_measurableSet N hnot, mul_zero, zero_mul]
      m_iUnion' := fun f hf hd ↦ by
        have hf' : ∀ k, MeasurableSet (unitaryDensitySmul g⁻¹ ⁻¹' f k) :=
          fun k ↦ measurable_unitaryDensitySmul_const g⁻¹ (hf k)
        have hd' : Pairwise (Disjoint on fun k ↦ unitaryDensitySmul g⁻¹ ⁻¹' f k) :=
          fun i j hij ↦ (hd hij).preimage (unitaryDensitySmul g⁻¹)
        have hhas := povm_m_iUnion N hf' hd'
        rw [← Set.preimage_iUnion] at hhas
        let L : Matrix (Fin n → ι) (Fin n → ι) ℂ →+ Matrix (Fin n → ι) (Fin n → ι) ℂ :=
          { toFun := fun A ↦ Ugᴴ * A * Ug
            map_zero' := by simp
            map_add' := fun A₁ A₂ ↦ by simp [mul_add, add_mul] }
        have hcont : Continuous L :=
          (continuous_const.mul continuous_id).mul continuous_const
        exact hhas.map L hcont }
  posSemidef' B hB := by
    have hpsd := povm_posSemidef N (measurable_unitaryDensitySmul_const g⁻¹ hB)
    have hmul := hpsd.mul_mul_conjTranspose_same
      (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ
    rw [Matrix.conjTranspose_conjTranspose] at hmul
    exact hmul
  univ_eq_one' := by
    change (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
      N (unitaryDensitySmul g⁻¹ ⁻¹' Set.univ) *
        Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) = 1
    rw [Set.preimage_univ, povm_univ N, mul_one, piKronecker_unitary_conjTranspose_mul]

@[simp]
theorem rotatedDecisionPOVM_apply (n : ℕ) (N : DecisionPOVM n ι)
    (g : Matrix.unitaryGroup ι ℂ) (B : Set (DensityState ι)) :
    rotatedDecisionPOVM n N g B =
      (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
        N (unitaryDensitySmul g '' B) *
          Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) := by
  rw [unitaryDensitySmul_image_eq_preimage]
  rfl

theorem rotatedDecisionPOVM_eq_self_of_covariant (n : ℕ) (N : DecisionPOVM n ι)
    (hN : IsCovariantDecisionPOVM n N) (g : Matrix.unitaryGroup ι ℂ) :
    rotatedDecisionPOVM n N g = N := by
  refine POVM.ext (VectorMeasure.ext fun B hB ↦ ?_)
  rw [coe_toVectorMeasure, coe_toVectorMeasure, rotatedDecisionPOVM_apply, hN g hB]
  have h1 := piKronecker_unitary_conjTranspose_mul n g
  calc
    (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
        (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) * N B *
          (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ) *
        Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))
      = ((Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
          Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))) * N B *
          ((Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)))ᴴ *
            Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))) := by
          simp only [Matrix.mul_assoc]
    _ = N B := by rw [h1, one_mul, mul_one]

theorem outcomeKernel_rotatedDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι)
    (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    outcomeKernel n (rotatedDecisionPOVM n N g) φ =
      (outcomeKernel n N (unitaryRaySmul g φ)).map (unitaryDensitySmul g⁻¹) := by
  ext B hB
  rw [outcomeKernel_apply_set _ _ _ hB,
    Measure.map_apply (measurable_unitaryDensitySmul_const g⁻¹) hB,
    outcomeKernel_apply_set _ _ _ (measurable_unitaryDensitySmul_const g⁻¹ hB),
    rotatedDecisionPOVM_apply, unitaryDensitySmul_image_eq_preimage,
    nCopyPureState_unitaryRaySmul]
  congr 2
  let Ug := Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))
  calc
    (nCopyPureState n φ * (Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B) * Ug)).trace
      = (nCopyPureState n φ * (Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B)) * Ug).trace := by
          rw [Matrix.mul_assoc (nCopyPureState n φ)]
    _ = (Ug * nCopyPureState n φ * (Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B))).trace :=
          Matrix.trace_mul_cycle _ _ _
    _ = (Ug * nCopyPureState n φ * Ugᴴ * N (unitaryDensitySmul g⁻¹ ⁻¹' B)).trace := by
          rw [← Matrix.mul_assoc]

theorem decisionFrequentistRisk_rotatedDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι)
    (g : Matrix.unitaryGroup ι ℂ) (φ : ℙ ℂ (ι → ℂ)) :
    decisionFrequentistRisk n (rotatedDecisionPOVM n N g) φ =
      decisionFrequentistRisk n N (unitaryRaySmul g φ) := by
  rw [decisionFrequentistRisk_def, frequentistRisk_def, outcomeKernel_rotatedDecisionPOVM]
  have hmeas : Measurable (fun σ : DensityState ι ↦ reLoss φ σ) :=
    measurable_reLoss.comp (measurable_const.prodMk measurable_id)
  change ∫⁻ σ, reLoss φ σ ∂((outcomeKernel n N (unitaryRaySmul g φ)).map (unitaryDensitySmul g⁻¹)) =
    _
  rw [lintegral_map hmeas (measurable_unitaryDensitySmul_const g⁻¹)]
  have hinv : (fun σ : DensityState ι ↦ reLoss φ (unitaryDensitySmul g⁻¹ σ)) =
      fun σ ↦ reLoss (unitaryRaySmul g φ) σ := by
    ext σ
    simpa using (reLoss_unitaryRaySmul g φ (unitaryDensitySmul g⁻¹ σ)).symm
  rw [hinv, decisionFrequentistRisk_def, frequentistRisk_def]
  rfl

theorem decisionBayesRisk_rotatedDecisionPOVM [Nonempty ι] (n : ℕ) (N : DecisionPOVM n ι)
    (g : Matrix.unitaryGroup ι ℂ) :
    decisionBayesRisk n (rotatedDecisionPOVM n N g) = decisionBayesRisk n N := by
  rw [decisionBayesRisk_def, bayesRisk_def]
  have heq : (fun φ ↦ frequentistRisk n (rotatedDecisionPOVM n N g) id φ) =
      fun φ ↦ decisionFrequentistRisk n N (unitaryRaySmul g φ) :=
    funext fun φ ↦ decisionFrequentistRisk_rotatedDecisionPOVM n N g φ
  rw [heq]
  have hmeas : Measurable (decisionFrequentistRisk n N) :=
    measurable_frequentistRisk n N measurable_id
  rw [← lintegral_map hmeas (measurable_unitaryRaySmul_const g),
    map_unitaryRaySmul_haarPureStateMeasure g, decisionBayesRisk_def, bayesRisk_def]
  rfl

private lemma psd_entry_norm_le_avg_diag {m : Type*} [Finite m]
    {E : Matrix m m ℂ} (hE : E.PosSemidef) (a b : m) :
    ‖E a b‖ ≤ ((E a a).re + (E b b).re) / 2 := by
  classical
  have := Fintype.ofFinite m
  by_cases hab : a = b
  · subst hab
    have him : (E a a).im = 0 :=
      Complex.conj_eq_iff_im.mp (by simpa using hE.isHermitian.apply a a)
    have hre : 0 ≤ (E a a).re := (Complex.le_def.mp (hE.diag_nonneg (i := a))).1
    have hnorm : ‖E a a‖ = (E a a).re := by
      conv_lhs => rw [← Complex.re_add_im (E a a), him]
      simp [abs_of_nonneg hre]
    linarith
  · by_cases hz : E a b = 0
    · rw [hz, norm_zero]
      have ha : 0 ≤ (E a a).re := (Complex.le_def.mp (hE.diag_nonneg (i := a))).1
      have hb : 0 ≤ (E b b).re := (Complex.le_def.mp (hE.diag_nonneg (i := b))).1
      linarith
    · let u : ℂ := -(star (E a b)) / (‖E a b‖ : ℂ)
      let w : m → ℂ := Pi.single a 1 + Pi.single b u
      have hw : 0 ≤ (star w ⬝ᵥ E *ᵥ w).re := by
        simpa using (Complex.le_def.mp (hE.dotProduct_mulVec_nonneg w)).1
      have hu_norm : ‖u‖ = 1 := by
        have hpos : (0 : ℝ) < ‖E a b‖ := norm_pos_iff.mpr hz
        dsimp only [u]
        rw [norm_div, norm_neg, norm_star, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          div_self hpos.ne']
      have huu : star u * u = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm,
          one_pow, Complex.ofReal_one]
      have hba : E b a = star (E a b) := (hE.isHermitian.apply b a).symm
      have hu_prod : u * E a b = (-(‖E a b‖ : ℂ)) := by
        have hpos : (‖E a b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        dsimp only [u]
        rw [div_mul_eq_mul_div, neg_mul, mul_comm (star (E a b)), Complex.star_def,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hsq : ((‖E a b‖ ^ 2 : ℝ) : ℂ) = (‖E a b‖ : ℂ) * (‖E a b‖ : ℂ) := by
          push_cast; ring
        rw [hsq, neg_mul_eq_mul_neg]
        field_simp [hpos]
      have hexp : star w ⬝ᵥ E *ᵥ w = E a a + u * E a b + star u * E b a + (star u * u) * E b b := by
        simp only [w, dotProduct, mulVec, Pi.add_apply, Pi.star_apply, star_add, Pi.single_apply,
          apply_ite star, star_one, star_zero, mul_add, add_mul, Finset.sum_add_distrib,
          ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
        ring
      have hstar_prod : star u * E b a = (-(‖E a b‖ : ℂ)) := by
        calc
          star u * E b a = star u * star (E a b) := by rw [hba]
          _ = star (E a b * u) := (star_mul (E a b) u).symm
          _ = star (u * E a b) := by rw [mul_comm]
          _ = star (-(‖E a b‖ : ℂ)) := by rw [hu_prod]
          _ = -(‖E a b‖ : ℂ) := by simp
      rw [hexp, hu_prod, hstar_prod, huu, one_mul] at hw
      simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re] at hw
      linarith

end CovarianceAndHaarAveraging

end CovariantDecisionReduction

end Papers.arxiv_2609_10072

namespace Papers.arxiv_2609_10072

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma povm_diag_re_le_one {𝓧 m : Type*} [MeasurableSpace 𝓧] [Fintype m] [DecidableEq m]
    (M : POVM 𝓧 m) {B : Set 𝓧} (hB : MeasurableSet B) (a : m) : (M B a a).re ≤ 1 := by
  have hu := VectorMeasure.of_union (v := M.toVectorMeasure) disjoint_compl_right hB hB.compl
  rw [Set.union_compl_self, coe_toVectorMeasure, coe_toVectorMeasure, coe_toVectorMeasure] at hu
  have h0 := (Complex.le_def.mp ((eq_sub_of_add_eq' (hu.symm.trans (povm_univ M)) ▸
    povm_posSemidef M hB.compl).diag_nonneg (i := a))).1
  rw [Complex.zero_re, Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re,
    Complex.one_re] at h0; linarith

private lemma povm_entry_norm_le_one {𝓧 m : Type*} [MeasurableSpace 𝓧] [Fintype m] [DecidableEq m]
    (M : POVM 𝓧 m) {B : Set 𝓧} (hB : MeasurableSet B) (a b : m) : ‖M B a b‖ ≤ 1 :=
  (psd_entry_norm_le_avg_diag (povm_posSemidef M hB) a b).trans
    (by linarith [povm_diag_re_le_one M hB a, povm_diag_re_le_one M hB b])

private lemma povm_sum_finset {𝓧 m : Type*} [MeasurableSpace 𝓧] [Fintype m] [DecidableEq m]
    (M : POVM 𝓧 m) {f : ℕ → Set 𝓧} (hf : ∀ k, MeasurableSet (f k))
    (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    ∑ k ∈ s, M (f k) = M (⋃ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, show (⋃ k ∈ (∅ : Finset ℕ), f k) = ∅ by ext; simp, povm_empty]
  | @insert k s hks ih =>
    have hdisj : Disjoint (f k) (⋃ j ∈ s, f j) :=
      Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hd (ne_of_mem_of_not_mem hj hks).symm
    have h := VectorMeasure.of_union (v := M.toVectorMeasure) hdisj (hf k)
      (Finset.measurableSet_biUnion s fun j _ ↦ hf j)
    rw [coe_toVectorMeasure, coe_toVectorMeasure, coe_toVectorMeasure] at h
    rw [Finset.sum_insert hks, ih, Finset.set_biUnion_insert, ← h]

private lemma measurable_re_quadForm_preimage (n : ℕ) (N : DecisionPOVM n ι)
    {B : Set (DensityState ι)} (hB : MeasurableSet B) (v : (Fin n → ι) → ℂ) :
    Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦
      RCLike.re (star v ⬝ᵥ N (unitaryDensitySmul g⁻¹ ⁻¹' B) *ᵥ v)) := by
  let V : Matrix Unit (Fin n → ι) ℂ := Matrix.of fun _ i ↦ star (v i)
  let ρ := Vᴴ * V; have hρ : ρ.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self V
  have : IsFiniteMeasure (outcomeMeasure N ρ hρ) :=
    ⟨outcomeMeasure_apply N ρ hρ MeasurableSet.univ ▸ ENNReal.ofReal_lt_top⟩
  let F : Matrix.unitaryGroup ι ℂ × DensityState ι → ℝ≥0∞ :=
    fun p ↦ B.indicator 1 (unitaryDensitySmul p.1⁻¹ p.2)
  have hF : Measurable F := (measurable_const.indicator hB).comp
    (measurable_unitaryDensitySmul.comp (measurable_fst.inv.prodMk measurable_snd))
  have htr (A) : (ρ * A).trace = star v ⬝ᵥ A *ᵥ v := by
    simp only [ρ, V, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, Fintype.sum_unique, star_star, dotProduct, Matrix.mulVec, Pi.star_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfun : (fun g : Matrix.unitaryGroup ι ℂ ↦
      RCLike.re (star v ⬝ᵥ N (unitaryDensitySmul g⁻¹ ⁻¹' B) *ᵥ v)) =
      fun g ↦ (∫⁻ τ, F (g, τ) ∂outcomeMeasure N ρ hρ).toReal := by
    ext g; have hgB := measurable_unitaryDensitySmul_const g⁻¹ hB
    rw [show (fun τ ↦ F (g, τ)) = (unitaryDensitySmul g⁻¹ ⁻¹' B).indicator 1 from rfl,
      lintegral_indicator_one hgB, outcomeMeasure_apply N ρ hρ hgB, htr]
    exact (ENNReal.toReal_ofReal
      (Complex.le_def.mp ((povm_posSemidef N hgB).dotProduct_mulVec_nonneg v)).1).symm
  rw [hfun]; exact ENNReal.measurable_toReal.comp hF.lintegral_prod_right'

private lemma hermitian_entry_polarization {m : Type*} [Fintype m] [DecidableEq m]
    {A : Matrix m m ℂ} (hA : A.IsHermitian) (a b : m) :
    let q : (m → ℂ) → ℝ := fun v ↦ RCLike.re (star v ⬝ᵥ A *ᵥ v)
    let u : m → ℂ := Pi.single a 1; let w : m → ℂ := Pi.single b 1
    (A a b).re = (q (u + w) - q u - q w) / 2 ∧
      (A a b).im = (q u + q w - q (u + Complex.I • w)) / 2 := by
  intro q u w
  have hs (i j) : star (Pi.single i (1 : ℂ)) ⬝ᵥ A *ᵥ Pi.single j (1 : ℂ) = A i j := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Pi.single_apply, apply_ite star, star_one,
      star_zero, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  have hquad (c : ℂ) (hc : star c * c = 1) : q (u + c • w) = q u + q w + 2 * (c * A a b).re := by
    have hexp : star (u + c • w) ⬝ᵥ A *ᵥ (u + c • w) =
        (star u ⬝ᵥ A *ᵥ u) + (star w ⬝ᵥ A *ᵥ w) + (c * A a b + star (c * A a b)) := by
      simp only [u, w, star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hs]
      rw [← hA.apply b a, star_mul, mul_add, ← mul_assoc c (star c),
        mul_comm c (star c), hc, one_mul]; ring
    simp only [q, RCLike.re_to_complex, hexp, Complex.add_re, Complex.star_def, Complex.conj_re]
    ring
  have h1 := hquad 1 (by simp); have hI := hquad Complex.I (by simp)
  simp only [one_smul, one_mul, Complex.I_mul_re] at h1 hI; exact ⟨by linarith, by linarith⟩

private lemma measurable_preimage_entry (n : ℕ) (N : DecisionPOVM n ι)
    {B : Set (DensityState ι)} (hB : MeasurableSet B) (a b : Fin n → ι) :
    Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦ N (unitaryDensitySmul g⁻¹ ⁻¹' B) a b) := by
  let u : (Fin n → ι) → ℂ := Pi.single a 1; let w : (Fin n → ι) → ℂ := Pi.single b 1
  have hq := measurable_re_quadForm_preimage n N hB
  have hH (g : Matrix.unitaryGroup ι ℂ) : (N (unitaryDensitySmul g⁻¹ ⁻¹' B)).IsHermitian :=
    povm_isHermitian N (measurable_unitaryDensitySmul_const g⁻¹ hB)
  convert (Complex.measurable_ofReal.comp
      ((((hq (u + w)).sub (hq u)).sub (hq w)).div_const 2)).add
    ((Complex.measurable_ofReal.comp
      ((((hq u).add (hq w)).sub (hq (u + Complex.I • w))).div_const 2)).mul_const
      Complex.I) using 1
  ext g; obtain ⟨hr, hi⟩ := hermitian_entry_polarization (hH g) a b
  exact (Complex.re_add_im _).symm.trans
    (congrArg₂ (fun r i : ℝ ↦ (r : ℂ) + (i : ℂ) * Complex.I) hr hi)

private lemma measurable_rotatedDecisionPOVM_entry (n : ℕ) (N : DecisionPOVM n ι)
    {B : Set (DensityState ι)} (hB : MeasurableSet B) (a b : Fin n → ι) :
    Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦ rotatedDecisionPOVM n N g B a b) := by
  have heq : (fun g : Matrix.unitaryGroup ι ℂ ↦ rotatedDecisionPOVM n N g B a b) =
      fun g : Matrix.unitaryGroup ι ℂ ↦ ∑ x, ∑ y,
        star (Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) x a) *
          N (unitaryDensitySmul g⁻¹ ⁻¹' B) x y *
            Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) y b := by
    ext g; rw [rotatedDecisionPOVM_apply, unitaryDensitySmul_image_eq_preimage]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  have hpi (x y : Fin n → ι) : Measurable (fun g : Matrix.unitaryGroup ι ℂ ↦
      Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ)) x y) := by
    simp only [Matrix.piKronecker_apply]; exact Finset.measurable_prod _ fun k _ ↦
      (continuous_subtype_val.matrix_elem (x k) (y k)).measurable
  rw [heq]; exact Finset.measurable_sum _ fun x _ ↦ Finset.measurable_sum _ fun y _ ↦
    ((continuous_star.measurable.comp (hpi x a)).mul
      (measurable_preimage_entry n N hB x y)).mul (hpi y b)

private lemma integrable_rotatedDecisionPOVM_entry (n : ℕ) (N : DecisionPOVM n ι)
    {B : Set (DensityState ι)} (hB : MeasurableSet B) (a b : Fin n → ι) :
    Integrable (fun g : Matrix.unitaryGroup ι ℂ ↦ rotatedDecisionPOVM n N g B a b)
      (TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)) :=
  Integrable.of_bound (measurable_rotatedDecisionPOVM_entry n N hB a b).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g ↦ povm_entry_norm_le_one (rotatedDecisionPOVM n N g) hB a b)

/-- Haar-averaged covariant decision POVM `N̄(B) = ∫_G N_g(B) μ_G(dg)` (`main.tex` L828). -/
def haarAveragedDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι) : DecisionPOVM n ι := by
  classical
  let μ := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)
  let avg (B : Set (DensityState ι)) : Matrix (Fin n → ι) (Fin n → ι) ℂ :=
    Matrix.of fun a b ↦ ∫ g : Matrix.unitaryGroup ι ℂ, rotatedDecisionPOVM n N g B a b ∂μ
  refine
    { toVectorMeasure :=
        { measureOf' := fun B ↦ if MeasurableSet B then avg B else 0
          empty' := by
            rw [ite_eq_left_iff.mpr fun h ↦ absurd MeasurableSet.empty h]; ext a b
            simp_rw [avg, Matrix.of_apply, povm_empty, Matrix.zero_apply, integral_zero]
          not_measurable' := fun _ hB ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hB
          m_iUnion' := fun f hf hd ↦ by
            simp only [ite_eq_left_iff.mpr (fun h ↦ absurd (hf _) h),
              ite_eq_left_iff.mpr (fun h ↦ absurd (MeasurableSet.iUnion hf) h)]
            refine HasSum.map (Pi.hasSum.mpr fun a ↦ Pi.hasSum.mpr fun b ↦ ?_)
              (AddMonoidHom.mk' Matrix.of fun _ _ ↦ rfl)
              (continuous_matrix fun a b ↦ (continuous_apply b).comp (continuous_apply a))
            have hint := fun k ↦ integrable_rotatedDecisionPOVM_entry n N (hf k) a b
            have hsum_norm : Summable fun k ↦ ∫ g, ‖rotatedDecisionPOVM n N g (f k) a b‖ ∂μ := by
              refine summable_of_sum_le (c := 1) (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
                fun s ↦ ?_
              rw [← integral_finsetSum s fun k _ ↦ (hint k).norm]
              refine (integral_mono (integrable_finsetSum s fun k _ ↦ (hint k).norm)
                (integrable_const 1) fun g ↦ ?_).trans_eq (by simp [probReal_univ])
              let Ng := rotatedDecisionPOVM n N g
              have hdiag (c) : ∑ k ∈ s, (Ng (f k) c c).re = (Ng (⋃ k ∈ s, f k) c c).re := by
                rw [← Complex.re_sum, ← povm_sum_finset Ng hf hd s]; simp only [Matrix.sum_apply]
              have hle := Finset.sum_le_sum (s := s) fun k _ ↦
                psd_entry_norm_le_avg_diag (povm_posSemidef Ng (hf k)) a b
              rw [← Finset.sum_div, Finset.sum_add_distrib, hdiag a, hdiag b] at hle
              have hU := Finset.measurableSet_biUnion s fun k _ ↦ hf k
              linarith [povm_diag_re_le_one Ng hU a, povm_diag_re_le_one Ng hU b]
            simpa only [funext fun g ↦
                ((Pi.hasSum.mp ((Pi.hasSum.mp (povm_m_iUnion _ hf hd)) a)) b).tsum_eq] using
              MeasureTheory.hasSum_integral_of_summable_integral_norm hint hsum_norm }
      posSemidef' := fun B hB ↦ by
        change (if MeasurableSet B then avg B else 0).PosSemidef
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h]
        have hI := integrable_rotatedDecisionPOVM_entry n N hB
        refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun x ↦ ?_⟩
        · ext a b; rw [conjTranspose_apply]
          exact ((starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integral_comp_comm
            (hI b a)).symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun g ↦
              (povm_isHermitian (rotatedDecisionPOVM n N g) hB).apply a b))
        · let t (a b) (g : Matrix.unitaryGroup ι ℂ) :=
            star (x a) * rotatedDecisionPOVM n N g B a b * x b
          have hint (a b) : Integrable (t a b) μ := ((hI a b).const_mul _).mul_const _
          have hint_q : Integrable (fun g ↦ ∑ a, ∑ b, t a b g) μ :=
            integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b
          have hq (M : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
              star x ⬝ᵥ M *ᵥ x = ∑ a, ∑ b, star (x a) * M a b * x b := by
            simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
          have hquad_eq : star x ⬝ᵥ avg B *ᵥ x = ∫ g, ∑ a, ∑ b, t a b g ∂μ := by
            rw [hq, integral_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ hint a b]
            refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun b _ ↦ by
              rw [show avg B a b = ∫ g, rotatedDecisionPOVM n N g B a b ∂μ from rfl,
                ← integral_const_mul, ← integral_mul_const]).trans
              (integral_finsetSum _ fun b _ ↦ hint a b).symm
          have hg_nn (g) : 0 ≤ ∑ a, ∑ b, t a b g :=
            hq _ ▸ (povm_posSemidef (rotatedDecisionPOVM n N g) hB).dotProduct_mulVec_nonneg x
          rw [hquad_eq]; refine Complex.le_def.mpr ⟨?_, ?_⟩
          · rw [Complex.zero_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_q]
            simp only [Complex.reCLM_apply]
            exact integral_nonneg fun g ↦ (Complex.le_def.mp (hg_nn g)).1
          · rw [Complex.zero_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_q]
            simp only [Complex.imCLM_apply, show (fun g ↦ (∑ a, ∑ b, t a b g).im) = fun _ ↦ 0 from
              funext fun g ↦ (Complex.le_def.mp (hg_nn g)).2.symm, integral_zero]
      univ_eq_one' := by
        change (if MeasurableSet Set.univ then avg Set.univ else 0) = 1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd MeasurableSet.univ h]; ext a b
        simp_rw [avg, Matrix.of_apply, povm_univ, integral_const, probReal_univ, one_smul] }

theorem haarAveragedDecisionPOVM_apply (n : ℕ) (N : DecisionPOVM n ι)
    {B : Set (DensityState ι)} (hB : MeasurableSet B) (a b : Fin n → ι) :
    haarAveragedDecisionPOVM n N B a b =
      ∫ g : Matrix.unitaryGroup ι ℂ, rotatedDecisionPOVM n N g B a b
        ∂TauCeti.haarProb (Matrix.unitaryGroup ι ℂ) := by
  classical
  change (if MeasurableSet B then Matrix.of fun a b ↦ ∫ g, rotatedDecisionPOVM n N g B a b
    ∂TauCeti.haarProb (Matrix.unitaryGroup ι ℂ) else 0) a b = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hB h, Matrix.of_apply]

/-- Covariance of `haarAveragedDecisionPOVM n N` (`main.tex` L849-879). -/
theorem isCovariantDecisionPOVM_haarAveragedDecisionPOVM (n : ℕ) (N : DecisionPOVM n ι) :
    IsCovariantDecisionPOVM n (haarAveragedDecisionPOVM n N) := by
  intro h B hB
  let μ := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ)
  let Uh := Matrix.piKronecker (fun _ : Fin n ↦ (h : Matrix ι ι ℂ))
  have hB' : MeasurableSet (unitaryDensitySmul h '' B) := by
    rw [unitaryDensitySmul_image_eq_preimage]; exact measurable_unitaryDensitySmul_const h⁻¹ hB
  have hrot (g : Matrix.unitaryGroup ι ℂ) :
      rotatedDecisionPOVM n N g (unitaryDensitySmul h '' B) =
        Uh * rotatedDecisionPOVM n N (g * h) B * Uhᴴ := by
    let Ug := Matrix.piKronecker (fun _ : Fin n ↦ (g : Matrix ι ι ℂ))
    have himg : unitaryDensitySmul g '' (unitaryDensitySmul h '' B) =
        unitaryDensitySmul (g * h) '' B := by
      rw [← Set.image_comp]; congr 1; exact funext fun σ ↦ (unitaryDensitySmul_mul g h σ).symm
    have hUg : Matrix.piKronecker (fun _ : Fin n ↦
        ((g * h : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)) = Ug * Uh := by
      simp [Ug, Uh, Matrix.piKronecker_mul]
    rw [rotatedDecisionPOVM_apply, rotatedDecisionPOVM_apply, himg, hUg, Matrix.conjTranspose_mul]
    calc _ = (Uh * Uhᴴ) * Ugᴴ * N (unitaryDensitySmul (g * h) '' B) * Ug * (Uh * Uhᴴ) := by
          rw [piKronecker_unitary_mul_conjTranspose n h, one_mul, mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hmp : MeasurePreserving (MeasurableEquiv.mulRight h) μ μ :=
    ⟨measurable_mul_const h, MeasureTheory.map_mul_right_eq_self μ h⟩
  have hint (x y) : Integrable (fun g ↦ rotatedDecisionPOVM n N (g * h) B x y) μ :=
    (hmp.integrable_comp_emb (MeasurableEquiv.mulRight h).measurableEmbedding).mpr
      (integrable_rotatedDecisionPOVM_entry n N hB x y)
  have hshift_eq (x y) : ∫ g, rotatedDecisionPOVM n N (g * h) B x y ∂μ =
      haarAveragedDecisionPOVM n N B x y := by
    rw [haarAveragedDecisionPOVM_apply n N hB x y]
    exact hmp.integral_comp' (fun g ↦ rotatedDecisionPOVM n N g B x y)
  have hexp (M : Matrix (Fin n → ι) (Fin n → ι) ℂ) (a b) :
      (Uh * M * Uhᴴ) a b = ∑ x, ∑ y, Uh a x * M x y * Uhᴴ y b := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
  ext a b; change _ = (Uh * haarAveragedDecisionPOVM n N B * Uhᴴ) a b
  rw [haarAveragedDecisionPOVM_apply n N hB' a b, hexp (haarAveragedDecisionPOVM n N B) a b]
  simp_rw [hrot, hexp _ a b]
  rw [integral_finsetSum _ fun x _ ↦ integrable_finsetSum _ fun y _ ↦
    ((hint x y).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun x _ ↦
    (integral_finsetSum _ fun y _ ↦ ((hint x y).const_mul _).mul_const _).trans ?_
  exact Finset.sum_congr rfl fun y _ ↦ by rw [integral_mul_const, integral_const_mul, hshift_eq]

private lemma outcomeKernel_haarAveragedDecisionPOVM_apply (n : ℕ) (N : DecisionPOVM n ι)
    (φ : ℙ ℂ (ι → ℂ)) {B : Set (DensityState ι)} (hB : MeasurableSet B) :
    outcomeKernel n (haarAveragedDecisionPOVM n N) φ B =
      ∫⁻ g : Matrix.unitaryGroup ι ℂ, outcomeKernel n (rotatedDecisionPOVM n N g) φ B
        ∂TauCeti.haarProb (Matrix.unitaryGroup ι ℂ) := by
  let μ := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ); let ρ := nCopyPureState n φ
  rw [outcomeKernel_apply_set _ _ _ hB]
  have hint := integrable_rotatedDecisionPOVM_entry n N hB
  have htr_sum (M : Matrix (Fin n → ι) (Fin n → ι) ℂ) :
      (ρ * M).trace = ∑ a, ∑ b, ρ a b * M b a := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have htr_int : Integrable (fun g ↦ (ρ * rotatedDecisionPOVM n N g B).trace) μ := by
    simp_rw [htr_sum]
    exact integrable_finsetSum _ fun a _ ↦ integrable_finsetSum _ fun b _ ↦ (hint b a).const_mul _
  have htr_eq : (ρ * haarAveragedDecisionPOVM n N B).trace =
      ∫ g, (ρ * rotatedDecisionPOVM n N g B).trace ∂μ := by
    simp_rw [htr_sum]
    rw [integral_finsetSum _ fun a _ ↦
      integrable_finsetSum _ fun b _ ↦ (hint b a).const_mul (ρ a b)]
    refine Finset.sum_congr rfl fun a _ ↦ (Finset.sum_congr rfl fun b _ ↦
      (congrArg (ρ a b * ·) (haarAveragedDecisionPOVM_apply n N hB b a)).trans
        (integral_const_mul _ _).symm).trans
        (integral_finsetSum _ fun b _ ↦ (hint b a).const_mul (ρ a b)).symm
  have hre_int : Integrable (fun g ↦ RCLike.re (ρ * rotatedDecisionPOVM n N g B).trace) μ :=
    Complex.reCLM.integrable_comp htr_int
  have hnn : 0 ≤ᵐ[μ] fun g ↦ RCLike.re (ρ * rotatedDecisionPOVM n N g B).trace :=
    Filter.Eventually.of_forall fun g ↦ re_trace_mul_posSemidef_nonneg
      (nCopyPureState_posSemidef n φ) (povm_posSemidef (rotatedDecisionPOVM n N g) hB)
  have hre_eq : RCLike.re (ρ * haarAveragedDecisionPOVM n N B).trace =
      ∫ g, RCLike.re (ρ * rotatedDecisionPOVM n N g B).trace ∂μ := by
    rw [htr_eq]; simp only [RCLike.re_to_complex, ← Complex.reCLM_apply,
      Complex.reCLM.integral_comp_comm htr_int]
  rw [hre_eq, ofReal_integral_eq_lintegral_ofReal hre_int hnn]
  exact lintegral_congr_ae (Filter.Eventually.of_forall fun g ↦
    (outcomeKernel_apply_set n (rotatedDecisionPOVM n N g) φ hB).symm)

/-- Haar-averaging preserves the Haar-Bayes risk (`main.tex` L836-847). -/
theorem decisionBayesRisk_haarAveragedDecisionPOVM [Nonempty ι] (n : ℕ) (N : DecisionPOVM n ι) :
    decisionBayesRisk n (haarAveragedDecisionPOVM n N) = decisionBayesRisk n N := by
  let μ := TauCeti.haarProb (Matrix.unitaryGroup ι ℂ); let ν := haarPureStateMeasure (ι := ι)
  have hfreq (φ : ℙ ℂ (ι → ℂ)) : decisionFrequentistRisk n (haarAveragedDecisionPOVM n N) φ =
      ∫⁻ g : Matrix.unitaryGroup ι ℂ, decisionFrequentistRisk n N (unitaryRaySmul g φ) ∂μ := by
    let κ : Matrix.unitaryGroup ι ℂ → Measure (DensityState ι) :=
      fun g ↦ outcomeKernel n (rotatedDecisionPOVM n N g) φ
    have hκ : Measurable κ := Measure.measurable_of_measurable_coe _ fun B hB ↦ by
      simp only [κ, outcomeKernel_apply_set _ _ _ hB, Matrix.trace, Matrix.diag_apply,
        Matrix.mul_apply]
      exact ENNReal.measurable_ofReal.comp <| Complex.continuous_re.measurable.comp <|
        Finset.measurable_sum _ fun a _ ↦ Finset.measurable_sum _ fun b _ ↦
          measurable_const.mul (measurable_rotatedDecisionPOVM_entry n N hB b a)
    have hbind : outcomeKernel n (haarAveragedDecisionPOVM n N) φ = κ ∘ₘ μ := by
      ext B hB; rw [Measure.bind_apply hB hκ.aemeasurable]
      exact outcomeKernel_haarAveragedDecisionPOVM_apply n N φ hB
    have hloss : Measurable (fun σ : DensityState ι ↦ reLoss φ σ) :=
      measurable_reLoss.comp (measurable_const.prodMk measurable_id)
    rw [decisionFrequentistRisk_def, frequentistRisk_def, hbind]
    change ∫⁻ σ, reLoss φ σ ∂(κ ∘ₘ μ) = _
    rw [Measure.lintegral_bind hκ.aemeasurable hloss.aemeasurable]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun g ↦ by
      simpa [κ, decisionFrequentistRisk_def, frequentistRisk_def] using
        decisionFrequentistRisk_rotatedDecisionPOVM n N g φ)
  rw [decisionBayesRisk_def, bayesRisk_def]
  change ∫⁻ φ, decisionFrequentistRisk n (haarAveragedDecisionPOVM n N) φ ∂ν = _
  simp_rw [hfreq]
  have hjoint : Measurable (fun p : ℙ ℂ (ι → ℂ) × Matrix.unitaryGroup ι ℂ ↦
      decisionFrequentistRisk n N (unitaryRaySmul p.2 p.1)) :=
    (measurable_frequentistRisk n N measurable_id).comp
      (measurable_unitaryRaySmul.comp measurable_swap)
  rw [lintegral_lintegral_swap hjoint.aemeasurable]
  have hinner (g : Matrix.unitaryGroup ι ℂ) :
      ∫⁻ φ, decisionFrequentistRisk n N (unitaryRaySmul g φ) ∂ν = decisionBayesRisk n N := by
    rw [← decisionBayesRisk_rotatedDecisionPOVM n N g, decisionBayesRisk_def, bayesRisk_def]
    exact lintegral_congr_ae (Filter.Eventually.of_forall fun φ ↦
      (decisionFrequentistRisk_rotatedDecisionPOVM n N g φ).symm)
  simp_rw [hinner]; simp [μ]

/-- Constant frequentist risk for any covariant decision POVM (`main.tex` L881-887). -/
theorem decisionFrequentistRisk_covariant_const (n : ℕ) (N : DecisionPOVM n ι)
    (hN : IsCovariantDecisionPOVM n N) (φ ψ : ℙ ℂ (ι → ℂ)) :
    decisionFrequentistRisk n N φ = decisionFrequentistRisk n N ψ := by
  obtain ⟨g, rfl⟩ := exists_unitaryRaySmul_eq φ ψ
  rw [← decisionFrequentistRisk_rotatedDecisionPOVM n N g φ,
    rotatedDecisionPOVM_eq_self_of_covariant n N hN g]

/-- Coincidence of worst-case and Haar-Bayes risks for covariant POVMs (`main.tex` L887-890). -/
theorem decisionWorstCaseRisk_eq_decisionBayesRisk_of_covariant [Nonempty ι] (n : ℕ)
    (N : DecisionPOVM n ι) (hN : IsCovariantDecisionPOVM n N) :
    decisionWorstCaseRisk n N = decisionBayesRisk n N := by
  let φ₀ : ℙ ℂ (ι → ℂ) := Classical.arbitrary _
  have hconst (φ) : decisionFrequentistRisk n N φ = decisionFrequentistRisk n N φ₀ :=
    decisionFrequentistRisk_covariant_const n N hN φ φ₀
  rw [decisionWorstCaseRisk_def, decisionBayesRisk_def, bayesRisk_def]
  change (⨆ φ, decisionFrequentistRisk n N φ) =
    ∫⁻ φ, decisionFrequentistRisk n N φ ∂haarPureStateMeasure (ι := ι)
  simp_rw [hconst]; rw [iSup_const]; simp [measure_univ]

/-- Hunt--Stein covariant decision reduction (`thm:covariant_reduction`, `main.tex` L746-895):
Haar averaging gives a covariant Bayes-preserving POVM; covariant POVMs have constant risk and
equal worst-case and Bayes risks; and covariant Bayes-optimal POVMs are minimax. -/
theorem thm_covariant_reduction [Nonempty ι] (n : ℕ) :
    (∀ N : DecisionPOVM n ι, ∃ Nbar : DecisionPOVM n ι,
      IsCovariantDecisionPOVM n Nbar ∧ decisionBayesRisk n Nbar = decisionBayesRisk n N) ∧
    (∀ N : DecisionPOVM n ι, IsCovariantDecisionPOVM n N →
      (∀ φ ψ : ℙ ℂ (ι → ℂ), decisionFrequentistRisk n N φ = decisionFrequentistRisk n N ψ) ∧
      decisionWorstCaseRisk n N = decisionBayesRisk n N) ∧
    ((⨅ N : DecisionPOVM n ι, decisionBayesRisk n N) =
      ⨅ N : {N : DecisionPOVM n ι // IsCovariantDecisionPOVM n N}, decisionBayesRisk n N.1) ∧
    (∀ Nstar : DecisionPOVM n ι, IsCovariantDecisionPOVM n Nstar →
      decisionBayesRisk n Nstar = (⨅ N : DecisionPOVM n ι, decisionBayesRisk n N) →
      decisionWorstCaseRisk n Nstar = (⨅ N : DecisionPOVM n ι, decisionWorstCaseRisk n N) ∧
      decisionWorstCaseRisk n Nstar = (⨅ N : DecisionPOVM n ι, decisionBayesRisk n N)) := by
  refine ⟨fun N ↦ ⟨haarAveragedDecisionPOVM n N,
      isCovariantDecisionPOVM_haarAveragedDecisionPOVM n N,
      decisionBayesRisk_haarAveragedDecisionPOVM n N⟩,
    fun N hN ↦ ⟨decisionFrequentistRisk_covariant_const n N hN,
      decisionWorstCaseRisk_eq_decisionBayesRisk_of_covariant n N hN⟩,
    le_antisymm (le_iInf fun N ↦ iInf_le (fun M : DecisionPOVM n ι ↦ decisionBayesRisk n M) N.1)
      (le_iInf fun N ↦ (iInf_le _ ⟨haarAveragedDecisionPOVM n N,
        isCovariantDecisionPOVM_haarAveragedDecisionPOVM n N⟩).trans_eq
        (decisionBayesRisk_haarAveragedDecisionPOVM n N)),
    fun Nstar hcov hopt ↦ ?_⟩
  have hW : decisionWorstCaseRisk n Nstar = ⨅ N : DecisionPOVM n ι, decisionBayesRisk n N :=
    (decisionWorstCaseRisk_eq_decisionBayesRisk_of_covariant n Nstar hcov).trans hopt
  refine ⟨le_antisymm (le_iInf fun N ↦ ?_) (iInf_le _ Nstar), hW⟩
  rw [hW]; exact (iInf_le _ N).trans (decisionBayesRisk_le_decisionWorstCaseRisk n N)

end Papers.arxiv_2609_10072
