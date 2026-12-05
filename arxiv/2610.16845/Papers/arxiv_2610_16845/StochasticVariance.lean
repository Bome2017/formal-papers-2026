module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Larsson, "Feature Normalization under
   Finite Training Budgets", arXiv:2610.16845 (v1), https://arxiv.org/abs/2610.16845. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_16845.StochasticDecomposition
import Mathlib.Algebra.Order.Star.Real

/-!
# Stochastic Variance Decomposition and Second-Moment Matrix Operators

Mean error trajectory, feature-sampling covariance `A_k`, observation-noise covariance `N_k`,
linear second-moment step operator `T_D`, positive semidefiniteness, matched-rate comparison,
and exact matrix variance decomposition `V_k = e_k e_kᵀ + A_k + σSq • N_k` for
`arXiv:2610.16845v1` under standard Lean axioms.

## Source correspondence

* `sec:conference-setting` (`main.tex` lines 295–325), `eq:conference-decomposition` (line 310),
  and `sec:variance-decomposition` (`main.tex` lines 1811–1828) of `arXiv:2610.16845v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_16845

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal Matrix

section VarianceDecomposition

/-- Single-step matrix `I - D x xᵀ` acting on error vectors in `diagStepIterate`. -/
noncomputable def stepMatrix (dStep x : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  1 - Matrix.diagonal dStep * Matrix.of (fun r c ↦ x r * x c)

lemma stepMatrix_def (dStep x : Fin 2 → ℝ) :
    stepMatrix dStep x = 1 - Matrix.diagonal dStep * Matrix.of (fun r c ↦ x r * x c) := by
  ext i j; rfl

lemma stepMatrix_apply (dStep x : Fin 2 → ℝ) (i j : Fin 2) :
    stepMatrix dStep x i j = (if i = j then 1 else 0) - dStep i * x i * x j := by
  simp [stepMatrix, Matrix.one_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_assoc]

lemma stepMatrix_transpose (dStep x : Fin 2 → ℝ) :
    (stepMatrix dStep x)ᵀ = 1 - Matrix.of (fun r c ↦ x r * x c) * Matrix.diagonal dStep := by
  rw [stepMatrix_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
    Matrix.diagonal_transpose]
  have hsym : (Matrix.of (fun r c ↦ x r * x c))ᵀ = Matrix.of (fun r c ↦ x r * x c) := by
    ext i j; simp [mul_comm]
  rw [hsym]

lemma diagStepIterate_sub_succ {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) (i : Fin 2) :
    diagStepIterate dStep q I J ε βStar (k + 1) ω i - βStar i =
      stepMatrix dStep (centeredFeature q I J k ω) i 0 *
          (diagStepIterate dStep q I J ε βStar k ω 0 - βStar 0) +
        stepMatrix dStep (centeredFeature q I J k ω) i 1 *
          (diagStepIterate dStep q I J ε βStar k ω 1 - βStar 1) +
        dStep i * centeredFeature q I J k ω i * ε k ω := by
  fin_cases i <;>
    (simp [diagStepIterate_succ, response_def, stepMatrix_apply, centeredFeature_zero,
      centeredFeature_one]; ring)

/-- Noiseless error vector `β_k^0 - β*` driven by the feature stream `(I, J)` with zero noise. -/
noncomputable def noiselessErrorVec {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) : Fin 2 → ℝ :=
  fun j ↦ diagStepIterate dStep q I J (fun _ _ ↦ 0) βStar k ω j - βStar j

lemma noiselessErrorVec_def {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (ω : Ω) :
    noiselessErrorVec dStep q I J βStar k ω =
      fun j ↦ diagStepIterate dStep q I J (fun _ _ ↦ 0) βStar k ω j - βStar j := by
  ext j; rfl

@[simp]
lemma noiselessErrorVec_zero {Ω : Type*} (dStep : Fin 2 → ℝ) (q : ℝ)
    (I J : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (ω : Ω) (j : Fin 2) :
    noiselessErrorVec dStep q I J βStar 0 ω j = -βStar j := by
  simp [noiselessErrorVec]

/-- Mean coefficient error `e_k = E[β_k - β*]` under diagonal step `dStep`. -/
noncomputable def meanErrorVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) : Fin 2 → ℝ :=
  fun j ↦ ∫ ω, (diagStepIterate dStep q I J ε βStar k ω j - βStar j) ∂P

lemma meanErrorVec_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    meanErrorVec P dStep q I J ε βStar k =
      fun j ↦ ∫ ω, (diagStepIterate dStep q I J ε βStar k ω j - βStar j) ∂P := by
  ext j; rfl

lemma meanErrorVec_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ)
    (βStar : Fin 2 → ℝ) (j : Fin 2) :
    meanErrorVec P dStep q I J ε βStar 0 j = -βStar j := by
  simp [meanErrorVec]

/-- Feature-sampling covariance matrix `A_k = Cov(β_k^0 - β*)` of the noiseless process. -/
noncomputable def samplingCovMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ ω,
    (noiselessErrorVec dStep q I J βStar k ω i -
      ∫ ω', noiselessErrorVec dStep q I J βStar k ω' i ∂P) *
    (noiselessErrorVec dStep q I J βStar k ω j -
      ∫ ω', noiselessErrorVec dStep q I J βStar k ω' j ∂P) ∂P

lemma samplingCovMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    samplingCovMatrix P dStep q I J βStar k = Matrix.of (fun i j ↦ ∫ ω,
      (noiselessErrorVec dStep q I J βStar k ω i -
        ∫ ω', noiselessErrorVec dStep q I J βStar k ω' i ∂P) *
      (noiselessErrorVec dStep q I J βStar k ω j -
        ∫ ω', noiselessErrorVec dStep q I J βStar k ω' j ∂P) ∂P) := by
  ext i j; rfl

/-- Linear second-moment step operator `T_D(V) = E[(I - D x xᵀ) V (I - x xᵀ D)]`. -/
noncomputable def varianceStepOp (dStep : Fin 2 → ℝ) (q : ℝ)
    (V : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let b := rareVar q
  let a0 := 1 - dStep 0 / 4
  let a1 := 1 - dStep 1 * b
  !![a0 ^ 2 * V 0 0 + (dStep 0 ^ 2 * b / 4) * V 1 1,
     a0 * a1 * V 0 1 + (dStep 0 * dStep 1 * b / 4) * V 1 0;
     (dStep 0 * dStep 1 * b / 4) * V 0 1 + a0 * a1 * V 1 0,
     (b * dStep 1 ^ 2 / 4) * V 0 0 + rareDiagMultiplier b (dStep 1) * V 1 1]

lemma varianceStepOp_def (dStep : Fin 2 → ℝ) (q : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    varianceStepOp dStep q V =
      let b := rareVar q
      let a0 := 1 - dStep 0 / 4
      let a1 := 1 - dStep 1 * b
      !![a0 ^ 2 * V 0 0 + (dStep 0 ^ 2 * b / 4) * V 1 1,
         a0 * a1 * V 0 1 + (dStep 0 * dStep 1 * b / 4) * V 1 0;
         (dStep 0 * dStep 1 * b / 4) * V 0 1 + a0 * a1 * V 1 0,
         (b * dStep 1 ^ 2 / 4) * V 0 0 + rareDiagMultiplier b (dStep 1) * V 1 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma varianceStepOp_add (dStep : Fin 2 → ℝ) (q : ℝ) (U V : Matrix (Fin 2) (Fin 2) ℝ) :
    varianceStepOp dStep q (U + V) = varianceStepOp dStep q U + varianceStepOp dStep q V := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [varianceStepOp_def] <;> ring

lemma varianceStepOp_smul (dStep : Fin 2 → ℝ) (q c : ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) :
    varianceStepOp dStep q (c • V) = c • varianceStepOp dStep q V := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [varianceStepOp_def] <;> ring

lemma varianceStepOp_sum {ι : Type*} (s : Finset ι) (dStep : Fin 2 → ℝ) (q : ℝ)
    (F : ι → Matrix (Fin 2) (Fin 2) ℝ) :
    varianceStepOp dStep q (∑ i ∈ s, F i) = ∑ i ∈ s, varianceStepOp dStep q (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext i j; fin_cases i <;> fin_cases j <;> simp [varianceStepOp_def]
  | @insert a s ha ih => rw [Finset.sum_insert ha, varianceStepOp_add, ih, Finset.sum_insert ha]

/-- Unit-noise covariance matrix `N_k = ∑_{j=0}^{k-1} T_D^j(D C D)`. -/
noncomputable def noiseCovMatrix (dStep : Fin 2 → ℝ) (q : ℝ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ j ∈ Finset.range k,
    (varianceStepOp dStep q)^[j]
      (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep)

lemma noiseCovMatrix_def (dStep : Fin 2 → ℝ) (q : ℝ) (k : ℕ) :
    noiseCovMatrix dStep q k = ∑ j ∈ Finset.range k,
      (varianceStepOp dStep q)^[j]
        (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep) := by
  ext i j; simp [noiseCovMatrix]

@[simp]
lemma noiseCovMatrix_zero (dStep : Fin 2 → ℝ) (q : ℝ) : noiseCovMatrix dStep q 0 = 0 := by
  simp [noiseCovMatrix]

lemma noiseCovMatrix_succ (dStep : Fin 2 → ℝ) (q : ℝ) (k : ℕ) :
    noiseCovMatrix dStep q (k + 1) =
      varianceStepOp dStep q (noiseCovMatrix dStep q k) +
        Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep := by
  rw [noiseCovMatrix_def, Finset.sum_range_succ', Function.iterate_zero, id_eq,
    noiseCovMatrix_def, varianceStepOp_sum]
  simp only [Function.iterate_succ_apply']

/-- Error second-moment matrix `V_k = E[(β_k - β*)(β_k - β*)ᵀ]`. -/
noncomputable def errorSecondMomentMatrix {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ ∫ ω,
    (diagStepIterate dStep q I J ε βStar k ω i - βStar i) *
    (diagStepIterate dStep q I J ε βStar k ω j - βStar j) ∂P

lemma errorSecondMomentMatrix_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    errorSecondMomentMatrix P dStep q I J ε βStar k = Matrix.of (fun i j ↦ ∫ ω,
      (diagStepIterate dStep q I J ε βStar k ω i - βStar i) *
      (diagStepIterate dStep q I J ε βStar k ω j - βStar j) ∂P) := by
  ext i j; rfl

lemma errorSecondMomentMatrix_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (dStep : Fin 2 → ℝ) (q : ℝ) (I J ε : ℕ → Ω → ℝ)
    (βStar : Fin 2 → ℝ) :
    errorSecondMomentMatrix P dStep q I J ε βStar 0 = Matrix.of fun i j ↦ βStar i * βStar j := by
  ext i j; simp [errorSecondMomentMatrix]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {I J ε : ℕ → Ω → ℝ} {ITest JTest : Ω → ℝ} {q σSq : ℝ}

private lemma measurable_stepMatrix_entry (dStep : Fin 2 → ℝ) (r c : Fin 2) :
    Measurable (fun z : ℝ × ℝ × ℝ ↦ stepMatrix dStep ![z.1 - 1 / 2, z.2.1 - q] r c) := by
  fin_cases r <;> fin_cases c <;> simp only [stepMatrix_apply] <;> fun_prop

private lemma measurable_stepMatrix_entry_vec (dStep : Fin 2 → ℝ) (r c : Fin 2) :
    Measurable (fun x : Fin 2 → ℝ ↦ stepMatrix dStep x r c) := by
  fin_cases r <;> fin_cases c <;> simp only [stepMatrix_apply] <;> fun_prop

lemma meanErrorVec_succ (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    meanErrorVec P dStep q I J ε βStar (k + 1) j =
      (1 - dStep j * featureCovDiag q j) * meanErrorVec P dStep q I J ε βStar k j := by
  let a : Fin 2 → ℝ × ℝ × ℝ → ℝ := fun c z ↦ stepMatrix dStep ![z.1 - 1 / 2, z.2.1 - q] j c
  let an : ℝ × ℝ × ℝ → ℝ := fun z ↦ dStep j * (![z.1 - 1 / 2, z.2.1 - q] : Fin 2 → ℝ) j * z.2.2
  have ha_m : ∀ c, Measurable (a c) := fun c ↦ measurable_stepMatrix_entry dStep j c
  have hia : ∀ c, Integrable (fun ω ↦ a c (I k ω, J k ω, ε k ω)) P := fun c ↦
    (integrable_centeredFeature_fn h k (fun x ↦ stepMatrix dStep x j c)
      (measurable_stepMatrix_entry_vec dStep j c)).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [a, centeredFeature_def])
  have hian : Integrable (fun ω ↦ an (I k ω, J k ω, ε k ω)) P :=
    (integrable_centeredFeature_fn_mul_noise h k (fun x ↦ dStep j * x j) (by fun_prop)).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        fin_cases j <;> simp [an, centeredFeature_zero, centeredFeature_one, mul_assoc])
  have hδ : ∀ c : Fin 2, Integrable (fun ω ↦ diagStepIterate dStep q I J ε βStar k ω c - βStar c)
      P := fun c ↦ (memLp_diagStepIterate_sub h dStep βStar k c).integrable one_le_two
  let g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun c β ↦ β c - βStar c
  have hi : ∀ c, Integrable
      (fun ω ↦ a c (I k ω, J k ω, ε k ω) * g c (diagStepIterate dStep q I J ε βStar k ω)) P :=
    fun c ↦ integrable_obs_fn_mul_past h dStep βStar k (ha_m c) (hia c)
      (by fun_prop : Measurable (g c)) (hδ c)
  have hcongr : (fun ω ↦ diagStepIterate dStep q I J ε βStar (k + 1) ω j - βStar j) =
      fun ω ↦ (a 0 (I k ω, J k ω, ε k ω) * g 0 (diagStepIterate dStep q I J ε βStar k ω) +
        a 1 (I k ω, J k ω, ε k ω) * g 1 (diagStepIterate dStep q I J ε βStar k ω)) +
        an (I k ω, J k ω, ε k ω) := by
    ext ω; simp only [diagStepIterate_sub_succ, g, a, an, centeredFeature_def, mul_assoc]
  have hean : ∫ ω, an (I k ω, J k ω, ε k ω) ∂P = 0 := by
    have heq : (fun ω ↦ an (I k ω, J k ω, ε k ω)) =
        fun ω ↦ (dStep j * centeredFeature q I J k ω j) * ε k ω := by
      ext ω; fin_cases j <;> simp [an, centeredFeature_zero, centeredFeature_one, mul_assoc]
    rw [heq]
    exact integral_centeredFeature_fn_mul_noise_eq_zero h k (fun x ↦ dStep j * x j) (by fun_prop)
  have hea : ∀ c, ∫ ω, a c (I k ω, J k ω, ε k ω) ∂P =
      if j = c then 1 - dStep j * featureCovDiag q j else 0 := fun c ↦ by
    have heq : (fun ω ↦ a c (I k ω, J k ω, ε k ω)) = fun ω ↦
        (fun p : ℝ × ℝ ↦ stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] j c) (I k ω, J k ω) := rfl
    rw [heq, integral_comp_IJ h k (fun p : ℝ × ℝ ↦ stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] j c)
      (by fin_cases j <;> fin_cases c <;> simp only [stepMatrix_apply] <;> fun_prop)]
    fin_cases j <;> fin_cases c <;> simp [stepMatrix_apply, rareVar_def] <;> ring
  rw [meanErrorVec_def]; dsimp
  rw [hcongr]
  erw [integral_add ((hi 0).add (hi 1)) hian, integral_add (hi 0) (hi 1)]
  rw [integral_obs_fn_mul_past h dStep βStar k (ha_m 0) (by fun_prop : Measurable (g 0)),
    integral_obs_fn_mul_past h dStep βStar k (ha_m 1) (by fun_prop : Measurable (g 1)),
    hea 0, hea 1, hean]
  fin_cases j <;> simp [meanErrorVec, g]

lemma meanErrorVec_eq (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    meanErrorVec P dStep q I J ε βStar k j =
      (1 - dStep j * featureCovDiag q j) ^ k * (-βStar j) := by
  induction k with
  | zero => simp [meanErrorVec_zero]
  | succ k ih => rw [meanErrorVec_succ h, ih, pow_succ']; ring

lemma meanErrorVec_eq_noiseless_mean (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) (j : Fin 2) :
    meanErrorVec P dStep q I J ε βStar k j =
      ∫ ω, noiselessErrorVec dStep q I J βStar k ω j ∂P := by
  rw [meanErrorVec_eq h, ← meanErrorVec_eq (isFreshBinarySGD_noiseless h) dStep βStar k j,
    meanErrorVec_def]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    congrFun (noiselessErrorVec_def dStep q I J βStar k ω).symm j)

/-- Matched-rate comparison (`main.tex:318-324`): setting `η_U = 4h` and `η_S = h` gives equal
common-coordinate mean trajectories, shrinks rare-coordinate mean error by `1 - h` vs `1 - 4hb`,
and increases one-step rare observation-noise variance from `16h²bσ²` to `h²σ²/b`. -/
theorem matched_rate_mean_comparison (h_sgd : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (h : ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    let sU : Fin 2 → ℝ := ![1, 1]
    let sS : Fin 2 → ℝ := ![1 / 2, Real.sqrt (rareVar q)]
    let dU : Fin 2 → ℝ := fun i ↦ (4 * h) * ((sU i)⁻¹ ^ 2)
    let dS : Fin 2 → ℝ := fun i ↦ h * ((sS i)⁻¹ ^ 2)
    ∫ ω, (sgdIterate sU (4 * h) q I J ε βStar k ω 0 - βStar 0) ∂P =
      ∫ ω, (sgdIterate sS h q I J ε βStar k ω 0 - βStar 0) ∂P ∧
    ∫ ω, (sgdIterate sU (4 * h) q I J ε βStar k ω 1 - βStar 1) ∂P =
      (1 - 4 * h * rareVar q) ^ k * (-βStar 1) ∧
    ∫ ω, (sgdIterate sS h q I J ε βStar k ω 1 - βStar 1) ∂P =
      (1 - h) ^ k * (-βStar 1) ∧
    σSq * (noiseCovMatrix dU q 1) 1 1 = 16 * h ^ 2 * rareVar q * σSq ∧
    σSq * (noiseCovMatrix dS q 1) 1 1 = h ^ 2 * σSq / rareVar q := by
  intro sU sS dU dS
  have hb : 0 < rareVar q := rareVar_pos h_sgd.hq_pos (by linarith [h_sgd.hq_lt])
  have hdiag : ∀ (sScale : Fin 2 → ℝ) (η : ℝ) (m : ℕ) (ω : Ω) (j : Fin 2),
      sgdIterate sScale η q I J ε βStar m ω j =
        diagStepIterate (fun i ↦ η * ((sScale i)⁻¹ ^ 2)) q I J ε βStar m ω j := by
    intro sScale η m ω j
    induction m generalizing j with
    | zero => simp
    | succ m ih => rw [sgdIterate_succ, diagStepIterate_succ, ih 0, ih 1, ih j]
  have heqU : ∀ j, (fun ω ↦ sgdIterate sU (4 * h) q I J ε βStar k ω j - βStar j) =
      fun ω ↦ diagStepIterate dU q I J ε βStar k ω j - βStar j := fun j ↦ by
    ext ω; rw [hdiag]
  have heqS : ∀ j, (fun ω ↦ sgdIterate sS h q I J ε βStar k ω j - βStar j) =
      fun ω ↦ diagStepIterate dS q I J ε βStar k ω j - βStar j := fun j ↦ by
    ext ω; rw [hdiag]
  have hdU1 : dU 1 = 4 * h := by simp [dU, sU]
  have hdS0 : dS 0 = 4 * h := by simp [dS, sS]; ring
  have hdS1 : dS 1 = h / rareVar q := by
    simp [dS, sS, inv_pow, Real.sq_sqrt hb.le, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [heqU 0, heqS 0]
    change meanErrorVec P dU q I J ε βStar k 0 = meanErrorVec P dS q I J ε βStar k 0
    rw [meanErrorVec_eq h_sgd, meanErrorVec_eq h_sgd, show dU 0 = 4 * h by simp [dU, sU], hdS0]
  · rw [heqU 1]; change meanErrorVec P dU q I J ε βStar k 1 = _
    rw [meanErrorVec_eq h_sgd, hdU1]; simp
  · rw [heqS 1]; change meanErrorVec P dS q I J ε βStar k 1 = _
    rw [meanErrorVec_eq h_sgd, hdS1]; simp [div_mul_cancel₀ _ hb.ne']
  · simp [noiseCovMatrix_def, featureCovMatrix_def, hdU1]; ring
  · simp only [noiseCovMatrix_def, Finset.range_one, Finset.sum_singleton, Function.iterate_zero,
      id_eq, featureCovMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two,
      Fin.isValue, featureCovDiag_one, hdS1]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h01, h10, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb.ne']

omit [IsProbabilityMeasure P] in
/-- `varianceStepOp` preserves positive semidefiniteness for `0 < q < 1 / 2`. -/
lemma varianceStepOp_posSemidef (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) {V : Matrix (Fin 2) (Fin 2) ℝ} (hV : V.PosSemidef) :
    (varianceStepOp dStep q V).PosSemidef := by
  let F : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun p ↦
    let S := stepMatrix dStep ![p.1 - 1 / 2, p.2 - q]
    S * V * Sᵀ
  have hS_psd : ∀ p : ℝ × ℝ, (F p).PosSemidef := fun p ↦ by
    have hSt : (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q])ᴴ =
        (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q])ᵀ := by ext i j; rfl
    simpa [F, hSt] using hV.mul_mul_conjTranspose_same (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q])
  have hcomb : varianceStepOp dStep q V =
      ((1 / 2 : ℝ) * q) • F (1, 1) + ((1 / 2 : ℝ) * (1 - q)) • F (1, 0) +
        ((1 / 2 : ℝ) * q) • F (0, 1) + ((1 / 2 : ℝ) * (1 - q)) • F (0, 0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [F, varianceStepOp_def, stepMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
        rareDiagMultiplier_def, rareVar_def] <;> ring
  have hq0 : 0 ≤ q := h.hq_pos.le
  have hq1 : 0 ≤ 1 - q := by linarith [h.hq_lt]
  rw [hcomb]
  exact (((hS_psd (1, 1)).smul (by positivity)).add ((hS_psd (1, 0)).smul (by positivity))).add
    ((hS_psd (0, 1)).smul (by positivity)) |>.add ((hS_psd (0, 0)).smul (by positivity))

omit [IsProbabilityMeasure P] in
/-- Observation-noise covariance matrix `N_k` is positive semidefinite. -/
lemma noiseCovMatrix_posSemidef (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (k : ℕ) : (noiseCovMatrix dStep q k).PosSemidef := by
  have hb0 : 0 ≤ rareVar q := (rareVar_pos h.hq_pos (by linarith [h.hq_lt])).le
  have hC : (featureCovMatrix q).PosSemidef := by
    rw [featureCovMatrix_def, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp [hb0]
  have hDCD :
      (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep).PosSemidef := by
    have hD : (Matrix.diagonal dStep)ᴴ = Matrix.diagonal dStep := by
      rw [Matrix.diagonal_conjTranspose]; ext i j; simp
    simpa [hD] using hC.mul_mul_conjTranspose_same (Matrix.diagonal dStep)
  induction k with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ k ih => rw [noiseCovMatrix_succ]; exact (varianceStepOp_posSemidef h dStep ih).add hDCD

omit [IsProbabilityMeasure P] in
private lemma posSemidef_of_integral_mul (Z : Fin 2 → Ω → ℝ) (hZ : ∀ i, MemLp (Z i) 2 P) :
    (Matrix.of fun i j ↦ ∫ ω, Z i ω * Z j ω ∂P).PosSemidef := by
  have hInt : ∀ i j, Integrable (fun ω ↦ Z i ω * Z j ω) P := fun i j ↦
    (hZ i).integrable_mul (hZ j)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [mul_comm]) fun x ↦ ?_
  have h01 : Integrable (fun ω ↦ (x 0 * x 0) * (Z 0 ω * Z 0 ω) +
      (x 0 * x 1) * (Z 0 ω * Z 1 ω)) P :=
    ((hInt 0 0).const_mul _).add ((hInt 0 1).const_mul _)
  have h10 : Integrable (fun ω ↦ (x 1 * x 0) * (Z 1 ω * Z 0 ω) +
      (x 1 * x 1) * (Z 1 ω * Z 1 ω)) P :=
    ((hInt 1 0).const_mul _).add ((hInt 1 1).const_mul _)
  have hlin : (fun ω ↦ (x 0 * Z 0 ω + x 1 * Z 1 ω) ^ 2) =
      fun ω ↦ ((x 0 * x 0) * (Z 0 ω * Z 0 ω) + (x 0 * x 1) * (Z 0 ω * Z 1 ω)) +
        ((x 1 * x 0) * (Z 1 ω * Z 0 ω) + (x 1 * x 1) * (Z 1 ω * Z 1 ω)) := by ext ω; ring
  have hsum : star x ⬝ᵥ ((Matrix.of fun i j ↦ ∫ ω, Z i ω * Z j ω ∂P) *ᵥ x) =
      ∫ ω, (x 0 * Z 0 ω + x 1 * Z 1 ω) ^ 2 ∂P := by
    rw [hlin, integral_add h01 h10,
      integral_add ((hInt 0 0).const_mul _) ((hInt 0 1).const_mul _),
      integral_add ((hInt 1 0).const_mul _) ((hInt 1 1).const_mul _)]
    simp_rw [integral_const_mul]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hsum]; exact integral_nonneg fun ω ↦ sq_nonneg _

/-- Feature-sampling covariance matrix `A_k` is positive semidefinite. -/
lemma samplingCovMatrix_posSemidef (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    (samplingCovMatrix P dStep q I J βStar k).PosSemidef := by
  let Z : Fin 2 → Ω → ℝ := fun i ω ↦
    noiselessErrorVec dStep q I J βStar k ω i -
      ∫ ω', noiselessErrorVec dStep q I J βStar k ω' i ∂P
  have hZ : ∀ i, MemLp (Z i) 2 P := fun i ↦ by
    have h0 := memLp_diagStepIterate_sub (isFreshBinarySGD_noiseless h) dStep βStar k i
    have heq : (fun ω ↦ noiselessErrorVec dStep q I J βStar k ω i) =
        fun ω ↦ diagStepIterate dStep q I J (fun _ _ ↦ 0) βStar k ω i - βStar i := by
      ext ω; exact congrFun (noiselessErrorVec_def dStep q I J βStar k ω) i
    exact (heq ▸ h0).sub (memLp_const _)
  simpa only [samplingCovMatrix_def] using posSemidef_of_integral_mul Z hZ

/-- Error second-moment matrix `V_k` is positive semidefinite. -/
lemma errorSecondMomentMatrix_posSemidef (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    (errorSecondMomentMatrix P dStep q I J ε βStar k).PosSemidef := by
  simpa only [errorSecondMomentMatrix_def] using
    posSemidef_of_integral_mul (fun i ω ↦ diagStepIterate dStep q I J ε βStar k ω i - βStar i)
      (memLp_diagStepIterate_sub h dStep βStar k)

/-- Exact integral representation `T_D(V) = E[(I - D x_k x_kᵀ) V (I - x_k x_kᵀ D)]`
(`main.tex:1821`). -/
lemma varianceStepOp_eq_integral (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (V : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (i j : Fin 2) :
    varianceStepOp dStep q V i j =
      ∫ ω, (stepMatrix dStep (centeredFeature q I J k ω) * V *
        (stepMatrix dStep (centeredFeature q I J k ω))ᵀ) i j ∂P := by
  have heq : (fun ω ↦ (stepMatrix dStep (centeredFeature q I J k ω) * V *
      (stepMatrix dStep (centeredFeature q I J k ω))ᵀ) i j) = fun ω ↦
      (fun p : ℝ × ℝ ↦ (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] * V *
        (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q])ᵀ) i j) (I k ω, J k ω) := by
    ext ω; simp [centeredFeature_def]
  rw [heq]
  have hcomp := integral_comp_IJ h k (fun p : ℝ × ℝ ↦
      (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] * V *
        (stepMatrix dStep ![p.1 - 1 / 2, p.2 - q])ᵀ) i j) (by
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.transpose_apply, stepMatrix_apply, Fin.sum_univ_two] <;>
      fun_prop)
  rw [hcomp]
  fin_cases i <;> fin_cases j <;>
    simp [varianceStepOp_def, stepMatrix_apply, Matrix.mul_apply, Fin.sum_univ_two,
      rareDiagMultiplier_def, rareVar_def] <;> ring

/-- Matrix recurrence `V_{k+1} = T_D(V_k) + σSq • (D C D)` for the error second-moment matrix. -/
lemma errorSecondMomentMatrix_succ (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    errorSecondMomentMatrix P dStep q I J ε βStar (k + 1) =
      varianceStepOp dStep q (errorSecondMomentMatrix P dStep q I J ε βStar k) +
        σSq • (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep) := by
  ext i j
  let δ : Fin 2 → Ω → ℝ := fun r ω ↦ diagStepIterate dStep q I J ε βStar k ω r - βStar r
  have hδ_L2 : ∀ r : Fin 2, MemLp (δ r) 2 P := memLp_diagStepIterate_sub h dStep βStar k
  let a : Fin 2 → Fin 2 → ℝ × ℝ × ℝ → ℝ := fun r c z ↦
    stepMatrix dStep ![z.1 - 1 / 2, z.2.1 - q] r c
  let bObs : Fin 2 → ℝ × ℝ × ℝ → ℝ := fun r z ↦
    dStep r * (![z.1 - 1 / 2, z.2.1 - q] : Fin 2 → ℝ) r * z.2.2
  have ha_m : ∀ r c, Measurable (a r c) := fun r c ↦ measurable_stepMatrix_entry dStep r c
  have hb_m : ∀ r, Measurable (bObs r) := fun r ↦ by
    fin_cases r <;> simp only [bObs] <;> fun_prop
  let termA : Fin 2 → Fin 2 → Ω → ℝ := fun r s ω ↦
    (a i r (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω)) * (δ r ω * δ s ω)
  let termB : Fin 2 → Ω → ℝ := fun r ω ↦
    (a i r (I k ω, J k ω, ε k ω) * bObs j (I k ω, J k ω, ε k ω)) * δ r ω
  let termC : Fin 2 → Ω → ℝ := fun s ω ↦
    (bObs i (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω)) * δ s ω
  let termN : Ω → ℝ := fun ω ↦ bObs i (I k ω, J k ω, ε k ω) * bObs j (I k ω, J k ω, ε k ω)
  have hia2 : ∀ r s, Integrable
      (fun ω ↦ a i r (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω)) P := fun r s ↦
    (integrable_centeredFeature_fn h k (fun x ↦ stepMatrix dStep x i r * stepMatrix dStep x j s)
      ((measurable_stepMatrix_entry_vec dStep i r).mul
        (measurable_stepMatrix_entry_vec dStep j s))).congr
      (Filter.Eventually.of_forall fun ω ↦ by simp [a, centeredFeature_def])
  have hiab : ∀ r c s, Integrable
      (fun ω ↦ a r c (I k ω, J k ω, ε k ω) * bObs s (I k ω, J k ω, ε k ω)) P := fun r c s ↦
    (integrable_centeredFeature_fn_mul_noise h k
      (fun x ↦ stepMatrix dStep x r c * (dStep s * x s))
      ((measurable_stepMatrix_entry_vec dStep r c).mul (by fun_prop))).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        fin_cases s <;> (simp [a, bObs, centeredFeature_def]; ring))
  have hiN : Integrable termN P :=
    (integrable_centeredFeature_fn_mul_noise_sq h k
      (fun x ↦ (dStep i * x i) * (dStep j * x j)) (by fun_prop)).congr
      (Filter.Eventually.of_forall fun ω ↦ by
        fin_cases i <;> fin_cases j <;> (simp [termN, bObs]; ring))
  have hiA : ∀ r s, Integrable (termA r s) P := fun r s ↦
    integrable_obs_fn_mul_past h dStep βStar k ((ha_m i r).mul (ha_m j s)) (hia2 r s)
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ (β r - βStar r) * (β s - βStar s))
      ((hδ_L2 r).integrable_mul (hδ_L2 s))
  have hiB : ∀ r, Integrable (termB r) P := fun r ↦
    integrable_obs_fn_mul_past h dStep βStar k ((ha_m i r).mul (hb_m j)) (hiab i r j)
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ β r - βStar r)
      ((hδ_L2 r).integrable one_le_two)
  have hiC : ∀ s, Integrable (termC s) P := fun s ↦ by
    have hi :
        Integrable (fun ω ↦ bObs i (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω)) P := by
      simpa only [mul_comm] using hiab j s i
    exact integrable_obs_fn_mul_past h dStep βStar k ((hb_m i).mul (ha_m j s)) hi
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ β s - βStar s)
      ((hδ_L2 s).integrable one_le_two)
  have hexp : (fun ω ↦ (diagStepIterate dStep q I J ε βStar (k + 1) ω i - βStar i) *
      (diagStepIterate dStep q I J ε βStar (k + 1) ω j - βStar j)) = fun ω ↦
      (((termA 0 0 ω + termA 0 1 ω) + (termA 1 0 ω + termA 1 1 ω)) +
        ((termB 0 ω + termB 1 ω) + (termC 0 ω + termC 1 ω))) + termN ω := by
    ext ω; rw [diagStepIterate_sub_succ, diagStepIterate_sub_succ]
    simp only [termA, termB, termC, termN, a, bObs, δ, centeredFeature_def]; ring
  have heB : ∀ r, ∫ ω, termB r ω ∂P = 0 := fun r ↦ by
    have hsplit := integral_obs_fn_mul_past h dStep βStar k ((ha_m i r).mul (hb_m j))
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ β r - βStar r)
    have h0 : ∫ ω, a i r (I k ω, J k ω, ε k ω) * bObs j (I k ω, J k ω, ε k ω) ∂P = 0 := by
      have heq : (fun ω ↦ a i r (I k ω, J k ω, ε k ω) * bObs j (I k ω, J k ω, ε k ω)) =
          fun ω ↦ (stepMatrix dStep (centeredFeature q I J k ω) i r *
            (dStep j * centeredFeature q I J k ω j)) * ε k ω := by
        ext ω; fin_cases j <;> (simp [a, bObs, centeredFeature_def]; ring)
      rw [heq]
      exact integral_centeredFeature_fn_mul_noise_eq_zero h k
        (fun x ↦ stepMatrix dStep x i r * (dStep j * x j))
        ((measurable_stepMatrix_entry_vec dStep i r).mul (by fun_prop))
    change ∫ ω, (a i r * bObs j) (I k ω, J k ω, ε k ω) *
        (fun β : Fin 2 → ℝ ↦ β r - βStar r) (diagStepIterate dStep q I J ε βStar k ω) ∂P = 0
    rw [hsplit]; dsimp; rw [h0, zero_mul]
  have heC : ∀ s, ∫ ω, termC s ω ∂P = 0 := fun s ↦ by
    have hsplit := integral_obs_fn_mul_past h dStep βStar k ((hb_m i).mul (ha_m j s))
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ β s - βStar s)
    have h0 : ∫ ω, bObs i (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω) ∂P = 0 := by
      have heq : (fun ω ↦ bObs i (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω)) =
          fun ω ↦ (stepMatrix dStep (centeredFeature q I J k ω) j s *
            (dStep i * centeredFeature q I J k ω i)) * ε k ω := by
        ext ω; fin_cases i <;> (simp [a, bObs, centeredFeature_def]; ring)
      rw [heq]
      exact integral_centeredFeature_fn_mul_noise_eq_zero h k
        (fun x ↦ stepMatrix dStep x j s * (dStep i * x i))
        ((measurable_stepMatrix_entry_vec dStep j s).mul (by fun_prop))
    change ∫ ω, (bObs i * a j s) (I k ω, J k ω, ε k ω) *
        (fun β : Fin 2 → ℝ ↦ β s - βStar s) (diagStepIterate dStep q I J ε βStar k ω) ∂P = 0
    rw [hsplit]; dsimp; rw [h0, zero_mul]
  have heN : ∫ ω, termN ω ∂P =
      (σSq • (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep)) i j := by
    have heq : termN = fun ω ↦
        ((dStep i * centeredFeature q I J k ω i) * (dStep j * centeredFeature q I J k ω j)) *
          ε k ω ^ 2 := by
      ext ω; fin_cases i <;> fin_cases j <;> (simp [termN, bObs]; ring)
    rw [heq, integral_centeredFeature_fn_mul_noise_sq h k
      (fun x ↦ (dStep i * x i) * (dStep j * x j)) (by fun_prop)]
    have hIJ : ∫ ω, (dStep i * centeredFeature q I J k ω i) *
        (dStep j * centeredFeature q I J k ω j) ∂P =
        (Matrix.diagonal dStep * featureCovMatrix q * Matrix.diagonal dStep) i j := by
      have hheq : (fun ω ↦ (dStep i * centeredFeature q I J k ω i) *
          (dStep j * centeredFeature q I J k ω j)) = fun ω ↦
          (fun p : ℝ × ℝ ↦ (dStep i * (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ) i) *
            (dStep j * (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ) j)) (I k ω, J k ω) := by
        ext ω; simp [centeredFeature_def]
      rw [hheq, integral_comp_IJ h k (fun p : ℝ × ℝ ↦
        (dStep i * (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ) i) *
          (dStep j * (![p.1 - 1 / 2, p.2 - q] : Fin 2 → ℝ) j))
        (by fin_cases i <;> fin_cases j <;> fun_prop)]
      fin_cases i <;> fin_cases j <;>
        simp [featureCovMatrix_def, Matrix.mul_apply, Matrix.diagonal_apply, rareVar_def] <;> ring
    rw [hIJ]; simp [Matrix.smul_apply, smul_eq_mul]
  have heA : ∀ r s, ∫ ω, termA r s ω ∂P =
      (∫ ω, a i r (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω) ∂P) *
        errorSecondMomentMatrix P dStep q I J ε βStar k r s := fun r s ↦ by
    have hsplit := integral_obs_fn_mul_past h dStep βStar k ((ha_m i r).mul (ha_m j s))
      (by fun_prop : Measurable fun β : Fin 2 → ℝ ↦ (β r - βStar r) * (β s - βStar s))
    have hE : errorSecondMomentMatrix P dStep q I J ε βStar k r s =
        ∫ ω, (diagStepIterate dStep q I J ε βStar k ω r - βStar r) *
          (diagStepIterate dStep q I J ε βStar k ω s - βStar s) ∂P := rfl
    rw [hE]; simpa [termA] using hsplit
  have hcomp_a : ∀ r s, ∫ ω, a i r (I k ω, J k ω, ε k ω) * a j s (I k ω, J k ω, ε k ω) ∂P =
      (1 / 2 : ℝ) * (q * (stepMatrix dStep ![1 - 1 / 2, 1 - q] i r *
        stepMatrix dStep ![1 - 1 / 2, 1 - q] j s) +
        (1 - q) * (stepMatrix dStep ![1 - 1 / 2, 0 - q] i r *
        stepMatrix dStep ![1 - 1 / 2, 0 - q] j s)) +
      (1 / 2 : ℝ) * (q * (stepMatrix dStep ![0 - 1 / 2, 1 - q] i r *
        stepMatrix dStep ![0 - 1 / 2, 1 - q] j s) +
        (1 - q) * (stepMatrix dStep ![0 - 1 / 2, 0 - q] i r *
        stepMatrix dStep ![0 - 1 / 2, 0 - q] j s)) := fun r s ↦ by
    have hci := integral_comp_IJ h k (fun p : ℝ × ℝ ↦
      stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] i r *
        stepMatrix dStep ![p.1 - 1 / 2, p.2 - q] j s)
      (by fin_cases i <;> fin_cases j <;> fin_cases r <;> fin_cases s <;>
        simp only [stepMatrix_apply] <;> fun_prop)
    simpa [a] using hci
  have ha_eval :
      (∫ ω, a i 0 (I k ω, J k ω, ε k ω) * a j 0 (I k ω, J k ω, ε k ω) ∂P) *
        errorSecondMomentMatrix P dStep q I J ε βStar k 0 0 +
      ((∫ ω, a i 0 (I k ω, J k ω, ε k ω) * a j 1 (I k ω, J k ω, ε k ω) ∂P) *
        errorSecondMomentMatrix P dStep q I J ε βStar k 0 1 +
      ((∫ ω, a i 1 (I k ω, J k ω, ε k ω) * a j 0 (I k ω, J k ω, ε k ω) ∂P) *
        errorSecondMomentMatrix P dStep q I J ε βStar k 1 0 +
      (∫ ω, a i 1 (I k ω, J k ω, ε k ω) * a j 1 (I k ω, J k ω, ε k ω) ∂P) *
        errorSecondMomentMatrix P dStep q I J ε βStar k 1 1)) =
      (varianceStepOp dStep q (errorSecondMomentMatrix P dStep q I J ε βStar k)) i j := by
    rw [hcomp_a 0 0, hcomp_a 0 1, hcomp_a 1 0, hcomp_a 1 1]
    fin_cases i <;> fin_cases j <;>
      simp [varianceStepOp_def, stepMatrix_apply, rareDiagMultiplier_def, rareVar_def] <;> ring
  have hLHS : errorSecondMomentMatrix P dStep q I J ε βStar (k + 1) i j =
      ∫ ω, (diagStepIterate dStep q I J ε βStar (k + 1) ω i - βStar i) *
        (diagStepIterate dStep q I J ε βStar (k + 1) ω j - βStar j) ∂P := rfl
  have hA0 : Integrable (fun ω ↦ termA 0 0 ω + termA 0 1 ω) P := (hiA 0 0).add (hiA 0 1)
  have hA1 : Integrable (fun ω ↦ termA 1 0 ω + termA 1 1 ω) P := (hiA 1 0).add (hiA 1 1)
  have hB0 : Integrable (fun ω ↦ termB 0 ω + termB 1 ω) P := (hiB 0).add (hiB 1)
  have hC0 : Integrable (fun ω ↦ termC 0 ω + termC 1 ω) P := (hiC 0).add (hiC 1)
  rw [hLHS, Matrix.add_apply, hexp]
  erw [integral_add ((hA0.add hA1).add (hB0.add hC0)) hiN,
    integral_add (hA0.add hA1) (hB0.add hC0),
    integral_add hA0 hA1, integral_add (hiA 0 0) (hiA 0 1), integral_add (hiA 1 0) (hiA 1 1),
    integral_add hB0 hC0, integral_add (hiB 0) (hiB 1), integral_add (hiC 0) (hiC 1)]
  rw [heB 0, heB 1, heC 0, heC 1, heN, heA 0 0, heA 0 1, heA 1 0, heA 1 1, ← ha_eval]; ring

/-- Operator expansion `V_k = T_D^k(β* β*ᵀ) + σSq • N_k` (`main.tex:1823-1824`). -/
theorem errorSecondMomentMatrix_eq_varianceStepOp_iter
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    errorSecondMomentMatrix P dStep q I J ε βStar k =
      (varianceStepOp dStep q)^[k] (Matrix.of fun i j ↦ βStar i * βStar j) +
        σSq • noiseCovMatrix dStep q k := by
  induction k with
  | zero => simp [errorSecondMomentMatrix_zero]
  | succ k ih =>
      rw [errorSecondMomentMatrix_succ h, ih, varianceStepOp_add, varianceStepOp_smul,
        noiseCovMatrix_succ, smul_add, Function.iterate_succ_apply']
      abel

/-- Exact variance decomposition `V_k = e_k e_kᵀ + A_k + σSq • N_k`
(`eq:conference-decomposition`). -/
theorem errorSecondMomentMatrix_eq_decomp
    (h : IsFreshBinarySGD P I J ε ITest JTest q σSq)
    (dStep : Fin 2 → ℝ) (βStar : Fin 2 → ℝ) (k : ℕ) :
    errorSecondMomentMatrix P dStep q I J ε βStar k =
      Matrix.of (fun i j ↦ meanErrorVec P dStep q I J ε βStar k i *
          meanErrorVec P dStep q I J ε βStar k j) +
        samplingCovMatrix P dStep q I J βStar k +
        σSq • noiseCovMatrix dStep q k := by
  have h0 : errorSecondMomentMatrix P dStep q I J (fun _ _ ↦ 0) βStar k =
      (varianceStepOp dStep q)^[k] (Matrix.of fun i j ↦ βStar i * βStar j) := by
    simpa using errorSecondMomentMatrix_eq_varianceStepOp_iter
      (isFreshBinarySGD_noiseless h) dStep βStar k
  rw [errorSecondMomentMatrix_eq_varianceStepOp_iter h, ← h0]
  ext i j
  simp only [Matrix.add_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  let Z : Fin 2 → Ω → ℝ := fun r ω ↦ noiselessErrorVec dStep q I J βStar k ω r
  have hZL2 : ∀ r, MemLp (Z r) 2 P := fun r ↦ by
    have hr := memLp_diagStepIterate_sub (isFreshBinarySGD_noiseless h) dStep βStar k r
    have heq : Z r = fun ω ↦ diagStepIterate dStep q I J (fun _ _ ↦ 0) βStar k ω r - βStar r :=
      funext fun ω ↦ congrFun (noiselessErrorVec_def dStep q I J βStar k ω) r
    exact heq ▸ hr
  have hZint : ∀ r, Integrable (Z r) P := fun r ↦ (hZL2 r).integrable one_le_two
  have hZZint : Integrable (fun ω ↦ Z i ω * Z j ω) P := (hZL2 i).integrable_mul (hZL2 j)
  have hm : ∀ r, ∫ ω, Z r ω ∂P = meanErrorVec P dStep q I J ε βStar k r := fun r ↦
    (meanErrorVec_eq_noiseless_mean h dStep βStar k r).symm
  have hcov : samplingCovMatrix P dStep q I J βStar k i j =
      (∫ ω, Z i ω * Z j ω ∂P) -
        meanErrorVec P dStep q I J ε βStar k i * meanErrorVec P dStep q I J ε βStar k j := by
    let c0 : ℝ := ∫ ω', Z i ω' ∂P
    let c1 : ℝ := ∫ ω', Z j ω' ∂P
    have h1 : Integrable (fun ω ↦ Z i ω * Z j ω - c1 * Z i ω) P :=
      hZZint.sub ((hZint i).const_mul c1)
    have h2 : Integrable (fun ω ↦ c0 * Z j ω) P := (hZint j).const_mul c0
    have hexp : (fun ω ↦ (Z i ω - c0) * (Z j ω - c1)) =
        fun ω ↦ ((Z i ω * Z j ω - c1 * Z i ω) - c0 * Z j ω) + c0 * c1 := by ext ω; ring
    have hS : samplingCovMatrix P dStep q I J βStar k i j =
        ∫ ω, (Z i ω - c0) * (Z j ω - c1) ∂P := rfl
    rw [hS, hexp]
    erw [integral_add (h1.sub h2) (integrable_const _), integral_sub h1 h2,
      integral_sub hZZint ((hZint i).const_mul c1)]
    rw [integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [c0, c1]; rw [hm i, hm j]; ring
  have hV0 : errorSecondMomentMatrix P dStep q I J (fun _ _ ↦ 0) βStar k i j =
      ∫ ω, Z i ω * Z j ω ∂P := rfl
  rw [hV0, hcov]; ring

end VarianceDecomposition

end Papers.arxiv_2610_16845
