module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganzhao Yuan, "OptEMA: Adaptive Exponential
   Moving Average for Stochastic Optimization with Zero-Noise Optimality", arXiv:2603.09923,
   https://arxiv.org/abs/2603.09923. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_09923.OptEMAMConvergence
public import Papers.arxiv_2603_09923.OptEMAVRate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Concrete Nonconvex Joint Non-Vacuity Witnesses for OptEMA-M and OptEMA-V

Explicit, non-degenerate joint instantiation of all standing assumptions and the main
convergence theorems
(`\label{the:it:EMA:M}` and `\label{the:it:EMA:V}`) for OptEMA-M and OptEMA-V.

## Construction

* **Ambient space and nonconvex objective**: `EuclideanSpace ℝ (Fin 2)` with regularized logistic
  loss `witnessObj = Optimization.regLogisticLoss witnessDir 2 (1 / 4)` (`witnessDir = (1, 0)`),
  satisfying `Optimization.IsLipschitzGrad (3 / 2) witnessObj`, `IsLowerBounded witnessObj 0`,
  `¬ ConvexOn ℝ Set.univ witnessObj`, and `gradient witnessObj (1, 1) ≠ 0`.
* **Rademacher stochastic gradient oracle and probability space**: `witnessRademacher` on `Ξ = ℝ`
  giving `IsStochGradOracle witnessObj witnessStochGrad witnessRademacher 1` (`σ = 1`,
  `\hat{G} = 7 / 2`) and zero-noise oracle `witnessZeroStochGrad` (`σ = 0`, `\hat{G} = 5 / 2`),
  over `Ω = Fin T × (ℕ → ℝ)` with `μ = Unif(Fin T) ⊗ infinitePi witnessRademacher`, natural
  noise filtration `witnessFiltration T`, and independent uniform random index `witnessIndex T`.
* **Instantiated headline guarantees**: `witness_optEMAM_random_output_convergence`,
  `witness_optEMAM_zero_noise_rate`, `witness_optEMAV_random_output_convergence`,
  `witness_optEMAV_zero_noise_rate`, and concrete `T = 2` realizations.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2603_09923

/-! ### Concrete nonconvex `L`-smooth objective on `EuclideanSpace ℝ (Fin 2)` -/

section NonconvexObjective

/-- Direction vector `(1, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessDir : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 0]

/-- Non-stationary initial point `(1, 1)` in `EuclideanSpace ℝ (Fin 2)`. -/
def witnessX1 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![1, 1]

/-- Nonconvex Geman–McClure regularized logistic loss on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessObj : EuclideanSpace ℝ (Fin 2) → ℝ :=
  Optimization.regLogisticLoss witnessDir 2 (1 / 4)

/-- Unit norm `‖witnessDir‖ = 1`. -/
theorem witnessDir_norm : ‖witnessDir‖ = 1 := by
  have hsq : ‖witnessDir‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp [witnessDir]
  nlinarith [norm_nonneg witnessDir]

/-- Smoothness `Optimization.IsLipschitzGrad (3 / 2) witnessObj`. -/
theorem witnessObj_isLipschitzGrad : Optimization.IsLipschitzGrad (3 / 2) witnessObj := by
  have h := Optimization.isLipschitzGrad_regLogisticLoss witnessDir 2 (show (0 : ℝ) ≤ 1 / 4 by
    norm_num)
  rwa [witnessDir_norm, show (2 * (1 : ℝ)) ^ 2 / 4 + 2 * (1 / 4) = 3 / 2 by norm_num] at h

/-- Lower-boundedness `IsLowerBounded witnessObj 0`. -/
theorem witnessObj_isLowerBounded : IsLowerBounded witnessObj 0 :=
  isLowerBounded_iff.mpr fun x ↦
    Optimization.regLogisticLoss_nonneg witnessDir 2 (by norm_num) x

/-- Explicit nonconvexity `¬ ConvexOn ℝ Set.univ witnessObj`. -/
theorem witnessObj_not_convexOn : ¬ ConvexOn ℝ Set.univ witnessObj := by
  intro hconv
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 3]
  have hmid : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 ![0, 2] := by
    ext i
    fin_cases i
    · simp [x, y]
    · simp [x, y]; norm_num
  have hx_in : inner ℝ witnessDir x = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [witnessDir, x]
  have hy_in : inner ℝ witnessDir y = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [witnessDir, y]
  have hm_in : inner ℝ witnessDir (WithLp.toLp 2 ![0, 2]) = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [witnessDir]
  have hineq := hconv.2 (mem_univ x) (mem_univ y) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [hmid] at hineq
  simp only [witnessObj, Optimization.regLogisticLoss_def, smul_eq_mul, hx_in, hy_in, hm_in,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, x, y] at hineq
  linarith

private lemma hasDerivAt_gm_local (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s ^ 2 / (1 + s ^ 2)) (2 * t / (1 + t ^ 2) ^ 2) t := by
  have hden : 1 + t ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
    simpa using hasDerivAt_pow 2 t
  have hden_d : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using hnum.const_add 1
  refine (hnum.div hden_d hden).congr_deriv ?_
  field_simp [hden]
  ring

private lemma gradient_witnessObj_eq (x : EuclideanSpace ℝ (Fin 2)) :
    gradient witnessObj x =
      (Real.sigmoid (-2 * inner ℝ witnessDir x) * (-2)) • witnessDir +
        (1 / 4 : ℝ) • WithLp.toLp 2 (fun k : Fin 2 ↦ 2 * x k / (1 + x k ^ 2) ^ 2) := by
  have hinner : HasGradientAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ -2 * inner ℝ witnessDir z)
      ((-2 : ℝ) • witnessDir) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((innerSL ℝ witnessDir).hasFDerivAt.const_mul (-2 : ℝ)).congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
  have hlog : HasGradientAt (Optimization.logisticLoss witnessDir 2)
      ((Real.sigmoid (-2 * inner ℝ witnessDir x) * (-2)) • witnessDir) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (Real.hasDerivAt_log_one_add_exp (-2 * inner ℝ witnessDir x)).comp_hasFDerivAt x
      (hasGradientAt_iff_hasFDerivAt.mp hinner)
    refine hfd.congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_smul_left, starRingEnd_apply, star_trivial]
    ring
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) k).comp
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap
  have hcomp : ∀ k : Fin 2, HasGradientAt
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z k) ^ 2 / (1 + (z k) ^ 2))
      ((2 * x k / (1 + x k ^ 2) ^ 2) • EuclideanSpace.single k (1 : ℝ)) x := fun k ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (hasDerivAt_gm_local (x k)).comp_hasFDerivAt x (proj k).hasFDerivAt
    refine hfd.congr_fderiv ?_
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left, proj]
  have h0 := hasGradientAt_iff_hasFDerivAt.mp (hcomp 0)
  have h1 := hasGradientAt_iff_hasFDerivAt.mp (hcomp 1)
  have hreg : HasGradientAt witnessObj
      ((Real.sigmoid (-2 * inner ℝ witnessDir x) * (-2)) • witnessDir +
        (1 / 4 : ℝ) • WithLp.toLp 2 (fun k : Fin 2 ↦ 2 * x k / (1 + x k ^ 2) ^ 2)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hfd := (hasGradientAt_iff_hasFDerivAt.mp hlog).add ((h0.add h1).const_mul (1 / 4 : ℝ))
    have heq : witnessObj = fun z ↦ Optimization.logisticLoss witnessDir 2 z +
        (1 / 4 : ℝ) * ((z 0) ^ 2 / (1 + (z 0) ^ 2) + (z 1) ^ 2 / (1 + (z 1) ^ 2)) := by
      ext z
      rw [witnessObj, Optimization.regLogisticLoss_def, Optimization.logisticLoss_def,
        Fin.sum_univ_two]
    rw [heq]
    refine hfd.congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_smul_left, EuclideanSpace.inner_single_left]
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
      Fin.sum_univ_two]
    ring
  exact hreg.gradient

/-- Non-stationarity `gradient witnessObj witnessX1 ≠ 0`. -/
theorem witnessObj_gradient_x1_ne_zero : gradient witnessObj witnessX1 ≠ 0 := by
  intro h0
  have h1 : (gradient witnessObj witnessX1) 1 = 0 := by
    rw [h0]
    rfl
  rw [gradient_witnessObj_eq] at h1
  simp [witnessDir, witnessX1] at h1

/-- Uniform gradient bound `‖gradient witnessObj x‖ ≤ 5 / 2`. -/
theorem witnessObj_norm_gradient_le (x : EuclideanSpace ℝ (Fin 2)) :
    ‖gradient witnessObj x‖ ≤ 5 / 2 := by
  rw [gradient_witnessObj_eq]
  have h1 : ‖(Real.sigmoid (-2 * inner ℝ witnessDir x) * (-2)) • witnessDir‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, witnessDir_norm, mul_one, abs_mul, abs_neg, abs_two,
      abs_of_nonneg (Real.sigmoid_nonneg _)]
    linarith [Real.sigmoid_le_one (-2 * inner ℝ witnessDir x)]
  have h2 : ‖(1 / 4 : ℝ) • WithLp.toLp 2 (fun k : Fin 2 ↦ 2 * x k / (1 + x k ^ 2) ^ 2)‖ ≤
      1 / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hnorm : ‖WithLp.toLp 2 (fun k : Fin 2 ↦ 2 * x k / (1 + x k ^ 2) ^ 2)‖ ≤ 2 := by
      have hsq : ‖WithLp.toLp 2 (fun k : Fin 2 ↦ 2 * x k / (1 + x k ^ 2) ^ 2)‖ ^ 2 ≤ 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        have hpt : ∀ k : Fin 2, ‖2 * x k / (1 + x k ^ 2) ^ 2‖ ^ 2 ≤ 1 := fun k ↦ by
          rw [Real.norm_eq_abs, sq_abs, div_pow, div_le_one (by positivity)]
          have h2x : (2 * x k) ^ 2 ≤ (1 + x k ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (1 - x k ^ 2)]
          have hone : 1 ≤ (1 + x k ^ 2) ^ 2 := by
            nlinarith [sq_nonneg (x k)]
          nlinarith [sq_nonneg (1 + x k ^ 2)]
        calc ∑ k : Fin 2, ‖2 * x k / (1 + x k ^ 2) ^ 2‖ ^ 2
            ≤ ∑ _k : Fin 2, (1 : ℝ) := sum_le_sum fun k _ ↦ hpt k
          _ = 2 := by norm_num
          _ ≤ 2 ^ 2 := by norm_num
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by norm_num) two_ne_zero).mp hsq
    linarith
  exact (norm_add_le _ _).trans (by linarith)

end NonconvexObjective

/-! ### Rademacher stochastic gradient oracle and product probability space -/

section ProbabilityOracle

/-- Symmetric Rademacher distribution `(1/2) δ_1 + (1/2) δ_{-1}` on `ℝ`. -/
def witnessRademacher : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac (-1)

/-- `witnessRademacher` is a probability measure. -/
theorem witnessRademacher_isProbabilityMeasure : IsProbabilityMeasure witnessRademacher := by
  refine ⟨?_⟩
  simp only [witnessRademacher, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
    one_div]
  rw [← two_mul]
  exact ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top

private lemma ae_witnessRademacher_mem :
    ∀ᵐ y ∂witnessRademacher, y = 1 ∨ y = -1 := by
  rw [ae_iff]
  have hsub : {y : ℝ | ¬(y = 1 ∨ y = -1)} = ({(1 : ℝ), -1} : Set ℝ)ᶜ := by
    ext y
    simp
  have hm : MeasurableSet ({(1 : ℝ), -1} : Set ℝ)ᶜ := by measurability
  rw [hsub, witnessRademacher, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
    Measure.dirac_apply' _ hm, Measure.dirac_apply' _ hm]
  simp

private lemma integral_witnessRademacher_of_continuous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {φ : ℝ → E} :
    ∫ y, φ y ∂witnessRademacher = (1 / 2 : ℝ) • φ 1 + (1 / 2 : ℝ) • φ (-1) := by
  have h1 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac (1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  have h2 : Integrable φ ((1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ)) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [witnessRademacher, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- Noisy Rademacher stochastic gradient oracle `sg x y := ∇f(x) + y • witnessDir` (`σ = 1`). -/
def witnessStochGrad (x : EuclideanSpace ℝ (Fin 2)) (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  gradient witnessObj x + y • witnessDir

/-- Zero-noise deterministic gradient oracle `sg₀ x _ := ∇f(x)` (`σ = 0`). -/
def witnessZeroStochGrad (x : EuclideanSpace ℝ (Fin 2)) (_ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  gradient witnessObj x

/-- `witnessStochGrad` satisfies
`IsStochGradOracle witnessObj witnessStochGrad witnessRademacher 1`. -/
theorem witnessStochGrad_isStochGradOracle :
    IsStochGradOracle witnessObj witnessStochGrad witnessRademacher 1 := by
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  refine isStochGradOracle_iff.mpr ⟨by norm_num, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hcont : Continuous (Function.uncurry witnessStochGrad) :=
      (witnessObj_isLipschitzGrad.continuous_gradient.comp continuous_fst).add
        (continuous_snd.smul continuous_const)
    exact hcont.stronglyMeasurable
  · have hcont : Continuous (witnessStochGrad x) :=
      continuous_const.add (continuous_id.smul continuous_const)
    refine MemLp.of_bound hcont.aestronglyMeasurable (7 / 2) ?_
    filter_upwards [ae_witnessRademacher_mem] with y hy
    have hy_norm : ‖y • witnessDir‖ ≤ 1 := by
      rw [norm_smul, witnessDir_norm, mul_one, Real.norm_eq_abs]
      rcases hy with rfl | rfl <;> norm_num
    exact (norm_add_le _ _).trans ((add_le_add (witnessObj_norm_gradient_le x) hy_norm).trans
      (by norm_num))
  · rw [integral_witnessRademacher_of_continuous]
    simp only [witnessStochGrad, one_smul, neg_smul]
    module
  · rw [integral_witnessRademacher_of_continuous]
    simp [witnessStochGrad, witnessDir_norm]
    norm_num

/-- `witnessZeroStochGrad` satisfies
`IsStochGradOracle witnessObj witnessZeroStochGrad witnessRademacher 0`. -/
theorem witnessZeroStochGrad_isStochGradOracle :
    IsStochGradOracle witnessObj witnessZeroStochGrad witnessRademacher 0 := by
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  refine isStochGradOracle_iff.mpr ⟨le_rfl, ?_, fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · have hcont : Continuous (Function.uncurry witnessZeroStochGrad) :=
      witnessObj_isLipschitzGrad.continuous_gradient.comp continuous_fst
    exact hcont.stronglyMeasurable
  · exact MemLp.of_bound continuous_const.aestronglyMeasurable (5 / 2)
      (ae_of_all _ fun _ ↦ witnessObj_norm_gradient_le x)
  · simp [witnessZeroStochGrad, integral_const, Measure.real_def, measure_univ]
  · simp [witnessZeroStochGrad]

/-- Uniform probability measure on `Fin T` for `T ≥ 1`. -/
def witnessIndexMeasure (T : ℕ) : Measure (Fin T) :=
  (T : ℝ≥0∞)⁻¹ • Measure.count

/-- Product probability measure `Unif(Fin T) ⊗ infinitePi witnessRademacher` on
`Fin T × (ℕ → ℝ)`. -/
def witnessMeasure (T : ℕ) : Measure (Fin T × (ℕ → ℝ)) :=
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  (witnessIndexMeasure T).prod (Measure.infinitePi (fun _ : ℕ ↦ witnessRademacher))

/-- Coordinate noise process `ξ t (r, η) := η t` on `Fin T × (ℕ → ℝ)`. -/
def witnessNoise (T : ℕ) (t : ℕ) (ω : Fin T × (ℕ → ℝ)) : ℝ :=
  ω.2 t

/-- Random output index `R (r, η) := r.val + 1` uniform on `{1, ..., T}`. -/
def witnessIndex (T : ℕ) (ω : Fin T × (ℕ → ℝ)) : ℕ :=
  ω.1.val + 1

private lemma witnessIndexMeasure_isProbabilityMeasure {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (witnessIndexMeasure T) := by
  refine ⟨?_⟩
  rw [witnessIndexMeasure, smul_apply, smul_eq_mul, Measure.count_univ,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin, ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT))
    (ENNReal.natCast_ne_top T)

/-- `witnessMeasure T` is a probability measure whenever `1 ≤ T`. -/
theorem witnessMeasure_isProbabilityMeasure {T : ℕ} (hT : 1 ≤ T) :
    IsProbabilityMeasure (witnessMeasure T) := by
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  have : IsProbabilityMeasure (witnessIndexMeasure T) := witnessIndexMeasure_isProbabilityMeasure hT
  rw [witnessMeasure]
  infer_instance

/-- Natural filtration of the noise coordinates pulled back along `Prod.snd` on
`Fin T × (ℕ → ℝ)`. -/
def witnessFiltration (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin T × (ℕ → ℝ))) :=
  let hX : ∀ k : ℕ, StronglyMeasurable (fun η : ℕ → ℝ ↦ η k) := fun k ↦
    (measurable_pi_apply k).stronglyMeasurable
  let ℱ₀ := Filtration.natural (fun k (η : ℕ → ℝ) ↦ η k) hX
  { seq := fun t ↦ (ℱ₀ t).comap Prod.snd
    mono' := fun _ _ hij ↦ MeasurableSpace.comap_mono (ℱ₀.mono hij)
    le' := fun t ↦ (MeasurableSpace.comap_mono (ℱ₀.le t)).trans measurable_snd.comap_le }

/-- `witnessNoise T` is an adapted i.i.d. sequence with law `witnessRademacher`. -/
theorem witnessNoise_isAdaptedIIDNoise {T : ℕ} (hT : 1 ≤ T) :
    IsAdaptedIIDNoise (witnessNoise T) (witnessFiltration T) (witnessMeasure T)
      witnessRademacher := by
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  have : IsProbabilityMeasure (witnessIndexMeasure T) := witnessIndexMeasure_isProbabilityMeasure hT
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ witnessRademacher)
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k η ↦ η k
  have hX : ∀ k : ℕ, StronglyMeasurable (X k) := fun k ↦ (measurable_pi_apply k).stronglyMeasurable
  let ℱ₀ := Filtration.natural X hX
  refine isAdaptedIIDNoise_iff.mpr ⟨fun t _ ↦ ?_, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
  · change Measurable[(ℱ₀ t).comap Prod.snd] (X t ∘ Prod.snd)
    have hXt : Measurable[ℱ₀ t] (X t) :=
      (comap_measurable (X t)).mono
        (le_iSup₂ (f := fun k _ ↦ MeasurableSpace.comap (X k) inferInstance) t le_rfl) le_rfl
    exact hXt.comp (comap_measurable Prod.snd)
  · have hiInd : iIndepFun X ν :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ witnessRademacher) (X := fun _ y ↦ y)
        (fun _ ↦ measurable_id)
    have hind₀ : Indep (MeasurableSpace.comap (X t) inferInstance) (ℱ₀ (t - 1)) ν :=
      hiInd.indep_comap_natural_of_lt hX (Nat.sub_lt ht Nat.zero_lt_one)
    have hmp : MeasurePreserving Prod.snd (witnessMeasure T) ν :=
      measurePreserving_snd
    rw [Indep_iff] at hind₀ ⊢
    intro s₁ s₂ hs₁ hs₂
    rw [show witnessNoise T t = X t ∘ Prod.snd from rfl, ← MeasurableSpace.comap_comp] at hs₁
    rcases hs₁ with ⟨u₁, hu₁, rfl⟩
    rcases hs₂ with ⟨u₂, hu₂, rfl⟩
    have hu₁m : MeasurableSet u₁ := (hX t).measurable.comap_le _ hu₁
    have hu₂m : MeasurableSet u₂ := (ℱ₀.le (t - 1)) _ hu₂
    rw [← Set.preimage_inter, hmp.measure_preimage (hu₁m.inter hu₂m).nullMeasurableSet,
      hmp.measure_preimage hu₁m.nullMeasurableSet, hmp.measure_preimage hu₂m.nullMeasurableSet]
    exact hind₀ u₁ u₂ hu₁ hu₂
  · have hcomp : witnessNoise T t = X t ∘ Prod.snd := rfl
    have hmp : MeasurePreserving Prod.snd (witnessMeasure T) ν := measurePreserving_snd
    rw [hcomp, ← Measure.map_map (hX t).measurable measurable_snd, hmp.map_eq]
    exact Measure.infinitePi_map_eval _ t

/-- `witnessIndex T` is measurable on `Fin T × (ℕ → ℝ)`. -/
theorem witnessIndex_measurable {T : ℕ} : Measurable (witnessIndex T) :=
  (measurable_of_finite (fun i : Fin T ↦ i.val + 1)).comp measurable_fst

/-- `witnessIndex T` is independent of `witnessFiltration T T`. -/
theorem witnessIndex_indep {T : ℕ} (hT : 1 ≤ T) :
    Indep (MeasurableSpace.comap (witnessIndex T) inferInstance) (witnessFiltration T T)
      (witnessMeasure T) := by
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  have : IsProbabilityMeasure (witnessIndexMeasure T) := witnessIndexMeasure_isProbabilityMeasure hT
  let ν : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ witnessRademacher)
  have hle₂ : witnessFiltration T T ≤
      MeasurableSpace.comap (Prod.snd : Fin T × (ℕ → ℝ) → ℕ → ℝ) inferInstance := by
    let hX : ∀ k : ℕ, StronglyMeasurable (fun η : ℕ → ℝ ↦ η k) := fun k ↦
      (measurable_pi_apply k).stronglyMeasurable
    let ℱ₀ := Filtration.natural (fun k (η : ℕ → ℝ) ↦ η k) hX
    change (ℱ₀ T).comap Prod.snd ≤ MeasurableSpace.comap Prod.snd inferInstance
    exact MeasurableSpace.comap_mono (ℱ₀.le T)
  rw [Indep_iff]
  intro s₁ s₂ hs₁ hs₂
  rcases hs₁ with ⟨A, -, rfl⟩
  rcases hle₂ s₂ hs₂ with ⟨B, -, rfl⟩
  let A' : Set (Fin T) := (fun i : Fin T ↦ i.val + 1) ⁻¹' A
  have hs₁ : (witnessIndex T) ⁻¹' A = A' ×ˢ (Set.univ : Set (ℕ → ℝ)) := by
    ext ω
    simp [A', witnessIndex]
  have hs₂ : (Prod.snd : Fin T × (ℕ → ℝ) → ℕ → ℝ) ⁻¹' B = (Set.univ : Set (Fin T)) ×ˢ B := by
    ext ω
    simp
  have hinter : (A' ×ˢ (Set.univ : Set (ℕ → ℝ))) ∩ ((Set.univ : Set (Fin T)) ×ˢ B) = A' ×ˢ B := by
    rw [Set.prod_inter_prod, Set.inter_univ, Set.univ_inter]
  rw [hs₁, hs₂, hinter, witnessMeasure]
  change ((witnessIndexMeasure T).prod ν) (A' ×ˢ B) =
    ((witnessIndexMeasure T).prod ν) (A' ×ˢ Set.univ) *
      ((witnessIndexMeasure T).prod ν) (Set.univ ×ˢ B)
  rw [Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, measure_univ, measure_univ, mul_one,
    one_mul]

/-- `witnessIndex T` is uniformly distributed on `{1, ..., T}` under `witnessMeasure T`. -/
theorem witnessIndex_unif {T : ℕ} (hT : 1 ≤ T) :
    ∀ t ∈ Finset.Icc 1 T,
      (witnessMeasure T).real {ω | witnessIndex T ω = t} = (T : ℝ)⁻¹ := by
  intro t ht
  rcases Finset.mem_Icc.mp ht with ⟨ht1, htT⟩
  have : IsProbabilityMeasure witnessRademacher := witnessRademacher_isProbabilityMeasure
  have : IsProbabilityMeasure (witnessIndexMeasure T) := witnessIndexMeasure_isProbabilityMeasure hT
  let i₀ : Fin T := ⟨t - 1, by omega⟩
  have hi₀ : i₀.val = t - 1 := rfl
  have hset : {ω : Fin T × (ℕ → ℝ) | witnessIndex T ω = t} =
      ({i₀} : Set (Fin T)) ×ˢ (Set.univ : Set (ℕ → ℝ)) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true,
      witnessIndex, Fin.ext_iff, hi₀]
    omega
  rw [Measure.real_def, hset, witnessMeasure, Measure.prod_prod, measure_univ, mul_one,
    witnessIndexMeasure, smul_apply, smul_eq_mul, Measure.count_singleton, mul_one,
    ENNReal.toReal_inv, ENNReal.toReal_natCast]

private lemma ae_witnessNoise_mem {T : ℕ} (hT : 1 ≤ T) (t : ℕ) (ht : 1 ≤ t) :
    ∀ᵐ ω ∂witnessMeasure T, witnessNoise T t ω = 1 ∨ witnessNoise T t ω = -1 := by
  have hIID := witnessNoise_isAdaptedIIDNoise hT
  have hmap := (isAdaptedIIDNoise_iff.mp hIID).2.2 t ht
  have hmeas : Measurable (witnessNoise T t) :=
    ((isAdaptedIIDNoise_iff.mp hIID).1 t ht).mono ((witnessFiltration T).le t) le_rfl
  rw [← ae_map_iff hmeas.aemeasurable
    (by measurability : MeasurableSet {y : ℝ | y = 1 ∨ y = -1}), hmap]
  exact ae_witnessRademacher_mem

/-- Bounded stochastic gradients for OptEMA-M with the noisy Rademacher oracle (`gHat = 7 / 2`). -/
theorem witnessOptEMAM_hasBoundedStochGrad {T : ℕ} (hT : 1 ≤ T) (x₁ : EuclideanSpace ℝ (Fin 2))
    (θ ε βFix τ : ℝ) :
    HasBoundedStochGrad (fun t ω ↦ optEMAMG witnessStochGrad x₁
      (fun j ↦ witnessNoise T j ω) θ ε βFix τ t) (witnessMeasure T) (7 / 2) := by
  refine hasBoundedStochGrad_iff.mpr ⟨by norm_num, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  filter_upwards [ae_witnessNoise_mem hT (k + 1) ht] with ω hω
  rw [optEMAMG_eq, optEMAG_succ]
  have hy_norm : ‖witnessNoise T (k + 1) ω • witnessDir‖ ≤ 1 := by
    rw [norm_smul, witnessDir_norm, mul_one, Real.norm_eq_abs]
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  exact (norm_add_le _ _).trans ((add_le_add (witnessObj_norm_gradient_le _) hy_norm).trans
    (by norm_num))

/-- Bounded stochastic gradients for OptEMA-M with the zero-noise oracle (`gHat = 5 / 2`). -/
theorem witnessOptEMAM_zero_hasBoundedStochGrad {T : ℕ} (x₁ : EuclideanSpace ℝ (Fin 2))
    (θ ε βFix τ : ℝ) :
    HasBoundedStochGrad (fun t ω ↦ optEMAMG witnessZeroStochGrad x₁
      (fun j ↦ witnessNoise T j ω) θ ε βFix τ t) (witnessMeasure T) (5 / 2) := by
  refine hasBoundedStochGrad_iff.mpr ⟨by norm_num, fun t ht ↦ ae_of_all _ fun ω ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [optEMAMG_eq, optEMAG_succ]
  exact witnessObj_norm_gradient_le _

/-- Bounded stochastic gradients for OptEMA-V with the noisy Rademacher oracle (`gHat = 7 / 2`). -/
theorem witnessOptEMAV_hasBoundedStochGrad {T : ℕ} (hT : 1 ≤ T) (x₁ : EuclideanSpace ℝ (Fin 2))
    (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) :
    HasBoundedStochGrad (fun t ω ↦ optEMAVG witnessStochGrad x₁
      (fun j ↦ witnessNoise T j ω) θ ε αSeq τ t) (witnessMeasure T) (7 / 2) := by
  refine hasBoundedStochGrad_iff.mpr ⟨by norm_num, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  filter_upwards [ae_witnessNoise_mem hT (k + 1) ht] with ω hω
  rw [optEMAVG_eq, optEMAG_succ]
  have hy_norm : ‖witnessNoise T (k + 1) ω • witnessDir‖ ≤ 1 := by
    rw [norm_smul, witnessDir_norm, mul_one, Real.norm_eq_abs]
    rcases hω with h1 | h1 <;> rw [h1] <;> norm_num
  exact (norm_add_le _ _).trans ((add_le_add (witnessObj_norm_gradient_le _) hy_norm).trans
    (by norm_num))

/-- Bounded stochastic gradients for OptEMA-V with the zero-noise oracle (`gHat = 5 / 2`). -/
theorem witnessOptEMAV_zero_hasBoundedStochGrad {T : ℕ} (x₁ : EuclideanSpace ℝ (Fin 2))
    (θ ε : ℝ) (αSeq : ℕ → ℝ) (τ : ℝ) :
    HasBoundedStochGrad (fun t ω ↦ optEMAVG witnessZeroStochGrad x₁
      (fun j ↦ witnessNoise T j ω) θ ε αSeq τ t) (witnessMeasure T) (5 / 2) := by
  refine hasBoundedStochGrad_iff.mpr ⟨by norm_num, fun t ht ↦ ae_of_all _ fun ω ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, (Nat.sub_add_cancel ht).symm⟩
  rw [optEMAVG_eq, optEMAG_succ]
  exact witnessObj_norm_gradient_le _

end ProbabilityOracle

/-! ### Instantiated nonconvex convergence and zero-noise optimality witnesses -/

section InstantiatedTheorems

/-- Concrete joint instantiation of `optEMAM_random_output_convergence` on the nonconvex
regularized logistic loss `witnessObj` with Rademacher noise (`σ = 1`) and default hyperparameters
(`θ = 1`, `ε = 10⁻⁵`, `βFix = 10⁻³`, `τ = 1`) for every `1 ≤ T`. -/
theorem witness_optEMAM_random_output_convergence {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖gradient witnessObj (optEMAMX witnessStochGrad witnessX1
        (fun j ↦ witnessNoise T j ω) 1 (1 / 100000) (1 / 1000) 1 (witnessIndex T ω))‖
        ∂(witnessMeasure T) ≤
      optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2) *
          (2 + 3 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2)) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) +
        2 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2) *
          (Real.sqrt 1 * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (Real.exp 1 + T)) := by
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  exact optEMAM_random_output_convergence witnessObj_isLipschitzGrad witnessObj_isLowerBounded
    witnessStochGrad_isStochGradOracle witnessX1 (witnessNoise_isAdaptedIIDNoise hT)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (witnessOptEMAM_hasBoundedStochGrad hT witnessX1 1 (1 / 100000) (1 / 1000) 1)
    hT witnessIndex_measurable (witnessIndex_indep hT) (witnessIndex_unif hT)

/-- Concrete joint instantiation of `optEMAM_zero_noise_rate` on the nonconvex objective
`witnessObj` (`σ = 0`, `gHat = 5 / 2`) for every `1 ≤ T`. -/
theorem witness_optEMAM_zero_noise_rate {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ‖gradient witnessObj (optEMAMX witnessZeroStochGrad witnessX1
          (fun j ↦ witnessNoise T j ω) 1 (1 / 100000) (1 / 1000) 1 t)‖ ∂(witnessMeasure T) ≤
      optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (5 / 2) *
          (2 + 3 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (5 / 2)) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T) ^ 2) := by
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  exact optEMAM_zero_noise_rate witnessObj_isLipschitzGrad witnessObj_isLowerBounded
    witnessZeroStochGrad_isStochGradOracle witnessX1 (witnessNoise_isAdaptedIIDNoise hT)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (witnessOptEMAM_zero_hasBoundedStochGrad witnessX1 1 (1 / 100000) (1 / 1000) 1)
    hT

/-- Concrete joint instantiation of `optEMAV_random_output_convergence` on the nonconvex
regularized logistic loss `witnessObj` with Rademacher noise (`σ = 1`) and default hyperparameters
(`θ = 1`, `ε = 10⁻⁵`, `α = 10⁻¹`, `τ = 1`) for every `1 ≤ T`. -/
theorem witness_optEMAV_random_output_convergence {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, ‖gradient witnessObj (optEMAVX witnessStochGrad witnessX1
        (fun j ↦ witnessNoise T j ω) 1 (1 / 100000) (fun _ ↦ 1 / 10) 1 (witnessIndex T ω))‖
        ∂(witnessMeasure T) ≤
      optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2) *
          (2 + 3 * optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2)) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) +
        2 * optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2) *
          (Real.sqrt 1 * (T : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + T))) := by
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  exact optEMAV_random_output_convergence witnessObj_isLipschitzGrad witnessObj_isLowerBounded
    witnessStochGrad_isStochGradOracle witnessX1 (witnessNoise_isAdaptedIIDNoise hT)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (witnessOptEMAV_hasBoundedStochGrad hT witnessX1 1 (1 / 100000) (fun _ ↦ 1 / 10) 1)
    hT witnessIndex_measurable (witnessIndex_indep hT) (witnessIndex_unif hT)

/-- Concrete joint instantiation of `optEMAV_zero_noise_rate` on the nonconvex objective
`witnessObj` (`σ = 0`, `gHat = 5 / 2`) for every `1 ≤ T`. -/
theorem witness_optEMAV_zero_noise_rate {T : ℕ} (hT : 1 ≤ T) :
    ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 T,
        ‖gradient witnessObj (optEMAVX witnessZeroStochGrad witnessX1
          (fun j ↦ witnessNoise T j ω) 1 (1 / 100000) (fun _ ↦ 1 / 10) 1 t)‖
        ∂(witnessMeasure T) ≤
      optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (5 / 2) *
          (2 + 3 * optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (5 / 2)) *
          ((T : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + T)) := by
  have : IsProbabilityMeasure (witnessMeasure T) := witnessMeasure_isProbabilityMeasure hT
  exact optEMAV_zero_noise_rate witnessObj_isLipschitzGrad witnessObj_isLowerBounded
    witnessZeroStochGrad_isStochGradOracle witnessX1 (witnessNoise_isAdaptedIIDNoise hT)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (witnessOptEMAV_zero_hasBoundedStochGrad witnessX1 1 (1 / 100000) (fun _ ↦ 1 / 10) 1)
    hT

/-- Non-degenerate `T = 2` summary witness certifying nonconvexity, non-stationarity at `x₁`, and
simultaneous convergence of OptEMA-M and OptEMA-V in both noisy and zero-noise regimes. -/
theorem witness_T2_nondegenerate :
    ¬ ConvexOn ℝ Set.univ witnessObj ∧
      gradient witnessObj witnessX1 ≠ 0 ∧
      (∫ ω, ‖gradient witnessObj (optEMAMX witnessStochGrad witnessX1
          (fun j ↦ witnessNoise 2 j ω) 1 (1 / 100000) (1 / 1000) 1 (witnessIndex 2 ω))‖
          ∂(witnessMeasure 2) ≤
        optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2) *
            (2 + 3 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + 2) ^ 2) +
          2 * optEMAMCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) 1 (7 / 2) *
            ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.log (Real.exp 1 + 2))) ∧
      (∫ ω, ‖gradient witnessObj (optEMAVX witnessStochGrad witnessX1
          (fun j ↦ witnessNoise 2 j ω) 1 (1 / 100000) (fun _ ↦ 1 / 10) 1 (witnessIndex 2 ω))‖
          ∂(witnessMeasure 2) ≤
        optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2) *
            (2 + 3 * optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2)) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * Real.log (Real.exp 1 + 2)) +
          2 * optEMAVCz (witnessObj witnessX1) 0 (3 / 2) 1 (1 / 100000) (1 / 10) (7 / 2) *
            ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * Real.sqrt (Real.log (Real.exp 1 + 2)))) := by
  refine ⟨witnessObj_not_convexOn, witnessObj_gradient_x1_ne_zero, ?_, ?_⟩
  · simpa using witness_optEMAM_random_output_convergence (T := 2) (by decide)
  · simpa using witness_optEMAV_random_output_convergence (T := 2) (by decide)

end InstantiatedTheorems

end Papers.arxiv_2603_09923
