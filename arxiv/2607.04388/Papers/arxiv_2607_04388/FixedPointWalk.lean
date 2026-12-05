module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishaq Aden-Ali, "Optimal Online Discrepancy
   Minimization in Linear Time", arXiv:2607.04388, https://arxiv.org/abs/2607.04388. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2607_04388.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Fixed Point Walk (Section 2, Propositions 4 and 5)

Formalization of the single-coordinate Gaussian fixed point Markov chain from Section 2 of
Ishaq Aden-Ali, *Optimal Online Discrepancy Minimization in Linear Time* (`arXiv:2607.04388`):

- Transition probabilities `probPlus`, `probMinus`, `probZero` (`eq:markov_chain`).
- Markov kernels `fracSignKernel` and `gaussianWalkKernel` on `EuclideanSpace ℝ (Fin d)`.
- `gaussianWalkKernel_invariant` and `gaussian_markov_chain`: Proposition 4
  (`prop:gaussian_markov_chain`), proving that `G + δ • v ~ N(0, I_d)` whenever `G ~ N(0, I_d)`
  and `δ ∈ {-1, 0, 1}` has conditional transition probabilities `(p_v^-, p_v^0, p_v^+)`.
- `nice_probs`: Proposition 5 (`prop:nice_probs`), proving `p_v^+(x), p_v^-(x) ≤ 1/3` and
  `p_v^+(x) + p_v^-(x) ≥ 1/3` whenever `‖v‖ ≤ 1`.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2607_04388

/-! ## Transition probabilities and balance bounds (Proposition 5) -/

section TransitionProbabilities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Forward step probability `p_v^+(x) = (1/3) * min(1, exp(-⟪x, v⟫ - ‖v‖² / 2))`
from Section 2 (`eq:markov_chain`). -/
noncomputable def probPlus (v x : E) : ℝ :=
  (1 / 3 : ℝ) * min 1 (Real.exp (-⟪x, v⟫ - ‖v‖ ^ 2 / 2))

/-- Backward step probability `p_v^-(x) = (1/3) * min(1, exp(⟪x, v⟫ - ‖v‖² / 2))`
from Section 2 (`eq:markov_chain`). -/
noncomputable def probMinus (v x : E) : ℝ :=
  (1 / 3 : ℝ) * min 1 (Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2))

/-- Stay probability `p_v^0(x) = 1 - p_v^+(x) - p_v^-(x)` from Section 2 (`eq:markov_chain`). -/
noncomputable def probZero (v x : E) : ℝ :=
  1 - probPlus v x - probMinus v x

/-- Closed-form expression for `probPlus v x`. -/
theorem probPlus_eq_mul_min (v x : E) :
    probPlus v x = (1 / 3 : ℝ) * min 1 (Real.exp (-⟪x, v⟫ - ‖v‖ ^ 2 / 2)) := by
  rfl

/-- Closed-form expression for `probMinus v x`. -/
theorem probMinus_eq_mul_min (v x : E) :
    probMinus v x = (1 / 3 : ℝ) * min 1 (Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2)) := by
  rfl

/-- `probPlus v x` is strictly positive for all `v, x`. -/
theorem probPlus_pos (v x : E) : 0 < probPlus v x := by
  unfold probPlus
  positivity

/-- `probPlus v x` is nonnegative. -/
theorem probPlus_nonneg (v x : E) : 0 ≤ probPlus v x :=
  (probPlus_pos v x).le

/-- `probPlus v x` is bounded above by `1 / 3`. -/
theorem probPlus_le_third (v x : E) : probPlus v x ≤ 1 / 3 := by
  unfold probPlus
  nlinarith [min_le_left (1 : ℝ) (Real.exp (-⟪x, v⟫ - ‖v‖ ^ 2 / 2))]

/-- `probMinus v x` is strictly positive for all `v, x`. -/
theorem probMinus_pos (v x : E) : 0 < probMinus v x := by
  unfold probMinus
  positivity

/-- `probMinus v x` is nonnegative. -/
theorem probMinus_nonneg (v x : E) : 0 ≤ probMinus v x :=
  (probMinus_pos v x).le

/-- `probMinus v x` is bounded above by `1 / 3`. -/
theorem probMinus_le_third (v x : E) : probMinus v x ≤ 1 / 3 := by
  unfold probMinus
  nlinarith [min_le_left (1 : ℝ) (Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2))]

/-- `probZero v x` is bounded below by `1 / 3`. -/
theorem third_le_probZero (v x : E) : 1 / 3 ≤ probZero v x := by
  unfold probZero
  linarith [probPlus_le_third v x, probMinus_le_third v x]

/-- `probZero v x` is nonnegative. -/
theorem probZero_nonneg (v x : E) : 0 ≤ probZero v x := by
  linarith [third_le_probZero v x]

/-- The three transition probabilities sum to `1`. -/
theorem probPlus_add_probMinus_add_probZero (v x : E) :
    probPlus v x + probMinus v x + probZero v x = 1 := by
  unfold probZero
  ring

/-- Negating the step vector swaps `probPlus` and `probMinus`. -/
theorem probPlus_neg_left (v x : E) : probPlus (-v) x = probMinus v x := by
  unfold probPlus probMinus
  simp only [inner_neg_right, neg_neg, norm_neg]

/-- Negating the step vector swaps `probMinus` and `probPlus`. -/
theorem probMinus_neg_left (v x : E) : probMinus (-v) x = probPlus v x := by
  unfold probPlus probMinus
  simp only [inner_neg_right, norm_neg]

/-- Continuity of `probPlus v`. -/
@[fun_prop]
theorem continuous_probPlus (v : E) : Continuous (probPlus v) := by
  unfold probPlus
  fun_prop

/-- Continuity of `probMinus v`. -/
@[fun_prop]
theorem continuous_probMinus (v : E) : Continuous (probMinus v) := by
  unfold probMinus
  fun_prop

/-- Continuity of `probZero v`. -/
@[fun_prop]
theorem continuous_probZero (v : E) : Continuous (probZero v) := by
  unfold probZero
  fun_prop

/-- Measurability of `probPlus v` with respect to the Borel σ-algebra. -/
@[fun_prop]
theorem measurable_probPlus [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable (probPlus v) :=
  (continuous_probPlus v).measurable

/-- Measurability of `probMinus v` with respect to the Borel σ-algebra. -/
@[fun_prop]
theorem measurable_probMinus [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable (probMinus v) :=
  (continuous_probMinus v).measurable

/-- Measurability of `probZero v` with respect to the Borel σ-algebra. -/
@[fun_prop]
theorem measurable_probZero [MeasurableSpace E] [BorelSpace E] (v : E) :
    Measurable (probZero v) :=
  (continuous_probZero v).measurable

/-- Detailed-balance identity for the forward step:
`exp (-‖x - v‖² / 2) * p_v^+(x - v) = exp (-‖x‖² / 2) * p_v^-(x)`. -/
theorem exp_neg_half_norm_sq_mul_probPlus_sub (v x : E) :
    Real.exp (-‖x - v‖ ^ 2 / 2) * probPlus v (x - v) =
      Real.exp (-‖x‖ ^ 2 / 2) * probMinus v x := by
  unfold probPlus probMinus
  have h1 : Real.exp (-‖x - v‖ ^ 2 / 2) * ((1 / 3 : ℝ) *
      min 1 (Real.exp (-⟪x - v, v⟫ - ‖v‖ ^ 2 / 2))) =
      (1 / 3 : ℝ) * min (Real.exp (-‖x - v‖ ^ 2 / 2))
        (Real.exp (-‖x - v‖ ^ 2 / 2 + (-⟪x - v, v⟫ - ‖v‖ ^ 2 / 2))) := by
    rw [mul_left_comm, mul_min_of_nonneg _ _ (Real.exp_nonneg _), mul_one, ← Real.exp_add]
  have h2 : Real.exp (-‖x‖ ^ 2 / 2) * ((1 / 3 : ℝ) *
      min 1 (Real.exp (⟪x, v⟫ - ‖v‖ ^ 2 / 2))) =
      (1 / 3 : ℝ) * min (Real.exp (-‖x‖ ^ 2 / 2))
        (Real.exp (-‖x‖ ^ 2 / 2 + (⟪x, v⟫ - ‖v‖ ^ 2 / 2))) := by
    rw [mul_left_comm, mul_min_of_nonneg _ _ (Real.exp_nonneg _), mul_one, ← Real.exp_add]
  rw [h1, h2]
  have hnorm : ‖x - v‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, v⟫ + ‖v‖ ^ 2 := norm_sub_sq_real x v
  have hexp1 : -‖x - v‖ ^ 2 / 2 + (-⟪x - v, v⟫ - ‖v‖ ^ 2 / 2) = -‖x‖ ^ 2 / 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, hnorm]
    ring
  have hexp2 : -‖x‖ ^ 2 / 2 + (⟪x, v⟫ - ‖v‖ ^ 2 / 2) = -‖x - v‖ ^ 2 / 2 := by
    rw [hnorm]
    ring
  rw [hexp1, hexp2, min_comm]

/-- Detailed-balance identity for the backward step:
`exp (-‖x + v‖² / 2) * p_v^-(x + v) = exp (-‖x‖² / 2) * p_v^+(x)`. -/
theorem exp_neg_half_norm_sq_mul_probMinus_add (v x : E) :
    Real.exp (-‖x + v‖ ^ 2 / 2) * probMinus v (x + v) =
      Real.exp (-‖x‖ ^ 2 / 2) * probPlus v x := by
  simpa [sub_neg_eq_add, probPlus_neg_left, probMinus_neg_left] using
    exp_neg_half_norm_sq_mul_probPlus_sub (-v) x

/-- **Proposition 5 (`prop:nice_probs`)**: If `‖v‖ ≤ 1`, then for every `x`,
`p_v^+(x) ≤ 1/3`, `p_v^-(x) ≤ 1/3`, and `p_v^+(x) + p_v^-(x) ≥ 1/3`. -/
theorem nice_probs {v : E} (hv : ‖v‖ ≤ 1) (x : E) :
    probPlus v x ≤ 1 / 3 ∧ probMinus v x ≤ 1 / 3 ∧ 1 / 3 ≤ probPlus v x + probMinus v x := by
  refine ⟨probPlus_le_third v x, probMinus_le_third v x, ?_⟩
  set z : ℝ := ⟪x, v⟫ with hz_def
  set r : ℝ := ‖v‖ ^ 2 / 2 with hr_def
  have hr_le : r ≤ 1 / 2 := by
    have hsq : ‖v‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg v]
    linarith [hr_def]
  by_cases hz1 : r ≤ z
  · have hmin : probMinus v x = 1 / 3 := by
      unfold probMinus
      rw [← hz_def, ← hr_def, min_eq_left (Real.one_le_exp (by linarith))]
      ring
    linarith [probPlus_nonneg v x]
  · by_cases hz2 : z ≤ -r
    · have hplus : probPlus v x = 1 / 3 := by
        unfold probPlus
        rw [← hz_def, ← hr_def, min_eq_left (Real.one_le_exp (by linarith))]
        ring
      linarith [probMinus_nonneg v x]
    · push Not at hz1 hz2
      have hp : probPlus v x = (1 / 3 : ℝ) * Real.exp (-z - r) := by
        unfold probPlus
        rw [← hz_def, ← hr_def, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
      have hm : probMinus v x = (1 / 3 : ℝ) * Real.exp (z - r) := by
        unfold probMinus
        rw [← hz_def, ← hr_def, min_eq_right (Real.exp_le_one_iff.mpr (by linarith))]
      have hcosh : 2 ≤ Real.exp (-z) + Real.exp z := by
        have hsq : 0 ≤ (Real.exp (z / 2) - Real.exp (-z / 2)) ^ 2 := sq_nonneg _
        have h1 : Real.exp (z / 2) ^ 2 = Real.exp z := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h2 : Real.exp (-z / 2) ^ 2 = Real.exp (-z) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        have h3 : Real.exp (z / 2) * Real.exp (-z / 2) = 1 := by
          rw [← Real.exp_add, show z / 2 + -z / 2 = 0 by ring, Real.exp_zero]
        nlinarith
      have hsum_eq : probPlus v x + probMinus v x =
          (1 / 3 : ℝ) * Real.exp (-r) * (Real.exp (-z) + Real.exp z) := by
        rw [hp, hm]
        have he1 : Real.exp (-z - r) = Real.exp (-r) * Real.exp (-z) := by
          rw [← Real.exp_add]; congr 1; ring
        have he2 : Real.exp (z - r) = Real.exp (-r) * Real.exp z := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1, he2]
        ring
      have hexp_r : Real.exp (-1 / 2 : ℝ) ≤ Real.exp (-r) :=
        Real.exp_le_exp.mpr (by linarith)
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2 : ℝ) := by
        have hlt : Real.exp (1 : ℝ) < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; norm_num
        have hle2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by nlinarith
        have hinv : Real.exp (-1 / 2 : ℝ) = (Real.exp (1 / 2 : ℝ))⁻¹ := by
          rw [← Real.exp_neg]; norm_num
        rw [hinv]
        have hinv_le : (2 : ℝ)⁻¹ ≤ (Real.exp (1 / 2 : ℝ))⁻¹ :=
          (inv_le_inv₀ (by norm_num) hpos).mpr hle2
        linarith
      rw [hsum_eq]
      nlinarith [Real.exp_nonneg (-r)]

end TransitionProbabilities

/-! ## Gaussian Markov chain kernels and invariance (Proposition 4) -/

section MarkovChain

variable {d : ℕ}

/-- Conditional distribution kernel of the fractional sign `δ ∈ {-1, 0, 1}` given the current state
`x ∈ ℝ^d`, assigning masses `p_v^-(x)`, `p_v^0(x)`, `p_v^+(x)` to `-1`, `0`, `1`. -/
noncomputable def fracSignKernel (v : EuclideanSpace ℝ (Fin d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) ℤ :=
  Kernel.mk (fun x ↦
    ENNReal.ofReal (probMinus v x) • Measure.dirac (-1 : ℤ) +
    ENNReal.ofReal (probZero v x) • Measure.dirac (0 : ℤ) +
    ENNReal.ofReal (probPlus v x) • Measure.dirac (1 : ℤ)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    fun_prop

/-- `fracSignKernel v` is a Markov kernel. -/
instance instIsMarkovKernelFracSignKernel (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (fracSignKernel v) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [fracSignKernel, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (probMinus_nonneg v x) (probZero_nonneg v x),
    ← ENNReal.ofReal_add (add_nonneg (probMinus_nonneg v x) (probZero_nonneg v x))
      (probPlus_nonneg v x)]
  have hsum : probMinus v x + probZero v x + probPlus v x = 1 := by
    linarith [probPlus_add_probMinus_add_probZero v x]
  rw [hsum, ENNReal.ofReal_one]

/-- Markov transition kernel of the Gaussian fixed point walk on `ℝ^d`: from `x`, transition to
`x - v`, `x`, or `x + v` with probabilities `p_v^-(x)`, `p_v^0(x)`, `p_v^+(x)`. -/
noncomputable def gaussianWalkKernel (v : EuclideanSpace ℝ (Fin d)) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  Kernel.mk (fun x ↦
    ENNReal.ofReal (probMinus v x) • Measure.dirac (x - v) +
    ENNReal.ofReal (probZero v x) • Measure.dirac x +
    ENNReal.ofReal (probPlus v x) • Measure.dirac (x + v)) <| by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    have h1 : Measurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (x - v)) :=
      (measurable_const.indicator hs).comp (measurable_id.sub measurable_const)
    have h2 : Measurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          x) :=
      measurable_const.indicator hs
    have h3 : Measurable
        (fun x : EuclideanSpace ℝ (Fin d) ↦ s.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞)
          (x + v)) :=
      (measurable_const.indicator hs).comp (measurable_id.add measurable_const)
    fun_prop

/-- `gaussianWalkKernel v` is a Markov kernel. -/
instance instIsMarkovKernelGaussianWalkKernel (v : EuclideanSpace ℝ (Fin d)) :
    IsMarkovKernel (gaussianWalkKernel v) := by
  refine ⟨fun x ↦ ⟨?_⟩⟩
  simp only [gaussianWalkKernel, Kernel.coe_mk, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (probMinus_nonneg v x) (probZero_nonneg v x),
    ← ENNReal.ofReal_add (add_nonneg (probMinus_nonneg v x) (probZero_nonneg v x))
      (probPlus_nonneg v x)]
  have hsum : probMinus v x + probZero v x + probPlus v x = 1 := by
    linarith [probPlus_add_probMinus_add_probZero v x]
  rw [hsum, ENNReal.ofReal_one]

/-- Evaluation of `gaussianWalkKernel v` on a measurable set `A ⊆ ℝ^d`. -/
theorem gaussianWalkKernel_apply_set (v : EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    gaussianWalkKernel v x A =
      ENNReal.ofReal (probMinus v x) * A.indicator 1 (x - v) +
      ENNReal.ofReal (probZero v x) * A.indicator 1 x +
      ENNReal.ofReal (probPlus v x) * A.indicator 1 (x + v) := by
  simp [gaussianWalkKernel, Measure.dirac_apply' _ hA]

/-- Integral identity for the Gaussian fixed point transition: for every measurable set `A ⊆ ℝ^d`,
the sum of the three transition integrals against `stdGaussian` equals `stdGaussian A`. -/
theorem lintegral_gaussianWalk_eq_stdGaussian (v : EuclideanSpace ℝ (Fin d))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : MeasurableSet A) :
    (∫⁻ x in (· - v) ⁻¹' A,
        ENNReal.ofReal (probMinus v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
    (∫⁻ x in A, ENNReal.ofReal (probZero v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
    (∫⁻ x in (· + v) ⁻¹' A,
        ENNReal.ofReal (probPlus v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
      stdGaussian (EuclideanSpace ℝ (Fin d)) A := by
  let γ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2)
  have hγ_nonneg : ∀ x, 0 ≤ γ x := fun x ↦ by
    dsimp [γ]
    positivity
  have hγ_meas : Measurable fun x ↦ ENNReal.ofReal (γ x) := by
    dsimp [γ]
    fun_prop
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (γ x) :=
    TauCeti.Probability.stdGaussian_eq_withDensity
  have hA_sub : MeasurableSet ((· - v) ⁻¹' A) := hA.preimage (measurable_id.sub measurable_const)
  have hA_add : MeasurableSet ((· + v) ⁻¹' A) := hA.preimage (measurable_id.add measurable_const)
  -- Step 1: Rewrite each integral against `stdGaussian` as a Lebesgue integral with density `γ`.
  rw [hstd, setLIntegral_withDensity_eq_setLIntegral_mul _ hγ_meas (by fun_prop) hA_sub,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hγ_meas (by fun_prop) hA,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hγ_meas (by fun_prop) hA_add,
    withDensity_apply _ hA]
  -- Step 2: Change variables `y = x - v` in the first integral and `y = x + v` in the third.
  have hshift_sub :
      ∫⁻ x in (· - v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probMinus v x) ∂volume =
      ∫⁻ y in A, ENNReal.ofReal (γ y) * ENNReal.ofReal (probPlus v y) ∂volume := by
    have hmp : MeasurePreserving (· + v) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
      measurePreserving_add_right volume v
    have hpre : (· + v) ⁻¹' ((· - v) ⁻¹' A) = A := by ext y; simp
    calc
      ∫⁻ x in (· - v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probMinus v x) ∂volume
          = ∫⁻ y in (· + v) ⁻¹' ((· - v) ⁻¹' A),
              ENNReal.ofReal (γ (y + v)) * ENNReal.ofReal (probMinus v (y + v)) ∂volume := by
              exact (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight v)
                (fun x ↦ ENNReal.ofReal (γ x) * ENNReal.ofReal (probMinus v x))
                ((· - v) ⁻¹' A)).symm
      _ = ∫⁻ y in A,
            ENNReal.ofReal (γ (y + v)) * ENNReal.ofReal (probMinus v (y + v)) ∂volume := by
            rw [hpre]
      _ = ∫⁻ y in A, ENNReal.ofReal (γ y) * ENNReal.ofReal (probPlus v y) ∂volume := by
            refine setLIntegral_congr_fun hA fun y _ ↦ ?_
            rw [← ENNReal.ofReal_mul (hγ_nonneg _), ← ENNReal.ofReal_mul (hγ_nonneg _)]
            congr 1
            dsimp [γ]
            rw [mul_assoc, exp_neg_half_norm_sq_mul_probMinus_add, ← mul_assoc]
  have hshift_add :
      ∫⁻ x in (· + v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probPlus v x) ∂volume =
      ∫⁻ y in A, ENNReal.ofReal (γ y) * ENNReal.ofReal (probMinus v y) ∂volume := by
    have hmp : MeasurePreserving (· - v) (volume : Measure (EuclideanSpace ℝ (Fin d))) volume :=
      measurePreserving_sub_right volume v
    have hpre : (· - v) ⁻¹' ((· + v) ⁻¹' A) = A := by ext y; simp
    calc
      ∫⁻ x in (· + v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probPlus v x) ∂volume
          = ∫⁻ y in (· - v) ⁻¹' ((· + v) ⁻¹' A),
              ENNReal.ofReal (γ (y - v)) * ENNReal.ofReal (probPlus v (y - v)) ∂volume := by
              exact (hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight v)
                (fun x ↦ ENNReal.ofReal (γ x) * ENNReal.ofReal (probPlus v x))
                ((· + v) ⁻¹' A)).symm
      _ = ∫⁻ y in A,
            ENNReal.ofReal (γ (y - v)) * ENNReal.ofReal (probPlus v (y - v)) ∂volume := by
            rw [hpre]
      _ = ∫⁻ y in A, ENNReal.ofReal (γ y) * ENNReal.ofReal (probMinus v y) ∂volume := by
            refine setLIntegral_congr_fun hA fun y _ ↦ ?_
            rw [← ENNReal.ofReal_mul (hγ_nonneg _), ← ENNReal.ofReal_mul (hγ_nonneg _)]
            congr 1
            dsimp [γ]
            rw [mul_assoc, exp_neg_half_norm_sq_mul_probPlus_sub, ← mul_assoc]
  change (∫⁻ x in (· - v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probMinus v x) ∂volume) +
      (∫⁻ x in A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probZero v x) ∂volume) +
      (∫⁻ x in (· + v) ⁻¹' A, ENNReal.ofReal (γ x) * ENNReal.ofReal (probPlus v x) ∂volume) = _
  rw [hshift_sub, hshift_add]
  -- Step 3: Combine the three integrands using `p_v^+(y) + p_v^0(y) + p_v^-(y) = 1`.
  rw [← lintegral_add_left (by fun_prop), ← lintegral_add_left (by fun_prop)]
  refine setLIntegral_congr_fun hA fun y _ ↦ ?_
  rw [← mul_add, ← mul_add,
    ← ENNReal.ofReal_add (probPlus_nonneg v y) (probZero_nonneg v y),
    ← ENNReal.ofReal_add (add_nonneg (probPlus_nonneg v y) (probZero_nonneg v y))
      (probMinus_nonneg v y)]
  have hsum : probPlus v y + probZero v y + probMinus v y = 1 := by
    linarith [probPlus_add_probMinus_add_probZero v y]
  rw [hsum, ENNReal.ofReal_one, mul_one]

/-- **Proposition 4 (`prop:gaussian_markov_chain`, kernel form)**: the standard Gaussian measure
`N(0, I_d)` is invariant under `gaussianWalkKernel v` for every `v ∈ ℝ^d`. -/
theorem gaussianWalkKernel_invariant (v : EuclideanSpace ℝ (Fin d)) :
    Kernel.Invariant (gaussianWalkKernel v) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  rw [Kernel.Invariant]
  ext A hA
  rw [Measure.bind_apply hA (gaussianWalkKernel v).aemeasurable]
  have heq : ∀ x, gaussianWalkKernel v x A =
      ((· - v) ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (probMinus v x)) x +
      A.indicator (fun x ↦ ENNReal.ofReal (probZero v x)) x +
      ((· + v) ⁻¹' A).indicator (fun x ↦ ENNReal.ofReal (probPlus v x)) x := fun x ↦ by
    classical
    rw [gaussianWalkKernel_apply_set v x hA]
    simp only [Set.indicator_apply, Set.mem_preimage, Pi.one_apply, mul_ite, mul_one, mul_zero]
  simp_rw [heq]
  have hA_sub : MeasurableSet ((· - v) ⁻¹' A) := hA.preimage (measurable_id.sub measurable_const)
  have hA_add : MeasurableSet ((· + v) ⁻¹' A) := hA.preimage (measurable_id.add measurable_const)
  rw [lintegral_add_left (by fun_prop), lintegral_add_left (by fun_prop),
    lintegral_indicator hA_sub, lintegral_indicator hA, lintegral_indicator hA_add]
  exact lintegral_gaussianWalk_eq_stdGaussian v hA

/-- **Proposition 4 (`prop:gaussian_markov_chain`)**: Fix `v ∈ ℝ^d` and let `G ~ N(0, I_d)`.
If `δ ∈ {-1, 0, 1}` satisfies the conditional law
`Pr(δ = -1 | G) = p_v^-(G)`, `Pr(δ = 1 | G) = p_v^+(G)`, `Pr(δ = 0 | G) = p_v^0(G)`,
then `G + δ • v ~ N(0, I_d)`. -/
theorem gaussian_markov_chain {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (v : EuclideanSpace ℝ (Fin d))
    {G : Ω → EuclideanSpace ℝ (Fin d)} {δ : Ω → ℤ}
    (hG : HasLaw G (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hδ_mem : ∀ᵐ ω ∂P, δ ω ∈ ({-1, 0, 1} : Set ℤ))
    (hδ_meas : AEMeasurable δ P)
    (h_neg : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P (G ⁻¹' A ∩ {ω | δ ω = -1}) =
        ∫⁻ x in A, ENNReal.ofReal (probMinus v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
    (h_pos : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P (G ⁻¹' A ∩ {ω | δ ω = 1}) =
        ∫⁻ x in A, ENNReal.ofReal (probPlus v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d)))
    (h_zero : ∀ A : Set (EuclideanSpace ℝ (Fin d)), MeasurableSet A →
      P (G ⁻¹' A ∩ {ω | δ ω = 0}) =
        ∫⁻ x in A, ENNReal.ofReal (probZero v x) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) :
    HasLaw (fun ω ↦ G ω + (δ ω : ℝ) • v) (stdGaussian (EuclideanSpace ℝ (Fin d))) P := by
  have hmeas : AEMeasurable (fun ω ↦ G ω + (δ ω : ℝ) • v) P := by
    have hδr : AEMeasurable (fun ω ↦ (δ ω : ℝ)) P :=
      (measurable_from_top : Measurable (Int.cast : ℤ → ℝ)).comp_aemeasurable hδ_meas
    exact hG.aemeasurable.add (hδr.smul_const v)
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply_of_aemeasurable hmeas hA]
  set S : Set Ω := (fun ω ↦ G ω + (δ ω : ℝ) • v) ⁻¹' A
  set Eneg : Set Ω := G ⁻¹' ((· - v) ⁻¹' A) ∩ {ω | δ ω = -1}
  set Ezero : Set Ω := G ⁻¹' A ∩ {ω | δ ω = 0}
  set Epos : Set Ω := G ⁻¹' ((· + v) ⁻¹' A) ∩ {ω | δ ω = 1}
  have hA_sub : MeasurableSet ((· - v) ⁻¹' A) := hA.preimage (measurable_id.sub measurable_const)
  have hA_add : MeasurableSet ((· + v) ⁻¹' A) := hA.preimage (measurable_id.add measurable_const)
  have hae : S =ᵐ[P] (Eneg ∪ Ezero ∪ Epos : Set Ω) := by
    filter_upwards [hδ_mem] with ω hω
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, S, Eneg,
      Ezero, Epos, Set.mem_insert_iff, Set.mem_singleton_iff] at hω ⊢
    rcases hω with h | h | h
    · simp [h, sub_eq_add_neg]
    · simp [h]
    · simp [h]
  have hdisj1 : Disjoint Eneg Ezero :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      have : (-1 : ℤ) = 0 := h1.2.symm.trans h2.2
      omega
  have hdisj2 : Disjoint (Eneg ∪ Ezero) Epos :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      rcases h1 with h | h
      · have : (-1 : ℤ) = 1 := h.2.symm.trans h2.2; omega
      · have : (0 : ℤ) = 1 := h.2.symm.trans h2.2; omega
  have hnull_zero : NullMeasurableSet Ezero P :=
    (hG.aemeasurable.nullMeasurable hA).inter
      (hδ_meas.nullMeasurable (measurableSet_singleton 0))
  have hnull_pos : NullMeasurableSet Epos P :=
    (hG.aemeasurable.nullMeasurable hA_add).inter
      (hδ_meas.nullMeasurable (measurableSet_singleton 1))
  rw [measure_congr hae, measure_union₀ hnull_pos hdisj2.aedisjoint,
    measure_union₀ hnull_zero hdisj1.aedisjoint,
    h_neg _ hA_sub, h_zero _ hA, h_pos _ hA_add]
  exact lintegral_gaussianWalk_eq_stdGaussian v hA

end MarkovChain

end Papers.arxiv_2607_04388
