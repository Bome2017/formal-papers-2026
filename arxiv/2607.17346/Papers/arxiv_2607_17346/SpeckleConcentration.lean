module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritam Basu, "The Information Content of
   Krylov Observables: A Machine Learning Approach", arXiv:2607.17346 (v2),
   https://arxiv.org/abs/2607.17346, DOI: https://doi.org/10.1103/hqts-lp2n. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17346.KrylovWigner
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import PaperLib.Probability.FunctionalLimit.ContinuousMapping
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Moment Concentration and Speckle Log-Intensity Universality

Formalization of the self-averaging concentration bounds (`lem:conc`, `rem:concfacts`) and the
late-time survival-amplitude speckle universality theorem (`lem:speckle`, `eq:speckle`) of
`arXiv:2607.17346v2` ("The Information Content of Krylov Observables: A Machine Learning
Approach", Ritam Basu).

## Main declarations

- Krylov moment concentration (`lem:conc`, `rem:concfacts`): `integral_spreadComplexity_eq`,
  `variance_spreadComplexity_eq`, `variance_spreadComplexity_div_le_of_cov_bound`,
  `spreadComplexity_chebyshev_concentration`, `variance_abs_discreteWigner_le_one`,
  `variance_wignerNegativity_eq`, `variance_wignerNegativity_div_sqrt_le_of_cov_bound`,
  `wignerNegativity_chebyshev_concentration`.
- Exponential log-intensity moments (`lem:speckle`, `eq:speckle`):
  `integral_log_sq_mul_exp_neg_Ioi`, `integral_log_expMeasure_one`,
  `integral_log_sq_expMeasure_one`, `variance_log_expMeasure_one`, `variance_log_expMeasure`,
  `variance_log_const_mul_expMeasure_one`, `variance_log_const_mul_expMeasure`.
- Complex Gaussian & decohered-phasor CLT (`lem:speckle`):
  `map_normSq_multivariateGaussian_half`, `hasLaw_normSq_of_hasLaw_multivariateGaussian_half`,
  `variance_log_mul_normSq_of_hasLaw_multivariateGaussian_half`, `phasorVec`, `phasorDenom`,
  `normalizedSurvivalVec`, `tendstoInDistribution_normalizedSurvivalVec_of_max_tendsto`,
  `tendstoInDistribution_normalizedSurvivalVec_of_sum_pow_four_tendsto`,
  `tendstoInDistribution_normalizedIntensity_expMeasure`,
  `tendstoInDistribution_log_normalizedIntensity_expMeasure`.

All results are proved unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_17346

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Moment concentration for spread complexity and discrete Wigner negativity -/

section MomentConcentration

section SpreadComplexityConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If a random Krylov state is normalized pointwise (`∑ n, ‖ψ ω n‖^2 = 1`) with
a.e.-strongly measurable components, then every occupation probability `p_n(ω) = ‖ψ ω n‖^2`
lies in `L²(P)`. -/
theorem memLp_norm_sq_of_sum_eq_one [IsFiniteMeasure P] (D : ℕ) {ψ : Ω → Fin D → ℂ}
    (hψ : ∀ n : Fin D, AEStronglyMeasurable (fun ω ↦ ψ ω n) P)
    (hnorm : ∀ ω, ∑ n : Fin D, ‖ψ ω n‖ ^ 2 = 1) (n : Fin D) :
    MemLp (fun ω ↦ ‖ψ ω n‖ ^ 2) 2 P := by
  refine MemLp.of_bound ((hψ n).norm.pow 2) 1 (Eventually.of_forall fun ω ↦ ?_)
  have hle := Finset.single_le_sum (f := fun m : Fin D ↦ ‖ψ ω m‖ ^ 2)
    (fun m _ ↦ sq_nonneg _) (Finset.mem_univ n)
  rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith [hnorm ω]

/-- Random `spreadComplexity` lies in `L²(P)` whenever each occupation probability
`p_n(ω) = ‖ψ ω n‖^2` lies in `L²(P)`. -/
theorem spreadComplexity_memLp (D : ℕ) {ψ : Ω → Fin D → ℂ}
    (hp : ∀ n : Fin D, MemLp (fun ω ↦ ‖ψ ω n‖ ^ 2) 2 P) :
    MemLp (fun ω ↦ spreadComplexity D (ψ ω)) 2 P := by
  rw [show (fun ω ↦ spreadComplexity D (ψ ω)) = ∑ n : Fin D, fun ω ↦ (n : ℝ) * ‖ψ ω n‖ ^ 2
    by ext ω; rw [spreadComplexity_def, Finset.sum_apply]]
  exact memLp_finsetSum' Finset.univ fun n _ ↦ (hp n).const_mul (n : ℝ)

/-- Exact linearity of expectation for finite-chain spread complexity (`lem:conc`). -/
theorem integral_spreadComplexity_eq (D : ℕ) {ψ : Ω → Fin D → ℂ}
    (hp : ∀ n : Fin D, Integrable (fun ω ↦ ‖ψ ω n‖ ^ 2) P) :
    ∫ ω, spreadComplexity D (ψ ω) ∂P = ∑ n : Fin D, (n : ℝ) * ∫ ω, ‖ψ ω n‖ ^ 2 ∂P := by
  simp_rw [spreadComplexity_def]
  rw [integral_finsetSum _ fun n _ ↦ (hp n).const_mul (n : ℝ)]
  exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul (n : ℝ) _

/-- Exact bilinear covariance expansion of `Var[spreadComplexity D (ψ ·); P]` (`lem:conc`). -/
theorem variance_spreadComplexity_eq [IsFiniteMeasure P] (D : ℕ) {ψ : Ω → Fin D → ℂ}
    (hp : ∀ n : Fin D, MemLp (fun ω ↦ ‖ψ ω n‖ ^ 2) 2 P) :
    Var[fun ω ↦ spreadComplexity D (ψ ω); P] =
      ∑ n : Fin D, ∑ m : Fin D,
        (n : ℝ) * (m : ℝ) * cov[fun ω ↦ ‖ψ ω n‖ ^ 2, fun ω ↦ ‖ψ ω m‖ ^ 2; P] := by
  simp_rw [spreadComplexity_def]
  rw [variance_fun_sum fun n ↦ (hp n).const_mul (n : ℝ)]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-- Inverse-dimension `O(1/D)` variance bound for `C / D` under `O(D⁻²)` diagonal variance
and `O(D⁻³)` off-diagonal occupation covariance suppression (`lem:conc`). -/
theorem variance_spreadComplexity_div_le_of_cov_bound [IsFiniteMeasure P] (D : ℕ)
    {ψ : Ω → Fin D → ℂ} (hp : ∀ n : Fin D, MemLp (fun ω ↦ ‖ψ ω n‖ ^ 2) 2 P)
    {κ_diag κ_off : ℝ} (hκ_off : 0 ≤ κ_off)
    (hdiag : ∀ n : Fin D, Var[fun ω ↦ ‖ψ ω n‖ ^ 2; P] ≤ κ_diag / (D : ℝ) ^ 2)
    (hoff : ∀ n m : Fin D, n ≠ m →
      |cov[fun ω ↦ ‖ψ ω n‖ ^ 2, fun ω ↦ ‖ψ ω m‖ ^ 2; P]| ≤ κ_off / (D : ℝ) ^ 3) :
    Var[fun ω ↦ spreadComplexity D (ψ ω) / (D : ℝ); P] ≤ (κ_diag + κ_off) / (D : ℝ) := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · rw [show (fun ω ↦ spreadComplexity 0 (ψ ω) / ((0 : ℕ) : ℝ)) = 0 by
      ext ω; simp [spreadComplexity_def], variance_zero]; simp
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  rw [show (fun ω ↦ spreadComplexity D (ψ ω) / (D : ℝ)) =
      fun ω ↦ (D : ℝ)⁻¹ * spreadComplexity D (ψ ω) by ext ω; rw [div_eq_inv_mul],
    variance_const_mul, variance_spreadComplexity_eq D hp]
  have hterm : ∀ n m : Fin D,
      (n : ℝ) * (m : ℝ) * cov[fun ω ↦ ‖ψ ω n‖ ^ 2, fun ω ↦ ‖ψ ω m‖ ^ 2; P] ≤
        (if n = m then κ_diag else 0) + (D : ℝ) ^ 2 * (κ_off / (D : ℝ) ^ 3) := fun n m ↦ by
    have hnm_le : (n : ℝ) * (m : ℝ) ≤ (D : ℝ) ^ 2 := by
      simpa [sq] using mul_le_mul (by exact_mod_cast n.isLt.le)
        (by exact_mod_cast m.isLt.le) (Nat.cast_nonneg _) hDpos.le
    have hoff_nn : 0 ≤ (D : ℝ) ^ 2 * (κ_off / (D : ℝ) ^ 3) :=
      mul_nonneg (sq_nonneg _) (div_nonneg hκ_off (pow_nonneg hDpos.le 3))
    by_cases hnm : n = m
    · subst hnm; simp only [↓reduceIte, covariance_self (hp n).aemeasurable]
      have hdiag_le : (n : ℝ) * (n : ℝ) * Var[fun ω ↦ ‖ψ ω n‖ ^ 2; P] ≤ κ_diag :=
        (mul_le_mul hnm_le (hdiag n) (variance_nonneg _ _) (sq_nonneg _)).trans_eq
          (by field_simp [hDne])
      linarith
    · simp only [hnm, ↓reduceIte, zero_add]
      exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hoff n m hnm))
        (mul_nonneg n.1.cast_nonneg m.1.cast_nonneg)).trans
        (mul_le_mul_of_nonneg_right hnm_le (div_nonneg hκ_off (pow_nonneg hDpos.le 3)))
  have hsum_le :
      (∑ n : Fin D, ∑ m : Fin D,
          (n : ℝ) * (m : ℝ) * cov[fun ω ↦ ‖ψ ω n‖ ^ 2, fun ω ↦ ‖ψ ω m‖ ^ 2; P]) ≤
        (D : ℝ) * κ_diag + (D : ℝ) * κ_off := by
    refine (Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun m _ ↦ hterm n m).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hDne]
  exact (mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)).trans_eq (by field_simp [hDne])

/-- Chebyshev `O(D^{-1/2})` concentration bound for `spreadComplexity D (ψ ·) / D` (`lem:conc`,
`rem:concfacts`). -/
theorem spreadComplexity_chebyshev_concentration [IsProbabilityMeasure P] (D : ℕ) [NeZero D]
    {ψ : Ω → Fin D → ℂ} (hp : ∀ n : Fin D, MemLp (fun ω ↦ ‖ψ ω n‖ ^ 2) 2 P)
    {κ_diag κ_off M : ℝ} (hκ_off : 0 ≤ κ_off) (hM : 0 < M)
    (hdiag : ∀ n : Fin D, Var[fun ω ↦ ‖ψ ω n‖ ^ 2; P] ≤ κ_diag / (D : ℝ) ^ 2)
    (hoff : ∀ n m : Fin D, n ≠ m →
      |cov[fun ω ↦ ‖ψ ω n‖ ^ 2, fun ω ↦ ‖ψ ω m‖ ^ 2; P]| ≤ κ_off / (D : ℝ) ^ 3) :
    P {ω | M / Real.sqrt D ≤
        |spreadComplexity D (ψ ω) / (D : ℝ) - P[fun ω ↦ spreadComplexity D (ψ ω) / (D : ℝ)]|} ≤
      ENNReal.ofReal ((κ_diag + κ_off) / M ^ 2) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hmem : MemLp (fun ω ↦ spreadComplexity D (ψ ω) / (D : ℝ)) 2 P := by
    simp_rw [div_eq_inv_mul]; exact (spreadComplexity_memLp D hp).const_mul _
  have hcheb := meas_ge_le_variance_div_sq hmem (div_pos hM (Real.sqrt_pos.mpr hDpos))
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right
    (variance_spreadComplexity_div_le_of_cov_bound D hp hκ_off hdiag hoff)
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hDpos.le]; field_simp [hDpos.ne', hM.ne']

end SpreadComplexityConcentration

section WignerNegativityConcentration

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- If every component `ω ↦ ψ ω a` is a.e.-strongly measurable, then every discrete Wigner
phase-space entry `ω ↦ discreteWigner D (ψ ω) x p` is a.e.-strongly measurable. -/
theorem aestronglyMeasurable_discreteWigner (D : ℕ) [NeZero D] {ψ : Ω → ZMod D → ℂ}
    (hψ : ∀ a : ZMod D, AEStronglyMeasurable (fun ω ↦ ψ ω a) P) (x p : ZMod D) :
    AEStronglyMeasurable (fun ω ↦ discreteWigner D (ψ ω) x p) P := by
  rw [show (fun ω ↦ discreteWigner D (ψ ω) x p) = fun ω ↦
      (∑ a : ZMod D, ∑ b : ZMod D, star (ψ ω a) * woottersPhasePointOp D x p a b * ψ ω b).re
    from funext fun ω ↦ discreteWigner_def D (ψ ω) x p]
  refine Complex.continuous_re.comp_aestronglyMeasurable
    (Finset.aestronglyMeasurable_fun_sum Finset.univ fun a _ ↦
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun b _ ↦
        (hψ a).star.mul aestronglyMeasurable_const |>.mul (hψ b))

/-- For a pointwise normalized state `∑ a, ‖ψ ω a‖^2 = 1`, each absolute Wigner entry
`|discreteWigner D (ψ ω) x p|` lies in `L²(P)`. -/
theorem memLp_abs_discreteWigner_of_norm_sq_eq_one [IsFiniteMeasure P] (D : ℕ) [NeZero D]
    {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, AEStronglyMeasurable (fun ω ↦ discreteWigner D (ψ ω) x p) P)
    (hnorm : ∀ ω, ∑ a : ZMod D, ‖ψ ω a‖ ^ 2 = 1) (x p : ZMod D) :
    MemLp (fun ω ↦ |discreteWigner D (ψ ω) x p|) 2 P := by
  refine MemLp.of_bound (hW x p).norm 1 (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  exact (abs_discreteWigner_le_norm_sq D (ψ ω) x p).trans_eq (hnorm ω)

/-- Random `wignerNegativity` lies in `L²(P)` whenever each `|W_{x, p}(ψ ·)|` lies in `L²(P)`. -/
theorem wignerNegativity_memLp (D : ℕ) [NeZero D] {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, MemLp (fun ω ↦ |discreteWigner D (ψ ω) x p|) 2 P) :
    MemLp (fun ω ↦ wignerNegativity D (ψ ω)) 2 P := by
  have hsum : (fun ω ↦ wignerNegativity D (ψ ω)) =
      fun ω ↦ (D : ℝ)⁻¹ * ∑ xp : ZMod D × ZMod D, |discreteWigner D (ψ ω) xp.1 xp.2| := by
    ext ω; rw [wignerNegativity_def, Fintype.sum_prod_type]
  have hsum' : (fun ω ↦ ∑ xp : ZMod D × ZMod D, |discreteWigner D (ψ ω) xp.1 xp.2|) =
      ∑ xp : ZMod D × ZMod D, fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2| := by
    ext ω; simp [Finset.sum_apply]
  rw [hsum]; refine MemLp.const_mul ?_ (D : ℝ)⁻¹
  rw [hsum']; exact memLp_finsetSum' Finset.univ fun xp _ ↦ hW xp.1 xp.2

/-- Uniform `O(1)` variance bound `Var[|W_{x, p}|; P] ≤ 1` (indeed `≤ 1/4`) for normalized random
states `∑ a, ‖ψ ω a‖^2 = 1` (`lem:conc`). -/
theorem variance_abs_discreteWigner_le_one [IsProbabilityMeasure P] (D : ℕ) [NeZero D]
    {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, AEStronglyMeasurable (fun ω ↦ discreteWigner D (ψ ω) x p) P)
    (hnorm : ∀ ω, ∑ a : ZMod D, ‖ψ ω a‖ ^ 2 = 1) (x p : ZMod D) :
    Var[fun ω ↦ |discreteWigner D (ψ ω) x p|; P] ≤ 1 := by
  have hbd : ∀ᵐ ω ∂P, |discreteWigner D (ψ ω) x p| ∈ Set.Icc (0 : ℝ) 1 :=
    Eventually.of_forall fun ω ↦
      ⟨abs_nonneg _, (abs_discreteWigner_le_norm_sq D (ψ ω) x p).trans_eq (hnorm ω)⟩
  linarith [variance_le_sq_of_bounded hbd (hW x p).norm.aemeasurable]

/-- Exact bilinear covariance expansion of `Var[wignerNegativity D (ψ ·); P]` (`lem:conc`). -/
theorem variance_wignerNegativity_eq [IsFiniteMeasure P] (D : ℕ) [NeZero D] {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, MemLp (fun ω ↦ |discreteWigner D (ψ ω) x p|) 2 P) :
    Var[fun ω ↦ wignerNegativity D (ψ ω); P] =
      ((D : ℝ) ^ 2)⁻¹ * ∑ xp : ZMod D × ZMod D, ∑ xp' : ZMod D × ZMod D,
        cov[fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|,
          fun ω ↦ |discreteWigner D (ψ ω) xp'.1 xp'.2|; P] := by
  have hrew : (fun ω ↦ wignerNegativity D (ψ ω)) =
      fun ω ↦ (D : ℝ)⁻¹ * ∑ xp : ZMod D × ZMod D, |discreteWigner D (ψ ω) xp.1 xp.2| := by
    ext ω; rw [wignerNegativity_def, Fintype.sum_prod_type]
  have hvar := variance_fun_sum (μ := P)
    (X := fun xp : ZMod D × ZMod D ↦ fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|)
    fun xp ↦ hW xp.1 xp.2
  rw [hrew, variance_const_mul, inv_pow, hvar]

/-- Inverse-dimension `O(1/D)` variance bound for `N / √D` under `O(D⁻²)` off-diagonal phase-space
covariance suppression (`lem:conc`). -/
theorem variance_wignerNegativity_div_sqrt_le_of_cov_bound [IsProbabilityMeasure P] (D : ℕ)
    [NeZero D] {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, AEStronglyMeasurable (fun ω ↦ discreteWigner D (ψ ω) x p) P)
    (hnorm : ∀ ω, ∑ a : ZMod D, ‖ψ ω a‖ ^ 2 = 1) {κ_off : ℝ} (hκ_off : 0 ≤ κ_off)
    (hoff : ∀ xp xp' : ZMod D × ZMod D, xp ≠ xp' →
      |cov[fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|,
        fun ω ↦ |discreteWigner D (ψ ω) xp'.1 xp'.2|; P]| ≤ κ_off / (D : ℝ) ^ 2) :
    Var[fun ω ↦ wignerNegativity D (ψ ω) / Real.sqrt D; P] ≤ (1 + κ_off) / (D : ℝ) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hmem := memLp_abs_discreteWigner_of_norm_sq_eq_one D hW hnorm
  rw [show (fun ω ↦ wignerNegativity D (ψ ω) / Real.sqrt D) =
      fun ω ↦ (Real.sqrt D)⁻¹ * wignerNegativity D (ψ ω) by ext ω; rw [div_eq_inv_mul],
    variance_const_mul, variance_wignerNegativity_eq D hmem, inv_pow, Real.sq_sqrt hDpos.le]
  have hterm : ∀ xp xp' : ZMod D × ZMod D,
      cov[fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|,
        fun ω ↦ |discreteWigner D (ψ ω) xp'.1 xp'.2|; P] ≤
        (if xp = xp' then 1 else 0) + κ_off / (D : ℝ) ^ 2 := fun xp xp' ↦ by
    have hoff_nn : 0 ≤ κ_off / (D : ℝ) ^ 2 := div_nonneg hκ_off (sq_nonneg _)
    by_cases h : xp = xp'
    · subst h; simp only [↓reduceIte, covariance_self (hmem xp.1 xp.2).aemeasurable]
      linarith [variance_abs_discreteWigner_le_one D hW hnorm xp.1 xp.2]
    · simp only [h, ↓reduceIte, zero_add]; exact (le_abs_self _).trans (hoff xp xp' h)
  have hcard : (Fintype.card (ZMod D × ZMod D) : ℝ) = (D : ℝ) ^ 2 := by
    rw [Fintype.card_prod, ZMod.card D]; push_cast; ring
  have hsum_le :
      (∑ xp : ZMod D × ZMod D, ∑ xp' : ZMod D × ZMod D,
        cov[fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|,
          fun ω ↦ |discreteWigner D (ψ ω) xp'.1 xp'.2|; P]) ≤
        (D : ℝ) ^ 2 * (1 + κ_off) := by
    refine (Finset.sum_le_sum fun xp _ ↦ Finset.sum_le_sum fun xp' _ ↦ hterm xp xp').trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    field_simp [hDne]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (sq_nonneg _)))
    (inv_nonneg.mpr hDpos.le)).trans_eq (by field_simp [hDne])

/-- Chebyshev `O(D^{-1/2})` concentration bound for `wignerNegativity D (ψ ·) / √D` (`lem:conc`,
`rem:concfacts`). -/
theorem wignerNegativity_chebyshev_concentration [IsProbabilityMeasure P] (D : ℕ) [NeZero D]
    {ψ : Ω → ZMod D → ℂ}
    (hW : ∀ x p : ZMod D, AEStronglyMeasurable (fun ω ↦ discreteWigner D (ψ ω) x p) P)
    (hnorm : ∀ ω, ∑ a : ZMod D, ‖ψ ω a‖ ^ 2 = 1) {κ_off M : ℝ} (hκ_off : 0 ≤ κ_off)
    (hM : 0 < M)
    (hoff : ∀ xp xp' : ZMod D × ZMod D, xp ≠ xp' →
      |cov[fun ω ↦ |discreteWigner D (ψ ω) xp.1 xp.2|,
        fun ω ↦ |discreteWigner D (ψ ω) xp'.1 xp'.2|; P]| ≤ κ_off / (D : ℝ) ^ 2) :
    P {ω | M / Real.sqrt D ≤
        |wignerNegativity D (ψ ω) / Real.sqrt D -
          P[fun ω ↦ wignerNegativity D (ψ ω) / Real.sqrt D]|} ≤
      ENNReal.ofReal ((1 + κ_off) / M ^ 2) := by
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
  have hmem : MemLp (fun ω ↦ wignerNegativity D (ψ ω) / Real.sqrt D) 2 P := by
    simp_rw [div_eq_inv_mul]
    have hm := wignerNegativity_memLp D (memLp_abs_discreteWigner_of_norm_sq_eq_one D hW hnorm)
    exact hm.const_mul _
  have hcheb := meas_ge_le_variance_div_sq hmem (div_pos hM (Real.sqrt_pos.mpr hDpos))
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  refine (div_le_div_of_nonneg_right
    (variance_wignerNegativity_div_sqrt_le_of_cov_bound D hW hnorm hκ_off hoff)
    (sq_nonneg _)).trans_eq ?_
  rw [div_pow, Real.sq_sqrt hDpos.le]; field_simp [hDpos.ne', hM.ne']

end WignerNegativityConcentration

end MomentConcentration

/-! ### 2. Unconditional exponential-law log-intensity moments (`lem:speckle`, `eq:speckle`) -/

section ExponentialLogMoments

/-- Second logarithmic moment of `Exp(1)`:
`∫₀^∞ (log t)^2 e^{-t} dt = γ^2 + π^2 / 6` (`lem:speckle`). -/
theorem integral_log_sq_mul_exp_neg_Ioi :
    ∫ t in Set.Ioi (0 : ℝ), Real.log t ^ 2 * Real.exp (-t) =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  let f : ℝ → ℂ := fun t ↦ (Real.exp (-t) : ℂ)
  let g : ℝ → ℂ := fun t ↦ Real.log t • f t
  have hg_cont : ContinuousOn g (Set.Ioi 0) := by
    rw [show g = fun t ↦ ((Real.log t * Real.exp (-t) : ℝ) : ℂ) by
      ext t; simp [g, f, Complex.real_smul]]
    exact Complex.continuous_ofReal.comp_continuousOn <|
      (Real.continuousOn_log.mono fun _ ht ↦ ne_of_gt ht).mul
        (Real.continuous_exp.comp continuous_neg).continuousOn
  have hf_top : f =O[atTop] (· ^ (-3 : ℝ)) := by
    rw [← Asymptotics.isBigO_norm_left]
    simp_rw [f, Complex.norm_real, Asymptotics.isBigO_norm_left]
    simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-3)).isBigO
  have hf_bot : f =O[𝓝[>] (0 : ℝ)] (· ^ (-0 : ℝ)) := by
    simp_rw [neg_zero, Real.rpow_zero]
    refine Asymptotics.isBigO_const_of_tendsto (?_ : Tendsto f (𝓝[>] 0) (𝓝 (1 : ℂ))) one_ne_zero
    rw [show (1 : ℂ) = ((Real.exp (-0) : ℝ) : ℂ) by simp]
    exact (Complex.continuous_ofReal.comp
      (Real.continuous_exp.comp continuous_neg)).continuousWithinAt
  have hmellin := (mellin_hasDerivAt_of_isBigO_rpow (E := ℂ)
    (hg_cont.locallyIntegrableOn measurableSet_Ioi)
    (isBigO_rpow_top_log_smul (by norm_num : (2 : ℝ) < 3) hf_top) (by norm_num : (1 : ℂ).re < 2)
    (isBigO_rpow_zero_log_smul (by norm_num : (0 : ℝ) < 1 / 2) hf_bot)
    (by norm_num : (1 / 2 : ℝ) < (1 : ℂ).re)).2
  have heq_mellin : deriv Complex.Gamma =ᶠ[𝓝 (1 : ℂ)] mellin g := by
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    rw [(Complex.hasDerivAt_Gamma_of_re_pos hz).deriv]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [g, f, Complex.real_smul, smul_eq_mul]
  have heq_digamma : deriv Complex.Gamma =ᶠ[𝓝 (1 : ℂ)]
      fun z ↦ Complex.digamma z * Complex.Gamma z := by
    filter_upwards [(Complex.isOpen_re_gt 0).mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z hz
    have hzne : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m hm ↦ by
      have := congrArg Complex.re hm; simp only [Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) m, show (0 : ℝ) < z.re from hz]
    rw [Complex.digamma_def, logDeriv_apply, div_mul_cancel₀ _ (Complex.Gamma_ne_zero hzne)]
  have hdigamma_diff : HasDerivAt Complex.digamma ((Real.pi : ℂ) ^ 2 / 6) 1 := by
    have hd := (Complex.differentiableAt_polygamma 0 (z := (1 : ℂ)) fun k hk ↦ by
      have := congrArg Complex.re hk
      simp only [Complex.add_re, Complex.one_re, Complex.natCast_re, Complex.zero_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) k]).hasDerivAt
    rw [show Complex.polygamma 0 = Complex.digamma from funext Complex.polygamma_zero] at hd
    rwa [← Complex.polygamma_one 1, Complex.polygamma_one_one] at hd
  have hprod : HasDerivAt (fun z ↦ Complex.digamma z * Complex.Gamma z)
      (((Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 : ℝ) : ℂ)) 1 := by
    convert hdigamma_diff.mul Complex.hasDerivAt_Gamma_one using 1
    rw [Complex.Gamma_one, Complex.digamma_one]; push_cast; ring
  have hval := (hmellin.congr_of_eventuallyEq heq_mellin).unique
    (hprod.congr_of_eventuallyEq heq_digamma)
  have hmellin_eq :
      mellin (fun t ↦ Real.log t • g t) 1 =
        ((∫ t in Set.Ioi (0 : ℝ), Real.log t ^ 2 * Real.exp (-t) : ℝ) : ℂ) := by
    have hintegrand :
        Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((1 : ℂ) - 1) • (Real.log t • g t))
          (fun t : ℝ ↦ ((Real.log t ^ 2 * Real.exp (-t) : ℝ) : ℂ)) (Set.Ioi 0) := fun t _ ↦ by
      simp only [g, f, sub_self, Complex.cpow_zero, one_smul, Complex.real_smul]; push_cast; ring
    exact (setIntegral_congr_fun measurableSet_Ioi hintegrand).trans integral_ofReal
  rw [hmellin_eq] at hval; exact Complex.ofReal_injective hval

/-- First logarithmic moment of `expMeasure 1`:
`∫ x, log x ∂(expMeasure 1) = -γ` (`lem:speckle`). -/
theorem integral_log_expMeasure_one :
    ∫ x, Real.log x ∂(expMeasure 1) = -Real.eulerMascheroniConstant := by
  simp [TauCeti.Probability.integral_log_expMeasure one_pos]

/-- Second logarithmic moment of `expMeasure 1`:
`∫ x, (log x)^2 ∂(expMeasure 1) = γ^2 + π^2 / 6` (`lem:speckle`). -/
theorem integral_log_sq_expMeasure_one :
    ∫ x, Real.log x ^ 2 ∂(expMeasure 1) =
      Real.eulerMascheroniConstant ^ 2 + Real.pi ^ 2 / 6 := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi one_pos (fun x ↦ Real.log x ^ 2)]
  have hcongr : Set.EqOn (fun x : ℝ ↦ (1 * Real.exp (-(1 * x))) • Real.log x ^ 2)
      (fun x : ℝ ↦ Real.log x ^ 2 * Real.exp (-x)) (Set.Ioi 0) := fun x _ ↦ by
    simp only [one_mul, smul_eq_mul]; ring
  exact (setIntegral_congr_fun measurableSet_Ioi hcongr).trans integral_log_sq_mul_exp_neg_Ioi

/-- Exact log-intensity variance under `expMeasure 1`: `Var[log; expMeasure 1] = π^2 / 6`
(`eq:speckle`). -/
theorem variance_log_expMeasure_one : Var[Real.log; expMeasure 1] = Real.pi ^ 2 / 6 := by
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [variance_eq_sub (TauCeti.Probability.memLp_log_expMeasure one_pos 2)]
  change (∫ x, Real.log x ^ 2 ∂expMeasure 1) - (∫ x, Real.log x ∂expMeasure 1) ^ 2 = _
  rw [integral_log_sq_expMeasure_one, integral_log_expMeasure_one]; ring

/-- Exact trigamma identity for `expMeasure 1`: `Var[log; expMeasure 1] = ψ_1(1)`
(`eq:speckle`). -/
theorem variance_log_expMeasure_one_eq_polygamma :
    Var[Real.log; expMeasure 1] = Real.polygamma 1 1 := by
  rw [variance_log_expMeasure_one, Real.polygamma_one_one]

private lemma variance_log_const_mul_eq {r S : ℝ} (hr : 0 < r) (hS : 0 < S) :
    Var[fun x ↦ Real.log (S * x); expMeasure r] = Var[Real.log; expMeasure r] := by
  have hprob : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have hae : (fun x ↦ Real.log (S * x)) =ᵐ[expMeasure r] fun x ↦ Real.log S + Real.log x := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
    exact Real.log_mul hS.ne' hx.ne'
  rw [variance_congr hae, variance_const_add Real.measurable_log.aestronglyMeasurable]

/-- Scale invariance of the log-intensity variance under `expMeasure 1`: for every `S > 0`,
`Var[fun x ↦ log (S * x); expMeasure 1] = π^2 / 6` (`lem:speckle`). -/
theorem variance_log_const_mul_expMeasure_one {S : ℝ} (hS : 0 < S) :
    Var[fun x ↦ Real.log (S * x); expMeasure 1] = Real.pi ^ 2 / 6 := by
  rw [variance_log_const_mul_eq one_pos hS, variance_log_expMeasure_one]

/-- Rate independence of the log-intensity variance: for every `r > 0`,
`Var[log; expMeasure r] = π^2 / 6` (`lem:speckle`, `eq:speckle`). -/
theorem variance_log_expMeasure {r : ℝ} (hr : 0 < r) :
    Var[Real.log; expMeasure r] = Real.pi ^ 2 / 6 := by
  have hmap : (expMeasure 1).map (r⁻¹ * ·) = expMeasure r := by
    rw [TauCeti.Probability.expMeasure_map_const_mul (inv_pos.mpr hr), div_inv_eq_mul, one_mul]
  rw [← hmap, variance_map Real.measurable_log.aemeasurable
    (measurable_const_mul r⁻¹).aemeasurable]
  exact variance_log_const_mul_expMeasure_one (inv_pos.mpr hr)

/-- Scale- and rate-independent log-intensity variance under any positive-rate exponential law
(`lem:speckle`, `eq:speckle`). -/
theorem variance_log_const_mul_expMeasure {r S : ℝ} (hr : 0 < r) (hS : 0 < S) :
    Var[fun x ↦ Real.log (S * x); expMeasure r] = Real.pi ^ 2 / 6 := by
  rw [variance_log_const_mul_eq hr hS, variance_log_expMeasure hr]

end ExponentialLogMoments

/-! ### 3. Complex Gaussian → Exp(1) intensity and decohered-phasor CLT (`lem:speckle`) -/

section SpeckleUniversality

section ComplexGaussianIntensity

private lemma posSemidef_half_one :
    ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
  Matrix.PosSemidef.one.smul (by norm_num)

/-- Equivalence between the isotropic 2D centered Gaussian `N(0, (1/2) I_2)` on
`EuclideanSpace ℝ (Fin 2)` and the pushforward of the product `gaussianReal 0 (1/2)^⊗2`. -/
theorem map_toLp_pi_gaussianReal_half :
    (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)).map (WithLp.toLp 2) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin 2))
  ext t
  rw [charFun_multivariateGaussian posSemidef_half_one]
  have hpi :
      charFun ((Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)).map (WithLp.toLp 2)) t =
        ∏ i : Fin 2, charFun (gaussianReal 0 (2⁻¹ : ℝ≥0)) (t i) := by
    simpa using charFun_pi (μ := fun _ : Fin 2 ↦ gaussianReal 0 (2⁻¹ : ℝ≥0)) t
  rw [hpi]; simp_rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_inv, NNReal.coe_ofNat,
    zero_sub, ← Complex.exp_sum, inner_zero_right, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue]
  congr 1; push_cast; ring

/-- The squared Euclidean norm `z ↦ ‖z‖^2` pushes the complex Gaussian
`multivariateGaussian 0 ((1/2) • 1)` forward to `expMeasure 1` (`lem:speckle`). -/
theorem map_normSq_multivariateGaussian_half :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2))
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).map
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) = expMeasure 1 := by
  rw [← map_toLp_pi_gaussianReal_half, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ∘ WithLp.toLp 2 =
      fun y : Fin 2 → ℝ ↦ ∑ i : Fin 2, y i ^ 2 := by
    ext y; simp only [Function.comp_apply, EuclideanSpace.real_norm_sq_eq]
  rw [hcomp, TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin 2) (2⁻¹ : ℝ≥0),
    Fintype.card_fin, Nat.cast_ofNat, TauCeti.Probability.chiSquaredMeasure_two,
    TauCeti.Probability.expMeasure_map_const_mul (by norm_num : (0 : ℝ) < (2⁻¹ : ℝ≥0))]
  simp only [NNReal.coe_inv, NNReal.coe_ofNat]; norm_num

/-- If `Z` has law `N(0, (1/2) I_2)` on `EuclideanSpace ℝ (Fin 2)`, then `‖Z‖^2` has law
`expMeasure 1`. -/
theorem hasLaw_normSq_of_hasLaw_multivariateGaussian_half {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P) :
    HasLaw (fun ω ↦ ‖Z ω‖ ^ 2) (expMeasure 1) P :=
  ⟨(continuous_norm.pow 2).measurable.aemeasurable.comp_aemeasurable hZ.aemeasurable, by
    change Measure.map ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ∘ Z) P = expMeasure 1
    rw [← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable, hZ.map_eq,
      map_normSq_multivariateGaussian_half]⟩

/-- For any complex Gaussian `Z ~ N(0, (1/2) I_2)` and any positive plateau scale `S > 0`,
`Var[fun ω ↦ log (S * ‖Z ω‖^2); P] = π^2 / 6` (`lem:speckle`, `eq:speckle`). -/
theorem variance_log_mul_normSq_of_hasLaw_multivariateGaussian_half
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → EuclideanSpace ℝ (Fin 2)}
    (hZ : HasLaw Z (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P)
    {S : ℝ} (hS : 0 < S) :
    Var[fun ω ↦ Real.log (S * ‖Z ω‖ ^ 2); P] = Real.pi ^ 2 / 6 := by
  have hlaw := hasLaw_normSq_of_hasLaw_multivariateGaussian_half hZ
  have hmeas : AEMeasurable (fun x : ℝ ↦ Real.log (S * x)) (expMeasure 1) :=
    (Real.measurable_log.comp (measurable_const_mul S)).aemeasurable
  change Var[(fun x ↦ Real.log (S * x)) ∘ (fun ω ↦ ‖Z ω‖ ^ 2); P] = _
  rw [← variance_map (hlaw.map_eq.symm ▸ hmeas) hlaw.aemeasurable, hlaw.map_eq]
  exact variance_log_const_mul_expMeasure_one hS

end ComplexGaussianIntensity

section DecoheredPhasorCLT

/-- Normalized complex phasor `(w / √denom) * exp (-i θ)` represented in
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def phasorVec (w denom θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w / Real.sqrt denom * Real.cos θ, -(w / Real.sqrt denom) * Real.sin θ]

/-- Definitional expansion of `phasorVec`. -/
theorem phasorVec_def (w denom θ : ℝ) :
    phasorVec w denom θ =
      WithLp.toLp 2 ![w / Real.sqrt denom * Real.cos θ, -(w / Real.sqrt denom) * Real.sin θ] :=
  by rfl

/-- First coordinate of `phasorVec`. -/
@[simp, grind =]
theorem phasorVec_apply_zero (w denom θ : ℝ) :
    (phasorVec w denom θ).ofLp 0 = w / Real.sqrt denom * Real.cos θ := by
  rw [phasorVec_def]; rfl

/-- Second coordinate of `phasorVec`. -/
@[simp, grind =]
theorem phasorVec_apply_one (w denom θ : ℝ) :
    (phasorVec w denom θ).ofLp 1 = -(w / Real.sqrt denom) * Real.sin θ := by
  rw [phasorVec_def]; rfl

/-- `phasorVec w denom` is continuous in the phase `θ`. -/
theorem continuous_phasorVec (w denom : ℝ) : Continuous (phasorVec w denom) := by
  rw [show phasorVec w denom = fun θ ↦
      WithLp.toLp 2 ![w / Real.sqrt denom * Real.cos θ, -(w / Real.sqrt denom) * Real.sin θ] by
    ext θ i; fin_cases i <;> rfl]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_const.mul Real.continuous_cos
  · exact continuous_const.mul Real.continuous_sin

/-- `phasorVec w denom` is measurable in the phase `θ`. -/
theorem measurable_phasorVec (w denom : ℝ) : Measurable (phasorVec w denom) :=
  (continuous_phasorVec w denom).measurable

/-- Exact Euclidean norm squared of a single normalized phasor. -/
theorem norm_sq_phasorVec (w denom θ : ℝ) :
    ‖phasorVec w denom θ‖ ^ 2 = (w / Real.sqrt denom) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, phasorVec_apply_zero, phasorVec_apply_one]
  calc (w / Real.sqrt denom * Real.cos θ) ^ 2 + (-(w / Real.sqrt denom) * Real.sin θ) ^ 2
      = (w / Real.sqrt denom) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
    _ = (w / Real.sqrt denom) ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]

/-- Exact Euclidean norm of a single normalized phasor: `‖phasorVec w denom θ‖ = |w| / √denom`. -/
theorem norm_phasorVec (w denom θ : ℝ) : ‖phasorVec w denom θ‖ = |w| / Real.sqrt denom := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_phasorVec, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_nonneg (Real.sqrt_nonneg denom)]

/-- Plateau normalization denominator `∑ j < k n, w n j ^ 2`. -/
def phasorDenom (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (k n), w n j ^ 2

/-- Definitional expansion of `phasorDenom`. -/
theorem phasorDenom_def (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) :
    phasorDenom k w n = ∑ j ∈ Finset.range (k n), w n j ^ 2 := by rfl

/-- `phasorDenom` is always nonnegative. -/
theorem phasorDenom_nonneg (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ) (n : ℕ) : 0 ≤ phasorDenom k w n :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Normalized complex survival sum `S_n / √(Σ_n)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def normalizedSurvivalVec {Ω : ℕ → Type*} (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (θ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Fin 2) :=
  ∑ j ∈ Finset.range (k n), phasorVec (w n j) (phasorDenom k w n) (θ n j ω)

/-- Definitional expansion of `normalizedSurvivalVec`. -/
theorem normalizedSurvivalVec_def {Ω : ℕ → Type*} (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (θ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) :
    normalizedSurvivalVec k w θ n ω =
      ∑ j ∈ Finset.range (k n), phasorVec (w n j) (phasorDenom k w n) (θ n j ω) := by rfl

/-- Coordinatewise evaluation of `normalizedSurvivalVec`. -/
@[simp, grind =]
theorem normalizedSurvivalVec_apply {Ω : ℕ → Type*} (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (θ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) (a : Fin 2) :
    (normalizedSurvivalVec k w θ n ω).ofLp a =
      ∑ j ∈ Finset.range (k n), (phasorVec (w n j) (phasorDenom k w n) (θ n j ω)).ofLp a := by
  rw [normalizedSurvivalVec_def]; simp

/-- Squared Euclidean norm of `normalizedSurvivalVec` equals the normalized complex survival
intensity `‖∑ j < k n, w n j * exp (-I * θ n j ω)‖^2 / phasorDenom k w n`. -/
theorem norm_sq_normalizedSurvivalVec_eq {Ω : ℕ → Type*} (k : ℕ → ℕ) (w : ℕ → ℕ → ℝ)
    (θ : (n : ℕ) → ℕ → Ω n → ℝ) (n : ℕ) (ω : Ω n) :
    ‖normalizedSurvivalVec k w θ n ω‖ ^ 2 =
      ‖∑ j ∈ Finset.range (k n),
        (w n j : ℂ) * Complex.exp (-Complex.I * (θ n j ω : ℂ))‖ ^ 2 / phasorDenom k w n := by
  let S : ℂ := ∑ j ∈ Finset.range (k n), (w n j : ℂ) * Complex.exp (-Complex.I * (θ n j ω : ℂ))
  have hre : S.re = ∑ j ∈ Finset.range (k n), w n j * Real.cos (θ n j ω) := by
    simp only [S, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show -Complex.I * (θ n j ω : ℂ) = (((-θ n j ω : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him : S.im = ∑ j ∈ Finset.range (k n), -(w n j * Real.sin (θ n j ω)) := by
    simp only [S, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show -Complex.I * (θ n j ω : ℂ) = (((-θ n j ω : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_im, Real.sin_neg]; ring
  have h0 : normalizedSurvivalVec k w θ n ω 0 = S.re / Real.sqrt (phasorDenom k w n) := by
    rw [normalizedSurvivalVec_apply, hre, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [phasorVec_apply_zero]; ring
  have h1 : normalizedSurvivalVec k w θ n ω 1 = S.im / Real.sqrt (phasorDenom k w n) := by
    rw [normalizedSurvivalVec_apply, him, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [phasorVec_apply_one]; ring
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp only [Fin.isValue]
  rw [h0, h1, Complex.sq_norm, Complex.normSq_apply, div_pow, div_pow,
    Real.sq_sqrt (phasorDenom_nonneg k w n), ← add_div, sq, sq]

/-- Connection to `KrylovWigner.tfdSurvivalAmplitude`: for `k n = D n` and phase
`θ n j ω = E n ω j * t n`, the squared norm of `normalizedSurvivalVec` matches
`‖tfdSurvivalAmplitude‖^2 / ∑ w^2`. -/
theorem norm_sq_normalizedSurvivalVec_tfd_eq {Ω : ℕ → Type*} (D : ℕ → ℕ)
    (w : (n : ℕ) → Fin (D n) → ℝ) (E : (n : ℕ) → Ω n → Fin (D n) → ℝ) (t : ℕ → ℝ)
    (n : ℕ) (ω : Ω n) :
    let wExt : ℕ → ℕ → ℝ := fun m j ↦ if hj : j < D m then w m ⟨j, hj⟩ else 0
    let θExt : (m : ℕ) → ℕ → Ω m → ℝ :=
      fun m j ω' ↦ if hj : j < D m then E m ω' ⟨j, hj⟩ * t m else 0
    ‖normalizedSurvivalVec D wExt θExt n ω‖ ^ 2 =
      ‖tfdSurvivalAmplitude (D n) (w n) (E n ω) (t n)‖ ^ 2 / ∑ j : Fin (D n), w n j ^ 2 := by
  intro wExt θExt
  rw [norm_sq_normalizedSurvivalVec_eq, tfdSurvivalAmplitude_def, phasorDenom_def]
  have hS :
      (∑ j ∈ Finset.range (D n), (wExt n j : ℂ) * Complex.exp (-Complex.I * (θExt n j ω : ℂ))) =
        ∑ j : Fin (D n), (w n j : ℂ) * Complex.exp (-Complex.I * (E n ω j : ℂ) * (t n : ℂ)) := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [wExt, θExt, j.isLt, ↓reduceDIte, Fin.eta]; push_cast; ring_nf
  have hden : (∑ j ∈ Finset.range (D n), wExt n j ^ 2) = ∑ j : Fin (D n), w n j ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by simp only [wExt, j.isLt, ↓reduceDIte, Fin.eta]
  rw [hS, hden]

private lemma integral_phasorVec_eq_zero {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsFiniteMeasure P₀] {φ : Ω₀ → ℝ} (hφ : AEMeasurable φ P₀)
    (hcos : ∫ ω, Real.cos (φ ω) ∂P₀ = 0) (hsin : ∫ ω, Real.sin (φ ω) ∂P₀ = 0)
    (c denom : ℝ) : ∫ ω, phasorVec c denom (φ ω) ∂P₀ = 0 := by
  have hmem : MemLp (fun ω ↦ phasorVec c denom (φ ω)) 2 P₀ := MemLp.of_bound
    ((measurable_phasorVec c denom).comp_aemeasurable hφ).aestronglyMeasurable
    (|c| / Real.sqrt denom) (Eventually.of_forall fun ω ↦ by rw [norm_phasorVec])
  ext i
  have heval := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hmem.integrable one_le_two)
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω, phasorVec c denom (φ ω) ∂P₀) = 0
  rw [← heval]; fin_cases i <;> simp [integral_neg, integral_const_mul, hcos, hsin]

/-- An `ℓ⁴` small-weight condition `∑ (w / √denom)^4 → 0` implies the uniform max-weight
Lindeberg condition `max_j |w_j| / √denom → 0`. -/
theorem tendsto_fold_max_of_tendsto_sum_pow_four {k : ℕ → ℕ} {w : ℕ → ℕ → ℝ}
    (hw4 : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      (w n j / Real.sqrt (phasorDenom k w n)) ^ 4) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |w n j| / Real.sqrt (phasorDenom k w n))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds] at hw4 ⊢; intro ε hε
  filter_upwards [hw4 (ε ^ 4) (pow_pos hε 4)] with n hn
  rw [Real.dist_eq, sub_zero] at hn ⊢
  have hfold_nn : 0 ≤ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |w n j| / Real.sqrt (phasorDenom k w n)) := by
    induction (Finset.range (k n)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.fold_insert ha]; exact le_max_of_le_right ih
  rw [abs_of_nonneg hfold_nn]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)] at hn
  refine (Finset.fold_max_lt (b := (0 : ℝ)) (c := ε) (f := fun j ↦
    |w n j| / Real.sqrt (phasorDenom k w n)) (s := Finset.range (k n))).mpr ⟨hε, fun j hj ↦ ?_⟩
  have hpow : (|w n j| / Real.sqrt (phasorDenom k w n)) ^ 4 < ε ^ 4 := by
    calc (|w n j| / Real.sqrt (phasorDenom k w n)) ^ 4
        = (w n j / Real.sqrt (phasorDenom k w n)) ^ 4 := by
          rw [div_pow, div_pow, show |w n j| ^ 4 = ((|w n j| ^ 2) ^ 2) by ring, sq_abs]; ring
      _ ≤ ∑ m ∈ Finset.range (k n), (w n m / Real.sqrt (phasorDenom k w n)) ^ 4 :=
          Finset.single_le_sum (f := fun m : ℕ ↦ (w n m / Real.sqrt (phasorDenom k w n)) ^ 4)
            (fun _ _ ↦ by positivity) hj
      _ < ε ^ 4 := hn
  by_contra hnot; push Not at hnot; linarith [pow_le_pow_left₀ hε.le hnot 4]

/-- **Decohered-phasor multivariate Lindeberg–Feller CLT (`lem:speckle`)**:
under row-wise phase independence, decohered first and second trigonometric moments
(`E[cos θ] = E[sin θ] = E[cos θ sin θ] = 0`, `E[cos² θ] = E[sin² θ] = 1/2`), and vanishing
max normalized weight `max_j |w_j| / √Σ_n → 0`, the normalized survival sum converges in
distribution to `multivariateGaussian 0 ((1/2) • 1)`. -/
theorem tendstoInDistribution_normalizedSurvivalVec_of_max_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {k : ℕ → ℕ} {w : ℕ → ℕ → ℝ} {θ : (n : ℕ) → ℕ → Ω n → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hdenom : ∀ n, 0 < phasorDenom k w n) (hmeas : ∀ n, ∀ j < k n, AEMeasurable (θ n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (θ n)) (P n))
    (hcos : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ∂P n = 0)
    (hsin : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ∂P n = 0)
    (hcos2 : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hsin2 : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hcossin : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) * Real.sin (θ n j ω) ∂P n = 0)
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |w n j| / Real.sqrt (phasorDenom k w n))) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P') :
    TendstoInDistribution (normalizedSurvivalVec k w θ) atTop Z P P' := by
  let X : (n : ℕ) → ℕ → Ω n → EuclideanSpace ℝ (Fin 2) :=
    fun n j ω ↦ phasorVec (w n j) (phasorDenom k w n) (θ n j ω)
  have hLp : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n) := fun n j hj ↦ MemLp.of_bound
    ((measurable_phasorVec _ _).comp_aemeasurable (hmeas n j hj)).aestronglyMeasurable
    (|w n j| / Real.sqrt (phasorDenom k w n))
    (Eventually.of_forall fun ω ↦ by rw [norm_phasorVec])
  have hindep_X : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n) := fun n ↦
    (hindep n).comp (fun (j : ↥(Finset.range (k n))) t ↦
      phasorVec (w n j.1) (phasorDenom k w n) t) (fun _ ↦ measurable_phasorVec _ _)
  have hmean_X : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦
    integral_phasorVec_eq_zero (hmeas n j hj) (hcos n j hj) (hsin n j hj) _ _
  have hlind : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      ∫ ω in {ω | ε < ‖X n j ω‖}, ‖X n j ω‖ ^ 2 ∂P n) atTop (𝓝 0) := fun ε hε ↦ by
    rw [Metric.tendsto_nhds] at hmax
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hmax ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn
    symm; refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt := ((Finset.fold_max_lt (b := (0 : ℝ)) (c := ε) (f := fun j ↦
      |w n j| / Real.sqrt (phasorDenom k w n)) (s := Finset.range (k n))).mp
      (lt_of_le_of_lt (le_abs_self _) hn)).2 j hj
    have hempty : {ω : Ω n | ε < ‖X n j ω‖} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, X,
        norm_phasorVec]; exact hj_lt.le
    simp [hempty]
  have hcov : ∀ a b : Fin 2,
      Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P n)
        atTop (𝓝 (((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b)) := fun a b ↦ by
    have hev_eq : ∀ n : ℕ, (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω a * X n j ω b ∂P n) =
        ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) a b := fun n ↦ by
      have hden_nn : 0 ≤ phasorDenom k w n := (hdenom n).le
      have hsum_w : (∑ j ∈ Finset.range (k n), w n j ^ 2 / phasorDenom k w n) = 1 := by
        rw [← Finset.sum_div, ← phasorDenom_def, div_self (hdenom n).ne']
      have h01 : ∀ j ∈ Finset.range (k n), ∫ ω, X n j ω 0 * X n j ω 1 ∂P n = 0 := fun j hj ↦ by
        have hpt : (fun ω ↦ X n j ω 0 * X n j ω 1) = fun ω ↦
            -(w n j ^ 2 / phasorDenom k w n) * (Real.cos (θ n j ω) * Real.sin (θ n j ω)) := by
          ext ω; simp only [X, phasorVec_apply_zero, phasorVec_apply_one]
          rw [show (w n j / Real.sqrt (phasorDenom k w n) * Real.cos (θ n j ω)) * _ =
              -(w n j ^ 2 / Real.sqrt (phasorDenom k w n) ^ 2) *
                (Real.cos (θ n j ω) * Real.sin (θ n j ω)) by ring, Real.sq_sqrt hden_nn]
        rw [hpt, integral_const_mul, hcossin n j (Finset.mem_range.mp hj), mul_zero]
      have hdiag : ∀ (c : Fin 2) (f : ℝ → ℝ),
          (∀ j ω, X n j ω c * X n j ω c = (w n j ^ 2 / phasorDenom k w n) * f (θ n j ω)) →
          (∀ j < k n, ∫ ω, f (θ n j ω) ∂P n = 2⁻¹) →
          ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω c * X n j ω c ∂P n =
            ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) c c := fun c f hf hfi ↦ by
        have hterm : ∀ j ∈ Finset.range (k n),
            ∫ ω, X n j ω c * X n j ω c ∂P n = (w n j ^ 2 / phasorDenom k w n) * 2⁻¹ :=
          fun j hj ↦ by
            rw [show (fun ω ↦ X n j ω c * X n j ω c) = fun ω ↦
                (w n j ^ 2 / phasorDenom k w n) * f (θ n j ω) from funext (hf j),
              integral_const_mul, hfi j (Finset.mem_range.mp hj)]
        rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hsum_w, one_mul]; simp
      match a, b with
      | 0, 0 =>
        refine hdiag 0 (fun t ↦ Real.cos t ^ 2) (fun j ω ↦ ?_) (hcos2 n)
        simp only [X, phasorVec_apply_zero]; rw [← sq, mul_pow, div_pow, Real.sq_sqrt hden_nn]
      | 0, 1 => rw [Finset.sum_eq_zero h01]; simp
      | 1, 0 => simp_rw [mul_comm (X n _ _ 1) (X n _ _ 0)]; rw [Finset.sum_eq_zero h01]; simp
      | 1, 1 =>
        refine hdiag 1 (fun t ↦ Real.sin t ^ 2) (fun j ω ↦ ?_) (hsin2 n)
        simp only [X, phasorVec_apply_one]
        rw [← sq, mul_pow, neg_sq, div_pow, Real.sq_sqrt hden_nn]
    simp_rw [hev_eq]; exact tendsto_const_nhds
  change TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) atTop Z P P'
  exact tendstoInDistribution_sum_multivariateGaussian_of_lindeberg
    posSemidef_half_one hLp hindep_X hmean_X hlind hcov hZ

/-- **Decohered-phasor CLT under inverse participation ratio `∑ (w / √denom)^4 → 0`**
(`lem:speckle`). -/
theorem tendstoInDistribution_normalizedSurvivalVec_of_sum_pow_four_tendsto
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {k : ℕ → ℕ} {w : ℕ → ℕ → ℝ} {θ : (n : ℕ) → ℕ → Ω n → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hdenom : ∀ n, 0 < phasorDenom k w n) (hmeas : ∀ n, ∀ j < k n, AEMeasurable (θ n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (θ n)) (P n))
    (hcos : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ∂P n = 0)
    (hsin : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ∂P n = 0)
    (hcos2 : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hsin2 : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hcossin : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) * Real.sin (θ n j ω) ∂P n = 0)
    (hw4 : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n),
      (w n j / Real.sqrt (phasorDenom k w n)) ^ 4) atTop (𝓝 0))
    (hZ : HasLaw Z (multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) P') :
    TendstoInDistribution (normalizedSurvivalVec k w θ) atTop Z P P' :=
  tendstoInDistribution_normalizedSurvivalVec_of_max_tendsto hdenom hmeas hindep hcos hsin hcos2
    hsin2 hcossin (tendsto_fold_max_of_tendsto_sum_pow_four hw4) hZ

private theorem tendstoInDistribution_congr_limit_law {ι E Ω' Ω'' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {X : (i : ι) → Ω i → E} {l : Filter ι} {Z : Ω' → E} {W : Ω'' → E}
    (h : TendstoInDistribution X l Z P P') (hW : AEMeasurable W P'')
    (hlaw : P'.map Z = P''.map W) :
    TendstoInDistribution X l W P P'' where
  forall_aemeasurable := h.forall_aemeasurable
  aemeasurable_limit := hW
  tendsto := by
    have hprob : (⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) =
        ⟨P''.map W, inferInstance⟩ := Subtype.ext hlaw
    simpa only [hprob] using h.tendsto

/-- **Exponential-law convergence of normalized survival intensity (`lem:speckle`)**:
`‖∑ j < k n, w n j * exp (-I * θ n j ω)‖^2 / Σ_n →ᵈ Exp(1)`. -/
theorem tendstoInDistribution_normalizedIntensity_expMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {k : ℕ → ℕ} {w : ℕ → ℕ → ℝ} {θ : (n : ℕ) → ℕ → Ω n → ℝ}
    {E : Ω'' → ℝ}
    (hdenom : ∀ n, 0 < phasorDenom k w n) (hmeas : ∀ n, ∀ j < k n, AEMeasurable (θ n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (θ n)) (P n))
    (hcos : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ∂P n = 0)
    (hsin : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ∂P n = 0)
    (hcos2 : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hsin2 : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hcossin : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) * Real.sin (θ n j ω) ∂P n = 0)
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |w n j| / Real.sqrt (phasorDenom k w n))) atTop (𝓝 0))
    (hE : HasLaw E (expMeasure 1) P'') :
    TendstoInDistribution (fun n ω ↦
        ‖∑ j ∈ Finset.range (k n), (w n j : ℂ) * Complex.exp (-Complex.I * (θ n j ω : ℂ))‖ ^ 2 /
          phasorDenom k w n) atTop E P P'' := by
  let μG : Measure (EuclideanSpace ℝ (Fin 2)) :=
    multivariateGaussian 0 ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
  have hclt := tendstoInDistribution_normalizedSurvivalVec_of_max_tendsto hdenom hmeas hindep
    hcos hsin hcos2 hsin2 hcossin hmax (HasLaw.id (μ := μG))
  have hcont := hclt.continuous_comp
    (g := fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) (by fun_prop)
  have heq_I :
      (fun n ↦ (fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ∘ normalizedSurvivalVec k w θ n) =
        fun n ω ↦ ‖∑ j ∈ Finset.range (k n),
          (w n j : ℂ) * Complex.exp (-Complex.I * (θ n j ω : ℂ))‖ ^ 2 / phasorDenom k w n := by
    ext n ω; exact norm_sq_normalizedSurvivalVec_eq k w θ n ω
  rw [heq_I] at hcont
  have hlaw_normSq : μG.map ((fun z : EuclideanSpace ℝ (Fin 2) ↦ ‖z‖ ^ 2) ∘ id) = P''.map E := by
    rw [Function.comp_id, map_normSq_multivariateGaussian_half, hE.map_eq]
  exact tendstoInDistribution_congr_limit_law hcont hE.aemeasurable hlaw_normSq

/-- **Log-intensity convergence in distribution (`lem:speckle`, `eq:speckle`)**:
`log (‖∑ j < k n, w n j * exp (-I * θ n j ω)‖^2 / Σ_n) →ᵈ log E` where `E ~ Exp(1)` has
variance `π^2 / 6 = ψ_1(1)`. -/
theorem tendstoInDistribution_log_normalizedIntensity_expMeasure
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {Ω'' : Type*} [MeasurableSpace Ω''] {P'' : Measure Ω''}
    [IsProbabilityMeasure P''] {k : ℕ → ℕ} {w : ℕ → ℕ → ℝ} {θ : (n : ℕ) → ℕ → Ω n → ℝ}
    {E : Ω'' → ℝ}
    (hdenom : ∀ n, 0 < phasorDenom k w n) (hmeas : ∀ n, ∀ j < k n, AEMeasurable (θ n j) (P n))
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (θ n)) (P n))
    (hcos : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ∂P n = 0)
    (hsin : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ∂P n = 0)
    (hcos2 : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hsin2 : ∀ n, ∀ j < k n, ∫ ω, Real.sin (θ n j ω) ^ 2 ∂P n = 2⁻¹)
    (hcossin : ∀ n, ∀ j < k n, ∫ ω, Real.cos (θ n j ω) * Real.sin (θ n j ω) ∂P n = 0)
    (hmax : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |w n j| / Real.sqrt (phasorDenom k w n))) atTop (𝓝 0))
    (hE : HasLaw E (expMeasure 1) P'') :
    TendstoInDistribution (fun n ω ↦
        Real.log (‖∑ j ∈ Finset.range (k n),
          (w n j : ℂ) * Complex.exp (-Complex.I * (θ n j ω : ℂ))‖ ^ 2 / phasorDenom k w n))
      atTop (fun ω' ↦ Real.log (E ω')) P P'' := by
  have hI := tendstoInDistribution_normalizedIntensity_expMeasure hdenom hmeas hindep
    hcos hsin hcos2 hsin2 hcossin hmax hE
  have hcont : ∀ᵐ x ∂(P''.map E), ContinuousAt Real.log x := by
    rw [hE.map_eq]
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    exact Real.continuousAt_log hx.ne'
  exact hI.comp_of_ae_continuousAt Real.measurable_log hcont

end DecoheredPhasorCLT

end SpeckleUniversality

end Papers.arxiv_2607_17346
