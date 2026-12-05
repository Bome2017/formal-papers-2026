module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Pratt, Oleh Savchuk, Eren Erdogan,
   Ekaksh Kataria, Christal Martin, Syed Afrid Jahan, Frederi Viens, "Optimally Emulating Smooth
   Functions for Bayesian Analyses", arXiv:2610.29685, https://arxiv.org/abs/2610.29685.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.StrictPosDef
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2610_29685.BasisAndKernel
public import TauCeti.Probability.Distributions.Rademacher.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Bochner.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Fourth-Moment Invariance, Non-Gaussian Breaking, and Kernel Positive Definiteness

Formalization of Sections 2.5–2.6 (`smooth_theory.tex`) of Pratt, Savchuk, Erdogan, Kataria,
Martin, Jahan, and Viens, *Optimally Emulating Smooth Functions for Bayesian Analyses*
(`arXiv:2610.29685`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `polyMultiIndices`, `polyEmulator`, `truncatedCovKernel` — degree-`≤ Kmax` polynomial chaos
  truncation, finite-degree covariance kernel, and convergence `tendsto_truncatedCovKernel`.
* `polyEmulator_cov_of_uncorrelated`, `polyEmulator_cov_of_iIndepFun`,
  `coeff_cov_of_hasLaw_gaussian`, `coeff_wick_fourth_of_hasLaw_gaussian`,
  `polyEmulator_cov_of_hasLaw_gaussian`, `polyEmulator_wick_fourth_of_hasLaw_gaussian`,
  `polyEmulator_fourth_moment_of_hasLaw_gaussian` — distribution-free second-moment covariance for
  uncorrelated or independent mean-zero coefficients, and Isserlis/Wick fourth-moment invariance
  under Gaussian coefficient laws (constructed canonically via `gaussianCoeffMeasure`).
* `polyEmulator_fourth_moment_of_iIndepFun`, `rademacherCoeffMeasure`,
  `fourth_moment_rademacher_axis_ne_at_zero` — non-Gaussian fourth-moment translation-invariance
  breaking (`κ ≠ 0`).
* `gaussianKernel_analyticOn`, `gaussianKernel_posSemidef`, `gaussianKernel_isStrictlyPosDef`,
  `gpPowerKernel`, `gpPowerKernelLiteral`, `not_posSemidef_gpPowerKernel_of_two_le` — kernel
  analyticity, positive definiteness, and non-PSD failure of power-exponential kernels for `α ≥ 2`.

## Source correspondence

* `smooth_theory.tex`:
  - , `smooth_theory.tex:63`, , fourth-moment invariance
    (`E_0(Y^4) = 3σ_A^4`), and non-Gaussian excess-kurtosis breaking —
    `polyEmulator_cov_of_uncorrelated`, `polyEmulator_cov_of_iIndepFun`,
    `coeff_cov_of_hasLaw_gaussian`, `polyEmulator_cov_of_hasLaw_gaussian`,
    `polyEmulator_wick_fourth_of_hasLaw_gaussian`, `gaussianCoeffMeasure`,
    `tendsto_integral_pow_four_gaussianCoeffMeasure`, `polyEmulator_fourth_moment_of_iIndepFun`,
    `fourth_moment_rademacher_axis_ne_at_zero`.
  -  — `gaussianKernel_analyticOn`, `gaussianKernel_posSemidef`,
    `gaussianKernel_isStrictlyPosDef`, `gpPowerKernelLiteral`, `gpPowerKernel`,
    `gpPowerKernel_analyticOn`, `not_posSemidef_gpPowerKernelLiteral_of_two_le`,
    `not_posSemidef_gpPowerKernel_of_two_le`.

## Formalization Notes

* `smooth_theory.tex` (, eq. for non-Gaussian `E_0(Y(θ)^4)`) writes `3σ_A^2`
  and omits `Λ^{-4n}` inside `∑_n θ_1^{4n}/(n!)^2`.
*  places the minus sign inside the exponentiation `(-|θ_1-θ_2|^2/(2Λ^2))^α`
  rather than outside; both forms fail positive semidefiniteness for every integer `α ≥ 2`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Nat NNReal Topology

namespace Papers.arxiv_2610_29685

private lemma real_hasSum_exp_fourth (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n.factorial : ℝ)) (Real.exp x) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x

/-! ### 4. Gaussian Fourth-Moment Invariance and Non-Gaussian Breaking -/

section FourthMoments

/-- Finite set of multi-indices `n : Fin N → ℕ` with total degree `∑ i, n i ≤ Kmax`. -/
def polyMultiIndices (N Kmax : ℕ) : Finset (Fin N → ℕ) :=
  (Fintype.piFinset (fun _ : Fin N ↦ Finset.range (Kmax + 1))).filter (fun n ↦ ∑ i, n i ≤ Kmax)

/-- Definitional unfolding of `polyMultiIndices`. -/
theorem polyMultiIndices_def (N Kmax : ℕ) :
    polyMultiIndices N Kmax =
      (Fintype.piFinset (fun _ : Fin N ↦ Finset.range (Kmax + 1))).filter
        (fun n ↦ ∑ i : Fin N, n i ≤ Kmax) := rfl

/-- Membership in `polyMultiIndices N Kmax` characterizes multi-indices of degree `≤ Kmax`. -/
@[simp]
lemma mem_polyMultiIndices {N Kmax : ℕ} {n : Fin N → ℕ} :
    n ∈ polyMultiIndices N Kmax ↔ ∑ i : Fin N, n i ≤ Kmax := by
  simp only [polyMultiIndices, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h), h⟩⟩

/-- Finite-degree polynomial emulator `Y_{≤ Kmax}(θ) = ∑_{|n| ≤ Kmax} A_n 𝒯_n(θ)`. -/
noncomputable def polyEmulator (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n ∈ polyMultiIndices N Kmax, A n * mathcalT N Λ n θ

/-- Definitional unfolding of `polyEmulator`. -/
theorem polyEmulator_def (N Kmax : ℕ) (Λ : ℝ) (A : (Fin N → ℕ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin N)) :
    polyEmulator N Kmax Λ A θ = ∑ n ∈ polyMultiIndices N Kmax, A n * mathcalT N Λ n θ := rfl

/-- Normalized finite-degree covariance kernel `∑_{|n| ≤ Kmax} 𝒯_n(θ_a) 𝒯_n(θ_b)`. -/
noncomputable def truncatedCovKernel (N Kmax : ℕ) (Λ : ℝ)
    (θa θb : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∑ n ∈ polyMultiIndices N Kmax, mathcalT N Λ n θa * mathcalT N Λ n θb

/-- Definitional unfolding of `truncatedCovKernel`. -/
theorem truncatedCovKernel_def (N Kmax : ℕ) (Λ : ℝ) (θa θb : EuclideanSpace ℝ (Fin N)) :
    truncatedCovKernel N Kmax Λ θa θb =
      ∑ n ∈ polyMultiIndices N Kmax, mathcalT N Λ n θa * mathcalT N Λ n θb := rfl

/-- Degree-slice factorization of `truncatedCovKernel`. -/
lemma truncatedCovKernel_eq_exp_mul_sum_range (N Kmax : ℕ) (Λ : ℝ)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    truncatedCovKernel N Kmax Λ θa θb =
      Real.exp (-‖θa‖ ^ 2 / (2 * Λ ^ 2)) * Real.exp (-‖θb‖ ^ 2 / (2 * Λ ^ 2)) *
        ∑ K ∈ Finset.range (Kmax + 1), (⟪θa, θb⟫_ℝ / Λ ^ 2) ^ K / (K.factorial : ℝ) := by
  rw [truncatedCovKernel_def, ← Finset.sum_fiberwise_of_maps_to
    (g := fun n : Fin N → ℕ ↦ ∑ i : Fin N, n i)
    (fun n hn ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_polyMultiIndices.mp hn)))]
  rw [Finset.sum_congr rfl fun K hK ↦ by
      rw [show (polyMultiIndices N Kmax).filter (fun n ↦ ∑ i : Fin N, n i = K) =
          (Finset.univ : Finset (Fin N)).piAntidiag K from by
        ext n; simp only [Finset.mem_filter, mem_polyMultiIndices, Finset.mem_piAntidiag,
          Finset.mem_univ, implies_true, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le.trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hK)),
          h⟩⟩, sum_piAntidiag_mathcalT_mul N K Λ], ← Finset.mul_sum]

/-- Convergence of the finite-degree kernel `truncatedCovKernel` to `gaussianKernel`. -/
theorem tendsto_truncatedCovKernel (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun Kmax ↦ truncatedCovKernel N Kmax Λ θa θb) atTop
      (𝓝 (gaussianKernel Λ θa θb)) := by
  simp_rw [truncatedCovKernel_eq_exp_mul_sum_range N _ Λ θa θb]
  refine (tendsto_const_nhds.mul ((real_hasSum_exp_fourth (⟪θa, θb⟫_ℝ / Λ ^ 2)).tendsto_sum_nat.comp
    (tendsto_add_atTop_nat 1))).trans_eq (congrArg 𝓝 ?_)
  rw [← Real.exp_add, ← Real.exp_add, gaussianKernel_def]
  congr 1; rw [norm_sub_sq_real]; field_simp [hΛ]; ring

private lemma sum4_pair_factor {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b c d : ι → ℝ) (v : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s,
        (a i * b j * c m * d n) * ((if i = j then v else 0) * (if m = n then v else 0))) =
      (v * ∑ i ∈ s, a i * b i) * (v * ∑ m ∈ s, c m * d m) := by
  rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s,
      (a i * b j * c m * d n) * ((if i = j then v else 0) * (if m = n then v else 0))) =
      ∑ i ∈ s, ∑ m ∈ s, (a i * b i * v) * (c m * d m * v) from Finset.sum_congr rfl fun i hi ↦ by
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (fun h ↦ absurd hi h)]
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Finset.sum_eq_single m (fun n _ hnm ↦ by simp [Ne.symm hnm]) (fun h ↦ absurd hm h)]
      simp; ring,
    Finset.mul_sum, Finset.mul_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum4_three_pairings {N Kmax : ℕ} {Λ : ℝ} (v : ℝ)
    (θa θb θc θd : EuclideanSpace ℝ (Fin N)) :
    (∑ i ∈ polyMultiIndices N Kmax, ∑ j ∈ polyMultiIndices N Kmax,
        ∑ m ∈ polyMultiIndices N Kmax, ∑ n ∈ polyMultiIndices N Kmax,
          (mathcalT N Λ i θa * mathcalT N Λ j θb * mathcalT N Λ m θc * mathcalT N Λ n θd) *
            ((if i = j then v else 0) * (if m = n then v else 0))) +
      (∑ i ∈ polyMultiIndices N Kmax, ∑ j ∈ polyMultiIndices N Kmax,
        ∑ m ∈ polyMultiIndices N Kmax, ∑ n ∈ polyMultiIndices N Kmax,
          (mathcalT N Λ i θa * mathcalT N Λ m θc * mathcalT N Λ j θb * mathcalT N Λ n θd) *
            ((if i = m then v else 0) * (if j = n then v else 0))) +
      (∑ i ∈ polyMultiIndices N Kmax, ∑ j ∈ polyMultiIndices N Kmax,
        ∑ m ∈ polyMultiIndices N Kmax, ∑ n ∈ polyMultiIndices N Kmax,
          (mathcalT N Λ i θa * mathcalT N Λ n θd * mathcalT N Λ j θb * mathcalT N Λ m θc) *
            ((if i = n then v else 0) * (if j = m then v else 0))) =
      (v * truncatedCovKernel N Kmax Λ θa θb) * (v * truncatedCovKernel N Kmax Λ θc θd) +
      (v * truncatedCovKernel N Kmax Λ θa θc) * (v * truncatedCovKernel N Kmax Λ θb θd) +
      (v * truncatedCovKernel N Kmax Λ θa θd) * (v * truncatedCovKernel N Kmax Λ θb θc) := by
  let s := polyMultiIndices N Kmax; let T := mathcalT N Λ
  rw [show (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s, (T i θa * T j θb * T m θc * T n θd) *
        ((if i = j then v else 0) * (if m = n then v else 0))) =
      (v * truncatedCovKernel N Kmax Λ θa θb) * (v * truncatedCovKernel N Kmax Λ θc θd) from by
        simpa [truncatedCovKernel_def, T] using sum4_pair_factor s (T · θa) (T · θb) (T · θc)
          (T · θd) v,
    show (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s, (T i θa * T m θc * T j θb * T n θd) *
        ((if i = m then v else 0) * (if j = n then v else 0))) =
      (v * truncatedCovKernel N Kmax Λ θa θc) * (v * truncatedCovKernel N Kmax Λ θb θd) from by
        rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        simpa [truncatedCovKernel_def, T] using sum4_pair_factor s (T · θa) (T · θc) (T · θb)
          (T · θd) v,
    show (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s, (T i θa * T n θd * T j θb * T m θc) *
        ((if i = n then v else 0) * (if j = m then v else 0))) =
      (v * truncatedCovKernel N Kmax Λ θa θd) * (v * truncatedCovKernel N Kmax Λ θb θc) from by
        rw [Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_comm],
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm]
        simpa [truncatedCovKernel_def, T] using sum4_pair_factor s (T · θa) (T · θd) (T · θb)
          (T · θc) v]

private lemma sum4_polyEmulator_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N Kmax : ℕ} {Λ : ℝ} (A : (Fin N → ℕ) → Ω → ℝ)
    (hint4 : ∀ i ∈ polyMultiIndices N Kmax, ∀ j ∈ polyMultiIndices N Kmax,
      ∀ m ∈ polyMultiIndices N Kmax, ∀ n ∈ polyMultiIndices N Kmax,
      Integrable (fun ω ↦ A i ω * A j ω * A m ω * A n ω) P)
    (θa θb θc θd : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa * polyEmulator N Kmax Λ (fun n ↦ A n ω) θb *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θc * polyEmulator N Kmax Λ (fun n ↦ A n ω) θd ∂P =
      ∑ i ∈ polyMultiIndices N Kmax, ∑ j ∈ polyMultiIndices N Kmax,
        ∑ m ∈ polyMultiIndices N Kmax, ∑ n ∈ polyMultiIndices N Kmax,
          (mathcalT N Λ i θa * mathcalT N Λ j θb * mathcalT N Λ m θc * mathcalT N Λ n θd) *
            ∫ ω, A i ω * A j ω * A m ω * A n ω ∂P := by
  let s := polyMultiIndices N Kmax; let T := mathcalT N Λ
  have hint : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ s, ∀ n ∈ s, Integrable (fun ω ↦
      (T i θa * T j θb * T m θc * T n θd) * (A i ω * A j ω * A m ω * A n ω)) P :=
    fun i hi j hj m hm n hn ↦ (hint4 i hi j hj m hm n hn).const_mul _
  rw [show (fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb * polyEmulator N Kmax Λ (fun n ↦ A n ω) θc *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θd) =
      fun ω ↦ ∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s,
        (T i θa * T j θb * T m θc * T n θd) * (A i ω * A j ω * A m ω * A n ω) from funext fun ω ↦ by
      simp only [polyEmulator_def, s, T]
      rw [mul_assoc _ (∑ m ∈ s, _), Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum s (fun i hi ↦ integrable_finsetSum s fun j hj ↦
      integrable_finsetSum s fun m hm ↦ integrable_finsetSum s fun n hn ↦ hint i hi j hj m hm n hn)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (fun j hj ↦ integrable_finsetSum s fun m hm ↦
    integrable_finsetSum s fun n hn ↦ hint i hi j hj m hm n hn)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum s (fun m hm ↦ integrable_finsetSum s fun n hn ↦ hint i hi j hj m hm n hn)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [integral_finsetSum s (fun n hn ↦ hint i hi j hj m hm n hn)]
  exact Finset.sum_congr rfl fun n _ ↦ integral_const_mul _ _

section GaussianWick

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma integrable_quad_of_hasLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (i j : ι) : Integrable (fun ω ↦ X i ω * X j ω) P := by
  refine (hX.integrable_comp (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) 0 S (fun k ↦ (if k = i then 1 else 0) + (if k = j then 1 else 0))))
    |>.congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_def, PiLp.zero_apply, sub_zero]
  by_cases hij : i = j
  · subst hij; rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [hki])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]; simp [pow_two]
  · rw [Finset.prod_eq_mul i j hij (fun k _ ⟨hki, hkj⟩ ↦ by simp [hki, hkj])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem) (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    simp [hij, Ne.symm hij]

private lemma integrable_four_of_hasLaw {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ WithLp.toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (i j k l : ι) : Integrable (fun ω ↦ X i ω * X j ω * X k ω * X l ω) P := by
  let idx : Fin 4 → ι := ![i, j, k, l]
  let n : ι → ℕ := fun r ↦ (Finset.univ.filter fun q : Fin 4 ↦ idx q = r).card
  refine (hX.integrable_comp (TauCeti.Probability.integrable_prod_pow_sub_multivariateGaussian
    (0 : EuclideanSpace ℝ ι) 0 S n)).congr (ae_of_all _ fun ω ↦ ?_)
  simp only [Function.comp_def, PiLp.zero_apply, sub_zero]
  rw [← (by simpa [n] using (Finset.prod_fiberwise_of_maps_to' (s := Finset.univ)
      (t := (Finset.univ : Finset ι)) (g := idx) (fun _ _ ↦ Finset.mem_univ _)
      (fun r ↦ X r ω)).symm : (∏ q : Fin 4, X (idx q) ω) = ∏ r : ι, X r ω ^ n r),
    Fin.prod_univ_four]; simp [idx, mul_assoc]

/-- Covariance of Gaussian polynomial coefficients (`eq:AGauss`):
`Cov_0(A_m, A_n) = σ_A² δ_{m, n}`. -/
theorem coeff_cov_of_hasLaw_gaussian {N Kmax : ℕ} {σA : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hA : HasLaw (fun ω ↦ WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ A n.1 ω))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ))) P)
    {m n : Fin N → ℕ} (hm : m ∈ polyMultiIndices N Kmax)
    (hn : n ∈ polyMultiIndices N Kmax) :
    ∫ ω, A m ω * A n ω ∂P = if m = n then σA ^ 2 else 0 := by
  have hcov := covariance_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (polyMultiIndices N Kmax)))
    (Matrix.PosSemidef.one.smul (sq_nonneg σA)) ⟨m, hm⟩ ⟨n, hn⟩
  rw [covariance, TauCeti.Probability.integral_eval_multivariateGaussian,
    TauCeti.Probability.integral_eval_multivariateGaussian] at hcov
  rw [show ∫ ω, A m ω * A n ω ∂P = ∫ x : EuclideanSpace ℝ (polyMultiIndices N Kmax),
      x ⟨m, hm⟩ * x ⟨n, hn⟩ ∂(multivariateGaussian 0 (σA ^ 2 • 1)) by
    simpa [Function.comp_def] using hA.integral_comp (f := fun x : EuclideanSpace ℝ
      (polyMultiIndices N Kmax) ↦ x ⟨m, hm⟩ * x ⟨n, hn⟩) (by fun_prop)]
  simpa [Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff] using hcov

/-- Gaussian coefficient fourth-moment Wick identity (`eq:Acumulant`). -/
theorem coeff_wick_fourth_of_hasLaw_gaussian {N Kmax : ℕ} {σA : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hA : HasLaw (fun ω ↦ WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ A n.1 ω))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ))) P)
    {i j m n : Fin N → ℕ} (hi : i ∈ polyMultiIndices N Kmax) (hj : j ∈ polyMultiIndices N Kmax)
    (hm : m ∈ polyMultiIndices N Kmax) (hn : n ∈ polyMultiIndices N Kmax) :
    ∫ ω, A i ω * A j ω * A m ω * A n ω ∂P =
      (∫ ω, A i ω * A j ω ∂P) * (∫ ω, A m ω * A n ω ∂P) +
      (∫ ω, A i ω * A m ω ∂P) * (∫ ω, A j ω * A n ω ∂P) +
      (∫ ω, A i ω * A n ω ∂P) * (∫ ω, A j ω * A m ω ∂P) := by
  have h4 := hA.integral_mul_mul_mul_sub_multivariateGaussian
    (Matrix.PosSemidef.one.smul (sq_nonneg σA)) ⟨i, hi⟩ ⟨j, hj⟩ ⟨m, hm⟩ ⟨n, hn⟩
  simp only [PiLp.zero_apply, sub_zero] at h4
  rw [h4, coeff_cov_of_hasLaw_gaussian hA hi hj, coeff_cov_of_hasLaw_gaussian hA hm hn,
    coeff_cov_of_hasLaw_gaussian hA hi hm, coeff_cov_of_hasLaw_gaussian hA hj hn,
    coeff_cov_of_hasLaw_gaussian hA hi hn, coeff_cov_of_hasLaw_gaussian hA hj hm]
  simp [Matrix.smul_apply, Matrix.one_apply, Subtype.ext_iff]

/-- Two-point covariance of `polyEmulator` under pairwise uncorrelated coefficients of common
second moment `σ_A²`. -/
theorem polyEmulator_cov_of_uncorrelated {N Kmax : ℕ} {σA Λ : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hint : ∀ m ∈ polyMultiIndices N Kmax, ∀ n ∈ polyMultiIndices N Kmax,
      Integrable (fun ω ↦ A m ω * A n ω) P)
    (hcov : ∀ m ∈ polyMultiIndices N Kmax, ∀ n ∈ polyMultiIndices N Kmax,
      ∫ ω, A m ω * A n ω ∂P = if m = n then σA ^ 2 else 0)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb ∂P =
      σA ^ 2 * truncatedCovKernel N Kmax Λ θa θb := by
  let s := polyMultiIndices N Kmax; let T := mathcalT N Λ
  have hint' : ∀ m ∈ s, ∀ n ∈ s, Integrable (fun ω ↦ (T m θa * T n θb) * (A m ω * A n ω)) P :=
    fun m hm n hn ↦ (hint m hm n hn).const_mul _
  rw [show (fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb) =
      fun ω ↦ ∑ m ∈ s, ∑ n ∈ s, (T m θa * T n θb) * (A m ω * A n ω) from funext fun ω ↦ by
        simp only [polyEmulator_def, s, T]; rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum s (fun m hm ↦ integrable_finsetSum s fun n hn ↦ hint' m hm n hn)]
  have hterm : ∀ m ∈ s, ∫ ω, ∑ n ∈ s, (T m θa * T n θb) * (A m ω * A n ω) ∂P =
      σA ^ 2 * (T m θa * T m θb) := by
    intro m hm; rw [integral_finsetSum s (fun n hn ↦ hint' m hm n hn),
      Finset.sum_eq_single m (fun n hn hnm ↦ ?_) (fun h ↦ absurd hm h)]
    · rw [integral_const_mul, hcov m hm m hm]; simp; ring
    · rw [integral_const_mul, hcov m hm n hn]; simp [Ne.symm hnm]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, truncatedCovKernel_def]

/-- Two-point covariance of `polyEmulator` under mutually independent mean-zero coefficients of
common second moment `σ_A²`, independent of the marginal distribution. -/
theorem polyEmulator_cov_of_iIndepFun {N Kmax : ℕ} {σA Λ : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (h_indep : iIndepFun A P)
    (hmeas : ∀ n ∈ polyMultiIndices N Kmax, AEMeasurable (A n) P)
    (h2int : ∀ n ∈ polyMultiIndices N Kmax, Integrable (fun ω ↦ A n ω ^ 2) P)
    (h1 : ∀ n ∈ polyMultiIndices N Kmax, ∫ ω, A n ω ∂P = 0)
    (h2 : ∀ n ∈ polyMultiIndices N Kmax, ∫ ω, A n ω ^ 2 ∂P = σA ^ 2)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb ∂P =
      σA ^ 2 * truncatedCovKernel N Kmax Λ θa θb := by
  refine polyEmulator_cov_of_uncorrelated (fun m hm n hn ↦ ?_) (fun m hm n hn ↦ ?_) θa θb
  · refine ((h2int m hm).add (h2int n hn)).mono'
      ((hmeas m hm).aestronglyMeasurable.mul (hmeas n hn).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    refine abs_le.mpr ⟨?_, ?_⟩ <;>
      nlinarith [sq_nonneg (A m ω - A n ω), sq_nonneg (A m ω + A n ω)]
  · by_cases hmn : m = n
    · subst hmn; simp only [↓reduceIte, ← sq]; exact h2 m hm
    · simp only [hmn, ↓reduceIte]
      rw [(h_indep.indepFun hmn).integral_fun_mul_eq_mul_integral
        (hmeas m hm).aestronglyMeasurable (hmeas n hn).aestronglyMeasurable,
        h1 m hm, h1 n hn, mul_zero]

/-- Two-point covariance of `polyEmulator` under Gaussian coefficients. -/
theorem polyEmulator_cov_of_hasLaw_gaussian {N Kmax : ℕ} {σA Λ : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hA : HasLaw (fun ω ↦ WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ A n.1 ω))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ))) P)
    (θa θb : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb ∂P =
      σA ^ 2 * truncatedCovKernel N Kmax Λ θa θb :=
  polyEmulator_cov_of_uncorrelated
    (fun m hm n hn ↦ integrable_quad_of_hasLaw hA ⟨m, hm⟩ ⟨n, hn⟩)
    (fun _ hm _ hn ↦ coeff_cov_of_hasLaw_gaussian hA hm hn) θa θb

/-- Fourth-moment Isserlis/Wick identity for `polyEmulator` under Gaussian coefficients. -/
theorem polyEmulator_wick_fourth_of_hasLaw_gaussian {N Kmax : ℕ} {σA Λ : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hA : HasLaw (fun ω ↦ WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ A n.1 ω))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ))) P)
    (θa θb θc θd : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θb *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θc *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θd ∂P =
      (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θb ∂P) *
        (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θc *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θd ∂P) +
      (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θc ∂P) *
        (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θb *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θd ∂P) +
      (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θa *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θd ∂P) *
        (∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θb *
          polyEmulator N Kmax Λ (fun n ↦ A n ω) θc ∂P) := by
  let s := polyMultiIndices N Kmax; let T := mathcalT N Λ
  rw [sum4_polyEmulator_integral A (fun i hi j hj m hm n hn ↦
    integrable_four_of_hasLaw hA ⟨i, hi⟩ ⟨j, hj⟩ ⟨m, hm⟩ ⟨n, hn⟩)]
  have hwick : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ s, ∀ n ∈ s,
      (T i θa * T j θb * T m θc * T n θd) * ∫ ω, A i ω * A j ω * A m ω * A n ω ∂P =
        (T i θa * T j θb * T m θc * T n θd) *
          ((if i = j then σA ^ 2 else 0) * (if m = n then σA ^ 2 else 0)) +
        (T i θa * T m θc * T j θb * T n θd) *
          ((if i = m then σA ^ 2 else 0) * (if j = n then σA ^ 2 else 0)) +
        (T i θa * T n θd * T j θb * T m θc) *
          ((if i = n then σA ^ 2 else 0) * (if j = m then σA ^ 2 else 0)) := by
    intro i hi j hj m hm n hn
    rw [coeff_wick_fourth_of_hasLaw_gaussian hA hi hj hm hn,
      coeff_cov_of_hasLaw_gaussian hA hi hj, coeff_cov_of_hasLaw_gaussian hA hm hn,
      coeff_cov_of_hasLaw_gaussian hA hi hm, coeff_cov_of_hasLaw_gaussian hA hj hn,
      coeff_cov_of_hasLaw_gaussian hA hi hn, coeff_cov_of_hasLaw_gaussian hA hj hm]; ring
  rw [Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hwick i hi j hj m hm n hn)]
  simp only [Finset.sum_add_distrib]
  rw [sum4_three_pairings (σA ^ 2) θa θb θc θd,
    polyEmulator_cov_of_hasLaw_gaussian hA θa θb, polyEmulator_cov_of_hasLaw_gaussian hA θc θd,
    polyEmulator_cov_of_hasLaw_gaussian hA θa θc, polyEmulator_cov_of_hasLaw_gaussian hA θb θd,
    polyEmulator_cov_of_hasLaw_gaussian hA θa θd, polyEmulator_cov_of_hasLaw_gaussian hA θb θc]

/-- Diagonal fourth moment `E_0[Y_{≤ Kmax}(θ)^4] = 3 (σ_A^2 K_{≤ Kmax}(θ, θ))^2` under Gaussian
coefficients. -/
theorem polyEmulator_fourth_moment_of_hasLaw_gaussian {N Kmax : ℕ} {σA Λ : ℝ}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (hA : HasLaw (fun ω ↦ WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ A n.1 ω))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ))) P)
    (θ : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θ ^ 4 ∂P =
      3 * (σA ^ 2 * truncatedCovKernel N Kmax Λ θ θ) ^ 2 := by
  rw [show (fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θ ^ 4) =
      fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ from funext fun ω ↦ by ring,
    polyEmulator_wick_fourth_of_hasLaw_gaussian hA θ θ θ θ,
    polyEmulator_cov_of_hasLaw_gaussian hA θ θ]; ring

end GaussianWick

/-- Canonical infinite-product probability space for i.i.d. Gaussian coefficients
`A_n ~ N(0, σ_A²)`. -/
noncomputable def gaussianCoeffMeasure (N : ℕ) (σA : ℝ) : Measure ((Fin N → ℕ) → ℝ) :=
  Measure.infinitePi (fun _ : Fin N → ℕ ↦ gaussianReal 0 (Real.toNNReal (σA ^ 2)))

/-- Law of the finite-degree projection of `gaussianCoeffMeasure`. -/
lemma hasLaw_gaussianCoeffMeasure (N Kmax : ℕ) (σA : ℝ) :
    HasLaw (fun (ω : (Fin N → ℕ) → ℝ) ↦
        WithLp.toLp 2 (fun n : polyMultiIndices N Kmax ↦ ω n.1))
      (multivariateGaussian 0 (σA ^ 2 • (1 : Matrix (polyMultiIndices N Kmax)
        (polyMultiIndices N Kmax) ℝ)))
      (gaussianCoeffMeasure N σA) := by
  let s := polyMultiIndices N Kmax; let v : ℝ≥0 := Real.toNNReal (σA ^ 2)
  have hpi : (gaussianCoeffMeasure N σA).map (fun ω (n : s) ↦ ω n.1) =
      Measure.pi (fun _ : s ↦ gaussianReal 0 v) := by
    rw [gaussianCoeffMeasure, show (fun (ω : (Fin N → ℕ) → ℝ) (n : s) ↦ ω n.1) =
      Finset.restrict s from rfl, Measure.infinitePi_map_restrict]
  have hchar : (Measure.pi (fun _ : s ↦ gaussianReal 0 v)).map (WithLp.toLp 2) =
      multivariateGaussian 0 (σA ^ 2 • (1 : Matrix s s ℝ)) := by
    apply Measure.ext_of_charFun; ext t
    have hS : (σA ^ 2 • (1 : Matrix s s ℝ)).PosSemidef := Matrix.PosSemidef.one.smul (sq_nonneg σA)
    rw [charFun_multivariateGaussian hS, charFun_apply,
      integral_map (PiLp.continuous_toLp 2 _).aemeasurable (by fun_prop)]
    have heq_int : (fun x : s → ℝ ↦ Complex.exp ((⟪WithLp.toLp 2 x, t⟫_ℝ : ℂ) * Complex.I)) =
        fun x ↦ ∏ i : s, Complex.exp ((t i : ℂ) * (x i : ℂ) * Complex.I) := funext fun x ↦ by
      rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial,
        Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; congr 1; push_cast; ring
    rw [heq_int, show (∫ x : s → ℝ, ∏ i : s, Complex.exp ((t i : ℂ) * (x i : ℂ) * Complex.I)
        ∂Measure.pi fun _ : s ↦ gaussianReal 0 v) =
        ∏ i : s, ∫ y : ℝ, Complex.exp ((t i : ℂ) * (y : ℂ) * Complex.I) ∂gaussianReal 0 v from
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun (i : s) (y : ℝ) ↦ Complex.exp ((t i : ℂ) * (y : ℂ) * Complex.I))]
    simp_rw [← charFun_apply_real, charFun_gaussianReal]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, ← Complex.exp_sum]
    have hdot : t.ofLp ⬝ᵥ Matrix.mulVec (σA ^ 2 • (1 : Matrix s s ℝ)) t.ofLp =
        ∑ i : s, σA ^ 2 * (t i) ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, dotProduct,
        Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    congr 1; rw [hdot]; push_cast [v, Real.coe_toNNReal _ (sq_nonneg σA)]
    simp only [Finset.sum_div, Finset.sum_neg_distrib, inner_zero_right, Complex.ofReal_zero,
      zero_mul, zero_sub]
  refine ⟨((PiLp.continuous_toLp 2 (fun _ : s ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply n.1)).aemeasurable, ?_⟩
  rw [show (fun (ω : (Fin N → ℕ) → ℝ) ↦ WithLp.toLp 2 (fun n : s ↦ ω n.1)) =
      (WithLp.toLp 2) ∘ (fun ω (n : s) ↦ ω n.1) from rfl,
    ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable
      (measurable_pi_iff.mpr fun n ↦ measurable_pi_apply n.1), hpi, hchar]

/-- Position-independent Gaussian fourth moment `E_0[Y_{≤ Kmax}(θ)^4] → 3σ_A^4` as
`Kmax → ∞`. -/
theorem tendsto_integral_pow_four_gaussianCoeffMeasure (N : ℕ) {σA Λ : ℝ} (hΛ : Λ ≠ 0)
    (θ : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun Kmax : ℕ ↦
        ∫ ω : (Fin N → ℕ) → ℝ, polyEmulator N Kmax Λ ω θ ^ 4 ∂(gaussianCoeffMeasure N σA))
      atTop (𝓝 (3 * σA ^ 4)) := by
  rw [show (fun Kmax : ℕ ↦
      ∫ ω : (Fin N → ℕ) → ℝ, polyEmulator N Kmax Λ ω θ ^ 4 ∂(gaussianCoeffMeasure N σA)) =
      fun Kmax ↦ 3 * (σA ^ 2 * truncatedCovKernel N Kmax Λ θ θ) ^ 2 from
    funext fun Kmax ↦ polyEmulator_fourth_moment_of_hasLaw_gaussian
      (hasLaw_gaussianCoeffMeasure N Kmax σA) θ]
  refine (tendsto_const_nhds.mul ((tendsto_const_nhds.mul
    (tendsto_truncatedCovKernel N hΛ θ θ)).pow 2)).trans_eq (congrArg 𝓝 ?_)
  rw [gaussianKernel_self]; ring

section NonGaussianBreaking

private lemma integral_four_of_iIndepFun {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (h_indep : iIndepFun A P) (hmeas : ∀ n, AEMeasurable (A n) P)
    {σA κ : ℝ} (h1 : ∀ n, ∫ ω, A n ω ∂P = 0)
    (h2 : ∀ n, ∫ ω, A n ω ^ 2 ∂P = σA ^ 2) (h4eq : ∀ n, ∫ ω, A n ω ^ 4 ∂P = 3 * σA ^ 4 + κ)
    (i j m n : Fin N → ℕ) :
    ∫ ω, A i ω * A j ω * A m ω * A n ω ∂P =
      (if i = j then σA ^ 2 else 0) * (if m = n then σA ^ 2 else 0) +
      (if i = m then σA ^ 2 else 0) * (if j = n then σA ^ 2 else 0) +
      (if i = n then σA ^ 2 else 0) * (if j = m then σA ^ 2 else 0) +
      (if i = j ∧ j = m ∧ m = n then κ else 0) := by
  let s : Finset (Fin N → ℕ) := {i, j, m, n}
  let idx : Fin 4 → (Fin N → ℕ) := fun q ↦ match q with | 0 => i | 1 => j | 2 => m | 3 => n
  let deg : (Fin N → ℕ) → ℕ := fun r ↦
    (if r = i then 1 else 0) + (if r = j then 1 else 0) +
      (if r = m then 1 else 0) + (if r = n then 1 else 0)
  have hcard_deg : ∀ r : Fin N → ℕ,
      (Finset.univ.filter fun q : Fin 4 ↦ idx q = r).card = deg r := fun r ↦ by
    rw [Finset.card_filter, Fin.sum_univ_four]; simp only [idx, deg, eq_comm]
  have hrew : (fun ω ↦ A i ω * A j ω * A m ω * A n ω) = fun ω ↦ ∏ r : s, A r.1 ω ^ deg r.1 := by
    ext ω; rw [Finset.prod_coe_sort s (fun r ↦ A r ω ^ deg r), ← (by simpa [hcard_deg] using
      (Finset.prod_fiberwise_of_maps_to' (g := idx) (s := Finset.univ) (t := s)
        (fun q _ ↦ by fin_cases q <;> simp [idx, s]) (fun r ↦ A r ω)).symm :
      (∏ q : Fin 4, A (idx q) ω) = ∏ r ∈ s, A r ω ^ deg r), Fin.prod_univ_four]
  rw [hrew, (h_indep.precomp Subtype.coe_injective).integral_fun_prod_comp
    (f := fun (r : s) (x : ℝ) ↦ x ^ deg r.1) (fun r ↦ hmeas r.1)
    (fun _ ↦ (continuous_pow _).aestronglyMeasurable),
    Finset.prod_coe_sort s (fun r ↦ ∫ ω, A r ω ^ deg r ∂P)]
  have hsum4 : ∑ q ∈ s, deg q = 4 := by
    have hcard := Finset.card_eq_sum_card_fiberwise (f := idx)
      (s := (Finset.univ : Finset (Fin 4))) (t := s) (fun q _ ↦ by fin_cases q <;> simp [idx, s])
    rw [Finset.card_fin, Finset.sum_congr rfl (fun q _ ↦ hcard_deg q)] at hcard; exact hcard.symm
  have hdeg_bd : ∀ r ∈ s, 1 ≤ deg r ∧ deg r ≤ 4 := fun r hr ↦ by
    have hpos : 0 < deg r := by
      simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr
      dsimp [deg]; rcases hr with rfl | rfl | rfl | rfl <;> simp
    have hle : deg r ≤ 4 := by dsimp [deg]; split_ifs <;> omega
    exact ⟨hpos, hle⟩
  by_cases h1deg : ∃ r ∈ s, deg r = 1
  · obtain ⟨r₀, hr₀, hdeg1⟩ := h1deg
    rw [Finset.prod_eq_zero hr₀ (by simpa [hdeg1] using h1 r₀)]
    have hdiff : ∀ {a b : Fin N → ℕ}, r₀ = a → r₀ ≠ b → a ≠ b := fun ha hb hab ↦ hb (ha.trans hab)
    have huniq : (r₀ = i ∧ r₀ ≠ j ∧ r₀ ≠ m ∧ r₀ ≠ n) ∨ (r₀ ≠ i ∧ r₀ = j ∧ r₀ ≠ m ∧ r₀ ≠ n) ∨
        (r₀ ≠ i ∧ r₀ ≠ j ∧ r₀ = m ∧ r₀ ≠ n) ∨ (r₀ ≠ i ∧ r₀ ≠ j ∧ r₀ ≠ m ∧ r₀ = n) := by
      dsimp [deg] at hdeg1; split_ifs at hdeg1 <;> (try omega) <;> simp_all
    rcases huniq with ⟨hri, hrj, hrm, hrn⟩ | ⟨hri, hrj, hrm, hrn⟩ |
        ⟨hri, hrj, hrm, hrn⟩ | ⟨hri, hrj, hrm, hrn⟩
    · simp [hdiff hri hrj, hdiff hri hrm, hdiff hri hrn]
    · simp [(hdiff hrj hri).symm, hdiff hrj hrm, hdiff hrj hrn]
    · simp [(hdiff hrm hri).symm, (hdiff hrm hrj).symm, hdiff hrm hrn]
    · simp [(hdiff hrn hri).symm, (hdiff hrn hrj).symm, (hdiff hrn hrm).symm]
  · push Not at h1deg; by_cases heq4 : i = j ∧ j = m ∧ m = n
    · obtain ⟨rfl, rfl, rfl⟩ := heq4
      rw [show s = {i} by simp [s], Finset.prod_singleton, show deg i = 4 by simp [deg], h4eq i]
      simp; ring
    · have hcase2 : ∀ r ∈ s, deg r = 2 := by
        intro r hr; obtain ⟨hge1, hle4⟩ := hdeg_bd r hr; have hne1 := h1deg r hr
        have hne3 : deg r ≠ 3 := fun h3 ↦ by
          have hsub : ∑ q ∈ s.erase r, deg q = 1 := by
            have := Finset.add_sum_erase s deg hr; omega
          obtain ⟨r', hr', _⟩ : ∃ r' ∈ s.erase r, 0 < deg r' := by
            by_contra! h0; have := Finset.sum_eq_zero fun q hq ↦ Nat.eq_zero_of_le_zero (h0 q hq)
            omega
          have := Finset.single_le_sum (f := deg) (fun _ _ ↦ Nat.zero_le _) hr'
          exact h1deg r' (Finset.mem_of_mem_erase hr')
            (by have := (hdeg_bd r' (Finset.mem_of_mem_erase hr')).1; omega)
        have hne4 : deg r ≠ 4 := fun h4 ↦ by
          have hsub : ∑ q ∈ s.erase r, deg q = 0 := by
            have := Finset.add_sum_erase s deg hr; omega
          have hs_sub : ∀ q ∈ s, q = r := fun q hq ↦ by_contra fun hqr ↦ by
            have := (hdeg_bd q hq).1; have := Finset.single_le_sum (f := deg)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hqr, hq⟩); omega
          exact heq4 ⟨(hs_sub i (by simp [s])).trans (hs_sub j (by simp [s])).symm,
            (hs_sub j (by simp [s])).trans (hs_sub m (by simp [s])).symm,
            (hs_sub m (by simp [s])).trans (hs_sub n (by simp [s])).symm⟩
        omega
      have hscard : s.card = 2 := by
        rw [Finset.sum_congr rfl fun r hr ↦ hcase2 r hr, Finset.sum_const, smul_eq_mul] at hsum4
        omega
      rw [show ∏ r ∈ s, ∫ ω, A r ω ^ deg r ∂P = (σA ^ 2) ^ s.card by
        rw [Finset.prod_congr rfl fun r hr ↦ by rw [hcase2 r hr, h2 r], Finset.prod_const], hscard]
      simp only [heq4, ↓reduceIte, add_zero]
      have hdegi := hcase2 i (by simp [s])
      have huniq2 : (i = j ∧ i ≠ m ∧ i ≠ n) ∨ (i ≠ j ∧ i = m ∧ i ≠ n) ∨
          (i ≠ j ∧ i ≠ m ∧ i = n) := by
        dsimp [deg] at hdegi; rw [show (if i = i then 1 else 0) = 1 by simp] at hdegi
        split_ifs at hdegi <;> (try omega) <;> simp_all
      rcases huniq2 with ⟨hij, him, hin⟩ | ⟨hij, him, hin⟩ | ⟨hij, him, hin⟩
      · have hmn : m = n := by_contra fun hmn ↦ by
          have hdm := hcase2 m (by simp [s]); dsimp [deg] at hdm
          simp [Ne.symm him, ← hij, hmn] at hdm
        subst hij hmn; simp [him]; ring
      · have hjn : j = n := by_contra fun hjn ↦ by
          have hdj := hcase2 j (by simp [s]); dsimp [deg] at hdj
          simp [Ne.symm hij, ← him, hjn] at hdj
        subst him hjn; simp [hij]; ring
      · have hjm : j = m := by_contra fun hjm ↦ by
          have hdj := hcase2 j (by simp [s]); dsimp [deg] at hdj
          simp [Ne.symm hij, ← hin, hjm] at hdj
        subst hin hjm; simp [hij]; ring

/-- Exact non-Gaussian fourth-moment expansion for `polyEmulator`, showing the excess kurtosis
`κ = E[A_n⁴] - 3σ_A⁴` contribution `κ ∑_{|n| ≤ Kmax} 𝒯_n(θ)⁴`. -/
theorem polyEmulator_fourth_moment_of_iIndepFun {N Kmax : ℕ} {Λ σA κ : ℝ}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : (Fin N → ℕ) → Ω → ℝ}
    (h_indep : iIndepFun A P) (hmeas : ∀ n, AEMeasurable (A n) P)
    (h4 : ∀ n, Integrable (fun ω ↦ A n ω ^ 4) P)
    (h1 : ∀ n, ∫ ω, A n ω ∂P = 0) (h2 : ∀ n, ∫ ω, A n ω ^ 2 ∂P = σA ^ 2)
    (h4eq : ∀ n, ∫ ω, A n ω ^ 4 ∂P = 3 * σA ^ 4 + κ) (θ : EuclideanSpace ℝ (Fin N)) :
    ∫ ω, polyEmulator N Kmax Λ (fun n ↦ A n ω) θ ^ 4 ∂P =
      3 * (σA ^ 2 * truncatedCovKernel N Kmax Λ θ θ) ^ 2 +
        κ * ∑ n ∈ polyMultiIndices N Kmax, mathcalT N Λ n θ ^ 4 := by
  let s := polyMultiIndices N Kmax; let T := mathcalT N Λ
  have hint_prod4 : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ s, ∀ n ∈ s,
      Integrable (fun ω ↦ A i ω * A j ω * A m ω * A n ω) P := fun i _ j _ m _ n _ ↦ by
    have hbd : ∀ ω, ‖A i ω * A j ω * A m ω * A n ω‖ ≤
        A i ω ^ 4 + A j ω ^ 4 + A m ω ^ 4 + A n ω ^ 4 := fun ω ↦ by
      rw [Real.norm_eq_abs]; refine abs_le.mpr ⟨?_, ?_⟩ <;>
        nlinarith [sq_nonneg (A i ω * A j ω - A m ω * A n ω),
          sq_nonneg (A i ω * A j ω + A m ω * A n ω),
          sq_nonneg (A i ω ^ 2 - A j ω ^ 2), sq_nonneg (A m ω ^ 2 - A n ω ^ 2),
          sq_nonneg (A i ω), sq_nonneg (A j ω), sq_nonneg (A m ω), sq_nonneg (A n ω)]
    exact ((((h4 i).add (h4 j)).add (h4 m)).add (h4 n)).mono'
      ((((hmeas i).aestronglyMeasurable.mul (hmeas j).aestronglyMeasurable).mul
        (hmeas m).aestronglyMeasurable).mul (hmeas n).aestronglyMeasurable) (ae_of_all _ hbd)
  rw [show (fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θ ^ 4) =
      fun ω ↦ polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ *
        polyEmulator N Kmax Λ (fun n ↦ A n ω) θ from funext fun ω ↦ by ring,
    sum4_polyEmulator_integral A hint_prod4 θ θ θ θ]
  have hsplit : ∀ i ∈ s, ∀ j ∈ s, ∀ m ∈ s, ∀ n ∈ s,
      (T i θ * T j θ * T m θ * T n θ) * ∫ ω, A i ω * A j ω * A m ω * A n ω ∂P =
        ((T i θ * T j θ * T m θ * T n θ) *
          ((if i = j then σA ^ 2 else 0) * (if m = n then σA ^ 2 else 0)) +
        (T i θ * T m θ * T j θ * T n θ) *
          ((if i = m then σA ^ 2 else 0) * (if j = n then σA ^ 2 else 0)) +
        (T i θ * T n θ * T j θ * T m θ) *
          ((if i = n then σA ^ 2 else 0) * (if j = m then σA ^ 2 else 0))) +
        (if i = j then if j = m then if m = n then κ * T i θ ^ 4 else 0 else 0 else 0) := by
    intro i _ j _ m _ n _; rw [integral_four_of_iIndepFun h_indep hmeas h1 h2 h4eq i j m n]
    have hdiag_term : T i θ * T j θ * T m θ * T n θ * (if i = j ∧ j = m ∧ m = n then κ else 0) =
        if i = j then if j = m then if m = n then κ * T i θ ^ 4 else 0 else 0 else 0 := by
      by_cases hij : i = j
      · by_cases hjm : j = m
        · by_cases hmn : m = n
          · subst hij hjm hmn; simp; ring
          · simp [hmn]
        · simp [hjm]
      · simp [hij]
    rw [← hdiag_term]; ring
  rw [Finset.sum_congr rfl (fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun n hn ↦ hsplit i hi j hj m hm n hn)]
  simp only [Finset.sum_add_distrib]
  have hdiag : (∑ i ∈ s, ∑ j ∈ s, ∑ m ∈ s, ∑ n ∈ s,
      if i = j then if j = m then if m = n then κ * T i θ ^ 4 else 0 else 0 else 0) =
      κ * ∑ i ∈ s, T i θ ^ 4 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (fun h ↦ absurd hi h),
      Finset.sum_eq_single i (fun m _ hmi ↦ by simp [Ne.symm hmi]) (fun h ↦ absurd hi h),
      Finset.sum_eq_single i (fun n _ hni ↦ by simp [Ne.symm hni]) (fun h ↦ absurd hi h)]; simp
  rw [sum4_three_pairings (N := N) (Kmax := Kmax) (Λ := Λ) (σA ^ 2) θ θ θ θ, hdiag]; ring

/-- Axis-ray evaluation of `∑_{|n| ≤ Kmax} 𝒯_n(θ)^4` along `θ = (θ₁, 0, …, 0)`. -/
theorem sum_mathcalT_pow_four_axis {N : ℕ} (hN : 1 ≤ N) (Kmax : ℕ) (Λ θ₁ : ℝ) :
    (∑ n ∈ polyMultiIndices N Kmax,
        mathcalT N Λ n (θ₁ • EuclideanSpace.single ⟨0, hN⟩ 1) ^ 4) =
      Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) *
        ∑ k ∈ Finset.range (Kmax + 1), (θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2 := by
  let i0 : Fin N := ⟨0, hN⟩; let θ : EuclideanSpace ℝ (Fin N) := θ₁ • EuclideanSpace.single i0 1
  have hsingle : ∀ k ∈ Finset.range (Kmax + 1),
      mathcalT N Λ (Pi.single (M := fun _ ↦ ℕ) i0 k) θ ^ 4 =
        Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) * ((θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2) := by
    intro k _
    rw [mathcalT_def, mul_pow, ← Real.exp_nat_mul,
      show ‖θ‖ ^ 2 = θ₁ ^ 2 by simp [θ, norm_smul, Real.norm_eq_abs, sq_abs],
      show ∏ i : Fin N, ((θ i / Λ) ^ (Pi.single (M := fun _ ↦ ℕ) i0 k i) /
          √((Nat.factorial (Pi.single (M := fun _ ↦ ℕ) i0 k i) : ℝ))) =
          (θ₁ / Λ) ^ k / √(k.factorial : ℝ) by
        rw [Finset.prod_eq_single i0]
        · simp [θ, Pi.single_eq_same]
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · intro hmem; exact absurd (Finset.mem_univ i0) hmem,
      div_pow, ← pow_mul, mul_comm k 4,
      show √(k.factorial : ℝ) ^ 4 = (k.factorial : ℝ) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]]
    congr 2; ring
  have hvan : ∀ n ∈ polyMultiIndices N Kmax,
      n ∉ (Finset.range (Kmax + 1)).image (Pi.single (M := fun _ ↦ ℕ) i0) →
        mathcalT N Λ n θ ^ 4 = 0 := by
    intro n hn hnot
    have hex : ∃ j : Fin N, j ≠ i0 ∧ n j ≠ 0 := by
      by_contra! hall
      refine hnot (Finset.mem_image.mpr ⟨n i0, Finset.mem_range.mpr ?_, funext fun j ↦ ?_⟩)
      · have := mem_polyMultiIndices.mp hn
        have := Finset.single_le_sum (f := n) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i0)
        omega
      · by_cases hj : j = i0
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj, hall j hj]
    obtain ⟨j, hj0, hnj⟩ := hex
    rw [mathcalT_def, Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [show θ j = 0 by simp [θ, hj0], zero_pow hnj]), mul_zero, zero_pow (by norm_num)]
  rw [← Finset.sum_subset (fun n hn ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
      rw [mem_polyMultiIndices]; simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hvan,
    Finset.sum_image (fun _ _ _ _ h ↦ Pi.single_injective (M := fun _ ↦ ℕ) i0 h),
    Finset.sum_congr rfl hsingle, ← Finset.mul_sum]

/-- Non-constancy of the fourth-moment axis limit whenever excess kurtosis `κ ≠ 0`. -/
lemma fourth_moment_limit_ne_at_zero_of_excess_kurtosis_ne_zero
    {Λ σA κ θ₁ : ℝ} (hΛ : Λ ≠ 0) (hκ : κ ≠ 0) (hθ₁ : θ₁ ≠ 0) :
    3 * σA ^ 4 + κ * Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) *
        (∑' k : ℕ, (θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2) ≠ 3 * σA ^ 4 + κ := by
  let x : ℝ := θ₁ ^ 2 / Λ ^ 2; have hx : 0 < x := div_pos (sq_pos_iff.mpr hθ₁) (sq_pos_iff.mpr hΛ)
  have hstrict : (∑' k : ℕ, (x ^ k / (k.factorial : ℝ)) ^ 2) < Real.exp (2 * x) := by
    let f : ℕ → ℝ := fun k ↦ x ^ k / (k.factorial : ℝ)
    have hf_sum : Summable f := (real_hasSum_exp_fourth x).summable
    have hprod_sum : Summable fun p : ℕ × ℕ ↦ f p.1 * f p.2 :=
      hf_sum.mul_of_nonneg hf_sum (fun _ ↦ by positivity) (fun _ ↦ by positivity)
    let g : ℕ × ℕ → ℝ := fun p ↦
      if p = (0, 1) then f 0 * f 1 else if p.1 = p.2 then f p.1 * f p.2 else 0
    have hle : ∀ p, g p ≤ f p.1 * f p.2 := fun ⟨a, b⟩ ↦ by
      by_cases h01 : (a, b) = (0, 1)
      · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; simp [g]
      · dsimp [g]; simp only [h01, ↓reduceIte]; split_ifs <;> [exact le_rfl; positivity]
    have hg_sum : Summable g :=
      hprod_sum.of_nonneg_of_le (fun ⟨a, b⟩ ↦ by dsimp [g]; split_ifs <;> positivity) hle
    have hdiag_sum : Summable fun p : ℕ × ℕ ↦ if p.1 = p.2 then f p.1 * f p.2 else 0 :=
      hprod_sum.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
        (fun _ ↦ by split_ifs <;> [exact le_rfl; positivity])
    have hg_eq : g = fun p ↦
        (if p = (0, 1) then f 0 * f 1 else 0) + (if p.1 = p.2 then f p.1 * f p.2 else 0) := by
      ext ⟨a, b⟩; dsimp [g]
      by_cases h01 : (a, b) = (0, 1)
      · rcases Prod.mk.inj h01 with ⟨rfl, rfl⟩; simp
      · simp [h01]
    have hdiag_eq : (∑' p : ℕ × ℕ, if p.1 = p.2 then f p.1 * f p.2 else 0) =
        ∑' k : ℕ, f k ^ 2 := by
      have hinj : Function.Injective (fun k : ℕ ↦ (k, k)) := fun _ _ h ↦ (Prod.mk.inj h).1
      simpa [sq] using (hinj.tsum_eq (f := fun p : ℕ × ℕ ↦ if p.1 = p.2 then f p.1 * f p.2 else 0)
        (by rintro ⟨a, b⟩ hs; by_contra hnot
            exact hs (by simp [show a ≠ b from fun h ↦ hnot ⟨a, by simp [h]⟩]))).symm
    have hprod_eq : (∑' p : ℕ × ℕ, f p.1 * f p.2) = Real.exp (2 * x) := by
      rw [← hf_sum.tsum_mul_tsum hf_sum hprod_sum, (real_hasSum_exp_fourth x).tsum_eq,
        ← Real.exp_add, two_mul]
    have hg_tsum := hg_sum.tsum_le_tsum hle hprod_sum
    rw [hg_eq, Summable.tsum_add (hasSum_ite_eq _ _).summable hdiag_sum, tsum_ite_eq, hdiag_eq,
      hprod_eq] at hg_tsum
    linarith [show 0 < f 0 * f 1 by simp [f, hx]]
  rw [show (∑' k : ℕ, (θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2) =
      ∑' k : ℕ, (x ^ k / (k.factorial : ℝ)) ^ 2 from tsum_congr fun k ↦ by
    dsimp [x]
    rw [show (θ₁ / Λ) ^ (4 * k) = ((θ₁ ^ 2 / Λ ^ 2) ^ k) ^ 2 by
      rw [← pow_mul, div_pow, div_pow, ← pow_mul, ← pow_mul, show k * 2 = 2 * k by ring,
        show 2 * (2 * k) = 4 * k by ring], div_pow]; ring]
  have hlt1 : Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) *
      (∑' k : ℕ, (x ^ k / (k.factorial : ℝ)) ^ 2) < 1 := by
    have hprod := mul_lt_mul_of_pos_left hstrict (Real.exp_pos (-2 * x))
    rw [← Real.exp_add, show -2 * x + 2 * x = 0 by ring, Real.exp_zero] at hprod
    rwa [show -2 * θ₁ ^ 2 / Λ ^ 2 = -2 * x by dsimp [x]; ring]
  intro heq; exact hlt1.ne (mul_left_cancel₀ hκ (by linarith))

/-- Canonical infinite-product probability measure for i.i.d. Rademacher coefficients
(`σ_A = 1`, `κ = -2`). -/
noncomputable def rademacherCoeffMeasure (N : ℕ) : Measure ((Fin N → ℕ) → ℝ) :=
  Measure.infinitePi (fun _ : Fin N → ℕ ↦ TauCeti.Probability.rademacherMeasure)

/-- Probability measure instance for `rademacherCoeffMeasure`. -/
instance instIsProbabilityMeasure_rademacherCoeffMeasure (N : ℕ) :
    IsProbabilityMeasure (rademacherCoeffMeasure N) := by
  rw [rademacherCoeffMeasure]; infer_instance

/-- Concrete non-Gaussian witness: for i.i.d. Rademacher coefficients (`σ_A = 1`, `κ = -2`),
the fourth moment at `θ = (θ₁, 0, …, 0)` breaks translation invariance in the `Kmax → ∞` limit. -/
theorem fourth_moment_rademacher_axis_ne_at_zero {N : ℕ} (hN : 1 ≤ N) (Kmax : ℕ)
    {Λ θ₁ : ℝ} (hΛ : Λ ≠ 0) (hθ₁ : θ₁ ≠ 0) :
    (∫ ω : (Fin N → ℕ) → ℝ,
        polyEmulator N Kmax Λ ω (θ₁ • EuclideanSpace.single ⟨0, hN⟩ 1) ^ 4
        ∂(rademacherCoeffMeasure N) =
      3 * truncatedCovKernel N Kmax Λ (θ₁ • EuclideanSpace.single ⟨0, hN⟩ 1)
        (θ₁ • EuclideanSpace.single ⟨0, hN⟩ 1) ^ 2 -
        2 * Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) *
          ∑ k ∈ Finset.range (Kmax + 1), (θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2) ∧
      (3 - 2 * Real.exp (-2 * θ₁ ^ 2 / Λ ^ 2) *
          (∑' k : ℕ, (θ₁ / Λ) ^ (4 * k) / (k.factorial : ℝ) ^ 2) ≠ 1) := by
  let θ : EuclideanSpace ℝ (Fin N) := θ₁ • EuclideanSpace.single ⟨0, hN⟩ (1 : ℝ)
  have hindep : iIndepFun (fun (n : Fin N → ℕ) (ω : (Fin N → ℕ) → ℝ) ↦ ω n)
      (rademacherCoeffMeasure N) :=
    iIndepFun_infinitePi (X := fun (_ : Fin N → ℕ) (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hmeas : ∀ n : Fin N → ℕ,
      AEMeasurable (fun ω : (Fin N → ℕ) → ℝ ↦ ω n) (rademacherCoeffMeasure N) :=
    fun n ↦ (measurable_pi_apply n).aemeasurable
  have hmap (n : Fin N → ℕ) :
      (rademacherCoeffMeasure N).map (fun ω ↦ ω n) = TauCeti.Probability.rademacherMeasure :=
    Measure.infinitePi_map_eval _ n
  have h4 (n : Fin N → ℕ) :
      Integrable (fun ω : (Fin N → ℕ) → ℝ ↦ ω n ^ 4) (rademacherCoeffMeasure N) := by
    rw [show (fun ω : (Fin N → ℕ) → ℝ ↦ ω n ^ 4) = (fun x : ℝ ↦ x ^ 4) ∘ (fun ω ↦ ω n) from rfl,
      ← integrable_map_measure (by fun_prop) (hmeas n), hmap n]
    exact TauCeti.Probability.integrable_pow_rademacherMeasure 4
  have h1 (n : Fin N → ℕ) : ∫ ω : (Fin N → ℕ) → ℝ, ω n ∂(rademacherCoeffMeasure N) = 0 := by
    rw [← integral_map (hmeas n) (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, hmap n]
    exact TauCeti.Probability.integral_id_rademacherMeasure
  have h2 (n : Fin N → ℕ) :
      ∫ ω : (Fin N → ℕ) → ℝ, ω n ^ 2 ∂(rademacherCoeffMeasure N) = 1 ^ 2 := by
    rw [← integral_map (hmeas n) (f := fun x : ℝ ↦ x ^ 2) (by fun_prop), hmap n,
      TauCeti.Probability.integral_pow_rademacherMeasure]; simp [(by decide : Even 2)]
  have h4eq (n : Fin N → ℕ) :
      ∫ ω : (Fin N → ℕ) → ℝ, ω n ^ 4 ∂(rademacherCoeffMeasure N) = 3 * 1 ^ 4 + (-2) := by
    rw [← integral_map (hmeas n) (f := fun x : ℝ ↦ x ^ 4) (by fun_prop), hmap n,
      TauCeti.Probability.integral_pow_rademacherMeasure]
    simp only [(by decide : Even 4), ↓reduceIte]; norm_num
  refine ⟨?_, ?_⟩
  · have hm := polyEmulator_fourth_moment_of_iIndepFun (N := N) (Kmax := Kmax) (Λ := Λ)
      hindep hmeas h4 h1 h2 h4eq θ
    rw [sum_mathcalT_pow_four_axis hN Kmax Λ θ₁] at hm; rw [hm]; ring
  · have hneq := fourth_moment_limit_ne_at_zero_of_excess_kurtosis_ne_zero
      (σA := 1) (κ := -2) hΛ (by norm_num) hθ₁
    norm_num at hneq; simpa [neg_mul, sub_eq_add_neg] using hneq

end NonGaussianBreaking

end FourthMoments

/-! ### 5. Analyticity and Positive Definiteness vs Non-PD for `α ≥ 2` -/

section AnalyticityAndPosDef

open scoped ContDiff

/-- Real analyticity of `θ ↦ gaussianKernel Λ θ θ'` on all of `EuclideanSpace ℝ (Fin N)`. -/
theorem gaussianKernel_analyticOn (N : ℕ) (Λ : ℝ) (θ' : EuclideanSpace ℝ (Fin N)) :
    AnalyticOn ℝ (fun θ : EuclideanSpace ℝ (Fin N) ↦ gaussianKernel Λ θ θ') Set.univ := by
  simp_rw [gaussianKernel_def]
  exact ((((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const
    (2 * Λ ^ 2)).analyticOnNhd).rexp).analyticOn)

/-- Positive semidefiniteness of `gaussianKernel Λ` on `EuclideanSpace ℝ (Fin N)` for any `Λ`. -/
theorem gaussianKernel_posSemidef (N : ℕ) (Λ : ℝ) :
    Matrix.PosSemidef (gaussianKernel Λ (N := N)) := by
  let c : ℝ := if Λ = 0 then 0 else (2 * Λ ^ 2)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; split_ifs <;> positivity
  have hpsdC := TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin N)) hc
  have hlift : (fun a b : EuclideanSpace ℝ (Fin N) ↦ (gaussianKernel Λ a b : ℂ)) =
      fun a b ↦ Complex.exp (-(c * ‖a - b‖ ^ 2 : ℝ)) := by
    ext a b; rw [gaussianKernel_def, Complex.ofReal_exp]; congr 1; push_cast
    by_cases hΛ : Λ = 0
    · subst hΛ; simp [c]
    · simp only [c, hΛ, ↓reduceIte]; push_cast; field_simp [hΛ]
  exact Matrix.posSemidef_ofReal_iff.mp (hlift ▸ hpsdC)

private lemma isOpenPosMeasure_stdGaussian_euclidean (N : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin N))).IsOpenPosMeasure := by
  rw [← map_pi_eq_stdGaussian]; refine ⟨fun U hU_open hU_ne ↦ ?_⟩
  rw [Measure.map_apply (by fun_prop) hU_open.measurableSet]
  obtain ⟨θ₀, hθ₀⟩ := hU_ne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp
    (hU_open.preimage (PiLp.continuous_toLp 2 (fun _ : Fin N ↦ ℝ))) θ₀.ofLp (by simpa using hθ₀)
  have hbox_pos : 0 < Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)
      (Set.univ.pi fun i ↦ Metric.ball (θ₀.ofLp i) ε) := by
    rw [Measure.pi_pi, pos_iff_ne_zero, Finset.prod_ne_zero_iff]; intro i _
    rw [← pos_iff_ne_zero, gaussianReal_apply _ one_ne_zero, setLIntegral_pos_iff (by fun_prop),
      support_gaussianPDF one_ne_zero, Set.univ_inter]
    exact Metric.isOpen_ball.measure_pos _ ⟨θ₀.ofLp i, Metric.mem_ball_self hε⟩
  exact (hbox_pos.trans_le (measure_mono fun x hx ↦ hball (Metric.mem_ball.mpr (by
    rw [dist_pi_lt_iff hε]; intro i; exact Metric.mem_ball.mp (hx i (Set.mem_univ i)))))).ne'

/-- Strict positive definiteness of `gaussianKernel Λ` on `EuclideanSpace ℝ (Fin N)` for
`Λ ≠ 0`. -/
theorem gaussianKernel_isStrictlyPosDef (N : ℕ) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    Matrix.IsStrictlyPosDef (gaussianKernel Λ (N := N)) := by
  have hopen := isOpenPosMeasure_stdGaussian_euclidean N
  have hscaled := (TauCeti.isStrictlyPositiveDefiniteSub_charFun
    (stdGaussian (EuclideanSpace ℝ (Fin N)))).comp_smul_of_ne_zero
    (inv_ne_zero (abs_ne_zero.mpr hΛ))
  have heq : (fun v : EuclideanSpace ℝ (Fin N) ↦
      MeasureTheory.charFun (stdGaussian (EuclideanSpace ℝ (Fin N))) (|Λ|⁻¹ • v)) =
      fun v ↦ Complex.exp (-((2 * Λ ^ 2)⁻¹ * ‖v‖ ^ 2 : ℝ)) := by
    ext v; rw [← (by rw [show 2 * (2 * Λ ^ 2)⁻¹ = (|Λ|⁻¹) ^ 2 by
        rw [inv_pow, sq_abs]; field_simp [hΛ], Real.sqrt_sq (by positivity)] :
      Real.sqrt (2 * (2 * Λ ^ 2)⁻¹) = |Λ|⁻¹), TauCeti.charFun_stdGaussian_sqrt_smul (by positivity)]
  rw [heq, TauCeti.isStrictlyPositiveDefiniteSub_iff] at hscaled
  have hlift : (fun a b : EuclideanSpace ℝ (Fin N) ↦ (gaussianKernel Λ a b : ℂ)) =
      fun a b ↦ Complex.exp (-((2 * Λ ^ 2)⁻¹ * ‖a - b‖ ^ 2 : ℝ)) := by
    ext a b; rw [gaussianKernel_def, Complex.ofReal_exp]; congr 1; push_cast; field_simp [hΛ]
  exact Matrix.isStrictlyPosDef_ofReal_iff.mp (hlift ▸ hscaled)

/-- Literal power-exponential kernel from `eq:GPform`: `exp((-‖θ₁ - θ₂‖² / (2Λ²))^α)`. -/
noncomputable def gpPowerKernelLiteral {N : ℕ} (α : ℕ) (Λ : ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp ((-‖θ₁ - θ₂‖ ^ 2 / (2 * Λ ^ 2)) ^ α)

/-- Definitional unfolding of `gpPowerKernelLiteral`. -/
theorem gpPowerKernelLiteral_def {N : ℕ} (α : ℕ) (Λ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) :
    gpPowerKernelLiteral α Λ θ₁ θ₂ = Real.exp ((-‖θ₁ - θ₂‖ ^ 2 / (2 * Λ ^ 2)) ^ α) := rfl

/-- Sign-intended power-exponential GP kernel `exp(-(‖θ₁ - θ₂‖² / (2Λ²))^α)`. -/
noncomputable def gpPowerKernel {N : ℕ} (α : ℕ) (Λ : ℝ)
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) : ℝ :=
  Real.exp (-(‖θ₁ - θ₂‖ ^ 2 / (2 * Λ ^ 2)) ^ α)

/-- Definitional unfolding of `gpPowerKernel`. -/
theorem gpPowerKernel_def {N : ℕ} (α : ℕ) (Λ : ℝ) (θ₁ θ₂ : EuclideanSpace ℝ (Fin N)) :
    gpPowerKernel α Λ θ₁ θ₂ = Real.exp (-(‖θ₁ - θ₂‖ ^ 2 / (2 * Λ ^ 2)) ^ α) := rfl

/-- Real analyticity of `θ ↦ gpPowerKernelLiteral α Λ θ θ'` on all of `EuclideanSpace ℝ (Fin N)`.
-/
theorem gpPowerKernelLiteral_analyticOn (N α : ℕ) (Λ : ℝ) (θ' : EuclideanSpace ℝ (Fin N)) :
    AnalyticOn ℝ (fun θ : EuclideanSpace ℝ (Fin N) ↦ gpPowerKernelLiteral α Λ θ θ') Set.univ :=
  ((((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).neg.div_const _).pow
    α).analyticOnNhd.rexp).analyticOn)

/-- Real analyticity of `θ ↦ gpPowerKernel α Λ θ θ'` on all of `EuclideanSpace ℝ (Fin N)`. -/
theorem gpPowerKernel_analyticOn (N α : ℕ) (Λ : ℝ) (θ' : EuclideanSpace ℝ (Fin N)) :
    AnalyticOn ℝ (fun θ : EuclideanSpace ℝ (Fin N) ↦ gpPowerKernel α Λ θ θ') Set.univ :=
  (((((((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).div_const _).pow
    α).neg).analyticOnNhd.rexp).analyticOn)

private lemma exp_neg_le_quadratic_bound {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let F : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hF_diff : ∀ t : ℝ, HasDerivAt F (Real.exp (-t) - (1 - t)) t := fun t ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t + t ^ 2 / 2) (-1 + t) t :=
      (((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)).fun_add
        ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) t :=
      ((hasDerivAt_id t).fun_neg.exp).congr_deriv (by simp)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hmono : Monotone F := monotone_of_deriv_nonneg (fun t ↦ (hF_diff t).differentiableAt)
    fun t ↦ by
      rw [(hF_diff t).deriv]
      linarith [Real.add_one_le_exp (-t)]
  have h0 : 0 ≤ F x := by simpa [F] using hmono hx
  dsimp [F] at h0; linarith

/-- Failure of positive semidefiniteness for `gpPowerKernel α Λ` for every integer `α ≥ 2`. -/
theorem not_posSemidef_gpPowerKernel_of_two_le {N α : ℕ} (hN : 1 ≤ N) (hα : 2 ≤ α)
    {Λ : ℝ} (hΛ : Λ ≠ 0) : ¬ Matrix.PosSemidef (gpPowerKernel α Λ (N := N)) := by
  intro hpsd; let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
  let h : ℝ := Λ / √8
  let v : Fin 3 → EuclideanSpace ℝ (Fin N) :=
    fun i ↦ match i with | 0 => -(h • e0) | 1 => 0 | 2 => h • e0
  let c : Fin 3 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => -2 | 2 => 1
  have hnonneg : 0 ≤ dotProduct c (Matrix.mulVec (Matrix.of (fun i j : Fin 3 ↦
      gpPowerKernel α Λ (v i) (v j))) c) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd.submatrix v)).2 c
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have hn_h : ‖h • e0‖ ^ 2 = Λ ^ 2 / 8 := by
    rw [norm_smul, Real.norm_eq_abs, he0, mul_one, sq_abs]
    dsimp [h]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hα0 : α ≠ 0 := by omega
  have kdiag (i : Fin 3) : gpPowerKernel α Λ (v i) (v i) = 1 := by
    simp [gpPowerKernel_def, zero_pow hα0]
  have kadj1 : gpPowerKernel α Λ (v 0) (v 1) = Real.exp (-((1 / 16 : ℝ) ^ α)) := by
    rw [gpPowerKernel_def, show ‖v 0 - v 1‖ ^ 2 = Λ ^ 2 / 8 by simpa [v] using hn_h]
    congr 2; field_simp [hΛ]; norm_num
  have kadj2 : gpPowerKernel α Λ (v 1) (v 2) = Real.exp (-((1 / 16 : ℝ) ^ α)) := by
    rw [gpPowerKernel_def, show ‖v 1 - v 2‖ ^ 2 = Λ ^ 2 / 8 by simpa [v] using hn_h]
    congr 2; field_simp [hΛ]; norm_num
  have k02 : gpPowerKernel α Λ (v 0) (v 2) = Real.exp (-((1 / 4 : ℝ) ^ α)) := by
    rw [gpPowerKernel_def, show ‖v 0 - v 2‖ ^ 2 = Λ ^ 2 / 2 by
      rw [show v 0 - v 2 = -((2 * h) • e0) by simp [v, two_mul, add_smul]; abel, norm_neg,
        norm_smul, Real.norm_eq_abs, he0, mul_one, sq_abs]
      dsimp [h]; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring]
    congr 2; field_simp [hΛ]; norm_num
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_three, c, kdiag, kadj1,
    kadj2, k02,
    show gpPowerKernel α Λ (v 1) (v 0) = Real.exp (-((1 / 16 : ℝ) ^ α)) from by
      simpa [gpPowerKernel_def, norm_sub_rev] using kadj1,
    show gpPowerKernel α Λ (v 2) (v 1) = Real.exp (-((1 / 16 : ℝ) ^ α)) from by
      simpa [gpPowerKernel_def, norm_sub_rev] using kadj2,
    show gpPowerKernel α Λ (v 2) (v 0) = Real.exp (-((1 / 4 : ℝ) ^ α)) from by
      simpa [gpPowerKernel_def, norm_sub_rev] using k02] at hnonneg
  have hlb := Real.add_one_le_exp (-((1 / 16 : ℝ) ^ α))
  have hub := exp_neg_le_quadratic_bound (by positivity : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ α)
  have hsq : ((1 / 4 : ℝ) ^ α) ^ 2 = (1 / 16 : ℝ) ^ α := by
    rw [← pow_mul, mul_comm α 2, pow_mul]; norm_num
  rw [hsq] at hub
  have hpow : (1 / 4 : ℝ) ^ α ≤ 1 / 16 := by
    calc (1 / 4 : ℝ) ^ α ≤ (1 / 4 : ℝ) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hα
      _ = 1 / 16 := by norm_num
  have hpos4 : (0 : ℝ) < (1 / 4 : ℝ) ^ α := by positivity
  have h916 : 9 * ((1 / 4 : ℝ) ^ α) ^ 2 < 2 * (1 / 4 : ℝ) ^ α := by nlinarith
  have hsq2 : 9 * (1 / 16 : ℝ) ^ α < 2 * (1 / 4 : ℝ) ^ α := by rw [← hsq]; exact h916
  linarith

/-- Failure of positive semidefiniteness for `gpPowerKernelLiteral α Λ` for every integer `α ≥ 2`.
-/
theorem not_posSemidef_gpPowerKernelLiteral_of_two_le {N α : ℕ} (hN : 1 ≤ N) (hα : 2 ≤ α)
    {Λ : ℝ} (hΛ : Λ ≠ 0) : ¬ Matrix.PosSemidef (gpPowerKernelLiteral α Λ (N := N)) := by
  rcases Nat.even_or_odd α with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · intro hpsd; let e0 : EuclideanSpace ℝ (Fin N) := EuclideanSpace.single ⟨0, hN⟩ 1
    let v : Fin 2 → EuclideanSpace ℝ (Fin N) := fun i ↦ match i with | 0 => 0 | 1 => Λ • e0
    let c : Fin 2 → ℝ := fun i ↦ match i with | 0 => 1 | 1 => -1
    have hnonneg : 0 ≤ dotProduct c (Matrix.mulVec (Matrix.of (fun i j : Fin 2 ↦
        gpPowerKernelLiteral (k + k) Λ (v i) (v j))) c) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd.submatrix v)).2 c
    have hv01 : ‖v 0 - v 1‖ ^ 2 = Λ ^ 2 := by
      simp [v, e0, norm_smul, Real.norm_eq_abs, sq_abs]
    have hkk : (-1 / 2 : ℝ) ^ (k + k) = (1 / 4 : ℝ) ^ k := by
      rw [← two_mul, pow_mul]; norm_num
    have h01 : gpPowerKernelLiteral (k + k) Λ (v 0) (v 1) = Real.exp ((1 / 4 : ℝ) ^ k) := by
      rw [gpPowerKernelLiteral_def, hv01,
        show -Λ ^ 2 / (2 * Λ ^ 2) = -1 / 2 by field_simp [hΛ], hkk]
    have h10 : gpPowerKernelLiteral (k + k) Λ (v 1) (v 0) = Real.exp ((1 / 4 : ℝ) ^ k) := by
      simpa [gpPowerKernelLiteral_def, norm_sub_rev] using h01
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two, c, h01, h10,
      show ∀ i : Fin 2, gpPowerKernelLiteral (k + k) Λ (v i) (v i) = 1 from fun i ↦ by
        simp [gpPowerKernelLiteral_def, zero_pow (by omega : k + k ≠ 0)]] at hnonneg
    linarith [Real.one_lt_exp_iff.mpr (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ k)]
  · have hodd : gpPowerKernelLiteral (2 * k + 1) Λ (N := N) =
        gpPowerKernel (2 * k + 1) Λ (N := N) := by
      ext a b
      rw [gpPowerKernelLiteral_def, gpPowerKernel_def, neg_div, Odd.neg_pow ⟨k, rfl⟩]
    rw [hodd]; exact not_posSemidef_gpPowerKernel_of_two_le hN hα hΛ

/-- Failure of positive semidefiniteness for `gpPowerKernelLiteral 2 Λ` (`eq:GPform` at `α = 2`). -/
theorem not_posSemidef_gpPowerKernelLiteral_two {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ Matrix.PosSemidef (gpPowerKernelLiteral 2 Λ (N := N)) :=
  not_posSemidef_gpPowerKernelLiteral_of_two_le hN le_rfl hΛ

/-- Failure of positive semidefiniteness for the sign-intended `gpPowerKernel 2 Λ` (`α = 2`). -/
theorem not_posSemidef_gpPowerKernel_two {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ Matrix.PosSemidef (gpPowerKernel 2 Λ (N := N)) :=
  not_posSemidef_gpPowerKernel_of_two_le hN le_rfl hΛ

end AnalyticityAndPosDef

end Papers.arxiv_2610_29685
