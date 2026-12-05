module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedang M. Deshpande, Raktim Bhattacharya,
   "On Improved Statistical Accuracy of Low-Order Polynomial Chaos Approximations",
   arXiv:2606.07912 (v1), https://arxiv.org/abs/2606.07912. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.TensorLegendre
public import Papers.arxiv_2606_07912.Basic
public import Papers.arxiv_2606_07912.ConstrainedL2
public import Papers.arxiv_2606_07912.ConstrainedLittleL2

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Canonical Uniform Legendre Spaces, Analytical Octic Benchmarks, and Joint Non-Vacuity

Instantiates the canonical univariate and `d`-variate uniform probability spaces
`TauCeti.Probability.uniformMeasure (-1) 1` and `uniformCubeMeasure d` with the `PaperLib`
orthonormal Legendre polynomial families `Polynomial.probLegendreFun (-1) 1` (`probLegendreBasis`)
and `Polynomial.tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1)` (`tensorLegendrePCEBasis`), proves
the analytical octic polynomial moment-error comparisons across standard Galerkin projection,
stochastic collocation (SC), unconstrained least squares (LS), and moment-constrained PCE, and
establishes simultaneous intended-domain non-vacuity of all standing hypotheses for both
continuous `L²` and proportional-design `l₂` collocation.

## Main declarations

* `probLegendreBasis`, `probLegendreBasis_zero`, `memLp_probLegendreFun_neg_one_one`,
  `memLp_probLegendreBasis`, `orth_probLegendreBasis`, `basisGramDiag_probLegendreBasis`,
  `basisGramDiag_probLegendreBasis_pos`, `reducedGramMatrix_probLegendreBasis`,
  `reducedGramSqrt_probLegendreBasis`, `reducedGramInvSqrt_probLegendreBasis`,
  `integral_pow_uniformMeasure_neg_one_one`,
  `probLegendreFun_neg_one_one_one`..`probLegendreFun_neg_one_one_four`:
  truncated orthonormal univariate Legendre basis view and moment/evaluation identities on
  `uniformMeasure (-1) 1`.
* `pceBasisCount`, `pceBasisCount_pos`, `uniformCubeMeasure`,
  `isProbabilityMeasure_uniformCubeMeasure`, `tensorLegendreMultiIndex`,
  `tensorLegendreMultiIndex_zero`, `tensorLegendreMultiIndex_injective`,
  `tensorLegendreMultiIndex_degree_le`, `tensorLegendrePCEBasis`, `tensorLegendrePCEBasis_zero`,
  `memLp_tensorLegendrePCEBasis`, `orth_tensorLegendrePCEBasis`,
  `basisGramDiag_tensorLegendrePCEBasis`, `basisGramDiag_tensorLegendrePCEBasis_pos`,
  `reducedGramMatrix_tensorLegendrePCEBasis`, `reducedGramSqrt_tensorLegendrePCEBasis`,
  `reducedGramInvSqrt_tensorLegendrePCEBasis`, `tensorLegendrePCEBasis_two_two_orth`:
  `d`-variate total-degree-`κ` tensor-product orthonormal Legendre PCE basis on `[-1, 1]^d` and
  concrete bivariate (`d = 2, κ = 2`, `pceBasisCount 2 2 = 6`) instantiation.
* `octicBenchmarkTarget`, `octicBenchmark_galerkin_vs_constrained`,
  `octicBenchmark_constrainedL2Coeff_exact`, `octicBenchmark_sc_ls_firstMoment_errors`:
  analytical octic benchmark `f(x) = ![x ^ 8]` (`256 / 18513` Galerkin second-moment deficit,
  `2 / 9` 3-node SC first-moment error, `279536 / 3515625` 6-node LS first-moment error, vs.
  zero first- and second-moment error for moment-constrained PCE).
* `procrustesSuboptTarget`, `procrustesSuboptCholesky`, `intendedDomain_joint_nonvacuity`,
  `proportionalDesignGrid`, `proportionalDesignGrid_joint_nonvacuity`:
  simultaneous `n = 2, N = 2` joint satisfiability for both continuous `L²` and
  proportional-design `l₂` collocation (`N_p = 4`,
  `empiricalE2 = (28 / 5) • reducedGramMatrix`).

## Source correspondence

Corresponds to `acc2026_v2.tex` (`arXiv:2606.07912v1`) under
standard Lean axioms:
* Section 1, Figure 1 (`\figlabel{pcErrors}`, lines 41–62) & Section 3, Figure 3
  (`\figlabel{conSC}`, lines 492–494): `octicBenchmark_sc_ls_firstMoment_errors`.
* Section 2 (`\label{sec:conL2}`, lines 90–108): `pceBasisCount`, `uniformCubeMeasure`,
  `tensorLegendreMultiIndex`, `tensorLegendrePCEBasis`, `orth_tensorLegendrePCEBasis`,
  `tensorLegendrePCEBasis_two_two_orth`.
* Section 2 (`\label{sec:conL2}`, lines 317–322): `octicBenchmark_galerkin_vs_constrained`,
  `octicBenchmark_constrainedL2Coeff_exact`.
* Section 2, Theorem 2 (`\label{thm:bestL2}`, lines 236–274): `intendedDomain_joint_nonvacuity`.
* Section 3, Theorem 3 (`\label{thm:bestl2}`, lines 402–452):
  `proportionalDesignGrid_joint_nonvacuity`.
-/

public section

namespace Papers.arxiv_2606_07912

open Finset MeasureTheory PaperLib ProbabilityTheory TauCeti.Probability
open scoped Matrix

local instance instIsProbabilityMeasureUniformNegOneOne :
    IsProbabilityMeasure (uniformMeasure (-1) 1) :=
  isProbabilityMeasure_uniformMeasure (by norm_num)

/-! ### 1. Canonical Uniform Probability Space on `[-1, 1]` and Orthonormal Legendre Basis -/

section LegendreSpace

/-- Every continuous real function on `ℝ` is square-integrable under `uniformMeasure (-1) 1`. -/
theorem memLp_uniformMeasure_neg_one_one_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    MemLp g 2 (uniformMeasure (-1) 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    (ae_mem_Ioc_uniformMeasure.mono fun x hx ↦ hC x (Set.Ioc_subset_Icc_self hx))

/-- Every continuous real function on `ℝ` is integrable under `uniformMeasure (-1) 1`. -/
theorem integrable_uniformMeasure_neg_one_one_of_continuous {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable g (uniformMeasure (-1) 1) :=
  (memLp_uniformMeasure_neg_one_one_of_continuous hg).integrable one_le_two

/-- Truncated degree-at-most-`N` orthonormal univariate Legendre polynomial basis on
`([-1, 1], uniformMeasure (-1) 1)`, given by `Polynomial.probLegendreFun (-1) 1`. -/
noncomputable def probLegendreBasis (N : ℕ) (i : Fin (N + 1)) (x : ℝ) : ℝ :=
  Polynomial.probLegendreFun (-1) 1 i.1 x

/-- Definitional formula for `probLegendreBasis`. -/
theorem probLegendreBasis_def (N : ℕ) :
    probLegendreBasis N = fun (i : Fin (N + 1)) (x : ℝ) ↦
      Polynomial.probLegendreFun (-1) 1 i.1 x := by rfl

@[simp, grind =]
theorem probLegendreBasis_apply (N : ℕ) (i : Fin (N + 1)) (x : ℝ) :
    probLegendreBasis N i x = Polynomial.probLegendreFun (-1) 1 i.1 x := by rfl

/-- Zero-order normalization `probLegendreBasis N 0 x = 1`. -/
@[grind =]
theorem probLegendreBasis_zero (N : ℕ) (x : ℝ) : probLegendreBasis N 0 x = 1 := by
  simp [probLegendreBasis_apply]

/-- Square-integrability of `Polynomial.probLegendreFun (-1) 1 m` on `uniformMeasure (-1) 1`. -/
theorem memLp_probLegendreFun_neg_one_one (m : ℕ) :
    MemLp (Polynomial.probLegendreFun (-1) 1 m) 2 (uniformMeasure (-1) 1) := by
  rw [memLp_two_iff_integrable_sq
    (Polynomial.continuous_probLegendreFun (-1) 1 m).aestronglyMeasurable]
  simpa only [sq] using Polynomial.integrable_probLegendreFun_mul_uniformMeasure (-1) 1 m m

/-- Square-integrability of `probLegendreBasis N` on `uniformMeasure (-1) 1`. -/
theorem memLp_probLegendreBasis (N : ℕ) (i : Fin (N + 1)) :
    MemLp (probLegendreBasis N i) 2 (uniformMeasure (-1) 1) :=
  memLp_probLegendreFun_neg_one_one i.1

/-- Pairwise orthogonality of `probLegendreBasis N` on `uniformMeasure (-1) 1`. -/
theorem orth_probLegendreBasis (N : ℕ) (i j : Fin (N + 1)) (hij : i ≠ j) :
    ∫ x, probLegendreBasis N i x * probLegendreBasis N j x ∂uniformMeasure (-1) 1 = 0 := by
  simp_rw [probLegendreBasis_apply]
  rw [Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h) hij

/-- Unit second moments of `probLegendreBasis N` under `uniformMeasure (-1) 1`. -/
@[simp]
theorem basisGramDiag_probLegendreBasis (N : ℕ) (i : Fin (N + 1)) :
    basisGramDiag (uniformMeasure (-1) 1) (probLegendreBasis N) i = 1 := by
  rw [basisGramDiag_def]
  simp_rw [sq, probLegendreBasis_apply]
  rw [Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
  simp

/-- Strictly positive non-constant Gram diagonal entries for `probLegendreBasis N`. -/
theorem basisGramDiag_probLegendreBasis_pos (N : ℕ) (i : Fin N) :
    0 < basisGramDiag (uniformMeasure (-1) 1) (probLegendreBasis N) i.succ := by
  rw [basisGramDiag_probLegendreBasis]; exact zero_lt_one

@[simp]
theorem reducedGramMatrix_probLegendreBasis (N : ℕ) :
    reducedGramMatrix (uniformMeasure (-1) 1) (probLegendreBasis N) = 1 := by
  ext i j; simp [reducedGramMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem reducedGramSqrt_probLegendreBasis (N : ℕ) :
    reducedGramSqrt (uniformMeasure (-1) 1) (probLegendreBasis N) = 1 := by
  ext i j; simp [reducedGramSqrt_def, Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem reducedGramInvSqrt_probLegendreBasis (N : ℕ) :
    reducedGramInvSqrt (uniformMeasure (-1) 1) (probLegendreBasis N) = 1 := by
  ext i j; simp [reducedGramInvSqrt_def, Matrix.diagonal_apply, Matrix.one_apply]

/-- Exact monomial moment formula on `([-1, 1], uniformMeasure (-1) 1)`. -/
theorem integral_pow_uniformMeasure_neg_one_one (m : ℕ) :
    ∫ x, x ^ m ∂uniformMeasure (-1) 1 =
      ((1 : ℝ) ^ (m + 1) - (-1 : ℝ) ^ (m + 1)) / (2 * ((m : ℝ) + 1)) := by
  have h2 : ((1 : ℝ) - -1)⁻¹ = 1 / 2 := by norm_num
  rw [integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1), smul_eq_mul, h2, integral_pow]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- Explicit degree-1 formula for `Polynomial.probLegendreFun (-1) 1 1`. -/
theorem probLegendreFun_neg_one_one_one (x : ℝ) :
    Polynomial.probLegendreFun (-1) 1 1 x = Real.sqrt 3 * x := by
  rw [Polynomial.probLegendreFun_one]; norm_num

/-- Explicit degree-2 formula for `Polynomial.probLegendreFun (-1) 1 2`. -/
theorem probLegendreFun_neg_one_one_two (x : ℝ) :
    Polynomial.probLegendreFun (-1) 1 2 x = (Real.sqrt 5 / 2) * (3 * x ^ 2 - 1) := by
  rw [Polynomial.probLegendreFun_two]; norm_num; ring

/-- Explicit degree-3 formula for `Polynomial.probLegendreFun (-1) 1 3`. -/
theorem probLegendreFun_neg_one_one_three (x : ℝ) :
    Polynomial.probLegendreFun (-1) 1 3 x = (Real.sqrt 7 / 2) * (5 * x ^ 3 - 3 * x) := by
  rw [Polynomial.probLegendreFun_symm_eq 1 3 x, div_one, Polynomial.legendre_three]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_div₀, map_ofNat]
  norm_num; ring

/-- Explicit degree-4 formula for `Polynomial.probLegendreFun (-1) 1 4`. -/
theorem probLegendreFun_neg_one_one_four (x : ℝ) :
    Polynomial.probLegendreFun (-1) 1 4 x = (3 / 8) * (35 * x ^ 4 - 30 * x ^ 2 + 3) := by
  have h9 : Real.sqrt 9 = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [Polynomial.probLegendreFun_symm_eq 1 4 x, div_one,
    show (4 : ℕ) = 2 + 2 from rfl, Polynomial.aeval_legendre_add_two_div 2 x,
    show (2 : ℕ) + 1 = 3 from rfl, Polynomial.legendre_three, Polynomial.legendre_two]
  simp only [map_sub, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
    map_div₀, map_ofNat, map_one]
  norm_num [h9]; ring

/-- Degree-1 evaluation `probLegendreBasis 1 1 x = √3 * x`. -/
theorem probLegendreBasis_one_one (x : ℝ) :
    probLegendreBasis 1 1 x = Real.sqrt 3 * x := by
  rw [probLegendreBasis_apply]; exact probLegendreFun_neg_one_one_one x

/-- Degree-1 evaluation `probLegendreBasis 2 1 x = √3 * x`. -/
theorem probLegendreBasis_two_one (x : ℝ) :
    probLegendreBasis 2 1 x = Real.sqrt 3 * x := by
  rw [probLegendreBasis_apply]; exact probLegendreFun_neg_one_one_one x

/-- Degree-2 evaluation `probLegendreBasis 2 2 x = (√5 / 2) * (3 * x ^ 2 - 1)`. -/
theorem probLegendreBasis_two_two (x : ℝ) :
    probLegendreBasis 2 2 x = (Real.sqrt 5 / 2) * (3 * x ^ 2 - 1) := by
  rw [probLegendreBasis_apply]; exact probLegendreFun_neg_one_one_two x

/-- Continuity of finite linear combinations of `Polynomial.probLegendreFun (-1) 1`. -/
theorem continuous_sum_probLegendreFun {M : ℕ} (c : Fin M → ℝ) :
    Continuous (fun x ↦ ∑ m : Fin M, c m * Polynomial.probLegendreFun (-1) 1 m.1 x) :=
  continuous_finsetSum Finset.univ fun m _ ↦
    continuous_const.mul (Polynomial.continuous_probLegendreFun (-1) 1 m.1)

/-- Square-integrability of finite linear combinations of `Polynomial.probLegendreFun (-1) 1`. -/
theorem memLp_sum_probLegendreFun {M : ℕ} (c : Fin M → ℝ) :
    MemLp (fun x ↦ ∑ m : Fin M, c m * Polynomial.probLegendreFun (-1) 1 m.1 x)
      2 (uniformMeasure (-1) 1) :=
  memLp_uniformMeasure_neg_one_one_of_continuous (continuous_sum_probLegendreFun c)

/-- Expectation of a finite Legendre expansion equals its zeroth coefficient `c 0`. -/
theorem integral_sum_probLegendreFun {M : ℕ} (c : Fin (M + 1) → ℝ) :
    ∫ x, (∑ m : Fin (M + 1), c m * Polynomial.probLegendreFun (-1) 1 m.1 x)
      ∂uniformMeasure (-1) 1 = c 0 := by
  have hint (m : Fin (M + 1)) :
      Integrable (fun x ↦ c m * Polynomial.probLegendreFun (-1) 1 m.1 x)
        (uniformMeasure (-1) 1) :=
    (Polynomial.integrable_probLegendreFun_uniformMeasure (-1) 1 m.1).const_mul (c m)
  rw [integral_finsetSum Finset.univ fun m _ ↦ hint m, Finset.sum_eq_single 0]
  · rw [integral_const_mul,
      Polynomial.integral_probLegendreFun_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
    simp
  · intro m _ hm0
    have hm0' : m.1 ≠ 0 := fun h ↦ hm0 (Fin.ext h)
    rw [integral_const_mul,
      Polynomial.integral_probLegendreFun_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
    simp [hm0']
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Parseval inner product for finite Legendre expansions under `uniformMeasure (-1) 1`. -/
theorem integral_sum_probLegendreFun_mul {M : ℕ} (c d : Fin M → ℝ) :
    ∫ x, (∑ m : Fin M, c m * Polynomial.probLegendreFun (-1) 1 m.1 x) *
      (∑ l : Fin M, d l * Polynomial.probLegendreFun (-1) 1 l.1 x)
      ∂uniformMeasure (-1) 1 = ∑ m : Fin M, c m * d m := by
  have hint (m l : Fin M) :
      Integrable
        (fun x ↦ (c m * d l) *
          (Polynomial.probLegendreFun (-1) 1 m.1 x *
            Polynomial.probLegendreFun (-1) 1 l.1 x))
        (uniformMeasure (-1) 1) :=
    (Polynomial.integrable_probLegendreFun_mul_uniformMeasure (-1) 1 m.1 l.1).const_mul
      (c m * d l)
  have hrew :
      (fun x ↦ (∑ m : Fin M, c m * Polynomial.probLegendreFun (-1) 1 m.1 x) *
        (∑ l : Fin M, d l * Polynomial.probLegendreFun (-1) 1 l.1 x)) =
      fun x ↦ ∑ m : Fin M, ∑ l : Fin M,
        (c m * d l) *
          (Polynomial.probLegendreFun (-1) 1 m.1 x *
            Polynomial.probLegendreFun (-1) 1 l.1 x) := by
    ext x; rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hrew, integral_finsetSum Finset.univ fun m _ ↦
    integrable_finsetSum Finset.univ fun l _ ↦ hint m l]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun l _ ↦ hint m l, Finset.sum_eq_single m]
  · rw [integral_const_mul,
      Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
    simp
  · intro l _ hlm
    have hlm' : m.1 ≠ l.1 := fun h ↦ hlm (Fin.ext h.symm)
    rw [integral_const_mul,
      Polynomial.integral_probLegendreFun_mul_uniformMeasure (by norm_num : (-1 : ℝ) < 1)]
    simp [hlm']
  · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem

/-- Parseval `L²` norm-squared identity for finite Legendre expansions. -/
theorem integral_sum_probLegendreFun_sq {M : ℕ} (c : Fin M → ℝ) :
    ∫ x, (∑ m : Fin M, c m * Polynomial.probLegendreFun (-1) 1 m.1 x) ^ 2
      ∂uniformMeasure (-1) 1 = ∑ m : Fin M, c m ^ 2 := by
  simp_rw [sq]; exact integral_sum_probLegendreFun_mul c c

end LegendreSpace

/-! ### 2. Multivariate Tensor-Product Legendre PCE Basis on `[-1, 1]^d` -/

section MultivariateTensorLegendre

/-- Total-degree-at-most-`κ` polynomial chaos basis count
`pceBasisCount d κ = (d + κ).choose κ = (d + κ)! / (d! * κ!)`. -/
def pceBasisCount (d κ : ℕ) : ℕ :=
  Nat.choose (d + κ) κ

/-- Definitional formula for `pceBasisCount`. -/
theorem pceBasisCount_def (d κ : ℕ) : pceBasisCount d κ = Nat.choose (d + κ) κ := by rfl

/-- Factorial quotient formula `(d + κ)! / (d! * κ!)` for `pceBasisCount d κ`. -/
theorem pceBasisCount_eq_factorial_div (d κ : ℕ) :
    pceBasisCount d κ = Nat.factorial (d + κ) / (Nat.factorial d * Nat.factorial κ) := by
  rw [pceBasisCount_def, ← pceBasisCount_mul_factorial d κ,
    Nat.mul_div_cancel _ (Nat.mul_pos (Nat.factorial_pos d) (Nat.factorial_pos κ))]

/-- Equality between `pceBasisCount d κ` and `(Finsupp.totalDegFinset (Fin d) κ).card`. -/
theorem pceBasisCount_eq_card (d κ : ℕ) :
    pceBasisCount d κ = (Finsupp.totalDegFinset (Fin d) κ).card :=
  (Finsupp.card_totalDegFinset_fin d κ).symm

/-- Strict positivity `0 < pceBasisCount d κ` for all `d, κ : ℕ`. -/
theorem pceBasisCount_pos (d κ : ℕ) : 0 < pceBasisCount d κ :=
  Nat.choose_pos (Nat.le_add_left κ d)

/-- Arithmetic identity `(pceBasisCount d κ - 1) + 1 = pceBasisCount d κ`. -/
theorem pceBasisCount_sub_one_add_one (d κ : ℕ) :
    (pceBasisCount d κ - 1) + 1 = pceBasisCount d κ :=
  Nat.sub_add_cancel (pceBasisCount_pos d κ)

/-- Canonical product uniform probability measure on the `d`-dimensional hypercube `[-1, 1]^d`. -/
noncomputable def uniformCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ uniformMeasure (-1) 1

/-- Definitional formula for `uniformCubeMeasure`. -/
theorem uniformCubeMeasure_def (d : ℕ) :
    uniformCubeMeasure d = Measure.pi fun _ : Fin d ↦ uniformMeasure (-1) 1 := by rfl

/-- `uniformCubeMeasure d` is a probability measure for every dimension `d : ℕ`. -/
theorem isProbabilityMeasure_uniformCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (uniformCubeMeasure d) :=
  Measure.pi.instIsProbabilityMeasure _

/-- Graded-lexicographic enumeration of `d`-variate multi-indices of total degree at most `κ`,
indexed by `Fin ((pceBasisCount d κ - 1) + 1)`. -/
def tensorLegendreMultiIndex (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) : Fin d → ℕ :=
  (Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
    (i.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ))) : Fin d →₀ ℕ)

/-- Definitional formula for `tensorLegendreMultiIndex`. -/
theorem tensorLegendreMultiIndex_def (d κ : ℕ) :
    tensorLegendreMultiIndex d κ = fun i : Fin ((pceBasisCount d κ - 1) + 1) ↦
      ((Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
        (i.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ))) :
          Fin d →₀ ℕ) : Fin d → ℕ) := by rfl

@[simp, grind =]
theorem tensorLegendreMultiIndex_apply (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) :
    tensorLegendreMultiIndex d κ i =
      (Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
        (i.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ))) :
          Fin d →₀ ℕ) := by rfl

/-- The zero index `0` maps to the zero multi-index `0 : Fin d → ℕ`. -/
@[grind =]
theorem tensorLegendreMultiIndex_zero (d κ : ℕ) : tensorLegendreMultiIndex d κ 0 = 0 := by
  have h0 := Finsupp.gradedEnum_zero (Finsupp.zero_mem_totalDegFinset (ι := Fin d) κ)
  ext r
  rw [tensorLegendreMultiIndex_apply]
  exact DFunLike.congr_fun h0 r

/-- Injectivity of the graded multi-index enumeration `tensorLegendreMultiIndex d κ`. -/
theorem tensorLegendreMultiIndex_injective (d κ : ℕ) :
    Function.Injective (tensorLegendreMultiIndex d κ) := by
  intro i j hij
  have hfun :
      (Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
        (i.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ))) :
          Fin d →₀ ℕ) =
      (Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
        (j.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ))) :
          Fin d →₀ ℕ) :=
    DFunLike.coe_injective hij
  have hcast :=
    (Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)).injective (Subtype.ext hfun)
  exact Fin.ext (by simpa using congrArg Fin.val hcast)

/-- Every multi-index enumerated by `tensorLegendreMultiIndex d κ` has total degree at most `κ`. -/
theorem tensorLegendreMultiIndex_degree_le (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) :
    ∑ r : Fin d, tensorLegendreMultiIndex d κ i r ≤ κ := by
  let α := Finsupp.gradedEnum (Finsupp.totalDegFinset (Fin d) κ)
    (i.cast ((pceBasisCount_sub_one_add_one d κ).trans (pceBasisCount_eq_card d κ)))
  have hdeg : (α : Fin d →₀ ℕ).degree ≤ κ := Finsupp.mem_totalDegFinset_iff.mp α.2
  have hsum : ∑ r : Fin d, (α : Fin d →₀ ℕ) r = (α : Fin d →₀ ℕ).degree := by
    rw [_root_.Finsupp.degree_apply]
    exact (Finset.sum_subset (Finset.subset_univ _) fun r _ hr ↦ by
      simp [_root_.Finsupp.notMem_support_iff.mp hr]).symm
  rw [tensorLegendreMultiIndex_apply, hsum]
  exact hdeg

/-- `d`-variate total-degree-at-most-`κ` orthonormal tensor-product Legendre PCE basis on
`([-1, 1]^d, uniformCubeMeasure d)`. -/
noncomputable def tensorLegendrePCEBasis (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1))
    (y : Fin d → ℝ) : ℝ :=
  Polynomial.tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1) (tensorLegendreMultiIndex d κ i) y

/-- Definitional formula for `tensorLegendrePCEBasis`. -/
theorem tensorLegendrePCEBasis_def (d κ : ℕ) :
    tensorLegendrePCEBasis d κ =
      fun (i : Fin ((pceBasisCount d κ - 1) + 1)) (y : Fin d → ℝ) ↦
        Polynomial.tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1)
          (tensorLegendreMultiIndex d κ i) y := by rfl

@[simp, grind =]
theorem tensorLegendrePCEBasis_apply (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1))
    (y : Fin d → ℝ) :
    tensorLegendrePCEBasis d κ i y =
      Polynomial.tensorProbLegendreFun (fun _ ↦ -1) (fun _ ↦ 1)
        (tensorLegendreMultiIndex d κ i) y := by rfl

/-- Zero-order normalization `tensorLegendrePCEBasis d κ 0 y = 1`. -/
@[grind =]
theorem tensorLegendrePCEBasis_zero (d κ : ℕ) (y : Fin d → ℝ) :
    tensorLegendrePCEBasis d κ 0 y = 1 := by
  rw [tensorLegendrePCEBasis_apply, tensorLegendreMultiIndex_zero,
    Polynomial.tensorProbLegendreFun_zero]

/-- Continuity of `tensorLegendrePCEBasis d κ i` on `Fin d → ℝ`. -/
theorem continuous_tensorLegendrePCEBasis (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) :
    Continuous (tensorLegendrePCEBasis d κ i) :=
  Polynomial.continuous_tensorProbLegendreFun _ _ _

/-- Square-integrability of `tensorLegendrePCEBasis d κ i` under `uniformCubeMeasure d`. -/
theorem memLp_tensorLegendrePCEBasis (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) :
    MemLp (tensorLegendrePCEBasis d κ i) 2 (uniformCubeMeasure d) := by
  rw [memLp_two_iff_integrable_sq
    (continuous_tensorLegendrePCEBasis d κ i).aestronglyMeasurable]
  simp_rw [sq, tensorLegendrePCEBasis_apply]
  exact Polynomial.integrable_tensorProbLegendreFun_mul_pi (fun _ ↦ -1) (fun _ ↦ 1) _ _

/-- Pairwise orthogonality of `tensorLegendrePCEBasis d κ` under `uniformCubeMeasure d`. -/
theorem orth_tensorLegendrePCEBasis (d κ : ℕ) (i j : Fin ((pceBasisCount d κ - 1) + 1))
    (hij : i ≠ j) :
    ∫ y, tensorLegendrePCEBasis d κ i y * tensorLegendrePCEBasis d κ j y
      ∂uniformCubeMeasure d = 0 := by
  simp_rw [tensorLegendrePCEBasis_apply]
  rw [uniformCubeMeasure_def, Polynomial.integral_tensorProbLegendreFun_mul_pi
    (fun _ ↦ by norm_num : ∀ r : Fin d, (-1 : ℝ) < 1)]
  exact ite_eq_right_iff.mpr fun h ↦ absurd (tensorLegendreMultiIndex_injective d κ h) hij

/-- Unit second moments of `tensorLegendrePCEBasis d κ` under `uniformCubeMeasure d`. -/
@[simp]
theorem basisGramDiag_tensorLegendrePCEBasis (d κ : ℕ) (i : Fin ((pceBasisCount d κ - 1) + 1)) :
    basisGramDiag (uniformCubeMeasure d) (tensorLegendrePCEBasis d κ) i = 1 := by
  rw [basisGramDiag_def]
  simp_rw [sq, tensorLegendrePCEBasis_apply]
  rw [uniformCubeMeasure_def, Polynomial.integral_tensorProbLegendreFun_mul_pi
    (fun _ ↦ by norm_num : ∀ r : Fin d, (-1 : ℝ) < 1)]
  simp

/-- Strictly positive non-constant Gram diagonal entries for `tensorLegendrePCEBasis d κ`. -/
theorem basisGramDiag_tensorLegendrePCEBasis_pos (d κ : ℕ) (i : Fin (pceBasisCount d κ - 1)) :
    0 < basisGramDiag (uniformCubeMeasure d) (tensorLegendrePCEBasis d κ) i.succ := by
  rw [basisGramDiag_tensorLegendrePCEBasis]; exact zero_lt_one

@[simp]
theorem reducedGramMatrix_tensorLegendrePCEBasis (d κ : ℕ) :
    reducedGramMatrix (uniformCubeMeasure d) (tensorLegendrePCEBasis d κ) = 1 := by
  ext i j; simp [reducedGramMatrix_def, Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem reducedGramSqrt_tensorLegendrePCEBasis (d κ : ℕ) :
    reducedGramSqrt (uniformCubeMeasure d) (tensorLegendrePCEBasis d κ) = 1 := by
  ext i j; simp [reducedGramSqrt_def, Matrix.diagonal_apply, Matrix.one_apply]

@[simp]
theorem reducedGramInvSqrt_tensorLegendrePCEBasis (d κ : ℕ) :
    reducedGramInvSqrt (uniformCubeMeasure d) (tensorLegendrePCEBasis d κ) = 1 := by
  ext i j; simp [reducedGramInvSqrt_def, Matrix.diagonal_apply, Matrix.one_apply]

/-- Concrete bivariate instantiation (`d = 2, κ = 2`, `pceBasisCount 2 2 = 6`):
`tensorLegendrePCEBasis 2 2` satisfies all standing PCE basis hypotheses on
`([-1, 1]^2, uniformCubeMeasure 2)`. -/
theorem tensorLegendrePCEBasis_two_two_orth :
    pceBasisCount 2 2 = 6 ∧
      IsProbabilityMeasure (uniformCubeMeasure 2) ∧
      (∀ y, tensorLegendrePCEBasis 2 2 0 y = 1) ∧
      (∀ i, MemLp (tensorLegendrePCEBasis 2 2 i) 2 (uniformCubeMeasure 2)) ∧
      (∀ i j, i ≠ j →
        ∫ y, tensorLegendrePCEBasis 2 2 i y * tensorLegendrePCEBasis 2 2 j y
          ∂uniformCubeMeasure 2 = 0) ∧
      (∀ i : Fin (pceBasisCount 2 2 - 1),
        0 < basisGramDiag (uniformCubeMeasure 2) (tensorLegendrePCEBasis 2 2) i.succ) ∧
      reducedGramMatrix (uniformCubeMeasure 2) (tensorLegendrePCEBasis 2 2) = 1 :=
  ⟨by decide, isProbabilityMeasure_uniformCubeMeasure 2, tensorLegendrePCEBasis_zero 2 2,
    memLp_tensorLegendrePCEBasis 2 2, orth_tensorLegendrePCEBasis 2 2,
    basisGramDiag_tensorLegendrePCEBasis_pos 2 2, reducedGramMatrix_tensorLegendrePCEBasis 2 2⟩

end MultivariateTensorLegendre

/-! ### 3. Octic Benchmarks and Intended-Domain Joint Non-Vacuity -/

section BenchmarkAndNonVacuity

/-- Scalar octic polynomial benchmark `f(x) = ![x ^ 8]` on `[-1, 1]`. -/
def octicBenchmarkTarget (x : ℝ) : Fin 1 → ℝ := ![x ^ 8]

/-- Definitional formula for `octicBenchmarkTarget`. -/
theorem octicBenchmarkTarget_def : octicBenchmarkTarget = fun x ↦ ![x ^ 8] := by rfl

@[simp, grind =] theorem octicBenchmarkTarget_apply (x : ℝ) (k : Fin 1) :
    octicBenchmarkTarget x k = x ^ 8 := by fin_cases k; rfl

/-- On `([-1, 1], uniformMeasure (-1) 1)` with degree-2 orthonormal Legendre basis
`probLegendreBasis 2`, for the octic polynomial `f(x) = ![x ^ 8]`:
1. Standard Galerkin projection recovers the exact first moment `1 / 9`,
2. Standard Galerkin projection incurs a strictly positive second-moment deficit of
   `256 / 18513` (`secondMomentMatrix` equals `49 / 1089` vs true `1 / 17`),
3. Moment-constrained PCE with positive Cholesky factor `L = Matrix.of ![![8 / √1377]]` and
   unit-norm row `U = Matrix.of ![![0, 1]]` recovers both the first and second statistical
   moments with zero error. -/
theorem octicBenchmark_galerkin_vs_constrained :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := octicBenchmarkTarget
    let F_gp := galerkinCoeff μ φ f
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![8 / Real.sqrt 1377]]
    let U : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let F_con := pcCoeffMatrix (expectVec μ f) (L * U * reducedGramInvSqrt μ φ)
    (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      expectVec μ (pcEval φ F_gp) = expectVec μ f ∧
      secondMomentMatrix μ f 0 0 - secondMomentMatrix μ (pcEval φ F_gp) 0 0 = 256 / 18513 ∧
      secondMomentMatrix μ (pcEval φ F_gp) ≠ secondMomentMatrix μ f ∧
      L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = covMatrix μ f ∧
      U * Uᵀ = 1 ∧
      expectVec μ (pcEval φ F_con) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_con) = secondMomentMatrix μ f := by
  intro μ φ f F_gp L U F_con
  have hf_lp (k : Fin 1) : MemLp (fun x ↦ f x k) 2 μ := by
    fin_cases k; dsimp only [f]; simp_rw [octicBenchmarkTarget_apply]
    exact memLp_uniformMeasure_neg_one_one_of_continuous (by fun_prop)
  have hmean_f : expectVec μ f 0 = 1 / 9 := by
    rw [expectVec_apply]; simp_rw [f, octicBenchmarkTarget_apply]
    rw [integral_pow_uniformMeasure_neg_one_one 8]; norm_num
  have hsec_f : secondMomentMatrix μ f 0 0 = 1 / 17 := by
    rw [secondMomentMatrix_apply]
    have h16 : (fun x : ℝ ↦ f x 0 * f x 0) = fun x ↦ x ^ 16 := by
      ext x; simp only [f, octicBenchmarkTarget_apply]; ring
    rw [h16, integral_pow_uniformMeasure_neg_one_one 16]; norm_num
  have hR0 : galerkinCrossMatrix μ φ f 0 0 = 0 := by
    rw [galerkinCrossMatrix_apply]
    change ∫ x, f x 0 * φ 1 x ∂μ = 0
    have hrew : (fun x : ℝ ↦ f x 0 * φ 1 x) = fun x ↦ Real.sqrt 3 * x ^ 9 := by
      ext x; simp only [f, φ, octicBenchmarkTarget_apply, probLegendreBasis_two_one]; ring
    rw [hrew, integral_const_mul, integral_pow_uniformMeasure_neg_one_one 9]; norm_num
  have hR1 : galerkinCrossMatrix μ φ f 0 1 = 8 * Real.sqrt 5 / 99 := by
    rw [galerkinCrossMatrix_apply]
    change ∫ x, f x 0 * φ 2 x ∂μ = 8 * Real.sqrt 5 / 99
    have hint10 : Integrable (fun x : ℝ ↦ 3 * x ^ 10) μ :=
      integrable_uniformMeasure_neg_one_one_of_continuous (by fun_prop)
    have hint8 : Integrable (fun x : ℝ ↦ x ^ 8) μ :=
      integrable_uniformMeasure_neg_one_one_of_continuous (by fun_prop)
    have hrew : (fun x : ℝ ↦ f x 0 * φ 2 x) =
        fun x ↦ (Real.sqrt 5 / 2) * (3 * x ^ 10 - x ^ 8) := by
      ext x; simp only [f, φ, octicBenchmarkTarget_apply, probLegendreBasis_two_two]; ring
    rw [hrew, integral_const_mul, integral_sub hint10 hint8, integral_const_mul,
      integral_pow_uniformMeasure_neg_one_one 10, integral_pow_uniformMeasure_neg_one_one 8]
    norm_num; ring
  have hsec_gp : secondMomentMatrix μ (pcEval φ F_gp) 0 0 = 49 / 1089 := by
    have hblk := secondMomentMatrix_pcEval_block μ φ (probLegendreBasis_zero 2)
      (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2) (expectVec μ f)
      (galerkinCrossMatrix μ φ f * (reducedGramMatrix μ φ)⁻¹)
    rw [show F_gp = _ from galerkinCoeff_def _ _ _, hblk,
      show reducedGramMatrix μ φ = 1 from reducedGramMatrix_probLegendreBasis 2,
      inv_one, Matrix.mul_one, Matrix.mul_one, Matrix.add_apply, Matrix.vecMulVec_apply, hmean_f,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.transpose_apply,
      hR0, hR1]
    linear_combination (64 / 9801) * (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5))
  have hdiff : secondMomentMatrix μ f 0 0 - secondMomentMatrix μ (pcEval φ F_gp) 0 0 =
      256 / 18513 := by
    rw [hsec_f, hsec_gp]; norm_num
  have hne : secondMomentMatrix μ (pcEval φ F_gp) ≠ secondMomentMatrix μ f := fun heq ↦ by
    rw [heq, sub_self] at hdiff; norm_num at hdiff
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0] at hij; exact absurd hij (lt_irrefl 0)
  have hL_pos (i : Fin 1) : 0 < L i i := by
    rw [Subsingleton.elim i 0]; dsimp only [L, Matrix.of_apply, Matrix.cons_val_zero]; positivity
  have hL_cov : L * Lᵀ = covMatrix μ f := by
    rw [covMatrix_eq_secondMoment_sub μ f hf_lp]; ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.sub_apply, Matrix.vecMulVec_apply, hsec_f, hmean_f]
    dsimp only [L, Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero]
    rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1377)]; norm_num
  have hU : U * Uᵀ = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [U, Matrix.mul_apply, Fin.sum_univ_two]
  have hcon := secondMomentExact_of_stiefel μ φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f hf_lp hL_cov hU
  exact ⟨hf_lp, expectVec_galerkinCoeff μ φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2) f, hdiff, hne, hL_tri, hL_pos,
    hL_cov, hU, hcon.1, hcon.2⟩

/-- Exact first- and second-moment reproduction of the weighted Stiefel Procrustes solver
`constrainedL2Coeff μ φ f L` on the octic benchmark `f(x) = ![x ^ 8]`. -/
theorem octicBenchmark_constrainedL2Coeff_exact :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := octicBenchmarkTarget
    let L : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![8 / Real.sqrt 1377]]
    let F_con := constrainedL2Coeff μ φ f L
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧ L * Lᵀ = covMatrix μ f ∧
      expectVec μ (pcEval φ F_con) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_con) = secondMomentMatrix μ f := by
  intro μ φ f L F_con
  have hbase := octicBenchmark_galerkin_vs_constrained
  dsimp only at hbase
  rcases hbase with ⟨hf_lp, _, _, _, hL_tri, hL_pos, hL_cov, _, _, _⟩
  have hcon := constrainedL2Coeff_momentExact μ (le_of_lt (by decide : 1 < 2)) φ
    (probLegendreBasis_zero 2) (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f hf_lp hL_cov
  exact ⟨hL_tri, hL_pos, hL_cov, hcon.1, hcon.2⟩

/-- Analytical first-moment errors of standard stochastic collocation (SC) and unconstrained
least-squares (LS) regression on the octic benchmark `f(x) = ![x ^ 8]` over `[-1, 1]`
(`acc2026_v2.tex`, Figure 1 / lines 41–62 and Figure 3 / lines 492–494):
1. True expectation: `expectVec μ f 0 = 1 / 9`.
2. Standard 3-node stochastic collocation (`N_sc = 2`, nodes `![-1, 0, 1]`) interpolates `x ^ 8`
   by `x ^ 2`, incurring first-moment `1 / 3 ≠ 1 / 9` and exact error `2 / 9 > 0`.
3. Standard unconstrained least squares (`N = 2`, `N_p = 6` symmetric grid
   `![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]`) has nonsingular Gram matrix and incurs first-moment
   `223387 / 1171875 ≠ 1 / 9` and exact error `279536 / 3515625 > 0`. -/
theorem octicBenchmark_sc_ls_firstMoment_errors :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := octicBenchmarkTarget
    let ξ_sc : Fin 3 → Fin 1 → ℝ := ![![-1], ![0], ![1]]
    let f_sc : (Fin 1 → ℝ) → Fin 1 → ℝ := fun y ↦ octicBenchmarkTarget (y 0)
    let grid_ls : Fin 6 → ℝ := ![-1, -3 / 5, -1 / 5, 1 / 5, 3 / 5, 1]
    let F_ls := lsCoeff φ f grid_ls
    expectVec μ f 0 = 1 / 9 ∧
      expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) 0 = 1 / 3 ∧
      expectVec (uniformCubeMeasure 1) (scEval ξ_sc f_sc) 0 = 1 / 3 ∧
      expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) 0 - expectVec μ f 0 = 2 / 9 ∧
      expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) ≠ expectVec μ f ∧
      IsUnit (lsGramMatrix φ grid_ls).det ∧
      expectVec μ (pcEval φ F_ls) 0 = 223387 / 1171875 ∧
      expectVec μ (pcEval φ F_ls) 0 - expectVec μ f 0 = 279536 / 3515625 ∧
      expectVec μ (pcEval φ F_ls) ≠ expectVec μ f := by
  intro μ φ f ξ_sc f_sc grid_ls F_ls
  have hmean_f : expectVec μ f 0 = 1 / 9 := by
    rw [expectVec_apply]; simp_rw [f, octicBenchmarkTarget_apply]
    rw [integral_pow_uniformMeasure_neg_one_one 8]; norm_num
  have hsc_pt : ∀ y : Fin 1 → ℝ, scEval ξ_sc f_sc y 0 = (y 0) ^ 2 := by
    have hξ : Function.Injective (fun j : Fin 3 ↦ ξ_sc j 0) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [ξ_sc] at hij ⊢ <;> norm_num at hij
    let P : Fin 1 → Polynomial ℝ := fun _ ↦ Polynomial.X ^ 2
    have hdeg : ∀ k : Fin 1, (P k).degree ≤ (2 : ℕ) := fun k ↦ by
      simp [P]
    have hinterp : ∀ j : Fin 3, (fun k : Fin 1 ↦ (P k).eval (ξ_sc j 0)) = f_sc (ξ_sc j) := by
      intro j; ext k; fin_cases k
      fin_cases j <;> norm_num [P, f_sc, ξ_sc, octicBenchmarkTarget_apply]
    have huniq := (sc_interpolant_unique_dim_one hξ f_sc P hdeg hinterp).2
    intro y
    have hy := congrFun (huniq y) 0
    simpa [P] using hy.symm
  have hmean_sc : expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) 0 = 1 / 3 := by
    rw [expectVec_apply]
    simp_rw [hsc_pt, Matrix.cons_val_zero]
    rw [integral_pow_uniformMeasure_neg_one_one 2]; norm_num
  have hmean_sc_cube : expectVec (uniformCubeMeasure 1) (scEval ξ_sc f_sc) 0 = 1 / 3 := by
    rw [expectVec_apply, uniformCubeMeasure_def]
    have hprod : (fun y : Fin 1 → ℝ ↦ scEval ξ_sc f_sc y 0) =
        fun y ↦ ∏ r : Fin 1, (fun x : ℝ ↦ x ^ 2) (y r) := by
      ext y; rw [hsc_pt, Fin.prod_univ_one]
    rw [hprod, integral_fintype_prod_eq_prod (f := fun (_ : Fin 1) (x : ℝ) ↦ x ^ 2),
      Fin.prod_univ_one, integral_pow_uniformMeasure_neg_one_one 2]
    norm_num
  have hsc_err : expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) 0 - expectVec μ f 0 = 2 / 9 := by
    rw [hmean_sc, hmean_f]; norm_num
  have hsc_ne : expectVec μ (fun x ↦ scEval ξ_sc f_sc ![x]) ≠ expectVec μ f := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [hmean_sc, hmean_f] at h0
    norm_num at h0
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hH₂ : lsGramMatrix φ grid_ls =
      Matrix.of ![![6, 0, 6 * Real.sqrt 5 / 5], ![0, 42 / 5, 0],
        ![6 * Real.sqrt 5 / 5, 0, 1494 / 125]] := by
    ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_zero,
        Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_zero,
        probLegendreBasis_two_one, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_zero,
        probLegendreBasis_two_two, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_zero,
        probLegendreBasis_two_one, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_two_one,
        grid_ls, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (14 / 5) * hs3
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_two_one,
        probLegendreBasis_two_two, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_zero,
        probLegendreBasis_two_two, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_two_one,
        probLegendreBasis_two_two, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsGramMatrix_apply, Fin.sum_univ_six, φ, probLegendreBasis_two_two,
        grid_ls, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1494 / 625) * hs5
  have hH₂_det : IsUnit (lsGramMatrix φ grid_ls).det := by
    have hdet : (lsGramMatrix φ grid_ls).det = 338688 / 625 := by
      rw [hH₂, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1512 / 125) * hs5
    rw [hdet]; norm_num
  have hH₁ : lsCrossMatrix φ f grid_ls =
      Matrix.of ![![794374 / 390625], ![0], ![781774 * Real.sqrt 5 / 390625]] := by
    ext i k; rw [Subsingleton.elim k 0]
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · simp only [lsCrossMatrix_apply, Fin.sum_univ_six, φ, f, octicBenchmarkTarget_apply,
        probLegendreBasis_zero, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp only [lsCrossMatrix_apply, Fin.sum_univ_six, φ, f, octicBenchmarkTarget_apply,
        probLegendreBasis_two_one, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
    · simp only [lsCrossMatrix_apply, Fin.sum_univ_six, φ, f, octicBenchmarkTarget_apply,
        probLegendreBasis_two_two, grid_ls, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      ring
  let F_exact : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of ![![223387 / 1171875, 0, 6952 * Real.sqrt 5 / 46875]]
  have hnorm : F_exact * lsGramMatrix φ grid_ls = (lsCrossMatrix φ f grid_ls)ᵀ := by
    rw [hH₂, hH₁]
    ext k j; rw [Subsingleton.elim k 0]
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [F_exact, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (41712 / 234375) * hs5
    · simp only [F_exact, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      norm_num
    · simp only [F_exact, Matrix.mul_apply, Fin.sum_univ_three, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
  have hF_ls_eq : F_ls = F_exact :=
    ((lsCoeff_normal_eq_iff φ f grid_ls hH₂_det F_exact).mp hnorm).symm
  have hmean_ls : expectVec μ (pcEval φ F_ls) 0 = 223387 / 1171875 := by
    have hexp := congrFun
      (expectVec_pcEval μ φ (probLegendreBasis_zero 2) (memLp_probLegendreBasis 2)
        (orth_probLegendreBasis 2) (fun k ↦ F_ls k 0)
        (Matrix.of fun k (i : Fin 2) ↦ F_ls k i.succ)) 0
    rw [← eq_pcCoeffMatrix F_ls] at hexp
    rw [hexp, hF_ls_eq]
    norm_num [F_exact]
  have hls_err : expectVec μ (pcEval φ F_ls) 0 - expectVec μ f 0 = 279536 / 3515625 := by
    rw [hmean_ls, hmean_f]; norm_num
  have hls_ne : expectVec μ (pcEval φ F_ls) ≠ expectVec μ f := fun heq ↦ by
    have h0 := congrFun heq 0
    rw [hmean_ls, hmean_f] at h0
    norm_num at h0
  exact ⟨hmean_f, hmean_sc, hmean_sc_cube, hsc_err, hsc_ne, hH₂_det, hmean_ls, hls_err, hls_ne⟩

/-- Vector polynomial target on `([-1, 1], uniformMeasure (-1) 1)` (`n = 2, N = 2`) with rational
Cholesky factor `L = Matrix.of ![![5, 0], ![5, 5]]` used for joint non-vacuity and the
weighted Procrustes counterexample. -/
noncomputable def procrustesSuboptTarget (x : ℝ) : Fin 2 → ℝ :=
  ![4 * Polynomial.probLegendreFun (-1) 1 1 x + 3 * Polynomial.probLegendreFun (-1) 1 3 x,
    4 * Polynomial.probLegendreFun (-1) 1 1 x + 3 * Polynomial.probLegendreFun (-1) 1 2 x +
      3 * Polynomial.probLegendreFun (-1) 1 3 x + 4 * Polynomial.probLegendreFun (-1) 1 4 x]

/-- Definitional formula for `procrustesSuboptTarget`. -/
theorem procrustesSuboptTarget_def :
    procrustesSuboptTarget = fun x ↦
      ![4 * Polynomial.probLegendreFun (-1) 1 1 x + 3 * Polynomial.probLegendreFun (-1) 1 3 x,
        4 * Polynomial.probLegendreFun (-1) 1 1 x + 3 * Polynomial.probLegendreFun (-1) 1 2 x +
          3 * Polynomial.probLegendreFun (-1) 1 3 x +
          4 * Polynomial.probLegendreFun (-1) 1 4 x] := by rfl

@[simp, grind =] theorem procrustesSuboptTarget_zero (x : ℝ) :
    procrustesSuboptTarget x 0 =
      4 * Polynomial.probLegendreFun (-1) 1 1 x +
        3 * Polynomial.probLegendreFun (-1) 1 3 x := by rfl

@[simp, grind =] theorem procrustesSuboptTarget_one (x : ℝ) :
    procrustesSuboptTarget x 1 =
      4 * Polynomial.probLegendreFun (-1) 1 1 x + 3 * Polynomial.probLegendreFun (-1) 1 2 x +
        3 * Polynomial.probLegendreFun (-1) 1 3 x +
        4 * Polynomial.probLegendreFun (-1) 1 4 x := by rfl

/-- Lower-triangular positive-diagonal Cholesky factor `L = Matrix.of ![![5, 0], ![5, 5]]` of
`covMatrix (uniformMeasure (-1) 1) procrustesSuboptTarget`. -/
def procrustesSuboptCholesky : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, 0], ![5, 5]]

/-- Definitional formula for `procrustesSuboptCholesky`. -/
theorem procrustesSuboptCholesky_def :
    procrustesSuboptCholesky = Matrix.of ![![5, 0], ![5, 5]] := by rfl

private def procrustesSuboptCoeffs : Fin 2 → Fin 5 → ℝ
  | 0 => ![0, 4, 0, 3, 0]
  | 1 => ![0, 4, 3, 3, 4]

private lemma procrustesSuboptTarget_eq_sum (x : ℝ) (k : Fin 2) :
    procrustesSuboptTarget x k =
      ∑ m : Fin 5, procrustesSuboptCoeffs k m *
        Polynomial.probLegendreFun (-1) 1 m.1 x := by
  rcases (by fin_cases k <;> decide : k = 0 ∨ k = 1) with rfl | rfl <;>
    simp [procrustesSuboptCoeffs, Fin.sum_univ_five]

/-- Square-integrability of `procrustesSuboptTarget` under `uniformMeasure (-1) 1`. -/
theorem memLp_procrustesSuboptTarget (k : Fin 2) :
    MemLp (fun x ↦ procrustesSuboptTarget x k) 2 (uniformMeasure (-1) 1) := by
  simpa only [← procrustesSuboptTarget_eq_sum] using
    memLp_sum_probLegendreFun (procrustesSuboptCoeffs k)

/-- Zero first moment of `procrustesSuboptTarget` under `uniformMeasure (-1) 1`. -/
theorem expectVec_procrustesSuboptTarget :
    expectVec (uniformMeasure (-1) 1) procrustesSuboptTarget = 0 := by
  ext k; rw [expectVec_apply]; simp_rw [procrustesSuboptTarget_eq_sum]
  rw [integral_sum_probLegendreFun]; fin_cases k <;> rfl

/-- Exact second-moment matrix `Matrix.of ![![25, 25], ![25, 50]]` of `procrustesSuboptTarget`. -/
theorem secondMomentMatrix_procrustesSuboptTarget :
    secondMomentMatrix (uniformMeasure (-1) 1) procrustesSuboptTarget =
      Matrix.of ![![25, 25], ![25, 50]] := by
  ext k l; rw [secondMomentMatrix_apply]; simp_rw [procrustesSuboptTarget_eq_sum]
  rw [integral_sum_probLegendreFun_mul]
  fin_cases k <;> fin_cases l <;> norm_num [procrustesSuboptCoeffs, Fin.sum_univ_five]

/-- Exact covariance matrix `Matrix.of ![![25, 25], ![25, 50]]` of `procrustesSuboptTarget`. -/
theorem covMatrix_procrustesSuboptTarget :
    covMatrix (uniformMeasure (-1) 1) procrustesSuboptTarget =
      Matrix.of ![![25, 25], ![25, 50]] := by
  rw [covMatrix_eq_secondMoment_sub (uniformMeasure (-1) 1) procrustesSuboptTarget
    memLp_procrustesSuboptTarget, expectVec_procrustesSuboptTarget,
    secondMomentMatrix_procrustesSuboptTarget]
  ext k l; fin_cases k <;> fin_cases l <;> simp

/-- `procrustesSuboptCholesky` is lower triangular. -/
theorem isLowerTriangular_procrustesSuboptCholesky :
    procrustesSuboptCholesky.IsLowerTriangular := by
  rw [procrustesSuboptCholesky_def]; intro i j hij; change i < j at hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- Exact Cholesky factorization
`L * Lᵀ = covMatrix (uniformMeasure (-1) 1) procrustesSuboptTarget`. -/
theorem cholesky_mul_transpose_procrustesSuboptTarget :
    procrustesSuboptCholesky * procrustesSuboptCholeskyᵀ =
      covMatrix (uniformMeasure (-1) 1) procrustesSuboptTarget := by
  rw [covMatrix_procrustesSuboptTarget, procrustesSuboptCholesky_def]
  ext k l; fin_cases k <;> fin_cases l <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact Galerkin cross-moment matrix `Matrix.of ![![4, 0], ![4, 3]]` of `procrustesSuboptTarget`
against `probLegendreBasis 2`. -/
theorem galerkinCrossMatrix_procrustesSuboptTarget :
    galerkinCrossMatrix (uniformMeasure (-1) 1) (probLegendreBasis 2) procrustesSuboptTarget =
      Matrix.of ![![4, 0], ![4, 3]] := by
  ext k i; rw [galerkinCrossMatrix_apply]
  let d : Fin 2 → Fin 5 → ℝ
    | 0 => ![0, 1, 0, 0, 0]
    | 1 => ![0, 0, 1, 0, 0]
  have hφ (x : ℝ) :
      probLegendreBasis 2 i.succ x =
        ∑ l : Fin 5, d i l * Polynomial.probLegendreFun (-1) 1 l.1 x := by
    fin_cases i <;> simp [d, Fin.sum_univ_five]
  simp_rw [procrustesSuboptTarget_eq_sum, hφ]; rw [integral_sum_probLegendreFun_mul]
  fin_cases k <;> fin_cases i <;> norm_num [procrustesSuboptCoeffs, d, Fin.sum_univ_five]

/-- Simultaneous intended-domain non-vacuity of all standing vector-valued PCE hypotheses on
`([-1, 1], uniformMeasure (-1) 1)` with orthonormal Legendre basis `probLegendreBasis 2`
(`n = 2, N = 2`): `uniformMeasure (-1) 1` is a probability measure, `probLegendreBasis 2` is
normalized, square-integrable, pairwise orthogonal with strictly positive Gram diagonal,
`procrustesSuboptTarget` is square-integrable with strictly positive-definite covariance factored
by the positive-diagonal lower-triangular Cholesky matrix `procrustesSuboptCholesky`, standard
Galerkin projection fails to reproduce the second moment, and Stiefel-parameterized constrained
PCE reproduces both moments. -/
theorem intendedDomain_joint_nonvacuity :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := procrustesSuboptTarget
    let L := procrustesSuboptCholesky
    IsProbabilityMeasure μ ∧
      (∀ x, φ 0 x = 1) ∧
      (∀ i, MemLp (φ i) 2 μ) ∧
      (∀ i j, i ≠ j → ∫ x, φ i x * φ j x ∂μ = 0) ∧
      (∀ i : Fin 2, 0 < basisGramDiag μ φ i.succ) ∧
      (∀ k, MemLp (fun x ↦ f x k) 2 μ) ∧
      L.IsLowerTriangular ∧
      (∀ i, 0 < L i i) ∧
      L * Lᵀ = covMatrix μ f ∧
      secondMomentMatrix μ (pcEval φ (galerkinCoeff μ φ f)) ≠ secondMomentMatrix μ f ∧
      expectVec μ (pcEval φ (pcCoeffMatrix (expectVec μ f) (L * reducedGramInvSqrt μ φ))) =
        expectVec μ f ∧
      secondMomentMatrix μ
        (pcEval φ (pcCoeffMatrix (expectVec μ f) (L * reducedGramInvSqrt μ φ))) =
        secondMomentMatrix μ f := by
  intro μ φ f L
  have hdiag (i : Fin 2) : 0 < L i i := by
    change 0 < procrustesSuboptCholesky i i
    rw [procrustesSuboptCholesky_def]; fin_cases i <;> norm_num
  have hne : secondMomentMatrix μ (pcEval φ (galerkinCoeff μ φ f)) ≠
      secondMomentMatrix μ f := fun heq ↦ by
    have h00 := congrFun (congrFun heq 0) 0
    rw [galerkinCoeff_def, secondMomentMatrix_pcEval_block μ φ (probLegendreBasis_zero 2)
      (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2),
      expectVec_procrustesSuboptTarget, galerkinCrossMatrix_procrustesSuboptTarget,
      show reducedGramMatrix μ φ = 1 from reducedGramMatrix_probLegendreBasis 2,
      inv_one, Matrix.mul_one, Matrix.mul_one, secondMomentMatrix_procrustesSuboptTarget,
      Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00
  have hmin := secondMomentExact_minimal μ φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f memLp_procrustesSuboptTarget
    cholesky_mul_transpose_procrustesSuboptTarget
  exact ⟨instIsProbabilityMeasureUniformNegOneOne, probLegendreBasis_zero 2,
    memLp_probLegendreBasis 2, orth_probLegendreBasis 2,
    basisGramDiag_probLegendreBasis_pos 2, memLp_procrustesSuboptTarget,
    isLowerTriangular_procrustesSuboptCholesky, hdiag,
    cholesky_mul_transpose_procrustesSuboptTarget, hne, hmin.1, hmin.2⟩

/-- Symmetric 4-point collocation grid in `[-1, 1]` (`N_p = 4 ≥ N + 1` for `N = 2`) whose
reduced empirical Gram matrix on `probLegendreBasis 2` satisfies the proportional design
condition `empiricalE2 = (28 / 5) • reducedGramMatrix`. -/
noncomputable def proportionalDesignGrid : Fin 4 → ℝ :=
  ![-(Real.sqrt 6 + 1) / Real.sqrt 15, -(Real.sqrt 6 - 1) / Real.sqrt 15,
    (Real.sqrt 6 - 1) / Real.sqrt 15, (Real.sqrt 6 + 1) / Real.sqrt 15]

/-- Definitional formula for `proportionalDesignGrid`. -/
theorem proportionalDesignGrid_def :
    proportionalDesignGrid =
      ![-(Real.sqrt 6 + 1) / Real.sqrt 15, -(Real.sqrt 6 - 1) / Real.sqrt 15,
        (Real.sqrt 6 - 1) / Real.sqrt 15, (Real.sqrt 6 + 1) / Real.sqrt 15] := by rfl

private lemma sum_proportionalDesignGrid_sq :
    ∑ p : Fin 4, proportionalDesignGrid p ^ 2 = 28 / 15 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  rw [Fin.sum_univ_four, proportionalDesignGrid_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, hs15]
  linear_combination (4 / 15) * hs6

private lemma sum_proportionalDesignGrid_pow_four :
    ∑ p : Fin 4, proportionalDesignGrid p ^ 4 = 292 / 225 := by
  have hs6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hs15 : Real.sqrt 15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs15_4 : Real.sqrt 15 ^ 4 = 225 := by linear_combination (Real.sqrt 15 ^ 2 + 15) * hs15
  rw [Fin.sum_univ_four, proportionalDesignGrid_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow, hs15_4]
  linear_combination ((4 * Real.sqrt 6 ^ 2 + 48) / 225) * hs6

/-- Joint intended-domain non-vacuity of the proportional-design constrained `l₂` collocation
framework (`n = 2, N = 2, N_p = 4`) on `([-1, 1], uniformMeasure (-1) 1)` with
`probLegendreBasis 2`, `procrustesSuboptTarget`, `procrustesSuboptCholesky`, and
`proportionalDesignGrid`: the grid has `4 ≥ 2 + 1` distinct nodes inside `[-1, 1]`, both
`lsGramMatrix` and `empiricalE2` are nonsingular, `empiricalE2 = (28 / 5) • reducedGramMatrix`,
and `constrainedLittleL2Coeff` achieves exact first and second moments together with global
constrained `l₂` optimality. -/
theorem proportionalDesignGrid_joint_nonvacuity :
    let μ := uniformMeasure (-1) 1
    let φ := probLegendreBasis 2
    let f := procrustesSuboptTarget
    let L := procrustesSuboptCholesky
    let grid := proportionalDesignGrid
    let F_opt := constrainedLittleL2Coeff μ φ f grid L
    2 + 1 ≤ 4 ∧
      Function.Injective grid ∧
      (∀ p : Fin 4, grid p ∈ Set.Icc (-1 : ℝ) 1) ∧
      IsUnit (lsGramMatrix φ grid).det ∧
      IsUnit (empiricalE2 φ grid).det ∧
      (0 : ℝ) < 28 / 5 ∧
      empiricalE2 φ grid = (28 / 5 : ℝ) • reducedGramMatrix μ φ ∧
      expectVec μ (pcEval φ F_opt) = expectVec μ f ∧
      secondMomentMatrix μ (pcEval φ F_opt) = secondMomentMatrix μ f ∧
      ∀ F : Matrix (Fin 2) (Fin 3) ℝ,
        expectVec μ (pcEval φ F) = expectVec μ f →
        secondMomentMatrix μ (pcEval φ F) = secondMomentMatrix μ f →
        empiricalL2ErrorSq φ f grid F_opt ≤ empiricalL2ErrorSq φ f grid F := by
  intro μ φ f L grid F_opt
  have hs6_gt : 2 < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs6_lt : Real.sqrt 6 < 5 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs15_gt : 7 / 2 < Real.sqrt 15 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs15_pos : 0 < Real.sqrt 15 := by positivity
  have hmono : StrictMono grid := by
    intro p q hpq; change p.1 < q.1 at hpq; dsimp only [grid]; rw [proportionalDesignGrid_def]
    rcases (by fin_cases p <;> decide : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with
      rfl | rfl | rfl | rfl <;>
    rcases (by fin_cases q <;> decide : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3) with
      rfl | rfl | rfl | rfl <;>
      first
        | omega
        | (dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
           exact div_lt_div_of_pos_right (by linarith) hs15_pos)
  have hIcc (p : Fin 4) : grid p ∈ Set.Icc (-1 : ℝ) 1 := by
    dsimp only [grid]; rw [proportionalDesignGrid_def]
    rcases (by fin_cases p <;> decide : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with
      rfl | rfl | rfl | rfl <;>
      · simp only [Set.mem_Icc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact ⟨(le_div_iff₀ hs15_pos).mpr (by linarith),
          (div_le_iff₀ hs15_pos).mpr (by linarith)⟩
  have hs3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hs5 : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h11 : ∑ p : Fin 4, φ 1 (grid p) * φ 1 (grid p) = 28 / 5 := by
    have hrew : (∑ p : Fin 4, φ 1 (grid p) * φ 1 (grid p)) =
        (Real.sqrt 3 * Real.sqrt 3) * ∑ p : Fin 4, grid p ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [φ, probLegendreBasis_two_one]; ring
    rw [hrew, hs3, sum_proportionalDesignGrid_sq]; norm_num
  have h22 : ∑ p : Fin 4, φ 2 (grid p) * φ 2 (grid p) = 28 / 5 := by
    have hrew : (∑ p : Fin 4, φ 2 (grid p) * φ 2 (grid p)) =
        ((Real.sqrt 5 * Real.sqrt 5) / 4) *
          (9 * (∑ p : Fin 4, grid p ^ 4) - 6 * (∑ p : Fin 4, grid p ^ 2) + 4) := by
      have hsub : (9 * (∑ p : Fin 4, grid p ^ 4) - 6 * (∑ p : Fin 4, grid p ^ 2) + 4) =
          ∑ p : Fin 4, (9 * grid p ^ 4 - 6 * grid p ^ 2 + 1) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [φ, probLegendreBasis_two_two]; ring
    rw [hrew, hs5, sum_proportionalDesignGrid_pow_four, sum_proportionalDesignGrid_sq]; norm_num
  have h02 : ∑ p : Fin 4, φ 2 (grid p) = 4 * Real.sqrt 5 / 5 := by
    have hrew : (∑ p : Fin 4, φ 2 (grid p)) =
        (Real.sqrt 5 / 2) * (3 * (∑ p : Fin 4, grid p ^ 2) - 4) := by
      have hsub : 3 * (∑ p : Fin 4, grid p ^ 2) - 4 = ∑ p : Fin 4, (3 * grid p ^ 2 - 1) := by
        simp only [Fin.sum_univ_four]; ring
      rw [hsub, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [φ, probLegendreBasis_two_two]
    rw [hrew, sum_proportionalDesignGrid_sq]; ring
  have h12 : ∑ p : Fin 4, φ 1 (grid p) * φ 2 (grid p) = 0 := by
    simp only [φ, probLegendreBasis_two_one, probLegendreBasis_two_two, Fin.sum_univ_four, grid,
      proportionalDesignGrid_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have h01 : ∑ p : Fin 4, φ 1 (grid p) = 0 := by
    simp only [φ, probLegendreBasis_two_one, Fin.sum_univ_four, grid, proportionalDesignGrid_def,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hE₂ : empiricalE2 φ grid = Matrix.of ![![28 / 5, 0], ![0, 28 / 5]] := by
    ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1) with rfl | rfl
    · simpa [empiricalE2_apply] using h11
    · simpa [empiricalE2_apply] using h12
    · simpa [empiricalE2_apply, mul_comm] using h12
    · simpa [empiricalE2_apply] using h22
  have hE₂_det : IsUnit (empiricalE2 φ grid).det := by rw [hE₂]; norm_num [Matrix.det_fin_two]
  have hprop : empiricalE2 φ grid = (28 / 5 : ℝ) • reducedGramMatrix μ φ := by
    rw [hE₂, show reducedGramMatrix μ φ = 1 from reducedGramMatrix_probLegendreBasis 2]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hH₂ : lsGramMatrix φ grid =
      Matrix.of ![![4, 0, 4 * Real.sqrt 5 / 5], ![0, 28 / 5, 0],
        ![4 * Real.sqrt 5 / 5, 0, 28 / 5]] := by
    ext i j
    rcases (by fin_cases i <;> decide : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    rcases (by fin_cases j <;> decide : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp [lsGramMatrix_apply, φ]
    · simpa [lsGramMatrix_apply, show ∀ x, φ 0 x = 1 from probLegendreBasis_zero 2] using h01
    · simpa [lsGramMatrix_apply, show ∀ x, φ 0 x = 1 from probLegendreBasis_zero 2] using h02
    · simpa [lsGramMatrix_apply, show ∀ x, φ 0 x = 1 from probLegendreBasis_zero 2] using h01
    · simpa [lsGramMatrix_apply] using h11
    · simpa [lsGramMatrix_apply] using h12
    · simpa [lsGramMatrix_apply, show ∀ x, φ 0 x = 1 from probLegendreBasis_zero 2] using h02
    · simpa [lsGramMatrix_apply, mul_comm] using h12
    · simpa [lsGramMatrix_apply] using h22
  have hH₂_det : IsUnit (lsGramMatrix φ grid).det := by
    have hdet : (lsGramMatrix φ grid).det = 2688 / 25 := by
      rw [hH₂, Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(448 / 125) * hs5
    rw [hdet]; norm_num
  have hexact := constrainedLittleL2Coeff_momentExact μ le_rfl φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f memLp_procrustesSuboptTarget grid
    cholesky_mul_transpose_procrustesSuboptTarget
  refine ⟨by decide, hmono.injective, hIcc, hH₂_det, hE₂_det, by norm_num, hprop, hexact.1,
    hexact.2, fun F hmean hsec ↦ ?_⟩
  exact constrainedLittleL2Coeff_optimal_of_proportional μ le_rfl φ (probLegendreBasis_zero 2)
    (memLp_probLegendreBasis 2) (orth_probLegendreBasis 2)
    (basisGramDiag_probLegendreBasis_pos 2) f memLp_procrustesSuboptTarget grid
    cholesky_mul_transpose_procrustesSuboptTarget hprop F hmean hsec

end BenchmarkAndNonVacuity

end Papers.arxiv_2606_07912
