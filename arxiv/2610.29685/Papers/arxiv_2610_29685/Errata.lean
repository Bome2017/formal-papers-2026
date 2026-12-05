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

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2610_29685.AccuracyAndPriors
public import Papers.arxiv_2610_29685.BasisAndKernel
public import Papers.arxiv_2610_29685.ComplexityAndWitnesses
public import Papers.arxiv_2610_29685.EmulatorAndTuning
public import Papers.arxiv_2610_29685.ExactPriorIntegrals
public import Papers.arxiv_2610_29685.FourthMomentsAndKernel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Formalization Notes Counterexamples and Repaired Statements

Genuine-carrier counterexamples and sharp repaired identities for all mathematical statement
discrepancies identified in the compiled LaTeX source of Pratt, Savchuk, Erdogan, Kataria, Martin,
Jahan, and Viens, *Optimally Emulating Smooth Functions for Bayesian Analyses* (`arXiv:2610.29685`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Every counterexample satisfies all standing assumptions of the paper (`Λ > 0`, `σ_A > 0`,
`β > 0`, `θ_max > 0`, strictly positive-definite training covariance `B`, and non-degenerate
multi-point configurations in `EuclideanSpace ℝ (Fin N)`). See `README.md#formalization-notes`
for the full source correspondence.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory Real Filter TauCeti.Probability
open scoped MatrixOrder BigOperators InnerProductSpace Topology

namespace Papers.arxiv_2610_29685

/-! ### 1. Cholesky Prior, Multinomial Inner Product, Fourth Moment, Kernel, and Delta -/

section TheoryPart1Errata

/-- Counterexample for the Cholesky prior standardization statement (`smooth_theory.tex`): on
`EuclideanSpace ℝ (Fin 2)` with `μ = 0`, positive-definite covariance `S = 4 • I₂`, and
lower-triangular Cholesky factor `L = 2 • I₂` (`L * Lᵀ = S`), multiplying `θ - μ` by `L⁻¹`
yields `stdGaussian`, whereas multiplying by `L` yields `multivariateGaussian 0 (16 • I₂)`
(`gaussianPrior_cholesky_standardize`). -/
theorem erratum_cholesky_standardize_mul_vs_inv :
    let μ : EuclideanSpace ℝ (Fin 2) := 0
    let S : Matrix (Fin 2) (Fin 2) ℝ := (4 : ℝ) • 1
    let L : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    S.PosDef ∧ L.IsLowerTriangular ∧ (∀ i : Fin 2, 0 < L i i) ∧ L * Lᵀ = S ∧
      (multivariateGaussian μ S).map (fun θ ↦ L⁻¹.toEuclideanLin (θ - μ)) =
        stdGaussian (EuclideanSpace ℝ (Fin 2)) ∧
      (multivariateGaussian μ S).map (fun θ ↦ L.toEuclideanLin (θ - μ)) =
        multivariateGaussian 0 ((16 : ℝ) • 1) ∧
      (multivariateGaussian μ S).map (fun θ ↦ L.toEuclideanLin (θ - μ)) ≠
        stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  intro μ S L
  have hS : S.PosDef := Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 4)
  have hL_tri : L.IsLowerTriangular := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [L] at hij ⊢
  have hL_diag : ∀ i : Fin 2, 0 < L i i := fun i ↦ by
    fin_cases i <;> simp [L]
  have hLLt : L * Lᵀ = S := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hLinv : L⁻¹ = (2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  have hmap_inv : (multivariateGaussian μ S).map (fun θ ↦ L⁻¹.toEuclideanLin (θ - μ)) =
      stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
    have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ L⁻¹.toEuclideanLin (θ - μ)) =
        fun θ ↦ L⁻¹.toEuclideanLin θ + 0 := funext fun θ ↦ by simp [μ]
    have hcov : L⁻¹ * S * (L⁻¹)ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hLinv]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hS.posSemidef L⁻¹ 0]
    simp only [μ, map_zero, add_zero, hcov]
    exact multivariateGaussian_zero_one
  have hmap_mul : (multivariateGaussian μ S).map (fun θ ↦ L.toEuclideanLin (θ - μ)) =
      multivariateGaussian 0 ((16 : ℝ) • 1) := by
    have hfun : (fun θ : EuclideanSpace ℝ (Fin 2) ↦ L.toEuclideanLin (θ - μ)) =
        fun θ ↦ L.toEuclideanLin θ + 0 := funext fun θ ↦ by simp [μ]
    have hcov : L * S * Lᵀ = (16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L, S, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    rw [hfun, TauCeti.Probability.map_affine_multivariateGaussian μ hS.posSemidef L 0]
    simp only [μ, map_zero, add_zero, hcov]
  refine ⟨hS, hL_tri, hL_diag, hLLt, hmap_inv, hmap_mul, ?_⟩
  rw [hmap_mul, ← multivariateGaussian_zero_one]
  intro heq
  have h16 : Matrix.PosSemidef ((16 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) :=
    (Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 16)).posSemidef
  have hcov := congr_arg (fun ν ↦ TauCeti.covMatrix ν 0 0) heq
  simp only [TauCeti.Probability.covMatrix_multivariateGaussian 0 h16,
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hcov
  norm_num at hcov

/-- Counterexample for `eq:theta1dottheta2N` (`smooth_theory.tex:113`): for `N = 1`, odd `K = 1`,
and `θ_a = (1)`, `θ_b = (-1)`, `|⟪θ_a, θ_b⟫_ℝ|^1 = 1` differs from the multinomial sum
`(⟪θ_a, θ_b⟫_ℝ)^1 = -1` (`inner_pow_eq_sum_piAntidiag`). -/
theorem erratum_inner_pow_abs_odd :
    let θa : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let θb : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1]
    |(⟪θa, θb⟫_ℝ)| ^ (1 : ℕ) = 1 ∧
      (∑ n ∈ (Finset.univ : Finset (Fin 1)).piAntidiag 1,
        (Nat.multinomial Finset.univ n : ℝ) * ∏ i : Fin 1, (θa i * θb i) ^ n i) = -1 ∧
      |(⟪θa, θb⟫_ℝ)| ^ (1 : ℕ) ≠
        ∑ n ∈ (Finset.univ : Finset (Fin 1)).piAntidiag 1,
          (Nat.multinomial Finset.univ n : ℝ) * ∏ i : Fin 1, (θa i * θb i) ^ n i := by
  intro θa θb
  have hdot : ⟪θa, θb⟫_ℝ = -1 := by simp [θa, θb, PiLp.inner_apply, RCLike.inner_apply]
  have hrhs : (∑ n ∈ (Finset.univ : Finset (Fin 1)).piAntidiag 1,
      (Nat.multinomial Finset.univ n : ℝ) * ∏ i : Fin 1, (θa i * θb i) ^ n i) = -1 := by
    rw [← inner_pow_eq_sum_piAntidiag 1 1 θa θb, hdot, pow_one]
  rw [hrhs, hdot]; norm_num

/-- Counterexample for the non-Gaussian fourth-moment formula (`smooth_theory.tex:196-197`):
(1) at `σ_A = 1`, `κ = -2`, `Λ = 2`, `θ₁ = 2` on `rademacherCoeffMeasure 1`, omitting `Λ^{-4n}`
turns `∑_k (θ₁/Λ)^{4k} / (k!)^2` into `∑_k θ₁^{4k} / (k!)^2`, making the literal formula strictly
negative while the true `Kmax → ∞` limit is nonnegative; (2) at `σ_A = 2`, `κ = -32`, `Λ = 2`,
`θ = 0` under scaled i.i.d. Rademacher coefficients `2 * ω n`, `E[Y(0)^4] = 16 = 3 σ_A^4 + κ`,
disagreeing with `3 σ_A^2 + κ = -20`. -/
theorem erratum_nonGaussian_fourth_moment_formula :
    let θ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • EuclideanSpace.single 0 1
    let L_true : ℝ := 3 * (1 : ℝ) ^ 4 + (-2) * Real.exp (-2 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2) *
      ∑' k : ℕ, ((2 : ℝ) / 2) ^ (4 * k) / (k.factorial : ℝ) ^ 2
    let L_lit : ℝ := 3 * (1 : ℝ) ^ 2 + (-2) * Real.exp (-2 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2) *
      ∑' k : ℕ, (2 : ℝ) ^ (4 * k) / (k.factorial : ℝ) ^ 2
    Tendsto (fun Kmax ↦ ∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 ω θ ^ 4
        ∂rademacherCoeffMeasure 1) atTop (𝓝 L_true) ∧
      0 ≤ L_true ∧ L_lit < 0 ∧ L_true ≠ L_lit ∧
      ∀ Kmax : ℕ,
        (∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 (fun n ↦ 2 * ω n) 0 ^ 4
            ∂rademacherCoeffMeasure 1) = 3 * (2 : ℝ) ^ 4 + (-32) ∧
          (∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 (fun n ↦ 2 * ω n) 0 ^ 4
              ∂rademacherCoeffMeasure 1) ≠ 3 * (2 : ℝ) ^ 2 + (-32) := by
  intro θ L_true L_lit
  have hsum1 : Summable fun k : ℕ ↦ ((2 : ℝ) / 2) ^ (4 * k) / (k.factorial : ℝ) ^ 2 := by
    refine (Real.summable_pow_div_factorial 1).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    rw [div_self two_ne_zero, one_pow, one_pow, one_div, one_div,
      inv_le_inv₀ (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) 2)
        (Nat.cast_pos.mpr (Nat.factorial_pos k))]
    have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    nlinarith
  have hlim : Tendsto (fun Kmax ↦ ∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 ω θ ^ 4
      ∂rademacherCoeffMeasure 1) atTop (𝓝 L_true) := by
    have heq : (fun Kmax ↦ ∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 ω θ ^ 4
          ∂rademacherCoeffMeasure 1) =
        fun Kmax ↦ 3 * truncatedCovKernel 1 Kmax 2 θ θ ^ 2 -
          2 * Real.exp (-2 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2) *
            ∑ k ∈ Finset.range (Kmax + 1), ((2 : ℝ) / 2) ^ (4 * k) / (k.factorial : ℝ) ^ 2 :=
      funext fun Kmax ↦ (fourth_moment_rademacher_axis_ne_at_zero le_rfl Kmax two_ne_zero
        two_ne_zero).1
    rw [heq]
    have hk : Tendsto (fun Kmax ↦ truncatedCovKernel 1 Kmax 2 θ θ) atTop
        (𝓝 (gaussianKernel 2 θ θ)) := tendsto_truncatedCovKernel 1 two_ne_zero θ θ
    rw [gaussianKernel_self] at hk
    have h1 := (tendsto_const_nhds (x := (3 : ℝ))).mul (hk.pow 2)
    have h2 := (tendsto_const_nhds (x := 2 * Real.exp (-2 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2))).mul
      (hsum1.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
    simpa [L_true, sub_eq_add_neg, neg_mul] using h1.sub h2
  have hLtrue_nonneg : 0 ≤ L_true := ge_of_tendsto hlim (Eventually.of_forall fun Kmax ↦
    integral_nonneg fun ω ↦ by positivity)
  have hsum2 : Summable fun k : ℕ ↦ (2 : ℝ) ^ (4 * k) / (k.factorial : ℝ) ^ 2 := by
    refine (Real.summable_pow_div_factorial 16).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
    have hpow : (2 : ℝ) ^ (4 * k) = (16 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have hfac : (1 : ℝ) ≤ (k.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos k)
    have hsq : (k.factorial : ℝ) ≤ (k.factorial : ℝ) ^ 2 := by nlinarith
    rw [hpow]; exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr
      (Nat.factorial_pos k)) hsq
  have hpart : (81 : ℝ) ≤ ∑' k : ℕ, (2 : ℝ) ^ (4 * k) / (k.factorial : ℝ) ^ 2 := by
    have hle := Summable.sum_le_tsum (Finset.range 3) (fun k _ ↦ by positivity) hsum2
    have hs : ∑ k ∈ Finset.range 3, (2 : ℝ) ^ (4 * k) / (k.factorial : ℝ) ^ 2 = 81 := by
      simp [Finset.sum_range_succ, Nat.factorial]; norm_num
    linarith
  have hexp2 : Real.exp (2 : ℝ) < 9 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hLlit_neg : L_lit < 0 := by
    have hexp_eq : Real.exp (-2 * (2 : ℝ) ^ 2 / (2 : ℝ) ^ 2) = (Real.exp 2)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    dsimp only [L_lit]; rw [hexp_eq]
    have hinv : (9 : ℝ)⁻¹ < (Real.exp 2)⁻¹ :=
      inv_strictAnti₀ (Real.exp_pos 2) hexp2
    nlinarith [hpart]
  refine ⟨hlim, hLtrue_nonneg, hLlit_neg, by linarith, fun Kmax ↦ ?_⟩
  have hzero : ∀ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 (fun n ↦ 2 * ω n) 0 = 2 * ω 0 := by
    intro ω; rw [polyEmulator_def, Finset.sum_eq_single (0 : Fin 1 → ℕ)]
    · simp [mathcalT_def]
    · intro n _ hn0
      have hi : n 0 ≠ 0 := fun h ↦ hn0 (funext fun i ↦ by fin_cases i; exact h)
      simp [mathcalT_def, zero_pow hi]
    · intro hmem; exact absurd (mem_polyMultiIndices.mpr (by simp)) hmem
  have hint0 : (∫ ω : (Fin 1 → ℕ) → ℝ, polyEmulator 1 Kmax 2 (fun n ↦ 2 * ω n) 0 ^ 4
      ∂rademacherCoeffMeasure 1) = 16 := by
    simp_rw [hzero, mul_pow, integral_const_mul]
    have hmap : (rademacherCoeffMeasure 1).map (fun ω : (Fin 1 → ℕ) → ℝ ↦ ω 0) =
        TauCeti.Probability.rademacherMeasure :=
      Measure.infinitePi_map_eval _ 0
    have hr4 : (∫ ω : (Fin 1 → ℕ) → ℝ, ω 0 ^ 4 ∂rademacherCoeffMeasure 1) = 1 := by
      have hint : ∫ y : ℝ, y ^ 4 ∂(rademacherCoeffMeasure 1).map (fun ω ↦ ω 0) =
          ∫ ω : (Fin 1 → ℕ) → ℝ, ω 0 ^ 4 ∂rademacherCoeffMeasure 1 :=
        integral_map (measurable_pi_apply 0).aemeasurable (continuous_pow 4).aestronglyMeasurable
      rw [← hint, hmap, TauCeti.Probability.integral_pow_rademacherMeasure]
      simp [(by decide : Even 4)]
    rw [hr4]; norm_num
  rw [hint0]; constructor <;> norm_num

/-- Counterexample for `eq:GPform` (`smooth_theory.tex:207-209`) at `α = 2`: placing `-` inside
`(-‖θ₁ - θ₂‖² / (2 Λ²))²` produces an unbounded kernel (`> 1` off-diagonal), and both
`gpPowerKernelLiteral 2 Λ` and `gpPowerKernel 2 Λ` fail positive semidefiniteness for all
`N ≥ 1` and `Λ ≠ 0`. -/
theorem erratum_gpPowerKernel_two_not_posSemidef (N : ℕ) (hN : 1 ≤ N) {Λ : ℝ} (hΛ : Λ ≠ 0) :
    ¬ Matrix.PosSemidef (gpPowerKernelLiteral 2 Λ (N := N)) ∧
      ¬ Matrix.PosSemidef (gpPowerKernel 2 Λ (N := N)) ∧
      1 < gpPowerKernelLiteral 2 Λ 0 (Λ • EuclideanSpace.single ⟨0, hN⟩ 1) := by
  refine ⟨not_posSemidef_gpPowerKernelLiteral_two hN hΛ, not_posSemidef_gpPowerKernel_two hN hΛ, ?_⟩
  have hsn : ‖EuclideanSpace.single (⟨0, hN⟩ : Fin N) (1 : ℝ)‖ = 1 := by simp
  rw [gpPowerKernelLiteral_def, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hsn, mul_one,
    sq_abs, Real.one_lt_exp_iff]
  have h1 : (-Λ ^ 2 / (2 * Λ ^ 2)) ^ 2 = (1 / 4 : ℝ) := by field_simp [hΛ]; norm_num
  rw [h1]; norm_num

/-- Counterexample for `smooth_theory.tex:254` (`eq:deltareplace1`): as the noise scale `v → ∞`,
the Gaussian density `multivariateGaussianPDFReal 0 (v • 1)` vanishes identically (`→ 0`) rather
than approximating a Dirac delta, whereas as `v → 0⁺` it peaks at `0`, vanishes off `0`, and
converges weakly to `Measure.dirac 0` against every bounded continuous test function. -/
theorem erratum_delta_limit_infinity_vs_zero {M : ℕ} (hM : 1 ≤ M) :
    (∀ z : EuclideanSpace ℝ (Fin M),
        Tendsto (fun v : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
            (v • (1 : Matrix (Fin M) (Fin M) ℝ)) z) atTop (𝓝 0)) ∧
      Tendsto (fun v : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
          (v • (1 : Matrix (Fin M) (Fin M) ℝ)) 0) (𝓝[>] 0) atTop ∧
      (∀ z : EuclideanSpace ℝ (Fin M), z ≠ 0 →
        Tendsto (fun v : ℝ ↦ TauCeti.Probability.multivariateGaussianPDFReal 0
            (v • (1 : Matrix (Fin M) (Fin M) ℝ)) z) (𝓝[>] 0) (𝓝 0)) ∧
      ∀ (f : EuclideanSpace ℝ (Fin M) → ℝ), Continuous f → (∃ C : ℝ, ∀ x, |f x| ≤ C) →
        Tendsto (fun v : ℝ ↦ ∫ x, f x ∂multivariateGaussian 0 (v • (1 : Matrix (Fin M) (Fin M) ℝ)))
          (𝓝[>] 0) (𝓝 (f 0)) := by
  have hpdf : ∀ {v : ℝ}, 0 < v → ∀ z : EuclideanSpace ℝ (Fin M),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (v • (1 : Matrix (Fin M) (Fin M) ℝ)) z =
        (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-(M : ℝ) / 2) *
          Real.exp (-‖z‖ ^ 2 / (2 * v)) := by
    intro v hv z
    rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    dsimp only
    rw [Fintype.card_fin, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
      ← Real.rpow_natCast v M, ← Real.rpow_mul hv.le, sub_zero]
    have hinv : (v • (1 : Matrix (Fin M) (Fin M) ℝ))⁻¹ = v⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hv.ne', one_smul,
        Matrix.mul_one]
    have hin : ⟪z, (v⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ)).toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 / v := by
      have hl : (v⁻¹ • (1 : Matrix (Fin M) (Fin M) ℝ)).toEuclideanLin z = v⁻¹ • z := by
        ext i; simp [Matrix.toEuclideanLin]
      rw [hl, real_inner_smul_right, real_inner_self_eq_norm_sq]; ring
    rw [hinv, hin]; congr 1
    · congr 2; ring
    · congr 1; ring
  have hM_neg : -(M : ℝ) / 2 < 0 := by
    have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega); linarith
  refine ⟨fun z ↦ ?_, ?_, fun z hz ↦ ?_, fun f hfC ⟨C, hfB⟩ ↦ ?_⟩
  · have hbound : ∀ᶠ v : ℝ in atTop, TauCeti.Probability.multivariateGaussianPDFReal 0
        (v • (1 : Matrix (Fin M) (Fin M) ℝ)) z ≤
        (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-((M : ℝ) / 2)) :=
      (eventually_gt_atTop (0 : ℝ)).mono fun v hv ↦ by
        rw [hpdf hv z, neg_div]
        have hexp1 : Real.exp (-‖z‖ ^ 2 / (2 * v)) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        exact mul_le_of_le_one_right (by positivity) hexp1
    have hzero : Tendsto (fun v : ℝ ↦ (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-((M : ℝ) / 2)))
        atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul
        (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < (M : ℝ) / 2))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) hbound
  · have hev : ∀ᶠ v : ℝ in 𝓝[>] 0, TauCeti.Probability.multivariateGaussianPDFReal 0
        (v • (1 : Matrix (Fin M) (Fin M) ℝ)) 0 =
        (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-(M : ℝ) / 2) :=
      eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ by
        rw [hpdf hv 0]; simp
    have hpow : Tendsto (fun v : ℝ ↦ v ^ (-(M : ℝ) / 2)) (𝓝[>] 0) atTop := by
      have h1 : Tendsto (fun v : ℝ ↦ (v⁻¹) ^ ((M : ℝ) / 2)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (by linarith [hM_neg] : 0 < (M : ℝ) / 2)).comp
          tendsto_inv_nhdsGT_zero
      refine h1.congr' (eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ ?_)
      rw [Real.inv_rpow hv.le, ← Real.rpow_neg hv.le]; congr 1; ring
    have hmul : Tendsto (fun v : ℝ ↦ (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-(M : ℝ) / 2))
        (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (by positivity) _) hpow
    exact hmul.congr' (hev.mono fun _ h ↦ h.symm)
  · let c : ℝ := ‖z‖ ^ 2 / 2
    have hc : 0 < c := div_pos (sq_pos_of_pos (norm_pos_iff.mpr hz)) two_pos
    have hinv_top : Tendsto (fun v : ℝ ↦ c * v⁻¹) (𝓝[>] 0) atTop :=
      Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero
    have hpoly : Tendsto (fun t : ℝ ↦ t ^ M * Real.exp (-t)) atTop (𝓝 0) := by
      simpa [neg_mul, one_mul] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero M
    have hcomp : Tendsto (fun v : ℝ ↦ (2 * Real.pi) ^ (-(M : ℝ) / 2) * c ^ (-(M : ℝ)) *
        ((c * v⁻¹) ^ M * Real.exp (-(c * v⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (hpoly.comp hinv_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hcomp
      (Eventually.of_forall fun _ ↦
        TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _) ?_
    have h01 : ∀ᶠ v : ℝ in 𝓝[>] 0, v ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [h01] with v hv
    have hv0 : 0 < v := hv.1
    have hv1 : v ≤ 1 := hv.2.le
    rw [hpdf hv0 z]
    have hpow_le : v ^ (-(M : ℝ) / 2) ≤ (v⁻¹) ^ M := by
      rw [← Real.rpow_natCast (v⁻¹) M, Real.inv_rpow hv0.le, ← Real.rpow_neg hv0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hv0 hv1 (by
        have : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega); linarith)
    have hscale : c ^ (-(M : ℝ)) * (c * v⁻¹) ^ M = (v⁻¹) ^ M := by
      rw [mul_pow, ← Real.rpow_natCast c M, ← mul_assoc, ← Real.rpow_add hc,
        neg_add_cancel, Real.rpow_zero, one_mul]
    have hexp_eq : -‖z‖ ^ 2 / (2 * v) = -(c * v⁻¹) := by dsimp only [c]; ring
    rw [hexp_eq]
    calc (2 * Real.pi) ^ (-(M : ℝ) / 2) * v ^ (-(M : ℝ) / 2) * Real.exp (-(c * v⁻¹))
        ≤ (2 * Real.pi) ^ (-(M : ℝ) / 2) * (v⁻¹) ^ M * Real.exp (-(c * v⁻¹)) := by
          gcongr
      _ = (2 * Real.pi) ^ (-(M : ℝ) / 2) * c ^ (-(M : ℝ)) *
          ((c * v⁻¹) ^ M * Real.exp (-(c * v⁻¹))) := by rw [← hscale]; ring
  · have hmap : ∀ᶠ v : ℝ in 𝓝[>] 0,
        (∫ x, f x ∂multivariateGaussian 0 (v • (1 : Matrix (Fin M) (Fin M) ℝ))) =
          ∫ u, f (√v • u) ∂stdGaussian (EuclideanSpace ℝ (Fin M)) :=
      eventually_nhdsWithin_of_forall fun v (hv : 0 < v) ↦ by
        have heqm : (stdGaussian (EuclideanSpace ℝ (Fin M))).map (fun u ↦ √v • u) =
            multivariateGaussian 0 (v • (1 : Matrix (Fin M) (Fin M) ℝ)) := by
          have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin M))
            Matrix.PosSemidef.one 0 (√v)
          simpa [multivariateGaussian_zero_one, Real.sq_sqrt hv.le] using h
        rw [← heqm, integral_map (by fun_prop) hfC.aestronglyMeasurable]
    have hdct : Tendsto (fun v : ℝ ↦ ∫ u, f (√v • u) ∂stdGaussian (EuclideanSpace ℝ (Fin M)))
        (𝓝[>] 0) (𝓝 (∫ _u, f 0 ∂stdGaussian (EuclideanSpace ℝ (Fin M)))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (Eventually.of_forall fun v ↦
          (hfC.comp (by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin M) ↦
            √v • u)).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun u ↦ by
          simpa [Real.norm_eq_abs] using hfB _)
        (integrable_const C) (Eventually.of_forall fun u ↦ ?_)
      have h0 : Tendsto (fun v : ℝ ↦ √v • u) (𝓝[>] 0) (𝓝 (0 : EuclideanSpace ℝ (Fin M))) := by
        simpa [zero_smul] using ((Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds).smul
          (tendsto_const_nhds (x := u))
      exact (hfC.tendsto 0).comp h0
    have hconst : (∫ _u, f 0 ∂stdGaussian (EuclideanSpace ℝ (Fin M))) = f 0 := by
      simp [integral_const, MeasureTheory.measureReal_def, measure_univ]
    exact (hconst ▸ hdct).congr' (hmap.mono fun _ h ↦ h.symm)

end TheoryPart1Errata

/-! ### 2. Section 2: Unnormalized Likelihood vs Unit Integral and Profile MLE Exponent -/

section LikelihoodErrata

/-- Literal formula for `Z(σ_A², Λ)` from `eq:netexactprob`, `eq:ZofSigmaALambda`, and `eq:summary`
(`smooth_theory.tex`), missing the `(2π)^{-N_train / 2}` normalization prefactor. -/
def literalLikelihood {M : ℕ} (σASq : ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  σASq ^ (-(M : ℝ) / 2) * (B.det) ^ (-(1 / 2 : ℝ)) *
    Real.exp (-(1 / (2 * σASq)) * dotProduct y (B⁻¹.mulVec y))

/-- Definitional unfolding of `literalLikelihood`. -/
theorem literalLikelihood_def {M : ℕ} (σASq : ℝ) (B : Matrix (Fin M) (Fin M) ℝ)
    (y : Fin M → ℝ) :
    literalLikelihood σASq B y = σASq ^ (-(M : ℝ) / 2) * (B.det) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(1 / (2 * σASq)) * dotProduct y (B⁻¹.mulVec y)) := rfl

/-- Counterexample: `literalLikelihood` integrates to `(2π)^{1/2} ≠ 1` on `M = 1`, `B = I₁`,
`σ_A = 1`, contradicting `eq:Znorm` (`∫ Z dy = 1`). -/
theorem erratum_literalLikelihood_integral_ne_one :
    ∫ y : Fin 1 → ℝ, literalLikelihood 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) y = √(2 * Real.pi) ∧
      ∫ y : Fin 1 → ℝ, literalLikelihood 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) y ≠ 1 := by
  have hint : ∫ y : Fin 1 → ℝ, literalLikelihood 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) y =
      √(2 * Real.pi) := by
    have heq : (fun y : Fin 1 → ℝ ↦ literalLikelihood 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) y) =
        fun y ↦ √(2 * Real.pi) *
          normalizedDataLikelihood 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) y 1 := by
      ext y
      simp only [literalLikelihood_def, normalizedDataLikelihood_def, marginalLikelihood_def,
        Nat.cast_one, Matrix.det_one, inv_one, Matrix.one_mulVec, Real.one_rpow, one_mul]
      have hpos : 0 < (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
      have hsq : √(2 * Real.pi) = (2 * Real.pi) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      rw [show (-(1 : ℝ) / 2) = -(1 / 2 : ℝ) by ring, hsq, Real.rpow_neg (by positivity),
        inv_eq_one_div, ← mul_assoc, mul_one_div, div_self hpos.ne', one_mul]
      congr 1; ring
    rw [heq, integral_const_mul,
      integral_normalizedDataLikelihood_eq_one Matrix.PosDef.one (by norm_num), mul_one]
  refine ⟨hint, ?_⟩; rw [hint]
  have hlt : (1 : ℝ) < √(2 * Real.pi) := Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  exact hlt.ne'

/-- Counterexample for `eq:summary` (`smooth_theory.tex`): on the genuine 2-point training
configuration `θ_pts = ![0, 1]`, `Λ = 1`, `Δ = 0`, `B = covMatrixB θ_pts 1 0`, and `y = ![1, 1]`,
at the profile MLE `σ_A² = profileSigmaASqMLE B y` (`σ_A = √σ_A²`), the exponential factor in
`marginalLikelihood` and `normalizedDataLikelihood` is `exp (-1)` (`exp (-N_train / 2)`),
strictly disagreeing with `exp (-1 / 4)` (`exp (-1 / (2 N_train))`). -/
theorem erratum_summary_profile_mle_exponent :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := covMatrixB θ_pts 1 0
    let y : Fin 2 → ℝ := ![1, 1]
    let σASq : ℝ := profileSigmaASqMLE B y
    let σA : ℝ := √σASq
    Function.Injective θ_pts ∧ B.PosDef ∧ 0 < σASq ∧ 0 < σA ∧
      marginalLikelihood 2 B y σASq =
        σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-1) ∧
      marginalLikelihood 2 B y σASq ≠
        σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) ∧
      normalizedDataLikelihood 2 B y σASq ≠
        (2 * Real.pi) ^ (-1 : ℝ) * σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(1 / 4 : ℝ)) := by
  intro θ_pts B y σASq σA
  have hθ : Function.Injective θ_pts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ_pts] at hij ⊢
  have hB : B.PosDef := posDef_covMatrixB hθ one_ne_zero Matrix.PosSemidef.zero
  have hy : y ≠ 0 := fun h ↦ by
    have h0 := congr_fun h 0; simp [y] at h0
  have hσASq : 0 < σASq := profileSigmaASqMLE_pos (by decide) hB hy
  have hσA : 0 < σA := Real.sqrt_pos.mpr hσASq
  have hq : 0 < y ⬝ᵥ (B⁻¹ *ᵥ y) := hB.inv.dotProduct_mulVec_pos hy
  have hpow : σASq ^ (-((2 : ℕ) : ℝ) / 2) = σA ^ (-(2 : ℝ)) := by
    have hsq : σASq = σA ^ (2 : ℝ) := by
      rw [Real.rpow_two]; exact (Real.sq_sqrt hσASq.le).symm
    rw [hsq, ← Real.rpow_mul hσA.le]
    congr 1; norm_num
  have hmarg : marginalLikelihood 2 B y σASq =
      σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-1) := by
    rw [show σASq = profileSigmaASqMLE B y from rfl,
      marginalLikelihood_at_profileMLE (by decide) B hq,
      show profileSigmaASqMLE B y = σASq from rfl, hpow]
    congr 1; norm_num
  have hmarg_ne : marginalLikelihood 2 B y σASq ≠
      σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) * Real.exp (-(1 / 4 : ℝ)) := by
    rw [hmarg]
    intro heq
    have hc : σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) ≠ 0 :=
      (mul_pos (Real.rpow_pos_of_pos hσA _) (Real.rpow_pos_of_pos hB.det_pos _)).ne'
    have hexp := Real.exp_injective (mul_left_cancel₀ hc heq)
    linarith
  have hnorm_ne : normalizedDataLikelihood 2 B y σASq ≠
      (2 * Real.pi) ^ (-1 : ℝ) * σA ^ (-(2 : ℝ)) * B.det ^ (-(1 / 2 : ℝ)) *
        Real.exp (-(1 / 4 : ℝ)) := by
    rw [normalizedDataLikelihood_def, show -((2 : ℕ) : ℝ) / 2 = (-1 : ℝ) by norm_num]
    intro heq
    have h2pi : (2 * Real.pi) ^ (-1 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    refine hmarg_ne (mul_left_cancel₀ h2pi ?_)
    linarith
  exact ⟨hθ, hB, hσASq, hσA, hmarg, hmarg_ne, hnorm_ne⟩

end LikelihoodErrata

/-! ### 3. Mean Kernel Index, Hyperparameter Covariance, Total Variance, and Hessian Signs -/

section HessianAndMeanErrata

private lemma twoPt_unit_hessian_data
    {θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    (hθ_def : θ_pts = ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]])
    {y : Fin 2 → ℝ} (hy_def : y = ![1, 1])
    {B B' B'' : Matrix (Fin 2) (Fin 2) ℝ}
    (hB_def : B = covMatrixB θ_pts 1 0)
    (hB'_def : B' = covMatrixBDeriv θ_pts 1)
    (hB''_def : B'' = covMatrixBSecondDeriv θ_pts 1)
    {e : ℝ} (he_def : e = Real.exp (-(1 / 2 : ℝ))) :
    Function.Injective θ_pts ∧ B.PosDef ∧ 0 < e ∧ e < 1 ∧ 0 < 1 - e ^ 2 ∧
      B = (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else e) ∧
      B' = (Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else e) ∧
      B'' = B' ∧
      B⁻¹ = (1 - e ^ 2)⁻¹ • (Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -e) ∧
      B⁻¹ *ᵥ y = (1 + e)⁻¹ • y ∧
      (B⁻¹ * B' * B⁻¹) *ᵥ y = (e * (1 + e)⁻¹ ^ 2) • y ∧
      (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ y = (e ^ 2 * (1 + e)⁻¹ ^ 3) • y ∧
      dotProduct y y = 2 := by
  subst hθ_def hy_def hB_def hB'_def hB''_def he_def
  let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) := ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
  let y : Fin 2 → ℝ := ![1, 1]
  let B := covMatrixB θ_pts 1 0
  let B' := covMatrixBDeriv θ_pts 1
  let B'' := covMatrixBSecondDeriv θ_pts 1
  let e : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hθ : Function.Injective θ_pts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ_pts] at hij ⊢
  have hB : B.PosDef := posDef_covMatrixB hθ one_ne_zero Matrix.PosSemidef.zero
  have he_pos : 0 < e := Real.exp_pos _
  have he_lt : e < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdet_pos : 0 < 1 - e ^ 2 := sub_pos.mpr (pow_lt_one₀ he_pos.le he_lt (by norm_num))
  have hB_eq : B = Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else e := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, covMatrixB_def, covMatrixC0_def, gaussianKernel_def, θ_pts,
        EuclideanSpace.real_norm_sq_eq, e] <;> norm_num
  have hB'_eq : B' = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else e := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [B', covMatrixBDeriv_def, gaussianKernel_def, θ_pts,
        EuclideanSpace.real_norm_sq_eq, e] <;> norm_num
  have hB''_eq : B'' = B' := by
    have hn01 : ‖θ_pts 0 - θ_pts 1‖ ^ 2 = 1 := by
      simp [θ_pts, EuclideanSpace.real_norm_sq_eq]
    have hn10 : ‖θ_pts 1 - θ_pts 0‖ ^ 2 = 1 := by rw [norm_sub_rev, hn01]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [B'', B', covMatrixBSecondDeriv_apply, covMatrixBDeriv_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue]
    · simp [sub_self]
    · rw [show ‖θ_pts 0 - θ_pts 1‖ ^ 4 = (‖θ_pts 0 - θ_pts 1‖ ^ 2) ^ 2 by ring, hn01]; norm_num
    · rw [show ‖θ_pts 1 - θ_pts 0‖ ^ 4 = (‖θ_pts 1 - θ_pts 0‖ ^ 2) ^ 2 by ring, hn10]; norm_num
    · simp [sub_self]
  have hBinv_eq : B⁻¹ = (1 - e ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else -e := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hdet_pos.ne'] <;> ring
  have hBinvy : B⁻¹ *ᵥ y = (1 + e)⁻¹ • y := by
    rw [hBinv_eq, Matrix.smul_mulVec]
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    ext i; fin_cases i <;>
      simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.of_apply, y, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, ↓reduceIte, h01, h10] <;>
      · rw [show 1 - e ^ 2 = (1 - e) * (1 + e) by ring]; field_simp [he_lt.ne']; ring
  have hB'y : B' *ᵥ y = e • y := by
    rw [hB'_eq]; ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y]
  have hM1y : (B⁻¹ * B' * B⁻¹) *ᵥ y = (e * (1 + e)⁻¹ ^ 2) • y := by
    rw [← Matrix.mulVec_mulVec, hBinvy, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, hB'y,
      Matrix.mulVec_smul, hBinvy, smul_smul, smul_smul]
    congr 1; ring
  have hM2y : (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ y = (e ^ 2 * (1 + e)⁻¹ ^ 3) • y := by
    rw [show B⁻¹ * B' * B⁻¹ * B' * B⁻¹ = (B⁻¹ * B') * (B⁻¹ * B' * B⁻¹) by
        simp only [Matrix.mul_assoc], ← Matrix.mulVec_mulVec, hM1y, Matrix.mulVec_smul,
      ← Matrix.mulVec_mulVec, hB'y, Matrix.mulVec_smul, hBinvy, smul_smul, smul_smul]
    congr 1; ring
  have hyy : dotProduct y y = 2 := by simp [y, dotProduct, Fin.sum_univ_two]; norm_num
  exact ⟨hθ, hB, he_pos, he_lt, hdet_pos, hB_eq, hB'_eq, hB''_eq, hBinv_eq, hBinvy, hM1y, hM2y,
    hyy⟩

/-- Literal formula on `smooth_theory.tex:363` writing `C_0(θ_b, θ_a)` in place of
`C_0(θ_a, θ)`. -/
def literalEmulatorMeanLine363 {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ : ℝ)
    (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) : ℝ :=
  ∑ a, ∑ b, y a * B⁻¹ a b * gaussianKernel Λ (θ_pts b) (θ_pts a)

/-- Definitional unfolding of `literalEmulatorMeanLine363`. -/
theorem literalEmulatorMeanLine363_def {N M : ℕ} (θ_pts : Fin M → EuclideanSpace ℝ (Fin N))
    (Λ : ℝ) (B : Matrix (Fin M) (Fin M) ℝ) (y : Fin M → ℝ) :
    literalEmulatorMeanLine363 θ_pts Λ B y =
      ∑ a, ∑ b, y a * B⁻¹ a b * gaussianKernel Λ (θ_pts b) (θ_pts a) := rfl

/-- Counterexample for `smooth_theory.tex:363`: on `θ_pts = ![0, 1]`, `Λ = 1`, `Δ = 0`,
`y = ![1, 1]`, `literalEmulatorMeanLine363` is `2` (independent of `θ`), whereas
`emulatorMean θ_pts 1 B y (θ_pts 0) = 1`. -/
theorem erratum_emulatorMean_line363_indep :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let B := covMatrixB θ_pts 1 0
    let y : Fin 2 → ℝ := ![1, 1]
    Function.Injective θ_pts ∧ B.PosDef ∧
      literalEmulatorMeanLine363 θ_pts 1 B y = 2 ∧
      emulatorMean θ_pts 1 B y (θ_pts 0) = 1 ∧
      literalEmulatorMeanLine363 θ_pts 1 B y ≠ emulatorMean θ_pts 1 B y (θ_pts 0) := by
  intro θ_pts B y
  let e : ℝ := Real.exp (-(1 / 2 : ℝ))
  obtain ⟨hθ, hB, _, _, hdet_pos, _, _, _, hBinv_eq, _, _, _, _⟩ :=
    twoPt_unit_hessian_data rfl rfl (B := B) rfl (B' := covMatrixBDeriv θ_pts 1) rfl
      (B'' := covMatrixBSecondDeriv θ_pts 1) rfl (e := e) rfl
  have hlit : literalEmulatorMeanLine363 θ_pts 1 B y = 2 := by
    rw [literalEmulatorMeanLine363_def, hBinv_eq]
    simp only [Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, y,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, Fin.isValue]
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp only [↓reduceIte, h01, h10]
    have hk00 : gaussianKernel 1 (θ_pts 0) (θ_pts 0) = 1 := gaussianKernel_self 1 _
    have hk11 : gaussianKernel 1 (θ_pts 1) (θ_pts 1) = 1 := gaussianKernel_self 1 _
    have hk01 : gaussianKernel 1 (θ_pts 0) (θ_pts 1) = e := by
      simp [gaussianKernel_def, θ_pts, EuclideanSpace.real_norm_sq_eq, e]; norm_num
    have hk10 : gaussianKernel 1 (θ_pts 1) (θ_pts 0) = e := by
      rw [gaussianKernel_symm]; exact hk01
    rw [hk00, hk11, hk01, hk10]; field_simp [hdet_pos.ne']; ring
  have heval : emulatorMean θ_pts 1 B y (θ_pts 0) = 1 := by
    have hdet : (covMatrixC0 θ_pts 1).det ≠ 0 := by
      rw [← covMatrixB_zero_noise θ_pts 1]; exact hB.det_pos.ne'
    simpa [B, covMatrixB_zero_noise, y] using emulatorMean_train_eq θ_pts 1 hdet y 0
  refine ⟨hθ, hB, hlit, heval, by linarith⟩

/-- Counterexample for `eq:Walphabetaalt` (`smooth_theory.tex`): on the genuine 2-point
configuration `θ_pts = ![0, 1]`, `Λ = 1`, `σ_A = 1`, `Δ = 0`, and `y = ![1, 1]`, the negated
log-likelihood Hessian `WInv = negHessianLogZ B B' B'' y 1 1` (`-∇² ln Z`) is invertible,
satisfies `WInv * WInv⁻¹ = 1`, and strictly differs from its inverse `W = WInv⁻¹` both as a
matrix and in its `(1, 1)` hyperparameter variance entry `hyperparamVarLambda WInv`. -/
theorem erratum_walphabetaalt_missing_inv :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let B := covMatrixB θ_pts 1 0
    let B' := covMatrixBDeriv θ_pts 1
    let B'' := covMatrixBSecondDeriv θ_pts 1
    let y : Fin 2 → ℝ := ![1, 1]
    let WInv := negHessianLogZ B B' B'' y 1 1
    Function.Injective θ_pts ∧ B.PosDef ∧ WInv.det ≠ 0 ∧ WInv * WInv⁻¹ = 1 ∧
      WInv ≠ WInv⁻¹ ∧ WInv 1 1 ≠ hyperparamVarLambda WInv := by
  intro θ_pts B B' B'' y WInv
  let e : ℝ := Real.exp (-(1 / 2 : ℝ))
  obtain ⟨hθ, hB, he_pos, _, hdet_pos, _, hB'_eq, hB''_eq, hBinv_eq, hBinvy, hM1y, hM2y, hyy⟩ :=
    twoPt_unit_hessian_data rfl rfl (B := B) rfl (B' := B') rfl (B'' := B'') rfl (e := e) rfl
  have hsq_exp : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hexp_half_gt : (8 / 5 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have h1 : (8 / 5 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
      rw [hsq_exp]; linarith [Real.exp_one_gt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_half_lt : Real.exp (1 / 2 : ℝ) < 5 / 3 := by
    have h1 : Real.exp (1 / 2 : ℝ) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
      rw [hsq_exp]; linarith [Real.exp_one_lt_d9]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have he_inv : e = (Real.exp (1 / 2 : ℝ))⁻¹ := by dsimp only [e]; rw [Real.exp_neg]
  have he_gt : (3 / 5 : ℝ) < e := by
    rw [he_inv, show (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (Real.exp_pos _) hexp_half_lt
  have he_lt58 : e < 5 / 8 := by
    rw [he_inv, show (5 / 8 : ℝ) = (8 / 5 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) hexp_half_gt
  have hBinvB' : B⁻¹ * B' = (1 - e ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = j then -e ^ 2 else e := by
    rw [hBinv_eq, hB'_eq, Matrix.smul_mul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have htr1 : (B⁻¹ * B').trace = -(2 * e ^ 2) / (1 - e ^ 2) := by
    rw [hBinvB', Matrix.trace_smul, smul_eq_mul]; simp [Matrix.trace]; ring
  have htr2 : (B⁻¹ * B' * B⁻¹ * B').trace = 2 * e ^ 2 * (1 + e ^ 2) / (1 - e ^ 2) ^ 2 := by
    rw [show B⁻¹ * B' * B⁻¹ * B' = (B⁻¹ * B') * (B⁻¹ * B') by simp only [Matrix.mul_assoc],
      hBinvB', Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.trace_smul, smul_eq_mul]
    have htr_sq : ((Matrix.of fun i j : Fin 2 ↦ if i = j then -e ^ 2 else e) *
        (Matrix.of fun i j : Fin 2 ↦ if i = j then -e ^ 2 else e)).trace =
        2 * e ^ 2 * (1 + e ^ 2) := by
      simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; ring
    rw [htr_sq]; field_simp [hdet_pos.ne']
  have hq1 : y ⬝ᵥ ((B⁻¹ * B' * B⁻¹) *ᵥ y) = 2 * e / (1 + e) ^ 2 := by
    rw [hM1y, dotProduct_smul, smul_eq_mul, hyy]
    field_simp [(by positivity : 1 + e ≠ 0)]
  have hq2 : y ⬝ᵥ ((B⁻¹ * B' * B⁻¹ * B' * B⁻¹) *ᵥ y) = 2 * e ^ 2 / (1 + e) ^ 3 := by
    rw [hM2y, dotProduct_smul, smul_eq_mul, hyy]
    field_simp [(by positivity : 1 + e ≠ 0)]
  have hW00 : WInv 0 0 = (4 - 2 * e) / (1 + e) := by
    dsimp only [WInv]
    rw [negHessianLogZ_zero_zero, negHessianSigmaSigma_def, hBinvy, dotProduct_smul, smul_eq_mul,
      hyy]
    push_cast; field_simp [(by positivity : 1 + e ≠ 0)]; ring
  have hW01 : WInv 0 1 = 2 * e / (1 + e) ^ 2 := by
    dsimp only [WInv]
    rw [negHessianLogZ_zero_one, negHessianSigmaLambda_def, hq1]
    ring
  have hW10 : WInv 1 0 = WInv 0 1 := by
    dsimp only [WInv]; rw [negHessianLogZ_one_zero, negHessianLogZ_zero_one]
  have hW11 : WInv 1 1 =
      e ^ 2 * (1 - 3 * e ^ 2) / (1 - e ^ 2) ^ 2 + 2 * e * (1 + 2 * e) / (1 + e) ^ 3 := by
    dsimp only [WInv]
    rw [negHessianLogZ_one_one, negHessianLambdaLambda_def, hB''_eq, htr1, htr2,
      Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, nsmul_eq_mul,
      Nat.cast_ofNat, hq2, hq1]
    field_simp [hdet_pos.ne', (by positivity : 1 + e ≠ 0)]; ring
  have hW00_gt : (22 / 13 : ℝ) < WInv 0 0 := by
    rw [hW00, lt_div_iff₀ (by positivity)]; linarith
  have hW01_pos : 0 < WInv 0 1 := by rw [hW01]; positivity
  have hW01_lt : WInv 0 1 < 1 / 2 := by
    rw [hW01, div_lt_iff₀ (by positivity)]
    have hsq : 0 < (1 - e) ^ 2 := sq_pos_of_pos (by linarith)
    linarith [show (1 + e) ^ 2 - 4 * e = (1 - e) ^ 2 by ring]
  have he2_gt : (9 / 25 : ℝ) < e ^ 2 := by nlinarith [he_gt]
  have he2_lt : e ^ 2 < 25 / 64 := by nlinarith [he_pos, he_lt58]
  have hW11_lt : WInv 1 1 < 1 := by
    rw [hW11]
    have hneg : e ^ 2 * (1 - 3 * e ^ 2) / (1 - e ^ 2) ^ 2 < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)
    have hpoly : 2 * e * (1 + 2 * e) < (1 + e) ^ 3 := by
      have hident : (1 + e) ^ 3 - 2 * e * (1 + 2 * e) = (1 - e ^ 2) + e + e ^ 3 := by ring
      have he3 : 0 < e ^ 3 := pow_pos he_pos 3
      linarith
    have hlt1 : 2 * e * (1 + 2 * e) / (1 + e) ^ 3 < 1 :=
      (div_lt_one (by positivity)).mpr hpoly
    linarith
  have hW11_gt : (3 / 10 : ℝ) < WInv 1 1 := by
    rw [hW11]
    have hp1 : -(1 / 4 : ℝ) < e ^ 2 * (1 - 3 * e ^ 2) / (1 - e ^ 2) ^ 2 := by
      rw [lt_div_iff₀ (by positivity)]
      have hs1 : (39 / 64 : ℝ) ^ 2 < (1 - e ^ 2) ^ 2 :=
        pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
      have hs2 : e ^ 2 * (3 * e ^ 2 - 1) < (25 / 64 : ℝ) * (11 / 64) :=
        mul_lt_mul'' he2_lt (by linarith) (by positivity) (by linarith)
      linarith [show -(1 / 4 : ℝ) * (39 / 64) ^ 2 < -((25 / 64 : ℝ) * (11 / 64)) by norm_num]
    have hp2 : (11 / 20 : ℝ) < 2 * e * (1 + 2 * e) / (1 + e) ^ 3 := by
      rw [lt_div_iff₀ (by positivity)]
      have hcube : (1 + e) ^ 3 < (13 / 8 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
      have hquad : 2 * (3 / 5 : ℝ) * (1 + 2 * (3 / 5)) < 2 * e * (1 + 2 * e) :=
        mul_lt_mul'' (by linarith) (by linarith) (by norm_num) (by norm_num)
      linarith [show (11 / 20 : ℝ) * (13 / 8) ^ 3 < 2 * (3 / 5) * (1 + 2 * (3 / 5)) by norm_num]
    linarith
  have hdet_WInv : 0 < WInv.det := by
    rw [Matrix.det_fin_two, hW10, ← sq]
    have hprod : (22 / 13 : ℝ) * (3 / 10) < WInv 0 0 * WInv 1 1 :=
      mul_lt_mul'' hW00_gt hW11_gt (by norm_num) (by norm_num)
    have h01_sq : WInv 0 1 ^ 2 < (1 / 2 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hW01_lt hW01_pos.le (by norm_num)
    linarith [show ((1 / 2 : ℝ) ^ 2) < (22 / 13) * (3 / 10) by norm_num]
  have hdet_ne : WInv.det ≠ 0 := hdet_WInv.ne'
  have hmul_inv : WInv * WInv⁻¹ = 1 := Matrix.mul_nonsing_inv WInv hdet_ne.isUnit
  have hvar_gt : 1 < hyperparamVarLambda WInv := by
    rw [hyperparamVarLambda_eq WInv hW10.symm]
    have hdet_eq : WInv 0 0 * WInv 1 1 - WInv 0 1 ^ 2 = WInv.det := by
      rw [Matrix.det_fin_two, hW10, sq]
    rw [hdet_eq, one_lt_div hdet_WInv, Matrix.det_fin_two, hW10, ← sq]
    have hW00_pos : 0 < WInv 0 0 := by linarith
    have hmul_lt : WInv 0 0 * WInv 1 1 < WInv 0 0 * 1 := mul_lt_mul_of_pos_left hW11_lt hW00_pos
    linarith [sq_nonneg (WInv 0 1)]
  have h11_ne : WInv 1 1 ≠ hyperparamVarLambda WInv := by linarith
  have hmat_ne : WInv ≠ WInv⁻¹ := fun h ↦ by
    have h11 := congr_fun (congr_fun h 1) 1
    rw [← hyperparamVarLambda_def] at h11
    exact h11_ne h11
  exact ⟨hθ, hB, hdet_ne, hmul_inv, hmat_ne, h11_ne⟩

private lemma twoPt_emulator_midpoint {Λ : ℝ} (hΛ : 0 < Λ) :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let y : Fin 2 → ℝ := ![0, 1]
    let θ_eval : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let u : ℝ := Real.exp (-1 / (8 * Λ ^ 2))
    emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval = u / (1 + u ^ 4) ∧
      emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) 1 θ_eval =
        (1 - u ^ 2) ^ 2 / (1 + u ^ 4) := by
  intro θ_pts y θ_eval u
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  have hu4_lt : u ^ 4 < 1 := pow_lt_one₀ hu_pos.le hu_lt (by norm_num)
  have hu8_lt : u ^ 8 < 1 := pow_lt_one₀ hu_pos.le hu_lt (by norm_num)
  have hden8 : 1 - u ^ 8 ≠ 0 := (sub_pos.mpr hu8_lt).ne'
  have hden4 : 1 - u ^ 4 ≠ 0 := (sub_pos.mpr hu4_lt).ne'
  have hpos4 : 1 + u ^ 4 ≠ 0 := by positivity
  have hu4_eq : Real.exp (-(1 / (2 * Λ ^ 2))) = u ^ 4 := by
    rw [show u ^ 4 = Real.exp ((4 : ℕ) * (-1 / (8 * Λ ^ 2))) from (Real.exp_nat_mul _ 4).symm]
    congr 1; push_cast; ring
  have hn01 : ‖θ_pts 0 - θ_pts 1‖ ^ 2 = 1 := by
    simp [θ_pts, EuclideanSpace.real_norm_sq_eq]
  have hn10 : ‖θ_pts 1 - θ_pts 0‖ ^ 2 = 1 := by rw [norm_sub_rev, hn01]
  have hB_eq : covMatrixB θ_pts Λ 0 = Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else u ^ 4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, covMatrixB_zero_noise, covMatrixC0_apply,
        gaussianKernel_def, Matrix.of_apply, Fin.isValue]
    · simp
    · rw [hn01, neg_div, hu4_eq]; simp
    · rw [hn10, neg_div, hu4_eq]; simp
    · simp
  have hBinv_eq : (covMatrixB θ_pts Λ 0)⁻¹ = (1 - u ^ 8)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = j then 1 else -u ^ 4 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [hden8] <;> ring
  have hk0 : gaussianKernel Λ (θ_pts 0) θ_eval = u := by
    rw [gaussianKernel_def]
    have hn : ‖θ_pts 0 - θ_eval‖ ^ 2 = 1 / 4 := by
      simp [θ_pts, θ_eval, EuclideanSpace.real_norm_sq_eq]; norm_num
    rw [hn]; dsimp only [u]; congr 1; ring
  have hk1 : gaussianKernel Λ (θ_pts 1) θ_eval = u := by
    rw [gaussianKernel_def]
    have hn : ‖θ_pts 1 - θ_eval‖ ^ 2 = 1 / 4 := by
      simp [θ_pts, θ_eval, EuclideanSpace.real_norm_sq_eq]; norm_num
    rw [hn]; dsimp only [u]; congr 1; ring
  have hk0' : gaussianKernel Λ θ_eval (θ_pts 0) = u := by
    rw [gaussianKernel_symm]; exact hk0
  have hk1' : gaussianKernel Λ θ_eval (θ_pts 1) = u := by
    rw [gaussianKernel_symm]; exact hk1
  refine ⟨?_, ?_⟩
  · have hdot1 : ((Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -u ^ 4) *ᵥ y) ⬝ᵥ
        (fun a ↦ gaussianKernel Λ (θ_pts a) θ_eval) = u * (1 - u ^ 4) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, y, hk0, hk1]; ring
    rw [emulatorMean_def, dualWeights_def, hBinv_eq, Matrix.smul_mulVec, smul_dotProduct,
      smul_eq_mul, hdot1, show 1 - u ^ 8 = (1 - u ^ 4) * (1 + u ^ 4) by ring]
    field_simp [hden4, hpos4]
  · have hdot2 : (fun a ↦ gaussianKernel Λ θ_eval (θ_pts a)) ⬝ᵥ
        ((Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else -u ^ 4) *ᵥ
          fun b ↦ gaussianKernel Λ (θ_pts b) θ_eval) = 2 * u ^ 2 * (1 - u ^ 4) := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hk0, hk1, hk0', hk1']; ring
    rw [emulatorCoeffVar_def, one_mul, hBinv_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hdot2, show 1 - u ^ 8 = (1 - u ^ 4) * (1 + u ^ 4) by ring]
    field_simp [hden4, hpos4]; ring

/-- Counterexample for the intermediate total-variance display (`smooth_theory.tex`): on the
genuine 2-point noiseless emulator `θ_pts = ![0, 1]`, `y = ![0, 1]`, evaluation point
`θ_eval = ![1 / 2]`, `σ_A² = 1`, and continuous uniform hyperparameter distribution
`P_Λ = uniformMeasure 1 2`, for every reference prediction `Ybar0 : ℝ` (including both the
posterior mean `∫ Λ, emulatorMean ... ∂P_Λ` and `emulatorMean` at `Λ₀ = 3 / 2`), the
between-hyperparameter mean-variation integral `∫ Λ, (emulatorMean ... - Ybar0)² ∂P_Λ` is
strictly positive, so omitting `(Ybar(h) - Ybar_0)²` strictly underestimates total variance. -/
theorem erratum_total_variance_line465_missing_mean_var :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let y : Fin 2 → ℝ := ![0, 1]
    let θ_eval : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let σASq : ℝ := 1
    let P_Λ : Measure ℝ := TauCeti.Probability.uniformMeasure 1 2
    Function.Injective θ_pts ∧ IsProbabilityMeasure P_Λ ∧
      (∀ c : Fin 2, θ_eval ≠ θ_pts c) ∧
      Integrable (fun Λ ↦ emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval) P_Λ ∧
      Integrable (fun Λ ↦ emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval) P_Λ ∧
      0 < ∫ Λ, emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval ∂P_Λ ∧
      ∀ Ybar0 : ℝ,
        Integrable
          (fun Λ ↦ (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2) P_Λ ∧
        0 < ∫ Λ, (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2 ∂P_Λ ∧
        (∫ Λ, emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval ∂P_Λ) +
            (∫ Λ, (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2 ∂P_Λ) ≠
          ∫ Λ, emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval ∂P_Λ := by
  intro θ_pts y θ_eval σASq P_Λ
  have hθ : Function.Injective θ_pts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ_pts] at hij ⊢
  have hprob : IsProbabilityMeasure P_Λ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hne_pts : ∀ c : Fin 2, θ_eval ≠ θ_pts c := fun c hc ↦ by
    have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc
    fin_cases c <;> simp [θ_eval, θ_pts] at h0
  let u_fn : ℝ → ℝ := fun Λ ↦ Real.exp (-1 / (8 * Λ ^ 2))
  have hu_cont : ContinuousOn u_fn (Set.Icc 1 2) := by
    refine Real.continuous_exp.comp_continuousOn (continuousOn_const.div ?_ ?_)
    · fun_prop
    · intro Λ hΛ; have : (1 : ℝ) ≤ Λ := hΛ.1; positivity
  have hmean_closed_cont :
      ContinuousOn (fun Λ : ℝ ↦ u_fn Λ / (1 + u_fn Λ ^ 4)) (Set.Icc 1 2) :=
    hu_cont.div (continuousOn_const.add (hu_cont.pow 4)) fun Λ _ ↦ by positivity
  have hmean_cont : ContinuousOn
      (fun Λ ↦ emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval) (Set.Icc 1 2) :=
    hmean_closed_cont.congr fun Λ hΛ ↦
      (twoPt_emulator_midpoint (lt_of_lt_of_le zero_lt_one hΛ.1)).1
  have hvar_closed_cont :
      ContinuousOn (fun Λ : ℝ ↦ (1 - u_fn Λ ^ 2) ^ 2 / (1 + u_fn Λ ^ 4)) (Set.Icc 1 2) :=
    ((continuousOn_const.sub (hu_cont.pow 2)).pow 2).div
      (continuousOn_const.add (hu_cont.pow 4)) fun Λ _ ↦ by positivity
  have hvar_cont : ContinuousOn
      (fun Λ ↦ emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval) (Set.Icc 1 2) :=
    hvar_closed_cont.congr fun Λ hΛ ↦
      (twoPt_emulator_midpoint (lt_of_lt_of_le zero_lt_one hΛ.1)).2
  have hint_var : Integrable
      (fun Λ ↦ emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval) P_Λ :=
    TauCeti.Probability.integrable_uniformMeasure
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hvar_cont).1
  have hint_mean : Integrable
      (fun Λ ↦ emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval) P_Λ :=
    TauCeti.Probability.integrable_uniformMeasure
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hmean_cont).1
  have hpos_var : 0 < ∫ Λ, emulatorCoeffVar θ_pts Λ (covMatrixB θ_pts Λ 0) σASq θ_eval ∂P_Λ := by
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (1 : ℝ) ≤ 2)]
    simp only [show (2 - 1 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    refine intervalIntegral.integral_pos (by norm_num) hvar_cont (fun Λ hΛ ↦ ?_) ⟨1, ?_, ?_⟩
    · rw [(twoPt_emulator_midpoint (lt_trans zero_lt_one hΛ.1)).2]; positivity
    · exact ⟨le_rfl, by norm_num⟩
    · rw [(twoPt_emulator_midpoint zero_lt_one).2]
      have hu1_lt : u_fn 1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have hu1_pos : 0 < u_fn 1 := Real.exp_pos _
      have hu1_sq_lt : u_fn 1 ^ 2 < 1 := pow_lt_one₀ hu1_pos.le hu1_lt (by norm_num)
      exact div_pos (sq_pos_of_pos (sub_pos.mpr hu1_sq_lt)) (by positivity)
  have hmean_ne : emulatorMean θ_pts 1 (covMatrixB θ_pts 1 0) y θ_eval ≠
      emulatorMean θ_pts 2 (covMatrixB θ_pts 2 0) y θ_eval := by
    rw [(twoPt_emulator_midpoint zero_lt_one).1, (twoPt_emulator_midpoint two_pos).1]
    let u1 : ℝ := Real.exp (-1 / (8 * (1 : ℝ) ^ 2))
    let u2 : ℝ := Real.exp (-1 / (8 * (2 : ℝ) ^ 2))
    change u1 / (1 + u1 ^ 4) ≠ u2 / (1 + u2 ^ 4)
    have hu1_lo : (7 / 8 : ℝ) ≤ u1 := by
      dsimp only [u1]
      have h := Real.add_one_le_exp (-(1 / 8 : ℝ))
      rw [show (-1 : ℝ) / (8 * 1 ^ 2) = -(1 / 8 : ℝ) by norm_num]
      linarith
    have hu12_lt : u1 < u2 := by
      dsimp only [u1, u2]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hprod_gt : 1 < u1 * u2 * (u1 ^ 2 + u1 * u2 + u2 ^ 2) := by
      have hsq1 : (7 / 8 : ℝ) ^ 2 ≤ u1 ^ 2 := by nlinarith
      have hsq12 : (7 / 8 : ℝ) ^ 2 ≤ u1 * u2 := by nlinarith
      have hsq2 : (7 / 8 : ℝ) ^ 2 ≤ u2 ^ 2 := by nlinarith
      have hsum : 3 * (7 / 8 : ℝ) ^ 2 ≤ u1 ^ 2 + u1 * u2 + u2 ^ 2 := by linarith
      have hp12 : (7 / 8 : ℝ) * (7 / 8) ≤ u1 * u2 := by nlinarith
      have hmul : ((7 / 8 : ℝ) * (7 / 8)) * (3 * (7 / 8 : ℝ) ^ 2) ≤
          (u1 * u2) * (u1 ^ 2 + u1 * u2 + u2 ^ 2) :=
        mul_le_mul hp12 hsum (by norm_num) (by positivity)
      linarith [show (1 : ℝ) < ((7 / 8 : ℝ) * (7 / 8)) * (3 * (7 / 8 : ℝ) ^ 2) by norm_num]
    have hdiff_neg : u2 * (1 + u1 ^ 4) - u1 * (1 + u2 ^ 4) < 0 := by
      have hfac : u2 * (1 + u1 ^ 4) - u1 * (1 + u2 ^ 4) =
          (u2 - u1) * (1 - u1 * u2 * (u1 ^ 2 + u1 * u2 + u2 ^ 2)) := by ring
      rw [hfac]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hu12_lt) (by linarith)
    have hlt_div : u2 / (1 + u2 ^ 4) < u1 / (1 + u1 ^ 4) := by
      have hp1 : 0 < 1 + u1 ^ 4 := by dsimp only [u1]; positivity
      have hp2 : 0 < 1 + u2 ^ 4 := by dsimp only [u2]; positivity
      rw [div_lt_div_iff₀ hp2 hp1]
      linarith
    exact hlt_div.ne'
  refine ⟨hθ, hprob, hne_pts, hint_var, hint_mean, hpos_var, fun Ybar0 ↦ ?_⟩
  have hsq_cont : ContinuousOn
      (fun Λ ↦ (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2)
      (Set.Icc 1 2) := (hmean_cont.sub continuousOn_const).pow 2
  have hint_sq : Integrable
      (fun Λ ↦ (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2) P_Λ :=
    TauCeti.Probability.integrable_uniformMeasure
      (ContinuousOn.intervalIntegrable_of_Icc (by norm_num) hsq_cont).1
  have hpos_sq : 0 < ∫ Λ,
      (emulatorMean θ_pts Λ (covMatrixB θ_pts Λ 0) y θ_eval - Ybar0) ^ 2 ∂P_Λ := by
    rw [TauCeti.Probability.integral_uniformMeasure (by norm_num : (1 : ℝ) ≤ 2)]
    simp only [show (2 - 1 : ℝ)⁻¹ = 1 by norm_num, one_smul]
    refine intervalIntegral.integral_pos (by norm_num) hsq_cont (fun _ _ ↦ sq_nonneg _) ?_
    by_cases h1 : emulatorMean θ_pts 1 (covMatrixB θ_pts 1 0) y θ_eval = Ybar0
    · refine ⟨2, ⟨by norm_num, le_rfl⟩, sq_pos_of_ne_zero (sub_ne_zero.mpr fun h2 ↦ ?_)⟩
      exact hmean_ne (h1.trans h2.symm)
    · exact ⟨1, ⟨le_rfl, by norm_num⟩, sq_pos_of_ne_zero (sub_ne_zero.mpr h1)⟩
  exact ⟨hint_sq, hpos_sq, by linarith⟩

/-- Counterexample for `eq:Bprimedef` (`smooth_theory.tex:530-532`): for `N = 1`, `M = 2`,
`Λ = 1`, distinct points `θ_pts = ![0, 1]`, and a positive-semidefinite off-diagonal noise
matrix `Δ` with `Δ 0 1 = 1/2`, `covMatrixB` is positive definite, `Λ³ dB/dΛ = covMatrixBDeriv`,
and both `covMatrixBDeriv` and `covMatrixBSecondDeriv` strictly differ from
`‖θ₀ - θ₁‖^2 B₀₁` and `‖θ₀ - θ₁‖^4 B₀₁`. -/
theorem erratum_covMatrixB_deriv_offdiag :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let Δ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 1 / 2
    Function.Injective θ_pts ∧ Δ.PosSemidef ∧ (covMatrixB θ_pts 1 Δ).PosDef ∧
      HasDerivAt (fun t ↦ covMatrixB θ_pts t Δ) (((1 : ℝ) ^ 3)⁻¹ • covMatrixBDeriv θ_pts 1) 1 ∧
      covMatrixBDeriv θ_pts 1 0 1 ≠
        ‖θ_pts 0 - θ_pts 1‖ ^ 2 * covMatrixB θ_pts 1 Δ 0 1 ∧
      covMatrixBSecondDeriv θ_pts 1 0 1 ≠
        ‖θ_pts 0 - θ_pts 1‖ ^ 4 * covMatrixB θ_pts 1 Δ 0 1 := by
  intro θ_pts Δ
  have hθ : Function.Injective θ_pts := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [θ_pts] at hij ⊢
  have hΔ : Δ.PosSemidef := Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Δ], fun x ↦ by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Δ]
      norm_num; nlinarith [sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1)]⟩
  have hnorm : ‖θ_pts 0 - θ_pts 1‖ ^ 2 = 1 := by
    simp [θ_pts, EuclideanSpace.real_norm_sq_eq]
  refine ⟨hθ, hΔ, posDef_covMatrixB hθ one_ne_zero hΔ,
    hasDerivAt_covMatrixB θ_pts one_ne_zero Δ, ?_, ?_⟩
  · rw [covMatrixBDeriv_apply, covMatrixB_apply, covMatrixC0_apply, hnorm]; simp [Δ]
  · rw [covMatrixBSecondDeriv_apply, covMatrixB_apply, covMatrixC0_apply,
      show ‖θ_pts 0 - θ_pts 1‖ ^ 4 = (‖θ_pts 0 - θ_pts 1‖ ^ 2) ^ 2 by ring, hnorm]; simp [Δ]

/-- Counterexample for `eq:Winv0` (`smooth_theory.tex:517-522`), `eq:Winv` (`536-545`), and
`smooth_optimize.tex:37`: on the 2-point 1D configuration `θ_pts = ![0, 1]`, `Λ = 1`, `σ_A = 1`,
`Δ = 0`, and eigenvector data `y = ![1, 1]`, `negHessianLogZ` (which matches `-∇² ln Z`) and
`priorExpectedWInv` (which matches `E[-∇² ln Z]`) refute the sign flips on `W⁻¹_{σ_A σ_A}` in
`eq:Winv`, `W⁻¹_{σ_A Λ}` in all three equations, and `W⁻¹_{Λ Λ}` in `eq:Winv0`. -/
theorem erratum_hessian_signs_at_two_points :
    let θ_pts : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      ![WithLp.toLp 2 ![0], WithLp.toLp 2 ![1]]
    let y : Fin 2 → ℝ := ![1, 1]
    let B := covMatrixB θ_pts 1 0
    let B' := covMatrixBDeriv θ_pts 1
    let B'' := covMatrixBSecondDeriv θ_pts 1
    let q := dotProduct y (B⁻¹.mulVec y)
    let r₁ := dotProduct y ((B⁻¹ * B' * B⁻¹).mulVec y)
    let r₂ := dotProduct y
      ((3 • (B⁻¹ * B' * B⁻¹) + 2 • (B⁻¹ * B' * B⁻¹ * B' * B⁻¹) - B⁻¹ * B'' * B⁻¹).mulVec y)
    let t := (B' * B⁻¹).trace
    let s := (B' * B⁻¹ * B' * B⁻¹).trace
    let M : ℕ := 2
    Function.Injective θ_pts ∧ B.PosDef ∧ 0 < q ∧ 0 < r₁ ∧ 0 < r₂ ∧ t < 0 ∧
      (negHessianLogZ B B' B'' y 1 1 0 0 ≠ (M : ℝ) / 1 ^ 2 - 3 / 1 ^ 4 * q) ∧
      (negHessianLogZ B B' B'' y 1 1 0 1 ≠ -(1 ^ 3 * 1 ^ 3)⁻¹ * r₁) ∧
      (negHessianLogZ B B' B'' y 1 1 1 1 ≠
        (1 / 2 : ℝ) * (-(3 / 1 ^ 4) * (B⁻¹ * B').trace +
          (1 ^ 6)⁻¹ * ((B⁻¹ * B'').trace - (B⁻¹ * B' * B⁻¹ * B').trace)) -
          (1 / (2 * 1 ^ 2)) * r₂) ∧
      (priorExpectedWInv M 1 1 t s 0 1 ≠ -(1 ^ 3 * 1)⁻¹ * t) := by
  intro θ_pts y B B' B'' q r₁ r₂ t s M
  let e : ℝ := Real.exp (-(1 / 2 : ℝ))
  obtain ⟨hθ, hB, he_pos, _, hdet_pos, _, hB'_eq, hB''_eq, hBinv_eq, hBinvy, hM1y, hM2y, hyy⟩ :=
    twoPt_unit_hessian_data (θ_pts := θ_pts) rfl (y := y) rfl (B := B) rfl (B' := B') rfl
      (B'' := B'') rfl (e := e) rfl
  have hq : q = 2 / (1 + e) := by
    simp only [q, hBinvy, dotProduct_smul, smul_eq_mul, hyy]; ring
  have hr1 : r₁ = 2 * e / (1 + e) ^ 2 := by
    simp only [r₁, hM1y, dotProduct_smul, smul_eq_mul, hyy]
    field_simp [(by positivity : 1 + e ≠ 0)]
  have hr2 : r₂ = 4 * e * (1 + 2 * e) / (1 + e) ^ 3 := by
    simp only [r₂, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul, hB''_eq, hM1y, hM2y, hyy]
    simp only [nsmul_eq_mul]; push_cast
    field_simp [(by positivity : 1 + e ≠ 0)]; ring
  have hB'Binv : B' * B⁻¹ = (1 - e ^ 2)⁻¹ • Matrix.of fun i j : Fin 2 ↦
      if i = j then -e ^ 2 else e := by
    rw [hB'_eq, hBinv_eq, Matrix.mul_smul]; congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  have ht_eq : t = -(2 * e ^ 2) / (1 - e ^ 2) := by
    rw [show t = (B' * B⁻¹).trace from rfl, hB'Binv, Matrix.trace_smul, smul_eq_mul]
    simp [Matrix.trace]; ring
  have hq_pos : 0 < q := by rw [hq]; positivity
  have hr1_pos : 0 < r₁ := by rw [hr1]; positivity
  have hr2_pos : 0 < r₂ := by rw [hr2]; positivity
  have ht_neg : t < 0 := by
    rw [ht_eq]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (by positivity)) hdet_pos
  have h00_eq : negHessianLogZ B B' B'' y 1 1 0 0 = -(M : ℝ) / 1 ^ 2 + 3 / 1 ^ 4 * q := by
    rw [negHessianLogZ_zero_zero, negHessianSigmaSigma_def]; dsimp only [q, M]; ring
  have h01_eq : negHessianLogZ B B' B'' y 1 1 0 1 = (1 ^ 3 * 1 ^ 3)⁻¹ * r₁ := by
    simp [negHessianLogZ_zero_one, negHessianSigmaLambda_def, r₁]
  have h11_eq : negHessianLogZ B B' B'' y 1 1 1 1 =
      (1 / 2 : ℝ) * (-(3 / 1 ^ 4) * (B⁻¹ * B').trace +
        (1 ^ 6)⁻¹ * ((B⁻¹ * B'').trace - (B⁻¹ * B' * B⁻¹ * B').trace)) +
        (1 / (2 * 1 ^ 2)) * r₂ := by
    simp only [negHessianLogZ_one_one, negHessianLambdaLambda_def, r₂, Matrix.sub_mulVec,
      Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul]
    rw [show (3 : ℕ) • (dotProduct y ((B⁻¹ * B' * B⁻¹) *ᵥ y)) = 3 * r₁ from by
        rw [nsmul_eq_mul]; rfl]
    simp only [r₁, one_pow, mul_one, inv_one]; ring
  refine ⟨hθ, hB, hq_pos, hr1_pos, hr2_pos, ht_neg, ?_, ?_, ?_, ?_⟩
  · rw [h00_eq]; intro heq
    have hq1 : 1 < q := by rw [hq, lt_div_iff₀ (by positivity)]; linarith
    norm_num [M] at heq; linarith
  · rw [h01_eq]; intro heq; norm_num at heq; linarith
  · rw [h11_eq]; intro heq; norm_num at heq; linarith
  · simp only [priorExpectedWInv_zero_one]; intro heq; norm_num at heq; linarith

end HessianAndMeanErrata

/-! ### 4. Section 3: Accuracy Metric, Gaussian/Uniform 1D Integrals, and Monomial Ratio -/

section OptimizeErrata

/-- Literal formula for `eq:sigma2prior` (`smooth_optimize.tex:72-75`): writes `Tr(I - I B⁻¹)`
(leading `M` instead of `1`) and `+ Tr(J B⁻¹ B' B⁻¹)` instead of `- Tr(J B⁻¹ B' B⁻¹)`. -/
def literalAccuracyTrace {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  ((1 : Matrix (Fin M) (Fin M) ℝ) - priorMatrixI P θ_pts Λ * B⁻¹).trace +
    (W_ΛΛ / Λ ^ 6) *
      ((priorMatrixK P θ_pts Λ * B⁻¹).trace +
        (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace +
        (priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹).trace)

/-- Definitional unfolding of `literalAccuracyTrace`. -/
theorem literalAccuracyTrace_def {N M : ℕ} (P : EuclideanSpace ℝ (Fin N) → ℝ)
    (θ_pts : Fin M → EuclideanSpace ℝ (Fin N)) (Λ W_ΛΛ : ℝ)
    (B B' : Matrix (Fin M) (Fin M) ℝ) :
    literalAccuracyTrace P θ_pts Λ W_ΛΛ B B' =
      ((1 : Matrix (Fin M) (Fin M) ℝ) - priorMatrixI P θ_pts Λ * B⁻¹).trace +
        (W_ΛΛ / Λ ^ 6) *
          ((priorMatrixK P θ_pts Λ * B⁻¹).trace +
            (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace +
            (priorMatrixI P θ_pts Λ * B⁻¹ * B' * B⁻¹ * B' * B⁻¹).trace) := rfl

private lemma witness2D_J_eval (a b : Fin 3) :
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ∏ i : Fin 2, gaussianPriorPDF 3 (θ i)
    priorMatrixJ P witnessTrainPts2D 3 a b =
      (∏ i : Fin 2, gaussianPriorI 3 (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3) *
        ∑ i : Fin 2,
          (gaussianPriorJa 3 (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3 +
            gaussianPriorJb 3 (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3) /
            gaussianPriorI 3 (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3 := by
  intro P
  have h1 : priorMatrixJ P witnessTrainPts2D 3 a b =
      priorMatrixI P witnessTrainPts2D 3 a b *
        ∑ i : Fin 2,
          (prior1DJa (gaussianPriorPDF 3) (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3 +
            prior1DJb (gaussianPriorPDF 3) (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3) /
            prior1DI (gaussianPriorPDF 3) (witnessTrainPts2D a i) (witnessTrainPts2D b i) 3 :=
    priorMatrixJ_eq_mul_sum (P₁ := fun _ ↦ gaussianPriorPDF 3) (fun _ ↦ rfl) witnessTrainPts2D
      3 a b (fun _ ↦ integrable_gaussianPriorPDF_I (by norm_num) (by norm_num))
      (fun _ ↦ integrable_gaussianPriorPDF_Ja (by norm_num) (by norm_num))
      (fun _ ↦ integrable_gaussianPriorPDF_Jb (by norm_num) (by norm_num))
      (fun _ ↦ by rw [prior1DI_gaussianPriorPDF (β := 3) (Λ := 3) (by norm_num) (by norm_num)]
                  exact (gaussianPriorI_pos (β := 3) (Λ := 3) (by norm_num) _ _
                    (by norm_num)).ne')
  rw [h1, priorMatrixI_eq_prod (P₁ := fun _ ↦ gaussianPriorPDF 3) (fun _ ↦ rfl)]
  simp only [prior1DI_gaussianPriorPDF (β := 3) (Λ := 3) (by norm_num) (by norm_num),
    prior1DJa_gaussianPriorPDF (β := 3) (Λ := 3) (by norm_num) (by norm_num),
    prior1DJb_gaussianPriorPDF (β := 3) (Λ := 3) (by norm_num) (by norm_num)]

/-- Counterexample for `eq:sigma2prior` (`smooth_optimize.tex:72-75`): on the concrete 2D
3-point Gaussian-prior witness (`N = 2`, `M = 3`, `Λ = 3`, `β = 3`, `Δ = 0`), `W_ΛΛ > 0`,
`Tr(J B⁻¹ B' B⁻¹) > 0`, and `accuracyMetric` strictly differs from `literalAccuracyTrace`
because `Tr(1 - I B⁻¹) = 3 - Tr(I B⁻¹) ≠ 1 - Tr(I B⁻¹)` and the `J` cross term carries `-`
instead of `+`. -/
theorem erratum_accuracyMetric_vs_literal :
    let θ_pts := witnessTrainPts2D
    let Λ : ℝ := 3
    let B := covMatrixB θ_pts Λ 0
    let B' := covMatrixBDeriv θ_pts Λ
    let t := (B' * B⁻¹).trace; let s := (B' * B⁻¹ * B' * B⁻¹).trace
    let W_ΛΛ := priorWLambdaLambda 3 Λ t s
    let P : EuclideanSpace ℝ (Fin 2) → ℝ := fun θ ↦ ∏ i : Fin 2, gaussianPriorPDF 3 (θ i)
    B.PosDef ∧ 0 < W_ΛΛ ∧
      0 < (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace ∧
      accuracyMetric P θ_pts Λ W_ΛΛ B B' ≠ literalAccuracyTrace P θ_pts Λ W_ΛΛ B B' := by
  intro θ_pts Λ B B' t s W_ΛΛ P
  have hw := exists_accuracyMetric_witness_zero_nugget
  have hB : B.PosDef := hw.1
  have hWpos : 0 < W_ΛΛ := hw.2.2.1
  have hacc : accuracyMetric P θ_pts Λ W_ΛΛ B B' = accuracyMetricTrace P θ_pts Λ W_ΛΛ B B' :=
    hw.2.2.2.2.2
  let u : ℝ := Real.exp (-(1 / 18 : ℝ))
  have hu_pos : 0 < u := Real.exp_pos _
  have hu_lt : u < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hden_pos : 0 < 1 - u ^ 2 := by nlinarith [sq_nonneg u]
  have hnorm01 : ‖θ_pts 0 - θ_pts 1‖ ^ 2 = 1 := by
    simp [θ_pts, witnessTrainPts2D_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnorm02 : ‖θ_pts 0 - θ_pts 2‖ ^ 2 = 1 := by
    simp [θ_pts, witnessTrainPts2D_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hnorm12 : ‖θ_pts 1 - θ_pts 2‖ ^ 2 = 2 := by
    simp [θ_pts, witnessTrainPts2D_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hu2 : Real.exp (-(2 / (2 * (3 : ℝ) ^ 2))) = u ^ 2 := by
    rw [show u ^ 2 = Real.exp ((2 : ℕ) * (-(1 / 18 : ℝ))) from (Real.exp_nat_mul _ 2).symm]
    congr 1; norm_num
  have hB_eq : B = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => u | 0, 2 => u
      | 1, 0 => u | 1, 1 => 1 | 1, 2 => u ^ 2
      | 2, 0 => u | 2, 1 => u ^ 2 | 2, 2 => 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, B, covMatrixB_zero_noise,
        covMatrixC0_apply, gaussianKernel_def, Matrix.of_apply]
    · simp
    · rw [hnorm01]; dsimp only [Λ, u]; congr 1; norm_num
    · rw [hnorm02]; dsimp only [Λ, u]; congr 1; norm_num
    · rw [norm_sub_rev, hnorm01]; dsimp only [Λ, u]; congr 1; norm_num
    · simp
    · rw [hnorm12]; dsimp only [Λ]; rw [neg_div, hu2]
    · rw [norm_sub_rev, hnorm02]; dsimp only [Λ, u]; congr 1; norm_num
    · rw [norm_sub_rev, hnorm12]; dsimp only [Λ]; rw [neg_div, hu2]
    · simp
  have hB'_eq : B' = Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 0 | 0, 1 => u | 0, 2 => u
      | 1, 0 => u | 1, 1 => 0 | 1, 2 => 2 * u ^ 2
      | 2, 0 => u | 2, 1 => 2 * u ^ 2 | 2, 2 => 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, B', covMatrixBDeriv_apply,
        gaussianKernel_def, Matrix.of_apply]
    · simp
    · rw [hnorm01]; dsimp only [Λ, u]; ring_nf
    · rw [hnorm02]; dsimp only [Λ, u]; ring_nf
    · rw [norm_sub_rev, hnorm01]; dsimp only [Λ, u]; ring_nf
    · simp
    · rw [hnorm12]; dsimp only [Λ]; rw [neg_div, hu2]
    · rw [norm_sub_rev, hnorm02]; dsimp only [Λ, u]; ring_nf
    · rw [norm_sub_rev, hnorm12]; dsimp only [Λ]; rw [neg_div, hu2]
    · simp
  have hBinv_eq : B⁻¹ = (1 - u ^ 2)⁻¹ • Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => 1 + u ^ 2 | 0, 1 => -u | 0, 2 => -u
      | 1, 0 => -u | 1, 1 => 1 | 1, 2 => 0
      | 2, 0 => -u | 2, 1 => 0 | 2, 2 => 1 := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, hB_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_three,
        Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      (first | rw [Matrix.one_apply_eq] | rw [Matrix.one_apply_ne (by decide)]) <;>
      (field_simp [hden_pos.ne']; ring)
  have hM_eq : B⁻¹ * B' * B⁻¹ = (1 - u ^ 2)⁻¹ ^ 2 • Matrix.of fun i j : Fin 3 ↦ match i, j with
      | 0, 0 => -4 * u ^ 2 | 0, 1 => u * (1 + u ^ 2) | 0, 2 => u * (1 + u ^ 2)
      | 1, 0 => u * (1 + u ^ 2) | 1, 1 => -2 * u ^ 2 | 1, 2 => 0
      | 2, 0 => u * (1 + u ^ 2) | 2, 1 => 0 | 2, 2 => -2 * u ^ 2 := by
    rw [hBinv_eq, hB'_eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← sq]
    congr 1; ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  have hI00 : gaussianPriorI 3 0 0 3 = √(27 / 29) := by
    rw [gaussianPriorI_def]; dsimp only
    rw [show (3 : ℝ) / (2 * (3 : ℝ)⁻¹ ^ 2 + 3) = 27 / 29 by norm_num,
      show -(((3 : ℝ)⁻¹ ^ 2) ^ 2 * (0 - 0) ^ 2 + 3 * (3 : ℝ)⁻¹ ^ 2 * (0 ^ 2 + 0 ^ 2)) /
        (2 * (2 * (3 : ℝ)⁻¹ ^ 2 + 3)) = 0 by norm_num, Real.exp_zero, mul_one]
  have hI11 : gaussianPriorI 3 1 1 3 = √(27 / 29) * Real.exp (-(3 / 29 : ℝ)) := by
    rw [gaussianPriorI_def]; dsimp only
    rw [show (3 : ℝ) / (2 * (3 : ℝ)⁻¹ ^ 2 + 3) = 27 / 29 by norm_num,
      show -(((3 : ℝ)⁻¹ ^ 2) ^ 2 * (1 - 1) ^ 2 + 3 * (3 : ℝ)⁻¹ ^ 2 * (1 ^ 2 + 1 ^ 2)) /
        (2 * (2 * (3 : ℝ)⁻¹ ^ 2 + 3)) = -(3 / 29 : ℝ) by norm_num]
  have hI01 : gaussianPriorI 3 0 1 3 = √(27 / 29) * Real.exp (-(14 / 261 : ℝ)) := by
    rw [gaussianPriorI_def]; dsimp only
    rw [show (3 : ℝ) / (2 * (3 : ℝ)⁻¹ ^ 2 + 3) = 27 / 29 by norm_num,
      show -(((3 : ℝ)⁻¹ ^ 2) ^ 2 * (0 - 1) ^ 2 + 3 * (3 : ℝ)⁻¹ ^ 2 * (0 ^ 2 + 1 ^ 2)) /
        (2 * (2 * (3 : ℝ)⁻¹ ^ 2 + 3)) = -(14 / 261 : ℝ) by norm_num]
  have hsumJ : ∀ a b : ℝ,
      (gaussianPriorJa 3 a b 3 + gaussianPriorJb 3 a b 3) / gaussianPriorI 3 a b 3 =
        2 * (1 / (2 * (3 : ℝ)⁻¹ ^ 2 + 3) +
          (a - b) ^ 2 * (((3 : ℝ)⁻¹ ^ 2) ^ 2 + 3 * (3 : ℝ)⁻¹ ^ 2) /
            (2 * (3 : ℝ)⁻¹ ^ 2 + 3) ^ 2 +
          (a ^ 2 + b ^ 2) * 3 ^ 2 / (2 * (2 * (3 : ℝ)⁻¹ ^ 2 + 3) ^ 2)) := by
    intro a b
    have hIpos := gaussianPriorI_pos (by norm_num : (0 : ℝ) < 3) a b (by norm_num : (0 : ℝ) < 3)
    rw [gaussianPriorJa_def, gaussianPriorJb_def, ← mul_add, mul_div_cancel_left₀ _ hIpos.ne']
    ring
  have hsq27 : √(27 / 29 : ℝ) * √(27 / 29 : ℝ) = 27 / 29 := by
    rw [← sq, Real.sq_sqrt (by norm_num)]
  have hcoord : ∀ a : Fin 3, ∀ i : Fin 2, witnessTrainPts2D a i = match a, i with
      | 0, 0 => 0 | 0, 1 => 0
      | 1, 0 => 1 | 1, 1 => 0
      | 2, 0 => 0 | 2, 1 => 1 := fun a i ↦ by fin_cases a <;> fin_cases i <;> rfl
  let J := priorMatrixJ P θ_pts Λ
  have hJsym := (priorMatrix_isSymm P θ_pts Λ).2.1
  have hJ00 : J 0 0 = (27 / 29 : ℝ) * (36 / 29) := by
    dsimp only [J, Λ]; rw [witness2D_J_eval 0 0]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hcoord, hI00, hsumJ]
    rw [hsq27]; norm_num
  have hJ11 : J 1 1 = (27 / 29 : ℝ) * Real.exp (-(3 / 29 : ℝ)) * (2502 / 841) := by
    dsimp only [J, Λ]; rw [witness2D_J_eval 1 1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hcoord, hI11, hI00, hsumJ]
    rw [show √(27 / 29 : ℝ) * Real.exp (-(3 / 29 : ℝ)) * √(27 / 29 : ℝ) =
      (√(27 / 29 : ℝ) * √(27 / 29 : ℝ)) * Real.exp (-(3 / 29 : ℝ)) by ring, hsq27]
    norm_num [mul_assoc]
  have hJ22 : J 2 2 = J 1 1 := by
    dsimp only [J, Λ]; rw [witness2D_J_eval 2 2, witness2D_J_eval 1 1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hcoord]; ring
  have hJ01 : J 0 1 = (27 / 29 : ℝ) * Real.exp (-(14 / 261 : ℝ)) * (1829 / 841) := by
    dsimp only [J, Λ]; rw [witness2D_J_eval 0 1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hcoord, hI01, hI00, hsumJ]
    rw [show √(27 / 29 : ℝ) * Real.exp (-(14 / 261 : ℝ)) * √(27 / 29 : ℝ) =
      (√(27 / 29 : ℝ) * √(27 / 29 : ℝ)) * Real.exp (-(14 / 261 : ℝ)) by ring, hsq27]
    norm_num [mul_assoc]
  have hJ02 : J 0 2 = J 0 1 := by
    dsimp only [J, Λ]; rw [witness2D_J_eval 0 2, witness2D_J_eval 0 1]
    simp only [Fin.sum_univ_two, Fin.prod_univ_two, hcoord]; ring
  have hJ10 : J 1 0 = J 0 1 := hJsym.apply 0 1
  have hJ20 : J 2 0 = J 0 2 := hJsym.apply 0 2
  have htr_eq : (J * B⁻¹ * B' * B⁻¹).trace =
      (27 / 29 : ℝ) * (4 * u / ((1 - u ^ 2) ^ 2 * 841)) *
        (1829 * (1 + u ^ 2) * Real.exp (-(14 / 261 : ℝ)) -
          u * (1044 + 2502 * Real.exp (-(3 / 29 : ℝ)))) := by
    rw [show J * B⁻¹ * B' * B⁻¹ = J * (B⁻¹ * B' * B⁻¹) by simp only [Matrix.mul_assoc], hM_eq,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.of_apply, hJ22, hJ10, hJ20, hJ02]
    rw [hJ00, hJ11, hJ01]; field_simp [hden_pos.ne']; ring
  have hu_lo : (17 / 18 : ℝ) ≤ u := by
    dsimp only [u]; linarith [Real.add_one_le_exp (-(1 / 18 : ℝ))]
  have hu_hi : u ≤ 18 / 19 := by
    have h1 : (19 / 18 : ℝ) ≤ Real.exp (1 / 18 : ℝ) := by
      linarith [Real.add_one_le_exp (1 / 18 : ℝ)]
    rw [show u = (Real.exp (1 / 18 : ℝ))⁻¹ from by dsimp only [u]; rw [← Real.exp_neg]]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1 |>.trans (by norm_num)
  have he14_lo : (247 / 261 : ℝ) ≤ Real.exp (-(14 / 261 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(14 / 261 : ℝ))]
  have he3_hi : Real.exp (-(3 / 29 : ℝ)) ≤ 29 / 32 := by
    have h1 : (32 / 29 : ℝ) ≤ Real.exp (3 / 29 : ℝ) := by
      linarith [Real.add_one_le_exp (3 / 29 : ℝ)]
    rw [Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by norm_num)).mpr h1 |>.trans (by norm_num)
  have hdiff_pos : 0 < 1829 * (1 + u ^ 2) * Real.exp (-(14 / 261 : ℝ)) -
      u * (1044 + 2502 * Real.exp (-(3 / 29 : ℝ))) := by
    have h1 : 1829 * (1 + (17 / 18 : ℝ) ^ 2) * (247 / 261) ≤
        1829 * (1 + u ^ 2) * Real.exp (-(14 / 261 : ℝ)) := by
      have hsq : (17 / 18 : ℝ) ^ 2 ≤ u ^ 2 := by nlinarith
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) he14_lo
        (by norm_num) (by positivity)
    have h2 : u * (1044 + 2502 * Real.exp (-(3 / 29 : ℝ))) ≤
        (18 / 19 : ℝ) * (1044 + 2502 * (29 / 32)) :=
      mul_le_mul hu_hi (by linarith) (by positivity) (by positivity)
    linarith [show (18 / 19 : ℝ) * (1044 + 2502 * (29 / 32)) <
      1829 * (1 + (17 / 18 : ℝ) ^ 2) * (247 / 261) by norm_num]
  have htr_pos : 0 < (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace := by
    change 0 < (J * B⁻¹ * B' * B⁻¹).trace
    rw [htr_eq]; positivity
  refine ⟨hB, hWpos, htr_pos, ?_⟩
  rw [hacc, accuracyMetricTrace_def, literalAccuracyTrace_def, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin]
  intro heq
  have hmul_pos : 0 < (W_ΛΛ / Λ ^ 6) * (priorMatrixJ P θ_pts Λ * B⁻¹ * B' * B⁻¹).trace :=
    mul_pos (div_pos hWpos (by norm_num [Λ])) htr_pos
  norm_num at heq
  linarith

/-- Literal 1D Gaussian prior integral `J_{ab;ai}` from `eq:guassianbeta`
(`smooth_optimize.tex:136`) using the multi-dimensional squared distance `d2 = ‖θ_a - θ_b‖²`
in place of `(a - b)²`. -/
def literalGaussianPriorJa (β a b Λ d2 : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  gaussianPriorI β a b Λ * (1 / lam + d2 * (γ ^ 2 + β * γ) / lam ^ 2 +
    (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) + β * (a ^ 2 - b ^ 2) / (2 * lam))

/-- Definitional unfolding of `literalGaussianPriorJa`. -/
theorem literalGaussianPriorJa_def (β a b Λ d2 : ℝ) :
    literalGaussianPriorJa β a b Λ d2 =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      gaussianPriorI β a b Λ * (1 / lam + d2 * (γ ^ 2 + β * γ) / lam ^ 2 +
        (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) + β * (a ^ 2 - b ^ 2) / (2 * lam)) := rfl

/-- Literal 1D Gaussian prior integral `J_{ab;bi}` from `eq:guassianbeta`
(`smooth_optimize.tex:142`) using the multi-dimensional squared distance `d2 = ‖θ_a - θ_b‖²`
in place of `(a - b)²`. -/
def literalGaussianPriorJb (β a b Λ d2 : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
  gaussianPriorI β a b Λ * (1 / lam + d2 * (γ ^ 2 + β * γ) / lam ^ 2 +
    (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) - β * (a ^ 2 - b ^ 2) / (2 * lam))

/-- Definitional unfolding of `literalGaussianPriorJb`. -/
theorem literalGaussianPriorJb_def (β a b Λ d2 : ℝ) :
    literalGaussianPriorJb β a b Λ d2 =
      let γ := Λ⁻¹ ^ 2; let lam := 2 * γ + β
      gaussianPriorI β a b Λ * (1 / lam + d2 * (γ ^ 2 + β * γ) / lam ^ 2 +
        (a ^ 2 + b ^ 2) * β ^ 2 / (2 * lam ^ 2) - β * (a ^ 2 - b ^ 2) / (2 * lam)) := rfl

/-- Counterexample for `eq:guassianbeta` (`smooth_optimize.tex:136,142`): for `N = 2`,
`θ_a = (0, 0)`, `θ_b = (0, 1)`, `β = 3`, `Λ = 3`, and coordinate `i = 0`,
`prior1DJa (gaussianPriorPDF 3) 0 0 3` and `prior1DJb (gaussianPriorPDF 3) 0 0 3` strictly differ
from `literalGaussianPriorJa` and `literalGaussianPriorJb` evaluated at `‖θ_a - θ_b‖² = 1`. -/
theorem erratum_gaussianPriorJ_multiD_norm :
    let θa : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let θb : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    prior1DJa (gaussianPriorPDF 3) (θa 0) (θb 0) 3 ≠
        literalGaussianPriorJa 3 (θa 0) (θb 0) 3 (‖θa - θb‖ ^ 2) ∧
      prior1DJb (gaussianPriorPDF 3) (θa 0) (θb 0) 3 ≠
        literalGaussianPriorJb 3 (θa 0) (θb 0) 3 (‖θa - θb‖ ^ 2) := by
  intro θa θb
  have hnorm : ‖θa - θb‖ ^ 2 = 1 := by
    simp [θa, θb, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have h0a : θa 0 = 0 := rfl
  have h0b : θb 0 = 0 := rfl
  rw [prior1DJa_gaussianPriorPDF (by norm_num) (by norm_num),
    prior1DJb_gaussianPriorPDF (by norm_num) (by norm_num),
    hnorm, h0a, h0b, gaussianPriorJa_def, gaussianPriorJb_def,
    literalGaussianPriorJa_def, literalGaussianPriorJb_def]
  have hIpos : 0 < gaussianPriorI 3 0 0 3 := gaussianPriorI_pos (by norm_num) 0 0 (by norm_num)
  constructor <;> · intro heq; have h2 := mul_left_cancel₀ hIpos.ne' heq; norm_num at h2

/-- Literal uniform `q` factor from `eq:uniformthetamax` (`smooth_optimize.tex:173`), writing
`√π * γ` in place of `√(π / γ)`. -/
def literalUniformQ (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2
  (1 / 2) * √Real.pi * γ * (TauCeti.Real.erf (√γ * uniformPriorThetaPlus tmax a b) -
    TauCeti.Real.erf (√γ * uniformPriorThetaMinus tmax a b))

/-- Definitional unfolding of `literalUniformQ`. -/
theorem literalUniformQ_def (tmax a b Λ : ℝ) :
    literalUniformQ tmax a b Λ =
      let γ := Λ⁻¹ ^ 2
      (1 / 2) * √Real.pi * γ * (TauCeti.Real.erf (√γ * uniformPriorThetaPlus tmax a b) -
        TauCeti.Real.erf (√γ * uniformPriorThetaMinus tmax a b)) := rfl

/-- Literal uniform `I_{ab;i}` from `eq:uniformthetamax` (`smooth_optimize.tex:181`) using
`literalUniformQ`. -/
def literalUniformI (tmax a b Λ : ℝ) : ℝ :=
  uniformPriorP tmax a b Λ * literalUniformQ tmax a b Λ

/-- Definitional unfolding of `literalUniformI`. -/
theorem literalUniformI_def (tmax a b Λ : ℝ) :
    literalUniformI tmax a b Λ = uniformPriorP tmax a b Λ * literalUniformQ tmax a b Λ := rfl

/-- Literal uniform `J_{ab;ai}` from `eq:uniformthetamax` (`smooth_optimize.tex:183`) with `- Δθ²`
(and repaired `I_{ab;i}`, isolating the `- Δθ²` sign discrepancy). -/
def literalUniformJaSignOnly (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
  let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
  let p := uniformPriorP tmax a b Λ
  (1 / (2 * γ) - dth ^ 2) * uniformPriorI tmax a b Λ -
    (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ +
    p * Real.exp (-γ * thp ^ 2) * dth / γ - p * Real.exp (-γ * thm ^ 2) * dth / γ

/-- Definitional unfolding of `literalUniformJaSignOnly`. -/
theorem literalUniformJaSignOnly_def (tmax a b Λ : ℝ) :
    literalUniformJaSignOnly tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
      let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
      let p := uniformPriorP tmax a b Λ
      (1 / (2 * γ) - dth ^ 2) * uniformPriorI tmax a b Λ -
        (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ +
        p * Real.exp (-γ * thp ^ 2) * dth / γ - p * Real.exp (-γ * thm ^ 2) * dth / γ := rfl

/-- Literal uniform `J_{ab;bi}` from `eq:uniformthetamax` (`smooth_optimize.tex:186`) with `- Δθ²`
(and repaired `I_{ab;i}`, isolating the `- Δθ²` sign discrepancy). -/
def literalUniformJbSignOnly (tmax a b Λ : ℝ) : ℝ :=
  let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
  let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
  let p := uniformPriorP tmax a b Λ
  (1 / (2 * γ) - dth ^ 2) * uniformPriorI tmax a b Λ -
    (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ -
    p * Real.exp (-γ * thp ^ 2) * dth / γ + p * Real.exp (-γ * thm ^ 2) * dth / γ

/-- Definitional unfolding of `literalUniformJbSignOnly`. -/
theorem literalUniformJbSignOnly_def (tmax a b Λ : ℝ) :
    literalUniformJbSignOnly tmax a b Λ =
      let γ := Λ⁻¹ ^ 2; let dth := uniformPriorDeltaTheta a b
      let thp := uniformPriorThetaPlus tmax a b; let thm := uniformPriorThetaMinus tmax a b
      let p := uniformPriorP tmax a b Λ
      (1 / (2 * γ) - dth ^ 2) * uniformPriorI tmax a b Λ -
        (1 / (2 * γ)) * p * uniformPriorR tmax a b Λ -
        p * Real.exp (-γ * thp ^ 2) * dth / γ + p * Real.exp (-γ * thm ^ 2) * dth / γ := rfl

/-- Counterexample for `eq:uniformthetamax` (`smooth_optimize.tex:173,183-187`): at `θ_max = 1`,
`Λ = 2` (`γ = 1/4 ≠ 1`), `a = 1/2`, `b = -1/2` (`Δθ = 1/2 ≠ 0`), both the `q = (1/2) √π γ`
formula (`literalUniformI`) and the `- Δθ²` sign in `J_{ab;ai}`, `J_{ab;bi}`
(`literalUniformJaSignOnly`, `literalUniformJbSignOnly`) strictly disagree with the exact 1D
uniform integrals. -/
theorem erratum_uniformPrior_q_and_J :
    let tmax : ℝ := 1; let Λ : ℝ := 2; let a : ℝ := 1 / 2; let b : ℝ := -(1 / 2 : ℝ)
    prior1DI (uniformPriorPDF tmax) a b Λ ≠ literalUniformI tmax a b Λ ∧
      prior1DJa (uniformPriorPDF tmax) a b Λ ≠ literalUniformJaSignOnly tmax a b Λ ∧
      prior1DJb (uniformPriorPDF tmax) a b Λ ≠ literalUniformJbSignOnly tmax a b Λ := by
  intro tmax Λ a b
  have hIpos : 0 < uniformPriorI tmax a b Λ := uniformPriorI_pos (by norm_num) a b (by norm_num)
  have hppos : 0 < uniformPriorP tmax a b Λ := by
    rw [uniformPriorP_def]; positivity
  have hlt : uniformPriorThetaMinus tmax a b < uniformPriorThetaPlus tmax a b := by
    simp [uniformPriorThetaMinus_def, uniformPriorThetaPlus_def, tmax]
  have hd_pos : 0 < TauCeti.Real.erf (√(Λ⁻¹ ^ 2) * uniformPriorThetaPlus tmax a b) -
      TauCeti.Real.erf (√(Λ⁻¹ ^ 2) * uniformPriorThetaMinus tmax a b) :=
    sub_pos.mpr (TauCeti.Real.strictMono_erf (mul_lt_mul_of_pos_left hlt (by positivity)))
  have h1 : uniformPriorI tmax a b Λ ≠ literalUniformI tmax a b Λ := by
    rw [uniformPriorI_def, literalUniformI_def, uniformPriorQ_def, literalUniformQ_def]
    have hs : √(Real.pi / (Λ⁻¹ ^ 2)) ≠ √Real.pi * Λ⁻¹ ^ 2 := by
      dsimp only [Λ]
      rw [Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv,
        show (√((2 : ℝ)⁻¹ ^ 2))⁻¹ = 2 by rw [Real.sqrt_sq (by norm_num)]; norm_num]
      intro heq
      have hsq : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hnum := mul_left_cancel₀ hsq heq
      norm_num at hnum
    intro heq
    have hq := mul_left_cancel₀ hppos.ne' heq
    have hd := mul_right_cancel₀ hd_pos.ne' hq
    exact hs (mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) (by linarith))
  have hdt : uniformPriorDeltaTheta a b = 1 / 2 := by
    simp [uniformPriorDeltaTheta_def, a, b]
  refine ⟨?_, ?_, ?_⟩
  · rw [prior1DI_uniformPriorPDF (by norm_num) a b (by norm_num)]; exact h1
  · rw [prior1DJa_uniformPriorPDF (by norm_num) a b (by norm_num),
      uniformPriorJa_def, literalUniformJaSignOnly_def, hdt]
    intro heq; linarith
  · rw [prior1DJb_uniformPriorPDF (by norm_num) a b (by norm_num),
      uniformPriorJb_def, literalUniformJbSignOnly_def, hdt]
    intro heq; linarith

/-- Counterexample for `smooth_optimize.tex:230`: at `N = 2`, `K = 1`, the ratio of degree-`K + 1`
monomials to degree-`K` monomials is `(N + K) / (K + 1) = 3 / 2`, not `(N + K) / K = 3`. -/
theorem erratum_monomial_ratio_denominator :
    numCoeffsExactOrder 2 2 = 3 ∧ numCoeffsExactOrder 2 1 = 2 ∧
      (((2 + 1 : ℕ) : ℝ) / ((1 + 1 : ℕ) : ℝ)) * (numCoeffsExactOrder 2 1 : ℝ) =
        (numCoeffsExactOrder 2 2 : ℝ) ∧
      (((2 + 1 : ℕ) : ℝ) / (1 : ℝ)) * (numCoeffsExactOrder 2 1 : ℝ) ≠
        (numCoeffsExactOrder 2 2 : ℝ) := by
  have h22 : numCoeffsExactOrder 2 2 = 3 := by
    rw [numCoeffsExactOrder_eq_choose]; decide
  have h21 : numCoeffsExactOrder 2 1 = 2 := by
    rw [numCoeffsExactOrder_eq_choose]; decide
  rw [h22, h21]; refine ⟨rfl, rfl, by norm_num, by norm_num⟩

end OptimizeErrata

end Papers.arxiv_2610_29685
