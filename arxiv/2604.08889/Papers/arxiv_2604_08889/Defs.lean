module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Osvaldo Angtuncio Hernández, Oscar
   Peralta, "Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes
   with Rational Jumps", arXiv:2604.08889v1, https://arxiv.org/abs/2604.08889. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.MatrixExponentialExt
public import PaperLib.Probability.LevyProcess.ScaleFunction

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.LinearAlgebra.Matrix.Metzler
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rational Laplace–Stieltjes Transforms and Matrix-Exponential Laplace Exponents

This module formalizes Section 2.1 (`eq:levy_khintchine`–`eq:scale_transform`) and the unkilled
matrix-exponential Laplace exponent (`eq:psi_ME_final`) of Angtuncio Hernández and Peralta,
*Matrix Representations for Scale Functions of Spectrally Negative Lévy Processes with Rational
Jumps* (arXiv:2604.08889v1), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2604_08889.rationalNumerPoly`, `rationalDenomPoly`, `rationalLST`,
  `IsRationalLST`: numerator and monic denominator polynomials of a rational Laplace–Stieltjes
  transform of order `p`, rational evaluation `P(θ) / Q(θ)`, probability-measure rationality
  predicate, and the normalization theorem `b_1 = a_p > 0` (`L(0) = 1`).
* `Papers.arxiv_2604_08889.compoundPoissonPsi`, `meLaplaceExponent`: compound-Poisson and
  matrix-exponential Laplace exponents `ψ(θ) = d θ + (1/2) σ² θ² + λ (L(θ) - 1)`, together with
  resolvent differentiation `HasDerivAt`, integral representation of `ψ'`, convexity, continuity,
  coercivity `ψ(θ) → +∞`, and characterizations of the largest root
  `Φ_q = laplaceRightInverse ψ q`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Polynomial Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator NNReal Topology

namespace Papers.arxiv_2604_08889

/-! ### 1. Rational Laplace–Stieltjes Transforms -/

section RationalLST

/-- Numerator polynomial `b_1 + b_2 θ + ⋯ + b_p θ^{p - 1}` of a rational Laplace–Stieltjes
transform of order `p`, indexed by `b : Fin p → ℝ` with `b j` multiplying `X ^ (j : ℕ)`. -/
def rationalNumerPoly {p : ℕ} (b : Fin p → ℝ) : ℝ[X] :=
  ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ)

theorem rationalNumerPoly_def {p : ℕ} (b : Fin p → ℝ) :
    rationalNumerPoly b = ∑ j : Fin p, Polynomial.C (b j) * Polynomial.X ^ (j : ℕ) := by rfl

/-- Evaluation of `rationalNumerPoly b` at `θ : ℝ`. -/
@[simp, grind =]
theorem eval_rationalNumerPoly {p : ℕ} (b : Fin p → ℝ) (θ : ℝ) :
    (rationalNumerPoly b).eval θ = ∑ j : Fin p, b j * θ ^ (j : ℕ) := by
  rw [rationalNumerPoly_def, ← Polynomial.coe_evalRingHom, map_sum]
  simp

/-- At `θ = 0` with `0 < p`, `(rationalNumerPoly b).eval 0 = b ⟨0, hp⟩`. -/
theorem eval_rationalNumerPoly_zero {p : ℕ} (hp : 0 < p) (b : Fin p → ℝ) :
    (rationalNumerPoly b).eval 0 = b ⟨0, hp⟩ := by
  rw [eval_rationalNumerPoly]
  rw [Finset.sum_eq_single ⟨0, hp⟩]
  · simp
  · intro j _ hj
    have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
    simp [zero_pow hj0]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Either `rationalNumerPoly b = 0` or its `natDegree` is strictly less than `p`. -/
theorem eq_zero_or_natDegree_rationalNumerPoly_lt {p : ℕ} (b : Fin p → ℝ) :
    rationalNumerPoly b = 0 ∨ (rationalNumerPoly b).natDegree < p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · left
    simp [rationalNumerPoly_def]
  · right
    rw [rationalNumerPoly_def]
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hp, fun j _ ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_
    simp

/-- Monic denominator polynomial `θ^p + a_1 θ^{p - 1} + ⋯ + a_{p - 1} θ + a_p` of a rational
Laplace–Stieltjes transform of order `p`, indexed by `a : Fin p → ℝ`
(`a 0 = a_1, …, a (p-1) = a_p`). -/
def rationalDenomPoly {p : ℕ} (a : Fin p → ℝ) : ℝ[X] :=
  Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (p - 1 - (j : ℕ))

theorem rationalDenomPoly_def {p : ℕ} (a : Fin p → ℝ) :
    rationalDenomPoly a =
      Polynomial.X ^ p + ∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (p - 1 - (j : ℕ)) := by
  rfl

/-- Evaluation of `rationalDenomPoly a` at `θ : ℝ`. -/
@[simp, grind =]
theorem eval_rationalDenomPoly {p : ℕ} (a : Fin p → ℝ) (θ : ℝ) :
    (rationalDenomPoly a).eval θ = θ ^ p + ∑ j : Fin p, a j * θ ^ (p - 1 - (j : ℕ)) := by
  rw [rationalDenomPoly_def, ← Polynomial.coe_evalRingHom, map_add, map_sum]
  simp

/-- At `θ = 0` with `0 < p`, `(rationalDenomPoly a).eval 0 = a ⟨p - 1, _⟩`. -/
theorem eval_rationalDenomPoly_zero {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    (rationalDenomPoly a).eval 0 = a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by
  rw [eval_rationalDenomPoly, zero_pow hp.ne', zero_add]
  rw [Finset.sum_eq_single ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩]
  · simp
  · intro j _ hj
    have hj_ne : (j : ℕ) ≠ p - 1 := fun h ↦ hj (Fin.ext h)
    have hsub_ne : p - 1 - (j : ℕ) ≠ 0 := by omega
    simp [zero_pow hsub_ne]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma degree_sum_rationalDenom_lt {p : ℕ} (a : Fin p → ℝ) :
    (∑ j : Fin p, Polynomial.C (a j) * Polynomial.X ^ (p - 1 - (j : ℕ))).degree <
      (Polynomial.X ^ p : ℝ[X]).degree := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [Polynomial.degree_X_pow]
    refine Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hp, fun j _ ↦ (Polynomial.natDegree_C_mul_le _ _).trans_lt ?_⟩
    rw [Polynomial.natDegree_X_pow]
    exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt hp zero_lt_one)

/-- `rationalDenomPoly a` is monic of degree `p`. -/
theorem monic_rationalDenomPoly {p : ℕ} (a : Fin p → ℝ) : (rationalDenomPoly a).Monic := by
  rw [rationalDenomPoly_def]
  exact (Polynomial.monic_X_pow p).add_of_left (degree_sum_rationalDenom_lt a)

/-- The `natDegree` of `rationalDenomPoly a` equals `p`. -/
@[simp, grind =]
theorem natDegree_rationalDenomPoly {p : ℕ} (a : Fin p → ℝ) :
    (rationalDenomPoly a).natDegree = p := by
  rw [rationalDenomPoly_def,
    Polynomial.natDegree_add_eq_left_of_degree_lt (degree_sum_rationalDenom_lt a),
    Polynomial.natDegree_X_pow]

/-- The degree of `rationalNumerPoly b` is strictly smaller than that of `rationalDenomPoly a`
whenever `0 < p`. -/
theorem degree_rationalNumerPoly_lt_rationalDenomPoly {p : ℕ} (hp : 0 < p)
    (a b : Fin p → ℝ) :
    (rationalNumerPoly b).degree < (rationalDenomPoly a).degree := by
  rw [Polynomial.degree_eq_natDegree (monic_rationalDenomPoly a).ne_zero,
    natDegree_rationalDenomPoly]
  rcases eq_zero_or_natDegree_rationalNumerPoly_lt b with h0 | hlt
  · rw [h0, Polynomial.degree_zero]
    exact (WithBot.bot_lt_coe 0).trans_le (WithBot.coe_le_coe.mpr hp.le)
  · exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hlt)

/-- Rational Laplace–Stieltjes transform function `L(θ) = P(θ) / Q(θ)`. -/
def rationalLST {p : ℕ} (a b : Fin p → ℝ) (θ : ℝ) : ℝ :=
  (rationalNumerPoly b).eval θ / (rationalDenomPoly a).eval θ

theorem rationalLST_def {p : ℕ} (a b : Fin p → ℝ) :
    rationalLST a b = fun θ ↦ (rationalNumerPoly b).eval θ / (rationalDenomPoly a).eval θ := by
  rfl

@[simp, grind =]
theorem rationalLST_apply {p : ℕ} (a b : Fin p → ℝ) (θ : ℝ) :
    rationalLST a b θ = (rationalNumerPoly b).eval θ / (rationalDenomPoly a).eval θ := by
  rfl

/-- At `θ = 0` with `0 < p`, `rationalLST a b 0 = b ⟨0, hp⟩ / a ⟨p - 1, _⟩`. -/
theorem rationalLST_zero {p : ℕ} (hp : 0 < p) (a b : Fin p → ℝ) :
    rationalLST a b 0 = b ⟨0, hp⟩ / a ⟨p - 1, Nat.sub_lt hp zero_lt_one⟩ := by
  rw [rationalLST_apply, eval_rationalNumerPoly_zero hp, eval_rationalDenomPoly_zero hp]

/-- A probability measure `F` on `(0, ∞)` has a **rational Laplace–Stieltjes transform** of order
`p` with parameter vectors `(a, b)` if `0 < p`, `F` is a probability measure supported on `(0, ∞)`,
`rationalNumerPoly b` and `rationalDenomPoly a` are coprime in `ℝ[X]`, `rationalDenomPoly a` is
nonzero on `[0, ∞)`, and `∫ x, e^{-θ x} ∂F = rationalLST a b θ` for all `θ ≥ 0`. -/
def IsRationalLST (p : ℕ) (a b : Fin p → ℝ) (F : Measure ℝ) : Prop :=
  0 < p ∧
    IsProbabilityMeasure F ∧
    F (Iic 0) = 0 ∧
    IsCoprime (rationalNumerPoly b) (rationalDenomPoly a) ∧
    (∀ θ ≥ (0 : ℝ), (rationalDenomPoly a).eval θ ≠ 0) ∧
    ∀ θ ≥ (0 : ℝ), ∫ x, Real.exp (-θ * x) ∂F = rationalLST a b θ

theorem isRationalLST_def (p : ℕ) (a b : Fin p → ℝ) (F : Measure ℝ) :
    IsRationalLST p a b F =
      (0 < p ∧
        IsProbabilityMeasure F ∧
        F (Iic 0) = 0 ∧
        IsCoprime (rationalNumerPoly b) (rationalDenomPoly a) ∧
        (∀ θ ≥ (0 : ℝ), (rationalDenomPoly a).eval θ ≠ 0) ∧
        ∀ θ ≥ (0 : ℝ), ∫ x, Real.exp (-θ * x) ∂F = rationalLST a b θ) := by rfl

@[simp, grind =]
theorem isRationalLST_iff {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ} :
    IsRationalLST p a b F ↔
      0 < p ∧
        IsProbabilityMeasure F ∧
        F (Iic 0) = 0 ∧
        IsCoprime (rationalNumerPoly b) (rationalDenomPoly a) ∧
        (∀ θ ≥ (0 : ℝ), (rationalDenomPoly a).eval θ ≠ 0) ∧
        ∀ θ ≥ (0 : ℝ), ∫ x, Real.exp (-θ * x) ∂F = rationalLST a b θ := by rfl

theorem IsRationalLST.pos {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : 0 < p := h.1

theorem IsRationalLST.isProbabilityMeasure {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : IsProbabilityMeasure F := h.2.1

theorem IsRationalLST.measure_Iic_zero {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : F (Iic 0) = 0 := h.2.2.1

theorem IsRationalLST.ae_pos {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : ∀ᵐ x ∂F, 0 < x := by
  rw [ae_iff]
  have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
  exact hset ▸ h.measure_Iic_zero

theorem IsRationalLST.isCoprime {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : IsCoprime (rationalNumerPoly b) (rationalDenomPoly a) :=
  h.2.2.2.1

theorem IsRationalLST.eval_denom_ne_zero {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) {θ : ℝ} (hθ : 0 ≤ θ) :
    (rationalDenomPoly a).eval θ ≠ 0 := h.2.2.2.2.1 θ hθ

theorem IsRationalLST.integral_exp_neg_mul {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x, Real.exp (-θ * x) ∂F = rationalLST a b θ := h.2.2.2.2.2 θ hθ

/-- For `0 < p`, the monic polynomial `rationalDenomPoly a` diverges to `+∞` as `θ → +∞`. -/
theorem tendsto_eval_rationalDenomPoly_atTop {p : ℕ} (hp : 0 < p) (a : Fin p → ℝ) :
    Tendsto (fun θ : ℝ ↦ (rationalDenomPoly a).eval θ) atTop atTop := by
  refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := rationalDenomPoly a) ?_ ?_
  · rw [Polynomial.degree_eq_natDegree (monic_rationalDenomPoly a).ne_zero,
      natDegree_rationalDenomPoly]
    exact WithBot.coe_pos.mpr hp
  · rw [(monic_rationalDenomPoly a).leadingCoeff]
    exact zero_le_one

/-- When `0 < p` and `rationalDenomPoly a` has no zeros on `[0, ∞)`, it is strictly positive
everywhere on `[0, ∞)`. -/
theorem eval_rationalDenomPoly_pos_of_ne_zero {p : ℕ} (hp : 0 < p) {a : Fin p → ℝ}
    (hne : ∀ θ ≥ (0 : ℝ), (rationalDenomPoly a).eval θ ≠ 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    0 < (rationalDenomPoly a).eval θ := by
  by_contra hle
  push Not at hle
  have hlt : (rationalDenomPoly a).eval θ < 0 := lt_of_le_of_ne hle (hne θ hθ)
  obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp (tendsto_eval_rationalDenomPoly_atTop hp a)) 1
  let T : ℝ := max θ M
  have hθT : θ ≤ T := le_max_left θ M
  have hT_pos : 0 < (rationalDenomPoly a).eval T :=
    zero_lt_one.trans_le (hM T (le_max_right θ M))
  have hcont : ContinuousOn (fun u : ℝ ↦ (rationalDenomPoly a).eval u) (Icc θ T) :=
    (rationalDenomPoly a).continuous.continuousOn
  have hmem : (0 : ℝ) ∈ Icc ((rationalDenomPoly a).eval θ) ((rationalDenomPoly a).eval T) :=
    ⟨hlt.le, hT_pos.le⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hθT hcont hmem
  exact hne u (hθ.trans hu.1) hu0

/-- Normalization at `θ = 0` for `IsRationalLST`: `rationalLST a b 0 = 1`. -/
theorem IsRationalLST.rationalLST_zero_eq_one {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) : rationalLST a b 0 = 1 := by
  have hP := h.isProbabilityMeasure
  have h0 := h.integral_exp_neg_mul le_rfl
  simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
    mul_one] at h0
  exact h0.symm

/-- Normalization of coefficients (`b_1 = a_p > 0` and `a_p ≠ 0`) for any rational
Laplace–Stieltjes transform of order `p`. -/
theorem IsRationalLST.coeff_zero_eq_last_and_pos {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) :
    b ⟨0, h.pos⟩ = a ⟨p - 1, Nat.sub_lt h.pos zero_lt_one⟩ ∧
      0 < a ⟨p - 1, Nat.sub_lt h.pos zero_lt_one⟩ ∧
      a ⟨p - 1, Nat.sub_lt h.pos zero_lt_one⟩ ≠ 0 := by
  have hap_pos : 0 < a ⟨p - 1, Nat.sub_lt h.pos zero_lt_one⟩ := by
    rw [← eval_rationalDenomPoly_zero h.pos a]
    exact eval_rationalDenomPoly_pos_of_ne_zero h.pos h.2.2.2.2.1 le_rfl
  have hdiv : b ⟨0, h.pos⟩ / a ⟨p - 1, Nat.sub_lt h.pos zero_lt_one⟩ = 1 := by
    rw [← rationalLST_zero h.pos a b]
    exact h.rationalLST_zero_eq_one
  exact ⟨(div_eq_one_iff_eq hap_pos.ne').mp hdiv, hap_pos, hap_pos.ne'⟩

/-- Nonnegativity and upper bound `0 ≤ rationalLST a b θ ≤ 1` for `θ ≥ 0` under `IsRationalLST`. -/
theorem IsRationalLST.rationalLST_mem_Icc {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) {θ : ℝ} (hθ : 0 ≤ θ) :
    rationalLST a b θ ∈ Icc (0 : ℝ) 1 := by
  have hP := h.isProbabilityMeasure
  rw [← h.integral_exp_neg_mul hθ]
  refine ⟨integral_nonneg fun x ↦ Real.exp_nonneg _, ?_⟩
  have hae : ∀ᵐ x ∂F, Real.exp (-θ * x) ≤ 1 := by
    filter_upwards [h.ae_pos] with x hx
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-θ * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) F := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
    filter_upwards [hae] with x hx
    rwa [Real.norm_of_nonneg (Real.exp_nonneg _)]
  calc ∫ x, Real.exp (-θ * x) ∂F
      ≤ ∫ _, (1 : ℝ) ∂F := integral_mono_ae hint (integrable_const 1) hae
    _ = 1 := by simp

end RationalLST

/-! ### 2. Compound Poisson and Matrix-Exponential Laplace Exponents -/

section LaplaceExponents

/-- Compound Poisson spectrally negative Laplace exponent
`ψ(θ) = d θ + (1/2) σ² θ² + λ ∫_{(0, ∞)} (e^{-θ x} - 1) ∂F`. -/
def compoundPoissonPsi (d σ lam : ℝ) (F : Measure ℝ) (θ : ℝ) : ℝ :=
  d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * ∫ x in Ioi (0 : ℝ), (Real.exp (-θ * x) - 1) ∂F

theorem compoundPoissonPsi_def (d σ lam : ℝ) (F : Measure ℝ) :
    compoundPoissonPsi d σ lam F =
      fun θ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 +
        lam * ∫ x in Ioi (0 : ℝ), (Real.exp (-θ * x) - 1) ∂F := by rfl

@[simp, grind =]
theorem compoundPoissonPsi_apply (d σ lam : ℝ) (F : Measure ℝ) (θ : ℝ) :
    compoundPoissonPsi d σ lam F θ =
      d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 +
        lam * ∫ x in Ioi (0 : ℝ), (Real.exp (-θ * x) - 1) ∂F := by rfl

/-- At `θ = 0`, `compoundPoissonPsi d σ lam F 0 = 0`. -/
@[grind =]
theorem compoundPoissonPsi_zero (d σ lam : ℝ) (F : Measure ℝ) :
    compoundPoissonPsi d σ lam F 0 = 0 := by simp

private lemma integrable_exp_neg_mul_of_measure_Iic_zero {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF0 : F (Iic 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    Integrable (fun x : ℝ ↦ Real.exp (-θ * x)) F := by
  have hae : ∀ᵐ x ∂F, 0 < x := by
    rw [ae_iff]
    have hset : {x : ℝ | ¬ 0 < x} = Iic 0 := by ext x; simp
    exact hset ▸ hF0
  have hmeas : Measurable (fun x : ℝ ↦ Real.exp (-θ * x)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)
  refine Integrable.mono' (integrable_const (1 : ℝ)) hmeas.aestronglyMeasurable ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (by nlinarith)

/-- When `F` is a probability measure supported on `(0, ∞)`, `compoundPoissonPsi` equals
`d θ + (1/2) σ² θ² + λ ((∫ x, e^{-θ x} ∂F) - 1)` for all `θ ≥ 0`. -/
theorem compoundPoissonPsi_eq_lst (d σ lam : ℝ) {F : Measure ℝ} [IsProbabilityMeasure F]
    (hF0 : F (Iic 0) = 0) {θ : ℝ} (hθ : 0 ≤ θ) :
    compoundPoissonPsi d σ lam F θ =
      d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * ((∫ x, Real.exp (-θ * x) ∂F) - 1) := by
  have hae : ∀ᵐ x ∂F, x ∈ Ioi (0 : ℝ) := by
    rw [ae_iff]
    have hset : {x : ℝ | x ∉ Ioi (0 : ℝ)} = Iic 0 := by ext x; simp
    exact hset ▸ hF0
  have hrest : F.restrict (Ioi 0) = F := Measure.restrict_eq_self_of_ae_mem hae
  have hint := integrable_exp_neg_mul_of_measure_Iic_zero hF0 hθ
  rw [compoundPoissonPsi_apply, hrest, integral_sub hint (integrable_const 1)]
  simp

/-- Rational-jump Laplace exponent representation: when `IsRationalLST p a b F` holds,
`compoundPoissonPsi d σ lam F θ = d θ + (1/2) σ² θ² + λ (rationalLST a b θ - 1)` for `θ ≥ 0`. -/
theorem IsRationalLST.compoundPoissonPsi_eq {p : ℕ} {a b : Fin p → ℝ} {F : Measure ℝ}
    (h : IsRationalLST p a b F) (d σ lam : ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    compoundPoissonPsi d σ lam F θ =
      d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * (rationalLST a b θ - 1) := by
  have hP := h.isProbabilityMeasure
  rw [compoundPoissonPsi_eq_lst d σ lam h.measure_Iic_zero hθ, h.integral_exp_neg_mul hθ]

section MatrixExponentialPsi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-exponential unkilled Laplace exponent
`ψ(θ) = d θ + (1/2) σ² θ² + λ (α (θ I - T)⁻¹ t - 1)`. -/
def meLaplaceExponent (d σ lam : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) (θ : ℝ) : ℝ :=
  d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * (matrixExpLST α T t θ - 1)

theorem meLaplaceExponent_def (d σ lam : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    meLaplaceExponent d σ lam α T t =
      fun θ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * (matrixExpLST α T t θ - 1) := by rfl

@[simp, grind =]
theorem meLaplaceExponent_apply (d σ lam : ℝ) (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ)
    (θ : ℝ) :
    meLaplaceExponent d σ lam α T t θ =
      d * θ + (1 / 2) * σ ^ 2 * θ ^ 2 + lam * (matrixExpLST α T t θ - 1) := by rfl

/-- Agreement between `meLaplaceExponent` and `compoundPoissonPsi` of `matrixExpMeasure α T t`
on `[0, ∞)` for any matrix-exponential representation `(α, T, t)`. -/
theorem IsMatrixExponentialRep.meLaplaceExponent_eq_compoundPoissonPsi {α : ι → ℝ}
    {T : Matrix ι ι ℝ} {t : ι → ℝ} (h : IsMatrixExponentialRep α T t) (d σ lam : ℝ) {θ : ℝ}
    (hθ : 0 ≤ θ) :
    meLaplaceExponent d σ lam α T t θ =
      compoundPoissonPsi d σ lam (matrixExpMeasure α T t) θ := by
  have hP := h.isProbabilityMeasure
  rw [compoundPoissonPsi_eq_lst d σ lam (matrixExpMeasure_Iic_zero α T t) hθ,
    h.integral_exp_neg_mul_matrixExpMeasure hθ, meLaplaceExponent_apply]

/-- At `θ = 0`, `meLaplaceExponent d σ lam α T t 0 = 0` for any `IsMatrixExponentialRep α T t`. -/
theorem IsMatrixExponentialRep.meLaplaceExponent_zero {α : ι → ℝ} {T : Matrix ι ι ℝ}
    {t : ι → ℝ} (h : IsMatrixExponentialRep α T t) (d σ lam : ℝ) :
    meLaplaceExponent d σ lam α T t 0 = 0 := by
  rw [meLaplaceExponent_apply, h.matrixExpLST_zero]
  ring

/-- Derivative of `matrixExpLST α T t` wherever `θ • 1 - T` is invertible:
`L'(θ) = -α ⬝ᵥ (((θ • 1 - T)⁻¹ ^ 2) *ᵥ t)`. -/
theorem hasDerivAt_matrixExpLST_of_isUnit (α : ι → ℝ) {T : Matrix ι ι ℝ} (t : ι → ℝ) {θ : ℝ}
    (hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T)) :
    HasDerivAt (matrixExpLST α T t)
      (-(α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t))) θ := by
  let R : ℝ → Matrix ι ι ℝ := fun s ↦ (s • (1 : Matrix ι ι ℝ) - T)⁻¹
  have hdetθ : (θ • (1 : Matrix ι ι ℝ) - T).det ≠ 0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  have hcont_aff : Continuous (fun s : ℝ ↦ s • (1 : Matrix ι ι ℝ) - T) :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hdet_nhds : ∀ᶠ s in 𝓝 θ, (s • (1 : Matrix ι ι ℝ) - T).det ≠ 0 :=
    (continuous_id.matrix_det.comp hcont_aff).continuousAt.eventually_ne hdetθ
  have hcontR : ContinuousAt R θ := by
    have hinv : ContinuousAt
        (fun s : ℝ ↦ (s • (1 : Matrix ι ι ℝ) - T).det⁻¹ • (s • (1 : Matrix ι ι ℝ) - T).adjugate)
        θ :=
      ((continuous_id.matrix_det.comp hcont_aff).continuousAt.inv₀ hdetθ).smul
        (continuous_id.matrix_adjugate.comp hcont_aff).continuousAt
    exact hinv.congr (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [R]; rw [Matrix.inv_def, Ring.inverse_eq_inv'])
  have hlim : Tendsto (fun s : ℝ ↦ -(α ⬝ᵥ ((R s * R θ) *ᵥ t))) (𝓝[≠] θ)
      (𝓝 (-(α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)))) := by
    have hcont_mv : Continuous (fun M : Matrix ι ι ℝ ↦ -(α ⬝ᵥ (M *ᵥ t))) :=
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)).neg
    have hcont_prod : ContinuousAt (fun s : ℝ ↦ -(α ⬝ᵥ ((R s * R θ) *ᵥ t))) θ :=
      hcont_mv.continuousAt.comp (hcontR.mul continuousAt_const)
    simpa only [sq, R] using hcont_prod.tendsto.mono_left nhdsWithin_le_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hdet_nhds, self_mem_nhdsWithin] with s hs_det hs_ne
  have hs_sub : s - θ ≠ 0 := sub_ne_zero.mpr hs_ne
  have hu_s : IsUnit (s • (1 : Matrix ι ι ℝ) - T).det := isUnit_iff_ne_zero.mpr hs_det
  have hu_θ : IsUnit (θ • (1 : Matrix ι ι ℝ) - T).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  have hres : R s - R θ = -(s - θ) • (R s * R θ) := by
    have hdiff : (θ • (1 : Matrix ι ι ℝ) - T) - (s • (1 : Matrix ι ι ℝ) - T) =
        -(s - θ) • (1 : Matrix ι ι ℝ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    calc R s - R θ
        = R s * (1 : Matrix ι ι ℝ) - (1 : Matrix ι ι ℝ) * R θ := by
            rw [Matrix.mul_one, Matrix.one_mul]
      _ = R s * ((θ • (1 : Matrix ι ι ℝ) - T) * R θ) -
            (R s * (s • (1 : Matrix ι ι ℝ) - T)) * R θ := by
            rw [Matrix.mul_nonsing_inv _ hu_θ, Matrix.nonsing_inv_mul _ hu_s]
      _ = R s * ((θ • (1 : Matrix ι ι ℝ) - T) - (s • (1 : Matrix ι ι ℝ) - T)) * R θ := by
            noncomm_ring
      _ = -(s - θ) • (R s * R θ) := by
            rw [hdiff, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  rw [slope_def_field, matrixExpLST_apply, matrixExpLST_apply]
  change -(α ⬝ᵥ ((R s * R θ) *ᵥ t)) =
    (α ⬝ᵥ (R s *ᵥ t) - α ⬝ᵥ (R θ *ᵥ t)) / (s - θ)
  rw [← dotProduct_sub, ← Matrix.sub_mulVec, hres, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, neg_mul, neg_div, mul_div_cancel_left₀ _ hs_sub]

/-- Derivative of `matrixExpLST α T t` on `[0, ∞)` for Hurwitz-stable `T`. -/
theorem hasDerivAt_matrixExpLST (α : ι → ℝ) {T : Matrix ι ι ℝ} (hT : T.IsHurwitzStable)
    (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt (matrixExpLST α T t)
      (-(α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t))) θ :=
  hasDerivAt_matrixExpLST_of_isUnit α t (hT.isUnit_smul_one_sub hθ)

/-- Resolvent `HasDerivAt` formula for `meLaplaceExponent` wherever `θ • 1 - T` is invertible
(in particular on `{θ | (T - θ • 1).IsHurwitzStable}`). -/
theorem hasDerivAt_meLaplaceExponent_of_isUnit (d σ lam : ℝ) (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (t : ι → ℝ) {θ : ℝ} (hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T)) :
    HasDerivAt (meLaplaceExponent d σ lam α T t)
      (d + σ ^ 2 * θ - lam * (α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t))) θ := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ d * s) d θ := by
    simpa using (hasDerivAt_id θ).const_mul d
  have hd2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * σ ^ 2 * s ^ 2) (σ ^ 2 * θ) θ := by
    have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * θ) θ := by
      simpa using hasDerivAt_pow 2 θ
    exact (hpow.const_mul ((1 / 2 : ℝ) * σ ^ 2)).congr_deriv (by ring)
  have hd3 : HasDerivAt (fun s : ℝ ↦ lam * (matrixExpLST α T t s - 1))
      (-(lam * (α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)))) θ := by
    exact (((hasDerivAt_matrixExpLST_of_isUnit α t hunit).sub_const 1).const_mul lam).congr_deriv
      (by ring)
  exact ((hd1.add hd2).add hd3).congr_deriv (by ring)

/-- Resolvent `HasDerivAt` formula for `meLaplaceExponent` under `(T - θ • 1).IsHurwitzStable`. -/
theorem hasDerivAt_meLaplaceExponent_of_hurwitz_sub (d σ lam : ℝ) (α : ι → ℝ)
    {T : Matrix ι ι ℝ} (t : ι → ℝ) {θ : ℝ} (hTθ : (T - θ • (1 : Matrix ι ι ℝ)).IsHurwitzStable) :
    HasDerivAt (meLaplaceExponent d σ lam α T t)
      (d + σ ^ 2 * θ - lam * (α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t))) θ := by
  have hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T) := by
    have hsub : θ • (1 : Matrix ι ι ℝ) - T = -(T - θ • (1 : Matrix ι ι ℝ)) := by abel
    exact hsub ▸ hTθ.isUnit.neg
  exact hasDerivAt_meLaplaceExponent_of_isUnit d σ lam α t hunit

/-- Resolvent `HasDerivAt` formula for `meLaplaceExponent` on `[0, ∞)` when `T` is Hurwitz
stable. -/
theorem hasDerivAt_meLaplaceExponent (d σ lam : ℝ) (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    HasDerivAt (meLaplaceExponent d σ lam α T t)
      (d + σ ^ 2 * θ - lam * (α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t))) θ :=
  hasDerivAt_meLaplaceExponent_of_isUnit d σ lam α t (hT.isUnit_smul_one_sub hθ)

/-- Explicit `deriv` formula for `meLaplaceExponent` on `[0, ∞)`. -/
theorem deriv_meLaplaceExponent (d σ lam : ℝ) (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    deriv (meLaplaceExponent d σ lam α T t) θ =
      d + σ ^ 2 * θ - lam * (α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t)) :=
  (hasDerivAt_meLaplaceExponent d σ lam α hT t hθ).deriv

private lemma exp_smul_sub_smul_one_local (T : Matrix ι ι ℝ) (θ x : ℝ) :
    NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) =
      Real.exp (-θ * x) • NormedSpace.exp (x • T) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  have hsplit : x • (T - θ • (1 : Matrix ι ι ℝ)) = (-θ * x) • (1 : Matrix ι ι ℝ) + x • T := by
    ext i j; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]; ring
  have hcomm : Commute ((-θ * x) • (1 : Matrix ι ι ℝ)) (x • T) :=
    (Commute.one_left (x • T)).smul_left (-θ * x)
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, Matrix.exp_smul_one, Matrix.smul_mul,
    Matrix.one_mul]

private lemma integrableOn_mul_exp_neg_mul_matrixExpDensity {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (α t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (k : ℕ) :
    IntegrableOn
      (fun x : ℝ ↦ x ^ k * Real.exp (-θ * x) * matrixExpDensity α T t x) (Ioi 0) := by
  obtain ⟨K, γ, hK, hγ, hdecay⟩ := (hT.isHurwitzStable_sub_smul_one hθ).exists_l2_opNorm_exp_smul_le
  let C : ℝ := (∑ i : ι, ∑ j : ι, |α i| * |t j|) * K * ((2 / γ) ^ k * k.factorial)
  have hdom : IntegrableOn (fun x : ℝ ↦ C * Real.exp (-(γ / 2) * x)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(γ / 2) < 0) 0).const_mul C
  have hmeas : Measurable
      (fun x : ℝ ↦ x ^ k * Real.exp (-θ * x) * matrixExpDensity α T t x) :=
    ((measurable_id.pow_const k).mul
      (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id))).mul
      (measurable_matrixExpDensity α T t)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have hpow_le : x ^ k ≤ (2 / γ) ^ k * (k.factorial : ℝ) * Real.exp ((γ / 2) * x) := by
    have hterm : ((γ / 2 * x) ^ k / (k.factorial : ℝ)) ≤ Real.exp (γ / 2 * x) :=
      Real.pow_div_factorial_le_exp (γ / 2 * x) (by positivity) k
    have h2g : (2 / γ) * (γ / 2) = 1 := by field_simp [hγ.ne']
    have hmul : x ^ k = ((2 / γ) ^ k * (k.factorial : ℝ)) *
        ((γ / 2 * x) ^ k / (k.factorial : ℝ)) := by
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_pos.ne'
      calc x ^ k = ((2 / γ) * (γ / 2)) ^ k * x ^ k := by rw [h2g, one_pow, one_mul]
        _ = (2 / γ) ^ k * ((γ / 2 * x) ^ k) := by rw [mul_pow, mul_pow, mul_assoc]
        _ = ((2 / γ) ^ k * (k.factorial : ℝ)) * ((γ / 2 * x) ^ k / (k.factorial : ℝ)) := by
              field_simp [hfac]
    rw [hmul]
    exact mul_le_mul_of_nonneg_left hterm (by positivity)
  have hexp_mat : Real.exp (-θ * x) * matrixExpDensity α T t x =
      α ⬝ᵥ (NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) *ᵥ t) := by
    rw [matrixExpDensity_of_pos α T t hx, exp_smul_sub_smul_one_local T θ x,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hmat_le : |α ⬝ᵥ (NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) *ᵥ t)| ≤
      (∑ i : ι, ∑ j : ι, |α i| * |t j|) * K * Real.exp (-γ * x) := by
    let M := NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ)))
    have hentry : ∀ i j : ι, |M i j| ≤ K * Real.exp (-γ * x) := fun i j ↦
      (Matrix.norm_apply_le_l2_opNorm M i j).trans (hdecay x hx.le)
    have hval : α ⬝ᵥ (M *ᵥ t) = ∑ i : ι, ∑ j : ι, α i * M i j * t j := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hval]
    calc |∑ i : ι, ∑ j : ι, α i * M i j * t j|
        ≤ ∑ i : ι, ∑ j : ι, |α i * M i j * t j| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : ι, ∑ j : ι, (|α i| * |t j|) * (K * Real.exp (-γ * x)) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_mul,
              show |α i| * |M i j| * |t j| = (|α i| * |t j|) * |M i j| by ring]
            exact mul_le_mul_of_nonneg_left (hentry i j) (by positivity)
      _ = (∑ i : ι, ∑ j : ι, |α i| * |t j|) * K * Real.exp (-γ * x) := by
            simp only [Finset.sum_mul, mul_assoc]
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (pow_pos hx k), hexp_mat]
  calc x ^ k * |α ⬝ᵥ (NormedSpace.exp (x • (T - θ • (1 : Matrix ι ι ℝ))) *ᵥ t)|
      ≤ ((2 / γ) ^ k * (k.factorial : ℝ) * Real.exp ((γ / 2) * x)) *
          ((∑ i : ι, ∑ j : ι, |α i| * |t j|) * K * Real.exp (-γ * x)) :=
          mul_le_mul hpow_le hmat_le (abs_nonneg _) (by positivity)
    _ = C * (Real.exp ((γ / 2) * x) * Real.exp (-γ * x)) := by dsimp [C]; ring
    _ = C * Real.exp (-(γ / 2) * x) := by
          rw [← Real.exp_add]
          congr 2
          ring

/-- Integral formula for the first moment / resolvent square:
`∫_{x > 0} x e^{-θ x} f(x) dx = α ⬝ᵥ (((θ • 1 - T)⁻¹ ^ 2) *ᵥ t)` for Hurwitz-stable `T` and
`θ ≥ 0`. -/
theorem integral_Ioi_mul_exp_neg_mul_matrixExpDensity (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-θ * x) * matrixExpDensity α T t x =
      α ⬝ᵥ ((((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2) *ᵥ t) := by
  let _ : NormedAlgebra ℚ (Matrix ι ι ℝ) := .restrictScalars ℚ ℝ _
  let A : Matrix ι ι ℝ := T - θ • (1 : Matrix ι ι ℝ)
  have hA : A.IsHurwitzStable := hT.isHurwitzStable_sub_smul_one hθ
  have hdetA : IsUnit A.det := hA.isUnit_det
  let g : ℝ → ℝ := fun x ↦
    α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ ((x • A - 1) *ᵥ ((A⁻¹ ^ 2) *ᵥ t)))
  have hderiv : ∀ x ∈ Ici (0 : ℝ),
      HasDerivAt g (x * Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) x := by
    intro x _
    let w : ι → ℝ := (A⁻¹ ^ 2) *ᵥ t
    let g1 : ℝ → ℝ := fun s ↦ s * (α ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ (A *ᵥ w)))
    let g2 : ℝ → ℝ := fun s ↦ α ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ w)
    have hg_eq : g = fun s ↦ g1 s - g2 s := by
      ext s
      dsimp only [g, g1, g2, w]
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    let L1 : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ (A *ᵥ w))
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    let L2 : Matrix ι ι ℝ →L[ℝ] ℝ :=
      { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ w)
        map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
        map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
        cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
    have hd_exp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (NormedSpace.exp (x • A) * A) x := hasDerivAt_exp_smul_const A x
    have hd_exp1 : HasDerivAt (fun s : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ (A *ᵥ w)))
        (α ⬝ᵥ ((NormedSpace.exp (x • A) * A) *ᵥ (A *ᵥ w))) x :=
      L1.hasFDerivAt.comp_hasDerivAt x hd_exp
    have hd_g1 : HasDerivAt g1
        (1 * (α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ (A *ᵥ w))) +
          x * (α ⬝ᵥ ((NormedSpace.exp (x • A) * A) *ᵥ (A *ᵥ w)))) x :=
      (hasDerivAt_id x).mul hd_exp1
    have hd_g2 : HasDerivAt g2 (α ⬝ᵥ ((NormedSpace.exp (x • A) * A) *ᵥ w)) x :=
      L2.hasFDerivAt.comp_hasDerivAt x hd_exp
    rw [hg_eq]
    refine (hd_g1.sub hd_g2).congr_deriv ?_
    have hcancel1 : (NormedSpace.exp (x • A) * A) *ᵥ w =
        NormedSpace.exp (x • A) *ᵥ (A *ᵥ w) := (Matrix.mulVec_mulVec _ _ _).symm
    have hcancel2 : (NormedSpace.exp (x • A) * A) *ᵥ (A *ᵥ w) =
        NormedSpace.exp (x • A) *ᵥ t := by
      dsimp only [w]
      rw [sq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      congr 1
      calc NormedSpace.exp (x • A) * A * A * (A⁻¹ * A⁻¹)
          = NormedSpace.exp (x • A) * (A * ((A * A⁻¹) * A⁻¹)) := by simp only [Matrix.mul_assoc]
        _ = NormedSpace.exp (x • A) := by
              rw [Matrix.mul_nonsing_inv A hdetA, Matrix.one_mul,
                Matrix.mul_nonsing_inv A hdetA, Matrix.mul_one]
    rw [hcancel1, hcancel2, exp_smul_sub_smul_one_local T θ x]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hlim : Tendsto g atTop (𝓝 0) := by
    let w : ι → ℝ := (A⁻¹ ^ 2) *ᵥ t
    have h1 : Tendsto (fun x : ℝ ↦ x * (α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ (A *ᵥ w))))
        atTop (𝓝 0) := by
      obtain ⟨K, γ, _, hγ, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
      let C0 : ℝ := (∑ i : ι, ∑ j : ι, |α i| * |(A *ᵥ w) j|) * K * (2 / γ)
      have harg : Tendsto (fun x : ℝ ↦ -(γ / 2) * x) atTop atBot :=
        tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr (half_pos hγ))
      refine squeeze_zero_norm' (eventually_atTop.mpr ⟨0, fun x hx ↦ ?_⟩)
        (by simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul C0)
      have hxlin : x ≤ (2 / γ) * Real.exp ((γ / 2) * x) := by
        have h1le := Real.add_one_le_exp ((γ / 2) * x)
        have hpos : 0 < γ / 2 := half_pos hγ
        have hmul : (γ / 2) * x ≤ Real.exp ((γ / 2) * x) := by linarith
        calc x = (2 / γ) * ((γ / 2) * x) := by field_simp
          _ ≤ (2 / γ) * Real.exp ((γ / 2) * x) :=
              mul_le_mul_of_nonneg_left hmul (by positivity)
      let M := NormedSpace.exp (x • A)
      have hmat : |α ⬝ᵥ (M *ᵥ (A *ᵥ w))| ≤
          (∑ i : ι, ∑ j : ι, |α i| * |(A *ᵥ w) j|) * K * Real.exp (-γ * x) := by
        have hentry : ∀ i j : ι, |M i j| ≤ K * Real.exp (-γ * x) := fun i j ↦
          (Matrix.norm_apply_le_l2_opNorm M i j).trans (hdecay x hx)
        have hval : α ⬝ᵥ (M *ᵥ (A *ᵥ w)) = ∑ i : ι, ∑ j : ι, α i * M i j * (A *ᵥ w) j := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [hval]
        calc |∑ i : ι, ∑ j : ι, α i * M i j * (A *ᵥ w) j|
            ≤ ∑ i : ι, ∑ j : ι, |α i * M i j * (A *ᵥ w) j| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
          _ ≤ ∑ i : ι, ∑ j : ι, (|α i| * |(A *ᵥ w) j|) * (K * Real.exp (-γ * x)) := by
                refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
                rw [abs_mul, abs_mul,
                  show |α i| * |M i j| * |(A *ᵥ w) j| = (|α i| * |(A *ᵥ w) j|) * |M i j| by ring]
                exact mul_le_mul_of_nonneg_left (hentry i j) (by positivity)
          _ = (∑ i : ι, ∑ j : ι, |α i| * |(A *ᵥ w) j|) * K * Real.exp (-γ * x) := by
                simp only [Finset.sum_mul, mul_assoc]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx]
      calc x * |α ⬝ᵥ (M *ᵥ (A *ᵥ w))|
          ≤ ((2 / γ) * Real.exp ((γ / 2) * x)) *
              ((∑ i : ι, ∑ j : ι, |α i| * |(A *ᵥ w) j|) * K * Real.exp (-γ * x)) :=
              mul_le_mul hxlin hmat (abs_nonneg _) (by positivity)
        _ = C0 * (Real.exp ((γ / 2) * x) * Real.exp (-γ * x)) := by dsimp [C0]; ring
        _ = C0 * Real.exp (-(γ / 2) * x) := by
              rw [← Real.exp_add]
              congr 2
              ring
        _ = C0 * Real.exp (-(γ / 2 * x)) := by rw [neg_mul]
    have h2 : Tendsto (fun x : ℝ ↦ α ⬝ᵥ (NormedSpace.exp (x • A) *ᵥ w)) atTop (𝓝 0) := by
      let L2 : Matrix ι ι ℝ →L[ℝ] ℝ :=
        { toFun := fun M ↦ α ⬝ᵥ (M *ᵥ w)
          map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
          cont := continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const) }
      simpa [Function.comp_def, L2] using
        (L2.continuous.tendsto 0).comp hA.tendsto_exp_smul_atTop_zero
    have hsub := h1.sub h2
    rw [sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    dsimp only [g, w]
    rw [Matrix.sub_mulVec (x • A) 1, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
      Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hint_pos : IntegrableOn
      (fun x : ℝ ↦ x * Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t))) (Ioi 0) := by
    refine (integrableOn_mul_exp_neg_mul_matrixExpDensity hT α t hθ 1).congr_fun
      (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [pow_one, matrixExpDensity_of_pos α T t hx]
  have hcongr : ∀ x ∈ Ioi (0 : ℝ),
      x * Real.exp (-θ * x) * matrixExpDensity α T t x =
        x * Real.exp (-θ * x) * (α ⬝ᵥ (NormedSpace.exp (x • T) *ᵥ t)) :=
    fun x hx ↦ by rw [matrixExpDensity_of_pos α T t hx]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_pos hlim]
  have hnegA : θ • (1 : Matrix ι ι ℝ) - T = -A := by dsimp [A]; abel
  have hinv_sq : ((θ • (1 : Matrix ι ι ℝ) - T)⁻¹) ^ 2 = A⁻¹ ^ 2 := by
    have hneg_inv : (-A)⁻¹ = -A⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [neg_mul_neg, Matrix.mul_nonsing_inv A hdetA]
    rw [hnegA, hneg_inv, neg_sq]
  simp only [g, zero_smul, NormedSpace.exp_zero, zero_sub, Matrix.neg_mulVec, Matrix.one_mulVec,
    dotProduct_neg, neg_neg, hinv_sq]

/-- Integral representation of `deriv (meLaplaceExponent d σ lam α T t) θ` on `[0, ∞)`:
`ψ'(θ) = d + σ² θ - λ ∫_{x > 0} x e^{-θ x} f(x) dx`. -/
theorem deriv_meLaplaceExponent_eq_integral (d σ lam : ℝ) (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) :
    deriv (meLaplaceExponent d σ lam α T t) θ =
      d + σ ^ 2 * θ -
        lam * ∫ x in Ioi (0 : ℝ), x * Real.exp (-θ * x) * matrixExpDensity α T t x := by
  rw [deriv_meLaplaceExponent d σ lam α hT t hθ,
    integral_Ioi_mul_exp_neg_mul_matrixExpDensity α hT t hθ]

/-- Continuity of `meLaplaceExponent d σ lam α T t` on `[0, ∞)` when `T` is Hurwitz stable. -/
theorem continuousOn_meLaplaceExponent (d σ lam : ℝ) (α : ι → ℝ) {T : Matrix ι ι ℝ}
    (hT : T.IsHurwitzStable) (t : ι → ℝ) :
    ContinuousOn (meLaplaceExponent d σ lam α T t) (Ici 0) :=
  fun _ hθ ↦ (hasDerivAt_meLaplaceExponent d σ lam α hT t hθ).continuousAt.continuousWithinAt

/-- Convexity of `meLaplaceExponent d σ lam α T t` on `[0, ∞)` when `0 ≤ lam` and
`IsMatrixExponentialRep α T t` holds. -/
theorem IsMatrixExponentialRep.convexOn_meLaplaceExponent {α : ι → ℝ} {T : Matrix ι ι ℝ}
    {t : ι → ℝ} (h : IsMatrixExponentialRep α T t) (d σ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ (Ici 0) (meLaplaceExponent d σ lam α T t) := by
  refine ⟨convex_Ici 0, fun u hu v hv a b ha hb hab ↦ ?_⟩
  have hquad : ConvexOn ℝ (Ici 0) (fun θ : ℝ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) := by
    have hlin : ConvexOn ℝ (Ici 0) (fun θ : ℝ ↦ d * θ) :=
      (LinearMap.mulLeft ℝ d).convexOn (convex_Ici 0)
    have hsq : ConvexOn ℝ (Ici 0) (fun θ : ℝ ↦ (1 / 2) * σ ^ 2 * θ ^ 2) := by
      have hpow : ConvexOn ℝ (Ici 0) (fun θ : ℝ ↦ θ ^ 2) :=
        (Even.convexOn_pow (n := 2) (by decide)).subset (subset_univ _) (convex_Ici 0)
      simpa [mul_assoc] using hpow.smul (show 0 ≤ (1 / 2 : ℝ) * σ ^ 2 by positivity)
    exact hlin.add hsq
  have hlst : ConvexOn ℝ (Ici 0) (fun θ : ℝ ↦ matrixExpLST α T t θ - 1) := by
    refine ⟨convex_Ici 0, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    have hx_eq := (integral_Ioi_exp_neg_mul_matrixExp α h.isHurwitzStable t hx).symm
    have hy_eq := (integral_Ioi_exp_neg_mul_matrixExp α h.isHurwitzStable t hy).symm
    have hxy : 0 ≤ p * x + q * y := add_nonneg (mul_nonneg hp hx) (mul_nonneg hq hy)
    have hxy_eq := (integral_Ioi_exp_neg_mul_matrixExp α h.isHurwitzStable t hxy).symm
    have hint_x := integrableOn_exp_neg_mul_matrixExp_Ioi α h.isHurwitzStable t hx
    have hint_y := integrableOn_exp_neg_mul_matrixExp_Ioi α h.isHurwitzStable t hy
    have hint_xy := integrableOn_exp_neg_mul_matrixExp_Ioi α h.isHurwitzStable t hxy
    have hle : ∫ z in Ioi (0 : ℝ),
        Real.exp (-(p * x + q * y) * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t)) ≤
        p * (∫ z in Ioi (0 : ℝ), Real.exp (-x * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))) +
        q * (∫ z in Ioi (0 : ℝ), Real.exp (-y * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))) := by
      change ∫ z in Ioi (0 : ℝ),
          Real.exp (-(p * x + q * y) * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t)) ≤
        p • (∫ z in Ioi (0 : ℝ), Real.exp (-x * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))) +
        q • (∫ z in Ioi (0 : ℝ), Real.exp (-y * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t)))
      rw [← integral_smul p, ← integral_smul q, ← integral_add]
      · refine setIntegral_mono_on hint_xy
          ((hint_x.smul p).add (hint_y.smul q)) measurableSet_Ioi fun z hz ↦ ?_
        have hf_nn : 0 ≤ α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t) := by
          have hdn := h.density_nonneg z
          rwa [matrixExpDensity_of_pos α T t hz] at hdn
        have hexp_conv : Real.exp (-(p * x + q * y) * z) ≤
            p * Real.exp (-x * z) + q * Real.exp (-y * z) := by
          have hcx := convexOn_exp.2 (mem_univ (-x * z)) (mem_univ (-y * z)) hp hq hpq
          have harg : p • (-x * z) + q • (-y * z) = -(p * x + q * y) * z := by
            simp only [smul_eq_mul]; ring
          rwa [harg, smul_eq_mul, smul_eq_mul] at hcx
        calc Real.exp (-(p * x + q * y) * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))
            ≤ (p * Real.exp (-x * z) + q * Real.exp (-y * z)) *
                (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t)) :=
                mul_le_mul_of_nonneg_right hexp_conv hf_nn
          _ = p • (Real.exp (-x * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))) +
                q • (Real.exp (-y * z) * (α ⬝ᵥ (NormedSpace.exp (z • T) *ᵥ t))) := by
              simp only [smul_eq_mul]; ring
      · exact hint_x.smul p
      · exact hint_y.smul q
    have hle' : matrixExpLST α T t (p * x + q * y) ≤
        p * matrixExpLST α T t x + q * matrixExpLST α T t y := by
      rw [hxy_eq, hx_eq, hy_eq]; exact hle
    change matrixExpLST α T t (p • x + q • y) - 1 ≤
      p • (matrixExpLST α T t x - 1) + q • (matrixExpLST α T t y - 1)
    simp only [smul_eq_mul]
    nlinarith
  have hsum := hquad.add (hlst.smul hlam)
  exact hsum.2 hu hv ha hb hab

private lemma tendsto_finset_sum_zero {α : Type*} (s : Finset α) {f : α → ℝ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 := hf a (Finset.mem_insert_self a s)
      have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simpa [Finset.sum_insert ha] using h1.add h2

/-- `matrixExpLST α T t θ → 0` as `θ → +∞` for any parameters `(α, T, t)`. -/
theorem tendsto_matrixExpLST_atTop_zero (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    Tendsto (matrixExpLST α T t) atTop (𝓝 0) := by
  by_cases hempty : IsEmpty ι
  · simp [matrixExpLST_def]
  · rw [not_isEmpty_iff] at hempty
    have hcard : 0 < Fintype.card ι := Fintype.card_pos
    have hQ_lim : Tendsto (fun θ : ℝ ↦ T.charpoly.eval θ) atTop atTop := by
      refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := T.charpoly) ?_ ?_
      · rw [Polynomial.degree_eq_natDegree T.charpoly_monic.ne_zero,
          Matrix.charpoly_natDegree_eq_dim]
        exact WithBot.coe_pos.mpr hcard
      · rw [T.charpoly_monic.leadingCoeff]
        exact zero_le_one
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp hQ_lim) 1
    have hdiv_lim : Tendsto
        (fun θ : ℝ ↦ (matrixExpLSTNumer α T t).eval θ / T.charpoly.eval θ) atTop (𝓝 0) := by
      let d := Fintype.card ι
      have hnum : Tendsto
          (fun θ : ℝ ↦ (matrixExpLSTNumer α T t).eval θ / θ ^ d) atTop (𝓝 0) := by
        simp_rw [Polynomial.eval_eq_sum_range, Finset.sum_div]
        refine tendsto_finset_sum_zero _ fun k hk ↦ ?_
        by_cases hc0 : (matrixExpLSTNumer α T t).coeff k = 0
        · simp [hc0]
        · have hk_lt : k < d := by
            rcases eq_zero_or_natDegree_matrixExpLSTNumer_lt α T t with h0 | hlt
            · exfalso; simp [h0] at hc0
            · exact Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) hlt
          have hpow : Tendsto
              (fun θ : ℝ ↦ ((matrixExpLSTNumer α T t).coeff k) * (θ ^ (d - k))⁻¹)
              atTop (𝓝 0) := by
            have hinv : Tendsto (fun θ : ℝ ↦ (θ ^ (d - k))⁻¹) atTop (𝓝 0) :=
              (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hk_lt)).inv_tendsto_atTop
            simpa using hinv.const_mul ((matrixExpLSTNumer α T t).coeff k)
          refine hpow.congr' (eventually_atTop.mpr ⟨1, fun θ hθ ↦ ?_⟩)
          have hθ0 : θ ≠ 0 := by linarith
          have hsplit : θ ^ d = θ ^ k * θ ^ (d - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
          dsimp only
          rw [hsplit]
          field_simp [pow_ne_zero k hθ0, pow_ne_zero (d - k) hθ0]
      have hden : Tendsto (fun θ : ℝ ↦ T.charpoly.eval θ / θ ^ d) atTop (𝓝 1) := by
        have hmon := T.charpoly_monic
        have hdeg := Matrix.charpoly_natDegree_eq_dim T
        simp_rw [Polynomial.eval_eq_sum_range, hdeg, Finset.sum_range_succ, add_div]
        have hlead : T.charpoly.coeff d = 1 := by
          change T.charpoly.coeff (Fintype.card ι) = 1
          rw [← hdeg]
          exact hmon.leadingCoeff
        have hlow : Tendsto
            (fun θ : ℝ ↦ (∑ k ∈ Finset.range d, T.charpoly.coeff k * θ ^ k) / θ ^ d)
            atTop (𝓝 0) := by
          simp_rw [Finset.sum_div]
          refine tendsto_finset_sum_zero _ fun k hk ↦ ?_
          have hk_lt : k < d := Finset.mem_range.mp hk
          have hpow : Tendsto (fun θ : ℝ ↦ T.charpoly.coeff k * (θ ^ (d - k))⁻¹)
              atTop (𝓝 0) := by
            have hinv : Tendsto (fun θ : ℝ ↦ (θ ^ (d - k))⁻¹) atTop (𝓝 0) :=
              (tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hk_lt)).inv_tendsto_atTop
            simpa using hinv.const_mul (T.charpoly.coeff k)
          refine hpow.congr' (eventually_atTop.mpr ⟨1, fun θ hθ ↦ ?_⟩)
          have hθ0 : θ ≠ 0 := by linarith
          have hsplit : θ ^ d = θ ^ k * θ ^ (d - k) := by
            rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
          dsimp only
          rw [hsplit]
          field_simp [pow_ne_zero k hθ0, pow_ne_zero (d - k) hθ0]
        have hcomb : Tendsto
            (fun θ : ℝ ↦ (∑ k ∈ Finset.range d, T.charpoly.coeff k * θ ^ k) / θ ^ d + 1)
            atTop (𝓝 1) := by simpa using hlow.add tendsto_const_nhds
        refine hcomb.congr' (eventually_atTop.mpr ⟨1, fun θ hθ ↦ ?_⟩)
        have hθd : θ ^ d ≠ 0 := pow_ne_zero d (by linarith)
        dsimp only [d] at hlead ⊢
        rw [hlead, one_mul, div_self hθd]
      have hquot := hnum.div hden one_ne_zero
      rw [zero_div] at hquot
      refine hquot.congr' (eventually_atTop.mpr ⟨max M 1, fun θ hθ ↦ ?_⟩)
      have hθd : θ ^ d ≠ 0 := pow_ne_zero d (by linarith [le_max_right M 1])
      dsimp only [Pi.div_apply]
      exact div_div_div_cancel_right₀ hθd _ _
    refine hdiv_lim.congr' (eventually_atTop.mpr ⟨M, fun θ hθ ↦ ?_⟩)
    have hdet_pos : 0 < (θ • (1 : Matrix ι ι ℝ) - T).det := by
      have heq : (θ • (1 : Matrix ι ι ℝ) - T).det = T.charpoly.eval θ := by
        rw [Matrix.eval_charpoly]; congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
      rw [heq]
      linarith [hM θ hθ]
    have hunit : IsUnit (θ • (1 : Matrix ι ι ℝ) - T) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr hdet_pos.ne'.isUnit
    exact (matrixExpLST_eq_eval_div_charpoly α T t hunit).symm

/-- Coercivity `meLaplaceExponent d σ lam α T t θ → +∞` as `θ → +∞` whenever
`(σ = 0 ∧ 0 < d) ∨ σ ≠ 0`. -/
theorem tendsto_meLaplaceExponent_atTop {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0) (lam : ℝ)
    (α : ι → ℝ) (T : Matrix ι ι ℝ) (t : ι → ℝ) :
    Tendsto (meLaplaceExponent d σ lam α T t) atTop atTop := by
  have hbounded : Tendsto (fun θ : ℝ ↦ lam * (matrixExpLST α T t θ - 1))
      atTop (𝓝 (lam * (0 - 1))) :=
    ((tendsto_matrixExpLST_atTop_zero α T t).sub tendsto_const_nhds).const_mul lam
  have hmain : Tendsto (fun θ : ℝ ↦ d * θ + (1 / 2) * σ ^ 2 * θ ^ 2) atTop atTop := by
    rcases hdσ with ⟨rfl, hd⟩ | hσ
    · simpa using tendsto_id.const_mul_atTop hd
    · have hσ2 : 0 < (1 / 2 : ℝ) * σ ^ 2 := by positivity
      let P : ℝ[X] := Polynomial.C ((1 / 2 : ℝ) * σ ^ 2) * Polynomial.X ^ 2 +
        Polynomial.C d * Polynomial.X
      have hlt_deg : (Polynomial.C d * Polynomial.X).degree <
          (Polynomial.C ((1 / 2 : ℝ) * σ ^ 2) * Polynomial.X ^ 2).degree := by
        rw [Polynomial.degree_C_mul_X_pow 2 hσ2.ne']
        exact (Polynomial.degree_C_mul_X_le d).trans_lt (by decide)
      have hpoly : Tendsto (fun θ : ℝ ↦ P.eval θ) atTop atTop := by
        refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := P) ?_ ?_
        · dsimp [P]
          rw [Polynomial.degree_add_eq_left_of_degree_lt hlt_deg,
            Polynomial.degree_C_mul_X_pow 2 hσ2.ne']
          decide
        · dsimp [P]
          rw [add_comm, Polynomial.leadingCoeff_add_of_degree_lt hlt_deg,
            Polynomial.leadingCoeff_C_mul_X_pow]
          exact hσ2.le
      refine hpoly.congr fun θ ↦ ?_
      simp [P, add_comm]
  exact (hmain.atTop_add hbounded).congr fun θ ↦ rfl

/-- Largest root `Φ_q = laplaceRightInverse (meLaplaceExponent d σ lam α T t) q` is nonnegative
for `q ≥ 0`. -/
theorem meLaplaceRightInverse_nonneg {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0) (lam : ℝ)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (h : IsMatrixExponentialRep α T t)
    {q : ℝ} (hq : 0 ≤ q) :
    0 ≤ laplaceRightInverse (meLaplaceExponent d σ lam α T t) q :=
  laplaceRightInverse_nonneg (IsMatrixExponentialRep.meLaplaceExponent_zero h d σ lam)
    (tendsto_meLaplaceExponent_atTop hdσ lam α T t) hq

/-- Strict positivity `0 < Φ_q` for `q > 0`. -/
theorem meLaplaceRightInverse_pos_of_pos {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0) (lam : ℝ)
    {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (h : IsMatrixExponentialRep α T t)
    {q : ℝ} (hq : 0 < q) :
    0 < laplaceRightInverse (meLaplaceExponent d σ lam α T t) q :=
  laplaceRightInverse_pos_of_pos (continuousOn_meLaplaceExponent d σ lam α h.isHurwitzStable t)
    (IsMatrixExponentialRep.meLaplaceExponent_zero h d σ lam)
    (tendsto_meLaplaceExponent_atTop hdσ lam α T t) hq

/-- Exact root identity `ψ(Φ_q) = q` for `q ≥ 0`. -/
theorem meLaplaceExponent_laplaceRightInverse_eq {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0)
    (lam : ℝ) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ} (h : IsMatrixExponentialRep α T t)
    {q : ℝ} (hq : 0 ≤ q) :
    meLaplaceExponent d σ lam α T t
      (laplaceRightInverse (meLaplaceExponent d σ lam α T t) q) = q :=
  psi_laplaceRightInverse_eq (continuousOn_meLaplaceExponent d σ lam α h.isHurwitzStable t)
    (IsMatrixExponentialRep.meLaplaceExponent_zero h d σ lam)
    (tendsto_meLaplaceExponent_atTop hdσ lam α T t) hq

/-- Characterization of `Φ_q = 0` under `0 ≤ q`, `0 ≤ lam`, and `0 < deriv ψ Φ_q`:
`Φ_q = 0 ↔ q = 0 ∧ 0 < deriv ψ 0`. -/
theorem meLaplaceRightInverse_eq_zero_iff {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0)
    {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) {q : ℝ} (hq : 0 ≤ q)
    (hderiv_pos :
      0 < deriv (meLaplaceExponent d σ lam α T t)
        (laplaceRightInverse (meLaplaceExponent d σ lam α T t) q)) :
    laplaceRightInverse (meLaplaceExponent d σ lam α T t) q = 0 ↔
      q = 0 ∧ 0 < deriv (meLaplaceExponent d σ lam α T t) 0 := by
  let ψ := meLaplaceExponent d σ lam α T t
  let Φq := laplaceRightInverse ψ q
  have h0 : ψ 0 = 0 := IsMatrixExponentialRep.meLaplaceExponent_zero h d σ lam
  have hψΦ : ψ Φq = q := meLaplaceExponent_laplaceRightInverse_eq hdσ lam h hq
  refine ⟨fun hΦ0 ↦ ?_, fun ⟨hq0, hd0⟩ ↦ ?_⟩
  · refine ⟨by rw [← hψΦ]; dsimp [Φq]; rw [hΦ0, h0], ?_⟩
    simpa [ψ, Φq, hΦ0] using hderiv_pos
  · subst hq0
    have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg hdσ lam h le_rfl
    by_contra hne
    have hΦ_pos : 0 < Φq := lt_of_le_of_ne hΦ_nn (Ne.symm hne)
    have hconv := IsMatrixExponentialRep.convexOn_meLaplaceExponent h d σ hlam
    have hd_at_0 := hasDerivAt_meLaplaceExponent d σ lam α h.isHurwitzStable t le_rfl
    have hnonpos : ∀ u ∈ Ioo 0 Φq, ψ u ≤ 0 := fun u hu ↦ by
      have hΦne : Φq ≠ 0 := hΦ_pos.ne'
      have hcomb : u = (1 - u / Φq) * 0 + (u / Φq) * Φq := by field_simp [hΦne]; ring
      have ha : 0 ≤ 1 - u / Φq := sub_nonneg.mpr ((div_le_one hΦ_pos).mpr hu.2.le)
      have hb : 0 ≤ u / Φq := div_nonneg hu.1.le hΦ_pos.le
      have hab : (1 - u / Φq) + u / Φq = 1 := by ring
      have hcx : ψ ((1 - u / Φq) * 0 + (u / Φq) * Φq) ≤
          (1 - u / Φq) * ψ 0 + (u / Φq) * ψ Φq :=
        hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hΦ_nn) ha hb hab
      rw [← hcomb, h0, hψΦ] at hcx
      linarith
    have hderiv_le : deriv ψ 0 ≤ 0 := by
      have hwithin : HasDerivWithinAt ψ (deriv ψ 0) (Ioi 0) 0 :=
        hd_at_0.deriv ▸ hd_at_0.hasDerivWithinAt
      have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp hwithin
      rw [Set.sdiff_singleton_eq_self (by simp)] at hsl0
      have hsl : Tendsto (fun u : ℝ ↦ (ψ u - ψ 0) / (u - 0)) (𝓝[>] 0) (𝓝 (deriv ψ 0)) :=
        hsl0.congr fun u ↦ slope_def_field ψ 0 u
      refine le_of_tendsto hsl ?_
      filter_upwards [Ioo_mem_nhdsGT hΦ_pos] with u hu
      rw [h0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (hnonpos u hu) hu.1.le
    linarith [hd0]

/-- Characterization of `0 < Φ_q` under `0 ≤ q`, `0 ≤ lam`, and `0 < deriv ψ Φ_q`:
`0 < Φ_q ↔ 0 < q ∨ deriv ψ 0 < 0`. -/
theorem meLaplaceRightInverse_pos_iff {d σ : ℝ} (hdσ : (σ = 0 ∧ 0 < d) ∨ σ ≠ 0)
    {lam : ℝ} (hlam : 0 ≤ lam) {α : ι → ℝ} {T : Matrix ι ι ℝ} {t : ι → ℝ}
    (h : IsMatrixExponentialRep α T t) {q : ℝ} (hq : 0 ≤ q)
    (hderiv_pos :
      0 < deriv (meLaplaceExponent d σ lam α T t)
        (laplaceRightInverse (meLaplaceExponent d σ lam α T t) q)) :
    0 < laplaceRightInverse (meLaplaceExponent d σ lam α T t) q ↔
      0 < q ∨ deriv (meLaplaceExponent d σ lam α T t) 0 < 0 := by
  let ψ := meLaplaceExponent d σ lam α T t
  let Φq := laplaceRightInverse ψ q
  have hΦ_nn : 0 ≤ Φq := meLaplaceRightInverse_nonneg hdσ lam h hq
  have hzero_iff := meLaplaceRightInverse_eq_zero_iff hdσ hlam h hq hderiv_pos
  refine ⟨fun hpos ↦ ?_, fun hor ↦ ?_⟩
  · rcases eq_or_lt_of_le hq with rfl | hq_pos
    · right
      have hpos' : 0 < Φq := hpos
      have hnot : ¬ ((0 : ℝ) = 0 ∧ 0 < deriv ψ 0) := mt hzero_iff.mpr hpos.ne'
      push Not at hnot
      have hle : deriv ψ 0 ≤ 0 := hnot rfl
      refine lt_of_le_of_ne hle fun hd0_eq ↦ ?_
      have hconv := IsMatrixExponentialRep.convexOn_meLaplaceExponent h d σ hlam
      have h0 : ψ 0 = 0 := IsMatrixExponentialRep.meLaplaceExponent_zero h d σ lam
      have hψΦ : ψ Φq = 0 := meLaplaceExponent_laplaceRightInverse_eq hdσ lam h le_rfl
      have hconst : ∀ u ∈ Ioo 0 Φq, ψ u = 0 := fun u hu ↦ by
        have hle0 : ψ u ≤ 0 := by
          have hΦne : Φq ≠ 0 := hpos'.ne'
          have hcomb : u = (1 - u / Φq) * 0 + (u / Φq) * Φq := by field_simp [hΦne]; ring
          have ha : 0 ≤ 1 - u / Φq := sub_nonneg.mpr ((div_le_one hpos').mpr hu.2.le)
          have hb : 0 ≤ u / Φq := div_nonneg hu.1.le hpos'.le
          have hab : (1 - u / Φq) + u / Φq = 1 := by ring
          have hcx : ψ ((1 - u / Φq) * 0 + (u / Φq) * Φq) ≤
              (1 - u / Φq) * ψ 0 + (u / Φq) * ψ Φq :=
            hconv.2 (mem_Ici.mpr le_rfl) (mem_Ici.mpr hΦ_nn) ha hb hab
          rw [← hcomb, h0, hψΦ] at hcx
          linarith
        have hge0 : 0 ≤ ψ u := by
          have hd0 := hasDerivAt_meLaplaceExponent d σ lam α h.isHurwitzStable t le_rfl
          have hsl : Tendsto (fun s : ℝ ↦ (ψ s - ψ 0) / (s - 0)) (𝓝[>] 0) (𝓝 (deriv ψ 0)) := by
            have hw : HasDerivWithinAt ψ (deriv ψ 0) (Ioi 0) 0 :=
              hd0.deriv ▸ hd0.hasDerivWithinAt
            have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp hw
            rw [Set.sdiff_singleton_eq_self (by simp)] at hsl0
            exact hsl0.congr fun s ↦ slope_def_field ψ 0 s
          have hsec : ∀ᶠ s in 𝓝[>] 0, (ψ s - ψ 0) / (s - 0) ≤ ψ u / u := by
            filter_upwards [Ioo_mem_nhdsGT hu.1] with s hs
            have h1 : (ψ s - ψ 0) / (s - 0) ≤ (ψ u - ψ 0) / (u - 0) :=
              hconv.secant_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.1.le)
                (mem_Ici.mpr hu.1.le) hs.1.ne' hu.1.ne' hs.2.le
            have hu_eq : (ψ u - ψ 0) / (u - 0) = ψ u / u := by rw [h0, sub_zero, sub_zero]
            exact h1.trans_eq hu_eq
          have hlim_le : deriv ψ 0 ≤ ψ u / u := le_of_tendsto hsl hsec
          rw [hd0_eq] at hlim_le
          have hmul := mul_nonneg hlim_le hu.1.le
          rwa [div_mul_cancel₀ _ hu.1.ne'] at hmul
        exact le_antisymm hle0 hge0
      have hdΦ : HasDerivAt ψ (deriv ψ Φq) Φq := by
        have hd := hasDerivAt_meLaplaceExponent d σ lam α h.isHurwitzStable t hΦ_nn
        exact hd.deriv ▸ hd
      have hslΦ : Tendsto (fun u : ℝ ↦ (ψ u - ψ Φq) / (u - Φq)) (𝓝[<] Φq) (𝓝 (deriv ψ Φq)) := by
        have hw : HasDerivWithinAt ψ (deriv ψ Φq) (Iio Φq) Φq := hdΦ.hasDerivWithinAt
        have hsl0 := hasDerivWithinAt_iff_tendsto_slope.mp hw
        rw [Set.sdiff_singleton_eq_self (by simp)] at hsl0
        exact hsl0.congr fun u ↦ slope_def_field ψ Φq u
      have hzero_sl : ∀ᶠ u in 𝓝[<] Φq, (ψ u - ψ Φq) / (u - Φq) = 0 := by
        filter_upwards [Ioo_mem_nhdsLT hpos'] with u hu
        rw [hconst u hu, hψΦ, sub_zero, zero_div]
      have hdΦ_zero : deriv ψ Φq = 0 := tendsto_nhds_unique hslΦ (tendsto_const_nhds.congr'
        (hzero_sl.mono fun _ h ↦ h.symm))
      linarith [hderiv_pos]
    · exact Or.inl hq_pos
  · rcases hor with hq_pos | hd0_neg
    · exact meLaplaceRightInverse_pos_of_pos hdσ lam h hq_pos
    · refine lt_of_le_of_ne hΦ_nn fun hΦ0 ↦ ?_
      have ⟨_, hd0_pos⟩ := hzero_iff.mp hΦ0.symm
      linarith

end MatrixExponentialPsi

end LaplaceExponents

end Papers.arxiv_2604_08889
