module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengshen Gao, Yongzhen Xu, Shenggen Zheng,
   Lvzhou Li, "Quantum Speedups for Testing Similar Means", arXiv:2608.00741,
   https://arxiv.org/abs/2608.00741. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00741.AmplitudeEstimation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Quantum.Measurement.Overlap
import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Variable Moments and Iterative Cayley-Phase Quantum Mean Estimation

This module develops finite random-variable moment inequalities and the core Cayley-phase
estimator of Kothari–O'Donnell (STOC 2023) used in **Lemma 2.5** (`lem: mean estimation`) of
Gao–Xu–Zheng–Li, *"Quantum Speedups for Testing Similar Means"* (`arXiv:2608.00741`),
unconditionally under standard Lean axioms:

- Finite random-variable expectation (`rvMean`), second moment (`rvSecondMoment`), variance
  (`rvVar`), standard deviation (`rvStd`), Popoviciu's bound (`rvStd_le_half_range`), Chebyshev /
  Markov tail bounds, and Cauchy–Schwarz truncation error (`abs_rvMean_indicator_le`).
- Exact Cayley-Grover approximate-eigenvector identity (`norm_cayleyOp_approx_eig`):
  `‖W φ₀ - λ φ₀‖ ≤ 2 |μ| σ` for `W = (2|ψ⟩⟨ψ| - I) D_z` with `D_z |ω⟩ = ((1 + i z_ω)/(1 - i z_ω))
  |ω⟩` and `λ = (1 + i μ)/(1 - i μ) = exp(2i arctan μ)`.
- Single-shot Cayley-QPE circuit (`cayleyQPECircuit`) and iterative Cayley mean estimator
  (`cayley_iterative_mean_estimation`) halving the error in `K` rounds using `O(2^K)` queries.
-/

public section

namespace Papers.arxiv_2608_00741

open scoped BigOperators ComplexConjugate
open Cslib.Quantum Cslib.Probability.PMF

/-! ### Moments and Concentration Inequalities for Finite Random Variables -/

/-- Expectation `𝔼_p[X]` of a real-valued random variable `X` on a finite space `Ω`. -/
noncomputable def rvMean {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * X ω

/-- Explicit sum formula for `rvMean`. -/
theorem rvMean_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvMean p X = ∑ ω : Ω, (p ω).toReal * X ω := by rfl

/-- Second moment `𝔼_p[X²]` of a real-valued random variable `X` on a finite space `Ω`. -/
noncomputable def rvSecondMoment {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * (X ω) ^ 2

/-- Explicit sum formula for `rvSecondMoment`. -/
theorem rvSecondMoment_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvSecondMoment p X = ∑ ω : Ω, (p ω).toReal * (X ω) ^ 2 := by rfl

/-- Variance `Var_p(X) = 𝔼_p[(X - 𝔼_p[X])²]` of a finite random variable `X`. -/
noncomputable def rvVar {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (p ω).toReal * (X ω - rvMean p X) ^ 2

/-- Explicit sum formula for `rvVar`. -/
theorem rvVar_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvVar p X = ∑ ω : Ω, (p ω).toReal * (X ω - rvMean p X) ^ 2 := by rfl

/-- Standard deviation `σ(X) = √Var_p(X)` of a finite random variable `X`. -/
noncomputable def rvStd {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (rvVar p X)

/-- Explicit formula `rvStd p X = √(rvVar p X)`. -/
theorem rvStd_eq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvStd p X = Real.sqrt (rvVar p X) := by rfl

/-- `rvVar` is nonnegative. -/
theorem rvVar_nonneg {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : 0 ≤ rvVar p X :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- `rvSecondMoment` is nonnegative. -/
theorem rvSecondMoment_nonneg {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    0 ≤ rvSecondMoment p X :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- `rvStd` is nonnegative. -/
theorem rvStd_nonneg {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) : 0 ≤ rvStd p X :=
  Real.sqrt_nonneg _

/-- `rvStd p X ^ 2 = rvVar p X`. -/
theorem rvStd_sq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvStd p X ^ 2 = rvVar p X :=
  Real.sq_sqrt (rvVar_nonneg p X)

/-- Shifting `X` by a constant shifts `rvMean` by the same constant. -/
theorem rvMean_sub_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvMean p (fun ω ↦ X ω - c) = rvMean p X - c := by
  simp only [rvMean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    Cslib.Probability.PMF.sum_toReal p, one_mul]

/-- Scaling `X` by a constant scales `rvMean` by the same constant. -/
theorem rvMean_div_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvMean p (fun ω ↦ X ω / c) = rvMean p X / c := by
  simp only [rvMean, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]

/-- Shifting `X` by a constant leaves `rvVar` unchanged. -/
theorem rvVar_sub_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvVar p (fun ω ↦ X ω - c) = rvVar p X := by
  simp only [rvVar, rvMean_sub_const]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Scaling `X` by `c` scales `rvVar` by `c²`. -/
theorem rvVar_div_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvVar p (fun ω ↦ X ω / c) = rvVar p X / c ^ 2 := by
  simp only [rvVar, rvMean_div_const, Finset.sum_div]
  refine Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Shifting `X` by a constant leaves `rvStd` unchanged. -/
theorem rvStd_sub_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvStd p (fun ω ↦ X ω - c) = rvStd p X := by
  simp only [rvStd, rvVar_sub_const]

/-- Dividing `X` by `c > 0` divides `rvStd` by `c`. -/
theorem rvStd_div_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) {c : ℝ} (hc : 0 < c) :
    rvStd p (fun ω ↦ X ω / c) = rvStd p X / c := by
  rw [rvStd, rvVar_div_const, Real.sqrt_div (rvVar_nonneg p X), Real.sqrt_sq hc.le]; rfl

/-- Parallel-axis identity: `𝔼[(X - c)²] = Var(X) + (𝔼[X] - c)²`. -/
theorem rvSecondMoment_sub_const {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) (c : ℝ) :
    rvSecondMoment p (fun ω ↦ X ω - c) = rvVar p X + (rvMean p X - c) ^ 2 := by
  have h1 : ∀ ω : Ω, (p ω).toReal * (X ω - c) ^ 2 =
      (p ω).toReal * (X ω - rvMean p X) ^ 2 +
        2 * (rvMean p X - c) * ((p ω).toReal * (X ω - rvMean p X)) +
        (p ω).toReal * (rvMean p X - c) ^ 2 := fun ω ↦ by ring
  simp only [rvSecondMoment, h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hzero : ∑ ω : Ω, (p ω).toReal * (X ω - rvMean p X) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal p, one_mul]
    exact sub_self _
  rw [hzero, mul_zero, add_zero, Cslib.Probability.PMF.sum_toReal p, one_mul]
  rfl

/-- `𝔼[X²] = Var(X) + 𝔼[X]²`. -/
theorem rvSecondMoment_eq_rvVar_add_sq {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvSecondMoment p X = rvVar p X + (rvMean p X) ^ 2 := by
  simpa using rvSecondMoment_sub_const p X 0

/-- `Var(X) ≤ 𝔼[X²]` and `𝔼[X]² ≤ 𝔼[X²]`. -/
theorem rvVar_le_rvSecondMoment {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    rvVar p X ≤ rvSecondMoment p X := by
  rw [rvSecondMoment_eq_rvVar_add_sq]; linarith [sq_nonneg (rvMean p X)]

/-- `|𝔼[X]| ≤ √𝔼[X²]`. -/
theorem abs_rvMean_le_sqrt_rvSecondMoment {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) :
    |rvMean p X| ≤ Real.sqrt (rvSecondMoment p X) := by
  have hsq : |rvMean p X| ^ 2 ≤ Real.sqrt (rvSecondMoment p X) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (rvSecondMoment_nonneg p X), rvSecondMoment_eq_rvVar_add_sq]
    linarith [rvVar_nonneg p X]
  nlinarith [abs_nonneg (rvMean p X), Real.sqrt_nonneg (rvSecondMoment p X)]

/-- **Popoviciu's inequality**: if `a ≤ X ω ≤ b` for all `ω`, then `rvStd p X ≤ (b - a) / 2`. -/
theorem rvStd_le_half_range {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    {a b : ℝ} (hX : ∀ ω, a ≤ X ω ∧ X ω ≤ b) :
    rvStd p X ≤ (b - a) / 2 := by
  have hab : 0 ≤ (b - a) / 2 := by
    by_cases hne : Nonempty Ω
    · obtain ⟨ω⟩ := hne; linarith [(hX ω).1, (hX ω).2]
    · exfalso
      have h0 : ∑ ω : Ω, (p ω).toReal = 0 := by
        have : IsEmpty Ω := not_nonempty_iff.mp hne; simp
      linarith [Cslib.Probability.PMF.sum_toReal p]
  have hvar : rvVar p X ≤ ((b - a) / 2) ^ 2 := by
    have hpa := rvSecondMoment_sub_const p X ((a + b) / 2)
    have hsec : rvSecondMoment p (fun ω ↦ X ω - (a + b) / 2) ≤ ((b - a) / 2) ^ 2 := by
      calc ∑ ω : Ω, (p ω).toReal * (X ω - (a + b) / 2) ^ 2
          ≤ ∑ ω : Ω, (p ω).toReal * ((b - a) / 2) ^ 2 := by
            refine Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 : -(b - a) / 2 ≤ X ω - (a + b) / 2 := by linarith [(hX ω).1]
            have h2 : X ω - (a + b) / 2 ≤ (b - a) / 2 := by linarith [(hX ω).2]
            nlinarith
        _ = ((b - a) / 2) ^ 2 := by
            rw [← Finset.sum_mul, Cslib.Probability.PMF.sum_toReal p, one_mul]
    nlinarith [sq_nonneg (rvMean p X - (a + b) / 2)]
  calc rvStd p X = Real.sqrt (rvVar p X) := rfl
    _ ≤ Real.sqrt (((b - a) / 2) ^ 2) := Real.sqrt_le_sqrt hvar
    _ = (b - a) / 2 := Real.sqrt_sq hab

/-- Second-moment Markov inequality: `Pr[t < |X|] ≤ 𝔼[X²] / t²` for `t > 0`. -/
theorem markov_sq_rv {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {ω | t < |X ω|}).toReal ≤ rvSecondMoment p X / t ^ 2 := by
  classical
  rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, le_div_iff₀ (sq_pos_of_pos ht),
    Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : t < |X ω|
  · simp only [Set.mem_ofPred_eq, h, ite_true]
    have hsq : t ^ 2 ≤ (X ω) ^ 2 := by
      have := sq_le_sq' (by linarith) h.le
      rwa [sq_abs] at this
    exact mul_le_mul_of_nonneg_left hsq ENNReal.toReal_nonneg
  · simp only [Set.mem_ofPred_eq, h, ite_false, zero_mul]
    exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Chebyshev's inequality: `Pr[t < |X - 𝔼[X]|] ≤ Var(X) / t²` for `t > 0`. -/
theorem chebyshev_rv {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ) {t : ℝ} (ht : 0 < t) :
    (p.toOuterMeasure {ω | t < |X ω - rvMean p X|}).toReal ≤ rvVar p X / t ^ 2 :=
  markov_sq_rv p (fun ω ↦ X ω - rvMean p X) ht

/-- Cauchy–Schwarz truncation error:
`|∑_{ω ∈ E} p(ω) X(ω)| ≤ √𝔼[X²] * √Pr[E]`. -/
theorem abs_rvMean_indicator_le {Ω : Type*} [Fintype Ω] (p : PMF Ω) (X : Ω → ℝ)
    (E : Ω → Prop) [DecidablePred E] :
    |∑ ω : Ω, if E ω then (p ω).toReal * X ω else 0| ≤
      Real.sqrt (rvSecondMoment p X) * Real.sqrt (p.toOuterMeasure {ω | E ω}).toReal := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω)
    (fun ω ↦ Real.sqrt (p ω).toReal * |X ω|)
    (fun ω ↦ Real.sqrt (p ω).toReal * if E ω then 1 else 0)
  have h1 : |∑ ω : Ω, if E ω then (p ω).toReal * X ω else 0| ≤
      ∑ ω : Ω, (Real.sqrt (p ω).toReal * |X ω|) *
        (Real.sqrt (p ω).toReal * if E ω then 1 else 0) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ω _ ↦ ?_)
    by_cases h : E ω
    · simp only [h, ite_true, mul_one, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      have hsq : Real.sqrt (p ω).toReal * Real.sqrt (p ω).toReal = (p ω).toReal :=
        Real.mul_self_sqrt ENNReal.toReal_nonneg
      have heq : (Real.sqrt (p ω).toReal * |X ω|) * Real.sqrt (p ω).toReal =
          (p ω).toReal * |X ω| := by linear_combination |X ω| * hsq
      linarith
    · simp [h]
  have hA : ∑ ω : Ω, (Real.sqrt (p ω).toReal * |X ω|) ^ 2 = rvSecondMoment p X := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, sq_abs]
  have hB : ∑ ω : Ω, (Real.sqrt (p ω).toReal * if E ω then 1 else 0) ^ 2 =
      (p.toOuterMeasure {ω | E ω}).toReal := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases h : E ω
    · simp [h, Real.sq_sqrt ENNReal.toReal_nonneg]
    · simp [h]
  rw [hA, hB] at hcs
  have hsq : |∑ ω : Ω, if E ω then (p ω).toReal * X ω else 0| ^ 2 ≤
      (Real.sqrt (rvSecondMoment p X) * Real.sqrt (p.toOuterMeasure {ω | E ω}).toReal) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (rvSecondMoment_nonneg p X),
      Real.sq_sqrt ENNReal.toReal_nonneg]
    calc |∑ ω : Ω, if E ω then (p ω).toReal * X ω else 0| ^ 2
        ≤ (∑ ω : Ω, (Real.sqrt (p ω).toReal * |X ω|) *
            (Real.sqrt (p ω).toReal * if E ω then 1 else 0)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ ≤ rvSecondMoment p X * (p.toOuterMeasure {ω | E ω}).toReal := hcs
  nlinarith [abs_nonneg (∑ ω : Ω, if E ω then (p ω).toReal * X ω else 0),
    mul_nonneg (Real.sqrt_nonneg (rvSecondMoment p X))
      (Real.sqrt_nonneg (p.toOuterMeasure {ω | E ω}).toReal)]

/-! ### Cayley Phase Operator and Exact Approximate-Eigenvector Identity -/

/-- Cayley transform phase `(1 + i z) / (1 - i z) = exp(2i arctan z)` on the unit circle. -/
noncomputable def cayleyPhase (z : ℝ) : ℂ :=
  (1 + (z : ℂ) * Complex.I) / (1 - (z : ℂ) * Complex.I)

/-- `1 - i z ≠ 0` for all real `z`. -/
theorem one_sub_mul_I_ne_zero (z : ℝ) : (1 : ℂ) - (z : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `1 + i z ≠ 0` for all real `z`. -/
theorem one_add_mul_I_ne_zero (z : ℝ) : (1 : ℂ) + (z : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp at hre

/-- `‖1 - i z‖ = √(1 + z²)`. -/
theorem norm_one_sub_mul_I (z : ℝ) : ‖(1 : ℂ) - (z : ℂ) * Complex.I‖ = Real.sqrt (1 + z ^ 2) := by
  have hsq : ‖(1 : ℂ) - (z : ℂ) * Complex.I‖ ^ 2 = 1 + z ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `‖1 + i z‖ = √(1 + z²)`. -/
theorem norm_one_add_mul_I (z : ℝ) : ‖(1 : ℂ) + (z : ℂ) * Complex.I‖ = Real.sqrt (1 + z ^ 2) := by
  have hsq : ‖(1 : ℂ) + (z : ℂ) * Complex.I‖ ^ 2 = 1 + z ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- `cayleyPhase z` lies on the unit circle. -/
theorem norm_cayleyPhase (z : ℝ) : ‖cayleyPhase z‖ = 1 := by
  rw [cayleyPhase, norm_div, norm_one_add_mul_I, norm_one_sub_mul_I,
    div_self (Real.sqrt_pos.mpr (by positivity)).ne']

/-- Exact exponential representation: `cayleyPhase z = exp(2i arctan z)`. -/
theorem cayleyPhase_eq_exp (z : ℝ) :
    cayleyPhase z = Complex.exp (((2 * Real.arctan z : ℝ) : ℂ) * Complex.I) := by
  have hden : Real.sqrt (1 + z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hdenC : ((Real.sqrt (1 + z ^ 2) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden
  have hexp_pos : Complex.exp ((Real.arctan z : ℂ) * Complex.I) =
      (1 + (z : ℂ) * Complex.I) / ((Real.sqrt (1 + z ^ 2) : ℝ) : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arctan, Real.sin_arctan]
    push_cast; field_simp
  have hexp_neg : Complex.exp (-((Real.arctan z : ℂ) * Complex.I)) =
      (1 - (z : ℂ) * Complex.I) / ((Real.sqrt (1 + z ^ 2) : ℝ) : ℂ) := by
    rw [show -((Real.arctan z : ℂ) * Complex.I) = ((-Real.arctan z : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_arctan, Real.sin_arctan]
    push_cast; field_simp; ring
  have hdiv : Complex.exp (((2 * Real.arctan z : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((Real.arctan z : ℂ) * Complex.I) /
        Complex.exp (-((Real.arctan z : ℂ) * Complex.I)) := by
    rw [← Complex.exp_sub]; congr 1; push_cast; ring
  rw [hdiv, hexp_pos, hexp_neg, cayleyPhase]
  field_simp [one_sub_mul_I_ne_zero z]

/-- Diagonal Cayley phase unitary `D_z |ω, g⟩ = cayleyPhase (z ω) |ω, g⟩` on `Ω × G`. -/
noncomputable def cayleyDiag {Ω G : Type*} [Fintype Ω] [Fintype G] (z : Ω → ℝ) :
    EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G) where
  toFun ψ := WithLp.toLp 2 fun x ↦ cayleyPhase (z x.1) * ψ.ofLp x
  map_add' ψ φ := by ext x; simp [mul_add]
  map_smul' c ψ := by ext x; simp [mul_left_comm]
  invFun ψ := WithLp.toLp 2 fun x ↦ (cayleyPhase (z x.1))⁻¹ * ψ.ofLp x
  left_inv ψ := by
    ext x
    have hne : cayleyPhase (z x.1) ≠ 0 := fun h ↦ by
      have := norm_cayleyPhase (z x.1); rw [h, norm_zero] at this; norm_num at this
    change (cayleyPhase (z x.1))⁻¹ * (cayleyPhase (z x.1) * ψ.ofLp x) = ψ.ofLp x
    rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  right_inv ψ := by
    ext x
    have hne : cayleyPhase (z x.1) ≠ 0 := fun h ↦ by
      have := norm_cayleyPhase (z x.1); rw [h, norm_zero] at this; norm_num at this
    change cayleyPhase (z x.1) * ((cayleyPhase (z x.1))⁻¹ * ψ.ofLp x) = ψ.ofLp x
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  norm_map' ψ := by
    change ‖WithLp.toLp 2 fun x : Ω × G ↦ cayleyPhase (z x.1) * ψ.ofLp x‖ = ‖ψ‖
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [norm_cayleyPhase]

/-- Coordinate formula for `cayleyDiag`. -/
@[simp]
theorem cayleyDiag_apply {Ω G : Type*} [Fintype Ω] [Fintype G] (z : Ω → ℝ)
    (ψ : EuclideanSpace ℂ (Ω × G)) (x : Ω × G) :
    (cayleyDiag z ψ).ofLp x = cayleyPhase (z x.1) * ψ.ofLp x := by
  rfl

/-- Cayley-Grover operator `W_z = U S_0 U† D_z = (2 |ψ⟩⟨ψ| - I) D_z`. -/
noncomputable def cayleyOp {Ω G : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G]
    (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)) (init : Ω × G)
    (z : Ω → ℝ) :
    EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G) :=
  (cayleyDiag z).trans (U.symm.trans ((stateRefl (ket init) (norm_ket init)).trans U))

/-- Reflection formula `cayleyOp U init z v = 2 ⟨U|init⟩, D_z v⟩ U|init⟩ - D_z v`. -/
theorem cayleyOp_apply {Ω G : Type*} [Fintype Ω] [DecidableEq Ω] [Fintype G] [DecidableEq G]
    (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)) (init : Ω × G)
    (z : Ω → ℝ) (v : EuclideanSpace ℂ (Ω × G)) :
    cayleyOp U init z v =
      (2 : ℂ) • (inner ℂ (U (ket init)) (cayleyDiag z v) • U (ket init)) - cayleyDiag z v := by
  simp only [cayleyOp, LinearIsometryEquiv.trans_apply, stateRefl_apply, map_sub, map_smul,
    U.apply_symm_apply]
  have hinner : inner ℂ (ket init) (U.symm (cayleyDiag z v)) =
      inner ℂ (U (ket init)) (cayleyDiag z v) := by
    rw [← U.inner_map_map (ket init) (U.symm (cayleyDiag z v)), U.apply_symm_apply]
  rw [hinner]

/-- **Core Kothari–O'Donnell approximate-eigenvector bound**:
for any purified oracle `U` for `p : PMF Ω` and any `z : Ω → ℝ` with mean `μ` and std `σ`,
letting `ψ = U |init⟩` and `λ = cayleyPhase μ = exp(2i arctan μ)`:
`‖(cayleyOp U init z)^[k] ψ - λ^k • ψ‖ ≤ 2 * √𝔼[z²] + 2 * k * |μ| * σ`. -/
theorem norm_cayleyOp_pow_sub_le {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G]
    {p : PMF Ω} {init : Ω × G}
    {U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)}
    (hU : IsPurifiedOracle p init U) (z : Ω → ℝ) (k : ℕ) :
    ‖(cayleyOp U init z)^[k] (U (ket init)) -
        (cayleyPhase (rvMean p z)) ^ k • U (ket init)‖ ≤
      2 * Real.sqrt (rvSecondMoment p z) + 2 * (k : ℝ) * |rvMean p z| * rvStd p z := by
  rcases isPurifiedOracle_iff.mp hU with ⟨φ, hφ_norm, hU_eq⟩
  set ψ := U (ket init)
  set μ := rvMean p z
  set σ := rvStd p z
  set lam := cayleyPhase μ
  have hslice_norm_sq : ∀ ω : Ω, ∑ g : G, ‖ψ.ofLp (ω, g)‖ ^ 2 = (p ω).toReal := by
    intro ω
    have hcoord : ∀ g : G, ψ.ofLp (ω, g) = ((Real.sqrt (p ω).toReal : ℝ) : ℂ) * (φ ω).ofLp g := by
      intro g
      rw [hU_eq, ofLp_sum, Finset.sum_eq_single ω]
      · simp [prodState_apply, ket_apply]
      · intro ω' _ hne; simp [prodState_apply, ket_apply, hne.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 = 1 := by
      have := hφ_norm ω
      rw [EuclideanSpace.norm_eq] at this
      have hsq := congrArg (· ^ 2) this
      rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), one_pow] at hsq
    calc ∑ g : G, ‖ψ.ofLp (ω, g)‖ ^ 2
        = ∑ g : G, (p ω).toReal * ‖(φ ω).ofLp g‖ ^ 2 := by
          refine Finset.sum_congr rfl fun g _ ↦ ?_
          rw [hcoord g, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
            Real.sq_sqrt ENNReal.toReal_nonneg]
      _ = (p ω).toReal * ∑ g : G, ‖(φ ω).ofLp g‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (p ω).toReal := by rw [h1, mul_one]
  -- Test vector `φ₀ = (I - i H_z) ψ`
  let φ₀ : EuclideanSpace ℂ (Ω × G) :=
    WithLp.toLp 2 fun x ↦ ((1 : ℂ) - (z x.1 : ℂ) * Complex.I) * ψ.ofLp x
  have hdiff_φ₀ : ‖φ₀ - ψ‖ = Real.sqrt (rvSecondMoment p z) := by
    have hsq : ‖φ₀ - ψ‖ ^ 2 = rvSecondMoment p z := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hterm : ∀ g : G, ‖(φ₀ - ψ).ofLp (ω, g)‖ ^ 2 = (z ω) ^ 2 * ‖ψ.ofLp (ω, g)‖ ^ 2 := by
        intro g
        have hc : (φ₀ - ψ).ofLp (ω, g) = (-((z ω : ℂ) * Complex.I)) * ψ.ofLp (ω, g) := by
          change ((1 : ℂ) - (z ω : ℂ) * Complex.I) * ψ.ofLp (ω, g) - ψ.ofLp (ω, g) = _
          ring
        rw [hc, norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
          mul_one, mul_pow, sq_abs]
      simp_rw [hterm, ← Finset.mul_sum, hslice_norm_sq ω]
      ring
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  -- Compute `D_z φ₀ = (I + i H_z) ψ` and `⟨ψ, D_z φ₀⟩ = 1 + i μ`
  have hDφ₀ : ∀ x : Ω × G, (cayleyDiag z φ₀).ofLp x =
      ((1 : ℂ) + (z x.1 : ℂ) * Complex.I) * ψ.ofLp x := fun x ↦ by
    simp only [cayleyDiag_apply, cayleyPhase, φ₀]
    have hne := one_sub_mul_I_ne_zero (z x.1)
    field_simp
  have hinner : inner ℂ ψ (cayleyDiag z φ₀) = (1 : ℂ) + (μ : ℂ) * Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change ∑ x : Ω × G, (cayleyDiag z φ₀).ofLp x * star (ψ.ofLp x) = _
    rw [Fintype.sum_prod_type]
    have hrow : ∀ ω : Ω, ∑ g : G, (cayleyDiag z φ₀).ofLp (ω, g) * star (ψ.ofLp (ω, g)) =
        ((1 : ℂ) + (z ω : ℂ) * Complex.I) * ((p ω).toReal : ℂ) := fun ω ↦ by
      have ht : ∀ g : G, (cayleyDiag z φ₀).ofLp (ω, g) * star (ψ.ofLp (ω, g)) =
          ((1 : ℂ) + (z ω : ℂ) * Complex.I) * ((‖ψ.ofLp (ω, g)‖ ^ 2 : ℝ) : ℂ) := fun g ↦ by
        rw [hDφ₀ (ω, g), mul_assoc]
        congr 1
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      simp_rw [ht, ← Finset.mul_sum, ← Complex.ofReal_sum, hslice_norm_sq ω]
    simp_rw [hrow]
    calc ∑ ω : Ω, ((1 : ℂ) + (z ω : ℂ) * Complex.I) * ((p ω).toReal : ℂ)
        = ((∑ ω : Ω, (p ω).toReal : ℝ) : ℂ) +
            ((∑ ω : Ω, (p ω).toReal * z ω : ℝ) : ℂ) * Complex.I := by
          simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ω _ ↦ by ring
      _ = (1 : ℂ) + (μ : ℂ) * Complex.I := by
          rw [Cslib.Probability.PMF.sum_toReal p]; rfl
  -- Exact residual identity: `(1 - i μ) * (W φ₀ - lam • φ₀) = 2 μ (μ - H_z) ψ`
  have hres_coord : ∀ x : Ω × G,
      (cayleyOp U init z φ₀ - lam • φ₀).ofLp x =
        (((2 : ℂ) * (μ : ℂ) * ((μ : ℂ) - (z x.1 : ℂ))) / ((1 : ℂ) - (μ : ℂ) * Complex.I)) *
          ψ.ofLp x := fun x ↦ by
    have hW := cayleyOp_apply U init z φ₀
    rw [hinner] at hW
    have hne := one_sub_mul_I_ne_zero μ
    change (cayleyOp U init z φ₀).ofLp x - lam * φ₀.ofLp x = _
    rw [hW]
    change (2 : ℂ) * (((1 : ℂ) + (μ : ℂ) * Complex.I) * ψ.ofLp x) - (cayleyDiag z φ₀).ofLp x -
        lam * (((1 : ℂ) - (z x.1 : ℂ) * Complex.I) * ψ.ofLp x) = _
    rw [hDφ₀ x]
    simp only [lam, cayleyPhase]
    field_simp
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -2 * (μ : ℂ) * (μ - z x.1 : ℂ) * ψ.ofLp x * hI2
  -- Take norm of the residual
  have hstep : ‖cayleyOp U init z φ₀ - lam • φ₀‖ ≤ 2 * |μ| * σ := by
    have hden_ge : 1 ≤ ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖ := by
      rw [norm_one_sub_mul_I]
      have : (1 : ℝ) ≤ 1 + μ ^ 2 := by linarith [sq_nonneg μ]
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + μ ^ 2) := Real.sqrt_le_sqrt this
    have hsq : ‖cayleyOp U init z φ₀ - lam • φ₀‖ ^ 2 ≤ (2 * |μ| * σ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hlhs : ∑ ω : Ω, ∑ g : G, ‖(cayleyOp U init z φ₀ - lam • φ₀).ofLp (ω, g)‖ ^ 2 =
          ((2 * |μ|) / ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖) ^ 2 * rvVar p z := by
        calc ∑ ω : Ω, ∑ g : G, ‖(cayleyOp U init z φ₀ - lam • φ₀).ofLp (ω, g)‖ ^ 2
            = ∑ ω : Ω, (((2 * |μ|) / ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖) ^ 2 *
                (z ω - μ) ^ 2) * ∑ g : G, ‖ψ.ofLp (ω, g)‖ ^ 2 := by
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun g _ ↦ ?_
              rw [hres_coord (ω, g), norm_mul, norm_div, norm_mul, norm_mul,
                show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs,
                ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
                mul_pow, div_pow, mul_pow, sq_abs]
              have hsub_sq : (μ - z ω) ^ 2 = (z ω - μ) ^ 2 := by ring
              rw [hsub_sq]; ring
          _ = ((2 * |μ|) / ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖) ^ 2 * rvVar p z := by
              simp_rw [hslice_norm_sq, rvVar, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ ↦ by ring
      rw [hlhs, mul_pow, rvStd_sq]
      have hquot : (2 * |μ|) / ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖ ≤ 2 * |μ| :=
        div_le_self (by positivity) hden_ge
      have hqsq : ((2 * |μ|) / ‖(1 : ℂ) - (μ : ℂ) * Complex.I‖) ^ 2 ≤ (2 * |μ|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hquot 2
      exact mul_le_mul_of_nonneg_right hqsq (rvVar_nonneg p z)
    nlinarith [norm_nonneg (cayleyOp U init z φ₀ - lam • φ₀),
      mul_nonneg (show (0 : ℝ) ≤ 2 * |μ| by positivity) (rvStd_nonneg p z)]
  -- Induct `‖W^k φ₀ - λ^k φ₀‖ ≤ k * (2 |μ| σ)`
  have hpow_φ₀ : ∀ j : ℕ, ‖(cayleyOp U init z)^[j] φ₀ - lam ^ j • φ₀‖ ≤
      (j : ℝ) * (2 * |μ| * σ) := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      calc ‖cayleyOp U init z ((cayleyOp U init z)^[j] φ₀) - (lam * lam ^ j) • φ₀‖
          = ‖cayleyOp U init z ((cayleyOp U init z)^[j] φ₀ - lam ^ j • φ₀) +
              lam ^ j • (cayleyOp U init z φ₀ - lam • φ₀)‖ := by
            congr 1
            simp only [map_sub, map_smul, smul_sub, smul_smul, mul_comm lam (lam ^ j)]
            abel
        _ ≤ ‖cayleyOp U init z ((cayleyOp U init z)^[j] φ₀ - lam ^ j • φ₀)‖ +
              ‖lam ^ j • (cayleyOp U init z φ₀ - lam • φ₀)‖ := norm_add_le _ _
        _ = ‖(cayleyOp U init z)^[j] φ₀ - lam ^ j • φ₀‖ +
              ‖cayleyOp U init z φ₀ - lam • φ₀‖ := by
            rw [LinearIsometryEquiv.norm_map, norm_smul, norm_pow, norm_cayleyPhase, one_pow,
              one_mul]
        _ ≤ (j : ℝ) * (2 * |μ| * σ) + 2 * |μ| * σ := add_le_add ih hstep
        _ = ((j + 1 : ℕ) : ℝ) * (2 * |μ| * σ) := by push_cast; ring
  -- Triangle inequality transferring from `φ₀` back to `ψ`
  have hWpow_norm : ∀ j (v : EuclideanSpace ℂ (Ω × G)), ‖(cayleyOp U init z)^[j] v‖ = ‖v‖ := by
    intro j v
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', LinearIsometryEquiv.norm_map, ih]
  have hWpow_sub : ∀ j (u v : EuclideanSpace ℂ (Ω × G)),
      (cayleyOp U init z)^[j] u - (cayleyOp U init z)^[j] v =
        (cayleyOp U init z)^[j] (u - v) := by
    intro j u v
    induction j with
    | zero => rfl
    | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          Function.iterate_succ_apply', ← (cayleyOp U init z).map_sub, ih]
  calc ‖(cayleyOp U init z)^[k] ψ - lam ^ k • ψ‖
      = ‖((cayleyOp U init z)^[k] ψ - (cayleyOp U init z)^[k] φ₀) +
          ((cayleyOp U init z)^[k] φ₀ - lam ^ k • φ₀) +
          (lam ^ k • φ₀ - lam ^ k • ψ)‖ := by congr 1; abel
    _ ≤ ‖(cayleyOp U init z)^[k] ψ - (cayleyOp U init z)^[k] φ₀‖ +
          ‖(cayleyOp U init z)^[k] φ₀ - lam ^ k • φ₀‖ +
          ‖lam ^ k • φ₀ - lam ^ k • ψ‖ := by
        have h1 := norm_add_le
          (((cayleyOp U init z)^[k] ψ - (cayleyOp U init z)^[k] φ₀) +
            ((cayleyOp U init z)^[k] φ₀ - lam ^ k • φ₀))
          (lam ^ k • φ₀ - lam ^ k • ψ)
        have h2 := norm_add_le
          ((cayleyOp U init z)^[k] ψ - (cayleyOp U init z)^[k] φ₀)
          ((cayleyOp U init z)^[k] φ₀ - lam ^ k • φ₀)
        linarith
    _ = ‖φ₀ - ψ‖ + ‖(cayleyOp U init z)^[k] φ₀ - lam ^ k • φ₀‖ + ‖φ₀ - ψ‖ := by
        rw [hWpow_sub, hWpow_norm, norm_sub_rev ψ φ₀, ← smul_sub, norm_smul, norm_pow,
          norm_cayleyPhase, one_pow, one_mul]
    _ ≤ 2 * Real.sqrt (rvSecondMoment p z) + 2 * (k : ℝ) * |μ| * σ := by
        rw [hdiff_φ₀]; linarith [hpow_φ₀ k]

/-! ### Single-Shot Cayley Phase Estimation Circuit -/

/-- Helper schedule for the `OracleMode` register in `cayleyQPECircuit`. -/
private def cayleyModeAfter {M : ℕ} (t : ℕ) (j : Fin M) : OracleMode :=
  if t = 0 then .id
  else if t = 1 then .fwd
  else if t % 2 = 0 then (if (t - 2) / 2 < j.1 then .inv else .id)
  else (if (t - 3) / 2 < j.1 then .fwd else .id)

/-- Single-shot Cayley-QPE circuit on precision register `Fin M` (`2 ≤ M`) using `2 * (M - 1) + 1`
queries to `U` and `U†`. -/
noncomputable def cayleyQPECircuit {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (z : Ω → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    QuantumOracleCircuit (Ω × G) (Fin M) := by
  have : NeZero M := ⟨by omega⟩
  let S := Ω × G
  let eJ : (S × OracleMode × Fin M) ≃ (Fin M × (S × OracleMode)) :=
    { toFun := fun ⟨s, m, j⟩ ↦ (j, (s, m))
      invFun := fun ⟨j, s, m⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftJ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eJ).trans
      ((ctrlUnitary fun j ↦ tensorUnitary (V j) (W j)).trans (reindexUnitary eJ.symm))
  let eFin : (S × OracleMode × Fin M) ≃ ((S × OracleMode) × Fin M) :=
    { toFun := fun ⟨s, m, j⟩ ↦ ((s, m), j)
      invFun := fun ⟨⟨s, m⟩, j⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let applyInvQFT : EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eFin).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)).trans (reindexUnitary eFin.symm))
  let initVec : EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) • ket (init, OracleMode.id, j)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hinit_norm : ‖initVec‖ = 1 := by
    have hcoord : ∀ s m j, initVec.ofLp (s, m, j) =
        if s = init ∧ m = OracleMode.id then ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) else 0 := by
      intro s m j
      simp only [initVec, ofLp_sum]
      rw [Finset.sum_eq_single j]
      · simp only [ofLp_smul, ket_apply, Prod.mk.injEq, and_true]
        by_cases h : s = init ∧ m = OracleMode.id <;> simp [h]
      · intro j' _ hj'; simp [ket_apply, hj'.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ p : S × OracleMode × Fin M, ‖initVec.ofLp p‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single init]
      · rw [Fintype.sum_prod_type, Finset.sum_eq_single OracleMode.id]
        · calc ∑ j : Fin M, ‖initVec.ofLp (init, OracleMode.id, j)‖ ^ 2
              = ∑ _j : Fin M, (1 / (M : ℝ)) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [hcoord]; simp [Real.sq_sqrt hMpos.le]
            _ = 1 := by simp [hMpos.ne']
        · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by rw [hcoord]; simp [hm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro s _ hs; exact Finset.sum_eq_zero fun p _ ↦ by rw [hcoord]; simp [hs]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, Real.sqrt_one]
  let stepFn : Fin (2 * (M - 1) + 1) →
      (EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M)) := fun k ↦
    if k.1 = 0 then
      liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (cayleyModeAfter 0 j) (cayleyModeAfter 1 j))
    else if k.1 % 2 = 1 then
      let r := (k.1 - 1) / 2
      liftJ (fun j ↦ if r < j.1 then cayleyDiag z else LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (cayleyModeAfter k.1 j) (cayleyModeAfter (k.1 + 1) j))
    else
      let r := (k.1 - 2) / 2
      liftJ (fun j ↦ if r < j.1 then stateRefl (ket init) (norm_ket init)
          else LinearIsometryEquiv.refl ℂ _)
        (fun j ↦ modeSwap (cayleyModeAfter k.1 j) (cayleyModeAfter (k.1 + 1) j))
  let resetMode : EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (cayleyModeAfter (2 * (M - 1) + 1) j) OracleMode.id)
  exact
    { queries := 2 * (M - 1) + 1
      init := initVec
      init_norm := hinit_norm
      step := stepFn
      final := resetMode.trans applyInvQFT }

/-- Query count of `cayleyQPECircuit` is `2 * (M - 1) + 1`. -/
theorem cayleyQPECircuit_queries {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (z : Ω → ℝ) (M : ℕ) (hM : 2 ≤ M) :
    (cayleyQPECircuit init z M hM).queries = 2 * (M - 1) + 1 := by
  rfl

/-- Output state of `cayleyQPECircuit`. -/
theorem cayleyQPECircuit_run {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G] (init : Ω × G) (z : Ω → ℝ) (M : ℕ) (hM : 2 ≤ M)
    (U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)) :
    (cayleyQPECircuit init z M hM).run U =
      ∑ y : Fin M,
        prodState
          (((1 / (M : ℝ) : ℝ) : ℂ) •
            ∑ j : Fin M,
              Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) •
                ((cayleyOp U init z)^[j.1] (U (ket init))))
          (ket (OracleMode.id, y)) := by
  have : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let S := Ω × G
  let eJ : (S × OracleMode × Fin M) ≃ (Fin M × (S × OracleMode)) :=
    { toFun := fun ⟨s, m, j⟩ ↦ (j, (s, m))
      invFun := fun ⟨j, s, m⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  let liftJ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode)) :
      EuclideanSpace ℂ (S × OracleMode × Fin M) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (S × OracleMode × Fin M) :=
    (reindexUnitary eJ).trans
      ((ctrlUnitary fun j ↦ tensorUnitary (V j) (W j)).trans (reindexUnitary eJ.symm))
  have hliftJ : ∀ (V : Fin M → (EuclideanSpace ℂ S ≃ₗᵢ[ℂ] EuclideanSpace ℂ S))
      (W : Fin M → (EuclideanSpace ℂ OracleMode ≃ₗᵢ[ℂ] EuclideanSpace ℂ OracleMode))
      (φ : EuclideanSpace ℂ S) (m : OracleMode) (j : Fin M),
      liftJ V W (prodState φ (ket (m, j))) =
        prodState (V j φ) (prodState (W j (ket m)) (ket j)) := by
    intro V W φ m j
    simp only [liftJ, LinearIsometryEquiv.trans_apply]
    have h1 : reindexUnitary eJ (prodState φ (ket (m, j))) =
        prodState (ket j) (prodState φ (ket m)) := by
      ext ⟨j', s', m'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eJ, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hj : j' = j <;> by_cases hm : m' = m <;> simp [hj, hm]
    rw [h1, ctrlUnitary_prodState_ket, tensorUnitary_prodState]
    ext ⟨s', m', j'⟩
    simp only [reindexUnitary_apply, prodState_apply, ket_apply, eJ, Equiv.symm_symm,
      Equiv.coe_fn_mk]
    ring
  have hq : (cayleyQPECircuit init z M hM).queries = 2 * (M - 1) + 1 := rfl
  have hloop : ∀ (r : ℕ) (hr : r ≤ M - 1),
      (cayleyQPECircuit init z M hM).runPrefix U (2 * r + 1) (by rw [hq]; omega) =
        ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
          prodState ((cayleyOp U init z)^[min r j.1] (U (ket init)))
            (ket (cayleyModeAfter (2 * r + 1) j, j)) := by
    intro r
    induction r with
    | zero =>
      intro hr
      simp only [Nat.mul_zero, zero_add, Nat.zero_min, Function.iterate_zero_apply]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_zero]
      have hst : (cayleyQPECircuit init z M hM).step ⟨0, by rw [hq]; omega⟩ =
          liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (cayleyModeAfter 0 j) (cayleyModeAfter 1 j)) := by
        simp [cayleyQPECircuit, liftJ, eJ, S]
      rw [hst]
      change oracleCall U (liftJ _ _
        (∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) • ket (init, OracleMode.id, j))) = _
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have hk : ket (init, OracleMode.id, j) = prodState (ket init) (ket (OracleMode.id, j)) :=
        (prodState_ket _ _).symm
      rw [hk, hliftJ, LinearIsometryEquiv.coe_refl, id_eq]
      have hm0 : cayleyModeAfter 0 j = OracleMode.id := rfl
      have hm1 : cayleyModeAfter 1 j = OracleMode.fwd := rfl
      rw [hm0, modeSwap_ket, hm1, prodState_ket, oracleCall_prodState_ket]
    | succ r ih =>
      intro hr
      have hr' : r ≤ M - 1 := by omega
      have hstep_eq : 2 * (r + 1) + 1 = (2 * r + 1 + 1) + 1 := by ring
      rw [(cayleyQPECircuit init z M hM).runPrefix_congr U hstep_eq (by rw [hq]; omega)
        (by rw [hq]; omega)]
      rw [QuantumOracleCircuit.runPrefix_succ, QuantumOracleCircuit.runPrefix_succ]
      rw [ih hr']
      have hst1 : (cayleyQPECircuit init z M hM).step ⟨2 * r + 1, by rw [hq]; omega⟩ =
          liftJ (fun j ↦ if r < j.1 then cayleyDiag z else LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (cayleyModeAfter (2 * r + 1) j) (cayleyModeAfter (2 * r + 2) j)) := by
        have h2 : (2 * r + 1) % 2 = 1 := by omega
        simp [cayleyQPECircuit, liftJ, eJ, S, h2]
      have hst2 : (cayleyQPECircuit init z M hM).step ⟨2 * r + 1 + 1, by rw [hq]; omega⟩ =
          liftJ (fun j ↦ if r < j.1 then stateRefl (ket init) (norm_ket init)
              else LinearIsometryEquiv.refl ℂ _)
            (fun j ↦ modeSwap (cayleyModeAfter (2 * r + 2) j) (cayleyModeAfter (2 * r + 3) j)) := by
        have h2 : (2 * r + 1 + 1) % 2 ≠ 1 := by omega
        simp [cayleyQPECircuit, liftJ, eJ, S, h2]
      rw [hst1, hst2]
      simp only [map_sum, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      rw [hliftJ, modeSwap_ket, prodState_ket, oracleCall_prodState_ket,
        hliftJ, modeSwap_ket, prodState_ket, oracleCall_prodState_ket]
      have hm2 : cayleyModeAfter (2 * r + 2) j =
          if r < j.1 then OracleMode.inv else OracleMode.id := by
        simp [cayleyModeAfter, show 2 * r + 2 ≠ 1 by omega, show (2 * r + 2) % 2 = 0 by omega]
      have hm3 : cayleyModeAfter (2 * r + 3) j =
          if r < j.1 then OracleMode.fwd else OracleMode.id := by
        simp [cayleyModeAfter, show 2 * r + 3 ≠ 1 by omega]
      rw [show 2 * (r + 1) + 1 = 2 * r + 3 by ring]
      by_cases hlt : r < j.1
      · simp only [hlt, ite_true, hm2, hm3]
        have hmin1 : min r j.1 = r := Nat.min_eq_left hlt.le
        have hmin2 : min (r + 1) j.1 = r + 1 := Nat.min_eq_left hlt
        rw [hmin1, hmin2, Function.iterate_succ_apply']
        rfl
      · simp only [hlt, ite_false, hm2, hm3, LinearIsometryEquiv.coe_refl, id_eq]
        have hmin1 : min r j.1 = j.1 := Nat.min_eq_right (by omega)
        have hmin2 : min (r + 1) j.1 = j.1 := Nat.min_eq_right (by omega)
        rw [hmin1, hmin2]
  rw [QuantumOracleCircuit.run_eq]
  have hpref := hloop (M - 1) le_rfl
  let eFin : (S × OracleMode × Fin M) ≃ ((S × OracleMode) × Fin M) :=
    { toFun := fun ⟨s, m, j⟩ ↦ ((s, m), j)
      invFun := fun ⟨⟨s, m⟩, j⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  change ((liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (cayleyModeAfter (2 * (M - 1) + 1) j) OracleMode.id)).trans
    ((reindexUnitary eFin).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)).trans
        (reindexUnitary eFin.symm))))
    ((cayleyQPECircuit init z M hM).runPrefix U (2 * (M - 1) + 1) le_rfl) = _
  rw [hpref, LinearIsometryEquiv.trans_apply]
  have hreset : liftJ (fun _ ↦ LinearIsometryEquiv.refl ℂ _)
      (fun j ↦ modeSwap (cayleyModeAfter (2 * (M - 1) + 1) j) OracleMode.id)
      (∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
        prodState ((cayleyOp U init z)^[min (M - 1) j.1] (U (ket init)))
          (ket (cayleyModeAfter (2 * (M - 1) + 1) j, j))) =
      ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
        prodState ((cayleyOp U init z)^[j.1] (U (ket init))) (ket (OracleMode.id, j)) := by
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hliftJ, LinearIsometryEquiv.coe_refl, id_eq, modeSwap_ket, prodState_ket,
      Nat.min_eq_right (by omega : j.1 ≤ M - 1)]
  rw [hreset]
  ext ⟨s, m, y⟩
  simp only [LinearIsometryEquiv.trans_apply, map_sum, map_smul, ofLp_sum, ofLp_smul]
  have hterm : ∀ j : Fin M,
      ((reindexUnitary eFin.symm)
        (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)
          (reindexUnitary eFin
            (prodState ((cayleyOp U init z)^[j.1] (U (ket init)))
              (ket (OracleMode.id, j)))))).ofLp (s, m, y) =
      (((cayleyOp U init z)^[j.1] (U (ket init))).ofLp s * (ket OracleMode.id).ofLp m) *
        (invQFT M (ket j)).ofLp y := by
    intro j
    have hre : reindexUnitary eFin
        (prodState ((cayleyOp U init z)^[j.1] (U (ket init))) (ket (OracleMode.id, j))) =
        prodState (prodState ((cayleyOp U init z)^[j.1] (U (ket init))) (ket OracleMode.id))
          (ket j) := by
      ext ⟨⟨s', m'⟩, j'⟩
      simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFin, Equiv.coe_fn_symm_mk,
        Prod.mk.injEq]
      by_cases hm : m' = OracleMode.id <;> by_cases hj : j' = j <;> simp [hm, hj]
    rw [hre, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
    simp [reindexUnitary_apply, prodState_apply, eFin]
  simp_rw [hterm, invQFT_ket]
  symm
  rw [Finset.sum_eq_single y]
  · simp only [prodState_apply, ket_apply, Prod.mk.injEq, and_true, ofLp_smul, ofLp_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hc : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
        ((1 / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
    by_cases hm : m = OracleMode.id
    · simp only [hm, ite_true, mul_one]
      linear_combination -(Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        Complex.I)) * ((cayleyOp U init z)^[j.1] (U (ket init))).ofLp s) * hc
    · simp [hm]
  · intro y' _ hy'; simp [prodState_apply, ket_apply, hy'.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Signed phase decoder mapping `y : Fin M` into `(-π / 2, π / 2]`. -/
noncomputable def cayleySignedAngle (M : ℕ) (y : Fin M) : ℝ :=
  if 2 * y.1 ≤ M then Real.pi * ((y : ℝ) / (M : ℝ)) else Real.pi * ((y : ℝ) / (M : ℝ) - 1)

/-- Single-shot Cayley-QPE estimate `tan (cayleySignedAngle M y)`. -/
noncomputable def cayleyEstimate (M : ℕ) (y : Fin M) : ℝ :=
  Real.tan (cayleySignedAngle M y)

/-- Elementary Lipschitz bound `|tan a - tan b| ≤ 2 * |a - b|` for `|a|, |b| ≤ 1 / 10`. -/
private theorem abs_tan_sub_le {a b : ℝ} (ha : |a| ≤ 1 / 10) (hb : |b| ≤ 1 / 10) :
    |Real.tan a - Real.tan b| ≤ 2 * |a - b| := by
  have hca : 99 / 100 ≤ Real.cos a := by
    have h1 : 1 - a ^ 2 / 2 ≤ Real.cos a := Real.one_sub_sq_div_two_le_cos
    have hsq : a ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg a) ha 2; rwa [sq_abs] at this
    linarith
  have hcb : 99 / 100 ≤ Real.cos b := by
    have h1 : 1 - b ^ 2 / 2 ≤ Real.cos b := Real.one_sub_sq_div_two_le_cos
    have hsq : b ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg b) hb 2; rwa [sq_abs] at this
    linarith
  have hdiff : Real.tan a - Real.tan b = Real.sin (a - b) / (Real.cos a * Real.cos b) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]
    field_simp [(by linarith : Real.cos a ≠ 0), (by linarith : Real.cos b ≠ 0)]
  have hprod : 1 / 2 ≤ Real.cos a * Real.cos b := by nlinarith
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < Real.cos a * Real.cos b),
    div_le_iff₀ (by linarith : 0 < Real.cos a * Real.cos b)]
  calc |Real.sin (a - b)| ≤ |a - b| := Real.abs_sin_le_abs
    _ ≤ 2 * |a - b| * (Real.cos a * Real.cos b) := by nlinarith [abs_nonneg (a - b)]

/-- Single-shot Cayley-QPE accuracy bound: whenever `|μ| ≤ 1 / 1000`, `σ ≤ 1 / 1000`,
`M ≥ 1000`, and `2 * M * |μ| * σ ≤ 3 / 50`, the estimator `cayleyEstimate M y` satisfies
`|cayleyEstimate M y - μ| ≤ 2 * π / M` with failure probability at most `5 / 12`. -/
theorem cayleyQPECircuit_fail_le {Ω G : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype G] [DecidableEq G]
    {p : PMF Ω} {init : Ω × G}
    {U : EuclideanSpace ℂ (Ω × G) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Ω × G)}
    (hU : IsPurifiedOracle p init U) (z : Ω → ℝ)
    (M : ℕ) (hM : 1000 ≤ M)
    (hμ : |rvMean p z| ≤ 1 / 1000) (hσ : rvStd p z ≤ 1 / 1000)
    (hMμσ : 2 * (M : ℝ) * |rvMean p z| * rvStd p z ≤ 3 / 50) :
    have hM2 : 2 ≤ M := by omega
    (((cayleyQPECircuit init z M hM2).outputDist U).toOuterMeasure
      {x | ¬ (rvMean p z - 2 * Real.pi / M ≤ cayleyEstimate M x.2.2 ∧
        cayleyEstimate M x.2.2 ≤ rvMean p z + 2 * Real.pi / M)}).toReal ≤ 5 / 12 := by
  classical
  intro hM2
  have : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  set μ := rvMean p z
  set σ := rvStd p z
  set ψ := U (ket init)
  have hψ_norm : ‖ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_ket]
  -- Construct ideal QPE state `Φ_ideal` replacing `(cayleyOp)^[j] ψ` with `lam^j • ψ`
  set lam := cayleyPhase μ
  let eFin : ((Ω × G) × OracleMode × Fin M) ≃ (((Ω × G) × OracleMode) × Fin M) :=
    { toFun := fun ⟨s, m, j⟩ ↦ ((s, m), j)
      invFun := fun ⟨⟨s, m⟩, j⟩ ↦ (s, m, j)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let applyInvQFT : EuclideanSpace ℂ ((Ω × G) × OracleMode × Fin M) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ ((Ω × G) × OracleMode × Fin M) :=
    (reindexUnitary eFin).trans
      ((tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)).trans (reindexUnitary eFin.symm))
  let preReal : EuclideanSpace ℂ ((Ω × G) × OracleMode × Fin M) :=
    ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
      prodState ((cayleyOp U init z)^[j.1] ψ) (ket (OracleMode.id, j))
  let preIdeal : EuclideanSpace ℂ ((Ω × G) × OracleMode × Fin M) :=
    ∑ j : Fin M, ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) •
      prodState (lam ^ j.1 • ψ) (ket (OracleMode.id, j))
  let ΦIdeal : EuclideanSpace ℂ ((Ω × G) × OracleMode × Fin M) := applyInvQFT preIdeal
  -- `applyInvQFT preReal = C.run U`
  have hreal_eq : applyInvQFT preReal = (cayleyQPECircuit init z M hM2).run U := by
    rw [cayleyQPECircuit_run]
    ext ⟨s, m, y⟩
    simp only [applyInvQFT, preReal, LinearIsometryEquiv.trans_apply, map_sum, map_smul,
      ofLp_sum, ofLp_smul]
    have hterm : ∀ j : Fin M,
        ((reindexUnitary eFin.symm)
          (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)
            (reindexUnitary eFin
              (prodState ((cayleyOp U init z)^[j.1] ψ) (ket (OracleMode.id, j)))))).ofLp
            (s, m, y) =
        (((cayleyOp U init z)^[j.1] ψ).ofLp s * (ket OracleMode.id).ofLp m) *
          (invQFT M (ket j)).ofLp y := fun j ↦ by
      have hre : reindexUnitary eFin
          (prodState ((cayleyOp U init z)^[j.1] ψ) (ket (OracleMode.id, j))) =
          prodState (prodState ((cayleyOp U init z)^[j.1] ψ) (ket OracleMode.id)) (ket j) := by
        ext ⟨⟨s', m'⟩, j'⟩
        simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFin, Equiv.coe_fn_symm_mk,
          Prod.mk.injEq]
        by_cases hm : m' = OracleMode.id <;> by_cases hj : j' = j <;> simp [hm, hj]
      rw [hre, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
      simp [reindexUnitary_apply, prodState_apply, eFin]
    simp_rw [hterm, invQFT_ket]
    symm
    rw [Finset.sum_eq_single y]
    · simp only [prodState_apply, ket_apply, Prod.mk.injEq, and_true, ofLp_smul, ofLp_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hc : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
          ((1 / (M : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
      by_cases hm : m = OracleMode.id
      · simp only [hm, ite_true, mul_one]
        linear_combination -(Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
          Complex.I)) * ((cayleyOp U init z)^[j.1] ψ).ofLp s) * hc
      · simp [hm]
    · intro y' _ hy'; simp [prodState_apply, ket_apply, hy'.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- `‖ΦIdeal‖ = 1`
  have hΦIdeal_norm : ‖ΦIdeal‖ = 1 := by
    rw [show ‖ΦIdeal‖ = ‖preIdeal‖ from applyInvQFT.norm_map preIdeal]
    have hsq : ‖preIdeal‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext s; rw [Fintype.sum_prod_type]
      have hcoord : ∀ s m j, preIdeal.ofLp (s, m, j) =
          if m = OracleMode.id then
            ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * (lam ^ j.1 * ψ.ofLp s)
          else 0 := fun s m j ↦ by
        simp only [preIdeal, ofLp_sum]
        rw [Finset.sum_eq_single j]
        · simp only [ofLp_smul, prodState_apply, ket_apply, Prod.mk.injEq, and_true]
          by_cases hm : m = OracleMode.id <;> simp [hm]
        · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ∑ s : Ω × G, ∑ m : OracleMode, ∑ j : Fin M, ‖preIdeal.ofLp (s, m, j)‖ ^ 2
          = ∑ s : Ω × G, ∑ j : Fin M, (1 / (M : ℝ)) * ‖ψ.ofLp s‖ ^ 2 := by
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Finset.sum_eq_single OracleMode.id]
            · refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hcoord s OracleMode.id j]
              simp only [lam, ite_true, norm_mul, norm_pow, norm_cayleyPhase, one_pow, one_mul,
                Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, div_pow,
                Real.sq_sqrt hMpos.le]
            · intro m _ hm; exact Finset.sum_eq_zero fun j _ ↦ by rw [hcoord s m j]; simp [hm]
            · intro h; exact absurd (Finset.mem_univ _) h
        _ = ∑ s : Ω × G, ‖ψ.ofLp s‖ ^ 2 := by
            refine Finset.sum_congr rfl fun s _ ↦ by simp [hMpos.ne']
        _ = 1 := by rw [← EuclideanSpace.norm_sq_eq, hψ_norm, one_pow]
    nlinarith [norm_nonneg preIdeal]
  -- Bound `‖C.run U - ΦIdeal‖ = ‖preReal - preIdeal‖ ≤ 2 √𝔼[z²] + 2 M |μ| σ ≤ 7 / 100`
  have hnorm_diff : ‖(cayleyQPECircuit init z M hM2).run U - ΦIdeal‖ ≤ 7 / 100 := by
    rw [← hreal_eq, show applyInvQFT preReal - ΦIdeal = applyInvQFT (preReal - preIdeal) from
      (map_sub applyInvQFT preReal preIdeal).symm, applyInvQFT.norm_map]
    have hE2 : Real.sqrt (rvSecondMoment p z) ≤ 2 / 1000 := by
      have h1 : rvSecondMoment p z ≤ (2 / 1000 : ℝ) ^ 2 := by
        rw [rvSecondMoment_eq_rvVar_add_sq, ← rvStd_sq]
        have hμ2 : μ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg μ) hμ 2; rwa [sq_abs] at this
        have hσ2 : σ ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 :=
          pow_le_pow_left₀ (rvStd_nonneg p z) hσ 2
        nlinarith
      calc Real.sqrt (rvSecondMoment p z)
          ≤ Real.sqrt ((2 / 1000 : ℝ) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 / 1000 := Real.sqrt_sq (by norm_num)
    have hsq : ‖preReal - preIdeal‖ ^ 2 ≤ (7 / 100 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext s; rw [Fintype.sum_prod_type]
      have hcoord : ∀ s m j, (preReal - preIdeal).ofLp (s, m, j) =
          if m = OracleMode.id then
            ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) *
              (((cayleyOp U init z)^[j.1] ψ) - lam ^ j.1 • ψ).ofLp s
          else 0 := fun s m j ↦ by
        change preReal.ofLp (s, m, j) - preIdeal.ofLp (s, m, j) = _
        simp only [preReal, preIdeal, ofLp_sum]
        rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
        · simp only [ofLp_smul, prodState_apply, ket_apply, Prod.mk.injEq, and_true]
          by_cases hm : m = OracleMode.id
          · simp only [hm, ite_true, mul_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
          · simp [hm]
        · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
        · intro j' _ hj'; simp [prodState_apply, ket_apply, hj'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      calc ∑ s : Ω × G, ∑ m : OracleMode, ∑ j : Fin M, ‖(preReal - preIdeal).ofLp (s, m, j)‖ ^ 2
          = ∑ j : Fin M, (1 / (M : ℝ)) *
              ∑ s : Ω × G, ‖(((cayleyOp U init z)^[j.1] ψ) - lam ^ j.1 • ψ).ofLp s‖ ^ 2 := by
            conv_lhs => arg 2; ext s; rw [Finset.sum_eq_single OracleMode.id
              (fun m _ hm ↦ Finset.sum_eq_zero fun j _ ↦ by rw [hcoord s m j]; simp [hm])
              (fun h ↦ absurd (Finset.mem_univ _) h)]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [hcoord s OracleMode.id j]
            simp [mul_pow, Real.sq_sqrt hMpos.le]
        _ = ∑ j : Fin M, (1 / (M : ℝ)) * ‖(cayleyOp U init z)^[j.1] ψ - lam ^ j.1 • ψ‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ by rw [EuclideanSpace.norm_sq_eq]
        _ ≤ ∑ _j : Fin M, (1 / (M : ℝ)) * (7 / 100 : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hbj := norm_cayleyOp_pow_sub_le hU z j.1
            have hjM : (j.1 : ℝ) ≤ M := Nat.cast_le.mpr j.2.le
            have hle7 : ‖(cayleyOp U init z)^[j.1] ψ - lam ^ j.1 • ψ‖ ≤ 7 / 100 := by
              have : 2 * (j.1 : ℝ) * |μ| * σ ≤ 2 * (M : ℝ) * |μ| * σ := by
                have h1 : 0 ≤ 2 * |μ| * σ := mul_nonneg (by positivity) (rvStd_nonneg p z)
                nlinarith
              linarith
            exact pow_le_pow_left₀ (norm_nonneg _) hle7 2
        _ = (7 / 100 : ℝ) ^ 2 := by simp [hMpos.ne']
    nlinarith [norm_nonneg (preReal - preIdeal)]
  -- Define good outcomes `acc` and prove `measureProb ΦIdeal acc ≥ 2 / 3`
  let accY (y : Fin M) : Prop :=
    μ - 2 * Real.pi / M ≤ cayleyEstimate M y ∧ cayleyEstimate M y ≤ μ + 2 * Real.pi / M
  let acc : Finset ((Ω × G) × OracleMode × Fin M) := Finset.univ.filter fun x ↦ accY x.2.2
  have hideal_eval : ∀ (s : Ω × G) (m : OracleMode) (y : Fin M),
      ΦIdeal.ofLp (s, m, y) =
        if m = OracleMode.id then
          (((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M,
              Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)) *
                lam ^ j.1) * ψ.ofLp s
        else 0 := by
    intro s m y
    simp only [ΦIdeal, applyInvQFT, preIdeal, LinearIsometryEquiv.trans_apply, map_sum, map_smul,
      ofLp_sum, ofLp_smul]
    have hterm : ∀ j : Fin M,
        ((reindexUnitary eFin.symm)
          (tensorUnitary (LinearIsometryEquiv.refl ℂ _) (invQFT M)
            (reindexUnitary eFin (prodState (lam ^ j.1 • ψ) (ket (OracleMode.id, j)))))).ofLp
            (s, m, y) =
        ((lam ^ j.1 * ψ.ofLp s) * (ket OracleMode.id).ofLp m) * (invQFT M (ket j)).ofLp y :=
      fun j ↦ by
        have hre : reindexUnitary eFin (prodState (lam ^ j.1 • ψ) (ket (OracleMode.id, j))) =
            prodState (prodState (lam ^ j.1 • ψ) (ket OracleMode.id)) (ket j) := by
          ext ⟨⟨s', m'⟩, j'⟩
          simp only [reindexUnitary_apply, prodState_apply, ket_apply, eFin, Equiv.coe_fn_symm_mk,
            Prod.mk.injEq]
          by_cases hm : m' = OracleMode.id <;> by_cases hj : j' = j <;> simp [hm, hj]
        rw [hre, tensorUnitary_prodState, LinearIsometryEquiv.coe_refl, id_eq]
        simp [reindexUnitary_apply, prodState_apply, eFin]
    simp_rw [hterm, invQFT_ket]
    have hc : ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) * ((1 / Real.sqrt (M : ℝ) : ℝ) : ℂ) =
        ((1 / (M : ℝ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt hMpos.le]
    by_cases hm : m = OracleMode.id
    · simp only [hm, ite_true, ket_apply, mul_one, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      linear_combination (Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
        Complex.I)) * lam ^ j.1 * ψ.ofLp s) * hc
    · simp only [hm, ite_false, ket_apply, mul_zero, zero_mul, Finset.sum_const_zero]
  set ω : ℝ := if 0 ≤ μ then Real.arctan μ / Real.pi else 1 + Real.arctan μ / Real.pi
  have harctan_abs : |Real.arctan μ| ≤ 1 / 1000 :=
    (Real.abs_arctan_le_abs (x := μ)).trans hμ
  have hω_bounds : 0 ≤ ω ∧ ω ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hdiv : |Real.arctan μ| / Real.pi ≤ 1 / 3000 := by
      rw [div_le_div_iff₀ Real.pi_pos (by positivity)]; nlinarith
    by_cases h : 0 ≤ μ
    · simp only [ω, h, ite_true]
      have hnn : 0 ≤ Real.arctan μ := Real.arctan_nonneg.mpr h
      exact ⟨by positivity, by rw [abs_of_nonneg hnn] at hdiv; linarith⟩
    · simp only [ω, h, ite_false]
      push Not at h
      have hneg : Real.arctan μ ≤ 0 := by
        have := Real.arctan_nonneg.mpr (show 0 ≤ -μ by linarith)
        rw [Real.arctan_neg] at this; linarith
      rw [abs_of_nonpos hneg, neg_div] at hdiv
      have hdiv_le : Real.arctan μ / Real.pi ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hneg Real.pi_pos.le
      exact ⟨by linarith, by linarith⟩
  have hgood_imp_acc : ∀ y : Fin M,
      (|(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ)) → accY y := by
    intro y hy
    have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
    have hM1000 : (1000 : ℝ) ≤ M := Nat.cast_le.mpr hM
    have h1M : 1 / (M : ℝ) ≤ 1 / 1000 := by
      rw [div_le_div_iff₀ hMpos (by positivity)]; linarith
    have hang : |cayleySignedAngle M y - Real.arctan μ| ≤ Real.pi / M := by
      have hdiff_mod : ∃ m : ℤ, |(y : ℝ) / M - Real.arctan μ / Real.pi - (m : ℝ)| ≤
        1 / (M : ℝ) := by
        by_cases h : 0 ≤ μ
        · simp only [ω, h, ite_true] at hy
          rcases hy with h1 | h1 | h1
          · exact ⟨0, by simpa using h1⟩
          · exact ⟨-1, by simpa [sub_neg_eq_add] using h1⟩
          · exact ⟨1, by simpa using h1⟩
        · simp only [ω, h, ite_false] at hy
          rcases hy with h1 | h1 | h1
          · exact ⟨1, by convert h1 using 2; ring⟩
          · exact ⟨0, by convert h1 using 2; ring⟩
          · exact ⟨2, by convert h1 using 2; ring⟩
      rcases hdiff_mod with ⟨m, hm⟩
      have hA : |Real.arctan μ / Real.pi| ≤ 1 / 3000 := by
        rw [abs_div, abs_of_pos Real.pi_pos, div_le_div_iff₀ Real.pi_pos (by positivity)]
        nlinarith
      have hy0 : 0 ≤ (y : ℝ) / M := by positivity
      have hy1 : (y : ℝ) / M < 1 := (div_lt_one hMpos).mpr (Nat.cast_lt.mpr y.2)
      -- Deduce `m ∈ {0, 1}` and match `2 * y ≤ M`
      have hm_bounds : -1 < (m : ℝ) ∧ (m : ℝ) < 2 := by
        have h1 := abs_le.mp hm
        have h2 := abs_le.mp hA
        constructor <;> linarith
      have hm01 : m = 0 ∨ m = 1 := by
        have hlo : (-1 : ℤ) < m := Int.cast_lt.mp (by simpa using hm_bounds.1)
        have hhi : m < 2 := Int.cast_lt.mp (by simpa using hm_bounds.2)
        omega
      rcases hm01 with rfl | rfl
      · simp only [Int.cast_zero, sub_zero] at hm
        have hy_half : 2 * y.1 ≤ M := by
          have h1 := (abs_le.mp hm).2
          have h2 := (abs_le.mp hA).2
          have : (y : ℝ) / M ≤ 1 / 2 := by linarith
          rw [div_le_iff₀ hMpos] at this
          have : ((2 * y.1 : ℕ) : ℝ) ≤ M := by push_cast; linarith
          exact Nat.cast_le.mp this
        simp only [cayleySignedAngle, hy_half, ite_true]
        have heq : Real.pi * ((y : ℝ) / M) - Real.arctan μ =
            Real.pi * ((y : ℝ) / M - Real.arctan μ / Real.pi) := by field_simp [Real.pi_ne_zero]
        rw [heq, abs_mul, abs_of_pos Real.pi_pos]
        calc Real.pi * |(y : ℝ) / M - Real.arctan μ / Real.pi|
            ≤ Real.pi * (1 / (M : ℝ)) := by gcongr
          _ = Real.pi / M := by ring
      · simp only [Int.cast_one] at hm
        have hy_gt : ¬ (2 * y.1 ≤ M) := by
          have h1 := (abs_le.mp hm).1
          have h2 := (abs_le.mp hA).1
          have : 1 / 2 < (y : ℝ) / M := by linarith
          rw [lt_div_iff₀ hMpos] at this
          intro hle
          have : ((2 * y.1 : ℕ) : ℝ) ≤ M := Nat.cast_le.mpr hle
          push_cast at this; linarith
        simp only [cayleySignedAngle, hy_gt, ite_false]
        have heq : Real.pi * ((y : ℝ) / M - 1) - Real.arctan μ =
            Real.pi * ((y : ℝ) / M - Real.arctan μ / Real.pi - 1) := by
          field_simp [Real.pi_ne_zero]; ring
        rw [heq, abs_mul, abs_of_pos Real.pi_pos]
        calc Real.pi * |(y : ℝ) / M - Real.arctan μ / Real.pi - 1|
            ≤ Real.pi * (1 / (M : ℝ)) := by gcongr
          _ = Real.pi / M := by ring
    have hang_small : |cayleySignedAngle M y| ≤ 1 / 10 := by
      have h1 := abs_sub_le (cayleySignedAngle M y) (Real.arctan μ) 0
      rw [sub_zero, sub_zero] at h1
      have hpiM : Real.pi / M ≤ 4 / 1000 := by
        rw [div_le_div_iff₀ hMpos (by positivity)]; nlinarith
      linarith
    have hlip := abs_tan_sub_le hang_small (by linarith : |Real.arctan μ| ≤ 1 / 10)
    rw [Real.tan_arctan] at hlip
    have herr : |cayleyEstimate M y - μ| ≤ 2 * Real.pi / M := by
      calc |cayleyEstimate M y - μ| ≤ 2 * |cayleySignedAngle M y - Real.arctan μ| := hlip
        _ ≤ 2 * (Real.pi / M) := by gcongr
        _ = 2 * Real.pi / M := by ring
    have hbounds := abs_le.mp herr
    exact ⟨by linarith, by linarith⟩
  have hideal_prob : (2 / 3 : ℝ) ≤ Cslib.Quantum.measureProb ΦIdeal acc := by
    have hkern := qpe_kernel_good_sum_ge_two_thirds hM2 hω_bounds.1 hω_bounds.2
    have hprob_eq : Cslib.Quantum.measureProb ΦIdeal acc =
        ∑ y : Fin M, if accY y then
          ‖((1 / (M : ℝ) : ℝ) : ℂ) *
            ∑ j : Fin M,
              Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                Complex.I)‖ ^ 2 else 0 := by
      rw [Cslib.Quantum.measureProb, Finset.sum_filter, Fintype.sum_prod_type]
      conv_lhs => arg 2; ext s; rw [Fintype.sum_prod_type]
      calc ∑ s : Ω × G, ∑ m : OracleMode, ∑ y : Fin M,
            (if accY y then ‖ΦIdeal.ofLp (s, m, y)‖ ^ 2 else 0)
          = ∑ y : Fin M, ∑ s : Ω × G, ∑ m : OracleMode,
            (if accY y then ‖ΦIdeal.ofLp (s, m, y)‖ ^ 2 else 0) := by
            conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = ∑ y : Fin M, if accY y then
              ‖((1 / (M : ℝ) : ℝ) : ℂ) *
                ∑ j : Fin M,
                  Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                    Complex.I)‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            by_cases hy : accY y
            · simp only [hy, ite_true]
              have hexp_lam : ∀ j : Fin M,
                  Complex.exp (-(((2 * Real.pi * (j : ℝ) * (y : ℝ) / (M : ℝ) : ℝ) : ℂ) *
                      Complex.I)) * lam ^ j.1 =
                    Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                      Complex.I) := fun j ↦ by
                have hlam : lam ^ j.1 =
                    Complex.exp (((2 * Real.pi * (j : ℝ) * ω : ℝ) : ℂ) * Complex.I) := by
                  rw [show lam = cayleyPhase μ from rfl, cayleyPhase_eq_exp, ← Complex.exp_nat_mul]
                  by_cases h : 0 ≤ μ
                  · simp only [ω, h, ite_true]; congr 1; push_cast
                    field_simp [Real.pi_ne_zero]
                  · simp only [ω, h, ite_false]
                    have h2pi : Complex.exp (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) =
                      1 := by
                      have : (((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I) =
                          (j : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; ring
                      rw [this, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
                    conv_lhs => rw [← mul_one (Complex.exp _), ← h2pi, ← Complex.exp_add]
                    congr 1; push_cast; field_simp [Real.pi_ne_zero]; ring
                rw [hlam, ← Complex.exp_add]; congr 1; push_cast; ring
              calc ∑ s : Ω × G, ∑ m : OracleMode, ‖ΦIdeal.ofLp (s, m, y)‖ ^ 2
                  = ∑ s : Ω × G, ‖(((1 / (M : ℝ) : ℝ) : ℂ) *
                      ∑ j : Fin M,
                        Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                          Complex.I)) * ψ.ofLp s‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun s _ ↦ ?_
                    rw [Finset.sum_eq_single OracleMode.id]
                    · rw [hideal_eval s OracleMode.id y]; simp only [ite_true]; simp_rw [hexp_lam]
                    · intro m _ hm; rw [hideal_eval s m y]; simp [hm]
                    · intro h; exact absurd (Finset.mem_univ _) h
                _ = ‖((1 / (M : ℝ) : ℝ) : ℂ) *
                      ∑ j : Fin M,
                        Complex.exp (((2 * Real.pi * (j : ℝ) * (ω - (y : ℝ) / M) : ℝ) : ℂ) *
                          Complex.I)‖ ^ 2 * ∑ s : Ω × G, ‖ψ.ofLp s‖ ^ 2 := by
                    symm
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun s _ ↦ by rw [← mul_pow, ← norm_mul]
                _ = _ := by rw [← EuclideanSpace.norm_sq_eq, hψ_norm, one_pow, mul_one]
            · simp [hy]
    rw [hprob_eq]
    refine hkern.trans (Finset.sum_le_sum fun y _ ↦ ?_)
    by_cases hg : |(y : ℝ) / M - ω| ≤ 1 / (M : ℝ) ∨ |(y : ℝ) / M - ω + 1| ≤ 1 / (M : ℝ) ∨
        |(y : ℝ) / M - ω - 1| ≤ 1 / (M : ℝ)
    · simp only [hg, hgood_imp_acc y hg, ite_true]; exact le_rfl
    · simp only [hg, ite_false]; split_ifs <;> positivity
  have hpert := Cslib.Quantum.abs_measureProb_sub_le_norm_sub
    ((cayleyQPECircuit init z M hM2).norm_run U) hΦIdeal_norm acc
  have hacc_real : (7 / 12 : ℝ) ≤
      Cslib.Quantum.measureProb ((cayleyQPECircuit init z M hM2).run U) acc := by
    have := (abs_le.mp (hpert.trans hnorm_diff)).1
    linarith
  have hmeas_eq : (((cayleyQPECircuit init z M hM2).outputDist U).toOuterMeasure
      {x | accY x.2.2}).toReal =
      Cslib.Quantum.measureProb ((cayleyQPECircuit init z M hM2).run U) acc := by
    rw [Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Cslib.Quantum.measureProb,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : accY x.2.2
    · simp only [Set.mem_ofPred_eq, hx, ite_true, QuantumOracleCircuit.outputDist_apply,
        ENNReal.toReal_ofReal (sq_nonneg _)]
    · simp [hx]
  have hcompl := Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl
    ((cayleyQPECircuit init z M hM2).outputDist U) {x | accY x.2.2}
  have hset : {x : (Ω × G) × OracleMode × Fin M | ¬ accY x.2.2} = ({x | accY x.2.2})ᶜ := rfl
  rw [show {x : (Ω × G) × OracleMode × Fin M |
      ¬ (μ - 2 * Real.pi / M ≤ cayleyEstimate M x.2.2 ∧
        cayleyEstimate M x.2.2 ≤ μ + 2 * Real.pi / M)} = {x | ¬ accY x.2.2} from rfl, hset]
  linarith


end Papers.arxiv_2608_00741
