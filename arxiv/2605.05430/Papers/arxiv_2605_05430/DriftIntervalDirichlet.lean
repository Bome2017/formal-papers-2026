module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Papers.arxiv_2605_05430.TelegraphRenewal

/-!
# Closed-Interval Dirichlet Problems for the Telegraph Process with Drift

Exact solutions and hydrodynamic limits for the exit-point distribution and mean exit time of the
one-dimensional telegraph process with drift (`c₀ ≠ c₁` or `λ₀ ≠ λ₁`) on a closed interval `[a, b]`
under standard Lean axioms.

## Main declarations

* `hasDerivAt_telegraphExitUpperProbUncond_drift`,
  `hasDerivAt_deriv_telegraphExitUpperProbUncond_drift`,
  `hasDerivAt_telegraphMeanExitTimeUncond_drift`,
  `hasDerivAt_deriv_telegraphMeanExitTimeUncond_drift`.
* `driftTelegraphMat`, `driftTelegraphMat_pow_succ`, `exp_smul_driftTelegraphMat`,
  `driftTelegraph_exitUpperProb_general_sol`, `driftTelegraph_meanExitTime_general_sol`.
* `telegraphExitUpperProb_drift_zero`, `telegraphExitUpperProb_drift_one`,
  `telegraphExitUpperProbUncond_drift`.
* `telegraphMeanExitTime_drift_zero`, `telegraphMeanExitTime_drift_one`,
  `telegraphMeanExitTimeUncond_drift`.
* `tendsto_telegraphExitUpperProb_drift_zero_hydrodynamic`,
  `tendsto_telegraphExitUpperProb_drift_one_hydrodynamic`,
  `tendsto_telegraphExitUpperProbUncond_drift_hydrodynamic`,
  `tendsto_telegraphMeanExitTimeUncond_drift_hydrodynamic`,
  `tendsto_drift_ode_coeff_hydrodynamic`, `tendsto_drift_poisson_rhs_hydrodynamic`,
  `brownianDriftExitUpperProb`, `hasDerivAt_deriv_brownianDriftExitUpperProb`,
  `brownianDriftExitUpperProb_not_helmholtz`.

## Source correspondence

Formalizes Section 3 of `arXiv:2605.05430`:
* `\label{uode_drift}`, `\label{hodedrift}`: second-order constant-coefficient ODEs with drift for
  the unconditional upper-exit probability `u` and mean exit time `h`.
* `\label{ujgeneralsol_drift}`, `\label{recgene}`, `\label{generalsol01_drift}`, `\label{targa}`:
  generator matrix `driftTelegraphMat`, power recurrence
  `A ^ (k + 1) = (λ₀ / c₀ - λ₁ / c₁) ^ k • A`, closed-form matrix exponential, and
  variation-of-constants general solutions.
* `\label{thm:driftu}`, `\label{u_0sol_drift}`, `\label{u_1sol_drift}`, `\label{u_totsol_drift}`:
  `telegraphExitUpperProb_drift_zero`, `telegraphExitUpperProb_drift_one`,
  `telegraphExitUpperProbUncond_drift`.
* `\label{thm:put4}`, `\label{got1drift}`, `\label{got2drift}`, `\label{got3drift}`:
  `telegraphMeanExitTime_drift_zero`, `telegraphMeanExitTime_drift_one`,
  `telegraphMeanExitTimeUncond_drift`.
* Hydrodynamic limits (`c₀, c₁, λ₀, λ₁ → +∞`, `λ₀ / c₀^2 → 1`, `λ₁ / c₁^2 → 1`,
  `(1 / 2) * (λ₁ / c₁ - λ₀ / c₀) → μ ≠ 0`) recovering Brownian motion with drift `μ`, including
  ODE coefficients (`tendsto_drift_ode_coeff_hydrodynamic`,
  `tendsto_drift_poisson_rhs_hydrodynamic`).

-/

public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped Matrix

/-! ### 1. Second-Order ODEs with Drift for Unconditional Exit Probability and Mean Exit Time -/

section DriftUncondSecondOrderODEs

/-- Interior first derivative of the unconditional upper-exit probability `u` for the telegraph
process with drift on `(a, b)`:
`u'(x) = (1 / 2) * (lam₀ / c₀ + lam₁ / c₁) * (u₀ x - u₁ x)`. -/
theorem hasDerivAt_telegraphExitUpperProbUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁)
      ((1 / 2) * (lam₀ / c₀ + lam₁ / c₁) *
        (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x -
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x)) x := by
  have hd₀ := hasDerivAt_telegraphExitUpperProb_zero hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hd₁ := hasDerivAt_telegraphExitUpperProb_one hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hfun : telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁ =
      fun y ↦ (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 y +
        telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 y) / 2 :=
    funext fun y ↦ telegraphExitUpperProbUncond_def a b c₀ c₁ lam₀ lam₁ y
  rw [hfun]
  refine ((hd₀.add hd₁).div_const 2).congr_deriv ?_
  ring

/-- Second-order ODE (`\label{uode_drift}`) for the unconditional upper-exit probability `u` on
`(a, b)`: `u''(x) = (lam₀ / c₀ - lam₁ / c₁) * u'(x)`. -/
theorem hasDerivAt_deriv_telegraphExitUpperProbUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (deriv (telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁))
      ((lam₀ / c₀ - lam₁ / c₁) *
        deriv (telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁) x) x := by
  have hev : deriv (telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁) =ᶠ[𝓝 x]
      fun y ↦ (1 / 2) * (lam₀ / c₀ + lam₁ / c₁) *
        (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 y -
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 y) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_telegraphExitUpperProbUncond_drift hab hc₀ hc₁ hlam₀ hlam₁ hy).deriv
  have hd₀ := hasDerivAt_telegraphExitUpperProb_zero hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hd₁ := hasDerivAt_telegraphExitUpperProb_one hab hc₀ hc₁ hlam₀ hlam₁ hx
  refine (((hd₀.sub hd₁).const_mul ((1 / 2) * (lam₀ / c₀ + lam₁ / c₁))).congr_of_eventuallyEq
    hev).congr_deriv ?_
  rw [(hasDerivAt_telegraphExitUpperProbUncond_drift hab hc₀ hc₁ hlam₀ hlam₁ hx).deriv]
  ring

/-- Interior first derivative of the unconditional mean exit time `h` for the telegraph process
with drift on `(a, b)`:
`h'(x) = (1 / 2) * (lam₀ / c₀ + lam₁ / c₁) * (h₀ x - h₁ x) + (1 / 2) * (1 / c₁ - 1 / c₀)`. -/
theorem hasDerivAt_telegraphMeanExitTimeUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁)
      ((1 / 2) * (lam₀ / c₀ + lam₁ / c₁) *
        (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x -
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x) +
        (1 / 2) * (1 / c₁ - 1 / c₀)) x := by
  have hd₀ := hasDerivAt_telegraphMeanExitTime_zero hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hd₁ := hasDerivAt_telegraphMeanExitTime_one hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hfun : telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁ =
      fun y ↦ (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 y +
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 y) / 2 :=
    funext fun y ↦ telegraphMeanExitTimeUncond_def a b c₀ c₁ lam₀ lam₁ y
  rw [hfun]
  refine ((hd₀.add hd₁).div_const 2).congr_deriv ?_
  ring

/-- Second-order ODE (`\label{hodedrift}`) for the unconditional mean exit time `h` on `(a, b)`:
`h''(x) = (lam₀ / c₀ - lam₁ / c₁) * h'(x) - (lam₀ + lam₁) / (c₀ * c₁)`. -/
theorem hasDerivAt_deriv_telegraphMeanExitTimeUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (deriv (telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁))
      ((lam₀ / c₀ - lam₁ / c₁) *
        deriv (telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁) x -
        (lam₀ + lam₁) / (c₀ * c₁)) x := by
  have hev : deriv (telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁) =ᶠ[𝓝 x]
      fun y ↦ (1 / 2) * (lam₀ / c₀ + lam₁ / c₁) *
        (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 y -
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 y) +
        (1 / 2) * (1 / c₁ - 1 / c₀) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (hasDerivAt_telegraphMeanExitTimeUncond_drift hab hc₀ hc₁ hlam₀ hlam₁ hy).deriv
  have hd₀ := hasDerivAt_telegraphMeanExitTime_zero hab hc₀ hc₁ hlam₀ hlam₁ hx
  have hd₁ := hasDerivAt_telegraphMeanExitTime_one hab hc₀ hc₁ hlam₀ hlam₁ hx
  refine ((((hd₀.sub hd₁).const_mul ((1 / 2) * (lam₀ / c₀ + lam₁ / c₁))).add_const
    ((1 / 2) * (1 / c₁ - 1 / c₀))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hasDerivAt_telegraphMeanExitTimeUncond_drift hab hc₀ hc₁ hlam₀ hlam₁ hx).deriv]
  field_simp [hc₀.ne', hc₁.ne']
  ring

end DriftUncondSecondOrderODEs

/-! ### 2. Generator Matrix, Power Recurrence, Matrix Exponential, and General Solutions -/

section DriftGeneratorAndMatrixExp

/-- The `2 × 2` coefficient matrix `A` for the 1D telegraph first-order ODE system with drift:
`A = [[lam₀ / c₀, -(lam₀ / c₀)], [lam₁ / c₁, -(lam₁ / c₁)]]`. -/
@[expose] def driftTelegraphMat (c₀ c₁ lam₀ lam₁ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    let r := if i = 0 then lam₀ / c₀ else lam₁ / c₁
    if j = 0 then r else -r

theorem driftTelegraphMat_def (c₀ c₁ lam₀ lam₁ : ℝ) :
    driftTelegraphMat c₀ c₁ lam₀ lam₁ =
      Matrix.of fun i j ↦
        let r := if i = 0 then lam₀ / c₀ else lam₁ / c₁
        if j = 0 then r else -r := rfl

@[simp, grind =]
theorem driftTelegraphMat_apply (c₀ c₁ lam₀ lam₁ : ℝ) (i j : Fin 2) :
    driftTelegraphMat c₀ c₁ lam₀ lam₁ i j =
      let r := if i = 0 then lam₀ / c₀ else lam₁ / c₁
      if j = 0 then r else -r := rfl

private lemma driftTelegraphMat_sq (c₀ c₁ lam₀ lam₁ : ℝ) :
    driftTelegraphMat c₀ c₁ lam₀ lam₁ ^ 2 =
      (lam₀ / c₀ - lam₁ / c₁) • driftTelegraphMat c₀ c₁ lam₀ lam₁ := by
  rw [sq]
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

/-- Power recurrence for the drift telegraph generator matrix:
`A ^ (k + 1) = (lam₀ / c₀ - lam₁ / c₁) ^ k • A` for all `k : ℕ`. -/
theorem driftTelegraphMat_pow_succ (c₀ c₁ lam₀ lam₁ : ℝ) (k : ℕ) :
    driftTelegraphMat c₀ c₁ lam₀ lam₁ ^ (k + 1) =
      (lam₀ / c₀ - lam₁ / c₁) ^ k • driftTelegraphMat c₀ c₁ lam₀ lam₁ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← sq, driftTelegraphMat_sq, smul_smul, pow_succ',
      mul_comm ((lam₀ / c₀ - lam₁ / c₁) ^ k)]

private lemma tsum_pow_succ_mul_div_factorial (α x : ℝ) (hα : α ≠ 0) :
    (∑' k : ℕ, x ^ (k + 1) * α ^ k / ((k + 1).factorial : ℝ)) =
      α⁻¹ * (Real.exp (α * x) - 1) := by
  have hexp := Real.exp_eq_exp_ℝ
  have htsum : Real.exp (α * x) = ∑' n : ℕ, (α * x) ^ n / (n.factorial : ℝ) := by
    rw [hexp, NormedSpace.exp_eq_tsum ℝ]
    dsimp only
    simp [smul_eq_mul, mul_comm, div_eq_mul_inv]
  rw [htsum, (Real.summable_pow_div_factorial (α * x)).tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, add_sub_cancel_left]
  rw [← tsum_mul_left]
  congr 1
  ext k
  rw [mul_pow, pow_succ']
  field_simp [hα]
  ring

/-- Closed-form matrix exponential (`\label{recgene}`) for the drift telegraph generator:
`exp (x • A) = 1 + ((c₀ * c₁) / (lam₀ * c₁ - lam₁ * c₀)) *
(exp ((lam₀ / c₀ - lam₁ / c₁) * x) - 1) • A`. -/
theorem exp_smul_driftTelegraphMat {c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (x : ℝ) :
    NormedSpace.exp (x • driftTelegraphMat c₀ c₁ lam₀ lam₁) =
      1 + (((c₀ * c₁) / (lam₀ * c₁ - lam₁ * c₀)) *
        (Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x) - 1)) •
          driftTelegraphMat c₀ c₁ lam₀ lam₁ := by
  set A := driftTelegraphMat c₀ c₁ lam₀ lam₁
  set α := lam₀ / c₀ - lam₁ / c₁
  have hα : α ≠ 0 := by
    dsimp only [α]
    intro h
    apply hdrift
    have h1 : lam₀ / c₀ = lam₁ / c₁ := sub_eq_zero.mp h
    rw [div_eq_div_iff hc₀ hc₁] at h1
    exact h1
  let f : ℝ →L[ℝ] Matrix (Fin 2) (Fin 2) ℝ := (ContinuousLinearMap.id ℝ ℝ).smulRight A
  have hs_real : Summable fun k : ℕ ↦ x ^ (k + 1) * α ^ k / ((k + 1).factorial : ℝ) := by
    have h1 : Summable fun k : ℕ ↦ α⁻¹ * ((α * x) ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
      ((Real.summable_pow_div_factorial (α * x)).comp_injective (add_left_injective 1)).mul_left α⁻¹
    refine h1.congr fun k ↦ ?_
    rw [mul_pow, pow_succ']
    field_simp [hα]
  have hterm : ∀ k : ℕ, (((k + 1).factorial : ℝ)⁻¹) • (x • A) ^ (k + 1) =
      (x ^ (k + 1) * α ^ k / ((k + 1).factorial : ℝ)) • A := fun k ↦ by
    rw [smul_pow, driftTelegraphMat_pow_succ, smul_smul, smul_smul]
    congr 1
    dsimp only [α]
    ring
  have hs_mat_succ : Summable fun k : ℕ ↦ (((k + 1).factorial : ℝ)⁻¹) • (x • A) ^ (k + 1) :=
    (f.summable hs_real).congr fun k ↦ (hterm k).symm
  have hsumm : Summable fun n : ℕ ↦ ((n.factorial : ℝ)⁻¹) • (x • A) ^ n :=
    (summable_nat_add_iff 1).mp hs_mat_succ
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [hsumm.tsum_eq_zero_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
  congr 1
  rw [funext hterm]
  have hf_tsum := f.map_tsum hs_real
  dsimp only [f, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply] at hf_tsum
  rw [← hf_tsum, tsum_pow_succ_mul_div_factorial α x hα]
  congr 1
  dsimp only [α]
  field_simp [hc₀, hc₁, hα]

/-- Matrix-exponential general solution (`\label{generalsol01_drift}`) to the homogeneous drift
telegraph ODE system: `exp (x • A) *ᵥ ![κ₀, κ₁]`. -/
theorem driftTelegraph_exitUpperProb_general_sol {c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (κ₀ κ₁ x : ℝ) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    (NormedSpace.exp (x • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec ![κ₀, κ₁] 0 =
      (lam₀ * c₁ * (κ₀ - κ₁) * Real.exp (α * x) + κ₁ * lam₀ * c₁ - κ₀ * lam₁ * c₀) / Δ ∧
    (NormedSpace.exp (x • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec ![κ₀, κ₁] 1 =
      (lam₁ * c₀ * (κ₀ - κ₁) * Real.exp (α * x) + κ₁ * lam₀ * c₁ - κ₀ * lam₁ * c₀) / Δ := by
  dsimp only
  rw [exp_smul_driftTelegraphMat hc₀ hc₁ hdrift x]
  set E := Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x)
  have hΔ : lam₀ * c₁ - lam₁ * c₀ ≠ 0 := sub_ne_zero.mpr hdrift
  have hΔ' : c₁ * lam₀ - c₀ * lam₁ ≠ 0 := by
    intro h
    apply hΔ
    linarith
  constructor <;>
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [hc₀, hc₁, hΔ, hΔ']
    ring

/-- Variation-of-constants general solution (`\label{targa}`) to the nonhomogeneous drift mean
exit time ODE system:
`exp ((x - a) • A) *ᵥ ![κ₀, κ₁] + ∫ y in a..x, exp ((x - y) • A) *ᵥ ![-1 / c₀, 1 / c₁]`. -/
theorem driftTelegraph_meanExitTime_general_sol {c₀ c₁ lam₀ lam₁ : ℝ}
    (hc₀ : c₀ ≠ 0) (hc₁ : c₁ ≠ 0) (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (a κ₀ κ₁ x : ℝ) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    let v : Fin 2 → ℝ :=
      (NormedSpace.exp ((x - a) • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec ![κ₀, κ₁] +
        ∫ y in a..x, (NormedSpace.exp ((x - y) • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec
          ![-1 / c₀, 1 / c₁]
    v 0 = κ₀ + ((lam₀ + lam₁) / Δ) * (x - a) +
      lam₀ * c₁ * ((κ₀ - κ₁) / Δ - (c₀ + c₁) / Δ ^ 2) * (Real.exp (α * (x - a)) - 1) ∧
    v 1 = κ₁ + ((lam₀ + lam₁) / Δ) * (x - a) +
      lam₁ * c₀ * ((κ₀ - κ₁) / Δ - (c₀ + c₁) / Δ ^ 2) * (Real.exp (α * (x - a)) - 1) := by
  dsimp only
  set α := lam₀ / c₀ - lam₁ / c₁
  set Δ := lam₀ * c₁ - lam₁ * c₀
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hdrift
  have hΔ' : c₁ * lam₀ - c₀ * lam₁ ≠ 0 := by
    intro h
    apply hΔ
    dsimp only [Δ]
    linarith
  have hα : α ≠ 0 := by
    dsimp only [α]
    intro h
    apply hΔ
    have h1 : lam₀ / c₀ = lam₁ / c₁ := sub_eq_zero.mp h
    rw [div_eq_div_iff hc₀ hc₁] at h1
    dsimp only [Δ]
    linarith
  have hhom := driftTelegraph_exitUpperProb_general_sol hc₀ hc₁ hdrift κ₀ κ₁ (x - a)
  dsimp only at hhom
  have hint_ev :
      (fun y : ℝ ↦ (NormedSpace.exp ((x - y) • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec
        ![-1 / c₀, 1 / c₁]) =
      fun y : ℝ ↦
        ![-(1 / c₀) - (c₀ + c₁) * (lam₀ / c₀) / Δ * (Real.exp (α * (x - y)) - 1),
          1 / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ * (Real.exp (α * (x - y)) - 1)] := by
    ext y i
    rw [exp_smul_driftTelegraphMat hc₀ hc₁ hdrift (x - y)]
    set E := Real.exp ((lam₀ / c₀ - lam₁ / c₁) * (x - y))
    fin_cases i <;>
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Δ]
      field_simp [hc₀, hc₁, hΔ, hΔ']
      ring
  have hcont : Continuous
      (fun y : ℝ ↦
        ![-(1 / c₀) - (c₀ + c₁) * (lam₀ / c₀) / Δ * (Real.exp (α * (x - y)) - 1),
          1 / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ * (Real.exp (α * (x - y)) - 1)]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i <;> fun_prop
  have hexp_int : ∀ y : ℝ,
      HasDerivAt (fun t : ℝ ↦ -(Real.exp (α * (x - t)) / α) - t)
        (Real.exp (α * (x - y)) - 1) y := by
    intro y
    have hlin : HasDerivAt (fun t : ℝ ↦ α * (x - t)) (-α) y := by
      refine (((hasDerivAt_const y x).sub (hasDerivAt_id y)).const_mul α).congr_deriv ?_
      ring
    have hexp : HasDerivAt (fun t : ℝ ↦ -(Real.exp (α * (x - t)) / α))
        (Real.exp (α * (x - y))) y := by
      refine (((hlin.exp).div_const α).neg).congr_deriv ?_
      field_simp [hα]
    exact hexp.sub (hasDerivAt_id y)
  have hint_val :
      (∫ y in a..x, (NormedSpace.exp ((x - y) • driftTelegraphMat c₀ c₁ lam₀ lam₁)).mulVec
        ![-1 / c₀, 1 / c₁]) =
      ![-(x - a) / c₀ - (c₀ + c₁) * (lam₀ / c₀) / Δ *
          ((Real.exp (α * (x - a)) - 1) / α - (x - a)),
        (x - a) / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ *
          ((Real.exp (α * (x - a)) - 1) / α - (x - a))] := by
    rw [hint_ev]
    ext i
    have hproj :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) a x)
    dsimp only [ContinuousLinearMap.proj_apply] at hproj
    rw [← hproj]
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      have hd : ∀ y ∈ Set.uIcc a x, HasDerivAt
          (fun t : ℝ ↦ -(t / c₀) - (c₀ + c₁) * (lam₀ / c₀) / Δ *
            (-(Real.exp (α * (x - t)) / α) - t))
          (-(1 / c₀) - (c₀ + c₁) * (lam₀ / c₀) / Δ * (Real.exp (α * (x - y)) - 1)) y :=
        fun y _ ↦ by
          refine ((((hasDerivAt_id y).div_const c₀).neg).sub
            ((hexp_int y).const_mul ((c₀ + c₁) * (lam₀ / c₀) / Δ))).congr_deriv ?_
          ring
      have hc0 : Continuous
          (fun y : ℝ ↦ -(1 / c₀) - (c₀ + c₁) * (lam₀ / c₀) / Δ * (Real.exp (α * (x - y)) - 1)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc0.intervalIntegrable a x)]
      set E := Real.exp (α * (x - a))
      simp only [sub_self, mul_zero, Real.exp_zero]
      field_simp [hc₀, hΔ, hα]
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hd : ∀ y ∈ Set.uIcc a x, HasDerivAt
          (fun t : ℝ ↦ t / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ *
            (-(Real.exp (α * (x - t)) / α) - t))
          (1 / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ * (Real.exp (α * (x - y)) - 1)) y :=
        fun y _ ↦ by
          refine (((hasDerivAt_id y).div_const c₁).sub
            ((hexp_int y).const_mul ((c₀ + c₁) * (lam₁ / c₁) / Δ))).congr_deriv ?_
          ring
      have hc1 : Continuous
          (fun y : ℝ ↦ 1 / c₁ - (c₀ + c₁) * (lam₁ / c₁) / Δ * (Real.exp (α * (x - y)) - 1)) := by
        fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1.intervalIntegrable a x)]
      set E := Real.exp (α * (x - a))
      simp only [sub_self, mul_zero, Real.exp_zero]
      field_simp [hc₁, hΔ, hα]
      ring
  rw [hint_val]
  have hhom0 := hhom.1
  have hhom1 := hhom.2
  set E := Real.exp (α * (x - a))
  constructor
  · simp only [Pi.add_apply, hhom0, Matrix.cons_val_zero]
    dsimp only [α, Δ] at hΔ hα ⊢
    field_simp [hc₀, hc₁, hΔ, hΔ', hα]
    ring
  · simp only [Pi.add_apply, hhom1, Matrix.cons_val_one, Matrix.cons_val_zero]
    dsimp only [α, Δ] at hΔ hα ⊢
    field_simp [hc₀, hc₁, hΔ, hΔ', hα]
    ring

end DriftGeneratorAndMatrixExp

/-! ### 3. Exact Closed-Form Solutions with Drift (Theorems 3 and 4) -/

section DriftDirichletSolutions

private lemma eq_of_continuousOn_Icc_of_hasDerivAt_zero_drift {g : ℝ → ℝ} {a b : ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt g 0 x)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) : g x = g y := by
  wlog hxy : x ≤ y generalizing x y
  · exact (this hy hx (le_of_not_ge hxy)).symm
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope g (fun _ ↦ (0 : ℝ)) hlt
      (hg.mono (Set.Icc_subset_Icc hx.1 hy.2))
      (fun w hw ↦ hd w ⟨lt_of_le_of_lt hx.1 hw.1, lt_of_lt_of_le hw.2 hy.2⟩)
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_ne_zero.mpr hlt.ne') |>
      sub_eq_zero.mp |>.symm

private lemma drift_denom_ne_zero {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) :
    lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b) -
      lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a) ≠ 0 := by
  set α := lam₀ / c₀ - lam₁ / c₁
  have hα : α ≠ 0 := by
    dsimp only [α]
    intro h
    apply hdrift
    have h1 : lam₀ / c₀ = lam₁ / c₁ := sub_eq_zero.mp h
    rw [div_eq_div_iff hc₀.ne' hc₁.ne'] at h1
    exact h1
  have hL : 0 < b - a := sub_pos.mpr hab
  have hfac :
      lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a) =
        c₀ * c₁ * Real.exp (α * a) * ((lam₀ / c₀) * Real.exp (α * (b - a)) - lam₁ / c₁) := by
    have hexp : Real.exp (α * b) = Real.exp (α * a) * Real.exp (α * (b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    rw [hexp]
    field_simp [hc₀.ne', hc₁.ne']
  rw [hfac]
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hc₀.ne' hc₁.ne') (Real.exp_ne_zero _)) ?_
  rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
  · have hlt_rate : lam₀ / c₀ < lam₁ / c₁ := sub_neg.mp hα_neg
    have hexp_lt : Real.exp (α * (b - a)) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα_neg hL)
    have hmul_lt : (lam₀ / c₀) * Real.exp (α * (b - a)) < lam₀ / c₀ :=
      mul_lt_of_lt_one_right (div_pos hlam₀ hc₀) hexp_lt
    linarith
  · have hgt_rate : lam₁ / c₁ < lam₀ / c₀ := sub_pos.mp hα_pos
    have hexp_gt : 1 < Real.exp (α * (b - a)) :=
      Real.one_lt_exp_iff.mpr (mul_pos hα_pos hL)
    have hmul_gt : lam₀ / c₀ < (lam₀ / c₀) * Real.exp (α * (b - a)) :=
      lt_mul_of_one_lt_right (div_pos hlam₀ hc₀) hexp_gt
    linarith

private lemma eq_zero_of_drift_hom_bvp {a b k₀ k₁ : ℝ} (hab : a < b) (hk₀ : 0 < k₀) (hk₁ : 0 < k₁)
    (hk : k₀ ≠ k₁) {e₀ e₁ : ℝ → ℝ}
    (hc₀ : ContinuousOn e₀ (Set.Icc a b)) (hc₁ : ContinuousOn e₁ (Set.Icc a b))
    (hd₀ : ∀ x ∈ Set.Ioo a b, HasDerivAt e₀ (k₀ * (e₀ x - e₁ x)) x)
    (hd₁ : ∀ x ∈ Set.Ioo a b, HasDerivAt e₁ (k₁ * (e₀ x - e₁ x)) x)
    (hb₀ : e₀ b = 0) (ha₁ : e₁ a = 0) :
    ∀ x ∈ Set.Icc a b, e₀ x = 0 ∧ e₁ x = 0 := by
  set α := k₀ - k₁
  have hα : α ≠ 0 := sub_ne_zero.mpr hk
  have hd_diff : ∀ x ∈ Set.Ioo a b,
      HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t) * (e₀ t - e₁ t)) 0 x := by
    intro x hx
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-α * t)) (-α * Real.exp (-α * x)) x := by
      refine (((hasDerivAt_id x).const_mul (-α)).exp).congr_deriv ?_
      simp
      ring
    refine (hexp.mul ((hd₀ x hx).sub (hd₁ x hx))).congr_deriv ?_
    simp only [Pi.sub_apply]
    dsimp only [α]
    ring
  set C : ℝ := e₀ a
  have hdiff_eq : ∀ x ∈ Set.Icc a b, e₀ x - e₁ x = C * Real.exp (α * (x - a)) := by
    intro x hx
    have hconst := eq_of_continuousOn_Icc_of_hasDerivAt_zero_drift
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-α * t)).continuousOn.mul (hc₀.sub hc₁))
      hd_diff hx ⟨le_rfl, hab.le⟩
    simp only [Pi.mul_apply, Pi.sub_apply] at hconst
    rw [ha₁, sub_zero] at hconst
    have hmul := congrArg (fun z : ℝ ↦ Real.exp (α * x) * z) hconst
    have h1 : Real.exp (α * x) * (Real.exp (-α * x) * (e₀ x - e₁ x)) = e₀ x - e₁ x := by
      rw [← mul_assoc, ← Real.exp_add]
      have : α * x + -α * x = 0 := by ring
      rw [this, Real.exp_zero, one_mul]
    have h2 : Real.exp (α * x) * (Real.exp (-α * a) * C) = C * Real.exp (α * (x - a)) := by
      rw [mul_comm (Real.exp (-α * a)) C, ← mul_assoc, mul_comm (Real.exp (α * x)) C,
        mul_assoc, ← Real.exp_add]
      congr 2
      ring
    linarith
  have he₁_eq : ∀ x ∈ Set.Icc a b,
      e₁ x = (k₁ * C / α) * (Real.exp (α * (x - a)) - 1) := by
    intro x hx
    have hconst := eq_of_continuousOn_Icc_of_hasDerivAt_zero_drift
      (hc₁.sub (by fun_prop : Continuous fun t : ℝ ↦
        (k₁ * C / α) * (Real.exp (α * (t - a)) - 1)).continuousOn)
      (fun z hz ↦ by
        have hlin : HasDerivAt (fun t : ℝ ↦ (k₁ * C / α) * (Real.exp (α * (t - a)) - 1))
            (k₁ * C * Real.exp (α * (z - a))) z := by
          have harg : HasDerivAt (fun t : ℝ ↦ α * (t - a)) α z := by
            simpa using ((hasDerivAt_id z).sub_const a).const_mul α
          refine (((harg.exp.sub_const 1).const_mul (k₁ * C / α))).congr_deriv ?_
          field_simp [hα]
        refine ((hd₁ z hz).sub hlin).congr_deriv ?_
        rw [hdiff_eq z (Set.Ioo_subset_Icc_self hz)]
        ring)
      hx ⟨le_rfl, hab.le⟩
    simp only [Pi.sub_apply, ha₁, sub_self, mul_zero, Real.exp_zero] at hconst
    linarith
  have he₀_eq : ∀ x ∈ Set.Icc a b,
      e₀ x = C * (k₀ * Real.exp (α * (x - a)) - k₁) / α := by
    intro x hx
    have hd := hdiff_eq x hx
    have he1 := he₁_eq x hx
    have hsub : e₀ x = (e₀ x - e₁ x) + e₁ x := by ring
    rw [hsub, hd, he1]
    field_simp [hα]
    dsimp only [α]
    ring
  have hC_zero : C = 0 := by
    have hb0 := he₀_eq b ⟨hab.le, le_rfl⟩
    rw [hb₀] at hb0
    have hnum : C * (k₀ * Real.exp (α * (b - a)) - k₁) = 0 :=
      (div_eq_zero_iff.mp hb0.symm).resolve_right hα
    have hfac_ne : k₀ * Real.exp (α * (b - a)) - k₁ ≠ 0 := by
      have hL : 0 < b - a := sub_pos.mpr hab
      rcases lt_or_gt_of_ne hα with hα_neg | hα_pos
      · have hlt : k₀ < k₁ := sub_neg.mp hα_neg
        have hexp : Real.exp (α * (b - a)) < 1 :=
          Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos hα_neg hL)
        have hmul : k₀ * Real.exp (α * (b - a)) < k₀ := mul_lt_of_lt_one_right hk₀ hexp
        linarith
      · have hgt : k₁ < k₀ := sub_pos.mp hα_pos
        have hexp : 1 < Real.exp (α * (b - a)) :=
          Real.one_lt_exp_iff.mpr (mul_pos hα_pos hL)
        have hmul : k₀ < k₀ * Real.exp (α * (b - a)) := lt_mul_of_one_lt_right hk₀ hexp
        linarith
    exact (mul_eq_zero.mp hnum).resolve_right hfac_ne
  intro x hx
  exact ⟨by simp [he₀_eq x hx, hC_zero], by simp [he₁_eq x hx, hC_zero]⟩

private lemma telegraphExitUpperProb_drift_pair {a b c₀ c₁ lam₀ lam₁ : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x =
      (lam₀ * c₁ * Real.exp (α * x) - lam₁ * c₀ * Real.exp (α * a)) / D ∧
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x =
      (lam₁ * c₀ * Real.exp (α * x) - lam₁ * c₀ * Real.exp (α * a)) / D := by
  dsimp only
  set α := lam₀ / c₀ - lam₁ / c₁
  set D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
  have hD : D ≠ 0 := drift_denom_ne_zero hab hc₀ hc₁ hlam₀ hdrift
  have hα_ne : lam₀ / c₀ ≠ lam₁ / c₁ := by
    intro h
    apply hdrift
    rw [div_eq_div_iff hc₀.ne' hc₁.ne'] at h
    exact h
  let g₀ : ℝ → ℝ := fun t ↦ (lam₀ * c₁ * Real.exp (α * t) - lam₁ * c₀ * Real.exp (α * a)) / D
  let g₁ : ℝ → ℝ := fun t ↦ (lam₁ * c₀ * Real.exp (α * t) - lam₁ * c₀ * Real.exp (α * a)) / D
  have hg_diff : ∀ t : ℝ,
      g₀ t - g₁ t = (lam₀ * c₁ - lam₁ * c₀) * Real.exp (α * t) / D := fun t ↦ by
    dsimp only [g₀, g₁]
    ring
  have hd_g₀ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₀ ((lam₀ / c₀) * (g₀ t - g₁ t)) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h1 : HasDerivAt g₀ ((lam₀ * c₁ * (α * Real.exp (α * t))) / D) t := by
      refine (((harg.exp.const_mul (lam₀ * c₁)).sub_const
        (lam₁ * c₀ * Real.exp (α * a))).div_const D).congr_deriv ?_
      ring
    refine h1.congr_deriv ?_
    rw [hg_diff]
    dsimp only [α]
    field_simp [hc₀.ne', hc₁.ne', hD]
  have hd_g₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₁ ((lam₁ / c₁) * (g₀ t - g₁ t)) t := by
    intro t _
    have harg : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have h1 : HasDerivAt g₁ ((lam₁ * c₀ * (α * Real.exp (α * t))) / D) t := by
      refine (((harg.exp.const_mul (lam₁ * c₀)).sub_const
        (lam₁ * c₀ * Real.exp (α * a))).div_const D).congr_deriv ?_
      ring
    refine h1.congr_deriv ?_
    rw [hg_diff]
    dsimp only [α]
    field_simp [hc₀.ne', hc₁.ne', hD]
  have huniq := eq_zero_of_drift_hom_bvp hab (div_pos hlam₀ hc₀) (div_pos hlam₁ hc₁) hα_ne
    ((continuousOn_telegraphExitUpperProb hab hc₀ hc₁ hlam₀ hlam₁ 0).sub
      (by fun_prop : Continuous g₀).continuousOn)
    ((continuousOn_telegraphExitUpperProb hab hc₀ hc₁ hlam₀ hlam₁ 1).sub
      (by fun_prop : Continuous g₁).continuousOn)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphExitUpperProb_zero hab hc₀ hc₁ hlam₀ hlam₁ ht).sub
        (hd_g₀ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphExitUpperProb_one hab hc₀ hc₁ hlam₀ hlam₁ ht).sub
        (hd_g₁ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (by
      simp only [Pi.sub_apply, telegraphExitUpperProb_zero_right hab.le hc₀ hc₁ hlam₀ hlam₁, g₀]
      rw [div_self hD, sub_self])
    (by
      simp only [Pi.sub_apply, telegraphExitUpperProb_one_left hab hc₀ hc₁ hlam₀ hlam₁, g₁,
        sub_self, zero_div])
    x hx
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

/-- **Theorem 3 (`\label{u_0sol_drift}`)**: upper-endpoint exit probability from `[a, b]` for the
telegraph process with drift starting at `x ∈ [a, b]` in direction `d₀` (rightwards). -/
theorem telegraphExitUpperProb_drift_zero {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x =
      (lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x) -
        lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)) /
      (lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b) -
        lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)) :=
  (telegraphExitUpperProb_drift_pair hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx).1

/-- **Theorem 3 (`\label{u_1sol_drift}`)**: upper-endpoint exit probability from `[a, b]` for the
telegraph process with drift starting at `x ∈ [a, b]` in direction `d₁` (leftwards). -/
theorem telegraphExitUpperProb_drift_one {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x =
      (lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x) -
        lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)) /
      (lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b) -
        lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)) :=
  (telegraphExitUpperProb_drift_pair hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx).2

/-- **Theorem 3 (`\label{u_totsol_drift}`)**: unconditional upper-endpoint exit probability from
`[a, b]` for the telegraph process with drift starting at `x ∈ [a, b]`. -/
theorem telegraphExitUpperProbUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProbUncond a b c₀ c₁ lam₀ lam₁ x =
      (1 / 2) *
        (((lam₁ * c₀ + lam₀ * c₁) * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x) -
          2 * lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)) /
        (lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b) -
          lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a))) := by
  rw [telegraphExitUpperProbUncond_def,
    telegraphExitUpperProb_drift_zero hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx,
    telegraphExitUpperProb_drift_one hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx]
  ring

private lemma telegraphMeanExitTime_drift_pair {a b c₀ c₁ lam₀ lam₁ : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    let D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x =
      ((lam₀ + lam₁) / Δ) * (x - a) -
        ((lam₀ + lam₁) * (b - a) / Δ) *
          ((lam₀ * c₁ * Real.exp (α * x) - lam₁ * c₀ * Real.exp (α * a)) / D) +
        (lam₀ * c₁ * (c₀ + c₁) / Δ) * ((Real.exp (α * b) - Real.exp (α * x)) / D) ∧
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x =
      ((lam₀ + lam₁) / Δ) * (x - a) -
        (lam₁ * c₀ * (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) / Δ) *
          ((Real.exp (α * x) - Real.exp (α * a)) / D) := by
  dsimp only
  set α := lam₀ / c₀ - lam₁ / c₁
  set Δ := lam₀ * c₁ - lam₁ * c₀
  set D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
  have hΔ : Δ ≠ 0 := sub_ne_zero.mpr hdrift
  have hD : D ≠ 0 := drift_denom_ne_zero hab hc₀ hc₁ hlam₀ hdrift
  have hα_ne : lam₀ / c₀ ≠ lam₁ / c₁ := by
    intro h
    apply hdrift
    rw [div_eq_div_iff hc₀.ne' hc₁.ne'] at h
    exact h
  let g₀ : ℝ → ℝ := fun t ↦
    ((lam₀ + lam₁) / Δ) * (t - a) -
      ((lam₀ + lam₁) * (b - a) / Δ) *
        ((lam₀ * c₁ * Real.exp (α * t) - lam₁ * c₀ * Real.exp (α * a)) / D) +
      (lam₀ * c₁ * (c₀ + c₁) / Δ) * ((Real.exp (α * b) - Real.exp (α * t)) / D)
  let g₁ : ℝ → ℝ := fun t ↦
    ((lam₀ + lam₁) / Δ) * (t - a) -
      (lam₁ * c₀ * (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) / Δ) *
        ((Real.exp (α * t) - Real.exp (α * a)) / D)
  have hg_diff : ∀ t : ℝ,
      g₀ t - g₁ t = (c₀ + c₁) / Δ -
        (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) * Real.exp (α * t) / D := fun t ↦ by
    dsimp only [g₀, g₁]
    set Eb := Real.exp (α * b)
    set Ea := Real.exp (α * a)
    set Et := Real.exp (α * t)
    have hD_eq : D = lam₀ * c₁ * Eb - lam₁ * c₀ * Ea := rfl
    have hΔ_eq : Δ = lam₀ * c₁ - lam₁ * c₀ := rfl
    field_simp [hΔ, hD]
    rw [hD_eq, hΔ_eq]
    ring
  have hd_g₁ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₁ ((lam₁ / c₁) * (g₀ t - g₁ t) + 1 / c₁) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ ↦ ((lam₀ + lam₁) / Δ) * (s - a)) ((lam₀ + lam₁) / Δ) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul ((lam₀ + lam₁) / Δ)
    have harg : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
      simpa using (hasDerivAt_id t).const_mul α
    have hexp : HasDerivAt (fun s : ℝ ↦ (Real.exp (α * s) - Real.exp (α * a)) / D)
        ((α * Real.exp (α * t)) / D) t := by
      refine (((harg.exp.sub_const (Real.exp (α * a))).div_const D)).congr_deriv ?_
      ring
    refine (hlin.sub (hexp.const_mul
      (lam₁ * c₀ * (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) / Δ))).congr_deriv ?_
    rw [hg_diff]
    dsimp only [α, Δ]
    field_simp [hc₀.ne', hc₁.ne', hΔ, hD]
    ring
  have hd_g₀ : ∀ t ∈ Set.Ioo a b, HasDerivAt g₀ ((lam₀ / c₀) * (g₀ t - g₁ t) - 1 / c₀) t := by
    intro t ht
    have hdiff_d : HasDerivAt (fun s : ℝ ↦ g₀ s - g₁ s)
        (-(c₀ + c₁ + (lam₀ + lam₁) * (b - a)) * (α * Real.exp (α * t)) / D) t := by
      have harg : HasDerivAt (fun s : ℝ ↦ α * s) α t := by
        simpa using (hasDerivAt_id t).const_mul α
      have hfun : (fun s : ℝ ↦ g₀ s - g₁ s) =
          fun s : ℝ ↦ (c₀ + c₁) / Δ -
            (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) * Real.exp (α * s) / D :=
        funext hg_diff
      rw [hfun]
      refine (((hasDerivAt_const t ((c₀ + c₁) / Δ)).sub
        ((harg.exp.const_mul (c₀ + c₁ + (lam₀ + lam₁) * (b - a))).div_const D))).congr_deriv ?_
      ring
    have hsum : (fun s : ℝ ↦ (g₀ s - g₁ s) + g₁ s) = g₀ := funext fun s ↦ sub_add_cancel _ _
    rw [← hsum]
    refine (hdiff_d.add (hd_g₁ t ht)).congr_deriv ?_
    dsimp only
    rw [hg_diff t]
    set E := Real.exp (α * t)
    dsimp only [α]
    field_simp [hc₀.ne', hc₁.ne', hΔ, hD]
    dsimp only [Δ]
    ring
  have huniq := eq_zero_of_drift_hom_bvp hab (div_pos hlam₀ hc₀) (div_pos hlam₁ hc₁) hα_ne
    ((continuousOn_telegraphMeanExitTime hab hc₀ hc₁ hlam₀ hlam₁ 0).sub
      (by fun_prop : Continuous g₀).continuousOn)
    ((continuousOn_telegraphMeanExitTime hab hc₀ hc₁ hlam₀ hlam₁ 1).sub
      (by fun_prop : Continuous g₁).continuousOn)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphMeanExitTime_zero hab hc₀ hc₁ hlam₀ hlam₁ ht).sub
        (hd_g₀ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (fun t ht ↦ by
      refine ((hasDerivAt_telegraphMeanExitTime_one hab hc₀ hc₁ hlam₀ hlam₁ ht).sub
        (hd_g₁ t ht)).congr_deriv ?_
      simp only [Pi.sub_apply]
      ring)
    (by
      simp only [Pi.sub_apply, telegraphMeanExitTime_zero_right hab.le hc₀ hc₁ hlam₀ hlam₁, g₀,
        sub_self, zero_div, mul_zero, add_zero]
      rw [div_self hD]
      ring)
    (by
      simp only [Pi.sub_apply, telegraphMeanExitTime_one_left hab.le hc₀ hc₁ hlam₀ hlam₁, g₁,
        sub_self, mul_zero, zero_div])
    x hx
  exact ⟨sub_eq_zero.mp huniq.1, sub_eq_zero.mp huniq.2⟩

/-- **Theorem 4 (`\label{got1drift}`)**: mean exit time from `[a, b]` for the telegraph process
with drift starting at `x ∈ [a, b]` in direction `d₀` (rightwards). -/
theorem telegraphMeanExitTime_drift_zero {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    let D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x =
      ((lam₀ + lam₁) / Δ) * (x - a) -
        ((lam₀ + lam₁) * (b - a) / Δ) *
          ((lam₀ * c₁ * Real.exp (α * x) - lam₁ * c₀ * Real.exp (α * a)) / D) +
        (lam₀ * c₁ * (c₀ + c₁) / Δ) * ((Real.exp (α * b) - Real.exp (α * x)) / D) :=
  (telegraphMeanExitTime_drift_pair hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx).1

/-- **Theorem 4 (`\label{got2drift}`)**: mean exit time from `[a, b]` for the telegraph process
with drift starting at `x ∈ [a, b]` in direction `d₁` (leftwards). -/
theorem telegraphMeanExitTime_drift_one {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    let D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x =
      ((lam₀ + lam₁) / Δ) * (x - a) -
        (lam₁ * c₀ * (c₀ + c₁ + (lam₀ + lam₁) * (b - a)) / Δ) *
          ((Real.exp (α * x) - Real.exp (α * a)) / D) :=
  (telegraphMeanExitTime_drift_pair hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx).2

/-- **Theorem 4 (`\label{got3drift}`)**: unconditional mean exit time from `[a, b]` for the
telegraph process with drift starting at `x ∈ [a, b]`. -/
theorem telegraphMeanExitTimeUncond_drift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    (hdrift : lam₀ * c₁ ≠ lam₁ * c₀) (hx : x ∈ Set.Icc a b) :
    let α := lam₀ / c₀ - lam₁ / c₁
    let Δ := lam₀ * c₁ - lam₁ * c₀
    let D := lam₀ * c₁ * Real.exp (α * b) - lam₁ * c₀ * Real.exp (α * a)
    telegraphMeanExitTimeUncond a b c₀ c₁ lam₀ lam₁ x =
      ((lam₀ + lam₁) / Δ) * (x - a) -
        ((lam₀ + lam₁) * (b - a) / (2 * Δ)) *
          (((lam₀ * c₁ + lam₁ * c₀) * Real.exp (α * x) -
            2 * lam₁ * c₀ * Real.exp (α * a)) / D) +
        ((c₀ + c₁) / (2 * Δ)) *
          ((lam₀ * c₁ * Real.exp (α * b) -
            (lam₀ * c₁ + lam₁ * c₀) * Real.exp (α * x) +
            lam₁ * c₀ * Real.exp (α * a)) / D) := by
  dsimp only
  rw [telegraphMeanExitTimeUncond_def,
    telegraphMeanExitTime_drift_zero hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx,
    telegraphMeanExitTime_drift_one hab hc₀ hc₁ hlam₀ hlam₁ hdrift hx]
  have hΔ : lam₀ * c₁ - lam₁ * c₀ ≠ 0 := sub_ne_zero.mpr hdrift
  have hD :
      lam₀ * c₁ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b) -
        lam₁ * c₀ * Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a) ≠ 0 :=
    drift_denom_ne_zero hab hc₀ hc₁ hlam₀ hdrift
  set Eb := Real.exp ((lam₀ / c₀ - lam₁ / c₁) * b)
  set Ea := Real.exp ((lam₀ / c₀ - lam₁ / c₁) * a)
  set Ex := Real.exp ((lam₀ / c₀ - lam₁ / c₁) * x)
  field_simp [hΔ, hD]
  ring

end DriftDirichletSolutions

/-! ### 4. Hydrodynamic Limits with Drift -/

section DriftHydrodynamicLimits

private lemma tendsto_alpha_drift {ι : Type*} {l : Filter ι} {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ lam₀ i / c₀ i - lam₁ i / c₁ i) l (𝓝 (-2 * μ)) := by
  convert hdrift_lim.const_mul (-2 : ℝ) using 2
  ring

private lemma tendsto_vel_ratio_one {ι : Type*} {l : Filter ι} {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ c₁ i / c₀ i) l (𝓝 1) := by
  have h1 : Tendsto (fun i ↦ (lam₁ i / c₁ i - lam₀ i / c₀ i) * (c₀ i)⁻¹) l (𝓝 ((2 * μ) * 0)) := by
    convert (hdrift_lim.const_mul (2 : ℝ)).mul (tendsto_inv_atTop_zero.comp hc₀) using 2
    dsimp only [Function.comp_apply]
    ring
  have h2 : Tendsto (fun i ↦ (lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) l (𝓝 1) := by
    have hev : (fun i ↦ (lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) =ᶠ[l]
        fun i ↦ (lam₁ i / c₁ i - lam₀ i / c₀ i) * (c₀ i)⁻¹ + lam₀ i / (c₀ i) ^ 2 := by
      filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ))] with i hci
      by_cases hc1 : c₁ i = 0
      · simp only [hc1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
          zero_mul, zero_sub]
        field_simp [hci.ne']
        ring
      · field_simp [hci.ne', hc1]
        ring
    rw [tendsto_congr' hev]
    simpa using h1.add hscale₀
  have hdiv : Tendsto (fun i ↦ ((lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) / (lam₁ i / (c₁ i) ^ 2)) l
      (𝓝 1) := by
    convert h2.div hscale₁ one_ne_zero using 2
    norm_num
  have hev2 : (fun i ↦ ((lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) / (lam₁ i / (c₁ i) ^ 2)) =ᶠ[l]
      fun i ↦ c₁ i / c₀ i := by
    filter_upwards [hscale₁.eventually (eventually_ne_nhds one_ne_zero)] with i hnz
    exact mul_div_cancel_left₀ _ hnz
  exact hdiv.congr' hev2

private lemma tendsto_cross_ratio_one {ι : Type*} {l : Filter ι} {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ (lam₁ i * c₀ i) / (lam₀ i * c₁ i)) l (𝓝 1) := by
  have hvr := tendsto_vel_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hev : (fun i ↦ (lam₁ i * c₀ i) / (lam₀ i * c₁ i)) =ᶠ[l]
      fun i ↦ ((lam₁ i / (c₁ i) ^ 2) / (lam₀ i / (c₀ i) ^ 2)) * (c₁ i / c₀ i) := by
    filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
      hvr.eventually (eventually_ne_nhds one_ne_zero),
      hscale₀.eventually (eventually_ne_nhds one_ne_zero)] with i hci hvri hs0
    have hc1 : c₁ i ≠ 0 := by
      intro h
      rw [h, zero_div] at hvri
      exact hvri rfl
    have hlam0 : lam₀ i ≠ 0 := by
      intro h
      rw [h, zero_div] at hs0
      exact hs0 rfl
    field_simp [hci.ne', hc1, hlam0]
  rw [tendsto_congr' hev]
  have hlim := (hscale₁.div hscale₀ one_ne_zero).mul hvr
  simpa using hlim

private lemma eventually_drift_ne_zero {ι : Type*} {l : Filter ι} {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) :
    ∀ᶠ i in l, lam₀ i * c₁ i ≠ lam₁ i * c₀ i := by
  have hα := tendsto_alpha_drift hdrift_lim
  have hα_ne : (-2 * μ) ≠ 0 := mul_ne_zero (by norm_num) hμ
  filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
    hc₁.eventually (eventually_gt_atTop (0 : ℝ)),
    hα.eventually (eventually_ne_nhds hα_ne)] with i hci0 hci1 hαi hEq
  apply hαi
  have h1 : lam₀ i / c₀ i = lam₁ i / c₁ i := (div_eq_div_iff hci0.ne' hci1.ne').mpr hEq
  linarith

private lemma eventually_hydrodynamic_params {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hlam₀ : Tendsto lam₀ l atTop) (hlam₁ : Tendsto lam₁ l atTop)
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) :
    ∀ᶠ i in l,
      0 < c₀ i ∧ 0 < c₁ i ∧ 0 < lam₀ i ∧ 0 < lam₁ i ∧ lam₀ i * c₁ i ≠ lam₁ i * c₀ i := by
  filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
    hc₁.eventually (eventually_gt_atTop (0 : ℝ)),
    hlam₀.eventually (eventually_gt_atTop (0 : ℝ)),
    hlam₁.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_drift_ne_zero hc₀ hc₁ hdrift_lim hμ] with i hci0 hci1 hlami0 hlami1 hdi
  exact ⟨hci0, hci1, hlami0, hlami1, hdi⟩

private lemma tendsto_exp_alpha_mul {ι : Type*} {l : Filter ι} {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) (z : ℝ) :
    Tendsto (fun i ↦ Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * z)) l
      (𝓝 (Real.exp (-2 * μ * z))) :=
  (Real.continuous_exp.tendsto _).comp ((tendsto_alpha_drift hdrift_lim).mul_const z)

private lemma brownian_drift_denom_ne_zero {a b μ : ℝ} (hab : a < b) (hμ : μ ≠ 0) :
    Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a) ≠ 0 := by
  intro h
  have harg : -2 * μ * b = -2 * μ * a := Real.exp_injective (sub_eq_zero.mp h)
  have hdiff : (-2 * μ) * (b - a) = 0 := by linarith
  rcases mul_eq_zero.mp hdiff with h1 | h2
  · exact mul_ne_zero (by norm_num) hμ h1
  · linarith

/-- Hydrodynamic limit (`c₀, c₁, λ₀, λ₁ → +∞`, `λ₀ / c₀^2 → 1`, `λ₁ / c₁^2 → 1`,
`(1 / 2) * (λ₁ / c₁ - λ₀ / c₀) → μ ≠ 0`) for `u₀(x)`: converges to the exit-point distribution
`(exp (-2 * μ * x) - exp (-2 * μ * a)) / (exp (-2 * μ * b) - exp (-2 * μ * a))` of Brownian motion
with drift `μ`. -/
theorem tendsto_telegraphExitUpperProb_drift_zero_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hlam₀ : Tendsto lam₀ l atTop) (hlam₁ : Tendsto lam₁ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProb a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) 0 x) l
      (𝓝 ((Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
        (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a)))) := by
  have hcr := tendsto_cross_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hev : (fun i ↦ telegraphExitUpperProb a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) 0 x) =ᶠ[l]
      fun i ↦
        (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * x) -
          ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a)) /
        (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
          ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a)) := by
    filter_upwards [eventually_hydrodynamic_params hc₀ hc₁ hlam₀ hlam₁ hdrift_lim hμ] with
      i ⟨hci0, hci1, hlami0, hlami1, hdi⟩
    rw [telegraphExitUpperProb_drift_zero hab hci0 hci1 hlami0 hlami1 hdi hx]
    have hprod_ne : lam₀ i * c₁ i ≠ 0 := mul_ne_zero hlami0.ne' hci1.ne'
    field_simp [hprod_ne]
  rw [tendsto_congr' hev]
  have hnum :=
    (tendsto_exp_alpha_mul hdrift_lim x).sub (hcr.mul (tendsto_exp_alpha_mul hdrift_lim a))
  have hden :=
    (tendsto_exp_alpha_mul hdrift_lim b).sub (hcr.mul (tendsto_exp_alpha_mul hdrift_lim a))
  have hden_ne : Real.exp (-2 * μ * b) - 1 * Real.exp (-2 * μ * a) ≠ 0 := by
    simpa using brownian_drift_denom_ne_zero hab hμ
  convert hnum.div hden hden_ne using 2
  ring

/-- Hydrodynamic limit (`c₀, c₁, λ₀, λ₁ → +∞`, `λ₀ / c₀^2 → 1`, `λ₁ / c₁^2 → 1`,
`(1 / 2) * (λ₁ / c₁ - λ₀ / c₀) → μ ≠ 0`) for `u₁(x)`: converges to the exit-point distribution
`(exp (-2 * μ * x) - exp (-2 * μ * a)) / (exp (-2 * μ * b) - exp (-2 * μ * a))` of Brownian motion
with drift `μ`. -/
theorem tendsto_telegraphExitUpperProb_drift_one_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hlam₀ : Tendsto lam₀ l atTop) (hlam₁ : Tendsto lam₁ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProb a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) 1 x) l
      (𝓝 ((Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
        (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a)))) := by
  have hcr := tendsto_cross_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hev : (fun i ↦ telegraphExitUpperProb a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) 1 x) =ᶠ[l]
      fun i ↦
        ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
          ((Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * x) -
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a)) /
          (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
            ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
              Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a))) := by
    filter_upwards [eventually_hydrodynamic_params hc₀ hc₁ hlam₀ hlam₁ hdrift_lim hμ] with
      i ⟨hci0, hci1, hlami0, hlami1, hdi⟩
    rw [telegraphExitUpperProb_drift_one hab hci0 hci1 hlami0 hlami1 hdi hx]
    have hprod_ne : lam₀ i * c₁ i ≠ 0 := mul_ne_zero hlami0.ne' hci1.ne'
    field_simp [hprod_ne]
  rw [tendsto_congr' hev]
  have hden_ne : Real.exp (-2 * μ * b) - 1 * Real.exp (-2 * μ * a) ≠ 0 := by
    simpa using brownian_drift_denom_ne_zero hab hμ
  convert hcr.mul
    (((tendsto_exp_alpha_mul hdrift_lim x).sub (tendsto_exp_alpha_mul hdrift_lim a)).div
      ((tendsto_exp_alpha_mul hdrift_lim b).sub (hcr.mul (tendsto_exp_alpha_mul hdrift_lim a)))
      hden_ne) using 2
  ring

/-- Hydrodynamic limit (`c₀, c₁, λ₀, λ₁ → +∞`, `λ₀ / c₀^2 → 1`, `λ₁ / c₁^2 → 1`,
`(1 / 2) * (λ₁ / c₁ - λ₀ / c₀) → μ ≠ 0`) for the unconditional upper-exit probability `u(x)`:
converges to `(exp (-2 * μ * x) - exp (-2 * μ * a)) / (exp (-2 * μ * b) - exp (-2 * μ * a))`. -/
theorem tendsto_telegraphExitUpperProbUncond_drift_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hlam₀ : Tendsto lam₀ l atTop) (hlam₁ : Tendsto lam₁ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphExitUpperProbUncond a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) x) l
      (𝓝 ((Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
        (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a)))) := by
  simp_rw [telegraphExitUpperProbUncond_def]
  have h := (tendsto_telegraphExitUpperProb_drift_zero_hydrodynamic hc₀ hc₁ hlam₀ hlam₁
    hscale₀ hscale₁ hdrift_lim hμ hab hx).add
    (tendsto_telegraphExitUpperProb_drift_one_hydrodynamic hc₀ hc₁ hlam₀ hlam₁
      hscale₀ hscale₁ hdrift_lim hμ hab hx)
  convert h.div_const 2 using 2
  ring

/-- Hydrodynamic limit (`c₀, c₁, λ₀, λ₁ → +∞`, `λ₀ / c₀^2 → 1`, `λ₁ / c₁^2 → 1`,
`(1 / 2) * (λ₁ / c₁ - λ₀ / c₀) → μ ≠ 0`) for the unconditional mean exit time `h(x)`:
converges to `((b - a) / μ) * ((exp (-2 * μ * x) - exp (-2 * μ * a)) /
(exp (-2 * μ * b) - exp (-2 * μ * a))) - (x - a) / μ`. -/
theorem tendsto_telegraphMeanExitTimeUncond_drift_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hc₀ : Tendsto c₀ l atTop) (hc₁ : Tendsto c₁ l atTop)
    (hlam₀ : Tendsto lam₀ l atTop) (hlam₁ : Tendsto lam₁ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ))
    (hμ : μ ≠ 0) {a b x : ℝ} (hab : a < b) (hx : x ∈ Set.Icc a b) :
    Tendsto (fun i ↦ telegraphMeanExitTimeUncond a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) x) l
      (𝓝 (((b - a) / μ) *
        ((Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
          (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a))) - (x - a) / μ)) := by
  have hα := tendsto_alpha_drift hdrift_lim
  have hvr := tendsto_vel_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hcr := tendsto_cross_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hα_ne : (-2 * μ) ≠ 0 := mul_ne_zero (by norm_num) hμ
  have hlam_sum_div :
      Tendsto (fun i ↦ (lam₀ i + lam₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) l
        (𝓝 (-(1 / μ))) := by
    have hev : (fun i ↦ (lam₀ i + lam₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) =ᶠ[l]
        fun i ↦ ((lam₀ i / (c₀ i) ^ 2) * (c₁ i / c₀ i)⁻¹ +
          (lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) /
          (lam₀ i / c₀ i - lam₁ i / c₁ i) := by
      filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
        hc₁.eventually (eventually_gt_atTop (0 : ℝ))] with i hci0 hci1
      field_simp [hci0.ne', hci1.ne']
    rw [tendsto_congr' hev]
    have hnum := (hscale₀.mul (hvr.inv₀ one_ne_zero)).add (hscale₁.mul hvr)
    convert hnum.div hα hα_ne using 2
    field_simp [hμ]
    ring
  have hc_sum_div :
      Tendsto (fun i ↦ (c₀ i + c₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) l (𝓝 0) := by
    have hev : (fun i ↦ (c₀ i + c₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) =ᶠ[l]
        fun i ↦ ((c₁ i)⁻¹ + (c₀ i)⁻¹) / (lam₀ i / c₀ i - lam₁ i / c₁ i) := by
      filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
        hc₁.eventually (eventually_gt_atTop (0 : ℝ))] with i hci0 hci1
      field_simp [hci0.ne', hci1.ne']
    rw [tendsto_congr' hev]
    have hnum := (tendsto_inv_atTop_zero.comp hc₁).add (tendsto_inv_atTop_zero.comp hc₀)
    convert hnum.div hα hα_ne using 2
    · dsimp only [Function.comp_apply, Pi.div_apply]
    · norm_num
  have hden_ne : Real.exp (-2 * μ * b) - 1 * Real.exp (-2 * μ * a) ≠ 0 := by
    simpa using brownian_drift_denom_ne_zero hab hμ
  have hterm3_fac :
      Tendsto (fun i ↦
        (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
          (1 + (lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * x) +
          ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a)) /
        (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
          ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
            Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a))) l
      (𝓝 ((Real.exp (-2 * μ * b) - (1 + 1) * Real.exp (-2 * μ * x) +
        1 * Real.exp (-2 * μ * a)) /
        (Real.exp (-2 * μ * b) - 1 * Real.exp (-2 * μ * a)))) :=
    (((tendsto_exp_alpha_mul hdrift_lim b).sub
      ((tendsto_const_nhds.add hcr).mul (tendsto_exp_alpha_mul hdrift_lim x))).add
      (hcr.mul (tendsto_exp_alpha_mul hdrift_lim a))).div
      ((tendsto_exp_alpha_mul hdrift_lim b).sub (hcr.mul (tendsto_exp_alpha_mul hdrift_lim a)))
      hden_ne
  have hu_lim := tendsto_telegraphExitUpperProbUncond_drift_hydrodynamic hc₀ hc₁ hlam₀ hlam₁
    hscale₀ hscale₁ hdrift_lim hμ hab hx
  have hev : (fun i ↦ telegraphMeanExitTimeUncond a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) x) =ᶠ[l]
      fun i ↦
        ((lam₀ i + lam₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) * (x - a) -
          ((lam₀ i + lam₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) * (b - a) *
            telegraphExitUpperProbUncond a b (c₀ i) (c₁ i) (lam₀ i) (lam₁ i) x +
          (1 / 2) * ((c₀ i + c₁ i) / (lam₀ i * c₁ i - lam₁ i * c₀ i)) *
            ((Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
              (1 + (lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
                Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * x) +
              ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
                Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a)) /
            (Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * b) -
              ((lam₁ i * c₀ i) / (lam₀ i * c₁ i)) *
                Real.exp ((lam₀ i / c₀ i - lam₁ i / c₁ i) * a))) := by
    filter_upwards [eventually_hydrodynamic_params hc₀ hc₁ hlam₀ hlam₁ hdrift_lim hμ] with
      i ⟨hci0, hci1, hlami0, hlami1, hdi⟩
    rw [telegraphMeanExitTimeUncond_drift hab hci0 hci1 hlami0 hlami1 hdi hx,
      telegraphExitUpperProbUncond_drift hab hci0 hci1 hlami0 hlami1 hdi hx]
    have hprod_ne : lam₀ i * c₁ i ≠ 0 := mul_ne_zero hlami0.ne' hci1.ne'
    field_simp [hprod_ne]
    ring
  rw [tendsto_congr' hev]
  have h1 := hlam_sum_div.mul_const (x - a)
  have h2 := (hlam_sum_div.mul_const (b - a)).mul hu_lim
  have h3 := (hc_sum_div.const_mul (1 / 2)).mul hterm3_fac
  convert (h1.sub h2).add h3 using 2
  ring

/-- Hydrodynamic limit of the first-order drift coefficient in `\label{uode_drift}` and
`\label{hodedrift}`: `λ₁ / c₁ - λ₀ / c₀ → 2 * μ`. -/
theorem tendsto_drift_ode_coeff_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ}
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ lam₁ i / c₁ i - lam₀ i / c₀ i) l (𝓝 (2 * μ)) := by
  convert hdrift_lim.const_mul (2 : ℝ) using 2
  ring

/-- Hydrodynamic limit of the inhomogeneous right-hand side in `\label{hodedrift}`:
`-(λ₀ + λ₁) / (c₀ * c₁) → -2`. -/
theorem tendsto_drift_poisson_rhs_hydrodynamic {ι : Type*} {l : Filter ι}
    {c₀ c₁ lam₀ lam₁ : ι → ℝ} {μ : ℝ} (hc₀ : Tendsto c₀ l atTop)
    (hscale₀ : Tendsto (fun i ↦ lam₀ i / (c₀ i) ^ 2) l (𝓝 1))
    (hscale₁ : Tendsto (fun i ↦ lam₁ i / (c₁ i) ^ 2) l (𝓝 1))
    (hdrift_lim : Tendsto (fun i ↦ (1 / 2) * (lam₁ i / c₁ i - lam₀ i / c₀ i)) l (𝓝 μ)) :
    Tendsto (fun i ↦ -((lam₀ i + lam₁ i) / (c₀ i * c₁ i))) l (𝓝 (-2)) := by
  have hvr := tendsto_vel_ratio_one hc₀ hscale₀ hscale₁ hdrift_lim
  have hev : (fun i ↦ -((lam₀ i + lam₁ i) / (c₀ i * c₁ i))) =ᶠ[l]
      fun i ↦ -((lam₀ i / (c₀ i) ^ 2) * (c₁ i / c₀ i)⁻¹ +
        (lam₁ i / (c₁ i) ^ 2) * (c₁ i / c₀ i)) := by
    filter_upwards [hc₀.eventually (eventually_gt_atTop (0 : ℝ)),
      hvr.eventually (eventually_ne_nhds one_ne_zero)] with i hci0 hvri
    have hc1 : c₁ i ≠ 0 := fun h ↦ by rw [h, zero_div] at hvri; exact hvri rfl
    field_simp [hci0.ne', hc1]
  rw [tendsto_congr' hev]
  convert ((hscale₀.mul (hvr.inv₀ one_ne_zero)).add (hscale₁.mul hvr)).neg using 2
  norm_num

/-- Upper-exit probability `(exp (-2 μ x) - exp (-2 μ a)) / (exp (-2 μ b) - exp (-2 μ a))` on
`[a, b]` for one-dimensional Brownian motion with drift `μ ≠ 0`. -/
@[expose] def brownianDriftExitUpperProb (a b μ x : ℝ) : ℝ :=
  (Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
    (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a))

theorem brownianDriftExitUpperProb_def (a b μ x : ℝ) :
    brownianDriftExitUpperProb a b μ x =
      (Real.exp (-2 * μ * x) - Real.exp (-2 * μ * a)) /
        (Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a)) := rfl

/-- Sharp repair of Section 3 (`MarchioneOrsingher_Dirichlet.tex`, line 365): the Brownian drift
exit probability `u_∞` satisfies `u_∞''(x) + 2μ u_∞'(x) = 0` everywhere on `ℝ`. -/
theorem hasDerivAt_deriv_brownianDriftExitUpperProb (a b μ x : ℝ) :
    HasDerivAt (deriv (brownianDriftExitUpperProb a b μ))
      (-2 * μ * deriv (brownianDriftExitUpperProb a b μ) x) x := by
  set D := Real.exp (-2 * μ * b) - Real.exp (-2 * μ * a)
  have hd1 (y : ℝ) : HasDerivAt (brownianDriftExitUpperProb a b μ)
      ((-2 * μ * Real.exp (-2 * μ * y)) / D) y := by
    have hfun : brownianDriftExitUpperProb a b μ =
        fun t ↦ (Real.exp (-2 * μ * t) - Real.exp (-2 * μ * a)) / D := by
      ext t; rfl
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -2 * μ * t) (-2 * μ) y := by
      simpa using (hasDerivAt_id y).const_mul (-2 * μ)
    simpa [mul_comm] using ((harg.exp.sub_const _).div_const D)
  have hfun_deriv : deriv (brownianDriftExitUpperProb a b μ) =
      fun y ↦ (-2 * μ * Real.exp (-2 * μ * y)) / D := funext fun y ↦ (hd1 y).deriv
  rw [hfun_deriv]
  have harg : HasDerivAt (fun t : ℝ ↦ -2 * μ * t) (-2 * μ) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 * μ)
  convert ((harg.exp.const_mul (-2 * μ)).div_const D) using 1
  dsimp only; ring

/-- Disproof of the literal remark `Δu + 2μ u = 0` at `MarchioneOrsingher_Dirichlet.tex`, line 365
(Section 3): for `a = 0 < b = 1`, `μ = -1 ≠ 0`, and interior point `x = 1 / 2 ∈ (0, 1)`, the
Brownian drift exit probability `u_∞` violates `u_∞''(x) + 2μ u_∞(x) = 0`. -/
theorem brownianDriftExitUpperProb_not_helmholtz :
    let u := brownianDriftExitUpperProb 0 1 (-1)
    deriv (deriv u) (1 / 2) + 2 * (-1) * u (1 / 2) ≠ 0 := by
  intro u
  have hd2 := hasDerivAt_deriv_brownianDriftExitUpperProb 0 1 (-1) (1 / 2)
  have hd1 : HasDerivAt u
      ((-2 * (-1) * Real.exp (-2 * (-1) * (1 / 2))) /
        (Real.exp (-2 * (-1) * 1) - Real.exp (-2 * (-1) * 0))) (1 / 2) := by
    have hfun : u = fun t ↦ (Real.exp (-2 * (-1) * t) - Real.exp (-2 * (-1) * 0)) /
        (Real.exp (-2 * (-1) * 1) - Real.exp (-2 * (-1) * 0)) := rfl
    rw [hfun]
    have harg : HasDerivAt (fun t : ℝ ↦ -2 * (-1 : ℝ) * t) (-2 * (-1)) (1 / 2) := by
      simpa using (hasDerivAt_id (1 / 2 : ℝ)).const_mul (-2 * (-1 : ℝ))
    simpa [mul_comm] using ((harg.exp.sub_const _).div_const _)
  rw [hd2.deriv, hd1.deriv]
  dsimp only [u, brownianDriftExitUpperProb]
  have hden : 0 < Real.exp 2 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have hnum : 0 < 2 * Real.exp 1 + 2 := by positivity
  have hne : (2 * Real.exp 1 + 2) / (Real.exp 2 - 1) ≠ 0 := (div_pos hnum hden).ne'
  convert hne using 1
  norm_num [Real.exp_zero]
  ring

end DriftHydrodynamicLimits

end Papers.arxiv_2605_05430

end

