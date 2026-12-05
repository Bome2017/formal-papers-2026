module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Oikonomou, Nicolas Loizou,
   "Adaptive Sharpness-Aware Minimization with a Polyak-type Step size: A Theory-Grounded
   Scheduler", arXiv:2606.01827 (main.tex), https://arxiv.org/abs/2606.01827.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2606_01827.DeterministicStepsize

/-!
# Stochastic Polyak Scheduler and Mini-Batch Descent Bounds for USAM

Formalization of Section 2.3 (`\eqref{eq:usam-sps}` and step-size bounds), the variance-type
measure `\eqref{eq:variance}` (`Papers.arxiv_2606_01827.usamVarianceMeasure`), and the pointwise
and finite-combinatorial mini-batch descent inequalities (`\eqref{eq:stoch-descent}`,
`\eqref{eq:stoch-descent-2}`) from Appendix D.2 of *Adaptive Sharpness-Aware Minimization with a
Polyak-type Step size* (`arXiv:2606.01827`).

## Main declarations

- Stochastic USAM schedulers and iterates:
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedStepsize`,
  `Papers.arxiv_2606_01827.usamStochPolyakStepsize`,
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedStep`,
  `Papers.arxiv_2606_01827.usamStochPolyakStep`, `Papers.arxiv_2606_01827.batchIter`,
  `Papers.arxiv_2606_01827.usamStochPolyakIter`,
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedIter`,
  `Papers.arxiv_2606_01827.usamStochConstIter`, `Papers.arxiv_2606_01827.usamAlpha`,
  `Papers.arxiv_2606_01827.usamAlpha_eq_const`,
  `Papers.arxiv_2606_01827.one_sub_mu_mul_sq_div_nonneg`,
  `Papers.arxiv_2606_01827.usamVarianceMeasure`,
  `Papers.arxiv_2606_01827.usamVarianceMeasure_full_batch_eq_zero`.
- Section 2.3 / Appendix D.2 step-size and mini-batch descent inequalities:
  `Papers.arxiv_2606_01827.usamStochPolyakStepsize_zero_rho`,
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedStepsize_ge_miniBatch_smooth`,
  `Papers.arxiv_2606_01827.usamStochPolyakStepsize_nonneg_and_le_cap`,
  `Papers.arxiv_2606_01827.usamStochPolyakStepsize_bounds`,
  `Papers.arxiv_2606_01827.usamStochPolyakStep_descent_pointwise`,
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedStep_descent_pointwise_of_interp`,
  `Papers.arxiv_2606_01827.usamStochPolyakStep_avg_descent`,
  `Papers.arxiv_2606_01827.usamStochPolyakUncappedStep_avg_descent_of_interp`.

## Source correspondence

Formalizes Section 2.3 (`\eqref{eq:usam-sps}`, mini-batch smoothness step-size lower bound, and
capped step-size bounds), Section 3.2 variance measure (`\eqref{eq:variance}` and interpolation
characterization), and Appendix D.2 pointwise and uniform-average descent bounds
(`\eqref{eq:stoch-descent}`, `\eqref{eq:stoch-descent-2}`) of
`main.tex` (`arXiv:2606.01827`).

## Formalization Notes

None for the definitions and descent bounds in this file (`0 ≤ ρ ≤ 1 / L_max` suffices here).
-/

public section

open Finset Set
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Uncapped stochastic USAM Polyak step size on a mini-batch `S : Finset (Fin n)` with
mini-batch objective lower bound `ellStar_S`. -/
noncomputable def usamStochPolyakUncappedStepsize {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar_S ρ : ℝ) (S : Finset (Fin n)) (x : E) : ℝ :=
  usamDetPolyakStepsize (miniBatchObj f_comp S) ellStar_S ρ x

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakUncappedStepsize`. -/
theorem usamStochPolyakUncappedStepsize_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar_S ρ : ℝ) (S : Finset (Fin n)) (x : E) :
    usamStochPolyakUncappedStepsize f_comp ellStar_S ρ S x =
      usamDetPolyakStepsize (miniBatchObj f_comp S) ellStar_S ρ x := by
  rfl

/-- Capped stochastic USAM Polyak step size:
`min (usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x) γ_b`. -/
noncomputable def usamStochPolyakStepsize {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) : ℝ :=
  min (usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x) γ_b

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakStepsize`. -/
theorem usamStochPolyakStepsize_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) :
    usamStochPolyakStepsize f_comp ellStar ρ γ_b S x =
      min (usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x) γ_b := by
  rfl

/-- At sharpness radius `ρ = 0`, `usamStochPolyakStepsize` reduces to the classical stochastic
Polyak step size `gdStochPolyakStepsize`. -/
@[simp, grind =]
theorem usamStochPolyakStepsize_zero_rho {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (γ_b : ℝ) (S : Finset (Fin n)) (x : E) :
    usamStochPolyakStepsize f_comp ellStar 0 γ_b S x =
      gdStochPolyakStepsize (miniBatchObj f_comp S) (ellStar S) γ_b x := by
  simp [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def,
    gdStochPolyakStepsize_def, gdPolyakStepsize_def]

/-- At a mini-batch stationary point `∇ (miniBatchObj f_comp S) x = 0` with `0 ≤ γ_b`,
`usamStochPolyakStepsize` evaluates to `0`. -/
@[simp, grind =]
theorem usamStochPolyakStepsize_of_grad_eq_zero {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ : ℝ) {γ_b : ℝ} (hγb : 0 ≤ γ_b)
    (S : Finset (Fin n)) {x : E} (hx : ∇ (miniBatchObj f_comp S) x = 0) :
    usamStochPolyakStepsize f_comp ellStar ρ γ_b S x = 0 := by
  simp [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def, hx, hγb]

/-- Single uncapped stochastic USAM update step on a mini-batch `S`. -/
noncomputable def usamStochPolyakUncappedStep {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ : ℝ) (S : Finset (Fin n)) (x : E) : E :=
  usamStep (miniBatchObj f_comp S) ρ
    (usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakUncappedStep`. -/
theorem usamStochPolyakUncappedStep_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ : ℝ) (S : Finset (Fin n)) (x : E) :
    usamStochPolyakUncappedStep f_comp ellStar ρ S x =
      usamStep (miniBatchObj f_comp S) ρ
        (usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x) x := by
  rfl

/-- Single stochastic USAM update step with the capped stochastic Polyak step size. -/
noncomputable def usamStochPolyakStep {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) : E :=
  usamStep (miniBatchObj f_comp S) ρ (usamStochPolyakStepsize f_comp ellStar ρ γ_b S x) x

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakStep`. -/
theorem usamStochPolyakStep_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) (x : E) :
    usamStochPolyakStep f_comp ellStar ρ γ_b S x =
      usamStep (miniBatchObj f_comp S) ρ (usamStochPolyakStepsize f_comp ellStar ρ γ_b S x) x := by
  rfl

/-- At a mini-batch stationary point `∇ (miniBatchObj f_comp S) x = 0`, `usamStochPolyakStep`
leaves `x` fixed. -/
@[simp, grind =]
theorem usamStochPolyakStep_of_grad_eq_zero {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : Finset (Fin n)) {x : E}
    (hx : ∇ (miniBatchObj f_comp S) x = 0) :
    usamStochPolyakStep f_comp ellStar ρ γ_b S x = x := by
  simp [usamStochPolyakStep_def, hx]

end Definitions

section BatchIterAndAlpha

/-- Generic stochastic iterate sequence driven by a mini-batch sequence `S : ℕ → Finset (Fin n)`
and single-step operator `step : Finset (Fin n) → E → E`. -/
def batchIter {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E) (S : ℕ → Finset (Fin n))
    (x₀ : E) : ℕ → E
  | 0 => x₀
  | t + 1 => step (S t) (batchIter step S x₀ t)

/-- At `t = 0`, `batchIter` equals `x₀`. -/
@[simp, grind =]
theorem batchIter_zero {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E)
    (S : ℕ → Finset (Fin n)) (x₀ : E) : batchIter step S x₀ 0 = x₀ := by
  rfl

/-- One-step recurrence for `batchIter`. -/
@[simp, grind =]
theorem batchIter_succ {n : ℕ} {E : Type*} (step : Finset (Fin n) → E → E)
    (S : ℕ → Finset (Fin n)) (x₀ : E) (t : ℕ) :
    batchIter step S x₀ (t + 1) = step (S t) (batchIter step S x₀ t) := by
  rfl

/-- Effective stochastic step-size parameter
`(1 - L_max * ρ) ^ 2 * min (1 / (2 * L_max)) γ_b`. -/
noncomputable def usamAlpha (L_max ρ γ_b : ℝ) : ℝ :=
  (1 - L_max * ρ) ^ 2 * min (1 / (2 * L_max)) γ_b

/-- Definitional formula for `Papers.arxiv_2606_01827.usamAlpha`. -/
theorem usamAlpha_def (L_max ρ γ_b : ℝ) :
    usamAlpha L_max ρ γ_b = (1 - L_max * ρ) ^ 2 * min (1 / (2 * L_max)) γ_b := by
  rfl

/-- Nonnegativity of `usamAlpha` when `0 < L_max` and `0 ≤ γ_b`. -/
theorem usamAlpha_nonneg {L_max ρ γ_b : ℝ} (hL : 0 < L_max) (hγb : 0 ≤ γ_b) :
    0 ≤ usamAlpha L_max ρ γ_b := by
  rw [usamAlpha_def]
  exact mul_nonneg (sq_nonneg _) (le_min (div_nonneg zero_le_one (mul_pos two_pos hL).le) hγb)

/-- Positivity of `usamAlpha` when `0 < L_max`, `ρ < 1 / L_max`, and `0 < γ_b`. -/
theorem usamAlpha_pos {L_max ρ γ_b : ℝ} (hL : 0 < L_max) (hρL : ρ < 1 / L_max) (hγb : 0 < γ_b) :
    0 < usamAlpha L_max ρ γ_b := by
  rw [usamAlpha_def]
  have h1 : 0 < 1 - L_max * ρ := sub_pos.mpr ((lt_div_iff₀' hL).mp hρL)
  exact mul_pos (sq_pos_of_pos h1) (lt_min (div_pos one_pos (mul_pos two_pos hL)) hγb)

/-- Upper bound `usamAlpha L_max ρ γ_b ≤ γ_b` when `0 < L_max`, `0 ≤ ρ ≤ 1 / L_max`, and
`0 ≤ γ_b`. -/
theorem usamAlpha_le_cap {L_max ρ γ_b : ℝ} (hL : 0 < L_max) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    (hγb : 0 ≤ γ_b) :
    usamAlpha L_max ρ γ_b ≤ γ_b := by
  rw [usamAlpha_def]
  have h1_nn : 0 ≤ 1 - L_max * ρ := sub_nonneg.mpr ((le_div_iff₀' hL).mp hρL)
  have h1_le : 1 - L_max * ρ ≤ 1 := by linarith [mul_nonneg hL.le hρ0]
  have hsq : (1 - L_max * ρ) ^ 2 ≤ 1 := by nlinarith
  have hmin_nn : 0 ≤ min (1 / (2 * L_max)) γ_b :=
    le_min (div_nonneg zero_le_one (mul_pos two_pos hL).le) hγb
  calc (1 - L_max * ρ) ^ 2 * min (1 / (2 * L_max)) γ_b
      ≤ 1 * min (1 / (2 * L_max)) γ_b := mul_le_mul_of_nonneg_right hsq hmin_nn
    _ = min (1 / (2 * L_max)) γ_b := one_mul _
    _ ≤ γ_b := min_le_right _ _

/-- In the constant-step-size regime `0 < L_max`, `0 ≤ ρ < 1 / L_max`, and
`γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))`, we have `0 < 1 - L_max * ρ` and
`usamAlpha L_max ρ γ = (1 - L_max * ρ) ^ 2 * γ`. -/
theorem usamAlpha_eq_const {L_max ρ γ : ℝ} (hL_max : 0 < L_max)
    (hρ0 : 0 ≤ ρ) (hρL : ρ < 1 / L_max)
    (hγ_le : γ ≤ (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) :
    0 < 1 - L_max * ρ ∧ usamAlpha L_max ρ γ = (1 - L_max * ρ) ^ 2 * γ := by
  have h1_pos : 0 < 1 - L_max * ρ := sub_pos.mpr ((lt_div_iff₀' hL_max).mp hρL)
  have h1_add : 0 < 1 + L_max * ρ := by linarith [mul_nonneg hL_max.le hρ0]
  have hγ_inv : γ ≤ 1 / (2 * L_max) := by
    have hdiv_le : (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)) ≤ 1 / (2 * L_max) := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos two_pos hL_max) h1_add) (mul_pos two_pos hL_max)]
      nlinarith [mul_nonneg hL_max.le hρ0]
    exact hγ_le.trans hdiv_le
  exact ⟨h1_pos, by rw [usamAlpha_def, min_eq_right hγ_inv]⟩

/-- Nonnegativity of the strongly convex contraction factor
`1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max)` whenever `0 < μ ≤ L_max` and
`0 ≤ ρ ≤ 1 / L_max`. -/
theorem one_sub_mu_mul_sq_div_nonneg {μ L_max ρ : ℝ} (hμ : 0 < μ) (hL_max : 0 < L_max)
    (hμL : μ ≤ L_max) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) :
    0 ≤ 1 - μ * (1 - L_max * ρ) ^ 2 / (4 * L_max) := by
  have h1_nn : 0 ≤ 1 - L_max * ρ := sub_nonneg.mpr ((le_div_iff₀' hL_max).mp hρL)
  have h1_le : 1 - L_max * ρ ≤ 1 := by linarith [mul_nonneg hL_max.le hρ0]
  have hsq_le : (1 - L_max * ρ) ^ 2 ≤ 1 := by nlinarith
  have hle1 : μ * (1 - L_max * ρ) ^ 2 ≤ μ := by
    simpa [mul_one] using mul_le_mul_of_nonneg_left hsq_le hμ.le
  have hdiv : μ * (1 - L_max * ρ) ^ 2 / (4 * L_max) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (mul_pos (by norm_num) hL_max) (by norm_num)]
    linarith
  linarith

/-- Variance-type interpolation measure
`(Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ powersetCard τ univ, (miniBatchObj f_comp S xStar - ellStar S)`
for uniform without-replacement size-`τ` mini-batches. -/
noncomputable def usamVarianceMeasure {E : Type*} (n τ : ℕ) (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (xStar : E) : ℝ :=
  (Nat.choose n τ : ℝ)⁻¹ *
    ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ, (miniBatchObj f_comp S xStar - ellStar S)

/-- Definitional formula for `Papers.arxiv_2606_01827.usamVarianceMeasure`. -/
theorem usamVarianceMeasure_def {E : Type*} (n τ : ℕ) (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (xStar : E) :
    usamVarianceMeasure n τ f_comp ellStar xStar =
      (Nat.choose n τ : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
          (miniBatchObj f_comp S xStar - ellStar S) := by
  rfl

/-- Decomposition of `usamVarianceMeasure` as `finiteSumObj f_comp xStar` minus the uniform
average of `ellStar` over all `τ`-element mini-batches (`1 ≤ τ ≤ n`). -/
theorem usamVarianceMeasure_eq_sub {E : Type*} {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    (f_comp : Fin n → E → ℝ) (ellStar : Finset (Fin n) → ℝ) (xStar : E) :
    usamVarianceMeasure n τ f_comp ellStar xStar =
      finiteSumObj f_comp xStar -
        (Nat.choose n τ : ℝ)⁻¹ *
          ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ, ellStar S := by
  rw [usamVarianceMeasure_def, Finset.sum_sub_distrib, mul_sub,
    finiteSumObj_eq_avg_powersetCard f_comp xStar hτ1 hτn]

/-- Nonnegativity of `usamVarianceMeasure` when each `ellStar S` lower-bounds
`miniBatchObj f_comp S xStar`. -/
theorem usamVarianceMeasure_nonneg {E : Type*} {n τ : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (xStar : E)
    (hlow : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ellStar S ≤ miniBatchObj f_comp S xStar) :
    0 ≤ usamVarianceMeasure n τ f_comp ellStar xStar := by
  rw [usamVarianceMeasure_def]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun S hS ↦ sub_nonneg.mpr (hlow S hS))

/-- Interpolation characterization: under `τ ≤ n` and valid lower bounds,
`usamVarianceMeasure = 0` if and only if `miniBatchObj f_comp S xStar = ellStar S` for every
`τ`-element mini-batch `S`. -/
theorem usamVarianceMeasure_eq_zero_iff {E : Type*} {n τ : ℕ} (hτn : τ ≤ n)
    (f_comp : Fin n → E → ℝ) (ellStar : Finset (Fin n) → ℝ) (xStar : E)
    (hlow : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ellStar S ≤ miniBatchObj f_comp S xStar) :
    usamVarianceMeasure n τ f_comp ellStar xStar = 0 ↔
      ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
        miniBatchObj f_comp S xStar = ellStar S := by
  have hch_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  rw [usamVarianceMeasure_def, mul_eq_zero, inv_eq_zero, or_iff_right hch_pos.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun S hS ↦ sub_nonneg.mpr (hlow S hS))]
  refine ⟨fun h S hS ↦ sub_eq_zero.mp (h S hS), fun h S hS ↦ sub_eq_zero.mpr (h S hS)⟩

/-- Full-batch variance vanishing: when `τ = n` and
`ellStar Finset.univ = finiteSumObj f_comp xStar`,
`usamVarianceMeasure n n f_comp ellStar xStar = 0`. -/
theorem usamVarianceMeasure_full_batch_eq_zero {E : Type*} {n : ℕ}
    (f_comp : Fin n → E → ℝ) (ellStar : Finset (Fin n) → ℝ) (xStar : E)
    (hell : ellStar Finset.univ = finiteSumObj f_comp xStar) :
    usamVarianceMeasure n n f_comp ellStar xStar = 0 := by
  have hpow : (Finset.univ : Finset (Fin n)).powersetCard n = {Finset.univ} := by
    simpa using (Finset.powersetCard_self (Finset.univ : Finset (Fin n)))
  rw [usamVarianceMeasure_def, hpow, Finset.sum_singleton, miniBatchObj_univ, hell, sub_self,
    mul_zero]

end BatchIterAndAlpha

section StochIterDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Stochastic USAM iterate sequence driven by the capped stochastic Polyak step size. -/
noncomputable def usamStochPolyakIter {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : ℕ → Finset (Fin n)) (x₀ : E) : ℕ → E :=
  batchIter (usamStochPolyakStep f_comp ellStar ρ γ_b) S x₀

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakIter`. -/
theorem usamStochPolyakIter_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ γ_b : ℝ) (S : ℕ → Finset (Fin n)) (x₀ : E) (t : ℕ) :
    usamStochPolyakIter f_comp ellStar ρ γ_b S x₀ t =
      batchIter (usamStochPolyakStep f_comp ellStar ρ γ_b) S x₀ t := by
  rfl

/-- Stochastic USAM iterate sequence driven by the uncapped stochastic Polyak step size. -/
noncomputable def usamStochPolyakUncappedIter {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ : ℝ) (S : ℕ → Finset (Fin n)) (x₀ : E) : ℕ → E :=
  batchIter (usamStochPolyakUncappedStep f_comp ellStar ρ) S x₀

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochPolyakUncappedIter`. -/
theorem usamStochPolyakUncappedIter_def {n : ℕ} (f_comp : Fin n → E → ℝ)
    (ellStar : Finset (Fin n) → ℝ) (ρ : ℝ) (S : ℕ → Finset (Fin n)) (x₀ : E) (t : ℕ) :
    usamStochPolyakUncappedIter f_comp ellStar ρ S x₀ t =
      batchIter (usamStochPolyakUncappedStep f_comp ellStar ρ) S x₀ t := by
  rfl

/-- Constant-step-size stochastic USAM iterate sequence with radius `ρ` and step size `γ`. -/
noncomputable def usamStochConstIter {n : ℕ} (f_comp : Fin n → E → ℝ) (ρ γ : ℝ)
    (S : ℕ → Finset (Fin n)) (x₀ : E) : ℕ → E :=
  batchIter (fun B x ↦ usamStep (miniBatchObj f_comp B) ρ γ x) S x₀

/-- Definitional formula for `Papers.arxiv_2606_01827.usamStochConstIter`. -/
theorem usamStochConstIter_def {n : ℕ} (f_comp : Fin n → E → ℝ) (ρ γ : ℝ)
    (S : ℕ → Finset (Fin n)) (x₀ : E) (t : ℕ) :
    usamStochConstIter f_comp ρ γ S x₀ t =
      batchIter (fun B x ↦ usamStep (miniBatchObj f_comp B) ρ γ x) S x₀ t := by
  rfl

end StochIterDefs

section StochasticStepsizeAndPointwiseDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Intermediate mini-batch smoothness lower bound on the uncapped stochastic USAM Polyak step
size: for a nonempty mini-batch `S`, convex `L_comp i`-smooth components with `0 < L_comp i` and
`L_comp i ≤ L_max`, a valid lower bound `ellStar S` on `miniBatchObj f_comp S`,
`0 ≤ ρ ≤ 1 / L_max`, and non-stationary `x` (`∇ (miniBatchObj f_comp S) x ≠ 0`), letting
`L_S := ProbabilityTheory.miniBatchAvg L_comp S`:
1. `(1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)) ≤ (1 - L_S * ρ) / (2 * L_S * (1 + L_S * ρ))`;
2. `(1 - L_S * ρ) / (2 * L_S * (1 + L_S * ρ)) ≤`
   `usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x`. -/
theorem usamStochPolyakUncappedStepsize_ge_miniBatch_smooth {n : ℕ}
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ : ℝ} {S : Finset (Fin n)} (hS : S.Nonempty)
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hL_pos : ∀ i ∈ S, 0 < L_comp i) (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    {x : E} (hx : ∇ (miniBatchObj f_comp S) x ≠ 0) :
    let L_S := ProbabilityTheory.miniBatchAvg L_comp S
    (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)) ≤
        (1 - L_S * ρ) / (2 * L_S * (1 + L_S * ρ)) ∧
      (1 - L_S * ρ) / (2 * L_S * (1 + L_S * ρ)) ≤
        usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x := by
  dsimp only
  set L_S := ProbabilityTheory.miniBatchAvg L_comp S
  have hLS_pos : 0 < L_S := miniBatchAvg_pos_of_pos hS hL_pos
  have hLS_le : L_S ≤ L_max := miniBatchAvg_le_of_le hS hle
  have hL_max : 0 < L_max := hLS_pos.trans_le hLS_le
  have hρLS : ρ ≤ 1 / L_S := hρL.trans (one_div_le_one_div_of_le hLS_pos hLS_le)
  have hLρ : L_max * ρ ≤ 1 := (le_div_iff₀' hL_max).mp hρL
  have hLSρ : L_S * ρ ≤ 1 := (le_div_iff₀' hLS_pos).mp hρLS
  have hden_max : 0 < 2 * L_max * (1 + L_max * ρ) :=
    mul_pos (mul_pos two_pos hL_max) (by linarith [mul_nonneg hL_max.le hρ0])
  have hden_S : 0 < 2 * L_S * (1 + L_S * ρ) :=
    mul_pos (mul_pos two_pos hLS_pos) (by linarith [mul_nonneg hLS_pos.le hρ0])
  have hmono : (1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ)) ≤
      (1 - L_S * ρ) / (2 * L_S * (1 + L_S * ρ)) := by
    rw [div_le_div_iff₀ hden_max hden_S]
    have hdiff : (1 - L_S * ρ) * (2 * L_max * (1 + L_max * ρ)) -
        (1 - L_max * ρ) * (2 * L_S * (1 + L_S * ρ)) =
        2 * (L_max - L_S) * ((1 - (L_max * ρ) * (L_S * ρ)) + (L_max + L_S) * ρ) := by
      ring
    have hprod_le : (L_max * ρ) * (L_S * ρ) ≤ 1 := by
      nlinarith [mul_nonneg hL_max.le hρ0, mul_nonneg hLS_pos.le hρ0]
    have hsum_nn : 0 ≤ (L_max + L_S) * ρ := mul_nonneg (by linarith) hρ0
    have hdiff_nn : 0 ≤ (1 - L_S * ρ) * (2 * L_max * (1 + L_max * ρ)) -
        (1 - L_max * ρ) * (2 * L_S * (1 + L_S * ρ)) := by
      rw [hdiff]
      exact mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hLS_le)) (by linarith)
    linarith
  have hS_conv : ConvexOn ℝ univ (miniBatchObj f_comp S) := convexOn_miniBatchObj hf_conv
  have hS_sm : TauCeti.HasLipschitzGrad L_S (miniBatchObj f_comp S) (∇ (miniBatchObj f_comp S)) :=
    hasLipschitzGrad_miniBatchObj hL
  have hge := usamDetPolyakStepsize_ge_of_lower hLS_pos hS_conv hS_sm hlow hρ0 hρLS hx
  exact ⟨hmono, by rw [usamStochPolyakUncappedStepsize_def]; exact hge.2⟩

/-- Unconditional nonnegativity and cap bound for `usamStochPolyakStepsize` at any `x : E` when
`0 < L_max`, `0 ≤ ρ ≤ 1 / L_max`, and `0 ≤ γ_b`. -/
theorem usamStochPolyakStepsize_nonneg_and_le_cap {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ} {L_max ρ γ_b : ℝ} {S : Finset (Fin n)}
    (hL_max : 0 < L_max)
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 0 ≤ γ_b) (x : E) :
    0 ≤ usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ∧
      usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ≤ γ_b := by
  have hS_sm := hasLipschitzGrad_miniBatchObj_of_le hL_max.le hL hle
  have hunc_nn : 0 ≤ usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x := by
    rw [usamStochPolyakUncappedStepsize_def]
    exact usamDetPolyakStepsize_nonneg hL_max hS_sm hlow hρ0 hρL x
  rw [usamStochPolyakStepsize_def]
  exact ⟨le_min hunc_nn hγb, min_le_right _ _⟩

/-- Two-sided bounds on the capped stochastic USAM Polyak step size at non-stationary `x`
(`∇ (miniBatchObj f_comp S) x ≠ 0`): under componentwise convexity and `L_comp i`-smoothness with
`L_comp i ≤ L_max` (`0 < L_max`), a valid lower bound `ellStar S`, `0 ≤ ρ ≤ 1 / L_max`, and
`0 ≤ γ_b`:
`0 ≤ usamStochPolyakStepsize f_comp ellStar ρ γ_b S x`,
`min ((1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) γ_b ≤`
`usamStochPolyakStepsize f_comp ellStar ρ γ_b S x`, and
`usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ≤ γ_b`. -/
theorem usamStochPolyakStepsize_bounds {n : ℕ} {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ}
    {ellStar : Finset (Fin n) → ℝ} {L_max ρ γ_b : ℝ} {S : Finset (Fin n)}
    (hL_max : 0 < L_max) (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 0 ≤ γ_b)
    {x : E} (hx : ∇ (miniBatchObj f_comp S) x ≠ 0) :
    0 ≤ usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ∧
      min ((1 - L_max * ρ) / (2 * L_max * (1 + L_max * ρ))) γ_b ≤
        usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ∧
      usamStochPolyakStepsize f_comp ellStar ρ γ_b S x ≤ γ_b := by
  have hS_conv := convexOn_miniBatchObj hf_conv
  have hS_sm := hasLipschitzGrad_miniBatchObj_of_le hL_max.le hL hle
  have hcap := usamStochPolyakStepsize_nonneg_and_le_cap hL_max hL hle hlow hρ0 hρL hγb x
  have hge := usamDetPolyakStepsize_ge_of_lower hL_max hS_conv hS_sm hlow hρ0 hρL hx
  refine ⟨hcap.1, ?_, hcap.2⟩
  rw [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def]
  exact min_le_min_right γ_b hge.2

private lemma usam_grad_norm_sq_le_two_mul_sub {L_max : ℝ} {f_S : E → ℝ} {ell : ℝ}
    (hL_max : 0 < L_max) (hS_sm : TauCeti.HasLipschitzGrad L_max f_S (∇ f_S))
    (hlow : ∀ y : E, ell ≤ f_S y) (x : E) :
    ‖∇ f_S x‖ ^ 2 ≤ 2 * L_max * (f_S x - ell) := by
  have hself := smooth_grad_self_bound_of_lower hL_max hS_sm hlow x
  have h2L : 0 < 2 * L_max := mul_pos two_pos hL_max
  rw [one_div, inv_mul_le_iff₀ h2L] at hself
  linarith

private lemma usamDetPolyakNumerator_lower_and_quot {L_max ρ : ℝ} {f_S : E → ℝ} {ell : ℝ}
    (hL_max : 0 < L_max) (hS_conv : ConvexOn ℝ univ f_S)
    (hS_sm : TauCeti.HasLipschitzGrad L_max f_S (∇ f_S))
    (hlow : ∀ y : E, ell ≤ f_S y) (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max)
    {x : E} (hx : ∇ f_S x ≠ 0) :
    let e := usamPerturb f_S ρ x
    let A := usamDetPolyakNumerator f_S ell ρ x
    0 < f_S x - ell ∧ 0 < ‖∇ f_S e‖ ^ 2 ∧
      (1 - L_max * ρ) ^ 2 * (f_S x - ell) ≤ A ∧
      (1 - L_max * ρ) ^ 2 / (2 * L_max) * (f_S x - ell) ≤ A ^ 2 / ‖∇ f_S e‖ ^ 2 := by
  have hS_diff : Differentiable ℝ f_S := fun z ↦ (hS_sm.hasFDerivAt z).differentiableAt
  set e := usamPerturb f_S ρ x
  set A := usamDetPolyakNumerator f_S ell ρ x
  have hgx_ub := usam_grad_norm_sq_le_two_mul_sub hL_max hS_sm hlow x
  have hgap_x_pos : 0 < f_S x - ell := by
    have hself := smooth_grad_self_bound_of_lower hL_max hS_sm hlow x
    have hpos : 0 < 1 / (2 * L_max) * ‖∇ f_S x‖ ^ 2 :=
      mul_pos (div_pos one_pos (mul_pos two_pos hL_max)) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    exact hpos.trans_le hself
  have hge_ne : ∇ f_S e ≠ 0 := by
    have hpos : 0 < ‖∇ f_S x‖ := norm_pos_iff.mpr hx
    exact norm_pos_iff.mp
      (hpos.trans_le (usam_norm_grad_le_norm_grad_perturb hS_conv hS_diff hρ0 x))
  have hge_sq_pos : 0 < ‖∇ f_S e‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hge_ne)
  have h1_nn : 0 ≤ 1 - L_max * ρ := sub_nonneg.mpr ((le_div_iff₀' hL_max).mp hρL)
  have h1_add : 0 < 1 + L_max * ρ := by linarith [mul_nonneg hL_max.le hρ0]
  have hA_fac : (1 - L_max * ρ) * (1 + L_max * ρ) * (f_S x - ell) ≤ A := by
    have hsm := usam_smooth_mul_inner_grad_le hS_sm ρ x
    have hid : (1 - L_max * ρ) * (1 + L_max * ρ) = 1 - L_max ^ 2 * ρ ^ 2 := by ring
    rw [hid]
    dsimp only [A, e]
    rw [usamDetPolyakNumerator_def]
    have hmul : L_max * ρ ^ 2 / 2 * ‖∇ f_S x‖ ^ 2 ≤
        L_max * ρ ^ 2 / 2 * (2 * L_max * (f_S x - ell)) :=
      mul_le_mul_of_nonneg_left hgx_ub (by positivity)
    nlinarith
  have hA_low : (1 - L_max * ρ) ^ 2 * (f_S x - ell) ≤ A := by
    have h1_le_add : (1 - L_max * ρ) ^ 2 ≤ (1 - L_max * ρ) * (1 + L_max * ρ) := by
      have : 1 - L_max * ρ ≤ 1 + L_max * ρ := by linarith [mul_nonneg hL_max.le hρ0]
      rw [sq]
      exact mul_le_mul_of_nonneg_left this h1_nn
    exact (mul_le_mul_of_nonneg_right h1_le_add hgap_x_pos.le).trans hA_fac
  have hge_up : ‖∇ f_S e‖ ^ 2 ≤ 2 * L_max * (1 + L_max * ρ) ^ 2 * (f_S x - ell) := by
    have h1 : ‖∇ f_S e‖ ^ 2 ≤ (1 + L_max * ρ) ^ 2 * ‖∇ f_S x‖ ^ 2 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (usam_smooth_norm_grad_bounds hS_sm hρ0 x).2 2
      simpa [e, mul_pow] using hsq
    nlinarith [sq_nonneg (1 + L_max * ρ)]
  have hA_sq : ((1 - L_max * ρ) * (1 + L_max * ρ) * (f_S x - ell)) ^ 2 ≤ A ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (mul_nonneg h1_nn h1_add.le) hgap_x_pos.le) hA_fac 2
  have hden_pos : 0 < 2 * L_max * (1 + L_max * ρ) ^ 2 * (f_S x - ell) :=
    mul_pos (mul_pos (mul_pos two_pos hL_max) (sq_pos_of_pos h1_add)) hgap_x_pos
  have h1 : ((1 - L_max * ρ) * (1 + L_max * ρ) * (f_S x - ell)) ^ 2 /
      (2 * L_max * (1 + L_max * ρ) ^ 2 * (f_S x - ell)) ≤ A ^ 2 / ‖∇ f_S e‖ ^ 2 :=
    (div_le_div_of_nonneg_right hA_sq hden_pos.le).trans
      (div_le_div_of_nonneg_left (sq_nonneg A) hge_sq_pos hge_up)
  have hid : ((1 - L_max * ρ) * (1 + L_max * ρ) * (f_S x - ell)) ^ 2 /
      (2 * L_max * (1 + L_max * ρ) ^ 2 * (f_S x - ell)) =
      (1 - L_max * ρ) ^ 2 / (2 * L_max) * (f_S x - ell) := by
    have hL0 : L_max ≠ 0 := hL_max.ne'
    have h1a0 : 1 + L_max * ρ ≠ 0 := h1_add.ne'
    have hg0 : f_S x - ell ≠ 0 := hgap_x_pos.ne'
    field_simp
  exact ⟨hgap_x_pos, hge_sq_pos, hA_low, by rwa [hid] at h1⟩

/-- Pointwise one-step stochastic USAM descent inequality: for any `x xStar : E` and mini-batch `S`
with convex `L_comp i`-smooth components (`L_comp i ≤ L_max`, `0 < L_max`), a valid lower bound
`ellStar S`, `0 ≤ ρ ≤ 1 / L_max`, and `0 ≤ γ_b`:
`‖usamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤`
`-usamAlpha L_max ρ γ_b * (miniBatchObj f_comp S x - ellStar S) +`
`2 * γ_b * (miniBatchObj f_comp S xStar - ellStar S)`. -/
theorem usamStochPolyakStep_descent_pointwise {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ} {L_max ρ γ_b : ℝ}
    {S : Finset (Fin n)} (hL_max : 0 < L_max)
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 0 ≤ γ_b) (x xStar : E) :
    ‖usamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -usamAlpha L_max ρ γ_b * (miniBatchObj f_comp S x - ellStar S) +
        2 * γ_b * (miniBatchObj f_comp S xStar - ellStar S) := by
  set f_S := miniBatchObj f_comp S
  set α := usamAlpha L_max ρ γ_b
  have hS_conv : ConvexOn ℝ univ f_S := convexOn_miniBatchObj hf_conv
  have hS_sm : TauCeti.HasLipschitzGrad L_max f_S (∇ f_S) :=
    hasLipschitzGrad_miniBatchObj_of_le hL_max.le hL hle
  have hS_diff : Differentiable ℝ f_S := fun z ↦ (hS_sm.hasFDerivAt z).differentiableAt
  have hα_nn : 0 ≤ α := usamAlpha_nonneg hL_max hγb
  have hα_le : α ≤ γ_b := usamAlpha_le_cap hL_max hρ0 hρL hγb
  by_cases hx : ∇ f_S x = 0
  · have htan := (convexOn_iff_tangent_grad hS_diff).mp hS_conv xStar x
    rw [hx, inner_zero_left, add_zero] at htan
    have hstep_eq : usamStochPolyakStep f_comp ellStar ρ γ_b S x = x :=
      usamStochPolyakStep_of_grad_eq_zero f_comp ellStar ρ γ_b S hx
    rw [hstep_eq, sub_self]
    have hlow_x : 0 ≤ f_S x - ellStar S := sub_nonneg.mpr (hlow x)
    have hle_gap : f_S x - ellStar S ≤ f_S xStar - ellStar S := sub_le_sub_right htan _
    nlinarith
  · have hbnds := usamStochPolyakStepsize_bounds hL_max hf_conv hL hle hlow hρ0 hρL hγb hx
    set γ := usamStochPolyakStepsize f_comp ellStar ρ γ_b S x
    set e := usamPerturb f_S ρ x
    set A := usamDetPolyakNumerator f_S (ellStar S) ρ x
    have hstep := norm_usamStep_sub_sq_le_of_convexOn hS_conv hS_diff hbnds.1 x xStar (ρ := ρ)
    rw [← usamStochPolyakStep_def] at hstep
    change ‖usamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
        -2 * γ * (f_S e - f_S xStar - ρ * ⟪∇ f_S e, ∇ f_S x⟫_ℝ) + γ ^ 2 * ‖∇ f_S e‖ ^ 2 at hstep
    have hsplit : f_S e - f_S xStar - ρ * ⟪∇ f_S e, ∇ f_S x⟫_ℝ = A - (f_S xStar - ellStar S) := by
      dsimp only [A, e]
      rw [usamDetPolyakNumerator_def]
      ring
    rw [hsplit] at hstep
    have hvar_nn : 0 ≤ f_S xStar - ellStar S := sub_nonneg.mpr (hlow xStar)
    have hvar_le : 2 * γ * (f_S xStar - ellStar S) ≤ 2 * γ_b * (f_S xStar - ellStar S) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnds.2.2 zero_le_two) hvar_nn
    obtain ⟨hgap_x_pos, hge_sq_pos, hA_low, hquot⟩ :=
      usamDetPolyakNumerator_lower_and_quot hL_max hS_conv hS_sm hlow hρ0 hρL hx
    have hquad_bound : -2 * γ * A + γ ^ 2 * ‖∇ f_S e‖ ^ 2 ≤ -α * (f_S x - ellStar S) := by
      by_cases hcase : A / ‖∇ f_S e‖ ^ 2 ≤ γ_b
      · have hγ_eq : γ = A / ‖∇ f_S e‖ ^ 2 := by
          dsimp only [γ, A, e]
          rw [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def,
            usamDetPolyakStepsize_def]
          exact min_eq_left hcase
        have hquad : -2 * γ * A + γ ^ 2 * ‖∇ f_S e‖ ^ 2 = -(A ^ 2 / ‖∇ f_S e‖ ^ 2) := by
          rw [hγ_eq]
          have hne : ‖∇ f_S e‖ ^ 2 ≠ 0 := hge_sq_pos.ne'
          field_simp
          ring
        have hα_le1 : α ≤ (1 - L_max * ρ) ^ 2 / (2 * L_max) := by
          dsimp only [α]
          rw [usamAlpha_def, show (1 - L_max * ρ) ^ 2 / (2 * L_max) =
              (1 - L_max * ρ) ^ 2 * (1 / (2 * L_max)) by ring]
          exact mul_le_mul_of_nonneg_left (min_le_left _ _) (sq_nonneg _)
        have hmul_α := mul_le_mul_of_nonneg_right hα_le1 hgap_x_pos.le
        linarith
      · have hle_cap : γ_b ≤ A / ‖∇ f_S e‖ ^ 2 := le_of_not_ge hcase
        have hγ_eq : γ = γ_b := by
          dsimp only [γ, A, e]
          rw [usamStochPolyakStepsize_def, usamStochPolyakUncappedStepsize_def,
            usamDetPolyakStepsize_def]
          exact min_eq_right hle_cap
        have hγA : γ_b * ‖∇ f_S e‖ ^ 2 ≤ A := (le_div_iff₀ hge_sq_pos).mp hle_cap
        have h1 : -2 * γ_b * A + γ_b ^ 2 * ‖∇ f_S e‖ ^ 2 ≤ -(γ_b * A) := by
          have hmul : γ_b ^ 2 * ‖∇ f_S e‖ ^ 2 ≤ γ_b * A := by nlinarith
          linarith
        have hα_le2 : α ≤ γ_b * (1 - L_max * ρ) ^ 2 := by
          dsimp only [α]
          rw [usamAlpha_def]
          have hle := mul_le_mul_of_nonneg_left (min_le_right (1 / (2 * L_max)) γ_b)
            (sq_nonneg (1 - L_max * ρ))
          linarith
        have hmul1 : γ_b * ((1 - L_max * ρ) ^ 2 * (f_S x - ellStar S)) ≤ γ_b * A :=
          mul_le_mul_of_nonneg_left hA_low hγb
        have hmul2 : α * (f_S x - ellStar S) ≤ γ_b * (1 - L_max * ρ) ^ 2 * (f_S x - ellStar S) :=
          mul_le_mul_of_nonneg_right hα_le2 hgap_x_pos.le
        rw [hγ_eq]
        linarith
    linarith

/-- Pointwise one-step descent inequality for the uncapped stochastic USAM step under
interpolation (`miniBatchObj f_comp S xStar = ellStar S`), valid for all `0 ≤ ρ ≤ 1 / L_max`. -/
theorem usamStochPolyakUncappedStep_descent_pointwise_of_interp {n : ℕ}
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ : ℝ} {S : Finset (Fin n)} (hL_max : 0 < L_max)
    (hf_conv : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max)
    (hlow : ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) {xStar : E}
    (hinterp : miniBatchObj f_comp S xStar = ellStar S) (x : E) :
    ‖usamStochPolyakUncappedStep f_comp ellStar ρ S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -(1 - L_max * ρ) ^ 2 / (2 * L_max) * (miniBatchObj f_comp S x - ellStar S) := by
  set f_S := miniBatchObj f_comp S
  have hS_conv : ConvexOn ℝ univ f_S := convexOn_miniBatchObj hf_conv
  have hS_sm : TauCeti.HasLipschitzGrad L_max f_S (∇ f_S) :=
    hasLipschitzGrad_miniBatchObj_of_le hL_max.le hL hle
  have hS_diff : Differentiable ℝ f_S := fun z ↦ (hS_sm.hasFDerivAt z).differentiableAt
  by_cases hx : ∇ f_S x = 0
  · have htan := (convexOn_iff_tangent_grad hS_diff).mp hS_conv xStar x
    rw [hx, inner_zero_left, add_zero] at htan
    have hfx_le : f_S x ≤ ellStar S := hinterp ▸ htan
    have hfx_eq : f_S x = ellStar S := le_antisymm hfx_le (hlow x)
    have hstep_eq : usamStochPolyakUncappedStep f_comp ellStar ρ S x = x := by
      rw [usamStochPolyakUncappedStep_def]
      exact usamStep_of_grad_eq_zero _ _ hx
    rw [hstep_eq, hfx_eq, sub_self, sub_self, mul_zero]
  · have hγ_nn : 0 ≤ usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x := by
      rw [usamStochPolyakUncappedStepsize_def]
      exact usamDetPolyakStepsize_nonneg hL_max hS_sm hlow hρ0 hρL x
    have hstep := norm_usamStep_sub_sq_le_of_convexOn hS_conv hS_diff hγ_nn x xStar (ρ := ρ)
    set e := usamPerturb f_S ρ x
    set A := usamDetPolyakNumerator f_S (ellStar S) ρ x
    set γ := usamStochPolyakUncappedStepsize f_comp (ellStar S) ρ S x
    have hsplit : f_S e - f_S xStar - ρ * ⟪∇ f_S e, ∇ f_S x⟫_ℝ = A := by
      dsimp only [A, e]
      rw [usamDetPolyakNumerator_def, hinterp]
    rw [← usamStochPolyakUncappedStep_def] at hstep
    change ‖usamStochPolyakUncappedStep f_comp ellStar ρ S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
        -2 * γ * (f_S e - f_S xStar - ρ * ⟪∇ f_S e, ∇ f_S x⟫_ℝ) + γ ^ 2 * ‖∇ f_S e‖ ^ 2 at hstep
    rw [hsplit] at hstep
    obtain ⟨_, hge_sq_pos, _, hquot⟩ :=
      usamDetPolyakNumerator_lower_and_quot hL_max hS_conv hS_sm hlow hρ0 hρL hx
    have hquad : -2 * γ * A + γ ^ 2 * ‖∇ f_S e‖ ^ 2 = -(A ^ 2 / ‖∇ f_S e‖ ^ 2) := by
      have hne : ‖∇ f_S e‖ ^ 2 ≠ 0 := hge_sq_pos.ne'
      have hγ_eq : γ = A / ‖∇ f_S e‖ ^ 2 := by
        dsimp only [γ, A, e]
        rw [usamStochPolyakUncappedStepsize_def, usamDetPolyakStepsize_def]
      rw [hγ_eq]
      field_simp
      ring
    rw [hquad] at hstep
    rw [show -(1 - L_max * ρ) ^ 2 / (2 * L_max) = -((1 - L_max * ρ) ^ 2 / (2 * L_max)) by ring]
    linarith

/-- Uniform average one-step stochastic USAM descent inequality over all `τ`-element mini-batches
(`1 ≤ τ ≤ n`) under componentwise convexity, `L_max`-bounded smoothness, valid lower bounds
`ellStar`, `0 ≤ ρ ≤ 1 / L_max`, and `0 ≤ γ_b`. -/
theorem usamStochPolyakStep_avg_descent {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ γ_b : ℝ} (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hlow : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S ≤ miniBatchObj f_comp S y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) (hγb : 0 ≤ γ_b) (x xStar : E) :
    (Nat.choose n τ : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
          ‖usamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2 ≤
      -usamAlpha L_max ρ γ_b * (finiteSumObj f_comp x - finiteSumObj f_comp xStar) +
        (2 * γ_b - usamAlpha L_max ρ γ_b) * usamVarianceMeasure n τ f_comp ellStar xStar := by
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hch_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  have hsum_pt : ∑ S ∈ Bset, ‖usamStochPolyakStep f_comp ellStar ρ γ_b S x - xStar‖ ^ 2 ≤
      ∑ S ∈ Bset, (‖x - xStar‖ ^ 2 -
        usamAlpha L_max ρ γ_b * (miniBatchObj f_comp S x - ellStar S) +
        2 * γ_b * (miniBatchObj f_comp S xStar - ellStar S)) := by
    refine Finset.sum_le_sum fun S hS ↦ ?_
    have hpt := usamStochPolyakStep_descent_pointwise hL_max (fun i _ ↦ hf_conv i)
      (fun i _ ↦ hL i) (fun i _ ↦ hle i) (hlow S hS) hρ0 hρL hγb x xStar
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hch_pos.le)
  have hcard : #Bset = Nat.choose n τ := by simp [Bset]
  have hrhs : (Nat.choose n τ : ℝ)⁻¹ *
      ∑ S ∈ Bset, (‖x - xStar‖ ^ 2 -
        usamAlpha L_max ρ γ_b * (miniBatchObj f_comp S x - ellStar S) +
        2 * γ_b * (miniBatchObj f_comp S xStar - ellStar S)) =
      ‖x - xStar‖ ^ 2 - usamAlpha L_max ρ γ_b *
          (finiteSumObj f_comp x - finiteSumObj f_comp xStar +
            usamVarianceMeasure n τ f_comp ellStar xStar) +
        2 * γ_b * usamVarianceMeasure n τ f_comp ellStar xStar := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, mul_add, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hch_pos.ne', one_mul]
    have hx_avg : (Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ Bset, (miniBatchObj f_comp S x - ellStar S) =
        finiteSumObj f_comp x - finiteSumObj f_comp xStar +
          usamVarianceMeasure n τ f_comp ellStar xStar := by
      rw [Finset.sum_sub_distrib, mul_sub, finiteSumObj_eq_avg_powersetCard f_comp x hτ1 hτn,
        usamVarianceMeasure_eq_sub hτ1 hτn]
      ring
    have hmul_x : (Nat.choose n τ : ℝ)⁻¹ *
        (usamAlpha L_max ρ γ_b * ∑ S ∈ Bset, (miniBatchObj f_comp S x - ellStar S)) =
        usamAlpha L_max ρ γ_b *
          ((Nat.choose n τ : ℝ)⁻¹ * ∑ S ∈ Bset, (miniBatchObj f_comp S x - ellStar S)) := by
      ring
    have hmul_s : (Nat.choose n τ : ℝ)⁻¹ *
        (2 * γ_b * ∑ S ∈ Bset, (miniBatchObj f_comp S xStar - ellStar S)) =
        2 * γ_b * usamVarianceMeasure n τ f_comp ellStar xStar := by
      rw [usamVarianceMeasure_def]
      ring
    rw [hmul_x, hx_avg, hmul_s]
  linarith

/-- Uniform average one-step descent inequality over all `τ`-element mini-batches for the uncapped
stochastic USAM step under interpolation (`usamVarianceMeasure n τ f_comp ellStar xStar = 0`). -/
theorem usamStochPolyakUncappedStep_avg_descent_of_interp {n τ : ℕ} (hτ1 : 1 ≤ τ) (hτn : τ ≤ n)
    {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ} {ellStar : Finset (Fin n) → ℝ}
    {L_max ρ : ℝ} (hL_max : 0 < L_max)
    (hf_conv : ∀ i, ConvexOn ℝ univ (f_comp i))
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max)
    (hlow : ∀ S' ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
      ∀ y : E, ellStar S' ≤ miniBatchObj f_comp S' y)
    (hρ0 : 0 ≤ ρ) (hρL : ρ ≤ 1 / L_max) {xStar : E}
    (hinterp : usamVarianceMeasure n τ f_comp ellStar xStar = 0) (x : E) :
    (Nat.choose n τ : ℝ)⁻¹ *
        ∑ B ∈ (Finset.univ : Finset (Fin n)).powersetCard τ,
          ‖usamStochPolyakUncappedStep f_comp ellStar ρ B x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - L_max * ρ) ^ 2 / (2 * L_max) *
        (finiteSumObj f_comp x - finiteSumObj f_comp xStar) := by
  have hinterp_all := (usamVarianceMeasure_eq_zero_iff hτn f_comp ellStar xStar
    (fun S' hS' ↦ hlow S' hS' xStar)).mp hinterp
  set Bset := (Finset.univ : Finset (Fin n)).powersetCard τ
  have hch_pos : (0 : ℝ) < Nat.choose n τ := Nat.cast_pos.mpr (Nat.choose_pos hτn)
  have hsum_pt : ∑ B ∈ Bset, ‖usamStochPolyakUncappedStep f_comp ellStar ρ B x - xStar‖ ^ 2 ≤
      ∑ B ∈ Bset, (‖x - xStar‖ ^ 2 - (1 - L_max * ρ) ^ 2 / (2 * L_max) *
        (miniBatchObj f_comp B x - ellStar B)) := by
    refine Finset.sum_le_sum fun B hB ↦ ?_
    have hdesc := usamStochPolyakUncappedStep_descent_pointwise_of_interp hL_max
      (fun i _ ↦ hf_conv i) (fun i _ ↦ hL i) (fun i _ ↦ hle i) (hlow B hB) hρ0 hρL
      (hinterp_all B hB) x
    rw [neg_div, neg_mul] at hdesc
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hch_pos.le)
  have hcard : #Bset = Nat.choose n τ := by simp [Bset]
  have hstar_avg : (Nat.choose n τ : ℝ)⁻¹ * ∑ B ∈ Bset, ellStar B =
      finiteSumObj f_comp xStar := by
    have hsub := usamVarianceMeasure_eq_sub hτ1 hτn f_comp ellStar xStar
    rw [hinterp] at hsub
    linarith
  have hx_avg : (Nat.choose n τ : ℝ)⁻¹ * ∑ B ∈ Bset, (miniBatchObj f_comp B x - ellStar B) =
      finiteSumObj f_comp x - finiteSumObj f_comp xStar := by
    rw [Finset.sum_sub_distrib, mul_sub, finiteSumObj_eq_avg_powersetCard f_comp x hτ1 hτn,
      hstar_avg]
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, ← Finset.mul_sum,
    mul_sub, ← mul_assoc, inv_mul_cancel₀ hch_pos.ne', one_mul] at hmul
  calc (Nat.choose n τ : ℝ)⁻¹ * ∑ B ∈ Bset,
          ‖usamStochPolyakUncappedStep f_comp ellStar ρ B x - xStar‖ ^ 2
      ≤ ‖x - xStar‖ ^ 2 - (Nat.choose n τ : ℝ)⁻¹ * ((1 - L_max * ρ) ^ 2 / (2 * L_max) *
          ∑ B ∈ Bset, (miniBatchObj f_comp B x - ellStar B)) := hmul
    _ = ‖x - xStar‖ ^ 2 - (1 - L_max * ρ) ^ 2 / (2 * L_max) *
          ((Nat.choose n τ : ℝ)⁻¹ * ∑ B ∈ Bset, (miniBatchObj f_comp B x - ellStar B)) := by
        ring
    _ = _ := by rw [hx_avg]

end StochasticStepsizeAndPointwiseDescent

end Papers.arxiv_2606_01827
