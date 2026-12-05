module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Alexander Medvedev, Anton V. Proskurnikov,
"Solvability of the Output Corridor Control Problem by Pulse-Modulated Feedback",
arXiv:2601.12210 (v2), https://arxiv.org/abs/2601.12210.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2601_12210/README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Third-Order Positive Cascade System and 1-Cycle Fixed Point

This file formalizes Sections 2 and 3 of `arXiv:2601.12210v2` (`solvability-arxiv.tex`):
* First and second divided differences (`divDiff1`, `divDiff2`), their symmetry, affine-scaling,
  3-point partial-fraction expansion, and Mean Value Theorem sign properties on $(-\infty, 0)$.
* The third-order positive linear time-invariant cascade system (`CascadeSystem`) with state
  matrix $A$, input vector $B$, output vector $C$, Metzler structure, and explicit diagonalization.
* The Opitz divided-difference formula (`CascadeSystem.opitzMatrix`) for functions of $A$,
  including the matrix exponential $\mathrm{e}^{t A}$ and resolvent-type factors
  $(\mathrm{e}^{-T A} - I)^{-1}$ and $(I - \mathrm{e}^{T A})^{-1}$.
* The hybrid closed-loop pulse-modulated dynamics, the 1-cycle Poincaré map
  (`CascadeSystem.oneCycleMap`), the explicit positive 1-cycle fixed point
  (`CascadeSystem.fixedPointVec`), strict negativity of $A X_T$, and the 1-cycle output
  $y(\tau) = \lambda z(\tau, T)$ (`CascadeSystem.zOutput`, `CascadeSystem.yOneCycle`).

## Main declarations

* `Papers.arxiv_2601_12210.divDiff1`, `Papers.arxiv_2601_12210.divDiff2`: first and second divided
  differences of a real function.
* `Papers.arxiv_2601_12210.divDiff2_eq_sum_fractions`: 3-point partial-fraction expansion of the
  second divided difference.
* `Papers.arxiv_2601_12210.divDiff1_pos_of_deriv_pos`,
  `Papers.arxiv_2601_12210.divDiff2_pos_of_deriv_deriv_pos`: positivity of divided differences on
  $(-\infty, 0)$ from derivative sign conditions.
* `Papers.arxiv_2601_12210.CascadeSystem`: third-order positive cascade plant parameters and
  matrices (`A`, `B`, `C`, `output`).
* `Papers.arxiv_2601_12210.CascadeSystem.exp_smul_A`: Opitz formula for $\mathrm{e}^{t A}$.
* `Papers.arxiv_2601_12210.CascadeSystem.oneCycleMap`: the 1-cycle discrete Poincaré map $Q$.
* `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec`: explicit 1-cycle fixed point
  $X = \lambda (\mathrm{e}^{-T A} - I)^{-1} B$.
* `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_one`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_two`: coordinate formulas of the 1-cycle
  fixed point in terms of $\mu(s) = (\mathrm{e}^{-s} - 1)^{-1}$ and its divided differences.
* `Papers.arxiv_2601_12210.CascadeSystem.zOutput`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle`: normalized and scaled 1-cycle output
  trajectories.

## Source correspondence

* `\label{eq:state-space}`, `\label{eq:matrices}` -> `Papers.arxiv_2601_12210.CascadeSystem`,
  `Papers.arxiv_2601_12210.CascadeSystem.A`, `Papers.arxiv_2601_12210.CascadeSystem.B`,
  `Papers.arxiv_2601_12210.CascadeSystem.C`, `Papers.arxiv_2601_12210.CascadeSystem.output`
* `\label{eq:1c}`, `\label{eq:1d}` -> `Papers.arxiv_2601_12210.CascadeSystem.interSampleState`
* `\label{eq:1-cycle}` -> `Papers.arxiv_2601_12210.CascadeSystem.oneCycleMap`
* `\label{eq:X-explicit}` -> `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec`,
  `Papers.arxiv_2601_12210.CascadeSystem.oneCycleMap_eq_self_iff`
* `\label{th:fp}`, `\label{eq:x0_elements}` ->
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_zero`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_one`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_two`,
  `Papers.arxiv_2601_12210.CascadeSystem.fixedPointVec_pos`,
  `Papers.arxiv_2601_12210.CascadeSystem.A_mulVec_fixedPointUnit_neg`
* `\label{eq:1e}` -> `Papers.arxiv_2601_12210.CascadeSystem.zOutput`,
  `Papers.arxiv_2601_12210.CascadeSystem.yOneCycle`,
  `Papers.arxiv_2601_12210.CascadeSystem.output_interSampleState_fixedPointVec`
-/

public section

noncomputable section

namespace Papers.arxiv_2601_12210

open Matrix NormedSpace

/-! ### First and Second Divided Differences -/

/-- The first divided difference
$\psi[\xi_0, \xi_1] = \frac{\psi(\xi_1) - \psi(\xi_0)}{\xi_1 - \xi_0}$
of a function $\psi : \mathbb{R} \to \mathbb{R}$ at points $\xi_0, \xi_1 \in \mathbb{R}$. -/
def divDiff1 (ψ : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) : ℝ := (ψ ξ₁ - ψ ξ₀) / (ξ₁ - ξ₀)

theorem divDiff1_def (ψ : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) :
    divDiff1 ψ ξ₀ ξ₁ = (ψ ξ₁ - ψ ξ₀) / (ξ₁ - ξ₀) := by rfl

@[simp, grind =]
theorem divDiff1_apply (ψ : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) :
    divDiff1 ψ ξ₀ ξ₁ = (ψ ξ₁ - ψ ξ₀) / (ξ₁ - ξ₀) := by rfl

/-- Symmetry of the first divided difference: $\psi[\xi_0, \xi_1] = \psi[\xi_1, \xi_0]$. -/
theorem divDiff1_comm (ψ : ℝ → ℝ) (ξ₀ ξ₁ : ℝ) :
    divDiff1 ψ ξ₀ ξ₁ = divDiff1 ψ ξ₁ ξ₀ := by
  simp only [divDiff1_apply]
  rw [← neg_sub (ψ ξ₁), ← neg_sub ξ₁, neg_div_neg_eq]

/-- Linear scaling of the argument in the first divided difference:
$(\psi(T \cdot))[\xi_0, \xi_1] = T \psi[T \xi_0, T \xi_1]$. -/
theorem divDiff1_comp_mul_left (ψ : ℝ → ℝ) (T ξ₀ ξ₁ : ℝ) :
    divDiff1 (fun s ↦ ψ (T * s)) ξ₀ ξ₁ = T * divDiff1 ψ (T * ξ₀) (T * ξ₁) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · simp only [divDiff1_apply]
    rw [← mul_sub, ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hT]

/-- The second divided difference
$\psi[\xi_0, \xi_1, \xi_2] = \frac{\psi[\xi_1, \xi_2] - \psi[\xi_0, \xi_1]}{\xi_2 - \xi_0}$
of a function $\psi : \mathbb{R} \to \mathbb{R}$ at points $\xi_0, \xi_1, \xi_2 \in \mathbb{R}$. -/
def divDiff2 (ψ : ℝ → ℝ) (ξ₀ ξ₁ ξ₂ : ℝ) : ℝ :=
  (divDiff1 ψ ξ₁ ξ₂ - divDiff1 ψ ξ₀ ξ₁) / (ξ₂ - ξ₀)

theorem divDiff2_def (ψ : ℝ → ℝ) (ξ₀ ξ₁ ξ₂ : ℝ) :
    divDiff2 ψ ξ₀ ξ₁ ξ₂ = (divDiff1 ψ ξ₁ ξ₂ - divDiff1 ψ ξ₀ ξ₁) / (ξ₂ - ξ₀) := by rfl

@[simp, grind =]
theorem divDiff2_apply (ψ : ℝ → ℝ) (ξ₀ ξ₁ ξ₂ : ℝ) :
    divDiff2 ψ ξ₀ ξ₁ ξ₂ =
      ((ψ ξ₂ - ψ ξ₁) / (ξ₂ - ξ₁) - (ψ ξ₁ - ψ ξ₀) / (ξ₁ - ξ₀)) / (ξ₂ - ξ₀) := by rfl

/-- Three-point partial-fraction expansion of the second divided difference for pairwise distinct
points $\xi_0, \xi_1, \xi_2$:
$$\psi[\xi_0, \xi_1, \xi_2] = \frac{\psi(\xi_0)}{(\xi_0 - \xi_1)(\xi_0 - \xi_2)}
  + \frac{\psi(\xi_1)}{(\xi_1 - \xi_0)(\xi_1 - \xi_2)}
  + \frac{\psi(\xi_2)}{(\xi_2 - \xi_0)(\xi_2 - \xi_1)}.$$ -/
theorem divDiff2_eq_sum_fractions (ψ : ℝ → ℝ) {ξ₀ ξ₁ ξ₂ : ℝ}
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₀ ξ₁ ξ₂ =
      ψ ξ₀ / ((ξ₀ - ξ₁) * (ξ₀ - ξ₂)) +
      ψ ξ₁ / ((ξ₁ - ξ₀) * (ξ₁ - ξ₂)) +
      ψ ξ₂ / ((ξ₂ - ξ₀) * (ξ₂ - ξ₁)) := by
  have h01 : ξ₀ - ξ₁ ≠ 0 := sub_ne_zero.mpr h₀₁
  have h10 : ξ₁ - ξ₀ ≠ 0 := sub_ne_zero.mpr h₀₁.symm
  have h02 : ξ₀ - ξ₂ ≠ 0 := sub_ne_zero.mpr h₀₂
  have h20 : ξ₂ - ξ₀ ≠ 0 := sub_ne_zero.mpr h₀₂.symm
  have h12 : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr h₁₂
  have h21 : ξ₂ - ξ₁ ≠ 0 := sub_ne_zero.mpr h₁₂.symm
  simp only [divDiff2_apply]
  field_simp
  ring

/-- Symmetry of the second divided difference under swapping the first and third points. -/
theorem divDiff2_swap_first_third (ψ : ℝ → ℝ) (ξ₀ ξ₁ ξ₂ : ℝ) :
    divDiff2 ψ ξ₂ ξ₁ ξ₀ = divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  simp only [divDiff2_def, divDiff1_comm ψ ξ₁ ξ₀, divDiff1_comm ψ ξ₂ ξ₁]
  rw [← neg_sub (divDiff1 ψ ξ₁ ξ₂), ← neg_sub ξ₂, neg_div_neg_eq]

/-- Symmetry of the second divided difference under swapping the first two points. -/
theorem divDiff2_swap_first_second (ψ : ℝ → ℝ) {ξ₀ ξ₁ ξ₂ : ℝ}
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₁ ξ₀ ξ₂ = divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  rw [divDiff2_eq_sum_fractions ψ h₀₁.symm h₁₂ h₀₂, divDiff2_eq_sum_fractions ψ h₀₁ h₀₂ h₁₂]
  ring

/-- Symmetry of the second divided difference under swapping the last two points. -/
theorem divDiff2_swap_second_third (ψ : ℝ → ℝ) {ξ₀ ξ₁ ξ₂ : ℝ}
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₀ ξ₂ ξ₁ = divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  rw [divDiff2_eq_sum_fractions ψ h₀₂ h₀₁ h₁₂.symm, divDiff2_eq_sum_fractions ψ h₀₁ h₀₂ h₁₂]
  ring

/-- Cyclic permutation invariance of the second divided difference:
$\psi[\xi_1, \xi_2, \xi_0] = \psi[\xi_0, \xi_1, \xi_2]$. -/
theorem divDiff2_rotate_left (ψ : ℝ → ℝ) {ξ₀ ξ₁ ξ₂ : ℝ}
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₁ ξ₂ ξ₀ = divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  rw [divDiff2_eq_sum_fractions ψ h₁₂ h₀₁.symm h₀₂.symm, divDiff2_eq_sum_fractions ψ h₀₁ h₀₂ h₁₂]
  ring

/-- Inverse cyclic permutation invariance of the second divided difference:
$\psi[\xi_2, \xi_0, \xi_1] = \psi[\xi_0, \xi_1, \xi_2]$. -/
theorem divDiff2_rotate_right (ψ : ℝ → ℝ) {ξ₀ ξ₁ ξ₂ : ℝ}
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₂ ξ₀ ξ₁ = divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  rw [divDiff2_eq_sum_fractions ψ h₀₂.symm h₁₂.symm h₀₁, divDiff2_eq_sum_fractions ψ h₀₁ h₀₂ h₁₂]
  ring

/-- Linear scaling of the argument in the second divided difference:
$(\psi(T \cdot))[\xi_0, \xi_1, \xi_2] = T^2 \psi[T \xi_0, T \xi_1, T \xi_2]$. -/
theorem divDiff2_comp_mul_left (ψ : ℝ → ℝ) (T ξ₀ ξ₁ ξ₂ : ℝ) :
    divDiff2 (fun s ↦ ψ (T * s)) ξ₀ ξ₁ ξ₂ =
      T ^ 2 * divDiff2 ψ (T * ξ₀) (T * ξ₁) (T * ξ₂) := by
  rcases eq_or_ne T 0 with rfl | hT
  · simp
  · simp only [divDiff2_def, divDiff1_comp_mul_left]
    rw [← mul_sub (T : ℝ), ← mul_sub (T : ℝ) ξ₂ ξ₀, ← div_div, sq, mul_assoc, ← mul_div_assoc,
      mul_div_cancel₀ _ hT, mul_div_assoc]

/-! ### Mean Value Theorem Sign Lemmas for Divided Differences on $(-\infty, 0)$ -/

/-- Lagrange Mean Value Theorem for the first divided difference on $(-\infty, 0)$:
if $\psi$ is differentiable at every point of $(-\infty, 0)$, then for any $\xi_0 < \xi_1 < 0$
there exists $c \in (\xi_0, \xi_1)$ such that $\psi'(c) = \psi[\xi_0, \xi_1]$. -/
theorem exists_deriv_eq_divDiff1_of_lt {ψ : ℝ → ℝ}
    (hψ : ∀ s < 0, DifferentiableAt ℝ ψ s) {ξ₀ ξ₁ : ℝ} (h₀₁ : ξ₀ < ξ₁) (h₁ : ξ₁ < 0) :
    ∃ c ∈ Set.Ioo ξ₀ ξ₁, deriv ψ c = divDiff1 ψ ξ₀ ξ₁ := by
  have hcont : ContinuousOn ψ (Set.Icc ξ₀ ξ₁) := fun x hx ↦
    (hψ x (hx.2.trans_lt h₁)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ ψ (Set.Ioo ξ₀ ξ₁) := fun x hx ↦
    (hψ x (hx.2.trans h₁)).differentiableWithinAt
  exact exists_deriv_eq_slope ψ h₀₁ hcont hdiff

/-- If $\psi'(s) > 0$ for all $s < 0$, then $\psi[\xi_0, \xi_1] > 0$ for all distinct
$\xi_0, \xi_1 < 0$. -/
theorem divDiff1_pos_of_deriv_pos {ψ : ℝ → ℝ} (hψ' : ∀ s < 0, 0 < deriv ψ s)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ < 0) (h₁ : ξ₁ < 0) (h₀₁ : ξ₀ ≠ ξ₁) :
    0 < divDiff1 ψ ξ₀ ξ₁ := by
  have hdiff : ∀ s < 0, DifferentiableAt ℝ ψ s := fun s hs ↦
    differentiableAt_of_deriv_ne_zero (hψ' s hs).ne'
  rcases h₀₁.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_divDiff1_of_lt hdiff hlt h₁
    exact hce ▸ hψ' c (hc.2.trans h₁)
  · rw [divDiff1_comm]
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_divDiff1_of_lt hdiff hgt h₀
    exact hce ▸ hψ' c (hc.2.trans h₀)

/-- If $\psi'(s) < 0$ for all $s < 0$, then $\psi[\xi_0, \xi_1] < 0$ for all distinct
$\xi_0, \xi_1 < 0$. -/
theorem divDiff1_neg_of_deriv_neg {ψ : ℝ → ℝ} (hψ' : ∀ s < 0, deriv ψ s < 0)
    {ξ₀ ξ₁ : ℝ} (h₀ : ξ₀ < 0) (h₁ : ξ₁ < 0) (h₀₁ : ξ₀ ≠ ξ₁) :
    divDiff1 ψ ξ₀ ξ₁ < 0 := by
  have hdiff : ∀ s < 0, DifferentiableAt ℝ ψ s := fun s hs ↦
    differentiableAt_of_deriv_ne_zero (hψ' s hs).ne
  rcases h₀₁.lt_or_gt with hlt | hgt
  · obtain ⟨c, hc, hce⟩ := exists_deriv_eq_divDiff1_of_lt hdiff hlt h₁
    exact hce ▸ hψ' c (hc.2.trans h₁)
  · rw [divDiff1_comm]
    obtain ⟨c, hc, hce⟩ := exists_deriv_eq_divDiff1_of_lt hdiff hgt h₀
    exact hce ▸ hψ' c (hc.2.trans h₀)

private lemma divDiff2_pos_of_lt {ψ : ℝ → ℝ}
    (hψ : ∀ s < 0, DifferentiableAt ℝ ψ s) (hψ'' : ∀ s < 0, 0 < deriv (deriv ψ) s)
    {ξ₀ ξ₁ ξ₂ : ℝ} (h₀₁ : ξ₀ < ξ₁) (h₁₂ : ξ₁ < ξ₂) (h₂ : ξ₂ < 0) :
    0 < divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  obtain ⟨c₁, hc₁, hc₁e⟩ := exists_deriv_eq_divDiff1_of_lt hψ h₀₁ (h₁₂.trans h₂)
  obtain ⟨c₂, hc₂, hc₂e⟩ := exists_deriv_eq_divDiff1_of_lt hψ h₁₂ h₂
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc₂_neg : c₂ < 0 := hc₂.2.trans h₂
  have hdiff' : ∀ s < 0, DifferentiableAt ℝ (deriv ψ) s := fun s hs ↦
    differentiableAt_of_deriv_ne_zero (hψ'' s hs).ne'
  obtain ⟨d, hd, hde⟩ := exists_deriv_eq_divDiff1_of_lt hdiff' hc₁₂ hc₂_neg
  have hd_pos : 0 < divDiff1 (deriv ψ) c₁ c₂ := hde ▸ hψ'' d (hd.2.trans hc₂_neg)
  rw [divDiff1_apply, div_pos_iff_of_pos_right (sub_pos.mpr hc₁₂)] at hd_pos
  rw [divDiff2_def, ← hc₁e, ← hc₂e]
  exact div_pos hd_pos (sub_pos.mpr (h₀₁.trans h₁₂))

/-- If $\psi$ is differentiable on $(-\infty, 0)$ and $\psi''(s) > 0$ for all $s < 0$, then
$\psi[\xi_0, \xi_1, \xi_2] > 0$ for all pairwise distinct $\xi_0, \xi_1, \xi_2 < 0$. -/
theorem divDiff2_pos_of_deriv_deriv_pos {ψ : ℝ → ℝ}
    (hψ : ∀ s < 0, DifferentiableAt ℝ ψ s) (hψ'' : ∀ s < 0, 0 < deriv (deriv ψ) s)
    {ξ₀ ξ₁ ξ₂ : ℝ} (h₀ : ξ₀ < 0) (h₁ : ξ₁ < 0) (h₂ : ξ₂ < 0)
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    0 < divDiff2 ψ ξ₀ ξ₁ ξ₂ := by
  rcases h₀₁.lt_or_gt with h01 | h10
  · rcases h₁₂.lt_or_gt with h12 | h21
    · exact divDiff2_pos_of_lt hψ hψ'' h01 h12 h₂
    · rcases h₀₂.lt_or_gt with h02 | h20
      · rw [← divDiff2_swap_second_third ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_pos_of_lt hψ hψ'' h02 h21 h₁
      · rw [← divDiff2_rotate_right ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_pos_of_lt hψ hψ'' h20 h01 h₁
  · rcases h₀₂.lt_or_gt with h02 | h20
    · rw [← divDiff2_swap_first_second ψ h₀₁ h₀₂ h₁₂]
      exact divDiff2_pos_of_lt hψ hψ'' h10 h02 h₂
    · rcases h₁₂.lt_or_gt with h12 | h21
      · rw [← divDiff2_rotate_left ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_pos_of_lt hψ hψ'' h12 h20 h₀
      · rw [← divDiff2_swap_first_third ψ ξ₀ ξ₁ ξ₂]
        exact divDiff2_pos_of_lt hψ hψ'' h21 h10 h₀

private lemma divDiff2_neg_of_lt {ψ : ℝ → ℝ}
    (hψ : ∀ s < 0, DifferentiableAt ℝ ψ s) (hψ'' : ∀ s < 0, deriv (deriv ψ) s < 0)
    {ξ₀ ξ₁ ξ₂ : ℝ} (h₀₁ : ξ₀ < ξ₁) (h₁₂ : ξ₁ < ξ₂) (h₂ : ξ₂ < 0) :
    divDiff2 ψ ξ₀ ξ₁ ξ₂ < 0 := by
  obtain ⟨c₁, hc₁, hc₁e⟩ := exists_deriv_eq_divDiff1_of_lt hψ h₀₁ (h₁₂.trans h₂)
  obtain ⟨c₂, hc₂, hc₂e⟩ := exists_deriv_eq_divDiff1_of_lt hψ h₁₂ h₂
  have hc₁₂ : c₁ < c₂ := hc₁.2.trans hc₂.1
  have hc₂_neg : c₂ < 0 := hc₂.2.trans h₂
  have hdiff' : ∀ s < 0, DifferentiableAt ℝ (deriv ψ) s := fun s hs ↦
    differentiableAt_of_deriv_ne_zero (hψ'' s hs).ne
  obtain ⟨d, hd, hde⟩ := exists_deriv_eq_divDiff1_of_lt hdiff' hc₁₂ hc₂_neg
  have hd_neg : divDiff1 (deriv ψ) c₁ c₂ < 0 := hde ▸ hψ'' d (hd.2.trans hc₂_neg)
  rw [divDiff1_apply, div_neg_iff] at hd_neg
  have hnum_neg : deriv ψ c₂ - deriv ψ c₁ < 0 := by
    rcases hd_neg with ⟨_, h⟩ | ⟨h, _⟩
    · linarith [sub_pos.mpr hc₁₂]
    · exact h
  rw [divDiff2_def, ← hc₁e, ← hc₂e]
  exact div_neg_of_neg_of_pos hnum_neg (sub_pos.mpr (h₀₁.trans h₁₂))

/-- If $\psi$ is differentiable on $(-\infty, 0)$ and $\psi''(s) < 0$ for all $s < 0$, then
$\psi[\xi_0, \xi_1, \xi_2] < 0$ for all pairwise distinct $\xi_0, \xi_1, \xi_2 < 0$. -/
theorem divDiff2_neg_of_deriv_deriv_neg {ψ : ℝ → ℝ}
    (hψ : ∀ s < 0, DifferentiableAt ℝ ψ s) (hψ'' : ∀ s < 0, deriv (deriv ψ) s < 0)
    {ξ₀ ξ₁ ξ₂ : ℝ} (h₀ : ξ₀ < 0) (h₁ : ξ₁ < 0) (h₂ : ξ₂ < 0)
    (h₀₁ : ξ₀ ≠ ξ₁) (h₀₂ : ξ₀ ≠ ξ₂) (h₁₂ : ξ₁ ≠ ξ₂) :
    divDiff2 ψ ξ₀ ξ₁ ξ₂ < 0 := by
  rcases h₀₁.lt_or_gt with h01 | h10
  · rcases h₁₂.lt_or_gt with h12 | h21
    · exact divDiff2_neg_of_lt hψ hψ'' h01 h12 h₂
    · rcases h₀₂.lt_or_gt with h02 | h20
      · rw [← divDiff2_swap_second_third ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_neg_of_lt hψ hψ'' h02 h21 h₁
      · rw [← divDiff2_rotate_right ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_neg_of_lt hψ hψ'' h20 h01 h₁
  · rcases h₀₂.lt_or_gt with h02 | h20
    · rw [← divDiff2_swap_first_second ψ h₀₁ h₀₂ h₁₂]
      exact divDiff2_neg_of_lt hψ hψ'' h10 h02 h₂
    · rcases h₁₂.lt_or_gt with h12 | h21
      · rw [← divDiff2_rotate_left ψ h₀₁ h₀₂ h₁₂]
        exact divDiff2_neg_of_lt hψ hψ'' h12 h20 h₀
      · rw [← divDiff2_swap_first_third ψ ξ₀ ξ₁ ξ₂]
        exact divDiff2_neg_of_lt hψ hψ'' h21 h10 h₀

/-! ### Third-Order Positive Cascade System -/

/-- A third-order positive linear time-invariant cascade system, parameterized by distinct
positive pole rates $a_1, a_2, a_3 > 0$ and positive inter-stage coupling gains $g_1, g_2 > 0$. -/
@[ext]
structure CascadeSystem where
  /-- Decay rate $a_1 > 0$ of the first stage. -/
  a₁ : ℝ
  /-- Decay rate $a_2 > 0$ of the second stage. -/
  a₂ : ℝ
  /-- Decay rate $a_3 > 0$ of the third stage. -/
  a₃ : ℝ
  /-- Coupling gain $g_1 > 0$ from the first stage to the second stage. -/
  g₁ : ℝ
  /-- Coupling gain $g_2 > 0$ from the second stage to the third stage. -/
  g₂ : ℝ
  /-- Positivity of the first decay rate: $a_1 > 0$. -/
  a₁_pos : 0 < a₁
  /-- Positivity of the second decay rate: $a_2 > 0$. -/
  a₂_pos : 0 < a₂
  /-- Positivity of the third decay rate: $a_3 > 0$. -/
  a₃_pos : 0 < a₃
  /-- Distinctness of the first and second decay rates: $a_1 \ne a_2$. -/
  a₁_ne_a₂ : a₁ ≠ a₂
  /-- Distinctness of the first and third decay rates: $a_1 \ne a_3$. -/
  a₁_ne_a₃ : a₁ ≠ a₃
  /-- Distinctness of the second and third decay rates: $a_2 \ne a_3$. -/
  a₂_ne_a₃ : a₂ ≠ a₃
  /-- Positivity of the first coupling gain: $g_1 > 0$. -/
  g₁_pos : 0 < g₁
  /-- Positivity of the second coupling gain: $g_2 > 0$. -/
  g₂_pos : 0 < g₂

/-- Canonical benchmark instance of `CascadeSystem` with $a_1 = 1$, $a_2 = 4$, $a_3 = 10$,
$g_1 = 1$, and $g_2 = 40$ (corresponding to the normalized pharmacokinetic cohort rates
$v_1 = 1$, $v_2 = 4$, $v_3 = 10$ at unit scale $\alpha = 1$). -/
def exampleCascadeSystem : CascadeSystem :=
  { a₁ := 1, a₂ := 4, a₃ := 10, g₁ := 1, g₂ := 40
    a₁_pos := by norm_num, a₂_pos := by norm_num, a₃_pos := by norm_num
    a₁_ne_a₂ := by norm_num, a₁_ne_a₃ := by norm_num, a₂_ne_a₃ := by norm_num
    g₁_pos := by norm_num, g₂_pos := by norm_num }

/-- `CascadeSystem` is inhabited by `exampleCascadeSystem`. -/
instance instInhabitedCascadeSystem : Inhabited CascadeSystem := ⟨exampleCascadeSystem⟩

namespace CascadeSystem

variable (sys : CascadeSystem)

/-- The vector of negative real poles $(-a_1, -a_2, -a_3)$ of the cascade system. -/
def poles : Fin 3 → ℝ := ![-sys.a₁, -sys.a₂, -sys.a₃]

theorem poles_def : sys.poles = ![-sys.a₁, -sys.a₂, -sys.a₃] := by rfl

@[simp, grind =] theorem poles_zero : sys.poles 0 = -sys.a₁ := by rfl
@[simp, grind =] theorem poles_one : sys.poles 1 = -sys.a₂ := by rfl
@[simp, grind =] theorem poles_two : sys.poles 2 = -sys.a₃ := by rfl

/-- Every pole $-a_i$ of `sys` is strictly negative. -/
theorem poles_neg (i : Fin 3) : sys.poles i < 0 := by
  fin_cases i <;> simp [sys.a₁_pos, sys.a₂_pos, sys.a₃_pos]

/-- The poles $(-a_1, -a_2, -a_3)$ of `sys` are pairwise distinct. -/
theorem poles_injective : Function.Injective sys.poles := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    simp_all [sys.a₁_ne_a₂, sys.a₁_ne_a₃, sys.a₂_ne_a₃,
      sys.a₁_ne_a₂.symm, sys.a₁_ne_a₃.symm, sys.a₂_ne_a₃.symm]

/-- The lower-bidiagonal state matrix
$$A = \begin{bmatrix} -a_1 & 0 & 0 \\ g_1 & -a_2 & 0 \\ 0 & g_2 & -a_3 \end{bmatrix}$$
of the third-order cascade system. -/
def A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![-sys.a₁, 0, 0], ![sys.g₁, -sys.a₂, 0], ![0, sys.g₂, -sys.a₃]]

theorem A_def :
    sys.A = Matrix.of ![![-sys.a₁, 0, 0], ![sys.g₁, -sys.a₂, 0], ![0, sys.g₂, -sys.a₃]] := by rfl

@[simp, grind =]
theorem A_apply (i j : Fin 3) :
    sys.A i j = (![![-sys.a₁, 0, 0], ![sys.g₁, -sys.a₂, 0], ![0, sys.g₂, -sys.a₃]] :
      Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- The state matrix `sys.A` is Metzler: all off-diagonal entries are nonnegative. -/
theorem A_metzler {i j : Fin 3} (hij : i ≠ j) : 0 ≤ sys.A i j := by
  fin_cases i <;> fin_cases j <;> simp_all [sys.g₁_pos.le, sys.g₂_pos.le]

/-- The input vector $B = [1, 0, 0]^\top$ of the cascade system. -/
def B (_ : CascadeSystem) : Fin 3 → ℝ := ![1, 0, 0]

theorem B_def : sys.B = ![1, 0, 0] := by rfl

@[simp, grind =] theorem B_zero : sys.B 0 = 1 := by rfl
@[simp, grind =] theorem B_one : sys.B 1 = 0 := by rfl
@[simp, grind =] theorem B_two : sys.B 2 = 0 := by rfl

/-- All coordinates of `sys.B` are nonnegative. -/
theorem B_nonneg (i : Fin 3) : 0 ≤ sys.B i := by fin_cases i <;> simp

/-- The $3 \times 1$ input matrix corresponding to `sys.B`. -/
def BMat : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ sys.B i

theorem BMat_def : sys.BMat = Matrix.of fun i _ ↦ sys.B i := by rfl

@[simp, grind =]
theorem BMat_apply (i : Fin 3) (j : Fin 1) : sys.BMat i j = sys.B i := by rfl

/-- The output row vector $C = [0, 0, 1]$ of the cascade system. -/
def C (_ : CascadeSystem) : Fin 3 → ℝ := ![0, 0, 1]

theorem C_def : sys.C = ![0, 0, 1] := by rfl

@[simp, grind =] theorem C_zero : sys.C 0 = 0 := by rfl
@[simp, grind =] theorem C_one : sys.C 1 = 0 := by rfl
@[simp, grind =] theorem C_two : sys.C 2 = 1 := by rfl

/-- The $1 \times 3$ output matrix corresponding to `sys.C`. -/
def CMat : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ j ↦ sys.C j

theorem CMat_def : sys.CMat = Matrix.of fun _ j ↦ sys.C j := by rfl

@[simp, grind =]
theorem CMat_apply (i : Fin 1) (j : Fin 3) : sys.CMat i j = sys.C j := by rfl

/-- Scalar output $y = C x = x_3$ of the cascade system at state $x \in \mathbb{R}^3$. -/
def output (x : Fin 3 → ℝ) : ℝ := dotProduct sys.C x

theorem output_def (x : Fin 3 → ℝ) : sys.output x = dotProduct sys.C x := by rfl

@[simp, grind =]
theorem output_apply (x : Fin 3 → ℝ) : sys.output x = x 2 := by
  simp [output, C, dotProduct, Fin.sum_univ_three]

@[grind =]
theorem output_add (x y : Fin 3 → ℝ) : sys.output (x + y) = sys.output x + sys.output y := by simp
@[grind =]
theorem output_sub (x y : Fin 3 → ℝ) : sys.output (x - y) = sys.output x - sys.output y := by simp
@[grind =]
theorem output_smul (c : ℝ) (x : Fin 3 → ℝ) : sys.output (c • x) = c * sys.output x := by simp

/-- First Markov parameter identity: $C B = 0$. -/
@[simp, grind =]
theorem dotProduct_C_B : dotProduct sys.C sys.B = 0 := by
  simp [C, B, dotProduct, Fin.sum_univ_three]

@[grind =] theorem output_B : sys.output sys.B = 0 := by simp

/-- Second Markov parameter identity: $C A B = 0$. -/
@[simp, grind =]
theorem dotProduct_C_A_mulVec_B : dotProduct sys.C (sys.A.mulVec sys.B) = 0 := by
  simp [C, A, B, dotProduct, mulVec, Fin.sum_univ_three]

@[grind =]
theorem output_A_mulVec_B : sys.output (sys.A.mulVec sys.B) = 0 := by
  rw [output_def, dotProduct_C_A_mulVec_B]

/-- Third Markov parameter identity: $C A^2 B = g_1 g_2$. -/
@[simp, grind =]
theorem dotProduct_C_A_sq_mulVec_B :
    dotProduct sys.C ((sys.A * sys.A).mulVec sys.B) = sys.g₁ * sys.g₂ := by
  simp [C, A, B, dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_three, mul_comm]

@[grind =]
theorem output_A_sq_mulVec_B :
    sys.output ((sys.A * sys.A).mulVec sys.B) = sys.g₁ * sys.g₂ := by
  rw [output_def, dotProduct_C_A_sq_mulVec_B]

/-! ### Explicit Diagonalization and Opitz Formula for Functions of $A$ -/

/-- The unit lower-triangular eigenvector matrix $U$ diagonalizing `sys.A`:
$$U = \begin{bmatrix} 1 & 0 & 0 \\ \frac{g_1}{a_2 - a_1} & 1 & 0 \\
\frac{g_1 g_2}{(a_2 - a_1)(a_3 - a_1)} & \frac{g_2}{a_3 - a_2} & 1 \end{bmatrix}.$$ -/
def eigenMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0],
    ![sys.g₁ / (sys.a₂ - sys.a₁), 1, 0],
    ![sys.g₁ * sys.g₂ / ((sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)),
      sys.g₂ / (sys.a₃ - sys.a₂), 1]]

theorem eigenMatrix_def :
    sys.eigenMatrix = Matrix.of ![![1, 0, 0],
      ![sys.g₁ / (sys.a₂ - sys.a₁), 1, 0],
      ![sys.g₁ * sys.g₂ / ((sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)),
        sys.g₂ / (sys.a₃ - sys.a₂), 1]] := by rfl

/-- The explicit two-sided inverse $V = U^{-1}$ of `sys.eigenMatrix`:
$$V = \begin{bmatrix} 1 & 0 & 0 \\ -\frac{g_1}{a_2 - a_1} & 1 & 0 \\
\frac{g_1 g_2}{(a_3 - a_1)(a_3 - a_2)} & -\frac{g_2}{a_3 - a_2} & 1 \end{bmatrix}.$$ -/
def eigenMatrixInv : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 0],
    ![-(sys.g₁ / (sys.a₂ - sys.a₁)), 1, 0],
    ![sys.g₁ * sys.g₂ / ((sys.a₃ - sys.a₁) * (sys.a₃ - sys.a₂)),
      -(sys.g₂ / (sys.a₃ - sys.a₂)), 1]]

theorem eigenMatrixInv_def :
    sys.eigenMatrixInv = Matrix.of ![![1, 0, 0],
      ![-(sys.g₁ / (sys.a₂ - sys.a₁)), 1, 0],
      ![sys.g₁ * sys.g₂ / ((sys.a₃ - sys.a₁) * (sys.a₃ - sys.a₂)),
        -(sys.g₂ / (sys.a₃ - sys.a₂)), 1]] := by rfl

/-- Right-inverse identity $U V = I$ for the eigenvector matrix. -/
@[simp, grind =]
theorem eigenMatrix_mul_eigenMatrixInv :
    sys.eigenMatrix * sys.eigenMatrixInv = 1 := by
  have h₂₁ : sys.a₂ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂.symm
  have h₃₁ : sys.a₃ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃.symm
  have h₃₂ : sys.a₃ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenMatrix, eigenMatrixInv, Matrix.mul_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- Left-inverse identity $V U = I$ for the eigenvector matrix. -/
@[simp, grind =]
theorem eigenMatrixInv_mul_eigenMatrix :
    sys.eigenMatrixInv * sys.eigenMatrix = 1 := by
  have h₂₁ : sys.a₂ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂.symm
  have h₃₁ : sys.a₃ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃.symm
  have h₃₂ : sys.a₃ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenMatrix, eigenMatrixInv, Matrix.mul_apply, Fin.sum_univ_three]
  field_simp
  ring

/-- The eigenvector matrix `sys.eigenMatrix` packaged as a unit in `(Matrix (Fin 3) (Fin 3) ℝ)ˣ`. -/
def eigenUnits : (Matrix (Fin 3) (Fin 3) ℝ)ˣ where
  val := sys.eigenMatrix
  inv := sys.eigenMatrixInv
  val_inv := sys.eigenMatrix_mul_eigenMatrixInv
  inv_val := sys.eigenMatrixInv_mul_eigenMatrix

@[simp, grind =]
theorem coe_eigenUnits : (sys.eigenUnits : Matrix (Fin 3) (Fin 3) ℝ) = sys.eigenMatrix := by rfl

@[grind =]
theorem coe_eigenUnits_inv :
    (↑sys.eigenUnits⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) = sys.eigenMatrixInv := by rfl

/-- The lower-triangular Opitz matrix associated with a scalar function
$\psi : \mathbb{R} \to \mathbb{R}$ evaluated at the poles $(-a_1, -a_2, -a_3)$ of `sys`:
$$\begin{bmatrix} \psi(-a_1) & 0 & 0 \\ g_1 \psi[-a_1, -a_2] & \psi(-a_2) & 0 \\
g_1 g_2 \psi[-a_1, -a_2, -a_3] & g_2 \psi[-a_2, -a_3] & \psi(-a_3) \end{bmatrix}.$$ -/
def opitzMatrix (ψ : ℝ → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![ψ (-sys.a₁), 0, 0],
    ![sys.g₁ * divDiff1 ψ (-sys.a₁) (-sys.a₂), ψ (-sys.a₂), 0],
    ![sys.g₁ * sys.g₂ * divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃),
      sys.g₂ * divDiff1 ψ (-sys.a₂) (-sys.a₃), ψ (-sys.a₃)]]

theorem opitzMatrix_def (ψ : ℝ → ℝ) :
    sys.opitzMatrix ψ = Matrix.of ![![ψ (-sys.a₁), 0, 0],
      ![sys.g₁ * divDiff1 ψ (-sys.a₁) (-sys.a₂), ψ (-sys.a₂), 0],
      ![sys.g₁ * sys.g₂ * divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃),
        sys.g₂ * divDiff1 ψ (-sys.a₂) (-sys.a₃), ψ (-sys.a₃)]] := by rfl

@[simp, grind =]
theorem opitzMatrix_apply (ψ : ℝ → ℝ) (i j : Fin 3) :
    sys.opitzMatrix ψ i j = (![![ψ (-sys.a₁), 0, 0],
      ![sys.g₁ * divDiff1 ψ (-sys.a₁) (-sys.a₂), ψ (-sys.a₂), 0],
      ![sys.g₁ * sys.g₂ * divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃),
        sys.g₂ * divDiff1 ψ (-sys.a₂) (-sys.a₃), ψ (-sys.a₃)]] :
          Fin 3 → Fin 3 → ℝ) i j := by rfl

/-- Multiplying `sys.opitzMatrix ψ` by `sys.B` extracts the first column of the Opitz matrix. -/
@[simp, grind =]
theorem opitzMatrix_mulVec_B (ψ : ℝ → ℝ) :
    (sys.opitzMatrix ψ).mulVec sys.B =
      ![ψ (-sys.a₁),
        sys.g₁ * divDiff1 ψ (-sys.a₁) (-sys.a₂),
        sys.g₁ * sys.g₂ * divDiff2 ψ (-sys.a₁) (-sys.a₂) (-sys.a₃)] := by
  ext i
  rw [B_def]
  fin_cases i <;> simp [opitzMatrix, mulVec]

/-- General Opitz similarity formula: for any scalar function $\psi : \mathbb{R} \to \mathbb{R}$,
conjugating $\mathrm{diag}(\psi(-a_1), \psi(-a_2), \psi(-a_3))$ by $U$ and $V = U^{-1}$ yields
`sys.opitzMatrix ψ`. -/
theorem eigenMatrix_mul_diagonal_mul_eigenMatrixInv (ψ : ℝ → ℝ) :
    sys.eigenMatrix * Matrix.diagonal (fun i ↦ ψ (sys.poles i)) * sys.eigenMatrixInv =
      sys.opitzMatrix ψ := by
  have h₂₁ : sys.a₂ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂.symm
  have h₃₁ : sys.a₃ - sys.a₁ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃.symm
  have h₃₂ : sys.a₃ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃.symm
  have h₁₂ : sys.a₁ - sys.a₂ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₂
  have h₁₃ : sys.a₁ - sys.a₃ ≠ 0 := sub_ne_zero.mpr sys.a₁_ne_a₃
  have h₂₃ : sys.a₂ - sys.a₃ ≠ 0 := sub_ne_zero.mpr sys.a₂_ne_a₃
  have h₁₂' : -sys.a₂ + sys.a₁ ≠ 0 := fun h ↦ sys.a₁_ne_a₂ (by linarith)
  have h₁₃' : -sys.a₃ + sys.a₁ ≠ 0 := fun h ↦ sys.a₁_ne_a₃ (by linarith)
  have h₂₃' : -sys.a₃ + sys.a₂ ≠ 0 := fun h ↦ sys.a₂_ne_a₃ (by linarith)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eigenMatrix, eigenMatrixInv, opitzMatrix, poles, Matrix.mul_apply,
      vecMul, dotProduct, Fin.sum_univ_three] <;>
    field_simp <;> ring

/-- Inverse Opitz similarity formula: $V \cdot \mathrm{opitzMatrix}(\psi) \cdot U =
\mathrm{diag}(\psi(-a_1), \psi(-a_2), \psi(-a_3))$. -/
theorem eigenMatrixInv_mul_opitzMatrix_mul_eigenMatrix (ψ : ℝ → ℝ) :
    sys.eigenMatrixInv * sys.opitzMatrix ψ * sys.eigenMatrix =
      Matrix.diagonal (fun i ↦ ψ (sys.poles i)) := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ]
  calc
    sys.eigenMatrixInv *
        (sys.eigenMatrix * Matrix.diagonal (fun i ↦ ψ (sys.poles i)) * sys.eigenMatrixInv) *
        sys.eigenMatrix
      = (sys.eigenMatrixInv * sys.eigenMatrix) *
          Matrix.diagonal (fun i ↦ ψ (sys.poles i)) *
          (sys.eigenMatrixInv * sys.eigenMatrix) := by noncomm_ring
    _ = Matrix.diagonal (fun i ↦ ψ (sys.poles i)) := by
          simp [sys.eigenMatrixInv_mul_eigenMatrix]

/-- Two functions that agree at the three poles of `sys` have the same Opitz matrix. -/
theorem opitzMatrix_congr {ψ₁ ψ₂ : ℝ → ℝ}
    (h : ∀ i : Fin 3, ψ₁ (sys.poles i) = ψ₂ (sys.poles i)) :
    sys.opitzMatrix ψ₁ = sys.opitzMatrix ψ₂ := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₁,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₂]
  congr 2
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [h i]
  · simp [Matrix.diagonal_apply_ne _ hij]

/-- The Opitz matrix of the constant function $1$ is the identity matrix. -/
@[simp, grind =]
theorem opitzMatrix_one : sys.opitzMatrix (fun _ ↦ 1) = 1 := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv (fun _ ↦ 1), Matrix.diagonal_one, mul_one,
    sys.eigenMatrix_mul_eigenMatrixInv]

/-- The Opitz matrix map preserves addition. -/
theorem opitzMatrix_add (ψ₁ ψ₂ : ℝ → ℝ) :
    sys.opitzMatrix (fun s ↦ ψ₁ s + ψ₂ s) = sys.opitzMatrix ψ₁ + sys.opitzMatrix ψ₂ := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₁,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₂]
  have hdiag :
      Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i) + ψ₂ (sys.poles i)) =
        Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i)) +
          Matrix.diagonal (fun i ↦ ψ₂ (sys.poles i)) :=
    (Matrix.diagonal_add _ _).symm
  rw [hdiag]
  noncomm_ring

/-- The Opitz matrix map preserves subtraction. -/
theorem opitzMatrix_sub (ψ₁ ψ₂ : ℝ → ℝ) :
    sys.opitzMatrix (fun s ↦ ψ₁ s - ψ₂ s) = sys.opitzMatrix ψ₁ - sys.opitzMatrix ψ₂ := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₁,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₂]
  have hdiag :
      Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i) - ψ₂ (sys.poles i)) =
        Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i)) -
          Matrix.diagonal (fun i ↦ ψ₂ (sys.poles i)) :=
    (Matrix.diagonal_sub _ _).symm
  rw [hdiag]
  noncomm_ring

/-- The Opitz matrix map preserves scalar multiplication. -/
theorem opitzMatrix_smul (c : ℝ) (ψ : ℝ → ℝ) :
    sys.opitzMatrix (fun s ↦ c * ψ s) = c • sys.opitzMatrix ψ := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ]
  have hdiag :
      Matrix.diagonal (fun i ↦ c * ψ (sys.poles i)) =
        c • Matrix.diagonal (fun i ↦ ψ (sys.poles i)) := by
    ext i j
    simp [Matrix.diagonal_apply]
  rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]

/-- The Opitz matrix map is multiplicative:
$\mathrm{opitzMatrix}(\psi_1 \cdot \psi_2) =
\mathrm{opitzMatrix}(\psi_1) \cdot \mathrm{opitzMatrix}(\psi_2)$. -/
theorem opitzMatrix_mul (ψ₁ ψ₂ : ℝ → ℝ) :
    sys.opitzMatrix (fun s ↦ ψ₁ s * ψ₂ s) = sys.opitzMatrix ψ₁ * sys.opitzMatrix ψ₂ := by
  rw [← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₁,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv ψ₂]
  have hdiag :
      Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i) * ψ₂ (sys.poles i)) =
        Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i)) *
          Matrix.diagonal (fun i ↦ ψ₂ (sys.poles i)) :=
    (Matrix.diagonal_mul_diagonal _ _).symm
  calc
    sys.eigenMatrix * Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i) * ψ₂ (sys.poles i)) *
        sys.eigenMatrixInv
      = sys.eigenMatrix *
          (Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i)) *
            (sys.eigenMatrixInv * sys.eigenMatrix) *
            Matrix.diagonal (fun i ↦ ψ₂ (sys.poles i))) *
          sys.eigenMatrixInv := by
          rw [sys.eigenMatrixInv_mul_eigenMatrix, mul_one, hdiag]
    _ = (sys.eigenMatrix * Matrix.diagonal (fun i ↦ ψ₁ (sys.poles i)) * sys.eigenMatrixInv) *
          (sys.eigenMatrix * Matrix.diagonal (fun i ↦ ψ₂ (sys.poles i)) * sys.eigenMatrixInv) := by
          noncomm_ring

/-- Any two Opitz matrices of `sys` commute. -/
theorem opitzMatrix_comm (ψ₁ ψ₂ : ℝ → ℝ) :
    Commute (sys.opitzMatrix ψ₁) (sys.opitzMatrix ψ₂) := by
  rw [Commute, SemiconjBy, ← sys.opitzMatrix_mul, ← sys.opitzMatrix_mul]
  congr 1
  ext s
  exact mul_comm (ψ₁ s) (ψ₂ s)

/-- If $\psi(-a_i) \ne 0$ for all $i \in \{1, 2, 3\}$, then `sys.opitzMatrix ψ` is invertible
with inverse `sys.opitzMatrix (fun s ↦ (ψ s)⁻¹)`. -/
theorem isUnit_opitzMatrix {ψ : ℝ → ℝ} (hψ : ∀ i : Fin 3, ψ (sys.poles i) ≠ 0) :
    IsUnit (sys.opitzMatrix ψ) := by
  have hmul : sys.opitzMatrix ψ * sys.opitzMatrix (fun s ↦ (ψ s)⁻¹) = 1 := by
    rw [← sys.opitzMatrix_mul, ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv]
    have hdiag : Matrix.diagonal (fun i ↦ ψ (sys.poles i) * (ψ (sys.poles i))⁻¹) = 1 := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [hψ i]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, mul_one, sys.eigenMatrix_mul_eigenMatrixInv]
  have hmul' : sys.opitzMatrix (fun s ↦ (ψ s)⁻¹) * sys.opitzMatrix ψ = 1 := by
    rw [← (sys.opitzMatrix_comm ψ _).eq, hmul]
  exact ⟨⟨sys.opitzMatrix ψ, sys.opitzMatrix (fun s ↦ (ψ s)⁻¹), hmul, hmul'⟩, rfl⟩

/-- Explicit matrix inverse of `sys.opitzMatrix ψ` when $\psi$ is nonzero at the poles of `sys`. -/
theorem opitzMatrix_inv {ψ : ℝ → ℝ} (hψ : ∀ i : Fin 3, ψ (sys.poles i) ≠ 0) :
    (sys.opitzMatrix ψ)⁻¹ = sys.opitzMatrix (fun s ↦ (ψ s)⁻¹) := by
  have hmul : sys.opitzMatrix ψ * sys.opitzMatrix (fun s ↦ (ψ s)⁻¹) = 1 := by
    rw [← sys.opitzMatrix_mul, ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv]
    have hdiag : Matrix.diagonal (fun i ↦ ψ (sys.poles i) * (ψ (sys.poles i))⁻¹) = 1 := by
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · simp [hψ i]
      · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
    rw [hdiag, mul_one, sys.eigenMatrix_mul_eigenMatrixInv]
  exact Matrix.inv_eq_right_inv hmul

/-- The Opitz matrix of the identity function $\psi(s) = s$ is the state matrix `sys.A`. -/
@[simp, grind =]
theorem opitzMatrix_id : sys.opitzMatrix (fun s ↦ s) = sys.A := by
  have h₂₁ : -sys.a₂ - -sys.a₁ ≠ 0 := fun h ↦ sys.a₁_ne_a₂ (by linarith)
  have h₃₂ : -sys.a₃ - -sys.a₂ ≠ 0 := fun h ↦ sys.a₂_ne_a₃ (by linarith)
  have h1 : divDiff1 (fun s ↦ s) (-sys.a₁) (-sys.a₂) = 1 := div_self h₂₁
  have h2 : divDiff1 (fun s ↦ s) (-sys.a₂) (-sys.a₃) = 1 := div_self h₃₂
  have h3 : divDiff2 (fun s ↦ s) (-sys.a₁) (-sys.a₂) (-sys.a₃) = 0 := by
    rw [divDiff2_def, h1, h2, sub_self, zero_div]
  rw [opitzMatrix_def, A_def, h1, h2, h3, mul_one, mul_one, mul_zero]

/-- Diagonalization of the state matrix: $A = U \mathrm{diag}(-a_1, -a_2, -a_3) U^{-1}$. -/
theorem A_eq_eigenMatrix_mul_diagonal_mul_eigenMatrixInv :
    sys.A = sys.eigenMatrix * Matrix.diagonal sys.poles * sys.eigenMatrixInv := by
  rw [← sys.opitzMatrix_id, ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv (fun s ↦ s)]

/-- Diagonalization of $t A$: $t A = U \mathrm{diag}(t \cdot \mathrm{poles}) U^{-1}$. -/
theorem smul_A_eq_eigenMatrix_mul_diagonal_mul_eigenMatrixInv (t : ℝ) :
    t • sys.A =
      sys.eigenMatrix * Matrix.diagonal (fun i ↦ t * sys.poles i) * sys.eigenMatrixInv := by
  rw [← sys.opitzMatrix_id, ← sys.opitzMatrix_smul,
    ← sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv]

/-- The Opitz formula for the matrix exponential $\mathrm{e}^{t A}$:
$$\mathrm{e}^{t A} = \begin{bmatrix} \mathrm{e}^{-a_1 t} & 0 & 0 \\
g_1 (\mathrm{e}^{t \cdot})[-a_1, -a_2] & \mathrm{e}^{-a_2 t} & 0 \\
g_1 g_2 (\mathrm{e}^{t \cdot})[-a_1, -a_2, -a_3] & g_2 (\mathrm{e}^{t \cdot})[-a_2, -a_3] &
\mathrm{e}^{-a_3 t} \end{bmatrix}.$$ -/
theorem exp_smul_A (t : ℝ) :
    NormedSpace.exp (t • sys.A) = sys.opitzMatrix (fun s ↦ Real.exp (t * s)) := by
  rw [sys.smul_A_eq_eigenMatrix_mul_diagonal_mul_eigenMatrixInv t, ← sys.coe_eigenUnits,
    ← sys.coe_eigenUnits_inv, Matrix.exp_units_conj, Matrix.exp_diagonal]
  have hexp :
      NormedSpace.exp (fun i : Fin 3 ↦ t * sys.poles i) =
        fun i : Fin 3 ↦ Real.exp (t * sys.poles i) := by
    ext i
    rw [Pi.coe_exp, ← Real.exp_eq_exp_ℝ]
  rw [hexp, sys.coe_eigenUnits, sys.coe_eigenUnits_inv]
  exact sys.eigenMatrix_mul_diagonal_mul_eigenMatrixInv (fun s ↦ Real.exp (t * s))

/-- Semigroup property $\mathrm{e}^{(t_1 + t_2) A} = \mathrm{e}^{t_1 A} \mathrm{e}^{t_2 A}$. -/
theorem exp_add_smul_A (t₁ t₂ : ℝ) :
    NormedSpace.exp ((t₁ + t₂) • sys.A) =
      NormedSpace.exp (t₁ • sys.A) * NormedSpace.exp (t₂ • sys.A) := by
  rw [sys.exp_smul_A, sys.exp_smul_A, sys.exp_smul_A, ← sys.opitzMatrix_mul]
  congr 1
  ext s
  rw [add_mul, Real.exp_add]

/-- Inverse property $\mathrm{e}^{-t A} \mathrm{e}^{t A} = I$. -/
@[grind =]
theorem exp_neg_smul_A_mul_exp_smul_A (t : ℝ) :
    NormedSpace.exp ((-t) • sys.A) * NormedSpace.exp (t • sys.A) = 1 := by
  rw [← sys.exp_add_smul_A, neg_add_cancel, zero_smul, NormedSpace.exp_zero]

/-- Inverse property $\mathrm{e}^{t A} \mathrm{e}^{-t A} = I$. -/
@[grind =]
theorem exp_smul_A_mul_exp_neg_smul_A (t : ℝ) :
    NormedSpace.exp (t • sys.A) * NormedSpace.exp ((-t) • sys.A) = 1 := by
  rw [← sys.exp_add_smul_A, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private lemma deriv_exp_mul_left (t s : ℝ) :
    deriv (fun x ↦ Real.exp (t * x)) s = t * Real.exp (t * s) := by
  have hd : HasDerivAt (fun x ↦ Real.exp (t * x)) (Real.exp (t * s) * (t * 1)) s :=
    (Real.hasDerivAt_exp (t * s)).comp s ((hasDerivAt_id s).const_mul t)
  simpa [mul_comm] using hd.deriv

private lemma deriv_deriv_exp_mul_left (t s : ℝ) :
    deriv (deriv (fun x ↦ Real.exp (t * x))) s = t ^ 2 * Real.exp (t * s) := by
  have hfun : deriv (fun x ↦ Real.exp (t * x)) = fun x ↦ t * Real.exp (t * x) := by
    ext x
    exact deriv_exp_mul_left t x
  rw [hfun]
  have h1 : HasDerivAt (fun x ↦ Real.exp (t * x)) (t * Real.exp (t * s)) s := by
    rw [← deriv_exp_mul_left]
    exact (Real.differentiable_exp.comp (differentiable_id.const_mul t) s).hasDerivAt
  rw [(h1.const_mul t).deriv, sq, mul_assoc]

/-- For $t > 0$, all lower-triangular entries $(i, j)$ with $j \le i$ of $\mathrm{e}^{t A}$ are
strictly positive. -/
theorem exp_smul_A_pos_of_le {t : ℝ} (ht : 0 < t) {i j : Fin 3} (hij : j ≤ i) :
    0 < NormedSpace.exp (t • sys.A) i j := by
  rw [sys.exp_smul_A]
  have hdiff : ∀ s < 0, DifferentiableAt ℝ (fun x ↦ Real.exp (t * x)) s := fun s _ ↦
    Real.differentiable_exp.comp (differentiable_id.const_mul t) s
  have hd1 : ∀ s < 0, 0 < deriv (fun x ↦ Real.exp (t * x)) s := fun s _ ↦ by
    rw [deriv_exp_mul_left]
    exact mul_pos ht (Real.exp_pos _)
  have hd2 : ∀ s < 0, 0 < deriv (deriv (fun x ↦ Real.exp (t * x))) s := fun s _ ↦ by
    rw [deriv_deriv_exp_mul_left]
    exact mul_pos (sq_pos_of_pos ht) (Real.exp_pos _)
  have hp1 : -sys.a₁ < 0 := neg_neg_of_pos sys.a₁_pos
  have hp2 : -sys.a₂ < 0 := neg_neg_of_pos sys.a₂_pos
  have hp3 : -sys.a₃ < 0 := neg_neg_of_pos sys.a₃_pos
  have hne12 : -sys.a₁ ≠ -sys.a₂ := neg_inj.ne.mpr sys.a₁_ne_a₂
  have hne13 : -sys.a₁ ≠ -sys.a₃ := neg_inj.ne.mpr sys.a₁_ne_a₃
  have hne23 : -sys.a₂ ≠ -sys.a₃ := neg_inj.ne.mpr sys.a₂_ne_a₃
  fin_cases i <;> fin_cases j
  · exact Real.exp_pos _
  · exfalso; revert hij; decide
  · exfalso; revert hij; decide
  · exact mul_pos sys.g₁_pos (divDiff1_pos_of_deriv_pos hd1 hp1 hp2 hne12)
  · exact Real.exp_pos _
  · exfalso; revert hij; decide
  · exact mul_pos (mul_pos sys.g₁_pos sys.g₂_pos)
      (divDiff2_pos_of_deriv_deriv_pos hdiff hd2 hp1 hp2 hp3 hne12 hne13 hne23)
  · exact mul_pos sys.g₂_pos (divDiff1_pos_of_deriv_pos hd1 hp2 hp3 hne23)
  · exact Real.exp_pos _

/-- For $t \ge 0$, all entries of $\mathrm{e}^{t A}$ are nonnegative. -/
theorem exp_smul_A_nonneg {t : ℝ} (ht : 0 ≤ t) (i j : Fin 3) :
    0 ≤ NormedSpace.exp (t • sys.A) i j := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [zero_smul, NormedSpace.exp_zero]
    fin_cases i <;> fin_cases j <;> simp
  · by_cases hij : j ≤ i
    · exact (sys.exp_smul_A_pos_of_le ht_pos hij).le
    · rw [sys.exp_smul_A]
      fin_cases i <;> fin_cases j <;> simp_all [opitzMatrix]

/-- Diagonal entries of $\mathrm{e}^{t A}$ are strictly positive for all $t \in \mathbb{R}$. -/
theorem exp_smul_A_diag_pos (t : ℝ) (i : Fin 3) :
    0 < NormedSpace.exp (t • sys.A) i i := by
  rw [sys.exp_smul_A]
  fin_cases i <;> exact Real.exp_pos _

end CascadeSystem

/-! ### Auxiliary Modal Function $\mu(s) = (\mathrm{e}^{-s} - 1)^{-1}$ -/

/-- The auxiliary modal function $\mu(s) = (\mathrm{e}^{-s} - 1)^{-1}$ governing the 1-cycle
fixed point coordinates. -/
def muAux (s : ℝ) : ℝ :=
  (Real.exp (-s) - 1)⁻¹

theorem muAux_def (s : ℝ) : muAux s = (Real.exp (-s) - 1)⁻¹ := by rfl

@[simp, grind =]
theorem muAux_apply (s : ℝ) : muAux s = (Real.exp (-s) - 1)⁻¹ := by rfl

/-- For $s < 0$, $\mathrm{e}^{-s} - 1 > 0$. -/
theorem exp_neg_sub_one_pos {s : ℝ} (hs : s < 0) : 0 < Real.exp (-s) - 1 := by
  have h1 : 1 < Real.exp (-s) := Real.one_lt_exp_iff.mpr (neg_pos.mpr hs)
  linarith

/-- For $s < 0$, $\mu(s) > 0$. -/
theorem muAux_pos {s : ℝ} (hs : s < 0) : 0 < muAux s :=
  inv_pos.mpr (exp_neg_sub_one_pos hs)

private lemma hasDerivAt_exp_neg (s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x)) (-Real.exp (-s)) s := by
  have h : HasDerivAt (fun x ↦ Real.exp (-x)) (Real.exp (-s) * -1) s :=
    (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
  convert h using 1
  ring

private lemma hasDerivAt_exp_neg_sub_one (s : ℝ) :
    HasDerivAt (fun x ↦ Real.exp (-x) - 1) (-Real.exp (-s)) s := by
  simpa using (hasDerivAt_exp_neg s).sub_const 1

private lemma hasDerivAt_exp_neg_sub_one_sq (s : ℝ) :
    HasDerivAt (fun x ↦ (Real.exp (-x) - 1) ^ 2)
      (2 * (Real.exp (-s) - 1) * (-Real.exp (-s))) s := by
  have h : HasDerivAt (fun x ↦ (Real.exp (-x) - 1) * (Real.exp (-x) - 1))
      (-Real.exp (-s) * (Real.exp (-s) - 1) + (Real.exp (-s) - 1) * -Real.exp (-s)) s :=
    (hasDerivAt_exp_neg_sub_one s).mul (hasDerivAt_exp_neg_sub_one s)
  simp_rw [← sq] at h
  convert h using 1
  ring

private lemma hasDerivAt_muAux {s : ℝ} (hs : s < 0) :
    HasDerivAt muAux (Real.exp (-s) / (Real.exp (-s) - 1) ^ 2) s := by
  have hne : Real.exp (-s) - 1 ≠ 0 := (exp_neg_sub_one_pos hs).ne'
  have h1 : HasDerivAt muAux (- -Real.exp (-s) / (Real.exp (-s) - 1) ^ 2) s :=
    (hasDerivAt_exp_neg_sub_one s).inv hne
  convert h1 using 1
  ring

/-- For $s < 0$, $\mu$ is differentiable at $s$. -/
theorem differentiableAt_muAux {s : ℝ} (hs : s < 0) : DifferentiableAt ℝ muAux s :=
  (hasDerivAt_muAux hs).differentiableAt

/-- For $s < 0$, $\mu'(s) = \frac{\mathrm{e}^{-s}}{(\mathrm{e}^{-s} - 1)^2} > 0$. -/
theorem deriv_muAux_pos {s : ℝ} (hs : s < 0) : 0 < deriv muAux s := by
  rw [(hasDerivAt_muAux hs).deriv]
  exact div_pos (Real.exp_pos _) (sq_pos_of_pos (exp_neg_sub_one_pos hs))

/-- For $s < 0$, $\mu''(s) > 0$. -/
theorem deriv_deriv_muAux_pos {s : ℝ} (hs : s < 0) : 0 < deriv (deriv muAux) s := by
  have heq : deriv muAux =ᶠ[nhds s]
      (fun x ↦ Real.exp (-x)) / (fun x ↦ (Real.exp (-x) - 1) ^ 2) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
    exact (hasDerivAt_muAux hx).deriv
  rw [heq.deriv_eq]
  have hpos : 0 < Real.exp (-s) - 1 := exp_neg_sub_one_pos hs
  have hne : (Real.exp (-s) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hdiv := (hasDerivAt_exp_neg s).div (hasDerivAt_exp_neg_sub_one_sq s) hne
  rw [hdiv.deriv]
  have hring :
      (-Real.exp (-s) * (Real.exp (-s) - 1) ^ 2 -
          Real.exp (-s) * (2 * (Real.exp (-s) - 1) * -Real.exp (-s))) /
        ((Real.exp (-s) - 1) ^ 2) ^ 2 =
      Real.exp (-s) * (Real.exp (-s) - 1) * (Real.exp (-s) + 1) /
        ((Real.exp (-s) - 1) ^ 2) ^ 2 := by ring
  rw [hring]
  have h1 : 0 < Real.exp (-s) := Real.exp_pos _
  have h2 : 0 < Real.exp (-s) + 1 := by linarith
  exact div_pos (mul_pos (mul_pos h1 hpos) h2) (sq_pos_of_pos (sq_pos_of_pos hpos))

/-! ### Auxiliary Function $\nu(s) = s \mu(s) = \frac{s}{\mathrm{e}^{-s} - 1}$ for $A X_T < 0$ -/

private def nuAux (s : ℝ) : ℝ :=
  s / (Real.exp (-s) - 1)

private lemma nuAux_eq_mul_muAux (s : ℝ) : nuAux s = s * muAux s :=
  div_eq_mul_inv s (Real.exp (-s) - 1)

private def auxPolyExp (u : ℝ) : ℝ :=
  (u - 2) * Real.exp u + u + 2

private lemma hasDerivAt_auxPolyExp (u : ℝ) :
    HasDerivAt auxPolyExp ((u - 1) * Real.exp u + 1) u := by
  unfold auxPolyExp
  have h1 : HasDerivAt (fun x ↦ x - 2) 1 u := (hasDerivAt_id u).sub_const 2
  have h2 : HasDerivAt (fun x ↦ (x - 2) * Real.exp x) (1 * Real.exp u + (u - 2) * Real.exp u) u :=
    h1.mul (Real.hasDerivAt_exp u)
  have h3 : HasDerivAt (fun x ↦ (x - 2) * Real.exp x + x + 2)
      (1 * Real.exp u + (u - 2) * Real.exp u + 1) u :=
    (h2.add (hasDerivAt_id u)).add_const 2
  convert h3 using 1
  ring

private lemma hasDerivAt_deriv_auxPolyExp (u : ℝ) :
    HasDerivAt (fun x ↦ (x - 1) * Real.exp x + 1) (u * Real.exp u) u := by
  have h1 : HasDerivAt (fun x ↦ x - 1) 1 u := (hasDerivAt_id u).sub_const 1
  have h2 : HasDerivAt (fun x ↦ (x - 1) * Real.exp x) (1 * Real.exp u + (u - 1) * Real.exp u) u :=
    h1.mul (Real.hasDerivAt_exp u)
  convert h2.add_const 1 using 1
  ring

private lemma deriv_auxPolyExp_pos {u : ℝ} (hu : 0 < u) :
    0 < (u - 1) * Real.exp u + 1 := by
  let g : ℝ → ℝ := fun x ↦ (x - 1) * Real.exp x + 1
  have hcont : ContinuousOn g (Set.Icc 0 u) :=
    fun x _ ↦ (hasDerivAt_deriv_auxPolyExp x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ g (Set.Ioo 0 u) :=
    fun x _ ↦ (hasDerivAt_deriv_auxPolyExp x).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hu hcont hdiff
  rw [(hasDerivAt_deriv_auxPolyExp c).deriv] at hce
  have hc_pos : 0 < c * Real.exp c := mul_pos hc.1 (Real.exp_pos c)
  rw [hce, div_pos_iff_of_pos_right (sub_pos.mpr hu)] at hc_pos
  have hg0 : g 0 = 0 := by simp [g]
  linarith

private lemma auxPolyExp_pos {u : ℝ} (hu : 0 < u) : 0 < auxPolyExp u := by
  have hcont : ContinuousOn auxPolyExp (Set.Icc 0 u) :=
    fun x _ ↦ (hasDerivAt_auxPolyExp x).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ auxPolyExp (Set.Ioo 0 u) :=
    fun x _ ↦ (hasDerivAt_auxPolyExp x).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope auxPolyExp hu hcont hdiff
  rw [(hasDerivAt_auxPolyExp c).deriv] at hce
  have hc_pos : 0 < (c - 1) * Real.exp c + 1 := deriv_auxPolyExp_pos hc.1
  rw [hce, div_pos_iff_of_pos_right (sub_pos.mpr hu)] at hc_pos
  have hf0 : auxPolyExp 0 = 0 := by simp [auxPolyExp]
  linarith

private lemma hasDerivAt_nuAux {s : ℝ} (hs : s < 0) :
    HasDerivAt nuAux (((s + 1) * Real.exp (-s) - 1) / (Real.exp (-s) - 1) ^ 2) s := by
  have hne : Real.exp (-s) - 1 ≠ 0 := (exp_neg_sub_one_pos hs).ne'
  have hdiv := (hasDerivAt_id s).div (hasDerivAt_exp_neg_sub_one s) hne
  have hfun : (id / fun x ↦ Real.exp (-x) - 1) = nuAux := rfl
  rw [hfun] at hdiv
  convert hdiv using 1
  simp only [id_eq]
  ring

private lemma deriv_nuAux_neg {s : ℝ} (hs : s < 0) : deriv nuAux s < 0 := by
  rw [(hasDerivAt_nuAux hs).deriv]
  have hnum : (s + 1) * Real.exp (-s) - 1 = -((-s - 1) * Real.exp (-s) + 1) := by ring
  rw [hnum]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (deriv_auxPolyExp_pos (neg_pos.mpr hs)))
    (sq_pos_of_pos (exp_neg_sub_one_pos hs))

private lemma deriv_deriv_nuAux_neg {s : ℝ} (hs : s < 0) : deriv (deriv nuAux) s < 0 := by
  have heq : deriv nuAux =ᶠ[nhds s]
      (fun x ↦ (x + 1) * Real.exp (-x) - 1) / (fun x ↦ (Real.exp (-x) - 1) ^ 2) := by
    filter_upwards [isOpen_Iio.mem_nhds hs] with x hx
    exact (hasDerivAt_nuAux hx).deriv
  rw [heq.deriv_eq]
  have hpos : 0 < Real.exp (-s) - 1 := exp_neg_sub_one_pos hs
  have hne : (Real.exp (-s) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hpos).ne'
  have hnum : HasDerivAt (fun x ↦ (x + 1) * Real.exp (-x) - 1)
      (1 * Real.exp (-s) + (s + 1) * (-Real.exp (-s))) s := by
    simpa using (((hasDerivAt_id s).add_const 1).mul (hasDerivAt_exp_neg s)).sub_const 1
  have hdiv := hnum.div (hasDerivAt_exp_neg_sub_one_sq s) hne
  rw [hdiv.deriv]
  have hring :
      ((1 * Real.exp (-s) + (s + 1) * -Real.exp (-s)) * (Real.exp (-s) - 1) ^ 2 -
          ((s + 1) * Real.exp (-s) - 1) * (2 * (Real.exp (-s) - 1) * -Real.exp (-s))) /
        ((Real.exp (-s) - 1) ^ 2) ^ 2 =
      -(Real.exp (-s) * (Real.exp (-s) - 1) * auxPolyExp (-s)) /
        ((Real.exp (-s) - 1) ^ 2) ^ 2 := by
    unfold auxPolyExp
    ring
  rw [hring]
  exact div_neg_of_neg_of_pos
    (neg_neg_of_pos (mul_pos (mul_pos (Real.exp_pos _) hpos) (auxPolyExp_pos (neg_pos.mpr hs))))
    (sq_pos_of_pos (sq_pos_of_pos hpos))

/-! ### Hybrid Dynamics, 1-Cycle Poincaré Map $Q$, and Proposition 1 -/

namespace CascadeSystem

variable (sys : CascadeSystem)

/-- Inter-sample continuous state trajectory
$x(t) = \mathrm{e}^{t A} (X + \lambda B)$ on $(t_n, t_{n+1})$ starting from pre-impulse state $X$
with impulse weight $\lambda$ at elapsed time $t = \tau - t_n$. -/
def interSampleState (X : Fin 3 → ℝ) (lam t : ℝ) : Fin 3 → ℝ :=
  (NormedSpace.exp (t • sys.A)).mulVec (X + lam • sys.B)

theorem interSampleState_def (X : Fin 3 → ℝ) (lam t : ℝ) :
    sys.interSampleState X lam t =
      (NormedSpace.exp (t • sys.A)).mulVec (X + lam • sys.B) := by rfl

@[simp, grind =]
theorem interSampleState_apply (X : Fin 3 → ℝ) (lam t : ℝ) (i : Fin 3) :
    sys.interSampleState X lam t i =
      (NormedSpace.exp (t • sys.A)).mulVec (X + lam • sys.B) i := by rfl

/-- The 1-cycle discrete Poincaré map
$Q(\xi) = \mathrm{e}^{\Phi(C \xi) A} (\xi + F(C \xi) B)$ of the hybrid pulse-modulated
closed-loop system. -/
def oneCycleMap (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (NormedSpace.exp (Φ (sys.output ξ) • sys.A)).mulVec (ξ + F (sys.output ξ) • sys.B)

theorem oneCycleMap_def (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    sys.oneCycleMap Φ F ξ =
      (NormedSpace.exp (Φ (sys.output ξ) • sys.A)).mulVec (ξ + F (sys.output ξ) • sys.B) := by rfl

@[simp, grind =]
theorem oneCycleMap_eq_interSampleState (Φ F : ℝ → ℝ) (ξ : Fin 3 → ℝ) :
    sys.oneCycleMap Φ F ξ =
      sys.interSampleState ξ (F (sys.output ξ)) (Φ (sys.output ξ)) := by rfl

/-- For $T > 0$, the matrix $\mathrm{e}^{-T A} - I$ equals
`sys.opitzMatrix (fun s ↦ Real.exp (-T * s) - 1)`. -/
theorem exp_neg_smul_A_sub_one_eq_opitzMatrix (T : ℝ) :
    NormedSpace.exp ((-T) • sys.A) - 1 =
      sys.opitzMatrix (fun s ↦ Real.exp (-T * s) - 1) := by
  rw [sys.exp_smul_A (-T), ← sys.opitzMatrix_one, ← sys.opitzMatrix_sub]

/-- For $T > 0$, $\mathrm{e}^{-T A} - I$ is invertible. -/
theorem isUnit_exp_neg_smul_A_sub_one {T : ℝ} (hT : 0 < T) :
    IsUnit (NormedSpace.exp ((-T) • sys.A) - 1) := by
  rw [sys.exp_neg_smul_A_sub_one_eq_opitzMatrix]
  refine sys.isUnit_opitzMatrix fun i ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hpos : 0 < Real.exp (-(T * sys.poles i)) - 1 := exp_neg_sub_one_pos hneg
  simpa [neg_mul] using hpos.ne'

/-- Explicit Opitz formula for $(\mathrm{e}^{-T A} - I)^{-1}$ when $T > 0$:
$(\mathrm{e}^{-T A} - I)^{-1} = \mathrm{opitzMatrix}(\mathrm{fun}\; s \mapsto \mu(T s))$. -/
theorem inv_exp_neg_smul_A_sub_one {T : ℝ} (hT : 0 < T) :
    (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ =
      sys.opitzMatrix (fun s ↦ muAux (T * s)) := by
  rw [sys.exp_neg_smul_A_sub_one_eq_opitzMatrix, sys.opitzMatrix_inv]
  · congr 1
    ext s
    simp [muAux, neg_mul]
  · intro i
    have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
    have hpos : 0 < Real.exp (-(T * sys.poles i)) - 1 := exp_neg_sub_one_pos hneg
    simpa [neg_mul] using hpos.ne'

/-- For $T > 0$, the matrix $I - \mathrm{e}^{T A}$ equals
`sys.opitzMatrix (fun s ↦ 1 - Real.exp (T * s))`. -/
theorem one_sub_exp_smul_A_eq_opitzMatrix (T : ℝ) :
    1 - NormedSpace.exp (T • sys.A) =
      sys.opitzMatrix (fun s ↦ 1 - Real.exp (T * s)) := by
  rw [sys.exp_smul_A T, ← sys.opitzMatrix_one, ← sys.opitzMatrix_sub]

/-- For $T > 0$, $I - \mathrm{e}^{T A}$ is invertible. -/
theorem isUnit_one_sub_exp_smul_A {T : ℝ} (hT : 0 < T) :
    IsUnit (1 - NormedSpace.exp (T • sys.A)) := by
  rw [sys.one_sub_exp_smul_A_eq_opitzMatrix]
  refine sys.isUnit_opitzMatrix fun i ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hlt : Real.exp (T * sys.poles i) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

/-- Explicit Opitz formula for $(I - \mathrm{e}^{T A})^{-1}$ when $T > 0$. -/
theorem inv_one_sub_exp_smul_A {T : ℝ} (hT : 0 < T) :
    (1 - NormedSpace.exp (T • sys.A))⁻¹ =
      sys.opitzMatrix (fun s ↦ (1 - Real.exp (T * s))⁻¹) := by
  rw [sys.one_sub_exp_smul_A_eq_opitzMatrix, sys.opitzMatrix_inv]
  intro i
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have hlt : Real.exp (T * sys.poles i) < 1 := Real.exp_lt_one_iff.mpr hneg
  linarith

/-- Resolvent identity $(I - \mathrm{e}^{T A})^{-1} = (\mathrm{e}^{-T A} - I)^{-1} + I$ for
$T > 0$. -/
theorem inv_one_sub_exp_smul_A_eq_inv_exp_neg_sub_one_add_one {T : ℝ} (hT : 0 < T) :
    (1 - NormedSpace.exp (T • sys.A))⁻¹ =
      (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ + 1 := by
  rw [sys.inv_one_sub_exp_smul_A hT, sys.inv_exp_neg_smul_A_sub_one hT, ← sys.opitzMatrix_one,
    ← sys.opitzMatrix_add]
  refine sys.opitzMatrix_congr fun i ↦ ?_
  have hneg : T * sys.poles i < 0 := mul_neg_of_pos_of_neg hT (sys.poles_neg i)
  have h1 : 1 - Real.exp (T * sys.poles i) ≠ 0 := by
    linarith [Real.exp_lt_one_iff.mpr hneg]
  have h2 : Real.exp (-(T * sys.poles i)) - 1 ≠ 0 := (exp_neg_sub_one_pos hneg).ne'
  have hexp : Real.exp (T * sys.poles i) * Real.exp (-(T * sys.poles i)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [muAux_apply]
  field_simp
  linear_combination hexp

/-- The normalized (unit-impulse) 1-cycle fixed point vector
$X_T = (\mathrm{e}^{-T A} - I)^{-1} B$. -/
def fixedPointUnit (T : ℝ) : Fin 3 → ℝ :=
  ((NormedSpace.exp ((-T) • sys.A) - 1)⁻¹).mulVec sys.B

theorem fixedPointUnit_def (T : ℝ) :
    sys.fixedPointUnit T = ((NormedSpace.exp ((-T) • sys.A) - 1)⁻¹).mulVec sys.B := by rfl

/-- The explicit 1-cycle fixed point vector
$X = \lambda (\mathrm{e}^{-T A} - I)^{-1} B$ for impulse weight $\lambda$ and period $T$. -/
def fixedPointVec (lam T : ℝ) : Fin 3 → ℝ :=
  lam • sys.fixedPointUnit T

theorem fixedPointVec_def (lam T : ℝ) :
    sys.fixedPointVec lam T = lam • ((NormedSpace.exp ((-T) • sys.A) - 1)⁻¹).mulVec sys.B := by rfl

@[simp, grind =]
theorem fixedPointVec_apply (lam T : ℝ) (i : Fin 3) :
    sys.fixedPointVec lam T i = lam * sys.fixedPointUnit T i := by rfl

/-- For $T > 0$, $(\mathrm{e}^{-T A} - I) X_T = B$. -/
theorem exp_neg_smul_A_sub_one_mulVec_fixedPointUnit {T : ℝ} (hT : 0 < T) :
    (NormedSpace.exp ((-T) • sys.A) - 1).mulVec (sys.fixedPointUnit T) = sys.B := by
  rw [fixedPointUnit_def, mulVec_mulVec]
  have hmul :
      (NormedSpace.exp ((-T) • sys.A) - 1) * (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (sys.isUnit_exp_neg_smul_A_sub_one hT))
  rw [hmul, one_mulVec]

/-- For $T > 0$, $(I - \mathrm{e}^{T A})^{-1} B = X_T + B$. -/
theorem inv_one_sub_exp_smul_A_mulVec_B {T : ℝ} (hT : 0 < T) :
    ((1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec sys.B = sys.fixedPointUnit T + sys.B := by
  rw [sys.inv_one_sub_exp_smul_A_eq_inv_exp_neg_sub_one_add_one hT, add_mulVec, one_mulVec,
    fixedPointUnit_def]

/-- Characterization of fixed points of the 1-cycle Poincaré map $Q$: for $T = \Phi(C X) > 0$
and $\lambda = F(C X)$, $Q(X) = X$ holds if and only if
$X = \lambda (\mathrm{e}^{-T A} - I)^{-1} B$. -/
theorem oneCycleMap_eq_self_iff {Φ F : ℝ → ℝ} {X : Fin 3 → ℝ} {lam T : ℝ}
    (hlam : F (sys.output X) = lam) (hT_eq : Φ (sys.output X) = T) (hT : 0 < T) :
    sys.oneCycleMap Φ F X = X ↔ X = sys.fixedPointVec lam T := by
  rw [oneCycleMap_def, hlam, hT_eq]
  have hdet : IsUnit (NormedSpace.exp ((-T) • sys.A) - 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (sys.isUnit_exp_neg_smul_A_sub_one hT)
  have hinv_l :
      (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ * (NormedSpace.exp ((-T) • sys.A) - 1) = 1 :=
    Matrix.nonsing_inv_mul _ hdet
  have hinv_r :
      (NormedSpace.exp ((-T) • sys.A) - 1) * (NormedSpace.exp ((-T) • sys.A) - 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdet
  constructor
  · intro hQ
    have h1 : (NormedSpace.exp ((-T) • sys.A)).mulVec X = X + lam • sys.B := by
      have hmul := congr_arg (NormedSpace.exp ((-T) • sys.A)).mulVec hQ.symm
      rw [mulVec_mulVec, sys.exp_neg_smul_A_mul_exp_smul_A, one_mulVec] at hmul
      exact hmul
    have h2 : (NormedSpace.exp ((-T) • sys.A) - 1).mulVec X = lam • sys.B := by
      rw [sub_mulVec, one_mulVec, h1, add_sub_cancel_left]
    have h3 := congr_arg ((NormedSpace.exp ((-T) • sys.A) - 1)⁻¹).mulVec h2
    rw [mulVec_mulVec, hinv_l, one_mulVec, mulVec_smul] at h3
    exact h3
  · rintro rfl
    have h1 :
        (NormedSpace.exp ((-T) • sys.A) - 1).mulVec (sys.fixedPointVec lam T) = lam • sys.B := by
      rw [fixedPointVec_def, mulVec_smul, mulVec_mulVec, hinv_r, one_mulVec]
    rw [sub_mulVec, one_mulVec, sub_eq_iff_eq_add'] at h1
    rw [← h1, mulVec_mulVec, sys.exp_smul_A_mul_exp_neg_smul_A, one_mulVec]

/-- First coordinate of the normalized 1-cycle fixed point: $X_{T, 1} = \mu(-a_1 T)$. -/
theorem fixedPointUnit_zero {T : ℝ} (hT : 0 < T) :
    sys.fixedPointUnit T 0 = muAux (-sys.a₁ * T) := by
  rw [fixedPointUnit_def, sys.inv_exp_neg_smul_A_sub_one hT, sys.opitzMatrix_mulVec_B]
  simp [mul_comm]

/-- Second coordinate of the normalized 1-cycle fixed point:
$X_{T, 2} = g_1 T \mu[-a_1 T, -a_2 T]$. -/
theorem fixedPointUnit_one {T : ℝ} (hT : 0 < T) :
    sys.fixedPointUnit T 1 =
      sys.g₁ * T * divDiff1 muAux (-sys.a₁ * T) (-sys.a₂ * T) := by
  rw [fixedPointUnit_def, sys.inv_exp_neg_smul_A_sub_one hT, sys.opitzMatrix_mulVec_B]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, divDiff1_comp_mul_left]
  ring_nf

/-- Third coordinate of the normalized 1-cycle fixed point:
$X_{T, 3} = g_1 g_2 T^2 \mu[-a_1 T, -a_2 T, -a_3 T]$. -/
theorem fixedPointUnit_two {T : ℝ} (hT : 0 < T) :
    sys.fixedPointUnit T 2 =
      sys.g₁ * sys.g₂ * T ^ 2 * divDiff2 muAux (-sys.a₁ * T) (-sys.a₂ * T) (-sys.a₃ * T) := by
  rw [fixedPointUnit_def, sys.inv_exp_neg_smul_A_sub_one hT, sys.opitzMatrix_mulVec_B]
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, divDiff2_comp_mul_left]
  ring_nf

/-- First coordinate of the 1-cycle fixed point: $X_1 = \lambda \mu(-a_1 T)$. -/
theorem fixedPointVec_zero (lam : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.fixedPointVec lam T 0 = lam * muAux (-sys.a₁ * T) := by
  rw [fixedPointVec_apply, sys.fixedPointUnit_zero hT]

/-- Second coordinate of the 1-cycle fixed point:
$X_2 = \lambda g_1 T \mu[-a_1 T, -a_2 T]$. -/
theorem fixedPointVec_one (lam : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.fixedPointVec lam T 1 =
      lam * sys.g₁ * T * divDiff1 muAux (-sys.a₁ * T) (-sys.a₂ * T) := by
  rw [fixedPointVec_apply, sys.fixedPointUnit_one hT]
  ring

/-- Third coordinate of the 1-cycle fixed point:
$X_3 = \lambda g_1 g_2 T^2 \mu[-a_1 T, -a_2 T, -a_3 T]$. -/
theorem fixedPointVec_two (lam : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.fixedPointVec lam T 2 =
      lam * sys.g₁ * sys.g₂ * T ^ 2 *
        divDiff2 muAux (-sys.a₁ * T) (-sys.a₂ * T) (-sys.a₃ * T) := by
  rw [fixedPointVec_apply, sys.fixedPointUnit_two hT]
  ring

/-- Every coordinate of the normalized 1-cycle fixed point $X_T$ is strictly positive for
$T > 0$. -/
theorem fixedPointUnit_pos {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    0 < sys.fixedPointUnit T i := by
  have hp1 : -sys.a₁ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos sys.a₁_pos) hT
  have hp2 : -sys.a₂ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos sys.a₂_pos) hT
  have hp3 : -sys.a₃ * T < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos sys.a₃_pos) hT
  have hne12 : -sys.a₁ * T ≠ -sys.a₂ * T := fun h ↦
    sys.a₁_ne_a₂ (neg_inj.mp (mul_right_cancel₀ hT.ne' h))
  have hne13 : -sys.a₁ * T ≠ -sys.a₃ * T := fun h ↦
    sys.a₁_ne_a₃ (neg_inj.mp (mul_right_cancel₀ hT.ne' h))
  have hne23 : -sys.a₂ * T ≠ -sys.a₃ * T := fun h ↦
    sys.a₂_ne_a₃ (neg_inj.mp (mul_right_cancel₀ hT.ne' h))
  fin_cases i
  · rw [Fin.zero_eta, sys.fixedPointUnit_zero hT]; exact muAux_pos hp1
  · rw [Fin.mk_one, sys.fixedPointUnit_one hT]
    exact mul_pos (mul_pos sys.g₁_pos hT)
      (divDiff1_pos_of_deriv_pos (fun _ hs ↦ deriv_muAux_pos hs) hp1 hp2 hne12)
  · simp only [Fin.reduceFinMk, sys.fixedPointUnit_two hT]
    exact mul_pos (mul_pos (mul_pos sys.g₁_pos sys.g₂_pos) (sq_pos_of_pos hT))
      (divDiff2_pos_of_deriv_deriv_pos (fun _ hs ↦ differentiableAt_muAux hs)
        (fun _ hs ↦ deriv_deriv_muAux_pos hs) hp1 hp2 hp3 hne12 hne13 hne23)

/-- Every coordinate of the 1-cycle fixed point $X$ is strictly positive for $\lambda > 0$ and
$T > 0$. -/
theorem fixedPointVec_pos {lam T : ℝ} (hlam : 0 < lam) (hT : 0 < T) (i : Fin 3) :
    0 < sys.fixedPointVec lam T i :=
  mul_pos hlam (sys.fixedPointUnit_pos hT i)

/-- Every coordinate of $A X_T = A (\mathrm{e}^{-T A} - I)^{-1} B$ is strictly negative for
$T > 0$. -/
theorem A_mulVec_fixedPointUnit_neg {T : ℝ} (hT : 0 < T) (i : Fin 3) :
    (sys.A.mulVec (sys.fixedPointUnit T)) i < 0 := by
  have hA :
      sys.A.mulVec (sys.fixedPointUnit T) =
        T⁻¹ • (sys.opitzMatrix (fun s ↦ nuAux (T * s))).mulVec sys.B := by
    rw [fixedPointUnit_def, sys.inv_exp_neg_smul_A_sub_one hT, ← sys.opitzMatrix_id,
      mulVec_mulVec, ← sys.opitzMatrix_mul, ← smul_mulVec, ← sys.opitzMatrix_smul]
    congr 2
    ext s
    rw [nuAux_eq_mul_muAux, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]
  rw [hA, Pi.smul_apply, smul_eq_mul, sys.opitzMatrix_mulVec_B]
  have hp1 : T * -sys.a₁ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₁_pos)
  have hp2 : T * -sys.a₂ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₂_pos)
  have hp3 : T * -sys.a₃ < 0 := mul_neg_of_pos_of_neg hT (neg_neg_of_pos sys.a₃_pos)
  have hne12 : T * -sys.a₁ ≠ T * -sys.a₂ := fun h ↦
    sys.a₁_ne_a₂ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  have hne13 : T * -sys.a₁ ≠ T * -sys.a₃ := fun h ↦
    sys.a₁_ne_a₃ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  have hne23 : T * -sys.a₂ ≠ T * -sys.a₃ := fun h ↦
    sys.a₂_ne_a₃ (neg_inj.mp (mul_left_cancel₀ hT.ne' h))
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.cons_val_zero, nuAux_eq_mul_muAux]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hT) (mul_neg_of_neg_of_pos hp1 (muAux_pos hp1))
  · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, divDiff1_comp_mul_left]
    have hd : divDiff1 nuAux (T * -sys.a₁) (T * -sys.a₂) < 0 :=
      divDiff1_neg_of_deriv_neg (fun _ hs ↦ deriv_nuAux_neg hs) hp1 hp2 hne12
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hT)
      (mul_neg_of_pos_of_neg sys.g₁_pos (mul_neg_of_pos_of_neg hT hd))
  · simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      divDiff2_comp_mul_left]
    have hd : divDiff2 nuAux (T * -sys.a₁) (T * -sys.a₂) (T * -sys.a₃) < 0 :=
      divDiff2_neg_of_deriv_deriv_neg (fun _ hs ↦ (hasDerivAt_nuAux hs).differentiableAt)
        (fun _ hs ↦ deriv_deriv_nuAux_neg hs) hp1 hp2 hp3 hne12 hne13 hne23
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hT)
      (mul_neg_of_pos_of_neg (mul_pos sys.g₁_pos sys.g₂_pos)
        (mul_neg_of_pos_of_neg (sq_pos_of_pos hT) hd))

/-- In particular, $C A X_T < 0$ for all $T > 0$. -/
theorem output_A_mulVec_fixedPointUnit_neg {T : ℝ} (hT : 0 < T) :
    sys.output (sys.A.mulVec (sys.fixedPointUnit T)) < 0 := by
  rw [output_apply]
  exact sys.A_mulVec_fixedPointUnit_neg hT 2

/-! ### Normalized 1-Cycle Output $z(\tau, T)$ and Scaled Output $y(\tau)$ -/

/-- The normalized 1-cycle output function
$z(\tau, T) = C \mathrm{e}^{\tau A} (I - \mathrm{e}^{T A})^{-1} B$. -/
def zOutput (τ T : ℝ) : ℝ :=
  sys.output ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec sys.B)

theorem zOutput_def (τ T : ℝ) :
    sys.zOutput τ T =
      sys.output
        ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec sys.B) := by rfl

@[simp, grind =]
theorem zOutput_apply (τ T : ℝ) :
    sys.zOutput τ T =
      ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec sys.B) 2 := by
  rw [zOutput_def, output_apply]

/-- The 1-cycle output trajectory $y(\tau) = \lambda z(\tau, T)$. -/
def yOneCycle (lam τ T : ℝ) : ℝ :=
  lam * sys.zOutput τ T

theorem yOneCycle_def (lam τ T : ℝ) :
    sys.yOneCycle lam τ T = lam * sys.zOutput τ T := by rfl

@[simp, grind =]
theorem yOneCycle_apply (lam τ T : ℝ) :
    sys.yOneCycle lam τ T = lam * sys.zOutput τ T := by rfl

/-- For $T > 0$, the inter-sample state trajectory starting from the 1-cycle fixed point
$X = \lambda X_T$ satisfies
$\mathrm{e}^{\tau A} (X + \lambda B) = \lambda \mathrm{e}^{\tau A} (I - \mathrm{e}^{T A})^{-1} B$.
-/
theorem interSampleState_fixedPointVec (lam τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.interSampleState (sys.fixedPointVec lam T) lam τ =
      lam •
        ((NormedSpace.exp (τ • sys.A) * (1 - NormedSpace.exp (T • sys.A))⁻¹).mulVec sys.B) := by
  rw [interSampleState_def, fixedPointVec, ← smul_add, mulVec_smul, ← mulVec_mulVec,
    sys.inv_one_sub_exp_smul_A_mulVec_B hT]

/-- For $T > 0$, the output of the inter-sample trajectory starting from the 1-cycle fixed point
equals $y(\tau) = \lambda z(\tau, T)$. -/
theorem output_interSampleState_fixedPointVec (lam τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.output (sys.interSampleState (sys.fixedPointVec lam T) lam τ) =
      sys.yOneCycle lam τ T := by
  rw [sys.interSampleState_fixedPointVec lam τ hT, output_smul, ← zOutput_def, yOneCycle_def]

/-- Divided-difference representation of the normalized 1-cycle output $z(\tau, T)$ for $T > 0$:
$$z(\tau, T) = g_1 g_2 \left(\frac{\mathrm{e}^{\tau \cdot}}{1 - \mathrm{e}^{T \cdot}}\right)
[-a_1, -a_2, -a_3].$$ -/
theorem zOutput_eq_divDiff2 (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zOutput τ T =
      sys.g₁ * sys.g₂ *
        divDiff2 (fun s ↦ Real.exp (τ * s) / (1 - Real.exp (T * s)))
          (-sys.a₁) (-sys.a₂) (-sys.a₃) := by
  rw [zOutput_apply, sys.exp_smul_A τ, sys.inv_one_sub_exp_smul_A hT, ← sys.opitzMatrix_mul,
    sys.opitzMatrix_mulVec_B]
  simp [div_eq_mul_inv]

/-- Modal-sum representation of $z(\tau, T)$ for $T > 0$ obtained from the 3-point partial-fraction
expansion of the second divided difference. -/
theorem zOutput_eq_modal_sum (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    sys.zOutput τ T =
      sys.g₁ * sys.g₂ *
        (Real.exp (-sys.a₁ * τ) /
            ((1 - Real.exp (-sys.a₁ * T)) * (sys.a₂ - sys.a₁) * (sys.a₃ - sys.a₁)) +
          Real.exp (-sys.a₂ * τ) /
            ((1 - Real.exp (-sys.a₂ * T)) * (sys.a₁ - sys.a₂) * (sys.a₃ - sys.a₂)) +
          Real.exp (-sys.a₃ * τ) /
            ((1 - Real.exp (-sys.a₃ * T)) * (sys.a₁ - sys.a₃) * (sys.a₂ - sys.a₃))) := by
  have hne12 : -sys.a₁ ≠ -sys.a₂ := neg_inj.ne.mpr sys.a₁_ne_a₂
  have hne13 : -sys.a₁ ≠ -sys.a₃ := neg_inj.ne.mpr sys.a₁_ne_a₃
  have hne23 : -sys.a₂ ≠ -sys.a₃ := neg_inj.ne.mpr sys.a₂_ne_a₃
  rw [sys.zOutput_eq_divDiff2 τ hT, divDiff2_eq_sum_fractions _ hne12 hne13 hne23]
  congr 1
  simp only [div_div, mul_comm τ, mul_comm T]
  ring

/-- Boundary value of $z(\tau, T)$ at $\tau = T$: $z(T, T) = X_{T, 3}$. -/
theorem zOutput_self {T : ℝ} (hT : 0 < T) :
    sys.zOutput T T = sys.fixedPointUnit T 2 := by
  rw [zOutput_apply, ← mulVec_mulVec, sys.inv_one_sub_exp_smul_A_mulVec_B hT]
  have h1 :
      (NormedSpace.exp (T • sys.A)).mulVec (sys.fixedPointUnit T + sys.B) =
        sys.fixedPointUnit T := by
    have hfp := sys.oneCycleMap_eq_self_iff (Φ := fun _ ↦ T) (F := fun _ ↦ 1)
      (X := sys.fixedPointVec 1 T) rfl rfl hT
    have h2 : sys.oneCycleMap (fun _ ↦ T) (fun _ ↦ 1) (sys.fixedPointVec 1 T) =
        sys.fixedPointVec 1 T := hfp.mpr rfl
    rw [oneCycleMap_def, fixedPointVec, one_smul, one_smul] at h2
    exact h2
  rw [h1]

/-- Periodicity of $z(\tau, T)$ at the endpoints of $[0, T]$: $z(0, T) = z(T, T)$. -/
theorem zOutput_zero_eq_self {T : ℝ} (hT : 0 < T) :
    sys.zOutput 0 T = sys.zOutput T T := by
  rw [sys.zOutput_self hT, zOutput_apply, zero_smul, NormedSpace.exp_zero, one_mul,
    sys.inv_one_sub_exp_smul_A_mulVec_B hT]
  simp

/-- Strict positivity of $z(\tau, T)$ for all $\tau \ge 0$ and $T > 0$. -/
theorem zOutput_pos {τ T : ℝ} (hτ : 0 ≤ τ) (hT : 0 < T) :
    0 < sys.zOutput τ T := by
  rw [zOutput_apply, ← mulVec_mulVec, sys.inv_one_sub_exp_smul_A_mulVec_B hT]
  simp only [mulVec, dotProduct, Fin.sum_univ_three, Pi.add_apply, B_zero, B_one, B_two, add_zero]
  have h0 : 0 ≤ NormedSpace.exp (τ • sys.A) 2 0 * (sys.fixedPointUnit T 0 + 1) :=
    mul_nonneg (sys.exp_smul_A_nonneg hτ 2 0)
      (by linarith [sys.fixedPointUnit_pos hT 0])
  have h1 : 0 ≤ NormedSpace.exp (τ • sys.A) 2 1 * sys.fixedPointUnit T 1 :=
    mul_nonneg (sys.exp_smul_A_nonneg hτ 2 1) (sys.fixedPointUnit_pos hT 1).le
  have h2 : 0 < NormedSpace.exp (τ • sys.A) 2 2 * sys.fixedPointUnit T 2 :=
    mul_pos (sys.exp_smul_A_diag_pos τ 2) (sys.fixedPointUnit_pos hT 2)
  linarith

end CascadeSystem

end Papers.arxiv_2601_12210

end
