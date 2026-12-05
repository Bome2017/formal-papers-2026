module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiyang Zhang, Kenneth W. Shum,
   "Formalization of Line Search Methods by Lean", arXiv:2606.25412,
   https://arxiv.org/abs/2606.25412. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25412.LineSearchConditions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Zoutendijk Convergence Analysis and Global Gradient Convergence

Formalization of Section 4 of Yiyang Zhang and Kenneth W. Shum,
*Formalization of Line Search Methods by Lean* (`arXiv:2606.25412`).

We define the cosine `cosTheta` of the angle between the negative gradient and the search
direction, prove the one-step Zoutendijk sufficient-decrease bound `zoutendijkStepCore`, derive
both the finite-horizon prefix bound (`zoutendijkTheorem`) and infinite-series summability
(`zoutendijkSeriesSummable`, `zoutendijkSeriesTsumLe`) for Theorem 4.1, formalize the
subsequence contradiction core (`subseq_sum_le_full_sum`, `globalConvergenceCore`) and positive
gradient-norm infimum convergence theorems (`gradient_norm_inf_zero`, `globalConvergence`), and
construct an explicit intended-domain witness (`exists_zoutendijk_witness`) confirming that all
hypotheses of `zoutendijkTheorem` are jointly satisfiable.

## Main declarations

- **Angle cosine & one-step Zoutendijk inequality**: `cosTheta`, `cosTheta_def`,
  `cosTheta_nonneg_of_isDescentDirection`, `cosTheta_neg_grad_eq_one`,
  `cosTheta_neg_grad_sq_eq_one`, `zoutendijkStepCore`.
- **Zoutendijk Theorem (Theorem 4.1)**: `zoutendijk_general_prefix_le`, `zoutendijkTheorem`,
  `zoutendijkSeriesSummable`, `zoutendijkSeriesTsumLe`.
- **Global convergence of gradient norms**: `subseq_sum_le_full_sum`, `globalConvergenceCore`,
  `gradient_norm_inf_zero`, `globalConvergence`, `steepestDescentWolfeGlobalConvergence`.
- **Intended-domain non-vacuity witnesses**: `exists_general_zoutendijk_witness`,
  `exists_globalConvergence_witness`.

## Source correspondence

- `linesearch_arxiv.tex` (`arXiv:2606.25412`):
  - Section 4 (`lines 785–905`, Theorem 4.1): `cosTheta` (`cos_theta`), `zoutendijkStepCore`,
    `zoutendijkTheorem`, `zoutendijkSeriesSummable`, `zoutendijkSeriesTsumLe`.
  - Section 4 (`lines 907–1022`): `subseq_sum_le_full_sum`, `globalConvergenceCore`,
    `cosTheta_neg_grad_eq_one` (`cos_theta_neg_grad_eq_one`), `cosTheta_neg_grad_sq_eq_one`
    (`cos_theta_neg_grad_sq_eq_one`), `gradient_norm_inf_zero`, `globalConvergence`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2606_25412

section AngleCosine

variable {n : ℕ}

/-- Cosine of the angle between the negative gradient `-grad x` and the search direction `d`
(`cos_theta`). -/
noncomputable def cosTheta
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪grad x, d⟫ / (‖grad x‖ * ‖d‖)

/-- Definitional unfolding of `cosTheta`. -/
theorem cosTheta_def
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x d : EuclideanSpace ℝ (Fin n)) :
    cosTheta grad x d = -⟪grad x, d⟫ / (‖grad x‖ * ‖d‖) := rfl

/-- Along any descent direction, `cosTheta grad x d` is nonnegative. -/
theorem cosTheta_nonneg_of_isDescentDirection
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x d : EuclideanSpace ℝ (Fin n)} (hdesc : isDescentDirection grad x d) :
    0 ≤ cosTheta grad x d := by
  rw [cosTheta_def]
  exact div_nonneg (neg_nonneg.mpr hdesc.le) (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- For the steepest-descent direction `d = -grad x` with `‖grad x‖ ≠ 0`, `cosTheta = 1`
(`cos_theta_neg_grad_eq_one`). -/
theorem cosTheta_neg_grad_eq_one
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (hgx : ‖grad x‖ ≠ 0) :
    cosTheta grad x (-grad x) = 1 := by
  rw [cosTheta_def, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq, norm_neg, ← sq]
  exact div_self (pow_ne_zero 2 hgx)

/-- For the steepest-descent direction `d = -grad x` with `‖grad x‖ ≠ 0`, `(cosTheta)^2 = 1`
(`cos_theta_neg_grad_sq_eq_one`). -/
theorem cosTheta_neg_grad_sq_eq_one
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x : EuclideanSpace ℝ (Fin n)) (hgx : ‖grad x‖ ≠ 0) :
    (cosTheta grad x (-grad x)) ^ 2 = 1 := by
  rw [cosTheta_neg_grad_eq_one x hgx, one_pow]

end AngleCosine

section Zoutendijk

variable {n : ℕ}

/-- One-step Zoutendijk sufficient decrease bound combining the Wolfe conditions and gradient
Lipschitz continuity (`zoutendijkStepCore`). -/
theorem zoutendijkStepCore
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (x d : EuclideanSpace ℝ (Fin n)) (α c₁ c₂ L : ℝ)
    (hL : L > 0)
    (hwolfe : wolfe f grad x d α c₁ c₂)
    (hdesc : ⟪grad x, d⟫ < 0)
    (hd : ‖d‖ ≠ 0)
    (hgrad : ‖grad x‖ ≠ 0)
    (hc₁ : 0 < c₁)
    (hα_pos : α > 0)
    (hgradLip : gradLipschitz grad L) :
    f x - f (x + α • d) ≥
      c₁ * (1 - c₂) / L * (cosTheta grad x d) ^ 2 * ‖grad x‖ ^ 2 := by
  set s : ℝ := -⟪grad x, d⟫
  have hs : 0 < s := neg_pos.mpr hdesc
  have hcurv : (1 - c₂) * s ≤ ⟪grad (x + α • d) - grad x, d⟫ := by
    have h1 := wolfeCurvatureIneqMain f grad x d α c₁ c₂ hwolfe
    have h2 : (c₂ - 1) * ⟪grad x, d⟫ = (1 - c₂) * s := by dsimp [s]; ring
    linarith
  have hlip : ⟪grad (x + α • d) - grad x, d⟫ ≤ L * α * ‖d‖ ^ 2 := by
    calc ⟪grad (x + α • d) - grad x, d⟫
        ≤ ‖grad (x + α • d) - grad x‖ * ‖d‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖(x + α • d) - x‖) * ‖d‖ :=
          mul_le_mul_of_nonneg_right (hgradLip _ _) (norm_nonneg d)
      _ = L * α * ‖d‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hα_pos.le]
          ring
  have hd_pos : 0 < ‖d‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hd)
  have hden_pos : 0 < L * ‖d‖ ^ 2 := mul_pos hL (sq_pos_of_pos hd_pos)
  have hα_lb : (1 - c₂) * s / (L * ‖d‖ ^ 2) ≤ α := by
    rw [div_le_iff₀ hden_pos]
    linarith
  have harm : c₁ * α * s ≤ f x - f (x + α • d) := by
    have h1 := hwolfe.1
    have h2 : c₁ * α * ⟪grad x, d⟫ = -(c₁ * α * s) := by dsimp [s]; ring
    linarith
  have hmul : c₁ * s * ((1 - c₂) * s / (L * ‖d‖ ^ 2)) ≤ f x - f (x + α • d) := by
    calc c₁ * s * ((1 - c₂) * s / (L * ‖d‖ ^ 2))
        ≤ c₁ * s * α := mul_le_mul_of_nonneg_left hα_lb (mul_pos hc₁ hs).le
      _ = c₁ * α * s := by ring
      _ ≤ f x - f (x + α • d) := harm
  have halg :
      c₁ * (1 - c₂) / L * (cosTheta grad x d) ^ 2 * ‖grad x‖ ^ 2 =
        c₁ * s * ((1 - c₂) * s / (L * ‖d‖ ^ 2)) := by
    dsimp [cosTheta, s]
    field_simp [hL.ne', hgrad, hd]
  linarith

/-- General-direction Zoutendijk finite prefix inequality for any iterative sequence
`xSeq (k + 1) = xSeq k + αSeq k • dSeq k` satisfying the Wolfe conditions. -/
theorem zoutendijk_general_prefix_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin n)) (αSeq : ℕ → ℝ)
    (c₁ c₂ L m : ℝ)
    (hc₁ : 0 < c₁) (hc₂ : c₂ < 1) (hL : 0 < L)
    (hgradLip : gradLipschitz grad L)
    (hbb : ∀ x : EuclideanSpace ℝ (Fin n), m ≤ f x)
    (hstep : ∀ k, xSeq (k + 1) = xSeq k + αSeq k • dSeq k)
    (hwolfe : ∀ k, wolfe f grad (xSeq k) (dSeq k) (αSeq k) c₁ c₂)
    (hdesc : ∀ k, isDescentDirection grad (xSeq k) (dSeq k))
    (hd : ∀ k, ‖dSeq k‖ ≠ 0)
    (hgrad : ∀ k, ‖grad (xSeq k)‖ ≠ 0)
    (hα_pos : ∀ k, 0 < αSeq k)
    (k : ℕ) :
    ∑ i ∈ Finset.range k,
      (cosTheta grad (xSeq i) (dSeq i)) ^ 2 * ‖grad (xSeq i)‖ ^ 2 ≤
        L / (c₁ * (1 - c₂)) * (f (xSeq 0) - m) := by
  set c : ℝ := c₁ * (1 - c₂) / L
  have hc_pos : 0 < c := div_pos (mul_pos hc₁ (sub_pos.mpr hc₂)) hL
  have hsum_step :
      ∑ i ∈ Finset.range k,
        c * ((cosTheta grad (xSeq i) (dSeq i)) ^ 2 * ‖grad (xSeq i)‖ ^ 2) ≤
        f (xSeq 0) - f (xSeq k) := by
    calc ∑ i ∈ Finset.range k,
          c * ((cosTheta grad (xSeq i) (dSeq i)) ^ 2 * ‖grad (xSeq i)‖ ^ 2)
        ≤ ∑ i ∈ Finset.range k, (f (xSeq i) - f (xSeq (i + 1))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcore := zoutendijkStepCore (xSeq i) (dSeq i) (αSeq i) c₁ c₂ L
            hL (hwolfe i) (hdesc i) (hd i) (hgrad i) hc₁ (hα_pos i) hgradLip
          rw [hstep i]
          dsimp [c]
          linarith
      _ = f (xSeq 0) - f (xSeq k) := Finset.sum_range_sub' (fun i ↦ f (xSeq i)) k
  rw [← Finset.mul_sum] at hsum_step
  have hbound : c * (∑ i ∈ Finset.range k,
      (cosTheta grad (xSeq i) (dSeq i)) ^ 2 * ‖grad (xSeq i)‖ ^ 2) ≤
      f (xSeq 0) - m := by
    linarith [hbb (xSeq k)]
  have hdiv := (le_div_iff₀' hc_pos).mpr hbound
  have hinv : (f (xSeq 0) - m) / c = L / (c₁ * (1 - c₂)) * (f (xSeq 0) - m) := by
    dsimp [c]
    field_simp [hL.ne', hc₁.ne', (sub_pos.mpr hc₂).ne']
  linarith

/-- **Zoutendijk Theorem (Theorem 4.1, finite prefix bound)** (`zoutendijkTheorem`): along the
steepest-descent backtracking sequence `xSeq` satisfying the Wolfe conditions, every `k`-step
prefix sum of `cos^2 θ_i * ‖∇ f(x_i)‖^2` is uniformly bounded by
`L / (c₁ * (1 - c₂)) * (f x₀ - m)`. -/
theorem zoutendijkTheorem
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (c₁ γ α₀ L c₂ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hgradLip : gradLipschitz grad L)
    (hbb : ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), f x ≥ m)
    (hfo : firstOrderApprox f grad)
    (hL : L > 0)
    (hc₂ : 0 < c₂ ∧ c₂ < 1)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hwolfe_all :
      ∀ k,
        wolfe f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          (btAlpha f grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
            c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo)
          c₁ c₂)
    (hα_pos_all :
      ∀ k,
        btAlpha f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo > 0)
    (hgrad_ne_zero :
      ∀ k,
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ ≠ 0)
    (k : ℕ) :
    ∑ i ∈ Finset.range k,
      (cosTheta grad
        (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
        (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i))) ^ 2
      * ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2
      ≤ L / (c₁ * (1 - c₂)) * (f x₀ - Classical.choose hbb) := by
  exact zoutendijk_general_prefix_le
    (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo)
    (fun i ↦ -grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i))
    (fun i ↦ btAlpha f grad
      (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
      (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i))
      c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo)
    c₁ c₂ L (Classical.choose hbb)
    hc₁.1 hc₂.2 hL hgradLip
    (Classical.choose_spec hbb)
    (fun _ ↦ rfl)
    hwolfe_all
    (fun i ↦ hdesc_all _)
    (fun i ↦ by simpa only [norm_neg] using hgrad_ne_zero i)
    hgrad_ne_zero
    hα_pos_all
    k

/-- **Zoutendijk Theorem (Theorem 4.1, infinite-series summability)**: the series
`∑' k, cos^2 θ_k * ‖∇ f(x_k)‖^2` converges (`Summable`). -/
theorem zoutendijkSeriesSummable
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (c₁ γ α₀ L c₂ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hgradLip : gradLipschitz grad L)
    (hbb : ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), f x ≥ m)
    (hfo : firstOrderApprox f grad)
    (hL : L > 0)
    (hc₂ : 0 < c₂ ∧ c₂ < 1)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hwolfe_all :
      ∀ k,
        wolfe f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          (btAlpha f grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
            c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo)
          c₁ c₂)
    (hα_pos_all :
      ∀ k,
        btAlpha f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo > 0)
    (hgrad_ne_zero :
      ∀ k,
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ ≠ 0) :
    Summable (fun i ↦
      (cosTheta grad
        (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
        (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i))) ^ 2
      * ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2) :=
  summable_of_sum_range_le (fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (zoutendijkTheorem c₁ γ α₀ L c₂ hc₁ hγ hα₀ hgradLip hbb hfo hL hc₂
      hdesc_all hwolfe_all hα_pos_all hgrad_ne_zero)

/-- Infinite-series upper bound `∑' k, cos^2 θ_k * ‖∇ f(x_k)‖^2 ≤ L / (c₁ * (1 - c₂)) *
(f x₀ - Classical.choose hbb)` (Theorem 4.1). -/
theorem zoutendijkSeriesTsumLe
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (c₁ γ α₀ L c₂ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hgradLip : gradLipschitz grad L)
    (hbb : ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), f x ≥ m)
    (hfo : firstOrderApprox f grad)
    (hL : L > 0)
    (hc₂ : 0 < c₂ ∧ c₂ < 1)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hwolfe_all :
      ∀ k,
        wolfe f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          (btAlpha f grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
            c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo)
          c₁ c₂)
    (hα_pos_all :
      ∀ k,
        btAlpha f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo > 0)
    (hgrad_ne_zero :
      ∀ k,
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ ≠ 0) :
    (∑' i,
      (cosTheta grad
        (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
        (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i))) ^ 2
      * ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2)
      ≤ L / (c₁ * (1 - c₂)) * (f x₀ - Classical.choose hbb) :=
  (zoutendijkSeriesSummable c₁ γ α₀ L c₂ hc₁ hγ hα₀ hgradLip hbb hfo hL hc₂
    hdesc_all hwolfe_all hα_pos_all hgrad_ne_zero).tsum_le_of_sum_range_le
    (zoutendijkTheorem c₁ γ α₀ L c₂ hc₁ hγ hα₀ hgradLip hbb hfo hL hc₂
      hdesc_all hwolfe_all hα_pos_all hgrad_ne_zero)

end Zoutendijk

section GlobalConvergence

variable {n : ℕ}

/-- Monotonicity of partial sums along a strictly increasing index subsequence `φ` for any
nonnegative sequence `a : ℕ → ℝ` (`subseq_sum_le_full_sum`). -/
theorem subseq_sum_le_full_sum
    (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (φ : ℕ → ℕ) (hφ : StrictMono φ) (K : ℕ) :
    ∑ j ∈ Finset.range K, a (φ j) ≤ ∑ i ∈ Finset.range (φ K), a i := by
  have himg :
      ∑ j ∈ Finset.range K, a (φ j) = ∑ i ∈ (Finset.range K).image φ, a i :=
    (Finset.sum_image fun _ _ _ _ h ↦ hφ.injective h).symm
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ ↦ ha i
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨j, hj, rfl⟩
  exact Finset.mem_range.mpr (hφ (Finset.mem_range.mp hj))

/-- Contradiction core for global gradient convergence (`globalConvergenceCore`): uniform prefix
boundedness of the Zoutendijk sum is incompatible with a strictly increasing subsequence on which
`‖grad (x_k)‖^2 ≥ ε^2 > 0` and `cos^2 θ_k = 1`. -/
theorem globalConvergenceCore
    (n : ℕ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x₀ : EuclideanSpace ℝ (Fin n))
    (c₁ γ α₀ L : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad)
    (hZ :
      ∀ k,
        ∑ i ∈ Finset.range k,
          cosTheta grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)) ^ 2
          * ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2
        ≤ L)
    (ε : ℝ) (hε : ε > 0)
    (φ : ℕ → ℕ)
    (hmono : StrictMono φ)
    (hlower :
      ∀ k,
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo (φ k))‖ ^ 2 ≥ ε ^ 2)
    (hcos :
      ∀ k,
        cosTheta grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo (φ k))
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo (φ k))) ^ 2
        = 1) :
    False := by
  let a : ℕ → ℝ := fun i ↦
    cosTheta grad
      (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
      (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)) ^ 2
    * ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2
  have ha_nonneg : ∀ i, 0 ≤ a i := fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (L / ε ^ 2)
  have hKL : L < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hK
  have hsub : (K : ℝ) * ε ^ 2 ≤ ∑ j ∈ Finset.range K, a (φ j) := by
    calc (K : ℝ) * ε ^ 2
        = ∑ _j ∈ Finset.range K, ε ^ 2 := by simp
      _ ≤ ∑ j ∈ Finset.range K, a (φ j) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          dsimp [a]
          rw [hcos j, one_mul]
          exact hlower j
  have hfull := subseq_sum_le_full_sum a ha_nonneg φ hmono K
  linarith [hZ (φ K)]

/-- General infimum-zero lemma for steepest-descent Zoutendijk bounds
(`gradient_norm_inf_zero`): if the prefix sums of `cos^2 θ_i * ‖grad (xs i)‖^2` are uniformly
bounded by `L`, then `inf_k ‖grad (xs k)‖ = 0`. -/
theorem gradient_norm_inf_zero
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (xs : ℕ → EuclideanSpace ℝ (Fin n)) (L : ℝ)
    (hZ : ∀ k,
      ∑ i ∈ Finset.range k,
        cosTheta grad (xs i) (-grad (xs i)) ^ 2 * ‖grad (xs i)‖ ^ 2 ≤ L) :
    ∀ ε > 0, ∃ k, ‖grad (xs k)‖ < ε := by
  intro ε hε
  by_contra! hall
  let a : ℕ → ℝ := fun i ↦
    cosTheta grad (xs i) (-grad (xs i)) ^ 2 * ‖grad (xs i)‖ ^ 2
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨K, hK⟩ := exists_nat_gt (L / ε ^ 2)
  have hKL : L < (K : ℝ) * ε ^ 2 := (div_lt_iff₀ hε2).mp hK
  have hsum : (K : ℝ) * ε ^ 2 ≤ ∑ i ∈ Finset.range K, a i := by
    calc (K : ℝ) * ε ^ 2
        = ∑ _i ∈ Finset.range K, ε ^ 2 := by simp
      _ ≤ ∑ i ∈ Finset.range K, a i := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hne : ‖grad (xs i)‖ ≠ 0 := by linarith [hall i]
          dsimp [a]
          rw [cosTheta_neg_grad_sq_eq_one (xs i) hne, one_mul]
          exact sq_le_sq' (by linarith [hall i]) (hall i)
  linarith [hZ K]

/-- **Global Convergence of Steepest Descent (`globalConvergence`)**: under the Zoutendijk
prefix bound `hZ`, the steepest-descent sequence `xSeq` satisfies
`liminf_{k → ∞} ‖∇ f(x_k)‖ = 0`, i.e. `∀ ε > 0, ∃ k, ‖∇ f(x_k)‖ < ε`. -/
theorem globalConvergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (c₁ γ α₀ L : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hfo : firstOrderApprox f grad)
    (hZ : ∀ k,
      ∑ i ∈ Finset.range k,
        cosTheta grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)) ^ 2 *
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2 ≤ L) :
    ∀ ε > 0, ∃ k,
      ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ < ε :=
  gradient_norm_inf_zero (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo) L hZ

/-- End-to-end global gradient convergence combining `zoutendijkTheorem` and
`globalConvergence`. -/
theorem steepestDescentWolfeGlobalConvergence
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {grad : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (c₁ γ α₀ L c₂ : ℝ)
    (hc₁ : 0 < c₁ ∧ c₁ < 1)
    (hγ : 0 < γ ∧ γ < 1)
    (hα₀ : α₀ > 0)
    (hgradLip : gradLipschitz grad L)
    (hbb : ∃ m : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), f x ≥ m)
    (hfo : firstOrderApprox f grad)
    (hL : L > 0)
    (hc₂ : 0 < c₂ ∧ c₂ < 1)
    (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
    (hwolfe_all :
      ∀ k,
        wolfe f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          (btAlpha f grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
            c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo)
          c₁ c₂)
    (hα_pos_all :
      ∀ k,
        btAlpha f grad
          (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)
          (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k))
          c₁ γ α₀ (hdesc_all _) hc₁ hγ hα₀ hfo > 0)
    (hgrad_ne_zero :
      ∀ k,
        ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ ≠ 0) :
    ∀ ε > 0, ∃ k,
      ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo k)‖ < ε :=
  globalConvergence c₁ γ α₀ (L / (c₁ * (1 - c₂)) * (f x₀ - Classical.choose hbb))
    hc₁ hγ hα₀ hdesc_all hfo
    (zoutendijkTheorem c₁ γ α₀ L c₂ hc₁ hγ hα₀ hgradLip hbb hfo hL hc₂
      hdesc_all hwolfe_all hα_pos_all hgrad_ne_zero)

end GlobalConvergence

section NonVacuity

private noncomputable def witnessObj1D (t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2) - t

private noncomputable def witnessGrad1D (t : ℝ) : ℝ :=
  t / Real.sqrt (1 + t ^ 2) - 1

private lemma witnessObj1D_pos (t : ℝ) : 0 < witnessObj1D t := by
  have h1 : t ^ 2 < 1 + t ^ 2 := by linarith
  have h2 : |t| < Real.sqrt (1 + t ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg t) h1
  have h3 : t ≤ |t| := le_abs_self t
  dsimp [witnessObj1D]
  linarith

private lemma witnessGrad1D_neg (t : ℝ) : witnessGrad1D t < 0 := by
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h1 : t < Real.sqrt (1 + t ^ 2) := by
    have hlt : |t| < Real.sqrt (1 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg t) (by linarith)
    linarith [le_abs_self t]
  dsimp [witnessGrad1D]
  rw [sub_lt_zero, div_lt_one hs_pos]
  exact h1

private lemma hasDerivAt_witnessObj1D (t : ℝ) :
    HasDerivAt witnessObj1D (witnessGrad1D t) t := by
  have hpos : 1 + t ^ 2 ≠ 0 := by positivity
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      (2 * t / (2 * Real.sqrt (1 + t ^ 2))) t :=
    hsq.sqrt hpos
  refine (hsqrt.sub (hasDerivAt_id t)).congr_deriv ?_
  simp only [witnessGrad1D]
  ring

private lemma hasDerivAt_witnessGrad1D (t : ℝ) :
    HasDerivAt witnessGrad1D (1 / ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))) t := by
  have hpos : 0 < 1 + t ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add (1 : ℝ))
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
      (t / Real.sqrt (1 + t ^ 2)) t := by
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    ring
  have hdiv := (hasDerivAt_id t).div hsqrt hs_pos.ne'
  refine (hdiv.sub_const (1 : ℝ)).congr_deriv ?_
  have hsq_eq : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
  rw [hsq_eq]
  field_simp [hs_pos.ne', hpos.ne']
  rw [hsq_eq]
  dsimp only [id_eq]
  ring

private lemma witnessGrad1D_lipschitz : LipschitzWith 1 witnessGrad1D := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (hasDerivAt_witnessGrad1D t).differentiableAt)
    fun t ↦ ?_
  rw [(hasDerivAt_witnessGrad1D t).deriv, Real.nnNorm_of_nonneg (by positivity)]
  rw [← NNReal.coe_le_coe, NNReal.coe_one]
  have h1 : 1 ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
  have h2 : 1 ≤ Real.sqrt (1 + t ^ 2) :=
    Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt h1)
  have hprod : 1 ≤ (1 + t ^ 2) * Real.sqrt (1 + t ^ 2) := by nlinarith
  exact div_le_one_of_le₀ hprod (by positivity)

/-- **Joint intended-domain non-vacuity witness for Zoutendijk's inequality**: on
`EuclideanSpace ℝ (Fin 1)`, the quadratic objective `f(x) = ‖x‖² / 2` with iterates
`x_k = (1 / 2)^k • e_0`, `d_k = -∇ f(x_k)`, `α_k = 1 / 2`, `c₁ = 1 / 4`, `c₂ = 3 / 4`, `L = 1`,
and `m = 0` simultaneously satisfies every hypothesis of `zoutendijk_general_prefix_le`. -/
theorem exists_general_zoutendijk_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (xSeq dSeq : ℕ → EuclideanSpace ℝ (Fin 1))
      (αSeq : ℕ → ℝ)
      (c₁ c₂ L m : ℝ)
      (_ : 0 < c₁) (_ : c₂ < 1) (_ : 0 < L)
      (_ : gradLipschitz grad L)
      (_ : ∀ x : EuclideanSpace ℝ (Fin 1), m ≤ f x)
      (_ : ∀ k, xSeq (k + 1) = xSeq k + αSeq k • dSeq k)
      (_ : ∀ k, wolfe f grad (xSeq k) (dSeq k) (αSeq k) c₁ c₂)
      (_ : ∀ k, isDescentDirection grad (xSeq k) (dSeq k))
      (_ : ∀ k, ‖dSeq k‖ ≠ 0)
      (_ : ∀ k, ‖grad (xSeq k)‖ ≠ 0),
      ∀ k, 0 < αSeq k := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ ((1 / 2 : ℝ) ^ k) • x₀
  let dSeq : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ -xSeq k
  let αSeq : ℕ → ℝ := fun _ ↦ 1 / 2
  have hx₀_ne : x₀ ≠ 0 := by
    intro hzero
    have h0 : x₀ 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrFun (congrArg WithLp.ofLp hzero) 0
    norm_num [x₀] at h0
  have hxSeq_ne : ∀ k, xSeq k ≠ 0 := fun k ↦
    smul_ne_zero (pow_ne_zero k (by norm_num)) hx₀_ne
  refine ⟨f, id, xSeq, dSeq, αSeq, 1 / 4, 3 / 4, 1, 0,
    by norm_num, by norm_num, by norm_num,
    TauCeti.hasLipschitzGrad_half_norm_sq.lipschitz,
    fun x ↦ by dsimp [f]; positivity,
    fun k ↦ ?_, fun k ↦ ?_,
    fun k ↦ isDescentDirection_neg_grad (hxSeq_ne k),
    fun k ↦ by simpa [dSeq] using hxSeq_ne k,
    fun k ↦ norm_ne_zero_iff.mpr (hxSeq_ne k),
    fun _ ↦ by norm_num⟩
  · dsimp [xSeq, dSeq, αSeq]
    rw [pow_succ']
    module
  · have hhalf : xSeq k + (1 / 2 : ℝ) • (-xSeq k) = (1 / 2 : ℝ) • xSeq k := by module
    rw [wolfe_iff]
    refine ⟨?_, ?_⟩
    · dsimp [f, dSeq, αSeq]
      rw [hhalf, norm_smul, Real.norm_of_nonneg (by norm_num), inner_neg_right,
        real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖xSeq k‖]
    · dsimp [dSeq, αSeq]
      rw [hhalf, real_inner_smul_left, inner_neg_right, real_inner_self_eq_norm_sq]
      nlinarith [sq_nonneg ‖xSeq k‖]

/-- **Joint intended-domain non-vacuity witness for global convergence**: on
`EuclideanSpace ℝ (Fin 1)`, the smooth strictly convex objective `f(x) = √(1 + x₀²) - x₀` with
`c₁ = 1 / 4`, `γ = 1 / 2`, `α₀ = 1`, `L = 4 * f 0`, and `x₀ = 0` simultaneously satisfies every
hypothesis of `globalConvergence`. -/
theorem exists_globalConvergence_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x₀ : EuclideanSpace ℝ (Fin 1))
      (c₁ γ α₀ L : ℝ)
      (hc₁ : 0 < c₁ ∧ c₁ < 1)
      (hγ : 0 < γ ∧ γ < 1)
      (hα₀ : α₀ > 0)
      (hdesc_all : ∀ x, isDescentDirection grad x (-grad x))
      (hfo : firstOrderApprox f grad),
      ∀ k,
        ∑ i ∈ Finset.range k,
          cosTheta grad
            (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)
            (-grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)) ^ 2 *
          ‖grad (xSeq f grad x₀ c₁ γ α₀ hc₁ hγ hα₀ hdesc_all hfo i)‖ ^ 2 ≤ L := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ witnessObj1D (x 0)
  let grad : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ witnessGrad1D (x 0))
  have hnorm_const : ∀ r : ℝ, ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ = |r| := by
    intro r
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ ^ 2 = |r| ^ 2 := by
      rw [norm_sq_eq_inner, inner_eq_sum]
      simp [sq]
    have h1 : 0 ≤ ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ r)‖ := norm_nonneg _
    have h2 : 0 ≤ |r| := abs_nonneg _
    nlinarith
  have hfderiv : ∀ x : EuclideanSpace ℝ (Fin 1), HasFDerivAt f (innerSL ℝ (grad x)) x := by
    intro x
    have hcoord : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    refine ((hasDerivAt_witnessObj1D (x 0)).comp_hasFDerivAt x hcoord).congr_fderiv ?_
    ext v
    change witnessGrad1D (x 0) * v 0 = ⟪grad x, v⟫
    rw [inner_eq_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    rfl
  have hgradLip : gradLipschitz grad 1 := by
    intro x y
    have hdiff_eq : grad x - grad y =
        WithLp.toLp 2 (fun _ : Fin 1 ↦ witnessGrad1D (x 0) - witnessGrad1D (y 0)) := rfl
    have hnorm_sub : ‖grad x - grad y‖ = |witnessGrad1D (x 0) - witnessGrad1D (y 0)| := by
      rw [hdiff_eq, hnorm_const]
    have hcoord_le : |x 0 - y 0| ≤ ‖x - y‖ := by
      have hsq : |x 0 - y 0| ^ 2 ≤ ‖x - y‖ ^ 2 := by
        rw [norm_sq_eq_inner, inner_eq_sum]
        simp [sq]
      have h1 : 0 ≤ |x 0 - y 0| := abs_nonneg _
      have h2 : 0 ≤ ‖x - y‖ := norm_nonneg _
      nlinarith
    have h1d : |witnessGrad1D (x 0) - witnessGrad1D (y 0)| ≤ |x 0 - y 0| := by
      simpa [Real.norm_eq_abs] using witnessGrad1D_lipschitz.norm_sub_le (x 0) (y 0)
    rw [hnorm_sub, one_mul]
    exact h1d.trans hcoord_le
  have hsmooth : TauCeti.HasLipschitzGrad 1 f grad :=
    TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, hfderiv, hgradLip⟩
  have hgrad_ne : ∀ x : EuclideanSpace ℝ (Fin 1), grad x ≠ 0 := by
    intro x hzero
    have h0 : grad x 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrFun (congrArg WithLp.ofLp hzero) 0
    have hval : witnessGrad1D (x 0) = 0 := h0
    linarith [witnessGrad1D_neg (x 0)]
  have hc₁ : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 := by norm_num
  have hγ : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hα₀ : (1 : ℝ) > 0 := by norm_num
  have hfo : firstOrderApprox f grad := firstOrderApprox_of_hasFDerivAt hfderiv
  have hdesc_all : ∀ x, isDescentDirection grad x (-grad x) :=
    fun x ↦ isDescentDirection_neg_grad (hgrad_ne x)
  have hbt_one : ∀ x,
      btAlpha f grad x (-grad x) (1 / 4) (1 / 2) 1 (hdesc_all x) hc₁ hγ hα₀ hfo = 1 := by
    intro x
    have harm0 : armijo f grad x (-grad x) (backtrackPow (1 / 2) 1 0) (1 / 4) := by
      rw [backtrackPow_zero, armijo_iff]
      have hdesc_le := hsmooth.apply_le_add_inner_add_div_norm_sq x (x + (1 : ℝ) • (-grad x))
      have hdiff : (x + (1 : ℝ) • (-grad x)) - x = -grad x := by module
      rw [hdiff, inner_neg_right, real_inner_self_eq_norm_sq, norm_neg] at hdesc_le
      rw [inner_neg_right, real_inner_self_eq_norm_sq]
      linarith [sq_nonneg ‖grad x‖]
    have hidx0 :
        btIndex f grad x (-grad x) (1 / 4) (1 / 2) 1 (hdesc_all x) hc₁ hγ hα₀ hfo = 0 := by
      by_contra hne
      exact btIndex_least f grad x (-grad x) (1 / 4) (1 / 2) 1
        (hdesc_all x) hc₁ hγ hα₀ hfo 0 (Nat.pos_of_ne_zero hne) harm0
    rw [btAlpha_def, hidx0, backtrackPow_zero]
  refine ⟨f, grad, 0, 1 / 4, 1 / 2, 1, 4 * f 0, hc₁, hγ, hα₀, hdesc_all, hfo, fun k ↦ ?_⟩
  let xs := xSeq f grad 0 (1 / 4) (1 / 2) 1 hc₁ hγ hα₀ hdesc_all hfo
  have hstep_dec : ∀ i, ‖grad (xs i)‖ ^ 2 ≤ 4 * (f (xs i) - f (xs (i + 1))) := by
    intro i
    have harm := btAlpha_armijo f grad (xs i) (-grad (xs i)) (1 / 4) (1 / 2) 1
      (hdesc_all (xs i)) hc₁ hγ hα₀ hfo
    rw [hbt_one (xs i), armijo_iff, inner_neg_right, real_inner_self_eq_norm_sq] at harm
    have hsucc : xs (i + 1) = xs i + (1 : ℝ) • (-grad (xs i)) := by
      dsimp [xs]
      rw [nextX_def, hbt_one]
    rw [hsucc]
    linarith
  calc ∑ i ∈ Finset.range k,
        cosTheta grad (xs i) (-grad (xs i)) ^ 2 * ‖grad (xs i)‖ ^ 2
      = ∑ i ∈ Finset.range k, ‖grad (xs i)‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [cosTheta_neg_grad_sq_eq_one (xs i) (norm_ne_zero_iff.mpr (hgrad_ne (xs i))), one_mul]
    _ ≤ ∑ i ∈ Finset.range k, 4 * (f (xs i) - f (xs (i + 1))) :=
        Finset.sum_le_sum fun i _ ↦ hstep_dec i
    _ = 4 * (f (xs 0) - f (xs k)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub' (fun i ↦ f (xs i)) k]
    _ ≤ 4 * f 0 := by
        have hfk_nonneg : 0 ≤ f (xs k) := (witnessObj1D_pos (xs k 0)).le
        have hx0 : xs 0 = 0 := rfl
        rw [hx0]
        linarith

end NonVacuity

end Papers.arxiv_2606_25412
