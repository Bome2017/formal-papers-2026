module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yesom Park, Stanley Osher, "Scalable
   Fixed-Point Framework for High-Dimensional Hamilton-Jacobi Equations", arXiv:2602.05124 (v1),
   https://arxiv.org/abs/2602.05124. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2602_05124.FixedPointHopfLax
import PaperLib.Analysis.Convex.ConjugateSmoothness
import TauCeti.Analysis.Convex.Differentiability

/-!
# Residual Error Bounds and Iteration Complexity for Picard Hopf--Lax Solvers

Formalizes Section 2.2 (Theorems 2.2 and 2.3) of Yesom Park and Stanley Osher, *Scalable
Fixed-Point Framework for High-Dimensional Hamilton--Jacobi Equations* (`arXiv:2602.05124v1`), over
any complete real inner product space `E`: iterate objective `hopfLaxIterVal` (`u^{(k)}(x, t)`) and
plug-in gradient `hopfLaxIterGrad` (`\nabla u^{(k)} := \nabla g(y^{(k)})` in line 476 of
`main.tex`); residual minimizer bounds, compiling counterexample (`errataHamiltonian`,
`errataInitCost`, `counterexample_unrepaired_solution_error`) refuting literal Part 2, Sharp
Repairs A and B for value error, factor-free gradient error `L_g * ‖r^{(k)}‖` via Baillon--Haddad
cocoercivity and monotonicity of `gradient H`, optimal-control and `picardHopfLaxAlg` early-stopping
bounds; linear contraction, guarded logarithmic complexity `picardIterationBound`, `=O[𝓝[>] 0]` /
`=Θ[𝓝[>] 0]` scaling in `Real.log (1 / ε)`, and `EuclideanSpace ℝ (Fin 1)` non-vacuity and
sharpness witnesses.

## Main declarations

- `hopfLaxIterVal`, `hopfLaxIterGrad`, `inv_smul_sub_picardHopfLaxIter_succ`,
  `norm_sub_hopfLaxMinimizer_le`, `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual`,
  `norm_picardHopfLaxOp_sub_hopfLaxMinimizer_le`, `norm_picardHopfLaxResidual_succ_le`,
  `norm_optimalControl_sub_smul_le`, `fenchelConjugate_hopfLaxMinimizer_ne_top`,
  `hopfLaxConjugateObj_picardHopfLaxIter_eq_coe`.
- `abs_hopfLaxVal_sub_hopfLaxRealObj_le`, `abs_hopfLaxVal_sub_hopfLaxIterVal_le`,
  `abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith`,
  `abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad`, `abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad_max`,
  `errataHamiltonian`, `errataInitCost`, `counterexample_unrepaired_solution_error`,
  `witness_solution_error_repairs_euclidean`.
- `norm_gradient_hopfLaxMinimizer_sub_le`, `norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le`,
  `norm_optimalControl_sub_gradient_hopfLaxIterGrad_le`,
  `picardHopfLaxAlg_error_bounds_of_exists_lt`,
  `picardHopfLaxAlg_gradient_and_control_error_of_exists_lt`.
- `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow`,
  `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_max_pow`, `norm_picardHopfLaxResidual_le_pow`,
  `norm_picardHopfLaxResidual_le_max_pow`, `norm_picardHopfLaxResidual_le_of_log_div_le`,
  `picardIterationBound`, `mul_pow_picardIterationBound_le`,
  `norm_picardHopfLaxResidual_le_of_picardIterationBound_le`, `isBigO_picardIterationBound`,
  `isTheta_picardIterationBound`, `sharpness_gradient_error_constant`,
  `sharpness_iteration_complexity_bound`.

## Source correspondence

- `main.tex`:
  - `\label{thm:residual_error}` (Theorem 2.2, lines 391--491): `hopfLaxIterVal`, `hopfLaxIterGrad`,
    `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual`,
    `counterexample_unrepaired_solution_error`, `abs_hopfLaxVal_sub_hopfLaxIterVal_le`,
    `abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith`,
    `abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad`, `witness_solution_error_repairs_euclidean`,
    `norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le`,
    `norm_optimalControl_sub_gradient_hopfLaxIterGrad_le`,
    `picardHopfLaxAlg_error_bounds_of_exists_lt`.
  - `\label{thm:iteration_complexity}` (Theorem 2.3, lines 494--543):
    `norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow`, `norm_picardHopfLaxResidual_le_pow`,
    `norm_picardHopfLaxResidual_le_of_log_div_le`, `picardIterationBound`,
    `norm_picardHopfLaxResidual_le_of_picardIterationBound_le`, `isBigO_picardIterationBound`,
    `isTheta_picardIterationBound`, `sharpness_iteration_complexity_bound`.

## Formalization notes

Theorem 2.2 Part 2 (`thm:residual_error`, `main.tex`, lines 401--406 and 454--459) claims
`|u(x, t) - u^{(k)}(x, t)| ≤ ((L_{H*} / t + L_g) / (1 - L_F)) * ‖r^{(k)}‖`, mis-simplifying
`t * L_{H*} * (‖y^{(k)} - y*‖ / t)` to `(L_{H*} / t) * ‖y^{(k)} - y*‖` and bounding
`|g(y*) - g(y^{(k)})| ≤ L_g * ‖y^{(k)} - y*‖` when `g` only has an `L_g`-Lipschitz *gradient*:
`counterexample_unrepaired_solution_error` yields `210 < 1000 / 3`, while
`abs_hopfLaxVal_sub_hopfLaxIterVal_le` and `abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad` restore
sharp linear and pure `C^{1,1}` bounds.
-/

public section
noncomputable section

namespace Papers.arxiv_2602_05124

open Asymptotics Filter InnerProductSpace Metric Set
open scoped NNReal RealInnerProductSpace Topology

section NormedHelpers
variable {E : Type*} [NormedAddCommGroup E]
private lemma norm_eq_zero_of_subsingleton [Subsingleton E] (v : E) : ‖v‖ = 0 := by
  rw [Subsingleton.elim v 0, norm_zero]
private lemma lipschitz_nonneg_of_nontrivial [Nontrivial E] {F : E → E} {L : ℝ}
    (hlip : ∀ u v : E, ‖F u - F v‖ ≤ L * ‖u - v‖) : 0 ≤ L := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne E
  exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hlip u v)) (norm_sub_pos_iff.2 huv)
private lemma prod_nonneg_of_nontrivial [Nontrivial E] {F₁ F₂ : E → E} {t L₁ L₂ : ℝ}
    (h₁ : ∀ u v : E, ‖F₁ u - F₁ v‖ ≤ L₁ * ‖u - v‖)
    (h₂ : ∀ u v : E, ‖F₂ u - F₂ v‖ ≤ L₂ * ‖u - v‖) (ht : 0 ≤ t) : 0 ≤ t * L₁ * L₂ :=
  mul_nonneg (mul_nonneg ht (lipschitz_nonneg_of_nontrivial h₁))
    (lipschitz_nonneg_of_nontrivial h₂)
end NormedHelpers
private lemma le_max_zero_mul_of_le {a b L ε : ℝ} (hab : a ≤ L * b) (hb : 0 ≤ b) (hε : b ≤ ε) :
    a ≤ max 0 L * ε :=
  hab.trans ((mul_le_mul_of_nonneg_right (le_max_right 0 L) hb).trans
    (mul_le_mul_of_nonneg_left hε (le_max_left 0 L)))

section HilbertTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-! ### 1. Iterate Objective and Plug-In Gradient Approximations -/
/-- Approximate Hopf--Lax value `hopfLaxRealObj H g t x (picardHopfLaxIter H g t x y₀ k)`. -/
def hopfLaxIterVal (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) : ℝ :=
  hopfLaxRealObj H g t x (picardHopfLaxIter H g t x y₀ k)
theorem hopfLaxIterVal_def (H g : E → ℝ) (t : ℝ) (x y₀ : E) :
    hopfLaxIterVal H g t x y₀ =
      fun k ↦ hopfLaxRealObj H g t x (picardHopfLaxIter H g t x y₀ k) := by
  funext k; rw [hopfLaxIterVal]
@[simp, grind =] theorem hopfLaxIterVal_apply (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    hopfLaxIterVal H g t x y₀ k = hopfLaxRealObj H g t x (picardHopfLaxIter H g t x y₀ k) := by
  rw [hopfLaxIterVal]
/-- Plug-in spatial gradient approximation `gradient g (picardHopfLaxIter H g t x y₀ k)`. -/
def hopfLaxIterGrad (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) : E :=
  gradient g (picardHopfLaxIter H g t x y₀ k)
theorem hopfLaxIterGrad_def (H g : E → ℝ) (t : ℝ) (x y₀ : E) :
    hopfLaxIterGrad H g t x y₀ = fun k ↦ gradient g (picardHopfLaxIter H g t x y₀ k) := by
  funext k; rw [hopfLaxIterGrad]
@[simp, grind =] theorem hopfLaxIterGrad_apply (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    hopfLaxIterGrad H g t x y₀ k = gradient g (picardHopfLaxIter H g t x y₀ k) := by
  rw [hopfLaxIterGrad]
/-- For `t ≠ 0`, `t⁻¹ • (x - y^{(k + 1)})` equals `gradient H (hopfLaxIterGrad H g t x y₀ k)`. -/
theorem inv_smul_sub_picardHopfLaxIter_succ (H g : E → ℝ) {t : ℝ} (ht : t ≠ 0) (x y₀ : E)
    (k : ℕ) : t⁻¹ • (x - picardHopfLaxIter H g t x y₀ (k + 1)) =
      gradient H (hopfLaxIterGrad H g t x y₀ k) := by
  rw [picardHopfLaxIter_succ, picardHopfLaxOp_apply, sub_sub_cancel, inv_smul_smul₀ ht,
    hopfLaxIterGrad_apply]

/-! ### 2. Residual-Based Minimizer, Solution, Gradient, and Control Error Bounds -/
private lemma picardOp_sub_iter_eq_residual (H g : E → ℝ) (t : ℝ) (x y₀ : E) (k : ℕ) :
    picardHopfLaxOp H g t x (picardHopfLaxIter H g t x y₀ k) -
        picardHopfLaxIter H g t x y₀ k = picardHopfLaxResidual H g t x y₀ k := by
  rw [← picardHopfLaxIter_succ, picardHopfLaxResidual_apply]
section MinimizerResidualError
variable {H g : E → ℝ} {L_H L_g : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
include hH_lip hg_lip
/-- A posteriori minimizer error bound at any `y : E` when `0 ≤ t` and `t * L_H * L_g < 1`. -/
theorem norm_sub_hopfLaxMinimizer_le {t : ℝ} (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1)
    (x y : E) : ‖y - hopfLaxMinimizer H g t x‖ ≤
      (1 / (1 - t * L_H * L_g)) * ‖picardHopfLaxOp H g t x y - y‖ := by
  set yStar := hopfLaxMinimizer H g t x
  have hd := dist_picardHopfLaxOp_le hH_lip hg_lip ht x y yStar
  rw [picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x, dist_eq_norm, dist_eq_norm] at hd
  have htri : ‖y - yStar‖ ≤
      ‖picardHopfLaxOp H g t x y - y‖ + ‖picardHopfLaxOp H g t x y - yStar‖ := by
    simpa only [norm_sub_rev y (picardHopfLaxOp H g t x y)] using
      norm_sub_le_norm_sub_add_norm_sub y (picardHopfLaxOp H g t x y) yStar
  rw [one_div_mul_eq_div, le_div_iff₀' (sub_pos.2 hcontr)]; linarith
/-- A posteriori minimizer error bound for `picardHopfLaxIter H g t x y₀ k` via `‖r^{(k)}‖`. -/
theorem norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual {t : ℝ} (ht : 0 ≤ t)
    (hcontr : t * L_H * L_g < 1) (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxIter H g t x y₀ k - hopfLaxMinimizer H g t x‖ ≤
      (1 / (1 - t * L_H * L_g)) * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  simpa only [picardOp_sub_iter_eq_residual] using
    norm_sub_hopfLaxMinimizer_le hH_lip hg_lip ht hcontr x (picardHopfLaxIter H g t x y₀ k)
/-- Post-step minimizer error bound for `picardHopfLaxOp H g t x y` in terms of `‖F y - y‖`. -/
theorem norm_picardHopfLaxOp_sub_hopfLaxMinimizer_le {t : ℝ} (ht : 0 ≤ t)
    (hcontr : t * L_H * L_g < 1) (x y : E) :
    ‖picardHopfLaxOp H g t x y - hopfLaxMinimizer H g t x‖ ≤
      ((t * L_H * L_g) / (1 - t * L_H * L_g)) * ‖picardHopfLaxOp H g t x y - y‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · have hLF := prod_nonneg_of_nontrivial hH_lip hg_lip ht
    have hd := dist_picardHopfLaxOp_le hH_lip hg_lip ht x y (hopfLaxMinimizer H g t x)
    rw [picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x, dist_eq_norm, dist_eq_norm]
      at hd
    exact (hd.trans (mul_le_mul_of_nonneg_left
      (norm_sub_hopfLaxMinimizer_le hH_lip hg_lip ht hcontr x y) hLF)).trans_eq (by ring)
/-- One-step contraction of consecutive step residuals when `0 ≤ t` and `t * L_H * L_g < 1`. -/
theorem norm_picardHopfLaxResidual_succ_le {t : ℝ} (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1)
    (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxResidual H g t x y₀ (k + 1)‖ ≤
        (t * L_H * L_g) * ‖picardHopfLaxResidual H g t x y₀ k‖ ∧
      ‖picardHopfLaxResidual H g t x y₀ (k + 1)‖ ≤ ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  have h1 : ‖picardHopfLaxResidual H g t x y₀ (k + 1)‖ ≤
      (t * L_H * L_g) * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
    have hd := dist_picardHopfLaxOp_le hH_lip hg_lip ht x
      (picardHopfLaxIter H g t x y₀ (k + 1)) (picardHopfLaxIter H g t x y₀ k)
    rwa [← picardHopfLaxIter_succ, ← picardHopfLaxIter_succ, dist_eq_norm, dist_eq_norm,
      ← picardHopfLaxResidual_apply, ← picardHopfLaxResidual_apply] at hd
  exact ⟨h1, h1.trans (by simpa only [one_mul] using
    mul_le_mul_of_nonneg_right hcontr.le (norm_nonneg (picardHopfLaxResidual H g t x y₀ k)))⟩
/-- Difference-quotient optimal-control error bound at iterate `k` when `0 < t`. -/
theorem norm_optimalControl_sub_smul_le {t : ℝ} (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
    (x y₀ : E) (k : ℕ) :
    ‖optimalControl H g t x - t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)‖ ≤
      (1 / (t * (1 - t * L_H * L_g))) * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  rw [optimalControl_apply, show t⁻¹ • (x - hopfLaxMinimizer H g t x) -
      t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k) =
        t⁻¹ • (picardHopfLaxIter H g t x y₀ k - hopfLaxMinimizer H g t x) by
    rw [← smul_sub]; congr 1; abel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  exact (mul_le_mul_of_nonneg_left
    (norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual hH_lip hg_lip ht.le hcontr x y₀ k)
    (inv_nonneg.2 ht.le)).trans_eq (by field_simp [ht.ne'])
end MinimizerResidualError
/-- Guarding `EReal.toReal`: whenever `H⋆(t⁻¹ • (x - y^{(k)})) ≠ ⊤`, `hopfLaxConjugateObj` at
iterate `k` coincides with `(hopfLaxIterVal H g t x y₀ k : EReal)`. -/
theorem hopfLaxConjugateObj_picardHopfLaxIter_eq_coe {H g : E → ℝ} {t : ℝ} {x y₀ : E} {k : ℕ}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
      (t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)) ≠ ⊤) :
    hopfLaxConjugateObj H g t x (picardHopfLaxIter H g t x y₀ k) =
      (hopfLaxIterVal H g t x y₀ k : EReal) := by
  rw [hopfLaxConjugateObj_apply, ← TauCeti.coe_toReal_fenchelConjugate_coe hfin,
    ← EReal.coe_mul, ← EReal.coe_add, hopfLaxIterVal_apply, hopfLaxRealObj_apply]
/-- At `q* = t⁻¹ • (x - hopfLaxMinimizer H g t x)`, `H⋆(q*)` is automatically finite (`≠ ⊤`). -/
theorem fenchelConjugate_hopfLaxMinimizer_ne_top {H g : E → ℝ} {L_H L_g t : ℝ}
    (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
    (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
    (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (ht : 0 < t) (hcontr : t * L_H * L_g < 1) (x : E) :
    TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
      (t⁻¹ • (x - hopfLaxMinimizer H g t x)) ≠ ⊤ := by
  have hgrad : gradient H (gradient g (hopfLaxMinimizer H g t x)) =
      t⁻¹ • (x - hopfLaxMinimizer H g t x) := by
    rw [← optimalControl_apply, optimalControl_eq_gradient hH_lip hg_lip ht hcontr x]
  rw [(hH_strict.fenchelConjugate_eq_iff_gradient_eq
    (hH_diff (gradient g (hopfLaxMinimizer H g t x)))).2 hgrad]; exact EReal.coe_ne_top _

section SmoothSolutionBounds
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
  (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
include hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr
private lemma abs_hopfLaxVal_sub_realObj_step {x y : E} {L_Hstar : ℝ}
    (hy : y ≠ hopfLaxMinimizer H g t x)
    (hHstar : |(TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - hopfLaxMinimizer H g t x))).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal| ≤
      L_Hstar * ‖t⁻¹ • (x - hopfLaxMinimizer H g t x) - t⁻¹ • (x - y)‖) :
    0 ≤ L_Hstar ∧ |hopfLaxVal H g t x - hopfLaxRealObj H g t x y| ≤
      L_Hstar * ‖y - hopfLaxMinimizer H g t x‖ + |g (hopfLaxMinimizer H g t x) - g y| := by
  set yStar := hopfLaxMinimizer H g t x
  have hval := (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht
    (picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x)).1
  have hq_norm : ‖t⁻¹ • (x - yStar) - t⁻¹ • (x - y)‖ = t⁻¹ * ‖y - yStar‖ := by
    rw [show t⁻¹ • (x - yStar) - t⁻¹ • (x - y) = t⁻¹ • (y - yStar) by
      rw [← smul_sub]; congr 1; abel, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)]
  rw [hq_norm] at hHstar
  have hLHstar_nn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hHstar)
    (mul_pos (inv_pos.2 ht) (norm_sub_pos_iff.2 hy))
  have hdiff_obj : hopfLaxVal H g t x - hopfLaxRealObj H g t x y =
      t * ((TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
          (t⁻¹ • (x - yStar))).toReal -
        (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
          (t⁻¹ • (x - y))).toReal) + (g yStar - g y) := by
    rw [hval, hopfLaxRealObj_apply, hopfLaxRealObj_apply]; ring
  refine ⟨hLHstar_nn, ?_⟩; rw [hdiff_obj]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_pos ht]
  have ht_mul : t * (L_Hstar * (t⁻¹ * ‖y - yStar‖)) = L_Hstar * ‖y - yStar‖ := by
    have ht_ne : t ≠ 0 := ht.ne'; field_simp
  linarith [mul_le_mul_of_nonneg_left hHstar ht.le]
/-- Repaired a posteriori Hopf--Lax value error at any `y : E` under pairwise Lipschitz bounds on
`(H⋆ ·).toReal` and `g` relative to `hopfLaxMinimizer H g t x`. -/
theorem abs_hopfLaxVal_sub_hopfLaxRealObj_le {x y : E} {L_Hstar M_g : ℝ}
    (hHstar : |(TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - hopfLaxMinimizer H g t x))).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) (t⁻¹ • (x - y))).toReal| ≤
      L_Hstar * ‖t⁻¹ • (x - hopfLaxMinimizer H g t x) - t⁻¹ • (x - y)‖)
    (hg_val : |g (hopfLaxMinimizer H g t x) - g y| ≤ M_g * ‖hopfLaxMinimizer H g t x - y‖) :
    |hopfLaxVal H g t x - hopfLaxRealObj H g t x y| ≤
      ((L_Hstar + M_g) / (1 - t * L_H * L_g)) * ‖picardHopfLaxOp H g t x y - y‖ := by
  set yStar := hopfLaxMinimizer H g t x
  have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  have hval := (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix).1
  by_cases hy : y = yStar
  · subst hy; rw [hval, sub_self, abs_zero, hfix, sub_self, norm_zero, mul_zero]
  · obtain ⟨hLH_nn, hstep⟩ := abs_hopfLaxVal_sub_realObj_step hH_diff hH_strict hH_lip
      hg_diff hg_conv hg_lip ht hcontr hy hHstar
    rw [norm_sub_rev yStar y] at hg_val
    have hMg_nn := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hg_val) (norm_sub_pos_iff.2 hy)
    have habs : |hopfLaxVal H g t x - hopfLaxRealObj H g t x y| ≤ (L_Hstar + M_g) * ‖y - yStar‖ :=
      by linarith
    exact (habs.trans (mul_le_mul_of_nonneg_left
      (norm_sub_hopfLaxMinimizer_le hH_lip hg_lip ht.le hcontr x y)
      (add_nonneg hLH_nn hMg_nn))).trans_eq (by ring)
/-- **Sharp Repair A (Lipschitz-`g` solution error bound)** at iterate `k`. -/
theorem abs_hopfLaxVal_sub_hopfLaxIterVal_le {x y₀ : E} {k : ℕ} {L_Hstar M_g : ℝ}
    (hHstar : |(TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - hopfLaxMinimizer H g t x))).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k))).toReal| ≤
      L_Hstar * ‖t⁻¹ • (x - hopfLaxMinimizer H g t x) -
        t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)‖)
    (hg_val : |g (hopfLaxMinimizer H g t x) - g (picardHopfLaxIter H g t x y₀ k)| ≤
      M_g * ‖hopfLaxMinimizer H g t x - picardHopfLaxIter H g t x y₀ k‖) :
    |hopfLaxVal H g t x - hopfLaxIterVal H g t x y₀ k| ≤
      ((L_Hstar + M_g) / (1 - t * L_H * L_g)) * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  rw [hopfLaxIterVal_apply, ← picardOp_sub_iter_eq_residual]
  exact abs_hopfLaxVal_sub_hopfLaxRealObj_le hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
    ht hcontr hHstar hg_val
/-- Domain `LipschitzOnWith` corollary of Sharp Repair A, also certifying that `hopfLaxConjugateObj`
at iterate `k` equals `(hopfLaxIterVal H g t x y₀ k : EReal)`. -/
theorem abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith {x y₀ : E} {k : ℕ}
    {D S : Set E} {K_Hstar K_g : ℝ≥0}
    (hfin : TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
      (t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)) ≠ ⊤)
    (hq_star : t⁻¹ • (x - hopfLaxMinimizer H g t x) ∈ D)
    (hq_iter : t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k) ∈ D)
    (hHstar_lip : LipschitzOnWith K_Hstar
      (fun q ↦ (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal)) q).toReal) D)
    (hy_star : hopfLaxMinimizer H g t x ∈ S) (hy_iter : picardHopfLaxIter H g t x y₀ k ∈ S)
    (hg_lip_on : LipschitzOnWith K_g g S) :
    hopfLaxConjugateObj H g t x (picardHopfLaxIter H g t x y₀ k) =
        (hopfLaxIterVal H g t x y₀ k : EReal) ∧
      |hopfLaxVal H g t x - hopfLaxIterVal H g t x y₀ k| ≤
        (((K_Hstar : ℝ) + (K_g : ℝ)) / (1 - t * L_H * L_g)) *
          ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  refine ⟨hopfLaxConjugateObj_picardHopfLaxIter_eq_coe hfin, ?_⟩
  have hH_pair := hHstar_lip.dist_le_mul _ hq_star _ hq_iter
  have hg_pair := hg_lip_on.dist_le_mul _ hy_star _ hy_iter
  rw [Real.dist_eq, dist_eq_norm] at hH_pair hg_pair
  exact abs_hopfLaxVal_sub_hopfLaxIterVal_le hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
    ht hcontr hH_pair hg_pair
/-- **Sharp Repair B (Pure `C^{1,1}` solution error bound)** without any value-Lipschitz
assumption on `g`. -/
theorem abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad {x y₀ : E} {k : ℕ} {L_Hstar : ℝ}
    (hHstar : |(TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - hopfLaxMinimizer H g t x))).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k))).toReal| ≤
      L_Hstar * ‖t⁻¹ • (x - hopfLaxMinimizer H g t x) -
        t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)‖) :
    |hopfLaxVal H g t x - hopfLaxIterVal H g t x y₀ k| ≤
      ((L_Hstar + ‖gradient g (hopfLaxMinimizer H g t x)‖) / (1 - t * L_H * L_g)) *
          ‖picardHopfLaxResidual H g t x y₀ k‖ +
        (L_g / (2 * (1 - t * L_H * L_g) ^ 2)) * ‖picardHopfLaxResidual H g t x y₀ k‖ ^ 2 := by
  rw [hopfLaxIterVal_apply]
  set yStar := hopfLaxMinimizer H g t x; set yk := picardHopfLaxIter H g t x y₀ k
  have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht.le hcontr x
  have hval := (hopfLaxVal_eq_of_fixedPoint hH_diff hH_strict hg_diff hg_conv ht hfix).1
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · rw [Subsingleton.elim yk yStar, hval]; simp [yStar, norm_eq_zero_of_subsingleton]
  · by_cases hy : yk = yStar
    · have hr_zero : picardHopfLaxResidual H g t x y₀ k = 0 := by
        rw [← picardOp_sub_iter_eq_residual, show picardHopfLaxIter H g t x y₀ k = yStar from hy,
          hfix, sub_self]
      rw [hy, hval, hr_zero]; simp [yStar]
    · obtain ⟨hLH_nn, hstep⟩ := abs_hopfLaxVal_sub_realObj_step hH_diff hH_strict hH_lip
        hg_diff hg_conv hg_lip ht hcontr hy hHstar
      have hg_smooth := hasLipschitzGrad_of_differentiable_of_nontrivial hg_diff hg_lip
      have hquad := hg_smooth.abs_sub_sub_inner_le yStar yk
      have hg_bound : |g yStar - g yk| ≤
          ‖gradient g yStar‖ * ‖yk - yStar‖ + (L_g / 2) * ‖yk - yStar‖ ^ 2 := by
        rw [abs_sub_comm, show g yk - g yStar = (g yk - g yStar - ⟪gradient g yStar, yk - yStar⟫_ℝ)
          + ⟪gradient g yStar, yk - yStar⟫_ℝ by ring]
        exact (abs_add_le _ _).trans
          (by linarith [abs_real_inner_le_norm (gradient g yStar) (yk - yStar)])
      have habs : |hopfLaxVal H g t x - hopfLaxRealObj H g t x yk| ≤
          (L_Hstar + ‖gradient g yStar‖) * ‖yk - yStar‖ + (L_g / 2) * ‖yk - yStar‖ ^ 2 := by
        linarith
      have hmin_err :=
        norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_residual hH_lip hg_lip ht.le hcontr x y₀ k
      have hsq_err : ‖yk - yStar‖ ^ 2 ≤
          (1 / (1 - t * L_H * L_g)) ^ 2 * ‖picardHopfLaxResidual H g t x y₀ k‖ ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg (yk - yStar)) hmin_err 2
      have hlin_step := mul_le_mul_of_nonneg_left hmin_err
        (add_nonneg hLH_nn (norm_nonneg (gradient g yStar)))
      have hquad_step := mul_le_mul_of_nonneg_left hsq_err (div_nonneg hg_smooth.nonneg zero_le_two)
      have hden_ne : 1 - t * L_H * L_g ≠ 0 := (sub_pos.2 hcontr).ne'
      refine habs.trans ((add_le_add hlin_step hquad_step).trans_eq ?_); field_simp [hden_ne]
/-- Nonnegative-coefficient form of Sharp Repair B using `max 0 L_g` in the quadratic term. -/
theorem abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad_max {x y₀ : E} {k : ℕ} {L_Hstar : ℝ}
    (hHstar : |(TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - hopfLaxMinimizer H g t x))).toReal -
      (TauCeti.fenchelConjugate (innerₗ E) (fun p ↦ (H p : EReal))
        (t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k))).toReal| ≤
      L_Hstar * ‖t⁻¹ • (x - hopfLaxMinimizer H g t x) -
        t⁻¹ • (x - picardHopfLaxIter H g t x y₀ k)‖) :
    |hopfLaxVal H g t x - hopfLaxIterVal H g t x y₀ k| ≤
      ((L_Hstar + ‖gradient g (hopfLaxMinimizer H g t x)‖) / (1 - t * L_H * L_g)) *
          ‖picardHopfLaxResidual H g t x y₀ k‖ +
        (max 0 L_g / (2 * (1 - t * L_H * L_g) ^ 2)) * ‖picardHopfLaxResidual H g t x y₀ k‖ ^ 2 :=
  (abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip
    ht hcontr hHstar).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right 0 L_g) (by positivity)) (sq_nonneg _)))
end SmoothSolutionBounds

/-! ### 2B. Solution Gradient Error, Optimal Control Error, and Early-Stopping Guarantees -/
/-- Factor-free gradient error bound at any `y : E`: when `H` and `g` are convex and differentiable
with `L_H`- and `L_g`-Lipschitz gradients, `0 ≤ t`, and `t * L_H * L_g < 1`,
`‖gradient g (hopfLaxMinimizer H g t x) - gradient g y‖ ≤ L_g * ‖picardHopfLaxOp H g t x y - y‖`. -/
theorem norm_gradient_hopfLaxMinimizer_sub_le {H g : E → ℝ} {L_H L_g t : ℝ}
    (hH_diff : Differentiable ℝ H) (hH_conv : ConvexOn ℝ univ H)
    (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
    (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
    (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
    (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1) (x y : E) :
    ‖gradient g (hopfLaxMinimizer H g t x) - gradient g y‖ ≤
      L_g * ‖picardHopfLaxOp H g t x y - y‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · have hg_smooth := hasLipschitzGrad_of_differentiable_of_nontrivial hg_diff hg_lip
    have hLg_nn : 0 ≤ L_g := hg_smooth.nonneg
    set yStar := hopfLaxMinimizer H g t x
    let w : E := gradient g y - gradient g yStar
    let z : E := gradient H (gradient g y) - gradient H (gradient g yStar)
    have hbh := hg_smooth.norm_grad_sub_sq_le_mul_inner hg_conv yStar y
    have hmono : 0 ≤ ⟪w, z⟫_ℝ := by
      have h1 := hH_conv.inner_gradient_sub_le (hH_diff (gradient g yStar)) (gradient g y)
      have h2 := hH_conv.inner_gradient_sub_le (hH_diff (gradient g y)) (gradient g yStar)
      rw [← neg_sub (gradient g y) (gradient g yStar), inner_neg_right] at h2
      have hwz_eq : ⟪w, z⟫_ℝ =
          ⟪gradient H (gradient g y), gradient g y - gradient g yStar⟫_ℝ -
            ⟪gradient H (gradient g yStar), gradient g y - gradient g yStar⟫_ℝ := by
        dsimp only [w, z]; rw [real_inner_comm, inner_sub_left]
      linarith
    have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x
    have hres_decomp : y - picardHopfLaxOp H g t x y = (y - yStar) + t • z := by
      calc y - picardHopfLaxOp H g t x y
          = (y - yStar) + (picardHopfLaxOp H g t x yStar - picardHopfLaxOp H g t x y) := by
              rw [hfix]; abel
        _ = (y - yStar) + t • z := by
              rw [picardHopfLaxOp_apply, picardHopfLaxOp_apply]; dsimp only [z]; module
    have hinner_le : ⟪w, y - yStar⟫_ℝ ≤ ⟪w, y - picardHopfLaxOp H g t x y⟫_ℝ := by
      rw [hres_decomp, inner_add_right, real_inner_smul_right]; linarith [mul_nonneg ht hmono]
    have hcs : ⟪w, y - picardHopfLaxOp H g t x y⟫_ℝ ≤
        ‖w‖ * ‖picardHopfLaxOp H g t x y - y‖ := by
      simpa only [norm_sub_rev y (picardHopfLaxOp H g t x y)] using
        real_inner_le_norm w (y - picardHopfLaxOp H g t x y)
    have hsq_le : ‖w‖ * ‖w‖ ≤ ‖w‖ * (L_g * ‖picardHopfLaxOp H g t x y - y‖) := by
      have hstep := hbh.trans (mul_le_mul_of_nonneg_left (hinner_le.trans hcs) hLg_nn)
      linarith [sq ‖w‖]
    rw [norm_sub_rev]
    rcases (norm_nonneg w).eq_or_lt with hw0 | hw_pos
    · rw [← hw0]; positivity
    · exact le_of_mul_le_mul_left hsq_le hw_pos

section StrictGradientAndControl
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_diff : Differentiable ℝ H) (hH_strict : StrictConvexOn ℝ univ H)
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_diff : Differentiable ℝ g) (hg_conv : ConvexOn ℝ univ g)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
  (ht : 0 < t) (hcontr : t * L_H * L_g < 1)
include hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr
/-- **Solution gradient error bound**: for `0 < t` and `t * L_H * L_g < 1`,
`‖gradient (fun x' ↦ hopfLaxVal H g t x') x - hopfLaxIterGrad H g t x y₀ k‖ ≤ L_g * ‖r^{(k)}‖`. -/
theorem norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le (x y₀ : E) (k : ℕ) :
    ‖gradient (fun x' ↦ hopfLaxVal H g t x') x - hopfLaxIterGrad H g t x y₀ k‖ ≤
      L_g * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  rw [gradient_hopfLaxVal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr x,
    hopfLaxIterGrad_apply, ← picardOp_sub_iter_eq_residual]
  exact norm_gradient_hopfLaxMinimizer_sub_le hH_diff hH_strict.convexOn hH_lip hg_diff hg_conv
    hg_lip ht.le hcontr x (picardHopfLaxIter H g t x y₀ k)
/-- Optimal-control approximation error bound for `gradient H (hopfLaxIterGrad H g t x y₀ k)`. -/
theorem norm_optimalControl_sub_gradient_hopfLaxIterGrad_le (x y₀ : E) (k : ℕ) :
    ‖optimalControl H g t x - gradient H (hopfLaxIterGrad H g t x y₀ k)‖ ≤
      (L_H * L_g) * ‖picardHopfLaxResidual H g t x y₀ k‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · have hLH_nn : 0 ≤ L_H := lipschitz_nonneg_of_nontrivial hH_lip
    rw [optimalControl_eq_gradient hH_lip hg_lip ht hcontr x, hopfLaxIterGrad_apply]
    refine (hH_lip _ _).trans ?_
    rw [← hopfLaxIterGrad_apply,
      ← gradient_hopfLaxVal hH_diff hH_strict hH_lip hg_diff hg_conv hg_lip ht hcontr x]
    exact (mul_le_mul_of_nonneg_left
      (norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le hH_diff hH_strict hH_lip hg_diff hg_conv
        hg_lip ht hcontr x y₀ k) hLH_nn).trans_eq (by ring)
/-- Early-stopping error guarantees for `picardHopfLaxAlg H g t x K_max ε`. -/
theorem picardHopfLaxAlg_error_bounds_of_exists_lt {x : E} {K_max : ℕ} {ε : ℝ}
    (hex : ∃ k < K_max, ‖picardHopfLaxResidual H g t x x k‖ < ε) :
    let yAlg := picardHopfLaxAlg H g t x K_max ε
    ‖picardHopfLaxOp H g t x yAlg - yAlg‖ < ε ∧
      ‖yAlg - hopfLaxMinimizer H g t x‖ < (1 / (1 - t * L_H * L_g)) * ε ∧
      ‖gradient (fun x' ↦ hopfLaxVal H g t x') x - gradient g yAlg‖ ≤ max 0 L_g * ε ∧
      ‖optimalControl H g t x - gradient H (gradient g yAlg)‖ ≤ max 0 (L_H * L_g) * ε := by
  intro yAlg; obtain ⟨kStar, -, hlt, -, halg⟩ := exists_picardHopfLaxAlg_eq_of_exists_lt hex
  have hres_alg : ‖picardHopfLaxOp H g t x yAlg - yAlg‖ < ε := by
    dsimp only [yAlg]; rw [halg, picardOp_sub_iter_eq_residual]
    exact (norm_picardHopfLaxResidual_succ_le hH_lip hg_lip ht.le hcontr x x kStar).2.trans_lt hlt
  have hmin_alg : ‖yAlg - hopfLaxMinimizer H g t x‖ < (1 / (1 - t * L_H * L_g)) * ε :=
    (norm_sub_hopfLaxMinimizer_le hH_lip hg_lip ht.le hcontr x yAlg).trans_lt
      (mul_lt_mul_of_pos_left hres_alg (one_div_pos.2 (sub_pos.2 hcontr)))
  have hg1 : ‖gradient (fun x' ↦ hopfLaxVal H g t x') x - gradient g yAlg‖ ≤
      L_g * ‖picardHopfLaxOp H g t x yAlg - yAlg‖ := by
    dsimp only [yAlg]; rw [halg, picardOp_sub_iter_eq_residual, ← hopfLaxIterGrad_apply]
    exact norm_gradient_hopfLaxVal_sub_hopfLaxIterGrad_le hH_diff hH_strict hH_lip hg_diff
      hg_conv hg_lip ht hcontr x x (kStar + 1)
  have hc1 : ‖optimalControl H g t x - gradient H (gradient g yAlg)‖ ≤
      (L_H * L_g) * ‖picardHopfLaxOp H g t x yAlg - yAlg‖ := by
    dsimp only [yAlg]; rw [halg, picardOp_sub_iter_eq_residual, ← hopfLaxIterGrad_apply]
    exact norm_optimalControl_sub_gradient_hopfLaxIterGrad_le hH_diff hH_strict hH_lip hg_diff
      hg_conv hg_lip ht hcontr x x (kStar + 1)
  exact ⟨hres_alg, hmin_alg, le_max_zero_mul_of_le hg1 (norm_nonneg _) hres_alg.le,
    le_max_zero_mul_of_le hc1 (norm_nonneg _) hres_alg.le⟩
/-- On `[Nontrivial E]`, early stopping of `picardHopfLaxAlg` bounds gradient error by `L_g * ε`
and optimal control error by `(L_H * L_g) * ε`. -/
theorem picardHopfLaxAlg_gradient_and_control_error_of_exists_lt [Nontrivial E]
    {x : E} {K_max : ℕ} {ε : ℝ}
    (hex : ∃ k < K_max, ‖picardHopfLaxResidual H g t x x k‖ < ε) :
    let yAlg := picardHopfLaxAlg H g t x K_max ε
    ‖gradient (fun x' ↦ hopfLaxVal H g t x') x - gradient g yAlg‖ ≤ L_g * ε ∧
      ‖optimalControl H g t x - gradient H (gradient g yAlg)‖ ≤ (L_H * L_g) * ε := by
  intro yAlg
  have hLH_nn : 0 ≤ L_H := lipschitz_nonneg_of_nontrivial hH_lip
  have hLg_nn : 0 ≤ L_g := lipschitz_nonneg_of_nontrivial hg_lip
  obtain ⟨-, -, hgrad, hctrl⟩ := picardHopfLaxAlg_error_bounds_of_exists_lt hH_diff hH_strict
    hH_lip hg_diff hg_conv hg_lip ht hcontr hex
  rw [max_eq_right hLg_nn] at hgrad; rw [max_eq_right (mul_nonneg hLH_nn hLg_nn)] at hctrl
  exact ⟨hgrad, hctrl⟩
end StrictGradientAndControl

/-! ### 3. Iteration Complexity: Linear Contraction and Logarithmic Iteration Bounds -/
section LinearContraction
variable {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
  (ht : 0 ≤ t) (hcontr : t * L_H * L_g < 1)
include hH_lip hg_lip ht hcontr
/-- Geometric contraction of `picardHopfLaxIter` toward `hopfLaxMinimizer` at rate
`t * L_H * L_g`. -/
theorem norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxIter H g t x y₀ k - hopfLaxMinimizer H g t x‖ ≤
      (t * L_H * L_g) ^ k * ‖y₀ - hopfLaxMinimizer H g t x‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · have hLF_nn := prod_nonneg_of_nontrivial hH_lip hg_lip ht
    set yStar := hopfLaxMinimizer H g t x
    have hfix := picardHopfLaxOp_hopfLaxMinimizer hH_lip hg_lip ht hcontr x
    induction k with
    | zero => simp
    | succ k ih =>
      rw [picardHopfLaxIter_succ]
      have hd := dist_picardHopfLaxOp_le hH_lip hg_lip ht x
        (picardHopfLaxIter H g t x y₀ k) yStar
      rw [hfix, dist_eq_norm, dist_eq_norm] at hd
      exact (hd.trans (mul_le_mul_of_nonneg_left ih hLF_nn)).trans_eq (by ring)
/-- Nonnegative-rate form of iterate contraction using `max 0 (t * L_H * L_g)`. -/
theorem norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_max_pow (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxIter H g t x y₀ k - hopfLaxMinimizer H g t x‖ ≤
      max 0 (t * L_H * L_g) ^ k * ‖y₀ - hopfLaxMinimizer H g t x‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · rw [max_eq_right (prod_nonneg_of_nontrivial hH_lip hg_lip ht)]
    exact norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow hH_lip hg_lip ht hcontr x y₀ k
/-- Linear decay `(1 + t * L_H * L_g) * (t * L_H * L_g) ^ k * ‖y₀ - y*‖` of the step residual. -/
theorem norm_picardHopfLaxResidual_le_pow (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxResidual H g t x y₀ k‖ ≤
      (1 + t * L_H * L_g) * (t * L_H * L_g) ^ k * ‖y₀ - hopfLaxMinimizer H g t x‖ := by
  set yStar := hopfLaxMinimizer H g t x
  rw [picardHopfLaxResidual_apply,
    show picardHopfLaxIter H g t x y₀ (k + 1) - picardHopfLaxIter H g t x y₀ k =
      (picardHopfLaxIter H g t x y₀ (k + 1) - yStar) -
        (picardHopfLaxIter H g t x y₀ k - yStar) by abel]
  exact (norm_sub_le _ _).trans ((add_le_add
    (norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow hH_lip hg_lip ht hcontr x y₀ (k + 1))
    (norm_picardHopfLaxIter_sub_hopfLaxMinimizer_le_pow hH_lip hg_lip ht hcontr x y₀ k)).trans_eq
    (by ring))
/-- Nonnegative-rate form of step residual decay using `max 0 (t * L_H * L_g)`. -/
theorem norm_picardHopfLaxResidual_le_max_pow (x y₀ : E) (k : ℕ) :
    ‖picardHopfLaxResidual H g t x y₀ k‖ ≤
      (1 + max 0 (t * L_H * L_g)) * max 0 (t * L_H * L_g) ^ k *
        ‖y₀ - hopfLaxMinimizer H g t x‖ := by
  rcases subsingleton_or_nontrivial E with hSub | hNontriv
  · simp [norm_eq_zero_of_subsingleton]
  · rw [max_eq_right (prod_nonneg_of_nontrivial hH_lip hg_lip ht)]
    exact norm_picardHopfLaxResidual_le_pow hH_lip hg_lip ht hcontr x y₀ k
end LinearContraction
end HilbertTheory

/-! ### 3B. Guarded Logarithmic Iteration Bound and Asymptotic Complexity -/
/-- Total iteration-complexity bound returning `0` when `(1 + L_F) * D ≤ ε` and
`⌈log ((1 + L_F) * D / ε) / (-log L_F)⌉₊` when `ε < (1 + L_F) * D`. -/
def picardIterationBound (L_F D ε : ℝ) : ℕ :=
  if (1 + L_F) * D ≤ ε then 0 else Nat.ceil (Real.log ((1 + L_F) * D / ε) / (-Real.log L_F))
theorem picardIterationBound_def (L_F D ε : ℝ) :
    picardIterationBound L_F D ε = if (1 + L_F) * D ≤ ε then 0
      else Nat.ceil (Real.log ((1 + L_F) * D / ε) / (-Real.log L_F)) := by
  rw [picardIterationBound]
@[simp, grind =] theorem picardIterationBound_of_le {L_F D ε : ℝ} (h : (1 + L_F) * D ≤ ε) :
    picardIterationBound L_F D ε = 0 := by rw [picardIterationBound_def]; split_ifs; rfl
@[simp, grind =] theorem picardIterationBound_of_lt {L_F D ε : ℝ} (h : ε < (1 + L_F) * D) :
    picardIterationBound L_F D ε =
      Nat.ceil (Real.log ((1 + L_F) * D / ε) / (-Real.log L_F)) := by
  rw [picardIterationBound_def]; split_ifs with hle <;> [exact absurd h (not_lt.2 hle); rfl]
private lemma mul_pow_le_of_log_div_le {L_F A ε : ℝ} {k : ℕ}
    (hLF_pos : 0 < L_F) (hLF_lt : L_F < 1) (hA_pos : 0 < A) (hε_pos : 0 < ε)
    (hk : Real.log (A / ε) / (-Real.log L_F) ≤ (k : ℝ)) : A * L_F ^ k ≤ ε := by
  have hdiv := (div_le_iff₀ (neg_pos.2 (Real.log_neg hLF_pos hLF_lt))).1 hk
  rw [Real.log_div hA_pos.ne' hε_pos.ne'] at hdiv
  have hlog_le : Real.log (A * L_F ^ k) ≤ Real.log ε := by
    rw [Real.log_mul hA_pos.ne' (pow_pos hLF_pos k).ne', Real.log_pow]; linarith
  exact (Real.log_le_log_iff (mul_pos hA_pos (pow_pos hLF_pos k)) hε_pos).1 hlog_le
private lemma lt_log_one_div_of_lt_exp_neg {x ε : ℝ} (hε : 0 < ε) (h : ε < Real.exp (-x)) :
    x < Real.log (1 / ε) := by
  have hexp_lt : Real.exp x < 1 / ε := by
    rw [lt_div_iff₀ hε]; have hm := mul_lt_mul_of_pos_left h (Real.exp_pos x)
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
  simpa only [Real.log_exp] using (Real.log_lt_log_iff (Real.exp_pos x) (one_div_pos.2 hε)).2
    hexp_lt
/-- At `k = picardIterationBound L_F D ε`, `(1 + L_F) * L_F ^ k * D ≤ ε` for `0 < L_F < 1` and
`0 < ε`. -/
theorem mul_pow_picardIterationBound_le {L_F D ε : ℝ}
    (hLF_pos : 0 < L_F) (hLF_lt : L_F < 1) (hε_pos : 0 < ε) :
    (1 + L_F) * L_F ^ picardIterationBound L_F D ε * D ≤ ε := by
  by_cases hle : (1 + L_F) * D ≤ ε
  · rw [picardIterationBound_of_le hle, pow_zero, mul_one]; exact hle
  · have hlt : ε < (1 + L_F) * D := not_le.1 hle
    rw [picardIterationBound_of_lt hlt, mul_right_comm]
    exact mul_pow_le_of_log_div_le hLF_pos hLF_lt (hε_pos.trans hlt) hε_pos
      (Nat.le_ceil (Real.log ((1 + L_F) * D / ε) / (-Real.log L_F)))
/-- Asymptotic upper complexity bound: for fixed `0 < L_F < 1` and `0 ≤ D`,
`ε ↦ (picardIterationBound L_F D ε : ℝ)` is `O(log (1 / ε))` as `ε → 0⁺`. -/
theorem isBigO_picardIterationBound {L_F D : ℝ}
    (hLF_pos : 0 < L_F) (hLF_lt : L_F < 1) (hD_nn : 0 ≤ D) :
    (fun ε : ℝ ↦ (picardIterationBound L_F D ε : ℝ)) =O[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
  rcases hD_nn.eq_or_lt with rfl | hD_pos
  · rw [isBigO_iff]; refine ⟨0, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [picardIterationBound_of_le (by simp [hε.le])]; simp
  · set A : ℝ := (1 + L_F) * D
    have hA_pos : 0 < A := mul_pos (by linarith) hD_pos
    have hden_pos : 0 < -Real.log L_F := neg_pos.2 (Real.log_neg hLF_pos hLF_lt)
    let C : ℝ := (|Real.log A| + 1) / (-Real.log L_F) + 1
    let δ : ℝ := min (Real.exp (-(1 : ℝ))) A
    rw [isBigO_iff]; refine ⟨C, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from lt_min (Real.exp_pos _) hA_pos)] with ε
      ⟨hε_pos, hε_lt⟩
    have hε_A : ε < A := hε_lt.trans_le (min_le_right _ _)
    have hlog_gt_one : 1 < Real.log (1 / ε) :=
      lt_log_one_div_of_lt_exp_neg hε_pos (hε_lt.trans_le (min_le_left _ _))
    have hx_pos := div_pos (Real.log_pos ((one_lt_div hε_pos).2 hε_A)) hden_pos
    have hceil_lt : (picardIterationBound L_F D ε : ℝ) <
        Real.log (A / ε) / (-Real.log L_F) + 1 := by
      rw [picardIterationBound_of_lt hε_A]; exact Nat.ceil_lt_add_one hx_pos.le
    have hlog_split : Real.log (A / ε) ≤ (|Real.log A| + 1) * Real.log (1 / ε) := by
      rw [show A / ε = A * (1 / ε) from div_eq_mul_one_div A ε,
        Real.log_mul hA_pos.ne' (one_div_pos.2 hε_pos).ne']
      nlinarith [le_abs_self (Real.log A), abs_nonneg (Real.log A)]
    have hd1 : Real.log (A / ε) / (-Real.log L_F) ≤
        ((|Real.log A| + 1) / (-Real.log L_F)) * Real.log (1 / ε) := by
      simpa only [mul_div_right_comm] using div_le_div_of_nonneg_right hlog_split hden_pos.le
    have hdiv_le : Real.log (A / ε) / (-Real.log L_F) + 1 ≤ C * Real.log (1 / ε) := by
      dsimp only [C]; rw [add_mul, one_mul]; linarith
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (zero_le_one.trans hlog_gt_one.le)]; exact hceil_lt.le.trans hdiv_le
/-- Exact `=Θ[𝓝[>] 0]` scaling of `picardIterationBound` for `0 < L_F < 1` and `0 < D`. -/
theorem isTheta_picardIterationBound {L_F D : ℝ} (hLF_pos : 0 < L_F) (hLF_lt : L_F < 1)
    (hD_pos : 0 < D) : (fun ε : ℝ ↦ (picardIterationBound L_F D ε : ℝ)) =Θ[𝓝[>] 0]
      (fun ε : ℝ ↦ Real.log (1 / ε)) := by
  refine ⟨isBigO_picardIterationBound hLF_pos hLF_lt hD_pos.le, ?_⟩
  set A : ℝ := (1 + L_F) * D; have hA_pos : 0 < A := mul_pos (by linarith) hD_pos
  have hlog_neg := Real.log_neg hLF_pos hLF_lt
  have hden_pos : 0 < -Real.log L_F := neg_pos.2 hlog_neg
  let δ : ℝ := min A (Real.exp (-(2 * |Real.log A| + 1)))
  rw [isBigO_iff]; refine ⟨2 * (-Real.log L_F), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ from lt_min hA_pos (Real.exp_pos _))] with ε
    ⟨hε_pos, hε_lt⟩
  have hε_A : ε < A := hε_lt.trans_le (min_le_left _ _)
  have hlog_big := lt_log_one_div_of_lt_exp_neg hε_pos (hε_lt.trans_le (min_le_right _ _))
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith [abs_nonneg (Real.log A)]
  have hhalf_le : (1 / 2 : ℝ) * Real.log (1 / ε) ≤ Real.log (A / ε) := by
    rw [show A / ε = A * (1 / ε) from div_eq_mul_one_div A ε,
      Real.log_mul hA_pos.ne' (one_div_pos.2 hε_pos).ne']; linarith [neg_abs_le (Real.log A)]
  have hceil_ge : Real.log (A / ε) / (-Real.log L_F) ≤ (picardIterationBound L_F D ε : ℝ) := by
    rw [picardIterationBound_of_lt hε_A]; exact Nat.le_ceil _
  rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have h2 := mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right hhalf_le hden_pos.le).trans hceil_ge)
    (mul_nonneg zero_le_two hden_pos.le)
  have heq : 2 * (-Real.log L_F) * ((1 / 2 : ℝ) * Real.log (1 / ε) / (-Real.log L_F)) =
      Real.log (1 / ε) := by have hne : Real.log L_F ≠ 0 := hlog_neg.ne; field_simp [hne]
  linarith

section HilbertComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {H g : E → ℝ} {L_H L_g t : ℝ}
  (hH_lip : ∀ p₁ p₂ : E, ‖gradient H p₁ - gradient H p₂‖ ≤ L_H * ‖p₁ - p₂‖)
  (hg_lip : ∀ y₁ y₂ : E, ‖gradient g y₁ - gradient g y₂‖ ≤ L_g * ‖y₁ - y₂‖)
include hH_lip hg_lip
/-- **Guarded logarithmic iteration-count sufficiency** when `0 < t`, `0 < t * L_H * L_g < 1`,
`0 < ε`, and `y₀ ≠ hopfLaxMinimizer H g t x`. -/
theorem norm_picardHopfLaxResidual_le_of_log_div_le
    (ht : 0 < t) (hLF_pos : 0 < t * L_H * L_g) (hcontr : t * L_H * L_g < 1)
    {x y₀ : E} (hy₀ : y₀ ≠ hopfLaxMinimizer H g t x) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : Real.log ((1 + t * L_H * L_g) * ‖y₀ - hopfLaxMinimizer H g t x‖ / ε) /
        (-Real.log (t * L_H * L_g)) ≤ (k : ℝ)) :
    ‖picardHopfLaxResidual H g t x y₀ k‖ ≤ ε := by
  have hA_pos : 0 < (1 + t * L_H * L_g) * ‖y₀ - hopfLaxMinimizer H g t x‖ :=
    mul_pos (by linarith) (norm_sub_pos_iff.2 hy₀)
  refine (norm_picardHopfLaxResidual_le_pow hH_lip hg_lip ht.le hcontr x y₀ k).trans ?_
  rw [mul_right_comm]; exact mul_pow_le_of_log_div_le hLF_pos hcontr hA_pos hε hk
/-- Global iteration-complexity sufficiency for all `y₀ : E` whenever `k ≥ picardIterationBound`. -/
theorem norm_picardHopfLaxResidual_le_of_picardIterationBound_le
    (ht : 0 ≤ t) (hLF_pos : 0 < t * L_H * L_g) (hcontr : t * L_H * L_g < 1)
    (x y₀ : E) {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hk : picardIterationBound (t * L_H * L_g) ‖y₀ - hopfLaxMinimizer H g t x‖ ε ≤ k) :
    ‖picardHopfLaxResidual H g t x y₀ k‖ ≤ ε := by
  let L_F : ℝ := t * L_H * L_g; let D : ℝ := ‖y₀ - hopfLaxMinimizer H g t x‖
  have hpow := pow_le_pow_of_le_one hLF_pos.le hcontr.le hk
  have hres := norm_picardHopfLaxResidual_le_pow hH_lip hg_lip ht hcontr x y₀ k
  have hmono : (1 + L_F) * L_F ^ k * D ≤ (1 + L_F) * L_F ^ picardIterationBound L_F D ε * D :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by dsimp only [L_F]; linarith)) (norm_nonneg _)
  exact hres.trans (hmono.trans (mul_pow_picardIterationBound_le hLF_pos hcontr hε))
end HilbertComplexity

/-! ### 4. Compiling Erratum Counterexample and Sharpness Witnesses on `EuclideanSpace ℝ (Fin 1)` -/
section CounterexampleAndWitnesses
private lemma toDual_eq_innerSL_fin1 (v : EuclideanSpace ℝ (Fin 1)) :
    toDual ℝ (EuclideanSpace ℝ (Fin 1)) v = innerSL ℝ v := by ext w; simp
private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0
private lemma hasGradientAt_scaled_norm_sq {L : ℝ} (hL : 0 ≤ L) (z : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (L / 2) * ‖w‖ ^ 2) (L • z) z := by
  rw [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_fin1]
  exact (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1)) hL).hasFDerivAt z
/-- Quadratic Hamiltonian `H(p) = (1 / 2) * ‖p‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)`. -/
def errataHamiltonian (p : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * ‖p‖ ^ 2
theorem errataHamiltonian_def :
    errataHamiltonian = fun p : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  funext p; rw [errataHamiltonian]
@[simp, grind =] theorem errataHamiltonian_apply (p : EuclideanSpace ℝ (Fin 1)) :
    errataHamiltonian p = (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [errataHamiltonian]
/-- Linear-plus-quadratic initial cost `g(y) = 10 * y 0 + (1 / 40) * ‖y‖ ^ 2` on
`EuclideanSpace ℝ (Fin 1)` with `(1 / 20)`-Lipschitz gradient. -/
def errataInitCost (y : EuclideanSpace ℝ (Fin 1)) : ℝ := 10 * y 0 + (1 / 40 : ℝ) * ‖y‖ ^ 2
theorem errataInitCost_def :
    errataInitCost = fun y : EuclideanSpace ℝ (Fin 1) ↦ 10 * y 0 + (1 / 40 : ℝ) * ‖y‖ ^ 2 := by
  funext y; rw [errataInitCost]
@[simp, grind =] theorem errataInitCost_apply (y : EuclideanSpace ℝ (Fin 1)) :
    errataInitCost y = 10 * y 0 + (1 / 40 : ℝ) * ‖y‖ ^ 2 := by
  rw [errataInitCost]
private lemma errataHamiltonian_gradient (p : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt errataHamiltonian p p ∧ gradient errataHamiltonian p = p := by
  have hgrad : HasGradientAt errataHamiltonian ((1 : ℝ) • p) p := by
    rw [errataHamiltonian_def]; exact hasGradientAt_scaled_norm_sq zero_le_one p
  rw [one_smul] at hgrad; exact ⟨hgrad, hgrad.gradient⟩
private lemma errataHamiltonian_diff : Differentiable ℝ errataHamiltonian :=
  fun p ↦ (errataHamiltonian_gradient p).1.differentiableAt
private lemma errataHamiltonian_strictConvex : StrictConvexOn ℝ univ errataHamiltonian := by
  rw [errataHamiltonian_def]
  have hstrong : StrongConvexOn (univ : Set (EuclideanSpace ℝ (Fin 1))) 1
      (fun p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) := by
    rw [strongConvexOn_iff_convex]; simpa only [sub_self] using
      convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)))
  exact hstrong.strictConvexOn zero_lt_one
private lemma errataHamiltonian_lip (p₁ p₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient errataHamiltonian p₁ - gradient errataHamiltonian p₂‖ ≤ 1 * ‖p₁ - p₂‖ := by
  rw [(errataHamiltonian_gradient p₁).2, (errataHamiltonian_gradient p₂).2, one_mul]
private lemma minimizer_errataHamiltonian_zero {t : ℝ} (ht : 0 ≤ t) (hc : t * 1 * 1 < 1) :
    hopfLaxMinimizer errataHamiltonian errataHamiltonian t 0 = 0 := by
  refine ((picardHopfLaxOp_eq_self_iff errataHamiltonian_lip errataHamiltonian_lip ht hc).1 ?_).symm
  rw [picardHopfLaxOp_apply, (errataHamiltonian_gradient _).2, (errataHamiltonian_gradient 0).2,
    smul_zero, sub_zero]
private lemma fenchelConjugate_errataHamiltonian_toReal (q : EuclideanSpace ℝ (Fin 1)) :
    (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
      (fun p ↦ (errataHamiltonian p : EReal)) q).toReal = (1 / 2 : ℝ) * ‖q‖ ^ 2 := by
  rw [errataHamiltonian_def,
    TauCeti.fenchelConjugate_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1)) zero_lt_one q,
    EReal.toReal_coe]; ring
private lemma errataInitCost_eq_inner_add (y : EuclideanSpace ℝ (Fin 1)) :
    errataInitCost y =
      ⟪(10 : ℝ) • (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ +
        ((1 / 20 : ℝ) / 2) * ‖y‖ ^ 2 := by
  rw [errataInitCost_apply, real_inner_smul_left, EuclideanSpace.inner_single_left]
  simp only [RCLike.conj_to_real]; ring
private lemma errataInitCost_gradient (y : EuclideanSpace ℝ (Fin 1)) :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    HasGradientAt errataInitCost ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y) y ∧
      gradient errataInitCost y = (10 : ℝ) • e₀ + (1 / 20 : ℝ) • y := by
  intro e₀
  have hfd : HasFDerivAt errataInitCost (innerSL ℝ ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y)) y := by
    have hsum := (innerSL ℝ ((10 : ℝ) • e₀)).hasFDerivAt.add
      ((TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := EuclideanSpace ℝ (Fin 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 20)).hasFDerivAt y)
    have hlin_eq : innerSL ℝ ((10 : ℝ) • e₀) + innerSL ℝ ((1 / 20 : ℝ) • y) =
        innerSL ℝ ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y) := by ext w; simp
    have hfun : ((fun z : EuclideanSpace ℝ (Fin 1) ↦ (innerSL ℝ ((10 : ℝ) • e₀)) z) +
        fun z : EuclideanSpace ℝ (Fin 1) ↦ ((1 / 20 : ℝ) / 2) * ‖z‖ ^ 2) = errataInitCost := by
      ext z; simp only [Pi.add_apply, innerSL_apply_apply]
      exact (errataInitCost_eq_inner_add z).symm
    rwa [hlin_eq, hfun] at hsum
  have hgrad : HasGradientAt errataInitCost ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y) y := by
    rwa [hasGradientAt_iff_hasFDerivAt, toDual_eq_innerSL_fin1]
  exact ⟨hgrad, hgrad.gradient⟩
private lemma errataInitCost_diff : Differentiable ℝ errataInitCost :=
  fun y ↦ (errataInitCost_gradient y).1.differentiableAt
private lemma errataInitCost_convex : ConvexOn ℝ univ errataInitCost := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hfun : errataInitCost = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (innerSL ℝ ((10 : ℝ) • e₀)) z + ((1 / 20 : ℝ) / 2) * ‖z‖ ^ 2 := by
    ext z; simpa only [innerSL_apply_apply] using errataInitCost_eq_inner_add z
  rw [hfun]; exact ((innerSL ℝ ((10 : ℝ) • e₀)).toLinearMap.convexOn convex_univ).add
    (TauCeti.convexOn_half_mul_norm_sq (by norm_num : (0 : ℝ) ≤ 1 / 20))
private lemma errataInitCost_lip (y₁ y₂ : EuclideanSpace ℝ (Fin 1)) :
    ‖gradient errataInitCost y₁ - gradient errataInitCost y₂‖ ≤ (1 / 20 : ℝ) * ‖y₁ - y₂‖ := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [(errataInitCost_gradient y₁).2, (errataInitCost_gradient y₂).2,
    show ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y₁) - ((10 : ℝ) • e₀ + (1 / 20 : ℝ) • y₂) =
      (1 / 20 : ℝ) • (y₁ - y₂) by module,
    norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 20)]
private lemma errataInitCost_lipschitzOnWith :
    LipschitzOnWith 14 errataInitCost (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 80) := by
  refine LipschitzOnWith.of_dist_le_mul fun y₁ hy₁ y₂ hy₂ ↦ ?_
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [mem_closedBall_zero_iff] at hy₁ hy₂
  rw [Real.dist_eq, dist_eq_norm, errataInitCost_eq_inner_add y₁, errataInitCost_eq_inner_add y₂,
    NNReal.coe_ofNat,
    show (⟪(10 : ℝ) • e₀, y₁⟫_ℝ + ((1 / 20 : ℝ) / 2) * ‖y₁‖ ^ 2) -
        (⟪(10 : ℝ) • e₀, y₂⟫_ℝ + ((1 / 20 : ℝ) / 2) * ‖y₂‖ ^ 2) =
      ⟪(10 : ℝ) • e₀, y₁ - y₂⟫_ℝ + ((1 / 40 : ℝ) * (‖y₁‖ + ‖y₂‖)) * (‖y₁‖ - ‖y₂‖) by
      rw [inner_sub_right]; ring]
  have hlin : |⟪(10 : ℝ) • e₀, y₁ - y₂⟫_ℝ| ≤ 10 * ‖y₁ - y₂‖ := by
    refine (abs_real_inner_le_norm _ _).trans_eq ?_
    rw [norm_smul, norm_single_zero_one]; norm_num
  have hquad : |((1 / 40 : ℝ) * (‖y₁‖ + ‖y₂‖)) * (‖y₁‖ - ‖y₂‖)| ≤ 4 * ‖y₁ - y₂‖ := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le y₁ y₂) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans (by linarith)
private lemma fenchelConjugate_errataHamiltonian_lipschitzOnWith :
    LipschitzOnWith 10 (fun q : EuclideanSpace ℝ (Fin 1) ↦
      (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 1)))
        (fun p ↦ (errataHamiltonian p : EReal)) q).toReal)
      (closedBall (0 : EuclideanSpace ℝ (Fin 1)) 10) := by
  refine LipschitzOnWith.of_dist_le_mul fun q₁ hq₁ q₂ hq₂ ↦ ?_
  rw [mem_closedBall_zero_iff] at hq₁ hq₂
  rw [Real.dist_eq, dist_eq_norm, fenchelConjugate_errataHamiltonian_toReal q₁,
    fenchelConjugate_errataHamiltonian_toReal q₂, NNReal.coe_ofNat,
    show (1 / 2 : ℝ) * ‖q₁‖ ^ 2 - (1 / 2 : ℝ) * ‖q₂‖ ^ 2 =
      ((1 / 2 : ℝ) * (‖q₁‖ + ‖q₂‖)) * (‖q₁‖ - ‖q₂‖) by ring,
    abs_mul, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by linarith) (abs_norm_sub_norm_le q₁ q₂) (abs_nonneg _) (by norm_num)
private lemma minimizer_errataInitCost :
    hopfLaxMinimizer errataHamiltonian errataInitCost 10 0 =
      (-200 / 3 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
  refine ((picardHopfLaxOp_eq_self_iff errataHamiltonian_lip errataInitCost_lip
    (by norm_num) (by norm_num)).1 ?_).symm
  rw [picardHopfLaxOp_apply, (errataHamiltonian_gradient _).2, (errataInitCost_gradient _).2]
  module
private lemma residual_errataInitCost_zero_norm :
    ‖picardHopfLaxResidual errataHamiltonian errataInitCost 10 0 0 0‖ = 100 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  rw [picardHopfLaxResidual_apply, picardHopfLaxIter_succ, picardHopfLaxIter_zero, sub_zero,
    picardHopfLaxOp_apply, (errataHamiltonian_gradient _).2, (errataInitCost_gradient 0).2,
    smul_zero, add_zero, zero_sub, show -((10 : ℝ) • (10 : ℝ) • e₀) = (-100 : ℝ) • e₀ by module,
    norm_smul, norm_single_zero_one]; norm_num
private lemma hopfLaxVal_errataInitCost_zero :
    hopfLaxVal errataHamiltonian errataInitCost 10 0 = -1000 / 3 := by
  have hfix : picardHopfLaxOp errataHamiltonian errataInitCost 10 0
      ((-200 / 3 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) =
      (-200 / 3 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) := by
    rw [picardHopfLaxOp_apply, (errataHamiltonian_gradient _).2, (errataInitCost_gradient _).2]
    module
  rw [(hopfLaxVal_eq_of_fixedPoint errataHamiltonian_diff errataHamiltonian_strictConvex
      errataInitCost_diff errataInitCost_convex (by norm_num) hfix).1, hopfLaxRealObj_apply,
    show (10 : ℝ)⁻¹ • ((0 : EuclideanSpace ℝ (Fin 1)) - (-200 / 3 : ℝ) •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))) =
      (20 / 3 : ℝ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)) by module,
    fenchelConjugate_errataHamiltonian_toReal, errataInitCost_eq_inner_add,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, norm_smul, norm_single_zero_one]; norm_num
private lemma hopfLaxIterVal_errataInitCost_zero :
    hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0 = 0 := by
  rw [hopfLaxIterVal_apply, picardHopfLaxIter_zero, hopfLaxRealObj_apply, sub_self, smul_zero,
    fenchelConjugate_errataHamiltonian_toReal, errataInitCost_eq_inner_add]; simp
/-- **Compiling counterexample refuting the unrepaired solution error bound**: at `t = 10`
(`L_F = 1 / 2 < 1`), `x = y₀ = 0`, and `k = 0`, `(H⋆ ·).toReal` is `10`-Lipschitz on
`closedBall 0 10` containing both dual velocities, yet the literal bound evaluates to `210` while
`|u(0, 10) - u^{(0)}(0, 10)| = 1000 / 3`. -/
theorem counterexample_unrepaired_solution_error :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let HstarReal : E1 → ℝ := fun q ↦
      (TauCeti.fenchelConjugate (innerₗ E1) (fun p ↦ (errataHamiltonian p : EReal)) q).toReal
    Differentiable ℝ errataHamiltonian ∧ StrictConvexOn ℝ univ errataHamiltonian ∧
      (∀ p₁ p₂ : E1, ‖gradient errataHamiltonian p₁ - gradient errataHamiltonian p₂‖ ≤
        1 * ‖p₁ - p₂‖) ∧
      Differentiable ℝ errataInitCost ∧ ConvexOn ℝ univ errataInitCost ∧
      (∀ y₁ y₂ : E1, ‖gradient errataInitCost y₁ - gradient errataInitCost y₂‖ ≤
        (1 / 20 : ℝ) * ‖y₁ - y₂‖) ∧
      (0 : ℝ) < 10 ∧ (10 : ℝ) * 1 * (1 / 20 : ℝ) < 1 ∧
      (10 : ℝ)⁻¹ • ((0 : E1) - hopfLaxMinimizer errataHamiltonian errataInitCost 10 0) ∈
        closedBall (0 : E1) 10 ∧
      (10 : ℝ)⁻¹ • ((0 : E1) - picardHopfLaxIter errataHamiltonian errataInitCost 10 0 0 0) ∈
        closedBall (0 : E1) 10 ∧
      LipschitzOnWith 10 HstarReal (closedBall (0 : E1) 10) ∧
      ((10 / 10 + (1 / 20 : ℝ)) / (1 - (10 * 1 * (1 / 20 : ℝ)))) *
          ‖picardHopfLaxResidual errataHamiltonian errataInitCost 10 0 0 0‖ <
        |hopfLaxVal errataHamiltonian errataInitCost 10 0 -
          hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0| := by
  let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
  have hq_star_mem :
      (10 : ℝ)⁻¹ • ((0 : E1) - hopfLaxMinimizer errataHamiltonian errataInitCost 10 0) ∈
        closedBall (0 : E1) 10 := by
    rw [minimizer_errataInitCost, mem_closedBall_zero_iff,
      show (10 : ℝ)⁻¹ • ((0 : E1) - (-200 / 3 : ℝ) • e₀) = (20 / 3 : ℝ) • e₀ by module,
      norm_smul, norm_single_zero_one]; norm_num
  refine ⟨errataHamiltonian_diff, errataHamiltonian_strictConvex, errataHamiltonian_lip,
    errataInitCost_diff, errataInitCost_convex, errataInitCost_lip, by norm_num, by norm_num,
    hq_star_mem, by simp, fenchelConjugate_errataHamiltonian_lipschitzOnWith, ?_⟩
  rw [residual_errataInitCost_zero_norm, hopfLaxVal_errataInitCost_zero,
    hopfLaxIterVal_errataInitCost_zero]
  norm_num
/-- **Simultaneous non-vacuity witness for Sharp Repairs A and B (Theorem 2.2)** on
`EuclideanSpace ℝ (Fin 1)` at `t = 10`, `x = y₀ = 0`, `k = 0`: every joint hypothesis of
`abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith` and
`abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad` holds for `H = errataHamiltonian` (`L_H = 1`,
`K_Hstar = 10` on `D = closedBall 0 10`) and `g = errataInitCost` (`L_g = 1 / 20`, `K_g = 14` on
`S = closedBall 0 80`), yielding exact error `1000 / 3` against Repair A's bound `4800` and
Repair B's bound `13000 / 3`. -/
theorem witness_solution_error_repairs_euclidean :
    let E1 := EuclideanSpace ℝ (Fin 1)
    let HstarReal : E1 → ℝ := fun q ↦
      (TauCeti.fenchelConjugate (innerₗ E1) (fun p ↦ (errataHamiltonian p : EReal)) q).toReal
    let yStar := hopfLaxMinimizer errataHamiltonian errataInitCost 10 0
    let y0 := picardHopfLaxIter errataHamiltonian errataInitCost 10 0 0 0
    let r0 := picardHopfLaxResidual errataHamiltonian errataInitCost 10 0 0 0
    Differentiable ℝ errataHamiltonian ∧ StrictConvexOn ℝ univ errataHamiltonian ∧
      (∀ p₁ p₂ : E1, ‖gradient errataHamiltonian p₁ - gradient errataHamiltonian p₂‖ ≤
        1 * ‖p₁ - p₂‖) ∧
      Differentiable ℝ errataInitCost ∧ ConvexOn ℝ univ errataInitCost ∧
      (∀ y₁ y₂ : E1, ‖gradient errataInitCost y₁ - gradient errataInitCost y₂‖ ≤
        (1 / 20 : ℝ) * ‖y₁ - y₂‖) ∧
      (0 : ℝ) < 10 ∧ (10 : ℝ) * 1 * (1 / 20 : ℝ) < 1 ∧
      TauCeti.fenchelConjugate (innerₗ E1) (fun p ↦ (errataHamiltonian p : EReal))
        ((10 : ℝ)⁻¹ • ((0 : E1) - y0)) ≠ ⊤ ∧
      (10 : ℝ)⁻¹ • ((0 : E1) - yStar) ∈ closedBall (0 : E1) 10 ∧
      (10 : ℝ)⁻¹ • ((0 : E1) - y0) ∈ closedBall (0 : E1) 10 ∧
      LipschitzOnWith 10 HstarReal (closedBall (0 : E1) 10) ∧
      yStar ∈ closedBall (0 : E1) 80 ∧ y0 ∈ closedBall (0 : E1) 80 ∧
      LipschitzOnWith 14 errataInitCost (closedBall (0 : E1) 80) ∧
      |HstarReal ((10 : ℝ)⁻¹ • ((0 : E1) - yStar)) -
        HstarReal ((10 : ℝ)⁻¹ • ((0 : E1) - y0))| ≤
        10 * ‖(10 : ℝ)⁻¹ • ((0 : E1) - yStar) - (10 : ℝ)⁻¹ • ((0 : E1) - y0)‖ ∧
      hopfLaxConjugateObj errataHamiltonian errataInitCost 10 0 y0 =
        (hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0 : EReal) ∧
      |hopfLaxVal errataHamiltonian errataInitCost 10 0 -
          hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0| ≤
        (((10 : ℝ≥0) : ℝ) + ((14 : ℝ≥0) : ℝ)) / (1 - 10 * 1 * (1 / 20 : ℝ)) * ‖r0‖ ∧
      |hopfLaxVal errataHamiltonian errataInitCost 10 0 -
          hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0| ≤
        ((10 + ‖gradient errataInitCost yStar‖) / (1 - 10 * 1 * (1 / 20 : ℝ))) * ‖r0‖ +
          ((1 / 20 : ℝ) / (2 * (1 - 10 * 1 * (1 / 20 : ℝ)) ^ 2)) * ‖r0‖ ^ 2 ∧
      |hopfLaxVal errataHamiltonian errataInitCost 10 0 -
        hopfLaxIterVal errataHamiltonian errataInitCost 10 0 0 0| = 1000 / 3 ∧
      (((10 : ℝ≥0) : ℝ) + ((14 : ℝ≥0) : ℝ)) / (1 - 10 * 1 * (1 / 20 : ℝ)) * ‖r0‖ = 4800 ∧
      ((10 + ‖gradient errataInitCost yStar‖) / (1 - 10 * 1 * (1 / 20 : ℝ))) * ‖r0‖ +
        ((1 / 20 : ℝ) / (2 * (1 - 10 * 1 * (1 / 20 : ℝ)) ^ 2)) * ‖r0‖ ^ 2 = 13000 / 3 := by
  let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
  have hfin : TauCeti.fenchelConjugate (innerₗ E1) (fun p ↦ (errataHamiltonian p : EReal))
      ((10 : ℝ)⁻¹ • ((0 : E1) - picardHopfLaxIter errataHamiltonian errataInitCost 10 0 0 0)) ≠
      ⊤ := by
    rw [errataHamiltonian_def,
      TauCeti.fenchelConjugate_half_mul_norm_sq (H := E1) zero_lt_one _]
    exact EReal.coe_ne_top _
  have hq_star :
      (10 : ℝ)⁻¹ • ((0 : E1) - hopfLaxMinimizer errataHamiltonian errataInitCost 10 0) ∈
        closedBall (0 : E1) 10 := by
    rw [minimizer_errataInitCost, mem_closedBall_zero_iff,
      show (10 : ℝ)⁻¹ • ((0 : E1) - (-200 / 3 : ℝ) • e₀) = (20 / 3 : ℝ) • e₀ by module,
      norm_smul, norm_single_zero_one]; norm_num
  have hq_iter :
      (10 : ℝ)⁻¹ • ((0 : E1) - picardHopfLaxIter errataHamiltonian errataInitCost 10 0 0 0) ∈
        closedBall (0 : E1) 10 := by simp
  have hy_star : hopfLaxMinimizer errataHamiltonian errataInitCost 10 0 ∈
      closedBall (0 : E1) 80 := by
    rw [minimizer_errataInitCost, mem_closedBall_zero_iff, norm_smul, norm_single_zero_one]
    norm_num
  have hy_iter : picardHopfLaxIter errataHamiltonian errataInitCost 10 0 0 0 ∈
      closedBall (0 : E1) 80 := by simp
  have hHstar := fenchelConjugate_errataHamiltonian_lipschitzOnWith.dist_le_mul _ hq_star _ hq_iter
  rw [Real.dist_eq, dist_eq_norm, NNReal.coe_ofNat] at hHstar
  obtain ⟨hobj_eq, hrepA⟩ := abs_hopfLaxVal_sub_hopfLaxIterVal_le_of_lipschitzOnWith
    errataHamiltonian_diff errataHamiltonian_strictConvex errataHamiltonian_lip
    errataInitCost_diff errataInitCost_convex errataInitCost_lip (by norm_num) (by norm_num)
    hfin hq_star hq_iter fenchelConjugate_errataHamiltonian_lipschitzOnWith hy_star hy_iter
    errataInitCost_lipschitzOnWith
  have hrepB := abs_hopfLaxVal_sub_hopfLaxIterVal_le_quad
    errataHamiltonian_diff errataHamiltonian_strictConvex errataHamiltonian_lip
    errataInitCost_diff errataInitCost_convex errataInitCost_lip (by norm_num) (by norm_num)
    hHstar
  have hgrad_norm :
      ‖gradient errataInitCost (hopfLaxMinimizer errataHamiltonian errataInitCost 10 0)‖ =
        20 / 3 := by
    rw [minimizer_errataInitCost, (errataInitCost_gradient _).2,
      show (10 : ℝ) • e₀ + (1 / 20 : ℝ) • ((-200 / 3 : ℝ) • e₀) = (20 / 3 : ℝ) • e₀ by module,
      norm_smul, norm_single_zero_one]; norm_num
  refine ⟨errataHamiltonian_diff, errataHamiltonian_strictConvex, errataHamiltonian_lip,
    errataInitCost_diff, errataInitCost_convex, errataInitCost_lip, by norm_num, by norm_num,
    hfin, hq_star, hq_iter, fenchelConjugate_errataHamiltonian_lipschitzOnWith, hy_star, hy_iter,
    errataInitCost_lipschitzOnWith, hHstar, hobj_eq, hrepA, hrepB, ?_, ?_, ?_⟩
  · rw [hopfLaxVal_errataInitCost_zero, hopfLaxIterVal_errataInitCost_zero]; norm_num
  · rw [residual_errataInitCost_zero_norm]; norm_num
  · rw [hgrad_norm, residual_errataInitCost_zero_norm]; norm_num
/-- **Sharpness of the gradient error constant `L_g`**: on `EuclideanSpace ℝ (Fin 1)` with
`H = g = errataHamiltonian` (`L_H = L_g = 1`), no constant `c < 1` can replace `L_g = 1` in
`‖gradient (hopfLaxVal H g t) x - hopfLaxIterGrad H g t x y₀ 0‖ ≤ L_g * ‖r^{(0)}‖`. -/
theorem sharpness_gradient_error_constant {c : ℝ} (hc : c < 1) :
    let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
    ∃ t : ℝ, 0 < t ∧ t * 1 * 1 < 1 ∧
      0 < ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian t 0 e₀ 0‖ ∧
      c * ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian t 0 e₀ 0‖ <
        ‖gradient (fun x' ↦ hopfLaxVal errataHamiltonian errataHamiltonian t x') 0 -
          hopfLaxIterGrad errataHamiltonian errataHamiltonian t 0 e₀ 0‖ := by
  let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
  let t : ℝ := if c ≤ 0 then 1 / 2 else min (1 / 2) ((1 - c) / (2 * c))
  have ht_pos : 0 < t := by
    dsimp only [t]; split_ifs <;> [norm_num; exact lt_min (by norm_num) (div_pos (by linarith)
      (by linarith))]
  have ht_le_half : t ≤ 1 / 2 := by dsimp only [t]; split_ifs <;> [norm_num; exact min_le_left _ _]
  have ht_contr : t * 1 * 1 < 1 := by linarith
  have hyStar := minimizer_errataHamiltonian_zero ht_pos.le ht_contr
  have hres_norm :
      ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian t 0 e₀ 0‖ = 1 + t := by
    rw [picardHopfLaxResidual_apply, picardHopfLaxIter_succ, picardHopfLaxIter_zero,
      picardHopfLaxOp_apply, (errataHamiltonian_gradient _).2, (errataHamiltonian_gradient e₀).2,
      show (0 : E1) - t • e₀ - e₀ = (-(1 + t)) • e₀ by module,
      norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
  have hgrad_norm : ‖gradient (fun x' ↦ hopfLaxVal errataHamiltonian errataHamiltonian t x') 0 -
      hopfLaxIterGrad errataHamiltonian errataHamiltonian t 0 e₀ 0‖ = 1 := by
    rw [gradient_hopfLaxVal errataHamiltonian_diff errataHamiltonian_strictConvex
        errataHamiltonian_lip errataHamiltonian_diff errataHamiltonian_strictConvex.convexOn
        errataHamiltonian_lip ht_pos ht_contr 0, hyStar, hopfLaxIterGrad_apply,
      picardHopfLaxIter_zero, (errataHamiltonian_gradient 0).2, (errataHamiltonian_gradient e₀).2,
      zero_sub, norm_neg, norm_single_zero_one]
  refine ⟨t, ht_pos, ht_contr, by rw [hres_norm]; linarith, ?_⟩; rw [hres_norm, hgrad_norm]
  by_cases hc0 : c ≤ 0
  · nlinarith
  · have hc_pos : 0 < c := not_le.1 hc0
    have ht_bound : t ≤ (1 - c) / (2 * c) := by dsimp only [t]; split_ifs; exact min_le_right _ _
    have hm := mul_le_mul_of_nonneg_left ht_bound hc_pos.le
    have heq : c * ((1 - c) / (2 * c)) = (1 - c) / 2 := by field_simp [hc_pos.ne']
    linarith
/-- **Exact tightness of linear contraction and `picardIterationBound`** on
`EuclideanSpace ℝ (Fin 1)` with `H = g = errataHamiltonian`, `t = 1 / 2`, `x = 0`, `y₀ = e₀`. -/
theorem sharpness_iteration_complexity_bound :
    let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
    let yStar := hopfLaxMinimizer errataHamiltonian errataHamiltonian (1 / 2) 0
    (∀ k : ℕ, ‖picardHopfLaxIter errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ k - yStar‖ =
        (1 / 2 : ℝ) ^ k * ‖e₀ - yStar‖ ∧
      ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ k‖ =
        (1 + 1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k * ‖e₀ - yStar‖) ∧
    ∀ m : ℕ, 1 ≤ m → let ε : ℝ := (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ m
      picardIterationBound (1 / 2) ‖e₀ - yStar‖ ε = m ∧
        ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ m‖ = ε ∧
        ∀ k < m,
          ε < ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ k‖ := by
  let E1 := EuclideanSpace ℝ (Fin 1); let e₀ : E1 := EuclideanSpace.single 0 1
  have hyStar := minimizer_errataHamiltonian_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hiter (k : ℕ) : picardHopfLaxIter errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ k =
      (-1 / 2 : ℝ) ^ k • e₀ := by
    induction k with
    | zero => simp
    | succ k ih => rw [picardHopfLaxIter_succ, ih, picardHopfLaxOp_apply,
        (errataHamiltonian_gradient _).2, (errataHamiltonian_gradient _).2, zero_sub, smul_smul,
        pow_succ']; module
  have hres_formula (k : ℕ) :
      ‖picardHopfLaxResidual errataHamiltonian errataHamiltonian (1 / 2) 0 e₀ k‖ =
        (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    rw [picardHopfLaxResidual_apply, hiter (k + 1), hiter k, pow_succ,
      show ((-1 / 2 : ℝ) ^ k * (-1 / 2 : ℝ)) • e₀ - (-1 / 2 : ℝ) ^ k • e₀ =
        ((-3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ k) • e₀ by module,
      norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs, abs_mul, abs_pow]; norm_num
  refine ⟨fun k ↦ ?_, fun m hm ↦ ?_⟩
  · rw [hyStar, sub_zero, sub_zero, norm_single_zero_one, mul_one, mul_one, hiter k,
      hres_formula k, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs, abs_pow]
    exact ⟨by norm_num, by ring⟩
  · intro ε
    have hpow_lt_one := pow_lt_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.one_le_iff_ne_zero.1 hm)
    have hε_lt : ε < (1 + 1 / 2 : ℝ) * ‖e₀ -
        hopfLaxMinimizer errataHamiltonian errataHamiltonian (1 / 2) 0‖ := by
      rw [hyStar, sub_zero, norm_single_zero_one, mul_one]; dsimp only [ε]; linarith
    have hbound_eq : picardIterationBound (1 / 2)
        ‖e₀ - hopfLaxMinimizer errataHamiltonian errataHamiltonian (1 / 2) 0‖ ε = m := by
      rw [picardIterationBound_of_lt hε_lt, hyStar, sub_zero, norm_single_zero_one, mul_one]
      have hquot : (1 + 1 / 2 : ℝ) / ε = ((1 / 2 : ℝ) ^ m)⁻¹ := by
        dsimp only [ε]; field_simp [pow_ne_zero m (by norm_num : (1 / 2 : ℝ) ≠ 0)]; norm_num
      have hlog_ne := (neg_pos.2 (Real.log_neg (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))).ne'
      rw [hquot, Real.log_inv, Real.log_pow,
        show -((m : ℝ) * Real.log (1 / 2 : ℝ)) = (m : ℝ) * (-Real.log (1 / 2 : ℝ)) by ring,
        mul_div_cancel_right₀ _ hlog_ne, Nat.ceil_natCast]
    refine ⟨hbound_eq, hres_formula m, fun k hk ↦ ?_⟩; rw [hres_formula k]; dsimp only [ε]
    exact mul_lt_mul_of_pos_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hk)
      (by norm_num)
end CounterexampleAndWitnesses
end Papers.arxiv_2602_05124
