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

public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.FirstOrder.PolyakStepsize
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.StrongSmooth
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import TauCeti.Analysis.Calculus.Gradient

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Technical Preliminaries and Finite-Sum Smoothness for USAM

First-order convexity, strong convexity, and $L$-smoothness bridges on complete real inner
product spaces, together with finite-sum and mini-batch objective regularity for
*Adaptive Sharpness-Aware Minimization with a Polyak-type Step size* (`arXiv:2606.01827`).

## Main declarations

- Convexity, strong convexity, and smoothness equivalences:
  `Papers.arxiv_2606_01827.convexOn_iff_tangent_grad`,
  `Papers.arxiv_2606_01827.convexOn_iff_mono_grad`,
  `Papers.arxiv_2606_01827.strongConvexOn_iff_sub_half_norm_sq_convexOn`,
  `Papers.arxiv_2606_01827.hasLipschitzGrad_grad_iff`,
  `Papers.arxiv_2606_01827.hasLipschitzGrad_grad_descent`,
  `Papers.arxiv_2606_01827.hasLipschitzGrad_grad_iff_descent_of_convexOn`.
- Strong convexity and smoothness inequalities:
  `Papers.arxiv_2606_01827.strongConvex_grad_mono`,
  `Papers.arxiv_2606_01827.grad_eq_zero_of_isMin`,
  `Papers.arxiv_2606_01827.strongConvex_quadratic_growth`,
  `Papers.arxiv_2606_01827.strongConvex_pl_ineq`,
  `Papers.arxiv_2606_01827.strongConvex_error_bound`,
  `Papers.arxiv_2606_01827.smooth_grad_inner_le`,
  `Papers.arxiv_2606_01827.smooth_grad_self_bound_of_lower`,
  `Papers.arxiv_2606_01827.smooth_grad_self_bound`,
  `Papers.arxiv_2606_01827.smooth_quadratic_upper`,
  `Papers.arxiv_2606_01827.smooth_error_bound`.
- Finite-sum and mini-batch objectives: `Papers.arxiv_2606_01827.miniBatchObj`,
  `Papers.arxiv_2606_01827.finiteSumObj`, `Papers.arxiv_2606_01827.gradient_miniBatchObj`,
  `Papers.arxiv_2606_01827.gradient_finiteSumObj`,
  `Papers.arxiv_2606_01827.convexOn_miniBatchObj`,
  `Papers.arxiv_2606_01827.convexOn_finiteSumObj`,
  `Papers.arxiv_2606_01827.hasLipschitzGrad_miniBatchObj`,
  `Papers.arxiv_2606_01827.hasLipschitzGrad_finiteSumObj`,
  `Papers.arxiv_2606_01827.finiteSumObj_eq_avg_powersetCard`.

## Source correspondence

Formalizes Appendix B.1 and finite-sum preliminaries
(`\eqref{eq:stoch-main-prob}`) of `main.tex` (`arXiv:2606.01827`).

## Formalization Notes

The definition of $L$-smoothness in Appendix B.1 states an equivalence between $L$-Lipschitz
continuity of $\nabla f$ and the one-sided quadratic upper bound (`\eqref{eq:smooth-more}`) without
assuming convexity; `hasLipschitzGrad_grad_iff_descent_of_convexOn` provides the valid equivalence
under convexity (with a counterexample in `Counterexamples.lean`).
-/

public section

open PaperLib.Optimization.FirstOrder Set Finset
open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2606_01827

section StrongConvexBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Characterization of `μ`-strong convexity via convexity of `x ↦ f x - μ / 2 * ‖x‖ ^ 2` on
`Set.univ`. -/
theorem strongConvexOn_iff_sub_half_norm_sq_convexOn {μ : ℝ} {f : E → ℝ} :
    StrongConvexOn univ μ f ↔ ConvexOn ℝ univ (fun x ↦ f x - μ / 2 * ‖x‖ ^ 2) :=
  strongConvexOn_iff_convex

end StrongConvexBridge

section ConvexSmoothBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Differentiable convexity via supporting tangent hyperplanes: `f` is convex on `Set.univ`
if and only if `f y + ⟪∇ f y, x - y⟫_ℝ ≤ f x` for all `x, y : E`. -/
theorem convexOn_iff_tangent_grad {f : E → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ univ f ↔ ∀ x y : E, f y + ⟪∇ f y, x - y⟫_ℝ ≤ f x := by
  rw [convexOn_iff_tangent_le_of_hasGradientAt convex_univ (fun z _ ↦ (hf z).hasGradientAt)]
  exact ⟨fun h x y ↦ h y (mem_univ y) x (mem_univ x),
    fun h y _ x _ ↦ h x y⟩

/-- Differentiable convexity via gradient monotonicity: `f` is convex on `Set.univ` if and only
if `0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ` for all `x, y : E`. -/
theorem convexOn_iff_mono_grad {f : E → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ univ f ↔ ∀ x y : E, 0 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ := by
  rw [convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ (fun z _ ↦ (hf z).hasGradientAt)]
  exact ⟨fun h x y ↦ h y (mem_univ y) x (mem_univ x),
    fun h y _ x _ ↦ h x y⟩

/-- Characterization of `TauCeti.HasLipschitzGrad L f (∇ f)` when `0 ≤ L` and `f` is
differentiable everywhere. -/
theorem hasLipschitzGrad_grad_iff {L : ℝ} {f : E → ℝ} (hL : 0 ≤ L) (hf : Differentiable ℝ f) :
    TauCeti.HasLipschitzGrad L f (∇ f) ↔ ∀ x y : E, ‖∇ f x - ∇ f y‖ ≤ L * ‖x - y‖ := by
  rw [TauCeti.hasLipschitzGrad_iff]
  exact ⟨fun h ↦ h.2.2,
    fun h ↦ ⟨hL, fun x ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf x).hasGradientAt, h⟩⟩

/-- Descent lemma for `L`-smooth functions: if `TauCeti.HasLipschitzGrad L f (∇ f)`, then
`f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2` for all `x, y : E`. -/
theorem hasLipschitzGrad_grad_descent {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) (x y : E) :
    f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 :=
  hsmooth.apply_le_add_inner_add_div_norm_sq y x

/-- Repaired descent-lemma equivalence for convex differentiable functions: if `0 < L`, `f` is
differentiable everywhere, and `f` is convex on `Set.univ`, then
`TauCeti.HasLipschitzGrad L f (∇ f)` holds if and only if
`f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2` for all `x, y : E`. -/
theorem hasLipschitzGrad_grad_iff_descent_of_convexOn {L : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ univ f) :
    TauCeti.HasLipschitzGrad L f (∇ f) ↔
      ∀ x y : E, f x ≤ f y + ⟪∇ f y, x - y⟫_ℝ + L / 2 * ‖x - y‖ ^ 2 := by
  constructor
  · intro h x y
    exact hasLipschitzGrad_grad_descent h x y
  · intro hdesc
    refine (hasLipschitzGrad_grad_iff hL.le hf_diff).mpr fun x y ↦ ?_
    have hbh := TauCeti.baillon_haddad_of_convexOn_of_quad_upper_bound hL hf_conv
      (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt)
      (fun u v ↦ hdesc v u) x y
    by_cases hxy : x = y
    · subst hxy; simp
    · have hcs : ‖∇ f x - ∇ f y‖ ^ 2 ≤ L * (‖∇ f x - ∇ f y‖ * ‖x - y‖) :=
        hbh.trans (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) hL.le)
      by_cases hg : ‖∇ f x - ∇ f y‖ = 0
      · rw [hg]; exact mul_nonneg hL.le (norm_nonneg _)
      · have hg_pos : 0 < ‖∇ f x - ∇ f y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hg)
        exact le_of_mul_le_mul_left (by nlinarith) hg_pos

end ConvexSmoothBridges

section QuadraticGrowthNoComplete

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic lower growth from `μ`-strong convexity around a global minimizer `xStar`:
`μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar`. -/
theorem strongConvex_quadratic_growth {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ μ f) {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    μ / 2 * ‖x - xStar‖ ^ 2 ≤ f x - f xStar :=
  hf.half_mul_norm_sub_sq_le_of_isMin hmin x

end QuadraticGrowthNoComplete

section StrongConvexAndSmoothProps

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Strong monotonicity of the gradient of a `μ`-strongly convex differentiable function. -/
theorem strongConvex_grad_mono {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ μ f) (hf_diff : Differentiable ℝ f) (x y : E) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪∇ f x - ∇ f y, x - y⟫_ℝ :=
  TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn hf
    (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff z).hasGradientAt) x y

/-- First-order Fermat stationarity at a global minimizer of a differentiable function. -/
theorem grad_eq_zero_of_isMin {f : E → ℝ} (hf_diff : Differentiable ℝ f)
    {xStar : E} (hmin : IsMinOn f univ xStar) : ∇ f xStar = 0 := by
  have hloc : IsLocalMin f xStar := Filter.Eventually.of_forall fun y ↦ hmin (mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero (hf_diff xStar).hasFDerivAt
  rw [gradient, hf0, map_zero]

/-- Polyak-Lojasiewicz inequality for differentiable `μ`-strongly convex functions (`0 < μ`):
`f x - f y ≤ 1 / (2 * μ) * ‖∇ f x‖ ^ 2` for all `x, y : E`. -/
theorem strongConvex_pl_ineq {μ : ℝ} {f : E → ℝ}
    (hμ : 0 < μ) (hf : StrongConvexOn univ μ f) (hf_diff : Differentiable ℝ f)
    (x y : E) :
    f x - f y ≤ 1 / (2 * μ) * ‖∇ f x‖ ^ 2 := by
  have hfg : f x + ⟪∇ f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
    have hd := hasGradientAt_iff_hasFDerivAt_innerSL.mp (hf_diff x).hasGradientAt
    exact hf.add_inner_add_half_le_of_hasFDerivAt hd y
  have hsq_nonneg : 0 ≤ 1 / (2 * μ) * ‖∇ f x + μ • (y - x)‖ ^ 2 := by positivity
  have hexp : ‖∇ f x + μ • (y - x)‖ ^ 2 =
      ‖∇ f x‖ ^ 2 + 2 * μ * ⟪∇ f x, y - x⟫_ℝ + μ ^ 2 * ‖y - x‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow]
    ring
  have hmul : 1 / (2 * μ) * ‖∇ f x + μ • (y - x)‖ ^ 2 =
      1 / (2 * μ) * ‖∇ f x‖ ^ 2 + ⟪∇ f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 := by
    rw [hexp]
    have hμ0 : μ ≠ 0 := hμ.ne'
    field_simp
  linarith [hfg, hsq_nonneg, hmul]

/-- Error bound for differentiable `μ`-strongly convex functions:
`μ * ‖x - xStar‖ ≤ ‖∇ f x‖`. -/
theorem strongConvex_error_bound {μ : ℝ} {f : E → ℝ}
    (hf : StrongConvexOn univ μ f) (hf_diff : Differentiable ℝ f)
    {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    μ * ‖x - xStar‖ ≤ ‖∇ f x‖ := by
  have hmono := strongConvex_grad_mono hf hf_diff x xStar
  rw [grad_eq_zero_of_isMin hf_diff hmin, sub_zero] at hmono
  by_cases hx : ‖x - xStar‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hpos : 0 < ‖x - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    have hcs : μ * ‖x - xStar‖ ^ 2 ≤ ‖∇ f x‖ * ‖x - xStar‖ :=
      hmono.trans (real_inner_le_norm (∇ f x) (x - xStar))
    exact le_of_mul_le_mul_right (by nlinarith) hpos

/-- Gradient-difference inner product bound for `L`-smooth functions:
`⟪∇ f x - ∇ f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2`. -/
theorem smooth_grad_inner_le {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f)) (x y : E) :
    ⟪∇ f x - ∇ f y, x - y⟫_ℝ ≤ L * ‖x - y‖ ^ 2 := by
  calc ⟪∇ f x - ∇ f y, x - y⟫_ℝ
      ≤ ‖∇ f x - ∇ f y‖ * ‖x - y‖ := real_inner_le_norm _ _
    _ ≤ (L * ‖x - y‖) * ‖x - y‖ :=
        mul_le_mul_of_nonneg_right (hsmooth.lipschitz x y) (norm_nonneg _)
    _ = L * ‖x - y‖ ^ 2 := by ring

/-- Gradient self-bounding inequality for `L`-smooth functions (`0 < L`) with an arbitrary
global lower bound `ℓ`: `1 / (2 * L) * ‖∇ f x‖ ^ 2 ≤ f x - ℓ`. -/
theorem smooth_grad_self_bound_of_lower {L ℓ : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    (hlow : ∀ y : E, ℓ ≤ f y) (x : E) :
    1 / (2 * L) * ‖∇ f x‖ ^ 2 ≤ f x - ℓ := by
  have hsq := TauCeti.norm_sq_le_two_mul_sub_of_quad_upper_bound hL
    (hsmooth.apply_le_add_inner_add_div_norm_sq x) hlow
  have h2L : 0 < 2 * L := mul_pos two_pos hL
  rw [one_div, inv_mul_le_iff₀ h2L]
  exact hsq

/-- Gradient self-bounding inequality at a global minimizer `xStar` for `L`-smooth functions
(`0 < L`): `1 / (2 * L) * ‖∇ f x‖ ^ 2 ≤ f x - f xStar`. -/
theorem smooth_grad_self_bound {L : ℝ} {f : E → ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    1 / (2 * L) * ‖∇ f x‖ ^ 2 ≤ f x - f xStar :=
  smooth_grad_self_bound_of_lower hL hsmooth (fun y ↦ hmin (mem_univ y)) x

/-- Quadratic upper bound at a global minimizer `xStar` for `L`-smooth functions:
`f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2`. -/
theorem smooth_quadratic_upper {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 :=
  hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin x

/-- Gradient error bound at a global minimizer `xStar` for `L`-smooth functions:
`‖∇ f x‖ ≤ L * ‖x - xStar‖`. -/
theorem smooth_error_bound {L : ℝ} {f : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f (∇ f))
    {xStar : E} (hmin : IsMinOn f univ xStar) (x : E) :
    ‖∇ f x‖ ≤ L * ‖x - xStar‖ := by
  simpa [hsmooth.grad_eq_zero_of_isMin hmin] using hsmooth.lipschitz x xStar

end StrongConvexAndSmoothProps

section FiniteSumDefs

variable {E : Type*}

/-- Mini-batch average objective `f_S(x) = (|S| : ℝ)⁻¹ * ∑ i ∈ S, f_comp i x`. -/
noncomputable def miniBatchObj {n : ℕ} (f_comp : Fin n → E → ℝ) (S : Finset (Fin n))
    (x : E) : ℝ :=
  ProbabilityTheory.miniBatchAvg (fun i ↦ f_comp i x) S

/-- Finite-sum objective `f(x) = (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i x`. -/
noncomputable def finiteSumObj {n : ℕ} (f_comp : Fin n → E → ℝ) (x : E) : ℝ :=
  miniBatchObj f_comp Finset.univ x

/-- Definitional formula for `Papers.arxiv_2606_01827.miniBatchObj`. -/
theorem miniBatchObj_def {n : ℕ} (f_comp : Fin n → E → ℝ) (S : Finset (Fin n)) (x : E) :
    miniBatchObj f_comp S x = ProbabilityTheory.miniBatchAvg (fun i ↦ f_comp i x) S := by
  rfl

/-- Definitional formula for `Papers.arxiv_2606_01827.finiteSumObj`. -/
theorem finiteSumObj_def {n : ℕ} (f_comp : Fin n → E → ℝ) (x : E) :
    finiteSumObj f_comp x = miniBatchObj f_comp Finset.univ x := by
  rfl

@[simp, grind =]
theorem miniBatchObj_univ {n : ℕ} (f_comp : Fin n → E → ℝ) (x : E) :
    miniBatchObj f_comp Finset.univ x = finiteSumObj f_comp x := by
  rfl

@[simp, grind =]
theorem miniBatchObj_empty {n : ℕ} (f_comp : Fin n → E → ℝ) (x : E) :
    miniBatchObj f_comp ∅ x = 0 := by
  simp [miniBatchObj_def]

@[simp, grind =]
theorem miniBatchObj_singleton {n : ℕ} (f_comp : Fin n → E → ℝ) (i : Fin n) (x : E) :
    miniBatchObj f_comp {i} x = f_comp i x := by
  simp [miniBatchObj_def]

/-- Upper bound on a mini-batch average of real values bounded by `L_max` on a nonempty
mini-batch `S`. -/
theorem miniBatchAvg_le_of_le {n : ℕ} {L_comp : Fin n → ℝ} {S : Finset (Fin n)} {L_max : ℝ}
    (hS : S.Nonempty) (hbound : ∀ i ∈ S, L_comp i ≤ L_max) :
    ProbabilityTheory.miniBatchAvg L_comp S ≤ L_max := by
  have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_ne_zero
  rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul]
  calc (#S : ℝ)⁻¹ * ∑ i ∈ S, L_comp i
      ≤ (#S : ℝ)⁻¹ * ∑ _i ∈ S, L_max :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hbound) (by positivity)
    _ = (#S : ℝ)⁻¹ * ((#S : ℝ) * L_max) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = L_max := by rw [← mul_assoc, inv_mul_cancel₀ hcard, one_mul]

/-- Positivity of `ProbabilityTheory.miniBatchAvg L_comp S` when `S` is nonempty and each
`0 < L_comp i` for `i ∈ S`. -/
theorem miniBatchAvg_pos_of_pos {n : ℕ} {L_comp : Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.Nonempty) (hpos : ∀ i ∈ S, 0 < L_comp i) :
    0 < ProbabilityTheory.miniBatchAvg L_comp S := by
  have hcard : 0 < (#S : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul]
  exact mul_pos (inv_pos.mpr hcard) (Finset.sum_pos hpos hS)

/-- Unbiasedness of uniform size-`τ` mini-batch sampling: the average of `miniBatchObj f_comp S x`
over all `τ`-element subsets `S ⊆ Finset.univ` equals `finiteSumObj f_comp x`. -/
theorem finiteSumObj_eq_avg_powersetCard {n τ : ℕ} (f_comp : Fin n → E → ℝ) (x : E)
    (hτ1 : 1 ≤ τ) (hτn : τ ≤ n) :
    (Nat.choose n τ : ℝ)⁻¹ *
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard τ, miniBatchObj f_comp S x =
      finiteSumObj f_comp x := by
  have hcard : #(Finset.univ : Finset (Fin n)) = n := Finset.card_fin n
  have havg := ProbabilityTheory.miniBatchAvg_powersetCard_eq
    (S := (Finset.univ : Finset (Fin n))) hτ1 (by simpa [hcard] using hτn) (fun i ↦ f_comp i x)
  simpa [hcard, smul_eq_mul, miniBatchObj_def, finiteSumObj_def] using havg

end FiniteSumDefs

section FiniteSumConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Convexity of `miniBatchObj f_comp S` when every component in `S` is convex on `Set.univ`. -/
theorem convexOn_miniBatchObj {n : ℕ} {f_comp : Fin n → E → ℝ} {S : Finset (Fin n)}
    (hf : ∀ i ∈ S, ConvexOn ℝ univ (f_comp i)) :
    ConvexOn ℝ univ (miniBatchObj f_comp S) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [miniBatchObj_def, ProbabilityTheory.miniBatchAvg_def, smul_eq_mul]
  have hS : (0 : ℝ) ≤ (#S : ℝ)⁻¹ := by positivity
  have hsum : ∑ i ∈ S, f_comp i (a • x + b • y) ≤
      ∑ i ∈ S, (a * f_comp i x + b * f_comp i y) :=
    Finset.sum_le_sum fun i hi ↦ by
      simpa [smul_eq_mul] using (hf i hi).2 (mem_univ x) (mem_univ y) ha hb hab
  have hrhs : (#S : ℝ)⁻¹ * ∑ i ∈ S, (a * f_comp i x + b * f_comp i y) =
      a * ((#S : ℝ)⁻¹ * ∑ i ∈ S, f_comp i x) + b * ((#S : ℝ)⁻¹ * ∑ i ∈ S, f_comp i y) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  exact (mul_le_mul_of_nonneg_left hsum hS).trans_eq hrhs

/-- Convexity of `finiteSumObj f_comp` when every component is convex on `Set.univ`. -/
theorem convexOn_finiteSumObj {n : ℕ} {f_comp : Fin n → E → ℝ}
    (hf : ∀ i, ConvexOn ℝ univ (f_comp i)) :
    ConvexOn ℝ univ (finiteSumObj f_comp) :=
  convexOn_miniBatchObj fun i _ ↦ hf i

end FiniteSumConvex

section FiniteSumSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of a mini-batch objective at `x`, provided every component `i ∈ S` is
differentiable at `x`. -/
theorem hasGradientAt_miniBatchObj {n : ℕ} {f_comp : Fin n → E → ℝ} {S : Finset (Fin n)} {x : E}
    (hf : ∀ i ∈ S, DifferentiableAt ℝ (f_comp i) x) :
    HasGradientAt (miniBatchObj f_comp S)
      (ProbabilityTheory.miniBatchAvg (fun i ↦ ∇ (f_comp i) x) S) x := by
  have hsum : HasFDerivAt (fun y : E ↦ ∑ i ∈ S, f_comp i y)
      (∑ i ∈ S, InnerProductSpace.toDual ℝ E (∇ (f_comp i) x)) x := by
    have hraw := HasFDerivAt.sum (u := S) fun i hi ↦ (hf i hi).hasGradientAt.hasFDerivAt
    convert hraw using 1
    ext y; simp
  have hsmul : HasFDerivAt (miniBatchObj f_comp S)
      (((#S : ℝ)⁻¹) • ∑ i ∈ S, InnerProductSpace.toDual ℝ E (∇ (f_comp i) x)) x := by
    have hraw := hsum.const_smul ((#S : ℝ)⁻¹)
    convert hraw using 1
    ext y; simp [miniBatchObj_def, ProbabilityTheory.miniBatchAvg_def]
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hsmul using 1
  simp [ProbabilityTheory.miniBatchAvg_def, map_smul, map_sum]

/-- Differentiability of `miniBatchObj f_comp S` when every component in `S` is
differentiable. -/
theorem differentiable_miniBatchObj {n : ℕ} {f_comp : Fin n → E → ℝ} {S : Finset (Fin n)}
    (hf : ∀ i ∈ S, Differentiable ℝ (f_comp i)) :
    Differentiable ℝ (miniBatchObj f_comp S) := fun x ↦
  (hasGradientAt_miniBatchObj (fun i hi ↦ hf i hi x)).differentiableAt

/-- Exact formula for `∇ (miniBatchObj f_comp S) x`. -/
theorem gradient_miniBatchObj {n : ℕ} {f_comp : Fin n → E → ℝ} {S : Finset (Fin n)} {x : E}
    (hf : ∀ i ∈ S, DifferentiableAt ℝ (f_comp i) x) :
    ∇ (miniBatchObj f_comp S) x = ProbabilityTheory.miniBatchAvg (fun i ↦ ∇ (f_comp i) x) S :=
  (hasGradientAt_miniBatchObj hf).gradient

/-- Differentiability of `finiteSumObj f_comp` when every component is differentiable. -/
theorem differentiable_finiteSumObj {n : ℕ} {f_comp : Fin n → E → ℝ}
    (hf : ∀ i, Differentiable ℝ (f_comp i)) :
    Differentiable ℝ (finiteSumObj f_comp) :=
  differentiable_miniBatchObj fun i _ ↦ hf i

/-- Exact formula for `∇ (finiteSumObj f_comp) x`. -/
theorem gradient_finiteSumObj {n : ℕ} {f_comp : Fin n → E → ℝ} {x : E}
    (hf : ∀ i, DifferentiableAt ℝ (f_comp i) x) :
    ∇ (finiteSumObj f_comp) x =
      ProbabilityTheory.miniBatchAvg (fun i ↦ ∇ (f_comp i) x) Finset.univ :=
  gradient_miniBatchObj fun i _ ↦ hf i

/-- A mini-batch objective `miniBatchObj f_comp S` is `L_S`-smooth with
`L_S = ProbabilityTheory.miniBatchAvg L_comp S` whenever each `f_comp i` for `i ∈ S` is
`L_comp i`-smooth. -/
theorem hasLipschitzGrad_miniBatchObj {n : ℕ} {f_comp : Fin n → E → ℝ} {L_comp : Fin n → ℝ}
    {S : Finset (Fin n)}
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i))) :
    TauCeti.HasLipschitzGrad (ProbabilityTheory.miniBatchAvg L_comp S)
      (miniBatchObj f_comp S) (∇ (miniBatchObj f_comp S)) := by
  have hdiff : ∀ i ∈ S, Differentiable ℝ (f_comp i) := fun i hi x ↦
    ((hL i hi).hasFDerivAt x).differentiableAt
  have hL_nn : 0 ≤ ProbabilityTheory.miniBatchAvg L_comp S := by
    rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi ↦ (hL i hi).nonneg)
  refine (hasLipschitzGrad_grad_iff hL_nn (differentiable_miniBatchObj hdiff)).mpr fun x y ↦ ?_
  rw [gradient_miniBatchObj (fun i hi ↦ hdiff i hi x),
    gradient_miniBatchObj (fun i hi ↦ hdiff i hi y),
    ← ProbabilityTheory.miniBatchAvg_sub, ProbabilityTheory.miniBatchAvg_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  calc (#S : ℝ)⁻¹ * ‖∑ i ∈ S, (∇ (f_comp i) x - ∇ (f_comp i) y)‖
      ≤ (#S : ℝ)⁻¹ * ∑ i ∈ S, ‖∇ (f_comp i) x - ∇ (f_comp i) y‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le S _) (by positivity)
    _ ≤ (#S : ℝ)⁻¹ * ∑ i ∈ S, L_comp i * ‖x - y‖ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ (hL i hi).lipschitz x y)
          (by positivity)
    _ = ProbabilityTheory.miniBatchAvg L_comp S * ‖x - y‖ := by
        rw [ProbabilityTheory.miniBatchAvg_def, smul_eq_mul, ← Finset.sum_mul]
        ring

/-- If every component `f_comp i` is `L_comp i`-smooth with `L_comp i ≤ L_max`, then for any
mini-batch `S`, `miniBatchObj f_comp S` is `L_max`-smooth (when `0 ≤ L_max`). -/
theorem hasLipschitzGrad_miniBatchObj_of_le {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {L_max : ℝ} {S : Finset (Fin n)}
    (hL_max : 0 ≤ L_max)
    (hL : ∀ i ∈ S, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i ∈ S, L_comp i ≤ L_max) :
    TauCeti.HasLipschitzGrad L_max (miniBatchObj f_comp S) (∇ (miniBatchObj f_comp S)) := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · have hzero : miniBatchObj f_comp ∅ = fun _ ↦ (0 : ℝ) := by
      ext x; exact miniBatchObj_empty f_comp x
    have hgrad : ∇ (miniBatchObj f_comp ∅) = fun _ ↦ (0 : E) := by
      ext x; rw [hzero, gradient_fun_const]
    refine (hasLipschitzGrad_grad_iff hL_max (by rw [hzero]; exact differentiable_const 0)).mpr
      fun x y ↦ ?_
    rw [hgrad]
    simp [mul_nonneg hL_max (norm_nonneg _)]
  · exact (hasLipschitzGrad_miniBatchObj hL).mono (miniBatchAvg_le_of_le hS hle)

/-- `L_max`-smoothness of `finiteSumObj f_comp` when each component is `L_comp i`-smooth with
`L_comp i ≤ L_max`. -/
theorem hasLipschitzGrad_finiteSumObj {n : ℕ} {f_comp : Fin n → E → ℝ}
    {L_comp : Fin n → ℝ} {L_max : ℝ} (hL_max : 0 ≤ L_max)
    (hL : ∀ i, TauCeti.HasLipschitzGrad (L_comp i) (f_comp i) (∇ (f_comp i)))
    (hle : ∀ i, L_comp i ≤ L_max) :
    TauCeti.HasLipschitzGrad L_max (finiteSumObj f_comp) (∇ (finiteSumObj f_comp)) :=
  hasLipschitzGrad_miniBatchObj_of_le hL_max (fun i _ ↦ hL i) (fun i _ ↦ hle i)

end FiniteSumSmooth

end Papers.arxiv_2606_01827
