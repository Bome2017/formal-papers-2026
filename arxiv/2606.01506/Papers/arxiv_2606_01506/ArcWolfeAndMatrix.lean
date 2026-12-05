module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "An arc-search BFGS algorithm
   for unconstrained nonlinear optimization problems", arXiv:2606.01506,
   https://arxiv.org/abs/2606.01506v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01506.Defs
public import PaperLib.Optimization.FirstOrder.HessianTaylor

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Arc-Search Wolfe Conditions, Averaged Hessian Taylor Bounds, and BFGS Positive Definiteness

Section 3 preliminary matrix, calculus, and Wolfe-condition lemmas for the arc-search BFGS
algorithm (`arXiv:2606.01506v1`, `arcBFGS.tex:411-695`), proved under standard Lean axioms:

* **Trigonometric step bounds**: `half_sin_sq_le_one_sub_cos`,
  `one_sub_cos_le_sin_sq_of_cos_nonneg`, `one_sub_cos_le_half_sq`, `one_sub_cos_le_sq`.
* **Positive curvature of Wolfe / `InGammaRange` steps**: `inner_grad_sub_pos_of_wolfe`,
  `dotProduct_y_s_pos_of_wolfe`, `dotProduct_y_s_pos_of_Ioc`, `dotProduct_z_s_pos_of_y_s_pos`,
  `dotProduct_z_s_pos_of_wolfe`, `dotProduct_z_s_pos_of_inGammaRange`.
* **Integral Taylor bridge along arcs**: `taylor_grad_integral`, `taylor_grad_integral_apply`,
  `arcStep_grad_integral`, `arcStep_hessianMatrixAverage_bounds`,
  `arcStep_hessianMatrixAverage_posDef`.
* **Secant curvature bounds from `InGammaRange`**: `curvatureLowerCondition_of_gamma_lower`,
  `curvatureLowerCondition_of_inGammaRange`, `curvatureUpperCondition_of_inGammaRange`,
  `satisfiesSecantBounds_of_inGammaRange`, `inGammaRange_iff_Icc_of_satisfiesSecantBounds`.
* **Hereditary positive definiteness and descent along `IsArcBFGSRun`**:
  `posDef_bfgsInvUpdate_of_inGammaRange`, `isDescentDirection_of_posDef`,
  `IsArcBFGSRun.posDef_Einv`, `IsArcBFGSRun.posDef_E`, `IsArcBFGSRun.isDescentDirection`,
  `IsArcBFGSRun.d_ne_zero`, `IsArcBFGSRun.x_succ_ne`, `IsArcBFGSRun.step_secantBounds`,
  `IsArcBFGSRun.step_dot_z_pos`, `IsArcBFGSRun.inv_Einv_succ`.
* **Existence of arc-search Wolfe steps**: `exists_armijo_arcStep`,
  `not_forall_Ioo_satisfiesArcWolfe`, `exists_arcWolfe_step_dependent`.

## Source correspondence

* `arcBFGS.tex:303, 639`: `half_sin_sq_le_one_sub_cos`,
  `one_sub_cos_le_sin_sq_of_cos_nonneg`, `one_sub_cos_le_half_sq`, `one_sub_cos_le_sq`.
* Lemma `\ref{ykskp0}` (`arcBFGS.tex:425-448`): `inner_grad_sub_pos_of_wolfe`,
  `dotProduct_y_s_pos_of_wolfe`, `dotProduct_y_s_pos_of_Ioc`.
* Corollary `\ref{zksk}` (`arcBFGS.tex:451-454`): `dotProduct_z_s_pos_of_y_s_pos`,
  `dotProduct_z_s_pos_of_wolfe`, `dotProduct_z_s_pos_of_inGammaRange`.
* Theorem `\ref{taylor}` & Corollary `\ref{corollaryTaylor}` (`arcBFGS.tex:460-477`):
  `taylor_grad_integral`, `taylor_grad_integral_apply`, `arcStep_grad_integral`,
  `arcStep_hessianMatrixAverage_bounds`, `arcStep_hessianMatrixAverage_posDef`.
* Lemma `\ref{conditionM}` (`arcBFGS.tex:479-579`): `curvatureLowerCondition_of_gamma_lower`,
  `curvatureLowerCondition_of_inGammaRange`, `curvatureUpperCondition_of_inGammaRange`,
  `satisfiesSecantBounds_of_inGammaRange`, `inGammaRange_iff_Icc_of_satisfiesSecantBounds`.
* Lemmas `\ref{succE}` & `\ref{descent}` (`arcBFGS.tex:590-603`):
  `posDef_bfgsInvUpdate_of_inGammaRange`, `isDescentDirection_of_posDef`,
  `IsArcBFGSRun.posDef_Einv`, `IsArcBFGSRun.posDef_E`, `IsArcBFGSRun.isDescentDirection`,
  `IsArcBFGSRun.d_ne_zero`, `IsArcBFGSRun.x_succ_ne`, `IsArcBFGSRun.step_secantBounds`,
  `IsArcBFGSRun.step_dot_z_pos`, `IsArcBFGSRun.inv_Einv_succ`.
* Lemma `\ref{arcWolfe}` (`arcBFGS.tex:623-695`): `exists_armijo_arcStep`,
  `not_forall_Ioo_satisfiesArcWolfe`, `exists_arcWolfe_step_dependent`.

## Formalization Notes addressed

* Lemma `\ref{ykskp0}` omits the step-size conditions ensuring `0 < sin α`, `0 ≤ cos α`, and
  `α < (y ⬝ᵥ d) / (y ⬝ᵥ dDot)` when `0 < y ⬝ᵥ dDot`; `dotProduct_y_s_pos_of_wolfe` includes
  these conditions, while `dotProduct_z_s_pos_of_inGammaRange` gives an unconditional `z ⬝ᵥ s > 0`
  under `InGammaRange`.
* Lemma `\ref{conditionM}` relies on the repaired `InGammaRange` definition on `s ⬝ᵥ s = y ⬝ᵥ s`.
* Lemma `\ref{arcWolfe}` states existence for fixed `0 < σ₁ < σ₂ < 1`, whereas the source proof
  constructs a step-dependent parameter `1 - α * p₃` (`exists_arcWolfe_step_dependent`), and
  no punctured interval `(0, α₀)` satisfies `SatisfiesArcWolfe` for fixed `σ₂ < 1`
  (`not_forall_Ioo_satisfiesArcWolfe`).
-/

public section

open Filter Matrix Set
open scoped Gradient InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2606_01506

/-! ### 1. Trigonometric Step Inequalities -/

section TrigBounds

/-- Unconditional lower bound `(1 / 2) * sin² α ≤ 1 - cos α` for all real `α`. -/
theorem half_sin_sq_le_one_sub_cos (α : ℝ) :
    (1 / 2 : ℝ) * (Real.sin α) ^ 2 ≤ 1 - Real.cos α := by
  linarith [sq_nonneg (1 - Real.cos α), Real.sin_sq_add_cos_sq α]

/-- Upper bound `1 - cos α ≤ sin² α` whenever `0 ≤ cos α`. -/
theorem one_sub_cos_le_sin_sq_of_cos_nonneg {α : ℝ} (hcos : 0 ≤ Real.cos α) :
    1 - Real.cos α ≤ (Real.sin α) ^ 2 := by
  nlinarith [Real.sin_sq_add_cos_sq α, Real.cos_le_one α, hcos]

/-- Quadratic upper bound `1 - cos α ≤ α² / 2` for all real `α`. -/
theorem one_sub_cos_le_half_sq (α : ℝ) : 1 - Real.cos α ≤ α ^ 2 / 2 := by
  linarith [Real.one_sub_sq_div_two_le_cos (x := α)]

/-- Quadratic upper bound `1 - cos α ≤ α²` for all real `α`. -/
theorem one_sub_cos_le_sq (α : ℝ) : 1 - Real.cos α ≤ α ^ 2 :=
  (one_sub_cos_le_half_sq α).trans (half_le_self (sq_nonneg α))

end TrigBounds

/-! ### 2. Internal Euclidean and Dot-Product Helpers -/

section EuclideanHelpers

private lemma inner_eq_dotProduct {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℝ ι) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  have hne : ∃ i : ι, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma ofLp_ne_zero_of_ne_zero {ι : Type*} {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) :
    v.ofLp ≠ 0 := by
  intro h0
  exact hv (WithLp.ofLp_injective 2 (by simpa using h0))

end EuclideanHelpers

/-! ### 3. Positive Curvature of Wolfe and `InGammaRange` Steps -/

section StepCurvature

variable {ι : Type*} [Fintype ι]

/-- Under the arc-search Wolfe curvature condition, `σ₂ < 1`, and a descent direction `d`, the
gradient difference satisfies `(σ₂ - 1) * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ`
and `0 < ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ`. -/
theorem inner_grad_sub_pos_of_wolfe {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} {σ₁ σ₂ α : ℝ}
    (hw : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) (hσ₂ : σ₂ < 1)
    (hd : IsDescentDirection f x d) :
    (σ₂ - 1) * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ ∧
      0 < ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ := by
  have hcurv : σ₂ * ⟪∇ f x, d⟫_ℝ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ :=
    ((satisfiesArcWolfe_iff f x d dDot σ₁ σ₂ α).mp hw).2.2
  have hdesc : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hd
  have hdiff : (σ₂ - 1) * ⟪∇ f x, d⟫_ℝ ≤ ⟪∇ f (arcStep x d dDot α) - ∇ f x, d⟫_ℝ := by
    rw [real_inner_comm (∇ f (arcStep x d dDot α)) d] at hcurv
    rw [inner_sub_left]
    linarith
  have hpos : 0 < (σ₂ - 1) * ⟪∇ f x, d⟫_ℝ :=
    mul_pos_of_neg_of_neg (sub_neg.mpr hσ₂) hdesc
  exact ⟨hdiff, hpos.trans_le hdiff⟩

/-- Repaired curvature positivity for an arc-search Wolfe step: if `0 < sin α`, `0 ≤ cos α`, and
`α < (y ⬝ᵥ d) / (y ⬝ᵥ dDot)` whenever `0 < y ⬝ᵥ dDot`, then `0 < y ⬝ᵥ s`, `s ≠ 0`, and `y ≠ 0`. -/
theorem dotProduct_y_s_pos_of_wolfe {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} {σ₁ σ₂ α : ℝ}
    (hw : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) (hσ₂ : σ₂ < 1)
    (hd : IsDescentDirection f x d) (hsin : 0 < Real.sin α) (hcos : 0 ≤ Real.cos α)
    (hy_small : 0 < (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp →
      α < ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ d.ofLp) /
        ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp)) :
    0 < (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ (arcStep x d dDot α - x).ofLp ∧
      (arcStep x d dDot α - x).ofLp ≠ 0 ∧
      (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ≠ 0 := by
  set s : ι → ℝ := (arcStep x d dDot α - x).ofLp
  set y : ι → ℝ := (∇ f (arcStep x d dDot α) - ∇ f x).ofLp
  have hα : 0 < α := ((satisfiesArcWolfe_iff f x d dDot σ₁ σ₂ α).mp hw).1
  have hyd : 0 < y ⬝ᵥ d.ofLp := by
    have h := (inner_grad_sub_pos_of_wolfe hw hσ₂ hd).2
    rwa [inner_eq_dotProduct] at h
  have hs_eq : s = Real.sin α • d.ofLp - (1 - Real.cos α) • dDot.ofLp := by
    change (arcStep x d dDot α - x).ofLp = _
    rw [arcStep_sub_self]
    rfl
  have hys_eq : y ⬝ᵥ s = Real.sin α * (y ⬝ᵥ d.ofLp) - (1 - Real.cos α) * (y ⬝ᵥ dDot.ofLp) := by
    rw [hs_eq, dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hys : 0 < y ⬝ᵥ s := by
    by_cases hydd : 0 < y ⬝ᵥ dDot.ofLp
    · have hlt := hy_small hydd
      have hmul : α * (y ⬝ᵥ dDot.ofLp) < y ⬝ᵥ d.ofLp := (lt_div_iff₀ hydd).mp hlt
      have h1 : 1 - Real.cos α ≤ (Real.sin α) ^ 2 := one_sub_cos_le_sin_sq_of_cos_nonneg hcos
      have h2 : (Real.sin α) ^ 2 ≤ α * Real.sin α := by
        have hle := Real.sin_le hα.le
        nlinarith [hsin.le]
      have h3 : (1 - Real.cos α) * (y ⬝ᵥ dDot.ofLp) ≤ Real.sin α * (α * (y ⬝ᵥ dDot.ofLp)) := by
        have h13 : 1 - Real.cos α ≤ Real.sin α * α := (h1.trans h2).trans_eq (mul_comm _ _)
        exact (mul_le_mul_of_nonneg_right h13 hydd.le).trans_eq (mul_assoc _ _ _)
      have h4 : Real.sin α * (α * (y ⬝ᵥ dDot.ofLp)) < Real.sin α * (y ⬝ᵥ d.ofLp) :=
        mul_lt_mul_of_pos_left hmul hsin
      linarith
    · have hydd_le : y ⬝ᵥ dDot.ofLp ≤ 0 := le_of_not_gt hydd
      have hcos_nn : 0 ≤ 1 - Real.cos α := sub_nonneg.mpr (Real.cos_le_one α)
      have hterm1 : 0 < Real.sin α * (y ⬝ᵥ d.ofLp) := mul_pos hsin hyd
      have hterm2 : (1 - Real.cos α) * (y ⬝ᵥ dDot.ofLp) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcos_nn hydd_le
      linarith
  refine ⟨hys, ?_, ?_⟩
  · intro hs0
    rw [hs0, dotProduct_zero] at hys
    exact lt_irrefl 0 hys
  · intro hy0
    rw [hy0, zero_dotProduct] at hys
    exact lt_irrefl 0 hys

/-- Arc-search Wolfe step curvature positivity when `α ∈ (0, π / 2]`. -/
theorem dotProduct_y_s_pos_of_Ioc {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} {σ₁ σ₂ α : ℝ}
    (hw : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) (hσ₂ : σ₂ < 1)
    (hd : IsDescentDirection f x d) (hα : α ∈ Set.Ioc 0 (Real.pi / 2))
    (hy_small : 0 < (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp →
      α < ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ d.ofLp) /
        ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp)) :
    0 < (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ (arcStep x d dDot α - x).ofLp ∧
      (arcStep x d dDot α - x).ofLp ≠ 0 ∧
      (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ≠ 0 := by
  have hsin : 0 < Real.sin α :=
    Real.sin_pos_of_pos_of_lt_pi hα.1 (hα.2.trans_lt (half_lt_self Real.pi_pos))
  have hcos : 0 ≤ Real.cos α :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hα.1], hα.2⟩
  exact dotProduct_y_s_pos_of_wolfe hw hσ₂ hd hsin hcos hy_small

/-- Convex combination `z = γ • s + (1 - γ) • y` preserves strict positivity `0 < z ⬝ᵥ s` whenever
`γ ∈ [0, 1]`, `0 < y ⬝ᵥ s`, and `s ≠ 0`. -/
theorem dotProduct_z_s_pos_of_y_s_pos {γ : ℝ} {s y : ι → ℝ}
    (hγ : γ ∈ Set.Icc 0 1) (hys : 0 < y ⬝ᵥ s) (hs : s ≠ 0) :
    0 < secantVecZ γ s y ⬝ᵥ s ∧ s ≠ 0 ∧ secantVecZ γ s y ≠ 0 := by
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hzs : 0 < secantVecZ γ s y ⬝ᵥ s := by
    rw [secantVecZ_dotProduct_right]
    by_cases hγ0 : γ = 0
    · simpa [hγ0] using hys
    · have hγpos : 0 < γ := lt_of_le_of_ne hγ.1 (Ne.symm hγ0)
      have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
      have hterm1 : 0 < γ * (s ⬝ᵥ s) := mul_pos hγpos hss
      have hterm2 : 0 ≤ (1 - γ) * (y ⬝ᵥ s) := mul_nonneg h1γ hys.le
      linarith
  refine ⟨hzs, hs, ?_⟩
  intro hz0
  rw [hz0, zero_dotProduct] at hzs
  exact lt_irrefl 0 hzs

/-- Combined arc-search Wolfe curvature positivity for `z = secantVecZ γ s y` when `γ ∈ [0, 1]`. -/
theorem dotProduct_z_s_pos_of_wolfe {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} {σ₁ σ₂ α γ : ℝ}
    (hw : SatisfiesArcWolfe f x d dDot σ₁ σ₂ α) (hσ₂ : σ₂ < 1)
    (hd : IsDescentDirection f x d) (hsin : 0 < Real.sin α) (hcos : 0 ≤ Real.cos α)
    (hy_small : 0 < (∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp →
      α < ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ d.ofLp) /
        ((∇ f (arcStep x d dDot α) - ∇ f x).ofLp ⬝ᵥ dDot.ofLp))
    (hγ : γ ∈ Set.Icc 0 1) :
    let s := (arcStep x d dDot α - x).ofLp
    let y := (∇ f (arcStep x d dDot α) - ∇ f x).ofLp
    0 < secantVecZ γ s y ⬝ᵥ s ∧ s ≠ 0 ∧ secantVecZ γ s y ≠ 0 := by
  obtain ⟨hys, hs, _⟩ := dotProduct_y_s_pos_of_wolfe hw hσ₂ hd hsin hcos hy_small
  exact dotProduct_z_s_pos_of_y_s_pos hγ hys hs

/-- Armijo decrease along a descent direction guarantees `arcStep x d dDot α ≠ x` and nonzero step
displacement `(arcStep x d dDot α - x).ofLp ≠ 0`. -/
theorem arcStep_sub_ne_zero_of_armijo {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} {σ₁ α : ℝ}
    (hα : 0 < α) (hσ₁ : 0 < σ₁) (hd : IsDescentDirection f x d)
    (harm : f (arcStep x d dDot α) ≤ f x + σ₁ * α * ⟪∇ f x, d⟫_ℝ) :
    (arcStep x d dDot α - x).ofLp ≠ 0 := by
  have hdesc : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hd
  have hdec : f (arcStep x d dDot α) < f x := by
    have hneg : σ₁ * α * ⟪∇ f x, d⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hσ₁ hα) hdesc
    linarith
  intro hs0
  have hsub : arcStep x d dDot α - x = 0 := WithLp.ofLp_injective 2 (by simpa using hs0)
  have heq : arcStep x d dDot α = x := sub_eq_zero.mp hsub
  rw [heq] at hdec
  exact lt_irrefl (f x) hdec

end StepCurvature

/-! ### 4. Integral Taylor Formula along Arcs -/

section ArcTaylor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Vector form of the integral Taylor identity for the gradient of a $C^2$ function on an open
set containing `segment ℝ x (x + p)`. -/
theorem taylor_grad_integral {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x p : EuclideanSpace ℝ ι}
    (hseg : segment ℝ x (x + p) ⊆ Ω) :
    (∇ f (x + p)).ofLp =
      (∇ f x).ofLp + Optimization.hessianMatrixAverage f x p *ᵥ p.ofLp := by
  have h := Optimization.gradient_sub_gradient_eq_integral_hessianMatrix hΩ hf hseg
  change (∇ f (x + p)).ofLp - (∇ f x).ofLp = _ at h
  exact eq_add_of_sub_eq' h

/-- Entrywise integral Taylor identity for the gradient of a $C^2$ function on an open set
containing `segment ℝ x (x + p)`. -/
theorem taylor_grad_integral_apply {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x p : EuclideanSpace ℝ ι}
    (hseg : segment ℝ x (x + p) ⊆ Ω) (j : ι) :
    (∇ f (x + p)).ofLp j = (∇ f x).ofLp j +
      ∫ t in (0 : ℝ)..1, (Optimization.hessianMatrix f (x + t • p) *ᵥ p.ofLp) j := by
  have hvec := congr_fun (taylor_grad_integral hΩ hf hseg) j
  rw [Pi.add_apply] at hvec
  rw [hvec]
  congr 1
  have hmem : ∀ t ∈ uIcc (0 : ℝ) 1, x + t • p ∈ segment ℝ x (x + p) := by
    intro t ht
    have ht01 : t ∈ Icc (0 : ℝ) 1 := (uIcc_of_le (zero_le_one' ℝ)) ▸ ht
    have hseg_mem : x + t • ((x + p) - x) ∈ segment ℝ x (x + p) :=
      (segment_eq_image' ℝ x (x + p)).symm ▸ mem_image_of_mem _ ht01
    simpa only [add_sub_cancel_left] using hseg_mem
  have hint_entry : ∀ k : ι,
      IntervalIntegrable (fun t : ℝ ↦ Optimization.hessianMatrix f (x + t • p) j k)
        MeasureTheory.volume 0 1 := by
    intro k
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    have hf_at : ContDiffAt ℝ 2 f (x + t • p) :=
      hf.contDiffAt (hΩ.mem_nhds (hseg (hmem t ht)))
    have hcont_at : ContinuousAt (fderiv ℝ (fderiv ℝ f)) (x + t • p) :=
      (hf_at.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv (by norm_num)
    have hline : ContinuousAt (fun s : ℝ ↦ x + s • p) t :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have hcomp : ContinuousAt (fun s : ℝ ↦
        fderiv ℝ (fderiv ℝ f) (x + s • p) (EuclideanSpace.single j (1 : ℝ))
          (EuclideanSpace.single k (1 : ℝ))) t :=
      ((hcont_at.comp (f := fun s : ℝ ↦ x + s • p) hline).clm_apply
        continuousAt_const).clm_apply continuousAt_const
    refine hcomp.continuousWithinAt.congr (fun s _ ↦ ?_) ?_
    · exact (Optimization.hessianMatrix_apply f (x + s • p) j k).symm
    · exact (Optimization.hessianMatrix_apply f (x + t • p) j k).symm
  simp only [mulVec, dotProduct, Optimization.hessianMatrixAverage_apply]
  have hsum :
      (∑ k : ι, (∫ t in (0 : ℝ)..1, Optimization.hessianMatrix f (x + t • p) j k) * p.ofLp k) =
        ∑ k : ι, ∫ t in (0 : ℝ)..1, Optimization.hessianMatrix f (x + t • p) j k * p.ofLp k :=
    Finset.sum_congr rfl fun k _ ↦
      (intervalIntegral.integral_mul_const (p.ofLp k) _).symm
  rw [hsum, ← intervalIntegral.integral_finsetSum fun k _ ↦ (hint_entry k).mul_const (p.ofLp k)]

/-- Averaged Hessian Taylor identity along an arc step `arcStep x d dDot α`. -/
theorem arcStep_grad_integral {f : EuclideanSpace ℝ ι → ℝ} {Ω : Set (EuclideanSpace ℝ ι)}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω) {x d dDot : EuclideanSpace ℝ ι} {α : ℝ}
    (hseg : segment ℝ x (arcStep x d dDot α) ⊆ Ω) :
    (∇ f (arcStep x d dDot α) - ∇ f x).ofLp =
      Optimization.hessianMatrixAverage f x (arcStep x d dDot α - x) *ᵥ
        (arcStep x d dDot α - x).ofLp :=
  Optimization.gradient_sub_gradient_eq_integral_hessianMatrix_sub hΩ hf hseg

/-- Two-sided Rayleigh bounds on `segment ℝ x (arcStep x d dDot α)` are preserved by the averaged
Hessian along the arc step. -/
theorem arcStep_hessianMatrixAverage_bounds {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x d dDot : EuclideanSpace ℝ ι} {α : ℝ}
    (hseg : segment ℝ x (arcStep x d dDot α) ⊆ Ω) {m M : ℝ}
    (hbd : ∀ z ∈ segment ℝ x (arcStep x d dDot α), ∀ v : ι → ℝ,
      m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ∧
        v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v) ≤ M * (v ⬝ᵥ v))
    (v : ι → ℝ) :
    m * (v ⬝ᵥ v) ≤
        v ⬝ᵥ (Optimization.hessianMatrixAverage f x (arcStep x d dDot α - x) *ᵥ v) ∧
      v ⬝ᵥ (Optimization.hessianMatrixAverage f x (arcStep x d dDot α - x) *ᵥ v) ≤
        M * (v ⬝ᵥ v) := by
  have hseg' : segment ℝ x (x + (arcStep x d dDot α - x)) ⊆ Ω := by
    simpa only [add_sub_cancel] using hseg
  refine Optimization.hessianMatrixAverage_bounds hΩ hf hseg' (fun z hz w ↦ ?_) v
  exact hbd z (by simpa only [add_sub_cancel] using hz) w

/-- Strictly positive lower curvature `0 < m` on `segment ℝ x (arcStep x d dDot α)` implies
positive definiteness of the averaged Hessian along the arc step. -/
theorem arcStep_hessianMatrixAverage_posDef {f : EuclideanSpace ℝ ι → ℝ}
    {Ω : Set (EuclideanSpace ℝ ι)} (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ 2 f Ω)
    {x d dDot : EuclideanSpace ℝ ι} {α : ℝ}
    (hseg : segment ℝ x (arcStep x d dDot α) ⊆ Ω) {m : ℝ} (hm0 : 0 < m)
    (hm : ∀ z ∈ segment ℝ x (arcStep x d dDot α), ∀ v : ι → ℝ,
      m * (v ⬝ᵥ v) ≤ v ⬝ᵥ (Optimization.hessianMatrix f z *ᵥ v)) :
    (Optimization.hessianMatrixAverage f x (arcStep x d dDot α - x)).PosDef := by
  have hseg' : segment ℝ x (x + (arcStep x d dDot α - x)) ⊆ Ω := by
    simpa only [add_sub_cancel] using hseg
  exact Optimization.hessianMatrixAverage_posDef hΩ hf hseg' hm0 fun z hz w ↦
    hm z (by simpa only [add_sub_cancel] using hz) w

end ArcTaylor

/-! ### 5. Secant Curvature Bounds from `InGammaRange` -/

section SecantBoundsLemma

variable {ι : Type*} [Fintype ι]

private lemma secantVecZ_upper_residual_eq (M : ℝ) (s y : ι → ℝ) (γ : ℝ) :
    secantVecZ γ s y ⬝ᵥ secantVecZ γ s y - M * (secantVecZ γ s y ⬝ᵥ s) =
      γ ^ 2 * ((s - y) ⬝ᵥ (s - y)) - γ * ((s - y) ⬝ᵥ (M • s - 2 • y)) +
        y ⬝ᵥ (y - M • s) := by
  simp only [secantVecZ_def, two_smul, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm s y]
  ring

private lemma secantVecZ_upper_residual_factor {M : ℝ} (hM : 1 ≤ M) {s y : ι → ℝ}
    (hne : s ≠ y) (γ : ℝ) :
    secantVecZ γ s y ⬝ᵥ secantVecZ γ s y - M * (secantVecZ γ s y ⬝ᵥ s) =
      ((s - y) ⬝ᵥ (s - y)) *
        ((γ - gammaQuadRootMinus M s y) * (γ - gammaQuadRootPlus M s y)) := by
  have ha_pos : 0 < (s - y) ⬝ᵥ (s - y) :=
    dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hD_nn : 0 ≤ gammaQuadDiscStable M s y := gammaQuadDiscStable_nonneg hM s y
  have hsq : Real.sqrt (gammaQuadDiscStable M s y) ^ 2 =
      ((s - y) ⬝ᵥ (M • s - 2 • y)) ^ 2 -
        4 * ((s - y) ⬝ᵥ (s - y)) * (y ⬝ᵥ (y - M • s)) := by
    rw [Real.sq_sqrt hD_nn, ← gammaQuadDisc_eq_stable, gammaQuadDisc_def]
  rw [secantVecZ_upper_residual_eq, gammaQuadRootMinus_of_ne hne, gammaQuadRootPlus_of_ne hne]
  have ha_ne : (s - y) ⬝ᵥ (s - y) ≠ 0 := ha_pos.ne'
  field_simp [ha_ne]
  linear_combination hsq

private lemma gammaQuadRootMinus_le_one_le_gammaQuadRootPlus {M : ℝ} (hM : 1 ≤ M)
    {s y : ι → ℝ} (hne : s ≠ y) :
    gammaQuadRootMinus M s y ≤ 1 ∧ 1 ≤ gammaQuadRootPlus M s y := by
  have ha_pos : 0 < (s - y) ⬝ᵥ (s - y) :=
    dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hr_le : gammaQuadRootMinus M s y ≤ gammaQuadRootPlus M s y := by
    rw [gammaQuadRootMinus_of_ne hne, gammaQuadRootPlus_of_ne hne]
    exact div_le_div_of_nonneg_right
      (by linarith [Real.sqrt_nonneg (gammaQuadDiscStable M s y)]) (by positivity)
  have hfac := secantVecZ_upper_residual_factor hM hne 1
  rw [secantVecZ_one] at hfac
  have h1_le : s ⬝ᵥ s - M * (s ⬝ᵥ s) ≤ 0 := by
    nlinarith [dotProduct_self_nonneg s]
  have hprod : (1 - gammaQuadRootMinus M s y) * (1 - gammaQuadRootPlus M s y) ≤ 0 :=
    nonpos_of_mul_nonpos_right (hfac ▸ h1_le) ha_pos
  refine ⟨?_, ?_⟩
  · by_contra hgt
    push Not at hgt
    have hgt2 : 1 < gammaQuadRootPlus M s y := hgt.trans_le hr_le
    nlinarith
  · by_contra hlt
    push Not at hlt
    have hlt1 : gammaQuadRootMinus M s y < 1 := hr_le.trans_lt hlt
    nlinarith

/-- Lower curvature sufficient condition matching the lower-threshold branch of `InGammaRange`. -/
theorem curvatureLowerCondition_of_gamma_lower {m : ℝ} (hm1 : m < 1) {s y : ι → ℝ} {γ : ℝ}
    (hγ : if y ⬝ᵥ s < s ⬝ᵥ s then max 0 (gammaCheck m s y) ≤ γ ∧ γ ≤ 1
      else 0 ≤ γ ∧ γ ≤ 1) :
    CurvatureLowerCondition m s (secantVecZ γ s y) := by
  rw [curvatureLowerCondition_iff, secantVecZ_dotProduct_right]
  split_ifs at hγ with hlt
  · have hgc : gammaCheck m s y ≤ γ := (le_max_right 0 _).trans hγ.1
    have hden : 0 < s ⬝ᵥ s - y ⬝ᵥ s := sub_pos.mpr hlt
    rw [gammaCheck_of_ne hden.ne', div_le_iff₀ hden] at hgc
    linarith
  · have hle : s ⬝ᵥ s ≤ y ⬝ᵥ s := not_lt.mp hlt
    have hss : 0 ≤ s ⬝ᵥ s := dotProduct_self_nonneg s
    have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ.2
    have hconv : s ⬝ᵥ s ≤ γ * (s ⬝ᵥ s) + (1 - γ) * (y ⬝ᵥ s) := by
      nlinarith
    have hm_le : m * (s ⬝ᵥ s) ≤ s ⬝ᵥ s := by nlinarith
    exact hm_le.trans hconv

/-- Whenever `m < 1` and `InGammaRange m M s y γ`, the lower curvature bound
`m * (s ⬝ᵥ s) ≤ z ⬝ᵥ s` holds for `z = secantVecZ γ s y`. -/
theorem curvatureLowerCondition_of_inGammaRange {m M : ℝ} (hm1 : m < 1) {s y : ι → ℝ} {γ : ℝ}
    (hγ : InGammaRange m M s y γ) :
    CurvatureLowerCondition m s (secantVecZ γ s y) := by
  rw [inGammaRange_iff] at hγ
  refine curvatureLowerCondition_of_gamma_lower hm1 ?_
  split_ifs with hlt
  · have hbr := hγ.1 hlt
    exact ⟨(le_max_left _ _).trans hbr.1, hbr.2⟩
  · have hbr := hγ.2 (not_lt.mp hlt)
    exact ⟨(le_max_left _ _).trans hbr.1, hbr.2⟩

/-- Whenever `1 < M` and `InGammaRange m M s y γ`, the upper curvature bound
`z ⬝ᵥ z ≤ M * (z ⬝ᵥ s)` holds for `z = secantVecZ γ s y`. -/
theorem curvatureUpperCondition_of_inGammaRange {m M : ℝ} (h1M : 1 < M) {s y : ι → ℝ} {γ : ℝ}
    (hγ : InGammaRange m M s y γ) :
    CurvatureUpperCondition M s (secantVecZ γ s y) := by
  rw [curvatureUpperCondition_iff]
  by_cases heq : s = y
  · have hz : secantVecZ γ s y = s := by
      ext i
      simp [secantVecZ_apply, heq]
      ring
    rw [hz]
    nlinarith [dotProduct_self_nonneg s]
  · have hr1_le : gammaQuadRootMinus M s y ≤ γ := by
      rw [inGammaRange_iff] at hγ
      rcases lt_or_ge (y ⬝ᵥ s) (s ⬝ᵥ s) with hlt | hle
      · exact (le_max_right _ _).trans (hγ.1 hlt).1
      · exact (le_max_right _ _).trans (hγ.2 hle).1
    have hγ1 : γ ≤ 1 := hγ.mem_Icc.2
    have h1_r2 : 1 ≤ gammaQuadRootPlus M s y :=
      (gammaQuadRootMinus_le_one_le_gammaQuadRootPlus h1M.le heq).2
    have ha_nn : 0 ≤ (s - y) ⬝ᵥ (s - y) := dotProduct_self_nonneg (s - y)
    have hfac := secantVecZ_upper_residual_factor h1M.le heq γ
    have hres : secantVecZ γ s y ⬝ᵥ secantVecZ γ s y - M * (secantVecZ γ s y ⬝ᵥ s) ≤ 0 := by
      rw [hfac]
      exact mul_nonpos_of_nonneg_of_nonpos ha_nn
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr1_le)
          (sub_nonpos.mpr (hγ1.trans h1_r2)))
    linarith

/-- Whenever `m < 1`, `1 < M`, and `InGammaRange m M s y γ`, the convex combination
`z = secantVecZ γ s y` satisfies both secant curvature bounds `SatisfiesSecantBounds m M s z`. -/
theorem satisfiesSecantBounds_of_inGammaRange {m M : ℝ} (hm1 : m < 1) (h1M : 1 < M)
    {s y : ι → ℝ} {γ : ℝ} (hγ : InGammaRange m M s y γ) :
    SatisfiesSecantBounds m M s (secantVecZ γ s y) :=
  (satisfiesSecantBounds_iff m M s (secantVecZ γ s y)).mpr
    ⟨(curvatureLowerCondition_iff _ _ _).mp (curvatureLowerCondition_of_inGammaRange hm1 hγ),
     (curvatureUpperCondition_iff _ _ _).mp (curvatureUpperCondition_of_inGammaRange h1M hγ)⟩

/-- When `(s, y)` already satisfies `SatisfiesSecantBounds m M s y` with `1 < M`, the admissible
range `InGammaRange m M s y γ` reduces to `γ ∈ [0, 1]`. -/
theorem inGammaRange_iff_Icc_of_satisfiesSecantBounds {m M : ℝ} (h1M : 1 < M)
    {s y : ι → ℝ} (hsb : SatisfiesSecantBounds m M s y) {γ : ℝ} :
    InGammaRange m M s y γ ↔ γ ∈ Set.Icc 0 1 := by
  refine ⟨fun h ↦ h.mem_Icc, fun hγ ↦ ?_⟩
  obtain ⟨hlow, hup⟩ := (satisfiesSecantBounds_iff m M s y).mp hsb
  have hr1_le0 : gammaQuadRootMinus M s y ≤ 0 := by
    by_cases heq : s = y
    · rw [heq, gammaQuadRootMinus_self]
    · have ha_pos : 0 < (s - y) ⬝ᵥ (s - y) :=
        dotProduct_self_pos_of_ne_zero (sub_ne_zero.mpr heq)
      have hfac := secantVecZ_upper_residual_factor h1M.le heq 0
      rw [secantVecZ_zero] at hfac
      have h0_le : y ⬝ᵥ y - M * (y ⬝ᵥ s) ≤ 0 := sub_nonpos.mpr hup
      have h1_r2 : 1 ≤ gammaQuadRootPlus M s y :=
        (gammaQuadRootMinus_le_one_le_gammaQuadRootPlus h1M.le heq).2
      have hprod : (0 - gammaQuadRootMinus M s y) * (0 - gammaQuadRootPlus M s y) ≤ 0 :=
        nonpos_of_mul_nonpos_right (hfac ▸ h0_le) ha_pos
      nlinarith
  rw [inGammaRange_iff]
  refine ⟨fun hlt ↦ ⟨?_, hγ.2⟩, fun _ ↦ ⟨max_le hγ.1 (hr1_le0.trans hγ.1), hγ.2⟩⟩
  have hden : 0 < s ⬝ᵥ s - y ⬝ᵥ s := sub_pos.mpr hlt
  have hgc_le0 : gammaCheck m s y ≤ 0 := by
    rw [gammaCheck_of_ne hden.ne']
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlow) hden.le
  exact max_le (max_le hγ.1 (hgc_le0.trans hγ.1)) (hr1_le0.trans hγ.1)

/-- Unconditional strict curvature positivity `0 < secantVecZ γ s y ⬝ᵥ s` from `0 < m < 1`,
`s ≠ 0`, and `InGammaRange m M s y γ`. -/
theorem dotProduct_z_s_pos_of_inGammaRange {m M : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {s y : ι → ℝ} (hs : s ≠ 0) {γ : ℝ} (hγ : InGammaRange m M s y γ) :
    0 < secantVecZ γ s y ⬝ᵥ s ∧ s ≠ 0 ∧ secantVecZ γ s y ≠ 0 := by
  have hlow := (curvatureLowerCondition_iff m s (secantVecZ γ s y)).mp
    (curvatureLowerCondition_of_inGammaRange hm1 hγ)
  have hss : 0 < s ⬝ᵥ s := dotProduct_self_pos_of_ne_zero hs
  have hzs : 0 < secantVecZ γ s y ⬝ᵥ s := (mul_pos hm0 hss).trans_le hlow
  refine ⟨hzs, hs, ?_⟩
  intro hz0
  rw [hz0, zero_dotProduct] at hzs
  exact lt_irrefl 0 hzs

end SecantBoundsLemma

/-! ### 6. Hereditary Positive Definiteness and Descent Directions -/

section MatrixAndDescent

/-- A search direction `-B *ᵥ ∇ f x` formed from a positive definite matrix `B` at a point with
`∇ f x ≠ 0` is a descent direction. -/
theorem isDescentDirection_of_posDef {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} {B : Matrix ι ι ℝ}
    (hB : B.PosDef) (hg : ∇ f x ≠ 0) :
    IsDescentDirection f x (WithLp.toLp 2 (-(B *ᵥ (∇ f x).ofLp))) := by
  rw [isDescentDirection_iff, inner_eq_dotProduct]
  have hg_ne : (∇ f x).ofLp ≠ 0 := ofLp_ne_zero_of_ne_zero hg
  have hquad : 0 < (∇ f x).ofLp ⬝ᵥ (B *ᵥ (∇ f x).ofLp) := by
    simpa only [star_trivial] using hB.dotProduct_mulVec_pos hg_ne
  change (∇ f x).ofLp ⬝ᵥ (-(B *ᵥ (∇ f x).ofLp)) < 0
  rw [dotProduct_neg]
  linarith

/-- Hereditary positive definiteness of the inverse BFGS update using `secantVecZ γ s y` for
`0 < m < 1`, `s ≠ 0`, and `InGammaRange m M s y γ`. -/
theorem posDef_bfgsInvUpdate_of_inGammaRange {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m M : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {B : Matrix ι ι ℝ} (hB : B.PosDef)
    {s y : ι → ℝ} (hs : s ≠ 0) {γ : ℝ} (hγ : InGammaRange m M s y γ) :
    (Optimization.bfgsInvUpdate B s (secantVecZ γ s y)).PosDef :=
  Optimization.posDef_bfgsInvUpdate hB
    (dotProduct_z_s_pos_of_inGammaRange hm0 hm1 hs hγ).1

section RunProperties

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ}

private lemma isDescent_and_step_ne_zero_of_posDef_Einv (r : IsArcBFGSRun f) (k : ℕ)
    (hEinv : (r.Einv k).PosDef) :
    IsDescentDirection f (r.x k) (r.d k) ∧ (r.x (k + 1) - r.x k).ofLp ≠ 0 := by
  have hd : IsDescentDirection f (r.x k) (r.d k) := by
    rw [r.d_eq k]
    exact isDescentDirection_of_posDef hEinv (r.grad_ne_zero k)
  have hw := (satisfiesArcWolfe_iff f (r.x k) (r.d k) (r.dDot k) r.σ₁ r.σ₂ (r.α k)).mp
    (r.wolfe k)
  have harm : f (arcStep (r.x k) (r.d k) (r.dDot k) (r.α k)) ≤
      f (r.x k) + r.σ₁ * r.α k * ⟪∇ f (r.x k), r.d k⟫_ℝ := hw.2.1
  have hs : (r.x (k + 1) - r.x k).ofLp ≠ 0 := by
    rw [r.x_succ k]
    exact arcStep_sub_ne_zero_of_armijo hw.1 r.hσ.1 hd harm
  exact ⟨hd, hs⟩

/-- Every inverse Hessian approximation `(E^k)⁻¹` generated by `IsArcBFGSRun` is positive
definite. -/
theorem IsArcBFGSRun.posDef_Einv (r : IsArcBFGSRun f) (k : ℕ) : (r.Einv k).PosDef := by
  induction k with
  | zero =>
      rw [r.Einv_zero]
      exact Matrix.PosDef.one
  | succ k ih =>
      have hs := (isDescent_and_step_ne_zero_of_posDef_Einv r k ih).2
      rw [r.Einv_succ k]
      exact posDef_bfgsInvUpdate_of_inGammaRange r.hm r.hm1 ih hs (r.gamma_in_range k)

/-- Every primal Hessian approximation `E^k = ((E^k)⁻¹)⁻¹` along `IsArcBFGSRun` is positive
definite. -/
theorem IsArcBFGSRun.posDef_E (r : IsArcBFGSRun f) (k : ℕ) : (r.Einv k)⁻¹.PosDef :=
  (r.posDef_Einv k).inv

/-- Every search direction `d^k` of `IsArcBFGSRun` is a descent direction. -/
theorem IsArcBFGSRun.isDescentDirection (r : IsArcBFGSRun f) (k : ℕ) :
    IsDescentDirection f (r.x k) (r.d k) :=
  (isDescent_and_step_ne_zero_of_posDef_Einv r k (r.posDef_Einv k)).1

/-- Every search direction `d^k` of `IsArcBFGSRun` is nonzero. -/
theorem IsArcBFGSRun.d_ne_zero (r : IsArcBFGSRun f) (k : ℕ) : r.d k ≠ 0 :=
  (r.isDescentDirection k).ne_zero

/-- Consecutive iterates of `IsArcBFGSRun` are distinct: `x (k + 1) ≠ x k`. -/
theorem IsArcBFGSRun.x_succ_ne (r : IsArcBFGSRun f) (k : ℕ) : r.x (k + 1) ≠ r.x k := by
  have hs := (isDescent_and_step_ne_zero_of_posDef_Einv r k (r.posDef_Einv k)).2
  intro heq
  apply hs
  rw [heq, sub_self]
  rfl

/-- Every modified secant pair `(s^k, z^k)` of `IsArcBFGSRun` satisfies both curvature bounds
`SatisfiesSecantBounds r.m r.M`. -/
theorem IsArcBFGSRun.step_secantBounds (r : IsArcBFGSRun f) (k : ℕ) :
    SatisfiesSecantBounds r.m r.M (r.x (k + 1) - r.x k).ofLp
      (secantVecZ (r.γ k) (r.x (k + 1) - r.x k).ofLp (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp) :=
  satisfiesSecantBounds_of_inGammaRange r.hm1 r.h1M (r.gamma_in_range k)

/-- Every step of `IsArcBFGSRun` satisfies strict secant curvature positivity `0 < z^k ⬝ᵥ s^k`. -/
theorem IsArcBFGSRun.step_dot_z_pos (r : IsArcBFGSRun f) (k : ℕ) :
    0 < secantVecZ (r.γ k) (r.x (k + 1) - r.x k).ofLp
      (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp ⬝ᵥ (r.x (k + 1) - r.x k).ofLp :=
  (dotProduct_z_s_pos_of_inGammaRange r.hm r.hm1
    (ofLp_ne_zero_of_ne_zero (sub_ne_zero.mpr (r.x_succ_ne k))) (r.gamma_in_range k)).1

/-- Primal BFGS duality identity along `IsArcBFGSRun`: `(E^{k+1})⁻¹` inverts to the primal
BFGS update of `(E^k)⁻¹` with `(s^k, z^k)`. -/
theorem IsArcBFGSRun.inv_Einv_succ (r : IsArcBFGSRun f) (k : ℕ) :
    (r.Einv (k + 1))⁻¹ =
      Optimization.bfgsUpdate (r.Einv k)⁻¹ (r.x (k + 1) - r.x k).ofLp
        (secantVecZ (r.γ k) (r.x (k + 1) - r.x k).ofLp
          (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp) := by
  set s := (r.x (k + 1) - r.x k).ofLp
  set y := (∇ f (r.x (k + 1)) - ∇ f (r.x k)).ofLp
  set z := secantVecZ (r.γ k) s y
  have hs : s ≠ 0 := ofLp_ne_zero_of_ne_zero (sub_ne_zero.mpr (r.x_succ_ne k))
  have hzs : 0 < z ⬝ᵥ s := r.step_dot_z_pos k
  have hE : (r.Einv k)⁻¹.PosDef := r.posDef_E k
  have hinv_eq : (Optimization.bfgsUpdate (r.Einv k)⁻¹ s z)⁻¹ = r.Einv (k + 1) := by
    rw [Optimization.inv_bfgsUpdate hE hs hzs]
    have hdet : IsUnit (r.Einv k).det := isUnit_iff_ne_zero.mpr (r.posDef_Einv k).det_pos.ne'
    rw [Matrix.nonsing_inv_nonsing_inv (r.Einv k) hdet, ← r.Einv_succ k]
  have hupd_pos : (Optimization.bfgsUpdate (r.Einv k)⁻¹ s z).PosDef :=
    Optimization.posDef_bfgsUpdate hE hs hzs
  have hupd_det : IsUnit (Optimization.bfgsUpdate (r.Einv k)⁻¹ s z).det :=
    isUnit_iff_ne_zero.mpr hupd_pos.det_pos.ne'
  rw [← hinv_eq, Matrix.nonsing_inv_nonsing_inv _ hupd_det]

end RunProperties

end MatrixAndDescent

/-! ### 7. Existence of Arc-Search Wolfe Steps -/

section ArcWolfeExistence

private lemma hasDerivAt_trig_arc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x d dDot : E) :
    HasDerivAt (fun α : ℝ ↦ x + Real.sin α • d - (1 - Real.cos α) • dDot) d 0 := by
  have hsin := (Real.hasDerivAt_sin 0).smul_const d
  have hcos := ((hasDerivAt_const 0 (1 : ℝ)).sub (Real.hasDerivAt_cos 0)).smul_const dDot
  exact (((hasDerivAt_const 0 x).add hsin).sub hcos).congr_deriv (by simp)

private lemma fderiv_apply_eq_inner_grad {ι : Type*} [Fintype ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    fderiv ℝ f x d = ⟪∇ f x, d⟫_ℝ := by
  change fderiv ℝ f x d = InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) (∇ f x) d
  simp [gradient]

private lemma eventually_Ioo_of_nhdsGT {P : ℝ → Prop} (h : ∀ᶠ α in 𝓝[>] (0 : ℝ), P α) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀, P α := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨r, hr, fun α hα ↦ hball ⟨?_, hα.1⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hα.1]
  exact hα.2

/-- Existence of small step sizes satisfying the Armijo sufficient decrease condition along an arc
step when `d` is a descent direction and `f` is differentiable at `x`. -/
theorem exists_armijo_arcStep {ι : Type*} [Fintype ι] {f : EuclideanSpace ℝ ι → ℝ}
    {x d dDot : EuclideanSpace ℝ ι} (hf : DifferentiableAt ℝ f x)
    {σ₁ : ℝ} (hσ₁1 : σ₁ < 1) (hd : IsDescentDirection f x d) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      f (arcStep x d dDot α) ≤ f x + σ₁ * α * ⟪∇ f x, d⟫_ℝ := by
  have harc : HasDerivAt (arcStep x d dDot) d 0 := by
    rw [show arcStep x d dDot = fun α ↦ x + Real.sin α • d - (1 - Real.cos α) • dDot from
      funext (arcStep_def x d dDot)]
    exact hasDerivAt_trig_arc x d dDot
  have hF : HasDerivAt (fun α ↦ f (arcStep x d dDot α)) ⟪∇ f x, d⟫_ℝ 0 := by
    have hfd : HasFDerivAt f (fderiv ℝ f (arcStep x d dDot 0)) (arcStep x d dDot 0) := by
      rw [arcStep_zero]
      exact hf.hasFDerivAt
    have hcomp : HasDerivAt (fun α ↦ f (arcStep x d dDot α))
        (fderiv ℝ f (arcStep x d dDot 0) d) 0 :=
      hfd.comp_hasDerivAt 0 harc
    exact hcomp.congr_deriv (by rw [arcStep_zero, fderiv_apply_eq_inner_grad])
  have htend : Tendsto (fun α : ℝ ↦ α⁻¹ * (f (arcStep x d dDot α) - f x))
      (𝓝[>] 0) (𝓝 ⟪∇ f x, d⟫_ℝ) := by
    simpa only [slope, zero_add, arcStep_zero, vsub_eq_sub, smul_eq_mul] using
      hF.tendsto_slope_zero_right
  have hdesc : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hd
  have hlt_rhs : ⟪∇ f x, d⟫_ℝ < σ₁ * ⟪∇ f x, d⟫_ℝ := by nlinarith
  obtain ⟨α₀, hα₀, hmem⟩ := eventually_Ioo_of_nhdsGT (htend.eventually (Iio_mem_nhds hlt_rhs))
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hslope : (f (arcStep x d dDot α) - f x) / α < σ₁ * ⟪∇ f x, d⟫_ℝ := by
    simpa only [inv_mul_eq_div] using hmem α hα
  have hmul := (div_lt_iff₀ hα.1).mp hslope
  linarith

/-- Failure of fixed-parameter arc-search Wolfe near `α = 0`: whenever `f` is $C^1$ at `x`,
`σ₂ < 1`, and `d` is a descent direction, no punctured interval `(0, α₀)` satisfies
`SatisfiesArcWolfe f x d dDot σ₁ σ₂ α`, since `⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ` approaches
`⟪∇ f x, d⟫_ℝ < σ₂ * ⟪∇ f x, d⟫_ℝ` as `α → 0`. -/
theorem not_forall_Ioo_satisfiesArcWolfe {ι : Type*} [Fintype ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x d dDot : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 1 f x)
    (σ₁ : ℝ) {σ₂ : ℝ} (hσ₂1 : σ₂ < 1) (hd : IsDescentDirection f x d)
    {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ∃ α ∈ Set.Ioo 0 α₀, ¬ SatisfiesArcWolfe f x d dDot σ₁ σ₂ α := by
  have harc : HasDerivAt (arcStep x d dDot) d 0 := by
    rw [show arcStep x d dDot = fun α ↦ x + Real.sin α • d - (1 - Real.cos α) • dDot from
      funext (arcStep_def x d dDot)]
    exact hasDerivAt_trig_arc x d dDot
  have hcont_fd : ContinuousAt (fderiv ℝ f) (arcStep x d dDot 0) := by
    rw [arcStep_zero]
    exact hf.continuousAt_fderiv (by norm_num)
  have hcont_arc : ContinuousAt (arcStep x d dDot) 0 := harc.continuousAt
  have hcont_G : ContinuousAt (fun α ↦ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ) 0 := by
    have hfun : (fun α ↦ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ) =
        fun α ↦ fderiv ℝ f (arcStep x d dDot α) d := by
      ext α
      rw [real_inner_comm, fderiv_apply_eq_inner_grad]
    rw [hfun]
    exact (hcont_fd.comp (f := arcStep x d dDot) hcont_arc).clm_apply continuousAt_const
  have hdesc : ⟪∇ f x, d⟫_ℝ < 0 := (isDescentDirection_iff f x d).mp hd
  have hG0 : ⟪d, ∇ f (arcStep x d dDot 0)⟫_ℝ < σ₂ * ⟪∇ f x, d⟫_ℝ := by
    rw [arcStep_zero, real_inner_comm (∇ f x) d]
    simpa only [one_mul] using mul_lt_mul_of_neg_right hσ₂1 hdesc
  have hev_fail : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ < σ₂ * ⟪∇ f x, d⟫_ℝ :=
    (hcont_G.tendsto.mono_left nhdsWithin_le_nhds).eventually (Iio_mem_nhds hG0)
  obtain ⟨α₁, hα₁, hfail⟩ := eventually_Ioo_of_nhdsGT hev_fail
  refine ⟨min α₀ α₁ / 2, ⟨half_pos (lt_min hα₀ hα₁),
    (half_lt_self (lt_min hα₀ hα₁)).trans_le (min_le_left _ _)⟩, fun hw ↦ ?_⟩
  have hcurv := ((satisfiesArcWolfe_iff f x d dDot σ₁ σ₂ (min α₀ α₁ / 2)).mp hw).2.2
  have hlt := hfail (min α₀ α₁ / 2) ⟨half_pos (lt_min hα₀ hα₁),
    (half_lt_self (lt_min hα₀ hα₁)).trans_le (min_le_right _ _)⟩
  exact not_le_of_gt hlt hcurv

/-- Step-dependent arc-search Wolfe existence: for a $C^2$ function at `x`, `σ₁ < 1`, descent
direction `d`, and positive directional Hessian curvature `0 < dᵀ H(x) d`, there exist `p₃ > 0`
and `α₀ > 0` such that every `α ∈ (0, α₀)` satisfies `σ₁ < 1 - α * p₃ < 1` and
`SatisfiesArcWolfe f x d dDot σ₁ (1 - α * p₃) α`. -/
theorem exists_arcWolfe_step_dependent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x d dDot : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) {σ₁ : ℝ} (hσ₁1 : σ₁ < 1)
    (hd : IsDescentDirection f x d)
    (hcurv : 0 < d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp)) :
    ∃ p₃ > 0, ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      σ₁ < 1 - α * p₃ ∧ 1 - α * p₃ < 1 ∧ SatisfiesArcWolfe f x d dDot σ₁ (1 - α * p₃) α := by
  have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  obtain ⟨α₁, hα₁, harm⟩ := exists_armijo_arcStep hdiff hσ₁1 hd
  set κ : ℝ := d.ofLp ⬝ᵥ (Optimization.hessianMatrix f x *ᵥ d.ofLp)
  set g₀ : ℝ := ⟪∇ f x, d⟫_ℝ
  have hg₀ : g₀ < 0 := (isDescentDirection_iff f x d).mp hd
  have harc : HasDerivAt (arcStep x d dDot) d 0 := by
    rw [show arcStep x d dDot = fun α ↦ x + Real.sin α • d - (1 - Real.cos α) • dDot from
      funext (arcStep_def x d dDot)]
    exact hasDerivAt_trig_arc x d dDot
  have hG : HasDerivAt (fun α ↦ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ) κ 0 := by
    have hfun : (fun α ↦ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ) =
        fun α ↦ fderiv ℝ f (arcStep x d dDot α) d := by
      ext α
      rw [real_inner_comm, fderiv_apply_eq_inner_grad]
    rw [hfun]
    have hfd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (arcStep x d dDot 0))
        (arcStep x d dDot 0) := by
      rw [arcStep_zero]
      exact ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (hfd2.comp_hasDerivAt 0 harc).clm_apply (hasDerivAt_const 0 d)
    have hκ : fderiv ℝ (fderiv ℝ f) (arcStep x d dDot 0) d d +
        fderiv ℝ f (arcStep x d dDot 0) 0 = κ := by
      rw [arcStep_zero, map_zero, add_zero, Optimization.fderiv_fderiv_eq_dotProduct_mulVec]
    exact hcomp.congr_deriv hκ
  have htend : Tendsto (fun α : ℝ ↦ (⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ - g₀) / α)
      (𝓝[>] 0) (𝓝 κ) := by
    have h0 : ⟪d, ∇ f (arcStep x d dDot 0)⟫_ℝ = g₀ := by
      rw [arcStep_zero, real_inner_comm]
    simpa only [slope, zero_add, h0, vsub_eq_sub, smul_eq_mul, inv_mul_eq_div] using
      hG.tendsto_slope_zero_right
  obtain ⟨α₂, hα₂, hslope⟩ := eventually_Ioo_of_nhdsGT
    (htend.eventually (Ioi_mem_nhds (half_lt_self hcurv)))
  set p₃ : ℝ := (κ / 2) / (-g₀)
  have hp₃ : 0 < p₃ := div_pos (half_pos hcurv) (neg_pos.mpr hg₀)
  have hα₃ : 0 < (1 - σ₁) / p₃ := div_pos (sub_pos.mpr hσ₁1) hp₃
  refine ⟨p₃, hp₃, min α₁ (min α₂ ((1 - σ₁) / p₃)), lt_min hα₁ (lt_min hα₂ hα₃), fun α hα ↦ ?_⟩
  have hα_1 : α ∈ Set.Ioo 0 α₁ := ⟨hα.1, hα.2.trans_le (min_le_left _ _)⟩
  have hα_2 : α ∈ Set.Ioo 0 α₂ :=
    ⟨hα.1, hα.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hα_3 : α < (1 - σ₁) / p₃ :=
    hα.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hσ_lo : σ₁ < 1 - α * p₃ := by
    have hmul := (lt_div_iff₀ hp₃).mp hα_3
    linarith
  have hσ_hi : 1 - α * p₃ < 1 := by
    linarith [mul_pos hα.1 hp₃]
  have hcurv_cond : (1 - α * p₃) * g₀ ≤ ⟪d, ∇ f (arcStep x d dDot α)⟫_ℝ := by
    have hmul := (lt_div_iff₀ hα.1).mp (hslope α hα_2)
    have hp₃_eq : -p₃ * g₀ = κ / 2 := by
      dsimp only [p₃]
      field_simp [hg₀.ne]
    nlinarith
  refine ⟨hσ_lo, hσ_hi, ?_⟩
  rw [satisfiesArcWolfe_iff]
  exact ⟨hα.1, harm α hα_1, hcurv_cond⟩

end ArcWolfeExistence

end Papers.arxiv_2606_01506
