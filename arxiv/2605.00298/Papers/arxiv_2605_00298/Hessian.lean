module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Budhraja, Aditya Gangrade, Alex
   Olshevsky, Venkatesh Saligrama, "Data Deletion Can Help in Adaptive RL", arXiv:2605.00298
   (v1), https://arxiv.org/abs/2605.00298v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Euclidean Hessian Operator and Strongly Convex Minimizers (`arXiv:2605.00298v1`)

Euclidean gradient and Hessian calculus, Hessian strong convexity, operator-norm bounds on the
inverse Hessian, and existence/uniqueness/optimality of global minimizers on
`EuclideanSpace ℝ (Fin d)` supporting Section VI and Appendix A of Budhraja, Gangrade, Olshevsky,
and Saligrama, *Data Deletion Can Help in Adaptive RL* (`arXiv:2605.00298v1`), formalized under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_00298.hessianOp`: Euclidean Hessian operator `∇²f(w)` defined as the Fréchet
  derivative of `gradient f` on `EuclideanSpace ℝ (Fin d)`, alongside `C²` gradient linearity
  lemmas `gradient_add_of_contDiff_two`, `gradient_sub_of_contDiff_two`,
  `gradient_const_mul_of_contDiff_two`, and `gradient_finset_sum_of_contDiff_two`.
* `Papers.arxiv_2605_00298.IsStronglyConvexHessian`: Hessian strong-convexity condition
  `∇²F(w) ⪰ α I_d` for all `w`.
* `Papers.arxiv_2605_00298.hessianInv`: pointwise inverse operator `(∇²F(w))⁻¹` when
  `hessianOp F w` is bijective.
* `Papers.arxiv_2605_00298.globalMinimizer`: unique global minimizer `arg min_w F(w)` of a
  strongly convex `C²` objective.

## Source correspondence

* Section VI & Appendix A (`root.tex:645-706, 1092-1228`): Hessian strong convexity
  (`as:strong convexity`), inverse Hessian bound `‖H_{i,t}⁻¹‖_op ≤ 1 / α`, and unique global
  minimizer optimality `∇F(ŵ) = 0`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_00298

open MeasureTheory
open scoped RealInnerProductSpace

/-- The Euclidean Hessian operator `∇²f(w)` on `ℝ^d`, realized as the Fréchet derivative of
`gradient f` at `w`. -/
noncomputable def hessianOp {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  fderiv ℝ (gradient f) w

theorem hessianOp_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianOp f = fun w ↦ fderiv ℝ (gradient f) w := by rfl

theorem hessianOp_apply_eq_fderiv {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp f w = fderiv ℝ (gradient f) w := by rfl

@[simp]
theorem hessianOp_const {d : ℕ} (c : ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun _ ↦ c) w = 0 := by
  simp [hessianOp_apply_eq_fderiv]

/-- If `f` is `C²` on `ℝ^d`, then `gradient f` is differentiable on `ℝ^d`. -/
theorem differentiable_gradient_of_contDiff_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  change Differentiable ℝ (iso ∘ fderiv ℝ f)
  exact (iso.contDiff.comp h1).differentiable (by simp)

/-- If `f` is `C²` on `ℝ^d`, then `gradient f` is `C¹` on `ℝ^d`. -/
theorem contDiff_one_gradient_of_contDiff_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (gradient f) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ (2 : WithTop ℕ∞))
  let iso := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
  change ContDiff ℝ 1 (iso ∘ fderiv ℝ f)
  exact iso.contDiff.comp h1

/-- If `f` is `C²` on `ℝ^d`, then `hessianOp f` is continuous. -/
theorem continuous_hessianOp_of_contDiff_two {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianOp f) :=
  (contDiff_one_gradient_of_contDiff_two hf).continuous_fderiv (by simp)

/-- Gradient additivity for `C²` functions on `ℝ^d`. -/
theorem gradient_add_of_contDiff_two {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ f u + g u) w = gradient f w + gradient g w := by
  change gradient (f + g) w = gradient f w + gradient g w
  simp [gradient, fderiv_add (hf.differentiable (by norm_num)).differentiableAt
    (hg.differentiable (by norm_num)).differentiableAt]

/-- Gradient subtraction rule for `C²` functions on `ℝ^d`. -/
theorem gradient_sub_of_contDiff_two {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ f u - g u) w = gradient f w - gradient g w := by
  change gradient (f - g) w = gradient f w - gradient g w
  simp [gradient, fderiv_sub (hf.differentiable (by norm_num)).differentiableAt
    (hg.differentiable (by norm_num)).differentiableAt]

/-- Gradient scalar multiplication rule for `C²` functions on `ℝ^d`. -/
theorem gradient_const_mul_of_contDiff_two {d : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ c * f u) w = c • gradient f w := by
  simp [gradient, fderiv_const_mul (hf.differentiable (by norm_num)).differentiableAt c]

/-- Gradient linearity over finite sums of `C²` functions on `ℝ^d`. -/
theorem gradient_finset_sum_of_contDiff_two {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (w : EuclideanSpace ℝ (Fin d)) :
    gradient (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, gradient (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ 2 (fun u ↦ ∑ i ∈ s, f i u) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun u ↦ ∑ i ∈ insert a s, f i u) = fun u ↦ f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hcongr, Finset.sum_insert ha, gradient_add_of_contDiff_two hfa hfs]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Hessian additivity for `C²` functions on `ℝ^d`. -/
theorem hessianOp_add_of_contDiff_two {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun u ↦ f u + g u) w = hessianOp f w + hessianOp g w := by
  have hgrad : gradient (fun u ↦ f u + g u) = fun u ↦ gradient f u + gradient g u := by
    ext u; simp [gradient_add_of_contDiff_two hf hg u]
  rw [hessianOp_apply_eq_fderiv, hgrad]
  exact fderiv_add (differentiable_gradient_of_contDiff_two hf).differentiableAt
    (differentiable_gradient_of_contDiff_two hg).differentiableAt

/-- Hessian subtraction rule for `C²` functions on `ℝ^d`. -/
theorem hessianOp_sub_of_contDiff_two {d : ℕ}
    {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun u ↦ f u - g u) w = hessianOp f w - hessianOp g w := by
  have hgrad : gradient (fun u ↦ f u - g u) = fun u ↦ gradient f u - gradient g u := by
    ext u; simp [gradient_sub_of_contDiff_two hf hg u]
  rw [hessianOp_apply_eq_fderiv, hgrad]
  exact fderiv_sub (differentiable_gradient_of_contDiff_two hf).differentiableAt
    (differentiable_gradient_of_contDiff_two hg).differentiableAt

/-- Hessian scalar multiplication rule for `C²` functions on `ℝ^d`. -/
theorem hessianOp_const_mul_of_contDiff_two {d : ℕ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 2 f) (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun u ↦ c * f u) w = c • hessianOp f w := by
  have hgrad : gradient (fun u ↦ c * f u) = fun u ↦ c • gradient f u := by
    ext u; simp [gradient_const_mul_of_contDiff_two c hf u]
  rw [hessianOp_apply_eq_fderiv, hgrad]
  exact fderiv_const_smul (differentiable_gradient_of_contDiff_two hf).differentiableAt c

/-- Hessian linearity over finite sums of `C²` functions on `ℝ^d`. -/
theorem hessianOp_finset_sum_of_contDiff_two {d : ℕ} {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i))
    (w : EuclideanSpace ℝ (Fin d)) :
    hessianOp (fun u ↦ ∑ i ∈ s, f i u) w = ∑ i ∈ s, hessianOp (f i) w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ 2 (fun u ↦ ∑ i ∈ s, f i u) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hcongr : (fun u ↦ ∑ i ∈ insert a s, f i u) = fun u ↦ f a u + ∑ i ∈ s, f i u := by
      ext u; exact Finset.sum_insert ha
    rw [hcongr, Finset.sum_insert ha, hessianOp_add_of_contDiff_two hfa hfs]
    rw [ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

/-- Hessian strong convexity `∇²F(w) ⪰ α I_d` for all `w ∈ ℝ^d`. -/
def IsStronglyConvexHessian {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) : Prop :=
  ∀ w v : EuclideanSpace ℝ (Fin d), α * ‖v‖ ^ 2 ≤ ⟪hessianOp F w v, v⟫

@[simp]
theorem isStronglyConvexHessian_iff {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ) :
    IsStronglyConvexHessian F α ↔
      ∀ w v : EuclideanSpace ℝ (Fin d), α * ‖v‖ ^ 2 ≤ ⟪hessianOp F w v, v⟫ := by rfl

/-- Pointwise inverse `(∇²F(w))⁻¹` as a continuous linear map when `hessianOp F w` is bijective
(in particular for every `α`-strongly convex `F` with `α > 0`), and `0` otherwise. -/
noncomputable def hessianInv {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  @dite _ (Function.Bijective (hessianOp F w)) (Classical.propDecidable _)
    (fun h ↦ (LinearEquiv.ofBijective (hessianOp F w).toLinearMap h).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap)
    (fun _ ↦ 0)

theorem hessianInv_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianInv F = fun w ↦
      @dite _ (Function.Bijective (hessianOp F w)) (Classical.propDecidable _)
        (fun h ↦
          (LinearEquiv.ofBijective (hessianOp F w).toLinearMap h).symm.toContinuousLinearEquiv
            |>.toContinuousLinearMap)
        (fun _ ↦ 0) := by rfl

/-- Under `IsStronglyConvexHessian F α`, the Hessian operator satisfies `α ‖v‖ ≤ ‖∇²F(w) v‖`. -/
theorem norm_le_hessianOp_of_stronglyConvex {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α)
    (w v : EuclideanSpace ℝ (Fin d)) :
    α * ‖v‖ ≤ ‖hessianOp F w v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h1 : α * ‖v‖ ^ 2 ≤ ⟪hessianOp F w v, v⟫ := hSC w v
    have h2 : ⟪hessianOp F w v, v⟫ ≤ ‖hessianOp F w v‖ * ‖v‖ := real_inner_le_norm _ _
    have h3 : α * ‖v‖ * ‖v‖ ≤ ‖hessianOp F w v‖ * ‖v‖ := by
      calc α * ‖v‖ * ‖v‖ = α * ‖v‖ ^ 2 := by ring
        _ ≤ ⟪hessianOp F w v, v⟫ := h1
        _ ≤ ‖hessianOp F w v‖ * ‖v‖ := h2
    exact le_of_mul_le_mul_right h3 hv_pos

/-- For `α`-strongly convex `F` with `α > 0`, `hessianOp F w` is bijective at every `w`. -/
theorem bijective_hessianOp_of_stronglyConvex {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) (w : EuclideanSpace ℝ (Fin d)) :
    Function.Bijective (hessianOp F w) := by
  have hinj : Function.Injective (hessianOp F w).toLinearMap := by
    intro u v huv
    have huv' : hessianOp F w u = hessianOp F w v := huv
    have h0 : hessianOp F w (u - v) = 0 := by rw [map_sub, huv', sub_self]
    have hle := norm_le_hessianOp_of_stronglyConvex hSC w (u - v)
    rw [h0, norm_zero] at hle
    have hnorm : ‖u - v‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Left-inverse identity `(∇²F(w))⁻¹ (∇²F(w) v) = v` under `α`-strong convexity (`α > 0`). -/
theorem hessianInv_hessianOp {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) (w v : EuclideanSpace ℝ (Fin d)) :
    hessianInv F w (hessianOp F w v) = v := by
  have hbij := bijective_hessianOp_of_stronglyConvex hSC hα w
  have heq : hessianInv F w =
      ((LinearEquiv.ofBijective (hessianOp F w).toLinearMap hbij).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap) := by
    simpa [hessianInv] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact (LinearEquiv.ofBijective (hessianOp F w).toLinearMap hbij).symm_apply_apply v

/-- Right-inverse identity `∇²F(w) ((∇²F(w))⁻¹ v) = v` under `α`-strong convexity (`α > 0`). -/
theorem hessianOp_hessianInv {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) (w v : EuclideanSpace ℝ (Fin d)) :
    hessianOp F w (hessianInv F w v) = v := by
  have hbij := bijective_hessianOp_of_stronglyConvex hSC hα w
  have heq : hessianInv F w =
      ((LinearEquiv.ofBijective (hessianOp F w).toLinearMap hbij).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap) := by
    simpa [hessianInv] using dite_eq_left_of_eq_true (eq_true hbij)
  rw [heq]
  exact (LinearEquiv.ofBijective (hessianOp F w).toLinearMap hbij).apply_symm_apply v

/-- Operator-norm bound `‖(∇²F(w))⁻¹‖_op ≤ 1 / α` under `α`-strong convexity (`α > 0`). -/
theorem norm_hessianInv_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) (w : EuclideanSpace ℝ (Fin d)) :
    ‖hessianInv F w‖ ≤ 1 / α := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hle := norm_le_hessianOp_of_stronglyConvex hSC w (hessianInv F w u)
  rw [hessianOp_hessianInv hSC hα w u] at hle
  rw [one_div_mul_eq_div, le_div_iff₀' hα]
  exact hle

/-- Second-order strong-convexity inequality: for `C²` `F` with `∇²F ⪰ α I_d`,
`F(w) + ⟨∇F(w), u - w⟩ + (α / 2) ‖u - w‖² ≤ F(u)`. -/
theorem quadratic_lower_bound_of_stronglyConvex {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α)
    (w u : EuclideanSpace ℝ (Fin d)) :
    F w + ⟪gradient F w, u - w⟫ + α / 2 * ‖u - w‖ ^ 2 ≤ F u := by
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ w + s • (u - w)
  have hγ : ∀ s, HasDerivAt γ (u - w) s := fun s ↦ by
    have h0 := (hasDerivAt_const s w).add ((hasDerivAt_id s).smul_const (u - w))
    convert h0 using 1
    · rfl
    · simp
  let φ : ℝ → ℝ := fun s ↦ F (γ s)
  let ψ : ℝ → ℝ := fun s ↦ ⟪gradient F (γ s), u - w⟫
  have hF_diff : Differentiable ℝ F := hC2.differentiable (by norm_num)
  have hgrad_diff : Differentiable ℝ (gradient F) := differentiable_gradient_of_contDiff_two hC2
  have hφ' : ∀ s, HasDerivAt φ (ψ s) s := fun s ↦ by
    have hcomp : HasFDerivAt (F ∘ γ)
        (fderiv ℝ F (γ s) ∘L ContinuousLinearMap.toSpanSingleton ℝ (u - w)) s :=
      hF_diff.differentiableAt.hasFDerivAt.comp s (hγ s).hasFDerivAt
    have hd : HasDerivAt (F ∘ γ) (fderiv ℝ F (γ s) (u - w)) s := by
      simpa using hcomp.hasDerivAt
    have hdual : ⟪gradient F (γ s), u - w⟫ = fderiv ℝ F (γ s) (u - w) := by
      simp [gradient]
    simpa [φ, ψ, Function.comp_def, hdual] using hd
  have hψ' : ∀ s, HasDerivAt ψ ⟪hessianOp F (γ s) (u - w), u - w⟫ s := fun s ↦ by
    have h1 : HasDerivAt (fun r ↦ gradient F (γ r)) (hessianOp F (γ s) (u - w)) s :=
      (hgrad_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt s (hγ s)
    simpa [ψ] using h1.inner ℝ (hasDerivAt_const s (u - w))
  have hψ_cont : Continuous ψ :=
    ((contDiff_one_gradient_of_contDiff_two hC2).continuous.comp
      (continuous_const.add (continuous_id.smul continuous_const))).inner continuous_const
  have hψ'_cont : Continuous (fun s ↦ ⟪hessianOp F (γ s) (u - w), u - w⟫) := by
    have hHcont : Continuous (fun s ↦ hessianOp F (γ s) (u - w)) :=
      ((continuous_hessianOp_of_contDiff_two hC2).comp
        (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
    exact hHcont.inner continuous_const
  have hftc1 : ∫ s in (0 : ℝ)..1, ψ s = F u - F w := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ ↦ hφ' s) (hψ_cont.intervalIntegrable 0 1)
    simpa [φ, γ] using h
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) 1, ψ 0 + α * ‖u - w‖ ^ 2 * s ≤ ψ s := by
    intro s hs
    have hftc2 : ∫ r in (0 : ℝ)..s, ⟪hessianOp F (γ r) (u - w), u - w⟫ = ψ s - ψ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hψ' r) (hψ'_cont.intervalIntegrable 0 s)
    have hmono : ∫ r in (0 : ℝ)..s, (α * ‖u - w‖ ^ 2) ≤
        ∫ r in (0 : ℝ)..s, ⟪hessianOp F (γ r) (u - w), u - w⟫ :=
      intervalIntegral.integral_mono_on hs.1 intervalIntegrable_const
        (hψ'_cont.intervalIntegrable 0 s) fun r _ ↦ hSC (γ r) (u - w)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm, hftc2] at hmono
    linarith
  have hlin_int : IntervalIntegrable (fun s ↦ ψ 0 + α * ‖u - w‖ ^ 2 * s) volume 0 1 :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable 0 1
  have hint_le : ∫ s in (0 : ℝ)..1, (ψ 0 + α * ‖u - w‖ ^ 2 * s) ≤ ∫ s in (0 : ℝ)..1, ψ s :=
    intervalIntegral.integral_mono_on zero_le_one hlin_int
      (hψ_cont.intervalIntegrable 0 1) hpoint
  have hint_lhs : ∫ s in (0 : ℝ)..1, (ψ 0 + α * ‖u - w‖ ^ 2 * s) =
      ⟪gradient F w, u - w⟫ + α / 2 * ‖u - w‖ ^ 2 := by
    have hanti : ∀ s : ℝ, HasDerivAt
        (fun r ↦ ψ 0 * r + α / 2 * ‖u - w‖ ^ 2 * (r * r))
        (ψ 0 + α * ‖u - w‖ ^ 2 * s) s := fun s ↦ by
      have h1 := (hasDerivAt_id s).const_mul (ψ 0)
      have h2 := ((hasDerivAt_id s).mul (hasDerivAt_id s)).const_mul (α / 2 * ‖u - w‖ ^ 2)
      convert h1.add h2 using 1
      · ext r; simp
      · simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hanti s) hlin_int]
    simp [ψ, γ]
  rw [hint_lhs, hftc1] at hint_le
  linarith

/-- Gradient strong monotonicity lower bound `α ‖u - w‖ ≤ ‖∇F(u) - ∇F(w)‖` for `C²` `F` with
`∇²F ⪰ α I_d`. -/
theorem gradient_norm_lower_bound_of_stronglyConvex {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {α : ℝ} (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α)
    (w u : EuclideanSpace ℝ (Fin d)) :
    α * ‖u - w‖ ≤ ‖gradient F u - gradient F w‖ := by
  by_cases h : u = w
  · simp [h]
  · have hpos : 0 < ‖u - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have h1 := quadratic_lower_bound_of_stronglyConvex hC2 hSC w u
    have h2 := quadratic_lower_bound_of_stronglyConvex hC2 hSC u w
    have hnorm : ‖w - u‖ = ‖u - w‖ := norm_sub_rev w u
    rw [hnorm] at h2
    have hinner : ⟪gradient F u, w - u⟫ = -⟪gradient F u, u - w⟫ := by
      rw [show w - u = -(u - w) by abel, inner_neg_right]
    rw [hinner] at h2
    have hsum : α * ‖u - w‖ ^ 2 ≤ ⟪gradient F u - gradient F w, u - w⟫ := by
      rw [inner_sub_left]; linarith
    have hcs : ⟪gradient F u - gradient F w, u - w⟫ ≤
        ‖gradient F u - gradient F w‖ * ‖u - w‖ := real_inner_le_norm _ _
    have hmul : α * ‖u - w‖ * ‖u - w‖ ≤ ‖gradient F u - gradient F w‖ * ‖u - w‖ := by
      calc α * ‖u - w‖ * ‖u - w‖ = α * ‖u - w‖ ^ 2 := by ring
        _ ≤ ⟪gradient F u - gradient F w, u - w⟫ := hsum
        _ ≤ ‖gradient F u - gradient F w‖ * ‖u - w‖ := hcs
    exact le_of_mul_le_mul_right hmul hpos

/-- Unique global minimizer `arg min_{w ∈ ℝ^d} F(w)` when one exists uniquely, and `0` otherwise. -/
noncomputable def globalMinimizer {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  @dite _ (∃! w, IsMinOn F Set.univ w) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists)
    (fun _ ↦ 0)

theorem globalMinimizer_def {d : ℕ} (F : EuclideanSpace ℝ (Fin d) → ℝ) :
    globalMinimizer F =
      @dite _ (∃! w, IsMinOn F Set.univ w) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists)
        (fun _ ↦ 0) := by rfl

/-- Every `C²` `α`-strongly convex function on `ℝ^d` (`α > 0`) admits a unique global minimizer. -/
theorem existsUnique_isMinOn_of_stronglyConvex {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) :
    ∃! w, IsMinOn F Set.univ w := by
  let R0 : ℝ := 2 * ‖gradient F 0‖ / α + 1
  have hR0_pos : 0 ≤ R0 := by positivity
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R0) :=
    isCompact_closedBall 0 R0
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R0).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR0_pos⟩
  obtain ⟨w0, _, hw0_min⟩ := hcomp.exists_isMinOn hne hC2.continuous.continuousOn
  have hw0_global : IsMinOn F Set.univ w0 := by
    intro u _
    by_cases hu : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R0
    · exact hw0_min hu
    · have hu_gt : R0 < ‖u‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hu
      have hlb := quadratic_lower_bound_of_stronglyConvex hC2 hSC 0 u
      simp only [sub_zero] at hlb
      have hcs : -(‖gradient F 0‖ * ‖u‖) ≤ ⟪gradient F 0, u⟫ := by
        have := abs_real_inner_le_norm (gradient F 0) u
        linarith [(abs_le.mp this).1]
      have hF0_le : F w0 ≤ F 0 := hw0_min (Metric.mem_closedBall_self hR0_pos)
      have hquad : 0 < α / 2 * ‖u‖ ^ 2 - ‖gradient F 0‖ * ‖u‖ := by
        have hpos_u : 0 < ‖u‖ := lt_of_le_of_lt hR0_pos hu_gt
        have hlin : ‖gradient F 0‖ < α / 2 * ‖u‖ := by
          have : 2 * ‖gradient F 0‖ / α < ‖u‖ := by linarith [hu_gt]
          rw [div_lt_iff₀ hα] at this
          linarith
        nlinarith
      calc F w0 ≤ F 0 := hF0_le
        _ ≤ F 0 + (α / 2 * ‖u‖ ^ 2 - ‖gradient F 0‖ * ‖u‖) := le_add_of_nonneg_right hquad.le
        _ = F 0 + -(‖gradient F 0‖ * ‖u‖) + α / 2 * ‖u‖ ^ 2 := by ring
        _ ≤ F 0 + ⟪gradient F 0, u⟫ + α / 2 * ‖u‖ ^ 2 := by gcongr
        _ ≤ F u := hlb
  refine ⟨w0, hw0_global, fun w1 hw1 ↦ ?_⟩
  by_contra hne_w
  have hgrad0 : gradient F w0 = 0 := by
    have hfderiv0 : fderiv ℝ F w0 = 0 :=
      (hw0_global.isLocalMin Filter.univ_mem).fderiv_eq_zero
    simp [gradient, hfderiv0]
  have hstrict := quadratic_lower_bound_of_stronglyConvex hC2 hSC w0 w1
  rw [hgrad0, inner_zero_left, add_zero] at hstrict
  have hpos_sq : 0 < α / 2 * ‖w1 - w0‖ ^ 2 := by
    have : 0 < ‖w1 - w0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_w)
    positivity
  have hw1_le : F w1 ≤ F w0 := hw1 (Set.mem_univ w0)
  linarith

/-- `globalMinimizer F` globally minimizes `F` on `ℝ^d` when `F` is `C²` and `α`-strongly convex
(`α > 0`). -/
theorem isMinOn_globalMinimizer {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) :
    IsMinOn F Set.univ (globalMinimizer F) := by
  have hex := existsUnique_isMinOn_of_stronglyConvex hC2 hSC hα
  have heq : globalMinimizer F = Classical.choose hex.exists := by
    simpa [globalMinimizer] using dite_eq_left_of_eq_true (eq_true hex)
  rw [heq]
  exact Classical.choose_spec hex.exists

/-- Pointwise optimality inequality `F(globalMinimizer F) ≤ F(w)` under `α`-strong convexity. -/
theorem globalMinimizer_le {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α) (hα : 0 < α)
    (w : EuclideanSpace ℝ (Fin d)) :
    F (globalMinimizer F) ≤ F w :=
  isMinOn_globalMinimizer hC2 hSC hα (Set.mem_univ w)

/-- First-order optimality `∇F(globalMinimizer F) = 0` under `α`-strong convexity (`α > 0`). -/
theorem gradient_globalMinimizer {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α) (hα : 0 < α) :
    gradient F (globalMinimizer F) = 0 := by
  have hmin := isMinOn_globalMinimizer hC2 hSC hα
  have hfderiv0 : fderiv ℝ F (globalMinimizer F) = 0 :=
    (hmin.isLocalMin Filter.univ_mem).fderiv_eq_zero
  simp [gradient, hfderiv0]

/-- First-order characterization `w = globalMinimizer F ↔ ∇F(w) = 0` for `C²` `α`-strongly convex
`F` (`α > 0`). -/
theorem eq_globalMinimizer_iff_gradient_eq_zero {d : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ}
    (hC2 : ContDiff ℝ 2 F) (hSC : IsStronglyConvexHessian F α) (hα : 0 < α)
    (w : EuclideanSpace ℝ (Fin d)) :
    w = globalMinimizer F ↔ gradient F w = 0 := by
  constructor
  · rintro rfl
    exact gradient_globalMinimizer hC2 hSC hα
  · intro hgw
    have hle := gradient_norm_lower_bound_of_stronglyConvex hC2 hSC (globalMinimizer F) w
    rw [hgw, gradient_globalMinimizer hC2 hSC hα, sub_zero, norm_zero] at hle
    have h0 : ‖w - globalMinimizer F‖ ≤ 0 := nonpos_of_mul_nonpos_right hle hα
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end Papers.arxiv_2605_00298
