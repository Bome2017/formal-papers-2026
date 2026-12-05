module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadok Jerad, "Fast Adaptive Tensor Methods
   Under Local Smoothness", arXiv:2606.30225 (v1), https://arxiv.org/abs/2606.30225v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Tactic.Positivity

/-!
# Foundations for Adaptive Tensor Methods Under Local Smoothness

Core smoothness assumptions, Taylor and regularized subproblem models, algorithmic step predicates,
iteration index-set partitions, and complexity constants for the `ARp-LS` adaptive $p$-th order
regularization method under local gradient-dependent smoothness.

## Main declarations

- `HasLocalSmoothIteratedFDeriv`: local $(L_0, L_1, \delta)$-Lipschitz smoothness of $\nabla^p f$.
- `HasLowerBoundedDirectionalTensors`: lower bound on negative $i$-th directional derivatives.
- `taylorModel`, `regModel`, `acceptanceRatio`: the $p$-th order Taylor model, regularized model,
  and decrease ratio.
- `IsARpLSParameterSetting`, `IsARpLSStepAt`, `IsARpLSRunUpTo`: parameter regime, single step, and
  active execution trace of `ARp-LS`.
- `succFinset`, `succGradDecrFinset`, `succStepDecrFinset`: successful iteration subsets and their
  disjoint union decomposition.
- `kappaSup`, `kappaUpgrad`, `muConst`, `sigmaMax`, `kappaUp`, `kappaStar`, `kappaStarTwo`,
  `kappaStarConvex`: explicit algorithmic and complexity constants.

## Source correspondence

`document.tex` (`arXiv:2606.30225v1`):
- `\label{assum1}`–`\label{assum4}`: `ContDiff`, lower bound, `HasLocalSmoothIteratedFDeriv`,
  `HasLowerBoundedDirectionalTensors`.
- `\label{Taylorapprox}`, `\label{model}`: `taylorModel`, `regModel`.
- `\label{ARp-LS}` (`\label{minimizmodel}`–`\label{sigmakupdate}`): `IsARpLSParameterSetting`,
  `IsARpLSStepAt`, `IsARpLSRunUpTo`.
- `\label{calIipdown}`, `\label{Skdivision}`: `succFinset`,
  `succGradDecrFinset`, `succStepDecrFinset`, `succFinset_eq_union`.
- `\label{mudef}`, `\label{kapstarconvexdef}`: complexity constants.

## Formalization Notes

In `\label{minimizmodel}`, the gradient stopping condition for the subproblem solver omits the
regularization factor $\sigma_k$, which is included in `IsARpLSStepAt` so that
`\label{exprgkplusonebound}` holds and local minimizers of `regModel` satisfy the criterion.
In `\label{sigmakupdate}`, the third update branch is conditioned on rejection at any of the three
acceptance tests (`ARpLSReject`). See `README.md#formalization-notes`.
-/

public section

open Filter Set Topology Optimization
open scoped RealInnerProductSpace

namespace Papers.arxiv_2606_30225

section SmoothnessAssumptions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Local gradient-dependent smoothness of the $p$-th iterated Fréchet derivative of `f`:
`0 ≤ L₀`, `0 ≤ L₁`, `0 < δ`, and for all `x, y` with `‖x - y‖ ≤ δ`,
`‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖`. -/
def HasLocalSmoothIteratedFDeriv (f : E → ℝ) (p : ℕ) (L₀ L₁ δ : ℝ) : Prop :=
  0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 < δ ∧ ∀ x y : E, ‖x - y‖ ≤ δ →
    ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤ (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖

theorem hasLocalSmoothIteratedFDeriv_def (f : E → ℝ) (p : ℕ) (L₀ L₁ δ : ℝ) :
    HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ = (0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 < δ ∧
      ∀ x y : E, ‖x - y‖ ≤ δ →
        ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤
          (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖) := by
  unfold HasLocalSmoothIteratedFDeriv; rfl

@[simp, grind =]
theorem hasLocalSmoothIteratedFDeriv_iff (f : E → ℝ) (p : ℕ) (L₀ L₁ δ : ℝ) :
    HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ ↔ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧ 0 < δ ∧
      ∀ x y : E, ‖x - y‖ ≤ δ →
        ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤
          (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ := by
  rw [hasLocalSmoothIteratedFDeriv_def]

theorem HasLocalSmoothIteratedFDeriv.L₀_nonneg {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (h : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ) : 0 ≤ L₀ :=
  (hasLocalSmoothIteratedFDeriv_iff f p L₀ L₁ δ).mp h |>.1

theorem HasLocalSmoothIteratedFDeriv.L₁_nonneg {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (h : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ) : 0 ≤ L₁ :=
  (hasLocalSmoothIteratedFDeriv_iff f p L₀ L₁ δ).mp h |>.2.1

theorem HasLocalSmoothIteratedFDeriv.δ_pos {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (h : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ) : 0 < δ :=
  (hasLocalSmoothIteratedFDeriv_iff f p L₀ L₁ δ).mp h |>.2.2.1

theorem HasLocalSmoothIteratedFDeriv.norm_sub_le {f : E → ℝ} {p : ℕ} {L₀ L₁ δ : ℝ}
    (h : HasLocalSmoothIteratedFDeriv f p L₀ L₁ δ) {x y : E} (hxy : ‖x - y‖ ≤ δ) :
    ‖iteratedFDeriv ℝ p f x - iteratedFDeriv ℝ p f y‖ ≤
      (L₀ + L₁ * ‖gradient f x‖) * ‖x - y‖ :=
  ((hasLocalSmoothIteratedFDeriv_iff f p L₀ L₁ δ).mp h).2.2.2 x y hxy

/-- Lower bound on negative directional derivatives of orders `2 ≤ i ≤ p` along unit vectors,
with nonnegative constants `M₀ i, M₁ i`: for all `i ∈ Icc 2 p`, `x : E`, and `‖u‖ = 1`,
`-iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖`. -/
def HasLowerBoundedDirectionalTensors (f : E → ℝ) (p : ℕ) (M₀ M₁ : ℕ → ℝ) : Prop :=
  ∀ i ∈ Finset.Icc 2 p, 0 ≤ M₀ i ∧ 0 ≤ M₁ i ∧
    ∀ x u : E, ‖u‖ = 1 → -iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖

theorem hasLowerBoundedDirectionalTensors_def (f : E → ℝ) (p : ℕ) (M₀ M₁ : ℕ → ℝ) :
    HasLowerBoundedDirectionalTensors f p M₀ M₁ = (∀ i ∈ Finset.Icc 2 p,
      0 ≤ M₀ i ∧ 0 ≤ M₁ i ∧
        ∀ x u : E, ‖u‖ = 1 → -iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖) := by
  unfold HasLowerBoundedDirectionalTensors; rfl

@[simp, grind =]
theorem hasLowerBoundedDirectionalTensors_iff (f : E → ℝ) (p : ℕ) (M₀ M₁ : ℕ → ℝ) :
    HasLowerBoundedDirectionalTensors f p M₀ M₁ ↔ ∀ i ∈ Finset.Icc 2 p,
      0 ≤ M₀ i ∧ 0 ≤ M₁ i ∧
        ∀ x u : E, ‖u‖ = 1 → -iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖ := by
  rw [hasLowerBoundedDirectionalTensors_def]

/-- Without pre-assuming `M₀ i ≥ 0` or `M₁ i ≥ 0`, existence of real bounding constants for
negative unit-sphere directional derivatives is equivalent to existence of nonnegative ones. -/
theorem exists_hasLowerBoundedDirectionalTensors_iff (f : E → ℝ) (p : ℕ) :
    (∃ M₀ M₁ : ℕ → ℝ, HasLowerBoundedDirectionalTensors f p M₀ M₁) ↔
      ∃ M₀ M₁ : ℕ → ℝ, ∀ i ∈ Finset.Icc 2 p, ∀ x u : E, ‖u‖ = 1 →
        -iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖ := by
  refine ⟨fun ⟨M₀, M₁, h⟩ ↦ ⟨M₀, M₁, fun i hi x u hu ↦
    ((hasLowerBoundedDirectionalTensors_iff f p M₀ M₁).mp h i hi).2.2 x u hu⟩, ?_⟩
  rintro ⟨M₀, M₁, h⟩
  refine ⟨fun i ↦ max 0 (M₀ i), fun i ↦ max 0 (M₁ i), ?_⟩
  rw [hasLowerBoundedDirectionalTensors_iff]
  intro i hi
  refine ⟨le_max_left 0 _, le_max_left 0 _, fun x u hu ↦ (h i hi x u hu).trans ?_⟩
  exact add_le_add (le_max_right 0 _)
    (mul_le_mul_of_nonneg_right (le_max_right 0 _) (norm_nonneg _))

theorem HasLowerBoundedDirectionalTensors.M₀_nonneg {f : E → ℝ} {p : ℕ} {M₀ M₁ : ℕ → ℝ}
    (h : HasLowerBoundedDirectionalTensors f p M₀ M₁) {i : ℕ} (hi : i ∈ Finset.Icc 2 p) :
    0 ≤ M₀ i := ((hasLowerBoundedDirectionalTensors_iff f p M₀ M₁).mp h i hi).1

theorem HasLowerBoundedDirectionalTensors.M₁_nonneg {f : E → ℝ} {p : ℕ} {M₀ M₁ : ℕ → ℝ}
    (h : HasLowerBoundedDirectionalTensors f p M₀ M₁) {i : ℕ} (hi : i ∈ Finset.Icc 2 p) :
    0 ≤ M₁ i := ((hasLowerBoundedDirectionalTensors_iff f p M₀ M₁).mp h i hi).2.1

theorem HasLowerBoundedDirectionalTensors.neg_iteratedDirectionalDeriv_le {f : E → ℝ} {p : ℕ}
    {M₀ M₁ : ℕ → ℝ} (h : HasLowerBoundedDirectionalTensors f p M₀ M₁) {i : ℕ}
    (hi : i ∈ Finset.Icc 2 p) (x : E) {u : E} (hu : ‖u‖ = 1) :
    -iteratedDirectionalDeriv f i x u ≤ M₀ i + M₁ i * ‖gradient f x‖ :=
  ((hasLowerBoundedDirectionalTensors_iff f p M₀ M₁).mp h i hi).2.2 x u hu

/-- Homogeneous rescaling of the lower bound in `HasLowerBoundedDirectionalTensors` to arbitrary
vectors `s : E`: `-iteratedDirectionalDeriv f i x s ≤ (M₀ i + M₁ i * ‖gradient f x‖) * ‖s‖ ^ i`.
-/
theorem HasLowerBoundedDirectionalTensors.neg_iteratedDirectionalDeriv_scale_le {f : E → ℝ}
    {p : ℕ} {M₀ M₁ : ℕ → ℝ} (h : HasLowerBoundedDirectionalTensors f p M₀ M₁) {i : ℕ}
    (hi : i ∈ Finset.Icc 2 p) (x s : E) :
    -iteratedDirectionalDeriv f i x s ≤ (M₀ i + M₁ i * ‖gradient f x‖) * ‖s‖ ^ i := by
  have hi_pos : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
  by_cases hs : s = 0
  · subst hs; simp [iteratedDirectionalDeriv_zero_right f hi_pos x, zero_pow hi_pos]
  · have hpos : 0 < ‖s‖ := norm_pos_iff.mpr hs
    let u : E := (‖s‖⁻¹) • s
    have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hpos.ne']
    have hsmul : iteratedDirectionalDeriv f i x s = ‖s‖ ^ i * iteratedDirectionalDeriv f i x u := by
      rw [← iteratedDirectionalDeriv_smul, show ‖s‖ • u = s from by
        simp [u, smul_smul, mul_inv_cancel₀ hpos.ne']]
    rw [hsmul, ← mul_neg]
    exact (mul_le_mul_of_nonneg_left (h.neg_iteratedDirectionalDeriv_le hi x hu)
      (pow_nonneg hpos.le i)).trans_eq (by ring)

end SmoothnessAssumptions

section TaylorModels

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $p$-th order Taylor approximation `T_{f,p}(x, s) = highOrderTaylorPoly f p x (x + s)`. -/
noncomputable def taylorModel (f : E → ℝ) (p : ℕ) (x s : E) : ℝ :=
  highOrderTaylorPoly f p x (x + s)

theorem taylorModel_def (f : E → ℝ) (p : ℕ) (x s : E) :
    taylorModel f p x s = highOrderTaylorPoly f p x (x + s) := by
  unfold taylorModel; rfl

@[simp, grind =]
theorem taylorModel_zero (f : E → ℝ) (p : ℕ) (x : E) : taylorModel f p x 0 = f x := by
  rw [taylorModel_def, add_zero, highOrderTaylorPoly_self]

theorem taylorModel_eq_sum_Icc (f : E → ℝ) (p : ℕ) (x s : E) :
    taylorModel f p x s = f x + ∑ i ∈ Finset.Icc 1 p,
      (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv f i x s := by
  simp [taylorModel_def, highOrderTaylorPoly_def]

theorem taylorModel_eq_sum_range (f : E → ℝ) (p : ℕ) (x s : E) :
    taylorModel f p x s = ∑ i ∈ Finset.range (p + 1),
      (1 / (i.factorial : ℝ)) * iteratedDirectionalDeriv f i x s := by
  simp [taylorModel_def, highOrderTaylorPoly_eq_sum_range]

/-- Differentiability of `s ↦ taylorModel f p x s` when `f` is `C^p` at `x`. -/
theorem differentiable_taylorModel {f : E → ℝ} {p : ℕ} {x : E} (hf : ContDiffAt ℝ p f x) :
    Differentiable ℝ (taylorModel f p x) := fun s ↦ by
  rw [show taylorModel f p x = fun u ↦ highOrderTaylorPoly f p x (x + u) from by
    ext u; exact taylorModel_def f p x u]
  have hd : HasFDerivAt (fun y ↦ highOrderTaylorPoly f p x y) _ (x + s) :=
    hasFDerivAt_highOrderTaylorPoly hf (x + s)
  exact (hd.comp s ((hasFDerivAt_id s).const_add x)).differentiableAt

end TaylorModels

section ModelsInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem taylorModel_one (f : E → ℝ) (x s : E) (hf : DifferentiableAt ℝ f x) :
    taylorModel f 1 x s = f x + ⟪gradient f x, s⟫ := by
  rw [taylorModel_eq_sum_Icc, Finset.Icc_self, Finset.sum_singleton, Nat.factorial_one,
    Nat.cast_one, div_one, one_mul, iteratedDirectionalDeriv_one_eq_inner]
  have h1 : innerSL ℝ (gradient f x) = InnerProductSpace.toDual ℝ E (gradient f x) := by
    ext w; simp [innerSL_apply_apply]
  rw [h1]
  exact hf.hasGradientAt.hasFDerivAt

/-- Directional derivative identity for `s ↦ taylorModel f p x s` when `f` is `C^p`:
`⟪gradient (taylorModel f p x) s, u⟫ = fderiv ℝ (highOrderTaylorPoly f p x) (x + s) u`. -/
theorem inner_gradient_taylorModel {f : E → ℝ} {p : ℕ} {x : E} (hf : ContDiffAt ℝ p f x)
    (s u : E) :
    ⟪gradient (taylorModel f p x) s, u⟫ = fderiv ℝ (highOrderTaylorPoly f p x) (x + s) u := by
  rw [inner_gradient_left]
  have hd : HasFDerivAt (fun y ↦ highOrderTaylorPoly f p x y)
      (fderiv ℝ (highOrderTaylorPoly f p x) (x + s)) (x + s) :=
    (hasFDerivAt_highOrderTaylorPoly hf (x + s)).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (taylorModel f p x)
      ((fderiv ℝ (highOrderTaylorPoly f p x) (x + s)).comp (ContinuousLinearMap.id ℝ E)) s := by
    have hfun : taylorModel f p x = fun v ↦ highOrderTaylorPoly f p x (x + v) := by
      ext v; exact taylorModel_def f p x v
    rw [hfun]
    exact hd.comp s ((hasFDerivAt_id s).const_add x)
  rw [hcomp.fderiv]; simp

/-- Operator-norm equality between `gradient (taylorModel f p x) s` and
`fderiv ℝ (highOrderTaylorPoly f p x) (x + s)`. -/
theorem norm_gradient_taylorModel_eq {f : E → ℝ} {p : ℕ} {x : E} (hf : ContDiffAt ℝ p f x)
    (s : E) :
    ‖gradient (taylorModel f p x) s‖ = ‖fderiv ℝ (highOrderTaylorPoly f p x) (x + s)‖ := by
  have h1 : InnerProductSpace.toDual ℝ E (gradient (taylorModel f p x) s) =
      fderiv ℝ (highOrderTaylorPoly f p x) (x + s) := by
    ext u; rw [InnerProductSpace.toDual_apply_apply, inner_gradient_taylorModel hf s u]
  rw [← h1, (InnerProductSpace.toDual ℝ E).norm_map]

/-- Norm of the gradient difference `‖gradient f (x + s) - gradient (taylorModel f p x) s‖` equals
`‖fderiv ℝ f (x + s) - fderiv ℝ (highOrderTaylorPoly f p x) (x + s)‖` for `C^p` functions. -/
theorem norm_gradient_sub_gradient_taylorModel_eq {f : E → ℝ} {p : ℕ} {x : E}
    (hf : ContDiffAt ℝ p f x) (s : E) :
    ‖gradient f (x + s) - gradient (taylorModel f p x) s‖ =
      ‖fderiv ℝ f (x + s) - fderiv ℝ (highOrderTaylorPoly f p x) (x + s)‖ := by
  have h1 : InnerProductSpace.toDual ℝ E (gradient f (x + s) - gradient (taylorModel f p x) s) =
      fderiv ℝ f (x + s) - fderiv ℝ (highOrderTaylorPoly f p x) (x + s) := by
    ext u
    have hdu : ⟪gradient f (x + s), u⟫ = fderiv ℝ f (x + s) u := inner_gradient_left
    have hdt : ⟪gradient (taylorModel f p x) s, u⟫ =
        fderiv ℝ (highOrderTaylorPoly f p x) (x + s) u := inner_gradient_taylorModel hf s u
    rw [map_sub, sub_apply, InnerProductSpace.toDual_apply_apply,
      InnerProductSpace.toDual_apply_apply, hdu, hdt]; rfl
  rw [← h1, (InnerProductSpace.toDual ℝ E).norm_map]

/-- The locally smoothed regularized $p$-th order Taylor model:
`m(s) = T_{f,p}(x, s) + (σ * max ς ‖gradient f x‖ / (p + 1)!) * ‖s‖ ^ (p + 1)`. -/
noncomputable def regModel (f : E → ℝ) (p : ℕ) (ς σ : ℝ) (x s : E) : ℝ :=
  taylorModel f p x s +
    (σ * max ς ‖gradient f x‖ * ‖s‖ ^ (p + 1)) / ((p + 1).factorial : ℝ)

theorem regModel_def (f : E → ℝ) (p : ℕ) (ς σ : ℝ) (x s : E) :
    regModel f p ς σ x s = taylorModel f p x s +
      (σ * max ς ‖gradient f x‖ * ‖s‖ ^ (p + 1)) / ((p + 1).factorial : ℝ) := by
  unfold regModel; rfl

@[simp, grind =]
theorem regModel_zero (f : E → ℝ) (p : ℕ) (ς σ : ℝ) (x : E) : regModel f p ς σ x 0 = f x := by
  rw [regModel_def, taylorModel_zero, norm_zero, zero_pow (Nat.succ_ne_zero p),
    mul_zero, zero_div, add_zero]

/-- Exact Fréchet derivative of `s ↦ regModel f p ς σ x s` for `p ≥ 1` and `ContDiffAt ℝ p f x`. -/
theorem hasGradientAt_regModel {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) (ς σ : ℝ) {x : E}
    (hf : ContDiffAt ℝ p f x) (s : E) :
    HasGradientAt (regModel f p ς σ x)
      (gradient (taylorModel f p x) s +
        ((σ * max ς ‖gradient f x‖ / (p.factorial : ℝ)) * ‖s‖ ^ (p - 1)) • s) s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have ht := (differentiable_taylorModel hf s).hasGradientAt.hasFDerivAt
  have hp1 : (1 : ℝ) < ((p + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < p + 1)
  have hpow : HasFDerivAt (fun u : E ↦ ‖u‖ ^ (p + 1))
      ((((p + 1 : ℕ) : ℝ) * ‖s‖ ^ (p - 1)) • innerSL ℝ s) s := by
    convert hasFDerivAt_norm_rpow s hp1 using 1
    · ext u; exact (Real.rpow_natCast ‖u‖ (p + 1)).symm
    · congr 2
      have hcast : ((p - 1 : ℕ) : ℝ) + 2 = ((p + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : p - 1 + 2 = p + 1)
      rw [show (((p + 1 : ℕ) : ℝ) - 2) = ((p - 1 : ℕ) : ℝ) by linarith, Real.rpow_natCast]
  have hreg := ht.add (hpow.const_mul (σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ)))
  have hfn : regModel f p ς σ x =
      taylorModel f p x + fun y ↦ σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ) *
        ‖y‖ ^ (p + 1) := by
    ext u; rw [regModel_def, Pi.add_apply]; ring
  rw [hfn]
  convert hreg using 1
  ext u
  have hfac : (σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ)) * ((p + 1 : ℕ) : ℝ) =
      σ * max ς ‖gradient f x‖ / (p.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast
    have hp0 : (p.factorial : ℝ) ≠ 0 := by positivity
    have hp1' : ((p : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hp0, hp1']
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply, inner_add_left, inner_smul_left,
    RCLike.conj_to_real, innerSL_apply_apply]
  have hterm : σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ) *
      (((p + 1 : ℕ) : ℝ) * ‖s‖ ^ (p - 1)) * ⟪s, u⟫ =
      σ * max ς ‖gradient f x‖ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1) * ⟪s, u⟫ := by
    calc σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ) *
          (((p + 1 : ℕ) : ℝ) * ‖s‖ ^ (p - 1)) * ⟪s, u⟫
        = ((σ * max ς ‖gradient f x‖ / ((p + 1).factorial : ℝ)) * ((p + 1 : ℕ) : ℝ)) *
            ‖s‖ ^ (p - 1) * ⟪s, u⟫ := by ring
      _ = σ * max ς ‖gradient f x‖ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1) * ⟪s, u⟫ := by
          rw [hfac]
  linarith

/-- Any local minimizer of `regModel f p ς σ x` satisfies the approximate model optimality
criterion with any `θ₁ ≥ 1`. -/
theorem IsLocalMin.norm_gradient_taylorModel_le {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {ς σ θ₁ : ℝ}
    (hσ : 0 ≤ σ) (hς : 0 ≤ ς) (hθ : 1 ≤ θ₁) {x s : E} (hf : ContDiffAt ℝ p f x)
    (hmin : IsLocalMin (regModel f p ς σ x) s) :
    ‖gradient (taylorModel f p x) s‖ ≤
      θ₁ * σ * (max ς ‖gradient f x‖ * ‖s‖ ^ p / (p.factorial : ℝ)) := by
  have hf0 : fderiv ℝ (regModel f p ς σ x) s = 0 := hmin.fderiv_eq_zero
  have hg := (hasGradientAt_regModel hp ς σ hf s).hasFDerivAt
  rw [hg.fderiv] at hf0
  have hzero : gradient (taylorModel f p x) s +
      ((σ * max ς ‖gradient f x‖ / (p.factorial : ℝ)) * ‖s‖ ^ (p - 1)) • s = 0 :=
    (InnerProductSpace.toDual ℝ E).injective (by simpa using hf0)
  have heq : gradient (taylorModel f p x) s =
      -((σ * max ς ‖gradient f x‖ / (p.factorial : ℝ)) * ‖s‖ ^ (p - 1)) • s := by
    rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hzero
  have hmax : 0 ≤ max ς ‖gradient f x‖ := le_max_of_le_left hς
  have hnorm : ‖gradient (taylorModel f p x) s‖ =
      σ * (max ς ‖gradient f x‖ * ‖s‖ ^ p / (p.factorial : ℝ)) := by
    rw [heq, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
    calc (σ * max ς ‖gradient f x‖ / (p.factorial : ℝ) * ‖s‖ ^ (p - 1)) * ‖s‖
        = σ * (max ς ‖gradient f x‖ * (‖s‖ ^ (p - 1) * ‖s‖) / (p.factorial : ℝ)) := by ring
      _ = σ * (max ς ‖gradient f x‖ * ‖s‖ ^ p / (p.factorial : ℝ)) := by
          rw [← pow_succ, Nat.sub_add_cancel hp]
  rw [hnorm, mul_assoc θ₁]
  exact le_mul_of_one_le_left (by positivity) hθ

end ModelsInner

section AlgorithmConsts

/-- Algorithmic constant `κ_sup = (κ_θ + θ₁) / p!`. -/
noncomputable def kappaSup (p : ℕ) (κθ θ₁ : ℝ) : ℝ :=
  (κθ + θ₁) / (p.factorial : ℝ)

theorem kappaSup_def (p : ℕ) (κθ θ₁ : ℝ) : kappaSup p κθ θ₁ = (κθ + θ₁) / (p.factorial : ℝ) := by
  unfold kappaSup; rfl

theorem kappaSup_pos (p : ℕ) {κθ θ₁ : ℝ} (hκ : 1 ≤ κθ) (hθ : 1 ≤ θ₁) : 0 < kappaSup p κθ θ₁ := by
  rw [kappaSup_def]; positivity

/-- Algorithmic constant `κ_upgrad = (ϑ + θ₁) / p!`. -/
noncomputable def kappaUpgrad (p : ℕ) (ϑ θ₁ : ℝ) : ℝ :=
  (ϑ + θ₁) / (p.factorial : ℝ)

theorem kappaUpgrad_def (p : ℕ) (ϑ θ₁ : ℝ) :
    kappaUpgrad p ϑ θ₁ = (ϑ + θ₁) / (p.factorial : ℝ) := by
  unfold kappaUpgrad; rfl

theorem kappaUpgrad_pos (p : ℕ) {ϑ θ₁ : ℝ} (hϑ : 1 ≤ ϑ) (hθ : 1 ≤ θ₁) :
    0 < kappaUpgrad p ϑ θ₁ := by
  rw [kappaUpgrad_def]; positivity

/-- Parameter constraints for the `ARp-LS` algorithm. -/
def IsARpLSParameterSetting (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ) : Prop :=
  1 ≤ p ∧ 0 < σMin ∧ 1 ≤ ϑ ∧ 0 < ς ∧ ς ≤ 1 ∧ 1 ≤ κθ ∧ 1 ≤ θ₁ ∧
    0 < γ₁ ∧ γ₁ < 1 ∧ 1 < γ₂ ∧ γ₂ ≤ γ₃ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < ε ∧ ε ≤ 1

theorem isARpLSParameterSetting_def (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ) :
    IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε =
      (1 ≤ p ∧ 0 < σMin ∧ 1 ≤ ϑ ∧ 0 < ς ∧ ς ≤ 1 ∧ 1 ≤ κθ ∧ 1 ≤ θ₁ ∧
        0 < γ₁ ∧ γ₁ < 1 ∧ 1 < γ₂ ∧ γ₂ ≤ γ₃ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < ε ∧ ε ≤ 1) := by
  unfold IsARpLSParameterSetting; rfl

@[simp, grind =]
theorem isARpLSParameterSetting_iff (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ) :
    IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε ↔
      (1 ≤ p ∧ 0 < σMin ∧ 1 ≤ ϑ ∧ 0 < ς ∧ ς ≤ 1 ∧ 1 ≤ κθ ∧ 1 ≤ θ₁ ∧
        0 < γ₁ ∧ γ₁ < 1 ∧ 1 < γ₂ ∧ γ₂ ≤ γ₃ ∧ 0 < η₁ ∧ η₁ ≤ η₂ ∧ η₂ < 1 ∧ 0 < ε ∧ ε ≤ 1) := by
  rw [isARpLSParameterSetting_def]

namespace IsARpLSParameterSetting

variable {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ}

theorem p_ge_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 1 ≤ p :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).1
theorem σMin_pos (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 0 < σMin :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.1
theorem ϑ_ge_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 1 ≤ ϑ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.1
theorem ς_pos (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 0 < ς :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.1
theorem ς_le_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : ς ≤ 1 :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.1
theorem κθ_ge_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 1 ≤ κθ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.1
theorem θ₁_ge_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 1 ≤ θ₁ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.1
theorem γ₁_pos (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 0 < γ₁ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.1
theorem γ₁_lt_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : γ₁ < 1 :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.1
theorem γ₂_gt_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 1 < γ₂ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.1
theorem γ₂_le_γ₃ (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : γ₂ ≤ γ₃ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.1
theorem η₁_pos (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 0 < η₁ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.1
theorem η₁_le_η₂ (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : η₁ ≤ η₂ :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.2.1
theorem η₂_lt_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : η₂ < 1 :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ε_pos (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : 0 < ε :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem ε_le_one (h : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε) : ε ≤ 1 :=
  ((isARpLSParameterSetting_iff _ _ _ _ _ _ _ _ _ _ _ _).mp h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end IsARpLSParameterSetting

end AlgorithmConsts

section AlgorithmSteps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Acceptance ratio `ρ = (f x - f (x + s)) / (f x - taylorModel f p x s)`. -/
noncomputable def acceptanceRatio (f : E → ℝ) (p : ℕ) (x s : E) : ℝ :=
  (f x - f (x + s)) / (f x - taylorModel f p x s)

theorem acceptanceRatio_def (f : E → ℝ) (p : ℕ) (x s : E) :
    acceptanceRatio f p x s = (f x - f (x + s)) / (f x - taylorModel f p x s) := by
  unfold acceptanceRatio; rfl

end AlgorithmSteps

section AlgorithmInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- First rejection test of `ARp-LS`: reject if gradient norm fails to halve and the
scaled step length is below `min (1/2) (‖g_k‖ / (2 ς))`. -/
def ARpLSRejectStep (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ) (x s : E) (σ : ℝ) : Prop :=
  ‖gradient f (x + s)‖ > ‖gradient f x‖ / 2 ∧
    kappaSup p κθ θ₁ * σ * ‖s‖ ^ p < min (1 / 2) (‖gradient f x‖ / (2 * ς))

theorem arpLSRejectStep_def (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSRejectStep f p ς κθ θ₁ x s σ = (‖gradient f (x + s)‖ > ‖gradient f x‖ / 2 ∧
      kappaSup p κθ θ₁ * σ * ‖s‖ ^ p < min (1 / 2) (‖gradient f x‖ / (2 * ς))) := by
  unfold ARpLSRejectStep; rfl

@[simp, grind =]
theorem arpLSRejectStep_iff (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSRejectStep f p ς κθ θ₁ x s σ ↔ ‖gradient f (x + s)‖ > ‖gradient f x‖ / 2 ∧
      kappaSup p κθ θ₁ * σ * ‖s‖ ^ p < min (1 / 2) (‖gradient f x‖ / (2 * ς)) := by
  rw [arpLSRejectStep_def]

/-- Second rejection test of `ARp-LS`: reject if `‖∇f(x + s)‖` exceeds
`κ_upgrad * max ς ‖g_k‖ * σ * ‖s‖ ^ p`. -/
def ARpLSRejectGrad (f : E → ℝ) (p : ℕ) (ς ϑ θ₁ : ℝ) (x s : E) (σ : ℝ) : Prop :=
  ‖gradient f (x + s)‖ > kappaUpgrad p ϑ θ₁ * max ς ‖gradient f x‖ * σ * ‖s‖ ^ p

theorem arpLSRejectGrad_def (f : E → ℝ) (p : ℕ) (ς ϑ θ₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSRejectGrad f p ς ϑ θ₁ x s σ =
      (‖gradient f (x + s)‖ > kappaUpgrad p ϑ θ₁ * max ς ‖gradient f x‖ * σ * ‖s‖ ^ p) := by
  unfold ARpLSRejectGrad; rfl

@[simp, grind =]
theorem arpLSRejectGrad_iff (f : E → ℝ) (p : ℕ) (ς ϑ θ₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSRejectGrad f p ς ϑ θ₁ x s σ ↔
      ‖gradient f (x + s)‖ > kappaUpgrad p ϑ θ₁ * max ς ‖gradient f x‖ * σ * ‖s‖ ^ p := by
  rw [arpLSRejectGrad_def]

/-- Combined step-rejection predicate across the step-length, trial-gradient, and acceptance-ratio
tests of `ARp-LS`. -/
def ARpLSReject (f : E → ℝ) (p : ℕ) (ϑ ς κθ θ₁ η₁ : ℝ) (x s : E) (σ : ℝ) : Prop :=
  ARpLSRejectStep f p ς κθ θ₁ x s σ ∨ ARpLSRejectGrad f p ς ϑ θ₁ x s σ ∨
    acceptanceRatio f p x s < η₁

theorem arpLSReject_def (f : E → ℝ) (p : ℕ) (ϑ ς κθ θ₁ η₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSReject f p ϑ ς κθ θ₁ η₁ x s σ = (ARpLSRejectStep f p ς κθ θ₁ x s σ ∨
      ARpLSRejectGrad f p ς ϑ θ₁ x s σ ∨ acceptanceRatio f p x s < η₁) := by
  unfold ARpLSReject; rfl

@[simp, grind =]
theorem arpLSReject_iff (f : E → ℝ) (p : ℕ) (ϑ ς κθ θ₁ η₁ : ℝ) (x s : E) (σ : ℝ) :
    ARpLSReject f p ϑ ς κθ θ₁ η₁ x s σ ↔ ARpLSRejectStep f p ς κθ θ₁ x s σ ∨
      ARpLSRejectGrad f p ς ϑ θ₁ x s σ ∨ acceptanceRatio f p x s < η₁ := by
  rw [arpLSReject_def]

/-- One iteration step of `ARp-LS` at index `k`: approximate minimization of `regModel`,
step-rejection tests, iterate update, and regularization parameter update. -/
def IsARpLSStepAt (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) : Prop :=
  regModel f p ς (σ k) (x k) (s k) < regModel f p ς (σ k) (x k) 0 ∧
  ‖gradient (taylorModel f p (x k)) (s k)‖ ≤
    θ₁ * σ k * (max ς ‖gradient f (x k)‖ * ‖s k‖ ^ p / (p.factorial : ℝ)) ∧
  by classical
     exact if ARpLSReject f p ϑ ς κθ θ₁ η₁ (x k) (s k) (σ k) then
        x (k + 1) = x k ∧ γ₂ * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₃ * σ k
      else
        x (k + 1) = x k + s k ∧
        (η₂ ≤ acceptanceRatio f p (x k) (s k) →
          max σMin (γ₁ * σ k) ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
        (acceptanceRatio f p (x k) (s k) < η₂ →
          σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₂ * σ k)

theorem isARpLSStepAt_def (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k =
      (regModel f p ς (σ k) (x k) (s k) < regModel f p ς (σ k) (x k) 0 ∧
      ‖gradient (taylorModel f p (x k)) (s k)‖ ≤
        θ₁ * σ k * (max ς ‖gradient f (x k)‖ * ‖s k‖ ^ p / (p.factorial : ℝ)) ∧
      by classical
         exact if ARpLSReject f p ϑ ς κθ θ₁ η₁ (x k) (s k) (σ k) then
            x (k + 1) = x k ∧ γ₂ * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₃ * σ k
          else
            x (k + 1) = x k + s k ∧
            (η₂ ≤ acceptanceRatio f p (x k) (s k) →
              max σMin (γ₁ * σ k) ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
            (acceptanceRatio f p (x k) (s k) < η₂ →
              σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₂ * σ k)) := by
  unfold IsARpLSStepAt; rfl

@[simp, grind =]
theorem isARpLSStepAt_iff (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k ↔
      (regModel f p ς (σ k) (x k) (s k) < regModel f p ς (σ k) (x k) 0 ∧
      ‖gradient (taylorModel f p (x k)) (s k)‖ ≤
        θ₁ * σ k * (max ς ‖gradient f (x k)‖ * ‖s k‖ ^ p / (p.factorial : ℝ)) ∧
      by classical
         exact if ARpLSReject f p ϑ ς κθ θ₁ η₁ (x k) (s k) (σ k) then
            x (k + 1) = x k ∧ γ₂ * σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₃ * σ k
          else
            x (k + 1) = x k + s k ∧
            (η₂ ≤ acceptanceRatio f p (x k) (s k) →
              max σMin (γ₁ * σ k) ≤ σ (k + 1) ∧ σ (k + 1) ≤ σ k) ∧
            (acceptanceRatio f p (x k) (s k) < η₂ →
              σ k ≤ σ (k + 1) ∧ σ (k + 1) ≤ γ₂ * σ k)) := by
  rw [isARpLSStepAt_def]

/-- An `ARp-LS` run valid for all steps `k < K` (including positivity `0 < σ 0`). -/
def IsARpLSRunUpTo (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (K : ℕ) : Prop :=
  0 < σ 0 ∧ ∀ k < K, IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k

theorem isARpLSRunUpTo_def (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (K : ℕ) :
    IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K =
      (0 < σ 0 ∧ ∀ k < K, IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) := by
  unfold IsARpLSRunUpTo; rfl

@[simp, grind =]
theorem isARpLSRunUpTo_iff (f : E → ℝ) (p : ℕ) (σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (K : ℕ) :
    IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K ↔
      (0 < σ 0 ∧ ∀ k < K, IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) := by
  rw [isARpLSRunUpTo_def]

theorem IsARpLSRunUpTo.mono {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (h : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K₂) :
    IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K₁ := by
  rw [isARpLSRunUpTo_iff] at h ⊢
  exact ⟨h.1, fun k hk ↦ h.2 k (lt_of_lt_of_le hk hK)⟩

theorem IsARpLSStepAt.step_ne_zero {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (h : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) : s k ≠ 0 := by
  rw [isARpLSStepAt_iff] at h
  intro h0; have hlt := h.1; rw [h0] at hlt; exact lt_irrefl _ hlt

theorem IsARpLSStepAt.x_succ_eq_add_iff_not_reject {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (h : IsARpLSStepAt f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ k) :
    x (k + 1) = x k + s k ↔ ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x k) (s k) (σ k) := by
  classical
  have hne := h.step_ne_zero
  rw [isARpLSStepAt_iff] at h
  have hup := h.2.2
  split_ifs at hup with hrej
  · constructor
    · intro heq; exfalso; apply hne
      have : x k + s k = x k := heq.symm.trans hup.1
      simpa using this
    · intro hnot; exact absurd hrej hnot
  · exact ⟨fun _ ↦ hrej, fun _ ↦ hup.1⟩

theorem IsARpLSRunUpTo.sigma_pos {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {K : ℕ}
    (hp : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K) :
    ∀ k ≤ K, 0 < σ k := by
  classical
  intro k hk
  rw [isARpLSRunUpTo_iff] at hrun
  induction k with
  | zero => exact hrun.1
  | succ j ih =>
    have hjk : j < K := hk
    have hpos_j := ih hjk.le
    have hstep := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hrun.2 j hjk)).2.2
    split_ifs at hstep
    · have hγ₂ : 0 < γ₂ := by linarith [hp.γ₂_gt_one]
      exact lt_of_lt_of_le (mul_pos hγ₂ hpos_j) hstep.2.1
    · by_cases hη₂ : η₂ ≤ acceptanceRatio f p (x j) (s j)
      · exact lt_of_lt_of_le hp.σMin_pos ((le_max_left _ _).trans (hstep.2.1 hη₂).1)
      · push Not at hη₂
        exact lt_of_lt_of_le hpos_j (hstep.2.2 hη₂).1

theorem IsARpLSRunUpTo.sigma_ge_sigmaMin {f : E → ℝ} {p : ℕ}
    {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε : ℝ} {x s : ℕ → E} {σ : ℕ → ℝ} {K : ℕ}
    (hp : IsARpLSParameterSetting p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ ε)
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ K)
    (hσ0 : σMin ≤ σ 0) : ∀ k ≤ K, σMin ≤ σ k := by
  classical
  intro k hk
  rw [isARpLSRunUpTo_iff] at hrun
  induction k with
  | zero => exact hσ0
  | succ j ih =>
    have hjk : j < K := hk
    have hmin_j := ih hjk.le
    have hstep := ((isARpLSStepAt_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).mp (hrun.2 j hjk)).2.2
    split_ifs at hstep
    · have hγ₂ := hp.γ₂_gt_one
      have h0j : 0 ≤ σ j := hp.σMin_pos.le.trans hmin_j
      calc σMin ≤ σ j := hmin_j
        _ = 1 * σ j := (one_mul _).symm
        _ ≤ γ₂ * σ j := mul_le_mul_of_nonneg_right hγ₂.le h0j
        _ ≤ σ (j + 1) := hstep.2.1
    · by_cases hη₂ : η₂ ≤ acceptanceRatio f p (x j) (s j)
      · exact (le_max_left _ _).trans (hstep.2.1 hη₂).1
      · push Not at hη₂; exact hmin_j.trans (hstep.2.2 hη₂).1

end AlgorithmInner

section IndexSets

/-- Successful iteration indices among `0, ..., k`: `S_k = {i ≤ k | x (i + 1) = x i + s i}`. -/
noncomputable def succFinset {E : Type*} [Add E] (x s : ℕ → E) (k : ℕ) : Finset ℕ :=
  by classical exact (Finset.Icc 0 k).filter (fun i ↦ x (i + 1) = x i + s i)

theorem succFinset_def {E : Type*} [Add E] (x s : ℕ → E) (k : ℕ) :
    succFinset x s k =
      by classical exact (Finset.Icc 0 k).filter (fun i ↦ x (i + 1) = x i + s i) := by
  unfold succFinset; rfl

@[simp, grind =]
theorem mem_succFinset {E : Type*} [Add E] (x s : ℕ → E) (k i : ℕ) :
    i ∈ succFinset x s k ↔ i ≤ k ∧ x (i + 1) = x i + s i := by
  classical simp [succFinset_def]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Successful iterations among `0, ..., k` where the trial gradient norm halves:
`S_k^{g↘}`. -/
noncomputable def succGradDecrFinset (f : E → ℝ) (x s : ℕ → E) (k : ℕ) : Finset ℕ :=
  by classical
     exact (succFinset x s k).filter (fun i ↦ ‖gradient f (x i + s i)‖ ≤ ‖gradient f (x i)‖ / 2)

theorem succGradDecrFinset_def (f : E → ℝ) (x s : ℕ → E) (k : ℕ) :
    succGradDecrFinset f x s k =
      by classical
         exact (succFinset x s k).filter
           (fun i ↦ ‖gradient f (x i + s i)‖ ≤ ‖gradient f (x i)‖ / 2) := by
  unfold succGradDecrFinset; rfl

@[simp, grind =]
theorem mem_succGradDecrFinset (f : E → ℝ) (x s : ℕ → E) (k i : ℕ) :
    i ∈ succGradDecrFinset f x s k ↔
      i ∈ succFinset x s k ∧ ‖gradient f (x i + s i)‖ ≤ ‖gradient f (x i)‖ / 2 := by
  classical simp [succGradDecrFinset_def]

/-- Successful iterations among `0, ..., k` where the trial gradient norm does not halve and
the step length test passes: `S_k^{decr}`. -/
noncomputable def succStepDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) : Finset ℕ :=
  by classical
     exact (succFinset x s k).filter (fun i ↦
       ‖gradient f (x i)‖ / 2 < ‖gradient f (x i + s i)‖ ∧
       min (1 / 2) (‖gradient f (x i)‖ / (2 * ς)) ≤ kappaSup p κθ θ₁ * σ i * ‖s i‖ ^ p)

theorem succStepDecrFinset_def (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    succStepDecrFinset f p ς κθ θ₁ x s σ k =
      by classical
         exact (succFinset x s k).filter (fun i ↦
           ‖gradient f (x i)‖ / 2 < ‖gradient f (x i + s i)‖ ∧
           min (1 / 2) (‖gradient f (x i)‖ / (2 * ς)) ≤ kappaSup p κθ θ₁ * σ i * ‖s i‖ ^ p) := by
  unfold succStepDecrFinset; rfl

@[simp, grind =]
theorem mem_succStepDecrFinset (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k i : ℕ) :
    i ∈ succStepDecrFinset f p ς κθ θ₁ x s σ k ↔ i ∈ succFinset x s k ∧
      ‖gradient f (x i)‖ / 2 < ‖gradient f (x i + s i)‖ ∧
      min (1 / 2) (‖gradient f (x i)‖ / (2 * ς)) ≤ kappaSup p κθ θ₁ * σ i * ‖s i‖ ^ p := by
  classical simp [succStepDecrFinset_def]

/-- Disjointness of `S_k^{g↘}` and `S_k^{decr}`. -/
theorem disjoint_succGradDecr_succStepDecr (f : E → ℝ) (p : ℕ) (ς κθ θ₁ : ℝ)
    (x s : ℕ → E) (σ : ℕ → ℝ) (k : ℕ) :
    Disjoint (succGradDecrFinset f x s k) (succStepDecrFinset f p ς κθ θ₁ x s σ k) := by
  rw [Finset.disjoint_left]
  intro i hi1 hi2
  simp only [mem_succGradDecrFinset, mem_succStepDecrFinset] at hi1 hi2
  linarith [hi1.2, hi2.2.1]

/-- Partition `S_k = S_k^{g↘} ∪ S_k^{decr}` along an active `ARp-LS` run of length `k + 1`. -/
theorem succFinset_eq_union {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1)) :
    succFinset x s k =
      succGradDecrFinset f x s k ∪ succStepDecrFinset f p ς κθ θ₁ x s σ k := by
  rw [isARpLSRunUpTo_iff] at hrun
  ext i
  simp only [Finset.mem_union, mem_succGradDecrFinset, mem_succStepDecrFinset]
  constructor
  · intro hi
    have hik : i < k + 1 := Nat.lt_succ_of_le (mem_succFinset x s k i |>.mp hi).1
    have hstep := hrun.2 i hik
    have hnotrej : ¬ ARpLSReject f p ϑ ς κθ θ₁ η₁ (x i) (s i) (σ i) :=
      (hstep.x_succ_eq_add_iff_not_reject).mp (mem_succFinset x s k i |>.mp hi).2
    by_cases hg : ‖gradient f (x i + s i)‖ ≤ ‖gradient f (x i)‖ / 2
    · exact Or.inl ⟨hi, hg⟩
    · push Not at hg
      have hnot_step : ¬ ARpLSRejectStep f p ς κθ θ₁ (x i) (s i) (σ i) :=
        fun h ↦ hnotrej ((arpLSReject_iff _ _ _ _ _ _ _ _ _ _).mpr (Or.inl h))
      simp only [arpLSRejectStep_iff, not_and, not_lt] at hnot_step
      exact Or.inr ⟨hi, hg, hnot_step hg⟩
  · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi

/-- Cardinality additive decomposition `|S_k| = |S_k^{g↘}| + |S_k^{decr}|`. -/
theorem card_succFinset_eq_add {f : E → ℝ} {p : ℕ} {σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ : ℝ}
    {x s : ℕ → E} {σ : ℕ → ℝ} {k : ℕ}
    (hrun : IsARpLSRunUpTo f p σMin ϑ ς κθ θ₁ γ₁ γ₂ γ₃ η₁ η₂ x s σ (k + 1)) :
    (succFinset x s k).card =
      (succGradDecrFinset f x s k).card + (succStepDecrFinset f p ς κθ θ₁ x s σ k).card := by
  rw [succFinset_eq_union hrun, Finset.card_union_of_disjoint
    (disjoint_succGradDecr_succStepDecr f p ς κθ θ₁ x s σ k)]

end IndexSets

section Constants

/-- Single index-`i` term in the definition of `muConst`. -/
noncomputable def muTerm (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) (i : ℕ) : ℝ :=
  σMin ^ ((-(i : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) - (i : ℝ) + 1))) *
    (((M₀ i / ς + M₁ i) * ((p + 1).factorial : ℝ)) / (i.factorial : ℝ)) ^
      ((1 : ℝ) / ((p : ℝ) - (i : ℝ) + 1))

theorem muTerm_def (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) (i : ℕ) :
    muTerm p σMin ς M₀ M₁ i =
      σMin ^ ((-(i : ℝ) + 1) / ((p : ℝ) * ((p : ℝ) - (i : ℝ) + 1))) *
        (((M₀ i / ς + M₁ i) * ((p + 1).factorial : ℝ)) / (i.factorial : ℝ)) ^
          ((1 : ℝ) / ((p : ℝ) - (i : ℝ) + 1)) := by
  unfold muTerm; rfl

/-- Step-length upper-bound constant `μ` governing subproblem steps under lower-bounded
directional tensors. -/
noncomputable def muConst (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) : ℝ :=
  let base := ((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ))
  2 * (insert base ((Finset.Icc 2 p).image (muTerm p σMin ς M₀ M₁))).max'
    (Finset.insert_nonempty _ _)

theorem muConst_def (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) :
    muConst p σMin ς M₀ M₁ =
      2 * (insert (((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ)))
        ((Finset.Icc 2 p).image (muTerm p σMin ς M₀ M₁))).max'
        (Finset.insert_nonempty _ _) := by
  unfold muConst; rfl

theorem two_mul_factorial_rpow_le_muConst (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) :
    2 * ((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ muConst p σMin ς M₀ M₁ := by
  rw [muConst_def]
  exact mul_le_mul_of_nonneg_left (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) (by norm_num)

theorem two_mul_muTerm_le_muConst (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) {i : ℕ}
    (hi : i ∈ Finset.Icc 2 p) :
    2 * muTerm p σMin ς M₀ M₁ i ≤ muConst p σMin ς M₀ M₁ := by
  rw [muConst_def]
  exact mul_le_mul_of_nonneg_left
    (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))) (by norm_num)

theorem muConst_pos (p : ℕ) (σMin ς : ℝ) (M₀ M₁ : ℕ → ℝ) : 0 < muConst p σMin ς M₀ M₁ := by
  have hbase : 0 < ((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ)) :=
    Real.rpow_pos_of_pos (by positivity) _
  linarith [two_mul_factorial_rpow_le_muConst p σMin ς M₀ M₁]

/-- Upper bound `σ_max` on the regularization parameter sequence `{σ_k}`. -/
noncomputable def sigmaMax (p : ℕ) (σ₀ σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ : ℝ)
    (M₀ M₁ : ℕ → ℝ) : ℝ :=
  let μ := muConst p σMin ς M₀ M₁
  let L := L₀ / ς + L₁
  γ₃ * max σ₀ (max (L / ϑ) (max (L / κθ) (max (μ ^ p / δ ^ p) (L / (1 - η₂)))))

theorem sigmaMax_def (p : ℕ) (σ₀ σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ : ℝ) (M₀ M₁ : ℕ → ℝ) :
    sigmaMax p σ₀ σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ =
      γ₃ * max σ₀ (max ((L₀ / ς + L₁) / ϑ) (max ((L₀ / ς + L₁) / κθ)
        (max (muConst p σMin ς M₀ M₁ ^ p / δ ^ p) ((L₀ / ς + L₁) / (1 - η₂))))) := by
  unfold sigmaMax; rfl

theorem sigmaMax_pos (p : ℕ) {σ₀ σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ : ℝ}
    (hσ₀ : 0 < σ₀) (hγ₃ : 1 < γ₃) (M₀ M₁ : ℕ → ℝ) :
    0 < sigmaMax p σ₀ σMin ϑ ς κθ γ₃ η₂ L₀ L₁ δ M₀ M₁ := by
  rw [sigmaMax_def]
  exact mul_pos (by linarith) (lt_of_lt_of_le hσ₀ (le_max_left _ _))

/-- Ratio growth constant `κ_up = κ_upgrad * μ ^ p`. -/
noncomputable def kappaUp (p : ℕ) (σMin ϑ ς θ₁ : ℝ) (M₀ M₁ : ℕ → ℝ) : ℝ :=
  kappaUpgrad p ϑ θ₁ * muConst p σMin ς M₀ M₁ ^ p

theorem kappaUp_def (p : ℕ) (σMin ϑ ς θ₁ : ℝ) (M₀ M₁ : ℕ → ℝ) :
    kappaUp p σMin ϑ ς θ₁ M₀ M₁ = kappaUpgrad p ϑ θ₁ * muConst p σMin ς M₀ M₁ ^ p := by
  unfold kappaUp; rfl

/-- Universal lower bound `κ_up ≥ 8` for all valid `p ≥ 1, ϑ ≥ 1, θ₁ ≥ 1`. -/
theorem eight_le_kappaUp {p : ℕ} (hp : 1 ≤ p) (σMin ς : ℝ) {ϑ θ₁ : ℝ}
    (hϑ : 1 ≤ ϑ) (hθ : 1 ≤ θ₁) (M₀ M₁ : ℕ → ℝ) :
    8 ≤ kappaUp p σMin ϑ ς θ₁ M₀ M₁ := by
  rw [kappaUp_def, kappaUpgrad_def]
  have hμ : 2 * ((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ)) ≤ muConst p σMin ς M₀ M₁ :=
    two_mul_factorial_rpow_le_muConst p σMin ς M₀ M₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hμp : 2 ^ p * ((p + 1).factorial : ℝ) ≤ muConst p σMin ς M₀ M₁ ^ p := by
    have hpow := pow_le_pow_left₀ (by positivity) hμ p
    rw [mul_pow, ← Real.rpow_natCast (((p + 1).factorial : ℝ) ^ ((1 : ℝ) / (p : ℝ))) p,
      ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have h1 : (2 : ℝ) / (p.factorial : ℝ) ≤ (ϑ + θ₁) / (p.factorial : ℝ) :=
    div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have h2 : (2 : ℝ) / (p.factorial : ℝ) * (2 ^ p * ((p + 1).factorial : ℝ)) =
      2 ^ (p + 1) * ((p : ℝ) + 1) := by
    rw [Nat.factorial_succ, pow_succ']; push_cast
    have hpf : (p.factorial : ℝ) ≠ 0 := by positivity
    field_simp [hpf]
  have h3 : (8 : ℝ) ≤ 2 ^ (p + 1) * ((p : ℝ) + 1) := by
    have hp2 : (2 : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ p + 1)
    have hpow2 : (4 : ℝ) ≤ (2 : ℝ) ^ (p + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (p + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    nlinarith
  calc (8 : ℝ) ≤ 2 ^ (p + 1) * ((p : ℝ) + 1) := h3
    _ = (2 : ℝ) / (p.factorial : ℝ) * (2 ^ p * ((p + 1).factorial : ℝ)) := h2.symm
    _ ≤ (ϑ + θ₁) / (p.factorial : ℝ) * muConst p σMin ς M₀ M₁ ^ p :=
        mul_le_mul h1 hμp (by positivity) (by positivity)

/-- Nonconvex complexity constant `κ_★`. -/
noncomputable def kappaStar (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fLow : ℝ) : ℝ :=
  ((p + 1).factorial : ℝ) * (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
    σMaxVal ^ ((1 : ℝ) / (p : ℝ)) * (f₀ - fLow) / (η₁ * ς)

theorem kappaStar_def (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fLow : ℝ) :
    kappaStar p κθ θ₁ η₁ ς σMaxVal f₀ fLow =
      ((p + 1).factorial : ℝ) * (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
        σMaxVal ^ ((1 : ℝ) / (p : ℝ)) * (f₀ - fLow) / (η₁ * ς) := by
  unfold kappaStar; rfl

/-- Specialized nonconvex complexity constant `κ_{★,2}` for `p = 2`. -/
noncomputable def kappaStarTwo (κθ θ₁ η₁ ς σMaxVal f₀ fLow : ℝ) : ℝ :=
  12 * Real.sqrt 2 * kappaSup 2 κθ θ₁ ^ ((3 : ℝ) / 2) * Real.sqrt σMaxVal * (f₀ - fLow) /
    (η₁ * ς)

theorem kappaStarTwo_def (κθ θ₁ η₁ ς σMaxVal f₀ fLow : ℝ) :
    kappaStarTwo κθ θ₁ η₁ ς σMaxVal f₀ fLow =
      12 * Real.sqrt 2 * kappaSup 2 κθ θ₁ ^ ((3 : ℝ) / 2) * Real.sqrt σMaxVal * (f₀ - fLow) /
        (η₁ * ς) := by
  unfold kappaStarTwo; rfl

/-- Equality `kappaStar 2 ... = kappaStarTwo ...` for `p = 2`. -/
theorem kappaStar_two_eq (κθ θ₁ η₁ ς σMaxVal f₀ fLow : ℝ) (hκ : 1 ≤ κθ) (hθ : 1 ≤ θ₁) :
    kappaStar 2 κθ θ₁ η₁ ς σMaxVal f₀ fLow = kappaStarTwo κθ θ₁ η₁ ς σMaxVal f₀ fLow := by
  rw [kappaStar_def, kappaStarTwo_def]
  have hks : 0 ≤ kappaSup 2 κθ θ₁ := (kappaSup_pos 2 hκ hθ).le
  have h2pow : (2 : ℝ) ^ ((3 : ℝ) / 2) = 2 * Real.sqrt 2 := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [show ((2 : ℕ) + 1).factorial = 6 by decide, Nat.cast_ofNat,
    show (((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) = (3 : ℝ) / 2 by norm_num,
    show (1 : ℝ) / ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 by norm_num,
    Real.mul_rpow (by norm_num) hks, h2pow, ← Real.sqrt_eq_rpow]
  ring

/-- Repaired convex complexity constant incorporating the missing `κ_C⁻¹` dependence on `D` and
`σ_max` in the small-gradient regime. -/
noncomputable def kappaStarConvex (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fStar D : ℝ) : ℝ :=
  (((p + 1).factorial : ℝ) * (f₀ - fStar) * (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
      σMaxVal ^ ((1 : ℝ) / (p : ℝ)) +
    (p : ℝ) * ((p + 1).factorial : ℝ) * (2 * D * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
      (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ)) + η₁ * ς) / (η₁ * ς)

theorem kappaStarConvex_def (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fStar D : ℝ) :
    kappaStarConvex p κθ θ₁ η₁ ς σMaxVal f₀ fStar D =
      (((p + 1).factorial : ℝ) * (f₀ - fStar) *
          (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) +
        (p : ℝ) * ((p + 1).factorial : ℝ) *
          (2 * D * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
          (ς * σMaxVal) ^ ((1 : ℝ) / (p : ℝ)) + η₁ * ς) / (η₁ * ς) := by
  unfold kappaStarConvex; rfl

/-- Literal source constant `κ_{★,convex}` as written in the preprint (used to state the
discrepancy counterexample in `Counterexamples`). -/
noncomputable def kappaStarConvexSource (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fStar : ℝ) : ℝ :=
  (((p + 1).factorial : ℝ) * (f₀ - fStar) * (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) *
      σMaxVal ^ ((1 : ℝ) / (p : ℝ)) +
    (p : ℝ) * η₁ * ς * (f₀ - fStar) ^ ((1 : ℝ) / (p : ℝ)) + η₁) / (η₁ * ς)

theorem kappaStarConvexSource_def (p : ℕ) (κθ θ₁ η₁ ς σMaxVal f₀ fStar : ℝ) :
    kappaStarConvexSource p κθ θ₁ η₁ ς σMaxVal f₀ fStar =
      (((p + 1).factorial : ℝ) * (f₀ - fStar) *
          (2 * kappaSup p κθ θ₁) ^ (((p : ℝ) + 1) / (p : ℝ)) * σMaxVal ^ ((1 : ℝ) / (p : ℝ)) +
        (p : ℝ) * η₁ * ς * (f₀ - fStar) ^ ((1 : ℝ) / (p : ℝ)) + η₁) / (η₁ * ς) := by
  unfold kappaStarConvexSource; rfl

end Constants

end Papers.arxiv_2606_30225

end
