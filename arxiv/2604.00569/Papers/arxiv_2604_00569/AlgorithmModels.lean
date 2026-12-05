module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zhuoqing Zheng, Junshan Yin, Shaofu Yang, and
Xuyang Wu, "An Accelerated Proximal Bundle Method with Momentum", arXiv:2604.00569 (v1),
https://arxiv.org/abs/2604.00569v1. Original paper copyright (c) 2026 Zhuoqing Zheng, Junshan Yin,
Shaofu Yang, and Xuyang Wu, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import PaperLib.Optimization.FirstOrder.Smoothness

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous

/-!
# Accelerated Proximal Bundle Method: Smoothness, Proximal Steps, and Dynamics

This module formalizes the problem setup, Euclidean smoothness and strong convexity definitions,
proximal bundle subproblem operators, Nesterov momentum growth, and AGD / APBM trajectory
dynamics from Sections I, II-A, III (momentum lower bound), and Appendix B (`\eqref{eq:Lk}`) of
`arXiv:2604.00569v1` on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`).

## Main declarations

* `Papers.arxiv_2604_00569.IsLSmooth`, `Papers.arxiv_2604_00569.IsStronglyConvexGrad`,
  `Papers.arxiv_2604_00569.add_inner_gradient_le_of_convexOn`,
  `Papers.arxiv_2604_00569.convexOn_affine_anchor`: Euclidean $L$-smoothness, $\mu$-strong
  convexity via gradient monotonicity, bridges to `TauCeti.HasLipschitzGrad` and
  `StrongConvexOn`, and first-order convex minorant inequalities.
* `Papers.arxiv_2604_00569.proxBundleObj`, `Papers.arxiv_2604_00569.proxStepObj`,
  `Papers.arxiv_2604_00569.proxBundleStep`, `Papers.arxiv_2604_00569.pbmStep`,
  `Papers.arxiv_2604_00569.isMinOn_proxBundleStep`,
  `Papers.arxiv_2604_00569.isMinOn_proxBundleObj_iff_eq_proxBundleStep`,
  `Papers.arxiv_2604_00569.proxBundleObj_sub_le_neg_half_norm_sq`,
  `Papers.arxiv_2604_00569.add_inner_smul_sub_le_of_isMinOn_proxBundleObj`,
  `Papers.arxiv_2604_00569.smul_sub_mem_subdifferential_of_isMinOn_proxBundleObj`: proximal bundle
  subproblem objectives, constructive Hilbert proximal bundle step, unique attainment,
  $L$-strong-convexity quadratic growth, and subgradient optimality.
* `Papers.arxiv_2604_00569.apbmMomentum`,
  `Papers.arxiv_2604_00569.half_add_one_le_apbmMomentum`,
  `Papers.arxiv_2604_00569.half_add_one_le_of_momentum_rec`: Nesterov momentum sequence $t_k$,
  exact bridge to `TauCeti.nesterovWeight`, quadratic identity $t_k^2 = t_{k+1}(t_{k+1} - 1)$, and
  linear growth $t_k \ge (k + 1) / 2$.
* `Papers.arxiv_2604_00569.IsAGDSeq`, `Papers.arxiv_2604_00569.IsAPBMSeq`,
  `Papers.arxiv_2604_00569.agdX`, `Papers.arxiv_2604_00569.agdY`,
  `Papers.arxiv_2604_00569.apbmX`, `Papers.arxiv_2604_00569.apbmY`,
  `Papers.arxiv_2604_00569.proxBundleStep_firstOrderTaylor_eq`,
  `Papers.arxiv_2604_00569.isAPBMSeq_firstOrderTaylor_iff_isAGDSeq`: Accelerated Gradient Descent
  (AGD) and Accelerated Proximal Bundle Method (APBM) trajectory predicates, canonical state
  recursions, and equivalence of APBM under the first-order Taylor model with AGD.

## Source correspondence

Read against `root.tex`:

* Section I (`\eqref{problem}`, lines 100–131): `IsLSmooth`, `IsStronglyConvexGrad`,
  `add_inner_gradient_le_of_convexOn`, `IsLSmooth.sub_le_half_mul_norm_sub_sq_of_isMinOn`
  (`\eqref{eq:result-2}`).
* Section II-A & Algorithm 1 (`\label{sec:algorithms}`, `\eqref{eq:AGD-x}`–`\eqref{eq:AGD-y}`,
  `\eqref{eq:APBM-x}`, `\eqref{eq:Lk}`, lines 134–206, 399–403, 473–476):
  `proxBundleObj`, `proxStepObj`, `proxBundleStep`, `pbmStep`, `isMinOn_proxBundleStep`,
  `isMinOn_proxBundleObj_iff_eq_proxBundleStep`, `proxBundleObj_sub_le_neg_half_norm_sq`,
  `add_inner_smul_sub_le_of_isMinOn_proxBundleObj`,
  `smul_sub_mem_subdifferential_of_isMinOn_proxBundleObj`, `sub_model_le_sub_firstOrderTaylor`,
  `apbmMomentum`, `IsAGDSeq`, `IsAPBMSeq`, `proxBundleStep_firstOrderTaylor_eq`,
  `isAPBMSeq_firstOrderTaylor_iff_isAGDSeq`.
* Section III momentum growth (`\label{lem:tk}`, `\eqref{eq:tk_geq_k+1}`, lines 331–338):
  `half_add_one_le_apbmMomentum`, `half_add_one_le_of_momentum_rec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped RealInnerProductSpace NNReal

namespace Papers.arxiv_2604_00569

/-! ### Euclidean Smoothness, Strong Convexity, and First-Order Minorants -/

section SmoothnessAndConvexity

variable {n : ℕ}

/-- Global $L$-smoothness of $f : \mathbb{R}^n \to \mathbb{R}$: $0 < L$, $f$ is Fréchet
differentiable everywhere, and $\|\nabla f(x) - \nabla f(y)\| \le L \|x - y\|$ for all
$x, y \in \mathbb{R}^n$. -/
def IsLSmooth (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin n), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsLSmooth`. -/
theorem isLSmooth_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLSmooth L f =
      (0 < L ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin n), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) := by rfl

@[simp, grind =]
theorem isLSmooth_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLSmooth L f ↔
      0 < L ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin n), ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := Iff.rfl

/-- Positivity $0 < L$ of the smoothness parameter. -/
theorem IsLSmooth.pos {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) :
    0 < L := hf.1

/-- Global Fréchet differentiability of an $L$-smooth function. -/
theorem IsLSmooth.differentiable {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f) :
    Differentiable ℝ f := hf.2.1

/-- Global $L$-Lipschitz bound on the gradient of an $L$-smooth function. -/
theorem IsLSmooth.norm_gradient_sub_le {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := hf.2.2 x y

/-- Pointwise `HasGradientAt` witness for an $L$-smooth function. -/
theorem IsLSmooth.hasGradientAt {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsLSmooth L f)
    (x : EuclideanSpace ℝ (Fin n)) : HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- Bridge from `Papers.arxiv_2604_00569.IsLSmooth` to coordinate-free
`TauCeti.HasLipschitzGrad`. -/
theorem IsLSmooth.hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) : TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hf.pos.le,
    fun x ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hf.hasGradientAt x),
    hf.norm_gradient_sub_le⟩

/-- Equivalence between `Papers.arxiv_2604_00569.IsLSmooth` and `TauCeti.HasLipschitzGrad` with
positive $L$
and global differentiability. -/
theorem isLSmooth_iff_hasLipschitzGrad {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLSmooth L f ↔ 0 < L ∧ Differentiable ℝ f ∧ TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨fun hf ↦ ⟨hf.pos, hf.differentiable, hf.hasLipschitzGrad⟩,
    fun ⟨hL, hd, hlip⟩ ↦ ⟨hL, hd, hlip.lipschitz⟩⟩

/-- Quadratic descent upper bound $f(x) \le f(y) + \langle \nabla f(y), x - y \rangle +
\frac{L}{2}\|x - y\|^2$ for an $L$-smooth function. -/
theorem IsLSmooth.apply_le_add_inner_gradient_add_half {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) (x y : EuclideanSpace ℝ (Fin n)) :
    f x ≤ f y + ⟪gradient f y, x - y⟫ + L / 2 * ‖x - y‖ ^ 2 :=
  hf.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq y x

/-- First-order stationarity $\nabla f(x^\star) = 0$ at any global minimizer $x^\star$ of an
$L$-smooth function. -/
theorem IsLSmooth.gradient_eq_zero_of_isMinOn {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f univ xStar) :
    gradient f xStar = 0 :=
  hf.hasLipschitzGrad.grad_eq_zero_of_isMin hmin

/-- Quadratic suboptimality upper bound $f(x) - f(x^\star) \le \frac{L}{2}\|x - x^\star\|^2$ at any
global minimizer $x^\star$ of an $L$-smooth function. -/
theorem IsLSmooth.sub_le_half_mul_norm_sub_sq_of_isMinOn {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsLSmooth L f) {xStar : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn f univ xStar)
    (x : EuclideanSpace ℝ (Fin n)) :
    f x - f xStar ≤ L / 2 * ‖x - xStar‖ ^ 2 :=
  hf.hasLipschitzGrad.sub_le_half_mul_norm_sub_sq_of_isMin hmin x

/-- Global $\mu$-strong convexity of a differentiable function $f : \mathbb{R}^n \to \mathbb{R}$
defined via gradient monotonicity: $0 < \mu$, $f$ is Fréchet differentiable everywhere, and
$\mu \|x - y\|^2 \le \langle \nabla f(x) - \nabla f(y), x - y \rangle$ for all
$x, y \in \mathbb{R}^n$. -/
def IsStronglyConvexGrad (μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < μ ∧ Differentiable ℝ f ∧
    ∀ x y : EuclideanSpace ℝ (Fin n), μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsStronglyConvexGrad`. -/
theorem isStronglyConvexGrad_def (μ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStronglyConvexGrad μ f =
      (0 < μ ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin n),
          μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫) := by rfl

@[simp, grind =]
theorem isStronglyConvexGrad_iff {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvexGrad μ f ↔
      0 < μ ∧ Differentiable ℝ f ∧
        ∀ x y : EuclideanSpace ℝ (Fin n),
          μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := Iff.rfl

/-- Positivity $0 < \mu$ of the strong convexity parameter. -/
theorem IsStronglyConvexGrad.pos {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) : 0 < μ := hf.1

/-- Global Fréchet differentiability of a $\mu$-strongly convex differentiable function. -/
theorem IsStronglyConvexGrad.differentiable {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) : Differentiable ℝ f := hf.2.1

/-- Strong monotonicity of the gradient field of a $\mu$-strongly convex differentiable function. -/
theorem IsStronglyConvexGrad.mul_norm_sub_sq_le_inner {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) (x y : EuclideanSpace ℝ (Fin n)) :
    μ * ‖x - y‖ ^ 2 ≤ ⟪gradient f x - gradient f y, x - y⟫ := hf.2.2 x y

/-- Pointwise `HasGradientAt` witness for a $\mu$-strongly convex differentiable function. -/
theorem IsStronglyConvexGrad.hasGradientAt {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt f (gradient f x) x :=
  (hf.differentiable x).hasGradientAt

/-- Equivalence between `Papers.arxiv_2604_00569.IsStronglyConvexGrad` and Mathlib's
`StrongConvexOn` on
`Set.univ` for differentiable functions with $0 < \mu$. -/
theorem isStronglyConvexGrad_iff_strongConvexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStronglyConvexGrad μ f ↔ 0 < μ ∧ Differentiable ℝ f ∧ StrongConvexOn univ μ f := by
  rw [isStronglyConvexGrad_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hd ↦ ?_
  rw [PaperLib.Optimization.FirstOrder.strongConvexOn_iff_inner_sub_le_of_hasGradientAt
    convex_univ (fun z _ ↦ (hd z).hasGradientAt)]
  exact ⟨fun h x _ y _ ↦ h y x, fun h x y ↦ h y (mem_univ y) x (mem_univ x)⟩

/-- Every function satisfying `IsStronglyConvexGrad μ f` satisfies `StrongConvexOn univ μ f`. -/
theorem IsStronglyConvexGrad.strongConvexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) : StrongConvexOn univ μ f :=
  (isStronglyConvexGrad_iff_strongConvexOn.mp hf).2.2

/-- Every function satisfying `IsStronglyConvexGrad μ f` is globally convex on $\mathbb{R}^n$. -/
theorem IsStronglyConvexGrad.convexOn {μ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsStronglyConvexGrad μ f) : ConvexOn ℝ univ f :=
  hf.strongConvexOn.convexOn fun r ↦ by have hμ := hf.pos; positivity

/-- First-order supporting-hyperplane bound $f(y) + \langle \nabla f(y), x - y \rangle \le f(x)$
for a globally convex and differentiable function $f : \mathbb{R}^n \to \mathbb{R}$. -/
theorem add_inner_gradient_le_of_convexOn {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ univ f) (hd : Differentiable ℝ f) (x y : EuclideanSpace ℝ (Fin n)) :
    f y + ⟪gradient f y, x - y⟫ ≤ f x :=
  hf.add_inner_le_of_hasFDerivAt
    (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (hd y).hasGradientAt) x

/-- Every affine function $z \mapsto c + \langle g, z - y_0 \rangle$ on $\mathbb{R}^n$ is globally
convex. -/
theorem convexOn_affine_anchor (c : ℝ) (g y₀ : EuclideanSpace ℝ (Fin n)) :
    ConvexOn ℝ univ (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪g, z - y₀⟫) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hsub : a • x + b • y - y₀ = a • (x - y₀) + b • (y - y₀) := by
    calc a • x + b • y - y₀ = a • x + b • y - (a + b) • y₀ := by rw [hab, one_smul]
      _ = a • (x - y₀) + b • (y - y₀) := by module
  rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

end SmoothnessAndConvexity

/-! ### Proximal Bundle Subproblem, Momentum Sequence, AGD, and APBM -/

section ProximalBundleStep

variable {n : ℕ}

/-- Proximal bundle subproblem objective $\hat{f}(x) + \frac{L}{2}\|x - y^k\|^2$ centered at $y^k$
with regularization parameter $L$. -/
def proxBundleObj (L : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fHat x + L / 2 * ‖x - yk‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.proxBundleObj`. -/
theorem proxBundleObj_def (L : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) :
    proxBundleObj L fHat yk = fun x ↦ fHat x + L / 2 * ‖x - yk‖ ^ 2 := by rfl

@[simp, grind =]
theorem proxBundleObj_apply (L : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) :
    proxBundleObj L fHat yk x = fHat x + L / 2 * ‖x - yk‖ ^ 2 := by rfl

/-- Step-size parameterized proximal bundle objective $\hat{f}(x) + \frac{1}{2\gamma}\|x - y^k\|^2$
with step-size $\gamma$. -/
def proxStepObj (γ : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fHat x + (1 / (2 * γ)) * ‖x - yk‖ ^ 2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.proxStepObj`. -/
theorem proxStepObj_def (γ : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) :
    proxStepObj γ fHat yk = fun x ↦ fHat x + (1 / (2 * γ)) * ‖x - yk‖ ^ 2 := by rfl

@[simp, grind =]
theorem proxStepObj_apply (γ : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk x : EuclideanSpace ℝ (Fin n)) :
    proxStepObj γ fHat yk x = fHat x + (1 / (2 * γ)) * ‖x - yk‖ ^ 2 := by rfl

/-- At step-size $\gamma = 1 / L$ with $L \ne 0$, `proxStepObj` coincides with `proxBundleObj`. -/
theorem proxStepObj_inv_eq_proxBundleObj {L : ℝ} (hL : L ≠ 0)
    (fHat : EuclideanSpace ℝ (Fin n) → ℝ) (yk x : EuclideanSpace ℝ (Fin n)) :
    proxStepObj (1 / L) fHat yk x = proxBundleObj L fHat yk x := by
  rw [proxStepObj_apply, proxBundleObj_apply]
  have hden : 2 * (1 / L) ≠ 0 := mul_ne_zero two_ne_zero (one_div_ne_zero hL)
  have hcoef : 1 / (2 * (1 / L)) = L / 2 :=
    (div_eq_iff hden).mpr <| by
      calc (1 : ℝ) = L * (1 / L) := (mul_one_div_cancel hL).symm
        _ = L / 2 * (2 * (1 / L)) := by ring
  rw [hcoef]

/-- Constructive proximal bundle operator returning the minimizer of
$x \mapsto \hat{f}(x) + \frac{L}{2}\|x - y^k\|^2$ via `TauCeti.proximalMap`. -/
def proxBundleStep (L : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  TauCeti.proximalMap (fun x ↦ (fHat x : EReal)) (Real.toNNReal L)⁻¹ yk

/-- Definitional unfolding of `Papers.arxiv_2604_00569.proxBundleStep`. -/
theorem proxBundleStep_def (L : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (yk : EuclideanSpace ℝ (Fin n)) :
    proxBundleStep L fHat yk =
      TauCeti.proximalMap (fun x ↦ (fHat x : EReal)) (Real.toNNReal L)⁻¹ yk := by rfl

/-- Classical proximal bundle method (PBM) single-step update minimizing
$x \mapsto \hat{f}(x) + \frac{1}{2\gamma}\|x - x^k\|^2$ for step-size $\gamma$. -/
def pbmStep (γ : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  proxBundleStep (1 / γ) fHat xk

/-- Definitional unfolding of `Papers.arxiv_2604_00569.pbmStep`. -/
theorem pbmStep_def (γ : ℝ) (fHat : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk : EuclideanSpace ℝ (Fin n)) :
    pbmStep γ fHat xk = proxBundleStep (1 / γ) fHat xk := by rfl

/-- On $\mathbb{R}^n$, for any $0 < L$ and globally convex $\hat{f}$, `proxBundleStep L fHat yk`
globally minimizes `proxBundleObj L fHat yk` without requiring an explicit continuity assumption. -/
theorem isMinOn_proxBundleStep {L : ℝ} (hL : 0 < L) {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfHat : ConvexOn ℝ univ fHat) (yk : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxBundleObj L fHat yk) univ (proxBundleStep L fHat yk) := by
  have hcont : Continuous fHat := continuousOn_univ.mp (hfHat.continuousOn isOpen_univ)
  have hτ : (0 : ℝ≥0) < Real.toNNReal L := Real.toNNReal_pos.mpr hL
  obtain ⟨hleast, huniq⟩ := TauCeti.isLeast_moreauEnvelope_inv_coe hfHat hcont hτ yk
  have hp_val : proxBundleObj L fHat yk (proxBundleStep L fHat yk) =
      TauCeti.moreauEnvelope (fun z ↦ (fHat z : EReal)) (Real.toNNReal L)⁻¹ yk := by
    simpa [proxBundleObj_apply, proxBundleStep_def, Real.coe_toNNReal L hL.le] using
      (huniq (proxBundleStep L fHat yk)).mpr rfl
  intro x _
  change proxBundleObj L fHat yk (proxBundleStep L fHat yk) ≤ proxBundleObj L fHat yk x
  rw [hp_val]
  exact hleast.2 ⟨x, mem_univ x, by simp [proxBundleObj_apply, Real.coe_toNNReal L hL.le]⟩

/-- Unique global minimizer characterization for `proxBundleObj L fHat yk` when $0 < L$ and
$\hat{f}$ is convex on $\mathbb{R}^n$: $x$ minimizes `proxBundleObj L fHat yk` if and only if
$x = \mathrm{proxBundleStep}(L, \hat{f}, y^k)$. -/
theorem isMinOn_proxBundleObj_iff_eq_proxBundleStep {L : ℝ} (hL : 0 < L)
    {fHat : EuclideanSpace ℝ (Fin n) → ℝ} (hfHat : ConvexOn ℝ univ fHat)
    (yk x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxBundleObj L fHat yk) univ x ↔ x = proxBundleStep L fHat yk := by
  have hcont : Continuous fHat := continuousOn_univ.mp (hfHat.continuousOn isOpen_univ)
  have hτ : (0 : ℝ≥0) < Real.toNNReal L := Real.toNNReal_pos.mpr hL
  obtain ⟨hleast, huniq⟩ := TauCeti.isLeast_moreauEnvelope_inv_coe hfHat hcont hτ yk
  constructor
  · intro hmin
    have hle1 : proxBundleObj L fHat yk x ≤
        proxBundleObj L fHat yk (proxBundleStep L fHat yk) :=
      hmin (mem_univ _)
    have hle2 : TauCeti.moreauEnvelope (fun z ↦ (fHat z : EReal)) (Real.toNNReal L)⁻¹ yk ≤
        proxBundleObj L fHat yk x :=
      hleast.2 ⟨x, mem_univ x, by simp [proxBundleObj_apply, Real.coe_toNNReal L hL.le]⟩
    have hp_val : proxBundleObj L fHat yk (proxBundleStep L fHat yk) =
        TauCeti.moreauEnvelope (fun z ↦ (fHat z : EReal)) (Real.toNNReal L)⁻¹ yk := by
      simpa [proxBundleObj_apply, proxBundleStep_def, Real.coe_toNNReal L hL.le] using
        (huniq (proxBundleStep L fHat yk)).mpr rfl
    have heq : fHat x + (Real.toNNReal L : ℝ) / 2 * ‖x - yk‖ ^ 2 =
        TauCeti.moreauEnvelope (fun z ↦ (fHat z : EReal)) (Real.toNNReal L)⁻¹ yk := by
      rw [Real.coe_toNNReal L hL.le]
      linarith [proxBundleObj_apply L fHat yk x]
    exact (huniq x).mp heq
  · rintro rfl
    exact isMinOn_proxBundleStep hL hfHat yk

/-- For $0 < \gamma$ and globally convex $\hat{f}$, `pbmStep γ fHat xk` globally minimizes
`proxStepObj γ fHat xk`. -/
theorem isMinOn_pbmStep {γ : ℝ} (hγ : 0 < γ) {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfHat : ConvexOn ℝ univ fHat) (xk : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxStepObj γ fHat xk) univ (pbmStep γ fHat xk) := by
  have hinv_pos : 0 < 1 / γ := one_div_pos.mpr hγ
  have hmin := isMinOn_proxBundleStep hinv_pos hfHat xk
  have heq : proxStepObj γ fHat xk = proxBundleObj (1 / γ) fHat xk := by
    ext z
    have h1 : γ = 1 / (1 / γ) := (one_div_one_div γ).symm
    conv_lhs => rw [h1]
    exact proxStepObj_inv_eq_proxBundleObj hinv_pos.ne' fHat xk z
  rwa [heq, pbmStep_def]

/-- Quadratic growth inequality $\phi(x^k) - \phi(x) \le -\frac{L}{2}\|x^k - x\|^2$ at any global
minimizer $x^k$ of $\phi(x) = \hat{f}(x) + \frac{L}{2}\|x - y^k\|^2$ for convex $\hat{f}$. -/
theorem proxBundleObj_sub_le_neg_half_norm_sq {L : ℝ} {fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    (hfHat : ConvexOn ℝ univ fHat) {yk xk : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (proxBundleObj L fHat yk) univ xk) (x : EuclideanSpace ℝ (Fin n)) :
    proxBundleObj L fHat yk xk - proxBundleObj L fHat yk x ≤ -(L / 2) * ‖xk - x‖ ^ 2 := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      (1 - t) * (L / 2 * ‖xk - x‖ ^ 2) ≤
        proxBundleObj L fHat yk x - proxBundleObj L fHat yk xk := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    set zt : EuclideanSpace ℝ (Fin n) := (1 - t) • xk + t • x
    have hconv := hfHat.2 (mem_univ xk) (mem_univ x) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hconv
    have hmin_zt : proxBundleObj L fHat yk xk ≤ proxBundleObj L fHat yk zt := hmin (mem_univ zt)
    have hnorm : ‖zt - yk‖ ^ 2 =
        (1 - t) * ‖xk - yk‖ ^ 2 + t * ‖x - yk‖ ^ 2 - t * (1 - t) * ‖xk - x‖ ^ 2 := by
      have hsub1 : zt - yk = (xk - yk) + t • (x - xk) := by simp only [zt]; module
      have hsub2 : x - yk = (xk - yk) + (x - xk) := by abel
      have hexp1 := norm_add_sq_real (xk - yk) (t • (x - xk))
      have hexp2 := norm_add_sq_real (xk - yk) (x - xk)
      rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow] at hexp1
      rw [hsub1, hexp1, hsub2, hexp2, norm_sub_rev xk x]
      ring
    rw [proxBundleObj_apply, proxBundleObj_apply, hnorm] at hmin_zt
    have hmul : t * ((1 - t) * (L / 2 * ‖xk - x‖ ^ 2)) ≤
        t * (proxBundleObj L fHat yk x - proxBundleObj L fHat yk xk) := by
      rw [proxBundleObj_apply, proxBundleObj_apply]
      linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ (1 - t) * (L / 2 * ‖xk - x‖ ^ 2)) (𝓝[>] 0)
      (𝓝 ((1 - 0) * (L / 2 * ‖xk - x‖ ^ 2))) :=
    ((continuous_const.sub continuous_id).mul continuous_const).continuousWithinAt
  have hbound : (1 - 0) * (L / 2 * ‖xk - x‖ ^ 2) ≤
      proxBundleObj L fHat yk x - proxBundleObj L fHat yk xk :=
    le_of_tendsto hlim hev
  linarith

/-- First-order subgradient optimality inequality
$\hat{f}(x^k) + \langle L(y^k - x^k), x - x^k \rangle \le \hat{f}(x)$ at any global minimizer $x^k$
of `proxBundleObj L fHat yk` for convex $\hat{f}$. -/
theorem add_inner_smul_sub_le_of_isMinOn_proxBundleObj {L : ℝ}
    {fHat : EuclideanSpace ℝ (Fin n) → ℝ} (hfHat : ConvexOn ℝ univ fHat)
    {yk xk : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (proxBundleObj L fHat yk) univ xk)
    (x : EuclideanSpace ℝ (Fin n)) :
    fHat xk + ⟪L • (yk - xk), x - xk⟫ ≤ fHat x := by
  have hqg := proxBundleObj_sub_le_neg_half_norm_sq hfHat hmin x
  rw [proxBundleObj_apply, proxBundleObj_apply] at hqg
  have hpol : ‖x - yk‖ ^ 2 = ‖xk - x‖ ^ 2 - 2 * ⟪yk - xk, x - xk⟫ + ‖xk - yk‖ ^ 2 := by
    rw [show x - yk = (x - xk) - (yk - xk) by abel, norm_sub_sq_real, norm_sub_rev xk x,
      norm_sub_rev yk xk, real_inner_comm (x - xk) (yk - xk)]
  rw [hpol] at hqg
  rw [real_inner_smul_left]
  linarith

/-- Subdifferential optimality $L(y^k - x^k) \in \partial \hat{f}(x^k)$ at any global minimizer
$x^k$ of `proxBundleObj L fHat yk` for convex $\hat{f}$. -/
theorem smul_sub_mem_subdifferential_of_isMinOn_proxBundleObj {L : ℝ}
    {fHat : EuclideanSpace ℝ (Fin n) → ℝ} (hfHat : ConvexOn ℝ univ fHat)
    {yk xk : EuclideanSpace ℝ (Fin n)} (hmin : IsMinOn (proxBundleObj L fHat yk) univ xk) :
    L • (yk - xk) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (fHat z : EReal)) xk := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  intro x
  rw [innerₗ_apply_apply, real_inner_comm]
  exact add_inner_smul_sub_le_of_isMinOn_proxBundleObj hfHat hmin x

/-- Surrogate approximation accuracy sandwich: if $\hat{f}(x) \le f(x)$ and
$f(x^k) + \langle \nabla f(x^k), x - x^k \rangle \le \hat{f}(x)$, then
$0 \le f(x) - \hat{f}(x) \le f(x) - (f(x^k) + \langle \nabla f(x^k), x - x^k \rangle)$. -/
theorem sub_model_le_sub_firstOrderTaylor {f fHat : EuclideanSpace ℝ (Fin n) → ℝ}
    {xk x : EuclideanSpace ℝ (Fin n)} (hminor : fHat x ≤ f x)
    (hmajor : f xk + ⟪gradient f xk, x - xk⟫ ≤ fHat x) :
    0 ≤ f x - fHat x ∧ f x - fHat x ≤ f x - (f xk + ⟪gradient f xk, x - xk⟫) :=
  ⟨sub_nonneg.mpr hminor, by linarith⟩

end ProximalBundleStep

section MomentumSequence

/-- Nesterov momentum sequence $(t_k)_{k \ge 0}$ indexed with $t_0 = 0$, $t_1 = 1$, and
$t_{k+1} = (1 + \sqrt{1 + 4 t_k^2}) / 2$ for $k \ge 0$. -/
def apbmMomentum : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 + Real.sqrt (1 + 4 * apbmMomentum k ^ 2)) / 2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.apbmMomentum`. -/
theorem apbmMomentum_def (k : ℕ) :
    apbmMomentum k =
      Nat.casesOn k 0 (fun m ↦ (1 + Real.sqrt (1 + 4 * apbmMomentum m ^ 2)) / 2) := by
  cases k <;> rfl

@[simp, grind =]
theorem apbmMomentum_zero : apbmMomentum 0 = 0 := by rfl

/-- Recurrence equation $t_{k+1} = (1 + \sqrt{1 + 4 t_k^2}) / 2$ for all $k \in \mathbb{N}$. -/
theorem apbmMomentum_succ (k : ℕ) :
    apbmMomentum (k + 1) = (1 + Real.sqrt (1 + 4 * apbmMomentum k ^ 2)) / 2 := by rfl

@[simp, grind =]
theorem apbmMomentum_one : apbmMomentum 1 = 1 := by
  rw [apbmMomentum_succ, apbmMomentum_zero]
  norm_num

/-- Exact index-shift identification `apbmMomentum (k + 1) = TauCeti.nesterovWeight k` for all
$k \in \mathbb{N}$. -/
theorem apbmMomentum_succ_eq_nesterovWeight (k : ℕ) :
    apbmMomentum (k + 1) = TauCeti.nesterovWeight k := by
  induction k with
  | zero => simp
  | succ k ih => rw [apbmMomentum_succ, ih, TauCeti.nesterovWeight_succ]

/-- For $1 \le k$, `apbmMomentum k = TauCeti.nesterovWeight (k - 1)`. -/
theorem apbmMomentum_eq_nesterovWeight_sub_one {k : ℕ} (hk : 1 ≤ k) :
    apbmMomentum k = TauCeti.nesterovWeight (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact apbmMomentum_succ_eq_nesterovWeight m

/-- Lower bound $1 \le t_k$ for all $k \ge 1$. -/
theorem one_le_apbmMomentum {k : ℕ} (hk : 1 ≤ k) : 1 ≤ apbmMomentum k := by
  rw [apbmMomentum_eq_nesterovWeight_sub_one hk]
  exact TauCeti.one_le_nesterovWeight (k - 1)

/-- Strict positivity $0 < t_k$ for all $k \ge 1$. -/
theorem apbmMomentum_pos {k : ℕ} (hk : 1 ≤ k) : 0 < apbmMomentum k :=
  zero_lt_one.trans_le (one_le_apbmMomentum hk)

/-- Strict monotonicity of `apbmMomentum` on $\mathbb{N}$. -/
theorem apbmMomentum_strictMono : StrictMono apbmMomentum :=
  strictMono_nat_of_lt_succ fun k ↦ by
    cases k with
    | zero => simp
    | succ m =>
      rw [apbmMomentum_succ_eq_nesterovWeight, apbmMomentum_succ_eq_nesterovWeight]
      exact TauCeti.nesterovWeight_strictMono (Nat.lt_succ_self m)

/-- Exact quadratic identity $t_k^2 = t_{k+1}(t_{k+1} - 1)$ for every $k \in \mathbb{N}$. -/
theorem apbmMomentum_sq_eq_mul_sub_one (k : ℕ) :
    apbmMomentum k ^ 2 = apbmMomentum (k + 1) * (apbmMomentum (k + 1) - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [apbmMomentum_succ_eq_nesterovWeight (m + 1), apbmMomentum_succ_eq_nesterovWeight m]
    linarith [TauCeti.nesterovWeight_sq_sub m]

/-- Linear growth lower bound $(k + 1) / 2 \le t_k$ for `apbmMomentum` for every $k \ge 1$. -/
theorem half_add_one_le_apbmMomentum {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) + 1) / 2 ≤ apbmMomentum k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [apbmMomentum_succ_eq_nesterovWeight, Nat.cast_add, Nat.cast_one,
    show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring]
  exact TauCeti.half_add_two_le_nesterovWeight m

/-- Any sequence $t : \mathbb{N} \to \mathbb{R}$ initialized at $t_1 = 1$ and satisfying
$t_{k+1} = (1 + \sqrt{1 + 4 t_k^2}) / 2$ for all $k \ge 1$ agrees with `apbmMomentum` and satisfies
$(k + 1) / 2 \le t_k$ for all $k \ge 1$. -/
theorem half_add_one_le_of_momentum_rec {t : ℕ → ℝ} (ht1 : t 1 = 1)
    (hrec : ∀ k : ℕ, 1 ≤ k → t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2)
    {k : ℕ} (hk : 1 ≤ k) :
    t k = apbmMomentum k ∧ ((k : ℝ) + 1) / 2 ≤ t k := by
  have heq : ∀ m : ℕ, t (m + 1) = apbmMomentum (m + 1) := fun m ↦ by
    induction m with
    | zero => simp [ht1]
    | succ m ih => rw [hrec (m + 1) (Nat.succ_pos m), ih, ← apbmMomentum_succ (m + 1)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hm := heq m
  exact ⟨hm, hm ▸ half_add_one_le_apbmMomentum (Nat.le_add_left 1 m)⟩

end MomentumSequence

/-! ### Accelerated Gradient Descent (AGD) and Accelerated Proximal Bundle Method (APBM) -/

section AGDAndAPBM

variable {n : ℕ}

/-- Trajectory predicate for Nesterov's Accelerated Gradient Descent (AGD) from initial point
$x^0 \in \mathbb{R}^n$ with parameter $L$: $x^0 = x_0$, $y^1 = x_0$, $t_1 = 1$, and for all
$k \ge 1$, $x^k = y^k - \frac{1}{L}\nabla f(y^k)$, $t_{k+1} = \frac{1 + \sqrt{1 + 4t_k^2}}{2}$,
and $y^{k+1} = x^k + \frac{t_k - 1}{t_{k+1}}(x^k - x^{k-1})$. -/
def IsAGDSeq (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) : Prop :=
  x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      x k = y k - (1 / L) • gradient f (y k) ∧
        t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
        y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1))

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsAGDSeq`. -/
theorem isAGDSeq_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) :
    IsAGDSeq L f x₀ x y t =
      (x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          x k = y k - (1 / L) • gradient f (y k) ∧
            t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
            y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1))) := by rfl

@[simp, grind =]
theorem isAGDSeq_iff {L : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} :
    IsAGDSeq L f x₀ x y t ↔
      x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          x k = y k - (1 / L) • gradient f (y k) ∧
            t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
            y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1)) := Iff.rfl

/-- Coupled state recursion `(x^m, y^{m+1})` for AGD starting from `(x₀, x₀)`. -/
def agdState (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | m + 1 =>
    let p := agdState L f x₀ m
    let xNext := p.2 - (1 / L) • gradient f p.2
    (xNext, xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1))

/-- Definitional unfolding of `Papers.arxiv_2604_00569.agdState`. -/
theorem agdState_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) :
    agdState L f x₀ k =
      Nat.casesOn k (x₀, x₀) fun m ↦
        let p := agdState L f x₀ m
        let xNext := p.2 - (1 / L) • gradient f p.2
        (xNext, xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1)) := by
  cases k <;> rfl

/-- Primal iterate sequence $x^k$ of the canonical AGD trajectory from $x_0$. -/
def agdX (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n) :=
  (agdState L f x₀ k).1

/-- Definitional unfolding of `Papers.arxiv_2604_00569.agdX`. -/
theorem agdX_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : agdX L f x₀ k = (agdState L f x₀ k).1 := by rfl

/-- Extrapolated sequence $y^k$ of the canonical AGD trajectory from $x_0$ (with $y^0 = x_0$ and
$y^1 = x_0$). -/
def agdY (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | m + 1 => (agdState L f x₀ m).2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.agdY`. -/
theorem agdY_def (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (k : ℕ) : agdY L f x₀ k = Nat.casesOn k x₀ fun m ↦ (agdState L f x₀ m).2 := by
  cases k <;> rfl

@[simp, grind =]
theorem agdX_zero (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    agdX L f x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem agdY_one (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    agdY L f x₀ 1 = x₀ := by rfl

/-- The canonical AGD sequences `(agdX L f x₀, agdY L f x₀, apbmMomentum)` satisfy `IsAGDSeq`. -/
theorem isAGDSeq_agd (L : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsAGDSeq L f x₀ (agdX L f x₀) (agdY L f x₀) apbmMomentum := by
  refine ⟨rfl, rfl, apbmMomentum_one, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨rfl, apbmMomentum_succ (m + 1), rfl⟩

/-- Trajectory predicate for the Accelerated Proximal Bundle Method (APBM) from initial point
$x^0 \in \mathbb{R}^n$ with parameter $L$ and bundle surrogate sequence $(\hat{f}^k)_{k \ge 1}$:
$x^0 = x_0$, $y^1 = x_0$, $t_1 = 1$, and for all $k \ge 1$, $x^k$ globally minimizes
`proxBundleObj L (fHat k) (y k)`, $t_{k+1} = \frac{1 + \sqrt{1 + 4 t_k^2}}{2}$, and
$y^{k+1} = x^k + \frac{t_k - 1}{t_{k+1}}(x^k - x^{k-1})$. -/
def IsAPBMSeq (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) : Prop :=
  x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
    ∀ k : ℕ, 1 ≤ k →
      IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k) ∧
        t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
        y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1))

/-- Definitional unfolding of `Papers.arxiv_2604_00569.IsAPBMSeq`. -/
theorem isAPBMSeq_def (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) :
    IsAPBMSeq L x₀ fHat x y t =
      (x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k) ∧
            t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
            y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1))) := by rfl

@[simp, grind =]
theorem isAPBMSeq_iff {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ} :
    IsAPBMSeq L x₀ fHat x y t ↔
      x 0 = x₀ ∧ y 1 = x₀ ∧ t 1 = 1 ∧
        ∀ k : ℕ, 1 ≤ k →
          IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k) ∧
            t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 ∧
            y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1)) := Iff.rfl

/-- Initial iterate identity $x^0 = x_0$ along an APBM trajectory. -/
theorem IsAPBMSeq.x_zero {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) : x 0 = x₀ := h.1

/-- Initial extrapolated point identity $y^1 = x_0$ along an APBM trajectory. -/
theorem IsAPBMSeq.y_one {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) : y 1 = x₀ := h.2.1

/-- Initial momentum coefficient $t_1 = 1$ along an APBM trajectory. -/
theorem IsAPBMSeq.t_one {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) : t 1 = 1 := h.2.2.1

/-- Subproblem optimality `IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k)` for $1 \le k$. -/
theorem IsAPBMSeq.isMinOn_x {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) {k : ℕ} (hk : 1 ≤ k) :
    IsMinOn (proxBundleObj L (fHat k) (y k)) univ (x k) := (h.2.2.2 k hk).1

/-- Momentum recurrence for $t_{k+1}$ along an APBM trajectory for $1 \le k$. -/
theorem IsAPBMSeq.t_succ {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) {k : ℕ} (hk : 1 ≤ k) :
    t (k + 1) = (1 + Real.sqrt (1 + 4 * t k ^ 2)) / 2 := (h.2.2.2 k hk).2.1

/-- Extrapolated point update for $y^{k+1}$ along an APBM trajectory for $1 \le k$. -/
theorem IsAPBMSeq.y_succ {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) {k : ℕ} (hk : 1 ≤ k) :
    y (k + 1) = x k + ((t k - 1) / t (k + 1)) • (x k - x (k - 1)) := (h.2.2.2 k hk).2.2

/-- Along any APBM trajectory, the momentum sequence satisfies $t_k = \mathrm{apbmMomentum}(k)$
for all $k \ge 1$. -/
theorem IsAPBMSeq.momentum_eq {L : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {x y : ℕ → EuclideanSpace ℝ (Fin n)} {t : ℕ → ℝ}
    (h : IsAPBMSeq L x₀ fHat x y t) {k : ℕ} (hk : 1 ≤ k) :
    t k = apbmMomentum k :=
  (half_add_one_le_of_momentum_rec h.t_one (fun _ hj ↦ h.t_succ hj) hk).1

/-- Coupled state recursion `(x^m, y^{m+1})` for APBM with a pre-specified surrogate model family
`fHat`. -/
def apbmState (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | m + 1 =>
    let p := apbmState L x₀ fHat m
    let xNext := proxBundleStep L (fHat (m + 1)) p.2
    (xNext, xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1))

/-- Definitional unfolding of `Papers.arxiv_2604_00569.apbmState`. -/
theorem apbmState_def (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    apbmState L x₀ fHat k =
      Nat.casesOn k (x₀, x₀) fun m ↦
        let p := apbmState L x₀ fHat m
        let xNext := proxBundleStep L (fHat (m + 1)) p.2
        (xNext, xNext + ((apbmMomentum (m + 1) - 1) / apbmMomentum (m + 2)) • (xNext - p.1)) := by
  cases k <;> rfl

/-- Primal iterate sequence $x^k$ of the canonical APBM trajectory for surrogate family `fHat`. -/
def apbmX (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (apbmState L x₀ fHat k).1

/-- Definitional unfolding of `Papers.arxiv_2604_00569.apbmX`. -/
theorem apbmX_def (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    apbmX L x₀ fHat k = (apbmState L x₀ fHat k).1 := by rfl

/-- Extrapolated sequence $y^k$ of the canonical APBM trajectory for surrogate family `fHat`. -/
def apbmY (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | m + 1 => (apbmState L x₀ fHat m).2

/-- Definitional unfolding of `Papers.arxiv_2604_00569.apbmY`. -/
theorem apbmY_def (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) (k : ℕ) :
    apbmY L x₀ fHat k = Nat.casesOn k x₀ fun m ↦ (apbmState L x₀ fHat m).2 := by
  cases k <;> rfl

@[simp, grind =]
theorem apbmX_zero (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : apbmX L x₀ fHat 0 = x₀ := by rfl

@[simp, grind =]
theorem apbmY_one (L : ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ) : apbmY L x₀ fHat 1 = x₀ := by rfl

/-- When $0 < L$ and each surrogate $\hat{f}^k$ ($k \ge 1$) is globally convex on $\mathbb{R}^n$,
the canonical trajectory `(apbmX L x₀ fHat, apbmY L x₀ fHat, apbmMomentum)` satisfies
`IsAPBMSeq L x₀ fHat`. -/
theorem isAPBMSeq_apbm {L : ℝ} (hL : 0 < L) (x₀ : EuclideanSpace ℝ (Fin n))
    {fHat : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hfHat : ∀ k : ℕ, 1 ≤ k → ConvexOn ℝ univ (fHat k)) :
    IsAPBMSeq L x₀ fHat (apbmX L x₀ fHat) (apbmY L x₀ fHat) apbmMomentum := by
  refine ⟨rfl, rfl, apbmMomentum_one, fun k hk ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨isMinOn_proxBundleStep hL (hfHat (m + 1) hk) (apbmY L x₀ fHat (m + 1)),
    apbmMomentum_succ (m + 1), rfl⟩

/-- Completion-of-the-square minimizer characterization for the proximal first-order Taylor model:
for $0 < L$, $x$ minimizes $z \mapsto f(y^k) + \langle \nabla f(y^k), z - y^k \rangle +
\frac{L}{2}\|z - y^k\|^2$ if and only if $x = y^k - \frac{1}{L}\nabla f(y^k)$. -/
private lemma isMinOn_proxBundleObj_firstOrderTaylor_iff {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (yk x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (proxBundleObj L (fun z ↦ f yk + ⟪gradient f yk, z - yk⟫) yk) univ x ↔
      x = yk - (1 / L) • gradient f yk := by
  set xStep : EuclideanSpace ℝ (Fin n) := yk - (1 / L) • gradient f yk
  have hL_ne : L ≠ 0 := hL.ne'
  have hdiff_id : ∀ z : EuclideanSpace ℝ (Fin n),
      proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk z -
        proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk xStep =
        L / 2 * ‖z - xStep‖ ^ 2 := fun z ↦ by
    have hz : z - yk = (z - xStep) - (1 / L) • gradient f yk := by simp only [xStep]; abel
    have hx : xStep - yk = -((1 / L) • gradient f yk) := by simp only [xStep]; abel
    have hnorm_z := norm_sub_sq_real (z - xStep) ((1 / L) • gradient f yk)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (one_div_nonneg.mpr hL.le),
      mul_pow, real_inner_comm (gradient f yk) (z - xStep)] at hnorm_z
    simp only [proxBundleObj_apply]
    rw [hz, hx, inner_sub_right, inner_neg_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_neg, norm_smul,
      Real.norm_of_nonneg (one_div_nonneg.mpr hL.le), mul_pow, hnorm_z]
    field_simp [hL_ne]
    ring
  constructor
  · intro hmin
    have hle : proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk x ≤
        proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk xStep :=
      hmin (mem_univ xStep)
    have hsq_nonpos : L / 2 * ‖x - xStep‖ ^ 2 ≤ 0 := by linarith [hdiff_id x]
    have hsq0 : ‖x - xStep‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos (half_pos hL)) (sq_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro rfl z _
    change proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk xStep ≤
      proxBundleObj L (fun w ↦ f yk + ⟪gradient f yk, w - yk⟫) yk z
    have hnn : 0 ≤ L / 2 * ‖z - xStep‖ ^ 2 := mul_nonneg (half_pos hL).le (sq_nonneg _)
    linarith [hdiff_id z]

/-- For $0 < L$, the proximal bundle step on the first-order Taylor model at $y^k$ reduces to the
gradient descent step $y^k - \frac{1}{L}\nabla f(y^k)$. -/
theorem proxBundleStep_firstOrderTaylor_eq {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (yk : EuclideanSpace ℝ (Fin n)) :
    proxBundleStep L (fun z ↦ f yk + ⟪gradient f yk, z - yk⟫) yk =
      yk - (1 / L) • gradient f yk := by
  symm
  rw [← isMinOn_proxBundleObj_iff_eq_proxBundleStep hL
    (convexOn_affine_anchor (f yk) (gradient f yk) yk) yk,
    isMinOn_proxBundleObj_firstOrderTaylor_iff hL f yk]

/-- For $0 < L$, APBM instantiated with the first-order Taylor model
$\hat{f}^k(z) = f(y^k) + \langle \nabla f(y^k), z - y^k \rangle$ is equivalent to AGD. -/
theorem isAPBMSeq_firstOrderTaylor_iff_isAGDSeq {L : ℝ} (hL : 0 < L)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x y : ℕ → EuclideanSpace ℝ (Fin n)) (t : ℕ → ℝ) :
    IsAPBMSeq L x₀ (fun k z ↦ f (y k) + ⟪gradient f (y k), z - y k⟫) x y t ↔
      IsAGDSeq L f x₀ x y t := by
  simp only [isAPBMSeq_iff, isAGDSeq_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun k ↦ imp_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  exact isMinOn_proxBundleObj_firstOrderTaylor_iff hL f (y k) (x k)

end AGDAndAPBM


end Papers.arxiv_2604_00569

end
