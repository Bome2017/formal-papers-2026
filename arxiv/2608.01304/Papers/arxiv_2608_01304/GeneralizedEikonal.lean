module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Liu and Jianliang Qian, "High-order
   WENO-based semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations",
   arXiv:2608.01304 (v1), https://arxiv.org/abs/2608.01304. Dedicated to the public domain
   (2026) under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Static Hamilton–Jacobi and Generalized Eikonal Equations

Formalization of Sections 1 and 2 of Yuan Liu and Jianliang Qian, *High-order WENO-based
semi-implicit Newton-type fast sweeping methods for static Hamilton-Jacobi equations*
(`arXiv:2608.01304v1`), covering the continuous boundary value problem, the generalized and
isotropic Eikonal Hamiltonians in $\mathbb{R}^n$ and $\mathbb{R}^2$, global Lipschitz bounds,
smooth-locus partial derivatives and regularized denominators, Lax–Friedrichs artificial viscosity
parameters, the 2D Lax–Friedrichs numerical Hamiltonian, stencil residuals, and the point-wise
Gauss–Seidel sweeping update.

## Main declarations

* `Papers.arxiv_2608_01304.IsClassicalStaticHJSolutionOn`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam`,
  `Papers.arxiv_2608_01304.isotropicEikonalHam`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_zero_vel`,
  `Papers.arxiv_2608_01304.mul_generalizedEikonalHam_zero_vel`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_zero_vel_eq_zero_iff`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalHam_sub_le`,
  `Papers.arxiv_2608_01304.generalizedEikonal2D`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_fin_two_eq`.
* `Papers.arxiv_2608_01304.abs_generalizedEikonal2D_sub_le_u`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonal2D_sub_le_v`,
  `Papers.arxiv_2608_01304.realSign`,
  `Papers.arxiv_2608_01304.generalizedEikonalDerivU`,
  `Papers.arxiv_2608_01304.generalizedEikonalDerivV`,
  `Papers.arxiv_2608_01304.hasDerivAt_generalizedEikonal2D_u`,
  `Papers.arxiv_2608_01304.hasDerivAt_generalizedEikonal2D_v`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_le`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivV_le`,
  `Papers.arxiv_2608_01304.regEikonalDerivU`, `Papers.arxiv_2608_01304.regEikonalDerivV`,
  `Papers.arxiv_2608_01304.sqrt_sq_add_sq_add_pos`,
  `Papers.arxiv_2608_01304.abs_regEikonalDerivU_le`,
  `Papers.arxiv_2608_01304.abs_regEikonalDerivV_le`,
  `Papers.arxiv_2608_01304.lfViscosityParam`,
  `Papers.arxiv_2608_01304.one_add_abs_lt_lfViscosityParam`,
  `Papers.arxiv_2608_01304.one_add_abs_le_lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_lt_lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_le_lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivV_lt_lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivV_le_lfViscosityParam`.
* `Papers.arxiv_2608_01304.lfNumHam`, `Papers.arxiv_2608_01304.lfNumHam_consistent`,
  `Papers.arxiv_2608_01304.lfNumHam_antitone_uPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_monotone_uMinus`,
  `Papers.arxiv_2608_01304.lfNumHam_antitone_vPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_monotone_vMinus`,
  `Papers.arxiv_2608_01304.lfNumHam_strictAnti_uPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_strictMono_uMinus`,
  `Papers.arxiv_2608_01304.lfNumHam_strictAnti_vPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_strictMono_vMinus`,
  `Papers.arxiv_2608_01304.lfCellStencilResidual`,
  `Papers.arxiv_2608_01304.lfCellStencilResidual_eq_lfNumHam`,
  `Papers.arxiv_2608_01304.lfResidual2D`, `Papers.arxiv_2608_01304.lfResidual2D_eq_lfNumHam`,
  `Papers.arxiv_2608_01304.pointwiseLFUpdate`, `Papers.arxiv_2608_01304.pointwiseLFStep`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_eq_pointwiseLFUpdate`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_eq_self_iff`,
  `Papers.arxiv_2608_01304.pointwiseLFUpdate_mono`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_mono`,
  `Papers.arxiv_2608_01304.lfNumHam_generalizedEikonal2D_strictMono`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_generalizedEikonal2D_mono`.
* `Papers.arxiv_2608_01304.isClassicalStaticHJSolutionOn_generalizedEikonal_witness`,
  `Papers.arxiv_2608_01304.generalizedEikonal_fin3_witness`,
  `Papers.arxiv_2608_01304.not_eq_self_literal_h8_rhs`.

## Source correspondence

`report_staticHJ_arxiv.tex` (Sections 1 and 2):
* `\label{eq1}`: `Papers.arxiv_2608_01304.IsClassicalStaticHJSolutionOn`.
* `\label{geikonal}`: `Papers.arxiv_2608_01304.generalizedEikonalHam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalHam_sub_le`.
* `\label{eikonal}`: `Papers.arxiv_2608_01304.isotropicEikonalHam`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_zero_vel`,
  `Papers.arxiv_2608_01304.mul_generalizedEikonalHam_zero_vel`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_zero_vel_eq_zero_iff`.
* `\label{h1}`: `Papers.arxiv_2608_01304.generalizedEikonal2D`,
  `Papers.arxiv_2608_01304.generalizedEikonalHam_fin_two_eq`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonal2D_sub_le_u`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonal2D_sub_le_v`.
* `\label{h4}`: `Papers.arxiv_2608_01304.lfNumHam`,
  `Papers.arxiv_2608_01304.lfNumHam_consistent`,
  `Papers.arxiv_2608_01304.lfNumHam_antitone_uPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_monotone_uMinus`,
  `Papers.arxiv_2608_01304.lfNumHam_antitone_vPlus`,
  `Papers.arxiv_2608_01304.lfNumHam_monotone_vMinus`.
* Lines 175–181 & `\label{h2}` & line 189: `Papers.arxiv_2608_01304.realSign`,
  `Papers.arxiv_2608_01304.generalizedEikonalDerivU`,
  `Papers.arxiv_2608_01304.generalizedEikonalDerivV`,
  `Papers.arxiv_2608_01304.hasDerivAt_generalizedEikonal2D_u`,
  `Papers.arxiv_2608_01304.hasDerivAt_generalizedEikonal2D_v`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_le`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivV_le`,
  `Papers.arxiv_2608_01304.regEikonalDerivU`, `Papers.arxiv_2608_01304.regEikonalDerivV`,
  `Papers.arxiv_2608_01304.lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivU_lt_lfViscosityParam`,
  `Papers.arxiv_2608_01304.abs_generalizedEikonalDerivV_lt_lfViscosityParam`.
* `\label{h5}`, `\label{5.5}`, `\label{h6}`, `\label{h7}`:
  `Papers.arxiv_2608_01304.lfCellStencilResidual`,
  `Papers.arxiv_2608_01304.lfCellStencilResidual_eq_lfNumHam`,
  `Papers.arxiv_2608_01304.lfResidual2D`, `Papers.arxiv_2608_01304.lfResidual2D_eq_lfNumHam`.
* `\label{h8}`: `Papers.arxiv_2608_01304.pointwiseLFUpdate`,
  `Papers.arxiv_2608_01304.pointwiseLFStep`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_eq_pointwiseLFUpdate`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_eq_self_iff`,
  `Papers.arxiv_2608_01304.pointwiseLFStep_mono`.
-/

@[expose] public section

open scoped Gradient InnerProductSpace

namespace Papers.arxiv_2608_01304

/-! ### 1. Continuous Static Hamilton–Jacobi and Generalized Eikonal Equations -/

section ContinuousStaticHJ

/-- Classical solution predicate for the static Hamilton–Jacobi boundary value problem
$H(\mathbf{x}, \nabla T(\mathbf{x})) = f(\mathbf{x})$ on $\Omega \subseteq \mathbb{R}^n$ with
prescribed boundary values $T(\mathbf{x}) = g(\mathbf{x})$ on $\Gamma \subseteq \Omega$. -/
def IsClassicalStaticHJSolutionOn (n : ℕ) (Ω Γ : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f g T : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Γ ⊆ Ω ∧ (∀ x ∈ Ω, DifferentiableAt ℝ T x ∧ H x (∇ T x) = f x) ∧ ∀ x ∈ Γ, T x = g x
lemma isClassicalStaticHJSolutionOn_def (n : ℕ) (Ω Γ : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f g T : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalStaticHJSolutionOn n Ω Γ H f g T =
      (Γ ⊆ Ω ∧ (∀ x ∈ Ω, DifferentiableAt ℝ T x ∧ H x (∇ T x) = f x) ∧
        ∀ x ∈ Γ, T x = g x) := rfl
@[simp, grind =]
theorem isClassicalStaticHJSolutionOn_iff (n : ℕ) (Ω Γ : Set (EuclideanSpace ℝ (Fin n)))
    (H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f g T : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsClassicalStaticHJSolutionOn n Ω Γ H f g T ↔
      Γ ⊆ Ω ∧ (∀ x ∈ Ω, DifferentiableAt ℝ T x ∧ H x (∇ T x) = f x) ∧
        ∀ x ∈ Γ, T x = g x := Iff.rfl

/-- Inclusion $\Gamma \subseteq \Omega$ extracted from `IsClassicalStaticHJSolutionOn`. -/
theorem IsClassicalStaticHJSolutionOn.subset {n : ℕ} {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f g T : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsClassicalStaticHJSolutionOn n Ω Γ H f g T) : Γ ⊆ Ω := h.1

/-- Pointwise differentiability on $\Omega$ for a classical static HJ solution. -/
theorem IsClassicalStaticHJSolutionOn.differentiableAt {n : ℕ}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f g T : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsClassicalStaticHJSolutionOn n Ω Γ H f g T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : DifferentiableAt ℝ T x :=
  (h.2.1 x hx).1

/-- Pointwise PDE residual equality $H(\mathbf{x}, \nabla T(\mathbf{x})) = f(\mathbf{x})$ on
$\Omega$. -/
theorem IsClassicalStaticHJSolutionOn.eq_rhs {n : ℕ}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f g T : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsClassicalStaticHJSolutionOn n Ω Γ H f g T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) : H x (∇ T x) = f x :=
  (h.2.1 x hx).2

/-- Boundary condition $T(\mathbf{x}) = g(\mathbf{x})$ on $\Gamma$. -/
theorem IsClassicalStaticHJSolutionOn.boundary_eq {n : ℕ}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f g T : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsClassicalStaticHJSolutionOn n Ω Γ H f g T)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Γ) : T x = g x :=
  h.2.2 x hx

/-- Generalized Eikonal Hamiltonian $H(\mathbf{x}, \mathbf{p}) = \|\mathbf{p}\| -
|1 - \langle \mathbf{v}(\mathbf{x}), \mathbf{p}\rangle| / F(\mathbf{x})$ for wave propagation
speed $F$ in a background moving fluid velocity $\mathbf{v}$. -/
noncomputable def generalizedEikonalHam {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖ - |1 - ⟪v x, p⟫_ℝ| / F x
lemma generalizedEikonalHam_def {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) :
    generalizedEikonalHam v F = fun x p ↦ ‖p‖ - |1 - ⟪v x, p⟫_ℝ| / F x := rfl
@[simp, grind =]
lemma generalizedEikonalHam_apply {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n)) :
    generalizedEikonalHam v F x p = ‖p‖ - |1 - ⟪v x, p⟫_ℝ| / F x := rfl

/-- Standard isotropic Eikonal Hamiltonian $H(\mathbf{x}, \mathbf{p}) = \|\mathbf{p}\|$. -/
noncomputable def isotropicEikonalHam {n : ℕ}
    (_x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖
lemma isotropicEikonalHam_def {n : ℕ} :
    (isotropicEikonalHam : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ) =
      fun _ p ↦ ‖p‖ := rfl
@[simp, grind =]
lemma isotropicEikonalHam_apply {n : ℕ} (x p : EuclideanSpace ℝ (Fin n)) :
    isotropicEikonalHam x p = ‖p‖ := rfl

/-- Two-dimensional generalized Eikonal Hamiltonian in gradient coordinates $(u, v)$:
$H(u, v) = \sqrt{u^2 + v^2} - |1 - v_1 u - v_2 v| / F_{\mathrm{val}}$. -/
noncomputable def generalizedEikonal2D (v1 v2 Fval u v : ℝ) : ℝ :=
  √(u ^ 2 + v ^ 2) - |1 - v1 * u - v2 * v| / Fval
lemma generalizedEikonal2D_def (v1 v2 Fval : ℝ) :
    generalizedEikonal2D v1 v2 Fval = fun u v ↦ √(u ^ 2 + v ^ 2) - |1 - v1 * u - v2 * v| / Fval :=
  rfl
@[simp, grind =]
lemma generalizedEikonal2D_apply (v1 v2 Fval u v : ℝ) :
    generalizedEikonal2D v1 v2 Fval u v = √(u ^ 2 + v ^ 2) - |1 - v1 * u - v2 * v| / Fval := rfl

/-- Coordinate symmetry of `generalizedEikonal2D` under swapping $(u, v)$ and $(v_1, v_2)$. -/
theorem generalizedEikonal2D_swap (v1 v2 Fval u v : ℝ) :
    generalizedEikonal2D v1 v2 Fval u v = generalizedEikonal2D v2 v1 Fval v u := by
  simp only [generalizedEikonal2D_apply]
  have h1 : u ^ 2 + v ^ 2 = v ^ 2 + u ^ 2 := by ring
  have h2 : 1 - v1 * u - v2 * v = 1 - v2 * v - v1 * u := by ring
  rw [h1, h2]

/-- Exact equivalence between `generalizedEikonalHam` on `EuclideanSpace ℝ (Fin 2)` and
`generalizedEikonal2D` in coordinates $(p_0, p_1)$. -/
theorem generalizedEikonalHam_fin_two_eq
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x p : EuclideanSpace ℝ (Fin 2)) :
    generalizedEikonalHam v F x p =
      generalizedEikonal2D (v x 0) (v x 1) (F x) (p 0) (p 1) := by
  simp only [generalizedEikonalHam_apply, generalizedEikonal2D_apply]
  have hnorm : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
  have hinner : ⟪v x, p⟫_ℝ = v x 0 * p 0 + v x 1 * p 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hnorm, hinner]
  ring_nf

/-- When the background velocity vanishes at $\mathbf{x}$, the generalized Eikonal Hamiltonian
reduces to $\|\mathbf{p}\| - 1 / F(\mathbf{x})$. -/
theorem generalizedEikonalHam_zero_vel {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n))
    (hv : v x = 0) :
    generalizedEikonalHam v F x p = ‖p‖ - 1 / F x := by
  simp [generalizedEikonalHam_apply, hv]

/-- Form of `generalizedEikonalHam_zero_vel` expressed via `isotropicEikonalHam`. -/
theorem generalizedEikonalHam_zero_vel_eq_isotropic {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n))
    (hv : v x = 0) :
    generalizedEikonalHam v F x p = isotropicEikonalHam x p - 1 / F x := by
  rw [generalizedEikonalHam_zero_vel v F x p hv, isotropicEikonalHam_apply]

/-- Scaled reduction to `isotropicEikonalHam` when $\mathbf{v}(\mathbf{x}) = 0$ and
$F(\mathbf{x}) \neq 0$. -/
theorem mul_generalizedEikonalHam_zero_vel {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n))
    (hv : v x = 0) (hF : F x ≠ 0) :
    F x * generalizedEikonalHam v F x p = F x * isotropicEikonalHam x p - 1 := by
  rw [generalizedEikonalHam_zero_vel_eq_isotropic v F x p hv, mul_sub, mul_div_cancel₀ _ hF]

/-- Zero-level equivalence with the isotropic Eikonal equation $F(\mathbf{x})\|\mathbf{p}\| = 1$
when $\mathbf{v}(\mathbf{x}) = 0$ and $F(\mathbf{x}) \neq 0$. -/
theorem generalizedEikonalHam_zero_vel_eq_zero_iff {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) (x p : EuclideanSpace ℝ (Fin n))
    (hv : v x = 0) (hF : F x ≠ 0) :
    generalizedEikonalHam v F x p = 0 ↔ F x * isotropicEikonalHam x p = 1 := by
  rw [← mul_right_inj' hF, mul_zero, mul_generalizedEikonalHam_zero_vel v F x p hv hF, sub_eq_zero]

/-- Classical static HJ solutions of the generalized Eikonal equation with zero fluid velocity
coincide with classical solutions of the isotropic Eikonal equation with shifted source
$f(\mathbf{x}) + 1 / F(\mathbf{x})$. -/
theorem isClassicalStaticHJSolutionOn_generalizedEikonal_zero_vel_iff {n : ℕ}
    {Ω Γ : Set (EuclideanSpace ℝ (Fin n))}
    {v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {F f g T : EuclideanSpace ℝ (Fin n) → ℝ} (hv : ∀ x ∈ Ω, v x = 0) :
    IsClassicalStaticHJSolutionOn n Ω Γ (generalizedEikonalHam v F) f g T ↔
      IsClassicalStaticHJSolutionOn n Ω Γ isotropicEikonalHam (fun x ↦ f x + 1 / F x) g T := by
  simp only [isClassicalStaticHJSolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall₂_congr fun x hx ↦ and_congr_right fun _ ↦ ?_
  rw [generalizedEikonalHam_zero_vel_eq_isotropic v F x (∇ T x) (hv x hx), sub_eq_iff_eq_add]

/-- Global Lipschitz bound in momentum $\mathbf{p}$ for `generalizedEikonalHam` on
`EuclideanSpace ℝ (Fin n)` whenever $0 < F(\mathbf{x})$. -/
theorem abs_generalizedEikonalHam_sub_le {n : ℕ}
    (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (F : EuclideanSpace ℝ (Fin n) → ℝ) {x p₁ p₂ : EuclideanSpace ℝ (Fin n)}
    (hF : 0 < F x) :
    |generalizedEikonalHam v F x p₁ - generalizedEikonalHam v F x p₂| ≤
      (1 + ‖v x‖ / F x) * ‖p₁ - p₂‖ := by
  simp only [generalizedEikonalHam_apply]
  have h1 : |‖p₁‖ - ‖p₂‖| ≤ ‖p₁ - p₂‖ := abs_norm_sub_norm_le p₁ p₂
  have h2 : |(|1 - ⟪v x, p₁⟫_ℝ| - |1 - ⟪v x, p₂⟫_ℝ|)| / F x ≤ (‖v x‖ / F x) * ‖p₁ - p₂‖ := by
    have hinner : |(|1 - ⟪v x, p₁⟫_ℝ| - |1 - ⟪v x, p₂⟫_ℝ|)| ≤ ‖v x‖ * ‖p₁ - p₂‖ := by
      calc |(|1 - ⟪v x, p₁⟫_ℝ| - |1 - ⟪v x, p₂⟫_ℝ|)|
          ≤ |(1 - ⟪v x, p₁⟫_ℝ) - (1 - ⟪v x, p₂⟫_ℝ)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |⟪v x, p₂ - p₁⟫_ℝ| := by rw [inner_sub_right]; ring_nf
        _ ≤ ‖v x‖ * ‖p₂ - p₁‖ := abs_real_inner_le_norm _ _
        _ = ‖v x‖ * ‖p₁ - p₂‖ := by rw [norm_sub_rev]
    calc |(|1 - ⟪v x, p₁⟫_ℝ| - |1 - ⟪v x, p₂⟫_ℝ|)| / F x
        ≤ (‖v x‖ * ‖p₁ - p₂‖) / F x := div_le_div_of_nonneg_right hinner hF.le
      _ = (‖v x‖ / F x) * ‖p₁ - p₂‖ := by ring
  have h3 : |(|1 - ⟪v x, p₁⟫_ℝ| / F x - |1 - ⟪v x, p₂⟫_ℝ| / F x)| ≤
      (‖v x‖ / F x) * ‖p₁ - p₂‖ := by
    rwa [← sub_div, abs_div, abs_of_pos hF]
  calc |(‖p₁‖ - |1 - ⟪v x, p₁⟫_ℝ| / F x) - (‖p₂‖ - |1 - ⟪v x, p₂⟫_ℝ| / F x)|
      = |(‖p₁‖ - ‖p₂‖) - (|1 - ⟪v x, p₁⟫_ℝ| / F x - |1 - ⟪v x, p₂⟫_ℝ| / F x)| := by ring_nf
    _ ≤ |‖p₁‖ - ‖p₂‖| + |(|1 - ⟪v x, p₁⟫_ℝ| / F x - |1 - ⟪v x, p₂⟫_ℝ| / F x)| :=
        abs_sub _ _
    _ ≤ ‖p₁ - p₂‖ + (‖v x‖ / F x) * ‖p₁ - p₂‖ := add_le_add h1 h3
    _ = (1 + ‖v x‖ / F x) * ‖p₁ - p₂‖ := by ring

end ContinuousStaticHJ

/-! ### 2. Global 2D Lipschitz Bounds, Partial Derivatives, Regularization, and Viscosity -/

section DerivativesAndLipschitz

private lemma abs_sqrt_sq_add_sub_le (a₁ a₂ b : ℝ) :
    |√(a₁ ^ 2 + b ^ 2) - √(a₂ ^ 2 + b ^ 2)| ≤ |a₁ - a₂| := by
  have hhalf : ∀ x y : ℝ, √(x ^ 2 + b ^ 2) ≤ √(y ^ 2 + b ^ 2) + |x - y| := by
    intro x y
    have hy : |y| ≤ √(y ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
    have hx : x ^ 2 ≤ (|y| + |x - y|) ^ 2 := by
      have htri : |x| ≤ |y| + |x - y| := by
        simpa [sub_add_cancel] using abs_add_le y (x - y)
      calc x ^ 2 = |x| ^ 2 := (sq_abs x).symm
        _ ≤ (|y| + |x - y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg x) htri 2
    have hsq : x ^ 2 + b ^ 2 ≤ (√(y ^ 2 + b ^ 2) + |x - y|) ^ 2 := by
      calc x ^ 2 + b ^ 2 ≤ (|y| + |x - y|) ^ 2 + b ^ 2 := by linarith
        _ = |y| ^ 2 + 2 * |y| * |x - y| + |x - y| ^ 2 + b ^ 2 := by ring
        _ = y ^ 2 + b ^ 2 + 2 * |y| * |x - y| + |x - y| ^ 2 := by rw [sq_abs]; ring
        _ ≤ y ^ 2 + b ^ 2 + 2 * √(y ^ 2 + b ^ 2) * |x - y| + |x - y| ^ 2 := by
            have hmul : 2 * |y| * |x - y| ≤ 2 * √(y ^ 2 + b ^ 2) * |x - y| := by
              nlinarith [hy, abs_nonneg (x - y)]
            linarith
        _ = (√(y ^ 2 + b ^ 2)) ^ 2 + 2 * √(y ^ 2 + b ^ 2) * |x - y| + |x - y| ^ 2 := by
            rw [Real.sq_sqrt (by positivity)]
        _ = (√(y ^ 2 + b ^ 2) + |x - y|) ^ 2 := by ring
    calc √(x ^ 2 + b ^ 2) ≤ √((√(y ^ 2 + b ^ 2) + |x - y|) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = √(y ^ 2 + b ^ 2) + |x - y| :=
          Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
  exact abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add'.mpr (hhalf a₁ a₂),
     sub_le_iff_le_add'.mpr (by rw [abs_sub_comm]; exact hhalf a₂ a₁)⟩

/-- Unconditional global Lipschitz bound in $u$ for `generalizedEikonal2D` with denominator
$F_{\mathrm{val}} > 0$ expressed as $1 + |v_1| / F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal2D_sub_le_u_div {v1 v2 Fval u₁ u₂ v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal2D v1 v2 Fval u₁ v - generalizedEikonal2D v1 v2 Fval u₂ v| ≤
      (1 + |v1| / Fval) * |u₁ - u₂| := by
  simp only [generalizedEikonal2D_apply]
  have h1 : |√(u₁ ^ 2 + v ^ 2) - √(u₂ ^ 2 + v ^ 2)| ≤ |u₁ - u₂| :=
    abs_sqrt_sq_add_sub_le u₁ u₂ v
  have h2 : |(|1 - v1 * u₁ - v2 * v| / Fval - |1 - v1 * u₂ - v2 * v| / Fval)| ≤
      (|v1| / Fval) * |u₁ - u₂| := by
    rw [← sub_div, abs_div, abs_of_pos hF]
    have hnum : |(|1 - v1 * u₁ - v2 * v| - |1 - v1 * u₂ - v2 * v|)| ≤ |v1| * |u₁ - u₂| := by
      calc |(|1 - v1 * u₁ - v2 * v| - |1 - v1 * u₂ - v2 * v|)|
          ≤ |(1 - v1 * u₁ - v2 * v) - (1 - v1 * u₂ - v2 * v)| := abs_abs_sub_abs_le_abs_sub _ _
        _ = |v1 * (u₂ - u₁)| := by ring_nf
        _ = |v1| * |u₁ - u₂| := by rw [abs_mul, abs_sub_comm]
    calc |(|1 - v1 * u₁ - v2 * v| - |1 - v1 * u₂ - v2 * v|)| / Fval
        ≤ (|v1| * |u₁ - u₂|) / Fval := div_le_div_of_nonneg_right hnum hF.le
      _ = (|v1| / Fval) * |u₁ - u₂| := by ring
  calc |(√(u₁ ^ 2 + v ^ 2) - |1 - v1 * u₁ - v2 * v| / Fval) -
          (√(u₂ ^ 2 + v ^ 2) - |1 - v1 * u₂ - v2 * v| / Fval)|
      = |(√(u₁ ^ 2 + v ^ 2) - √(u₂ ^ 2 + v ^ 2)) -
          (|1 - v1 * u₁ - v2 * v| / Fval - |1 - v1 * u₂ - v2 * v| / Fval)| := by ring_nf
    _ ≤ |√(u₁ ^ 2 + v ^ 2) - √(u₂ ^ 2 + v ^ 2)| +
          |(|1 - v1 * u₁ - v2 * v| / Fval - |1 - v1 * u₂ - v2 * v| / Fval)| := abs_sub _ _
    _ ≤ |u₁ - u₂| + (|v1| / Fval) * |u₁ - u₂| := add_le_add h1 h2
    _ = (1 + |v1| / Fval) * |u₁ - u₂| := by ring

/-- Unconditional global Lipschitz bound in $u$ for `generalizedEikonal2D` whenever
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal2D_sub_le_u {v1 v2 Fval u₁ u₂ v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal2D v1 v2 Fval u₁ v - generalizedEikonal2D v1 v2 Fval u₂ v| ≤
      (1 + |v1 / Fval|) * |u₁ - u₂| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_generalizedEikonal2D_sub_le_u_div hF

/-- Unconditional global Lipschitz bound in $v$ for `generalizedEikonal2D` with denominator
$F_{\mathrm{val}} > 0$ expressed as $1 + |v_2| / F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal2D_sub_le_v_div {v1 v2 Fval u v₁ v₂ : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal2D v1 v2 Fval u v₁ - generalizedEikonal2D v1 v2 Fval u v₂| ≤
      (1 + |v2| / Fval) * |v₁ - v₂| := by
  rw [generalizedEikonal2D_swap v1 v2 Fval u v₁, generalizedEikonal2D_swap v1 v2 Fval u v₂]
  exact abs_generalizedEikonal2D_sub_le_u_div hF

/-- Unconditional global Lipschitz bound in $v$ for `generalizedEikonal2D` whenever
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonal2D_sub_le_v {v1 v2 Fval u v₁ v₂ : ℝ} (hF : 0 < Fval) :
    |generalizedEikonal2D v1 v2 Fval u v₁ - generalizedEikonal2D v1 v2 Fval u v₂| ≤
      (1 + |v2 / Fval|) * |v₁ - v₂| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_generalizedEikonal2D_sub_le_v_div hF

/-- Real signum function $\mathrm{sgn}(t) \in \{1, -1, 0\}$. -/
noncomputable def realSign (t : ℝ) : ℝ :=
  if 0 < t then 1 else if t < 0 then -1 else 0
lemma realSign_def (t : ℝ) :
    realSign t = if 0 < t then 1 else if t < 0 then -1 else 0 := rfl
@[simp, grind =] lemma realSign_zero : realSign 0 = 0 := by simp [realSign]
/-- Signum evaluates to `1` on strictly positive reals. -/
lemma realSign_of_pos {t : ℝ} (ht : 0 < t) : realSign t = 1 := by simp [realSign, ht]

/-- Signum evaluates to `-1` on strictly negative reals. -/
lemma realSign_of_neg {t : ℝ} (ht : t < 0) : realSign t = -1 := by simp [realSign, ht, ht.not_gt]

/-- Signum has absolute value at most `1`. -/
lemma abs_realSign_le_one (t : ℝ) : |realSign t| ≤ 1 := by
  rw [realSign_def]; split_ifs <;> norm_num

/-- Signum has absolute value `1` on nonzero reals. -/
lemma abs_realSign_eq_one {t : ℝ} (ht : t ≠ 0) : |realSign t| = 1 := by
  rcases ht.lt_or_gt with h | h
  · rw [realSign_of_neg h]; norm_num
  · rw [realSign_of_pos h]; norm_num

/-- Signum is odd: `realSign (-t) = -realSign t`. -/
lemma realSign_neg (t : ℝ) : realSign (-t) = -realSign t := by
  rw [realSign_def, realSign_def]
  rcases lt_trichotomy t 0 with h | rfl | h
  · have hpos : 0 < -t := neg_pos.mpr h; simp [h, hpos, h.not_gt]
  · simp
  · have hneg : -t < 0 := neg_neg_of_pos h; simp [h, hneg, hneg.not_gt]

/-- Formal $u$-partial derivative $\partial H / \partial u$ of the 2D generalized Eikonal
Hamiltonian. -/
noncomputable def generalizedEikonalDerivU (v1 v2 Fval u v : ℝ) : ℝ :=
  u / √(u ^ 2 + v ^ 2) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v)
/-- Formal $v$-partial derivative $\partial H / \partial v$ of the 2D generalized Eikonal
Hamiltonian. -/
noncomputable def generalizedEikonalDerivV (v1 v2 Fval u v : ℝ) : ℝ :=
  v / √(u ^ 2 + v ^ 2) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v)
lemma generalizedEikonalDerivU_def (v1 v2 Fval u v : ℝ) :
    generalizedEikonalDerivU v1 v2 Fval u v =
      u / √(u ^ 2 + v ^ 2) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
lemma generalizedEikonalDerivV_def (v1 v2 Fval u v : ℝ) :
    generalizedEikonalDerivV v1 v2 Fval u v =
      v / √(u ^ 2 + v ^ 2) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
@[simp, grind =] lemma generalizedEikonalDerivU_apply (v1 v2 Fval u v : ℝ) :
    generalizedEikonalDerivU v1 v2 Fval u v =
      u / √(u ^ 2 + v ^ 2) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
@[simp, grind =] lemma generalizedEikonalDerivV_apply (v1 v2 Fval u v : ℝ) :
    generalizedEikonalDerivV v1 v2 Fval u v =
      v / √(u ^ 2 + v ^ 2) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl

/-- Symmetry relating `generalizedEikonalDerivV` and `generalizedEikonalDerivU`. -/
theorem generalizedEikonalDerivV_eq_swap (v1 v2 Fval u v : ℝ) :
    generalizedEikonalDerivV v1 v2 Fval u v = generalizedEikonalDerivU v2 v1 Fval v u := by
  simp only [generalizedEikonalDerivV_apply, generalizedEikonalDerivU_apply]
  have h1 : u ^ 2 + v ^ 2 = v ^ 2 + u ^ 2 := by ring
  have h2 : 1 - v1 * u - v2 * v = 1 - v2 * v - v1 * u := by ring
  rw [h1, h2]

private lemma hasDerivAt_abs_affine_div (a b Fval u : ℝ) (hlin : a - b * u ≠ 0) (hF : Fval ≠ 0) :
    HasDerivAt (fun t ↦ |a - b * t| / Fval) (-(b / Fval) * realSign (a - b * u)) u := by
  let lin : ℝ → ℝ := fun t ↦ a - b * t
  have hlinDeriv : HasDerivAt lin (-b) u := by
    simpa [lin] using ((hasDerivAt_id' u).const_mul b).const_sub a
  have hFconst : HasDerivAt (fun _ : ℝ ↦ Fval) 0 u := hasDerivAt_const u Fval
  rcases hlin.lt_or_gt with hneg | hpos
  · have hev : (fun t ↦ |a - b * t| / Fval) =ᶠ[nhds u] fun t ↦ (-lin t) / Fval := by
      filter_upwards [hlinDeriv.continuousAt.tendsto.eventually (gt_mem_nhds hneg)] with t ht
      rw [abs_of_neg ht]
    have hq : HasDerivAt (fun t ↦ (-lin t) / Fval) ((b * Fval - (-lin u) * 0) / Fval ^ 2) u :=
      (by simpa using hlinDeriv.fun_neg : HasDerivAt (fun t ↦ -lin t) b u).div hFconst hF
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [realSign_of_neg hneg]
    field_simp [hF]
    ring
  · have hev : (fun t ↦ |a - b * t| / Fval) =ᶠ[nhds u] fun t ↦ lin t / Fval := by
      filter_upwards [hlinDeriv.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with t ht
      rw [abs_of_pos ht]
    have hq : HasDerivAt (fun t ↦ lin t / Fval) (((-b) * Fval - lin u * 0) / Fval ^ 2) u :=
      hlinDeriv.div hFconst hF
    refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [realSign_of_pos hpos]
    field_simp [hF]
    ring

/-- On the smooth locus where $u^2 + v^2 > 0$, $1 - v_1 u - v_2 v \neq 0$, and
$F_{\mathrm{val}} \neq 0$, the partial derivative of `generalizedEikonal2D` with respect to $u$
exists and equals `generalizedEikonalDerivU`. -/
theorem hasDerivAt_generalizedEikonal2D_u {v1 v2 Fval u v : ℝ}
    (huv : 0 < u ^ 2 + v ^ 2) (hlin : 1 - v1 * u - v2 * v ≠ 0) (hF : Fval ≠ 0) :
    HasDerivAt (fun t ↦ generalizedEikonal2D v1 v2 Fval t v)
      (generalizedEikonalDerivU v1 v2 Fval u v) u := by
  have hsq : HasDerivAt (fun t ↦ t ^ 2 + v ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (v ^ 2)
  have hsqrt : HasDerivAt (fun t ↦ √(t ^ 2 + v ^ 2)) (u / √(u ^ 2 + v ^ 2)) u := by
    refine (hsq.sqrt huv.ne').congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hlin' : (1 - v2 * v) - v1 * u ≠ 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hlin
  have habs : HasDerivAt (fun t ↦ |(1 - v2 * v) - v1 * t| / Fval)
      (-(v1 / Fval) * realSign ((1 - v2 * v) - v1 * u)) u :=
    hasDerivAt_abs_affine_div (1 - v2 * v) v1 Fval u hlin' hF
  have heq : (fun t ↦ generalizedEikonal2D v1 v2 Fval t v) =
      fun t ↦ √(t ^ 2 + v ^ 2) - |(1 - v2 * v) - v1 * t| / Fval := by
    funext t
    simp only [generalizedEikonal2D_apply]
    have ht : 1 - v1 * t - v2 * v = (1 - v2 * v) - v1 * t := by ring
    rw [ht]
  rw [heq]
  refine (hsqrt.fun_sub habs).congr_deriv ?_
  have hu : (1 - v2 * v) - v1 * u = 1 - v1 * u - v2 * v := by ring
  rw [hu, generalizedEikonalDerivU_apply]
  ring

/-- On the smooth locus where $u^2 + v^2 > 0$, $1 - v_1 u - v_2 v \neq 0$, and
$F_{\mathrm{val}} \neq 0$, the partial derivative of `generalizedEikonal2D` with respect to $v$
exists and equals `generalizedEikonalDerivV`. -/
theorem hasDerivAt_generalizedEikonal2D_v {v1 v2 Fval u v : ℝ}
    (huv : 0 < u ^ 2 + v ^ 2) (hlin : 1 - v1 * u - v2 * v ≠ 0) (hF : Fval ≠ 0) :
    HasDerivAt (fun t ↦ generalizedEikonal2D v1 v2 Fval u t)
      (generalizedEikonalDerivV v1 v2 Fval u v) v := by
  have hfun : (fun t ↦ generalizedEikonal2D v1 v2 Fval u t) =
      fun t ↦ generalizedEikonal2D v2 v1 Fval t u := by
    funext t
    exact generalizedEikonal2D_swap v1 v2 Fval u t
  rw [hfun, generalizedEikonalDerivV_eq_swap]
  have huv' : 0 < v ^ 2 + u ^ 2 := by linarith
  have hlin' : 1 - v2 * v - v1 * u ≠ 0 := by
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hlin
  exact hasDerivAt_generalizedEikonal2D_u huv' hlin' hF

private lemma abs_coord_div_sqrt_le_one (a b : ℝ) : |a / √(a ^ 2 + b ^ 2)| ≤ 1 := by
  by_cases hs : √(a ^ 2 + b ^ 2) = 0
  · simp [hs]
  · have hpos : 0 < √(a ^ 2 + b ^ 2) :=
      lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs)
    have ha : |a| ≤ √(a ^ 2 + b ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact ha

private lemma abs_div_mul_realSign_le {v1 Fval t : ℝ} (hF : 0 < Fval) :
    |(v1 / Fval) * realSign t| ≤ |v1| / Fval := by
  rw [abs_mul, abs_div, abs_of_pos hF]
  exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) hF.le) (abs_realSign_le_one _)

/-- Upper bound $|(\partial H / \partial u)| \le 1 + |v_1| / F_{\mathrm{val}}$ for
`generalizedEikonalDerivU` when $0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivU_le_div {v1 v2 Fval u v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonalDerivU v1 v2 Fval u v| ≤ 1 + |v1| / Fval := by
  rw [generalizedEikonalDerivU_apply]
  exact (abs_add_le _ _).trans (add_le_add (abs_coord_div_sqrt_le_one u v)
    (abs_div_mul_realSign_le hF))

/-- Upper bound $|(\partial H / \partial u)| \le 1 + |v_1 / F_{\mathrm{val}}|$ for
`generalizedEikonalDerivU` when $0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivU_le {v1 v2 Fval u v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonalDerivU v1 v2 Fval u v| ≤ 1 + |v1 / Fval| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_generalizedEikonalDerivU_le_div hF

/-- Upper bound $|(\partial H / \partial v)| \le 1 + |v_2| / F_{\mathrm{val}}$ for
`generalizedEikonalDerivV` when $0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivV_le_div {v1 v2 Fval u v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonalDerivV v1 v2 Fval u v| ≤ 1 + |v2| / Fval := by
  rw [generalizedEikonalDerivV_eq_swap]
  exact abs_generalizedEikonalDerivU_le_div hF

/-- Upper bound $|(\partial H / \partial v)| \le 1 + |v_2 / F_{\mathrm{val}}|$ for
`generalizedEikonalDerivV` when $0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivV_le {v1 v2 Fval u v : ℝ} (hF : 0 < Fval) :
    |generalizedEikonalDerivV v1 v2 Fval u v| ≤ 1 + |v2 / Fval| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_generalizedEikonalDerivV_le_div hF

/-- Regularized $u$-partial derivative avoiding division by zero via $\sqrt{u^2 + v^2} + \delta$.
-/
noncomputable def regEikonalDerivU (δ v1 v2 Fval u v : ℝ) : ℝ :=
  u / (√(u ^ 2 + v ^ 2) + δ) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v)
/-- Regularized $v$-partial derivative avoiding division by zero via $\sqrt{u^2 + v^2} + \delta$.
-/
noncomputable def regEikonalDerivV (δ v1 v2 Fval u v : ℝ) : ℝ :=
  v / (√(u ^ 2 + v ^ 2) + δ) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v)
lemma regEikonalDerivU_def (δ v1 v2 Fval u v : ℝ) :
    regEikonalDerivU δ v1 v2 Fval u v =
      u / (√(u ^ 2 + v ^ 2) + δ) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
lemma regEikonalDerivV_def (δ v1 v2 Fval u v : ℝ) :
    regEikonalDerivV δ v1 v2 Fval u v =
      v / (√(u ^ 2 + v ^ 2) + δ) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
@[simp, grind =] lemma regEikonalDerivU_apply (δ v1 v2 Fval u v : ℝ) :
    regEikonalDerivU δ v1 v2 Fval u v =
      u / (√(u ^ 2 + v ^ 2) + δ) + (v1 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl
@[simp, grind =] lemma regEikonalDerivV_apply (δ v1 v2 Fval u v : ℝ) :
    regEikonalDerivV δ v1 v2 Fval u v =
      v / (√(u ^ 2 + v ^ 2) + δ) + (v2 / Fval) * realSign (1 - v1 * u - v2 * v) := rfl

/-- Symmetry relating `regEikonalDerivV` and `regEikonalDerivU`. -/
theorem regEikonalDerivV_eq_swap (δ v1 v2 Fval u v : ℝ) :
    regEikonalDerivV δ v1 v2 Fval u v = regEikonalDerivU δ v2 v1 Fval v u := by
  simp only [regEikonalDerivV_apply, regEikonalDerivU_apply]
  have h1 : u ^ 2 + v ^ 2 = v ^ 2 + u ^ 2 := by ring
  have h2 : 1 - v1 * u - v2 * v = 1 - v2 * v - v1 * u := by ring
  rw [h1, h2]

/-- Strict positivity of the regularized denominator $\sqrt{u^2 + v^2} + \delta$ whenever
$0 < \delta$. -/
theorem sqrt_sq_add_sq_add_pos {δ : ℝ} (hδ : 0 < δ) (u v : ℝ) :
    0 < √(u ^ 2 + v ^ 2) + δ :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hδ

/-- Upper bound on `regEikonalDerivU` expressed with denominator $F_{\mathrm{val}} > 0$. -/
theorem abs_regEikonalDerivU_le_div {δ v1 v2 Fval u v : ℝ} (hδ : 0 < δ) (hF : 0 < Fval) :
    |regEikonalDerivU δ v1 v2 Fval u v| ≤ 1 + |v1| / Fval := by
  rw [regEikonalDerivU_apply]
  have hden : 0 < √(u ^ 2 + v ^ 2) + δ := sqrt_sq_add_sq_add_pos hδ u v
  have h1 : |u / (√(u ^ 2 + v ^ 2) + δ)| ≤ 1 := by
    have hu : |u| ≤ √(u ^ 2 + v ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg v])
    rw [abs_div, abs_of_pos hden, div_le_one hden]
    linarith
  exact (abs_add_le _ _).trans (add_le_add h1 (abs_div_mul_realSign_le hF))

/-- Upper bound $|(\mathrm{regEikonalDerivU})| \le 1 + |v_1 / F_{\mathrm{val}}|$ whenever
$0 < \delta$ and $0 < F_{\mathrm{val}}$. -/
theorem abs_regEikonalDerivU_le {δ v1 v2 Fval u v : ℝ} (hδ : 0 < δ) (hF : 0 < Fval) :
    |regEikonalDerivU δ v1 v2 Fval u v| ≤ 1 + |v1 / Fval| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_regEikonalDerivU_le_div hδ hF

/-- Upper bound on `regEikonalDerivV` expressed with denominator $F_{\mathrm{val}} > 0$. -/
theorem abs_regEikonalDerivV_le_div {δ v1 v2 Fval u v : ℝ} (hδ : 0 < δ) (hF : 0 < Fval) :
    |regEikonalDerivV δ v1 v2 Fval u v| ≤ 1 + |v2| / Fval := by
  rw [regEikonalDerivV_eq_swap]
  exact abs_regEikonalDerivU_le_div hδ hF

/-- Upper bound $|(\mathrm{regEikonalDerivV})| \le 1 + |v_2 / F_{\mathrm{val}}|$ whenever
$0 < \delta$ and $0 < F_{\mathrm{val}}$. -/
theorem abs_regEikonalDerivV_le {δ v1 v2 Fval u v : ℝ} (hδ : 0 < δ) (hF : 0 < Fval) :
    |regEikonalDerivV δ v1 v2 Fval u v| ≤ 1 + |v2 / Fval| := by
  rw [abs_div, abs_of_pos hF]
  exact abs_regEikonalDerivV_le_div hδ hF

/-- Lax–Friedrichs artificial viscosity parameter $\alpha(1 + \mathrm{bound})$. -/
def lfViscosityParam (α bound : ℝ) : ℝ := α * (1 + bound)
lemma lfViscosityParam_def (α bound : ℝ) : lfViscosityParam α bound = α * (1 + bound) := rfl
@[simp, grind =]
lemma lfViscosityParam_apply (α bound : ℝ) : lfViscosityParam α bound = α * (1 + bound) := rfl

/-- Strict domination of $1 + |v_1 / F_{\mathrm{val}}|$ by `lfViscosityParam α bound` whenever
$1 < \alpha$, $0 \le \mathrm{bound}$, and $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}$. -/
theorem one_add_abs_lt_lfViscosityParam {α v1 Fval bound : ℝ}
    (hα : 1 < α) (hb0 : 0 ≤ bound) (hbound : |v1 / Fval| ≤ bound) :
    1 + |v1 / Fval| < lfViscosityParam α bound := by
  rw [lfViscosityParam_apply]
  have h1 : 1 + |v1 / Fval| ≤ 1 + bound := add_le_add le_rfl hbound
  have h2 : 1 + bound < α * (1 + bound) := by
    have hpos : 0 < 1 + bound := add_pos_of_pos_of_nonneg one_pos hb0
    simpa only [one_mul] using mul_lt_mul_of_pos_right hα hpos
  exact h1.trans_lt h2

/-- Non-strict domination of $1 + |v_1 / F_{\mathrm{val}}|$ by `lfViscosityParam α bound`
whenever $1 \le \alpha$, $0 \le \mathrm{bound}$, and $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}$.
-/
theorem one_add_abs_le_lfViscosityParam {α v1 Fval bound : ℝ}
    (hα : 1 ≤ α) (hb0 : 0 ≤ bound) (hbound : |v1 / Fval| ≤ bound) :
    1 + |v1 / Fval| ≤ lfViscosityParam α bound := by
  rw [lfViscosityParam_apply]
  have h1 : 1 + |v1 / Fval| ≤ 1 + bound := add_le_add le_rfl hbound
  have h2 : 1 + bound ≤ α * (1 + bound) := by
    have hnonneg : 0 ≤ 1 + bound := add_nonneg zero_le_one hb0
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hα hnonneg
  exact h1.trans h2

/-- Strict viscosity domination $|\partial H / \partial u| < \alpha(1 + \mathrm{bound})$ when
$1 < \alpha$, $0 \le \mathrm{bound}$, $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivU_lt_lfViscosityParam {α v1 v2 Fval u v bound : ℝ}
    (hα : 1 < α) (hb0 : 0 ≤ bound) (hbound : |v1 / Fval| ≤ bound) (hF : 0 < Fval) :
    |generalizedEikonalDerivU v1 v2 Fval u v| < lfViscosityParam α bound :=
  (abs_generalizedEikonalDerivU_le hF).trans_lt (one_add_abs_lt_lfViscosityParam hα hb0 hbound)

/-- Non-strict viscosity domination $|\partial H / \partial u| \le \alpha(1 + \mathrm{bound})$
when $1 \le \alpha$, $0 \le \mathrm{bound}$, $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivU_le_lfViscosityParam {α v1 v2 Fval u v bound : ℝ}
    (hα : 1 ≤ α) (hb0 : 0 ≤ bound) (hbound : |v1 / Fval| ≤ bound) (hF : 0 < Fval) :
    |generalizedEikonalDerivU v1 v2 Fval u v| ≤ lfViscosityParam α bound :=
  (abs_generalizedEikonalDerivU_le hF).trans (one_add_abs_le_lfViscosityParam hα hb0 hbound)

/-- Strict viscosity domination $|\partial H / \partial v| < \alpha(1 + \mathrm{bound})$ when
$1 < \alpha$, $0 \le \mathrm{bound}$, $|v_2 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivV_lt_lfViscosityParam {α v1 v2 Fval u v bound : ℝ}
    (hα : 1 < α) (hb0 : 0 ≤ bound) (hbound : |v2 / Fval| ≤ bound) (hF : 0 < Fval) :
    |generalizedEikonalDerivV v1 v2 Fval u v| < lfViscosityParam α bound :=
  (abs_generalizedEikonalDerivV_le hF).trans_lt (one_add_abs_lt_lfViscosityParam hα hb0 hbound)

/-- Non-strict viscosity domination $|\partial H / \partial v| \le \alpha(1 + \mathrm{bound})$
when $1 \le \alpha$, $0 \le \mathrm{bound}$, $|v_2 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_generalizedEikonalDerivV_le_lfViscosityParam {α v1 v2 Fval u v bound : ℝ}
    (hα : 1 ≤ α) (hb0 : 0 ≤ bound) (hbound : |v2 / Fval| ≤ bound) (hF : 0 < Fval) :
    |generalizedEikonalDerivV v1 v2 Fval u v| ≤ lfViscosityParam α bound :=
  (abs_generalizedEikonalDerivV_le hF).trans (one_add_abs_le_lfViscosityParam hα hb0 hbound)

/-- Strict viscosity domination of the regularized derivative `regEikonalDerivU` when $0 < \delta$,
$1 < \alpha$, $0 \le \mathrm{bound}$, $|v_1 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_regEikonalDerivU_lt_lfViscosityParam {δ α v1 v2 Fval u v bound : ℝ}
    (hδ : 0 < δ) (hα : 1 < α) (hb0 : 0 ≤ bound) (hbound : |v1 / Fval| ≤ bound)
    (hF : 0 < Fval) :
    |regEikonalDerivU δ v1 v2 Fval u v| < lfViscosityParam α bound :=
  (abs_regEikonalDerivU_le hδ hF).trans_lt (one_add_abs_lt_lfViscosityParam hα hb0 hbound)

/-- Strict viscosity domination of the regularized derivative `regEikonalDerivV` when $0 < \delta$,
$1 < \alpha$, $0 \le \mathrm{bound}$, $|v_2 / F_{\mathrm{val}}| \le \mathrm{bound}$, and
$0 < F_{\mathrm{val}}$. -/
theorem abs_regEikonalDerivV_lt_lfViscosityParam {δ α v1 v2 Fval u v bound : ℝ}
    (hδ : 0 < δ) (hα : 1 < α) (hb0 : 0 ≤ bound) (hbound : |v2 / Fval| ≤ bound)
    (hF : 0 < Fval) :
    |regEikonalDerivV δ v1 v2 Fval u v| < lfViscosityParam α bound :=
  (abs_regEikonalDerivV_le hδ hF).trans_lt (one_add_abs_lt_lfViscosityParam hα hb0 hbound)

end DerivativesAndLipschitz

/-! ### 3. Lax–Friedrichs Numerical Hamiltonian, 2D Residuals, and Point-Wise Sweeping -/

section LaxFriedrichs2DScheme

/-- Two-dimensional Lax–Friedrichs numerical Hamiltonian:
$\hat{H}^{\mathrm{LF}}(u^+, u^-; v^+, v^-) =
H\bigl(\frac{u^+ + u^-}{2}, \frac{v^+ + v^-}{2}\bigr) -
\alpha^x \frac{u^+ - u^-}{2} - \alpha^y \frac{v^+ - v^-}{2}$. -/
noncomputable def lfNumHam (H : ℝ → ℝ → ℝ) (αx αy uPlus uMinus vPlus vMinus : ℝ) : ℝ :=
  H ((uPlus + uMinus) / 2) ((vPlus + vMinus) / 2) -
    αx * ((uPlus - uMinus) / 2) - αy * ((vPlus - vMinus) / 2)
lemma lfNumHam_def (H : ℝ → ℝ → ℝ) (αx αy : ℝ) :
    lfNumHam H αx αy = fun uPlus uMinus vPlus vMinus ↦
      H ((uPlus + uMinus) / 2) ((vPlus + vMinus) / 2) -
        αx * ((uPlus - uMinus) / 2) - αy * ((vPlus - vMinus) / 2) := rfl
@[simp, grind =]
lemma lfNumHam_apply (H : ℝ → ℝ → ℝ) (αx αy uPlus uMinus vPlus vMinus : ℝ) :
    lfNumHam H αx αy uPlus uMinus vPlus vMinus =
      H ((uPlus + uMinus) / 2) ((vPlus + vMinus) / 2) -
        αx * ((uPlus - uMinus) / 2) - αy * ((vPlus - vMinus) / 2) := rfl

private lemma lfNumHam_swap (H : ℝ → ℝ → ℝ) (αx αy uPlus uMinus vPlus vMinus : ℝ) :
    lfNumHam H αx αy uPlus uMinus vPlus vMinus =
      lfNumHam (fun v u ↦ H u v) αy αx vPlus vMinus uPlus uMinus := by
  simp only [lfNumHam_apply]; ring

/-- Consistency of the Lax–Friedrichs numerical Hamiltonian on identical left/right derivatives:
$\hat{H}^{\mathrm{LF}}(u, u; v, v) = H(u, v)$. -/
theorem lfNumHam_consistent (H : ℝ → ℝ → ℝ) (αx αy u v : ℝ) :
    lfNumHam H αx αy u u v v = H u v := by
  simp only [lfNumHam_apply]
  have hu : (u + u) / 2 = u := by ring
  have hv : (v + v) / 2 = v := by ring
  rw [hu, hv]; ring

/-- Antitonicity of `lfNumHam` in $u^+$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x \le \alpha^x$. -/
theorem lfNumHam_antitone_uPlus {H : ℝ → ℝ → ℝ} {Lx αx αy uMinus vPlus vMinus : ℝ}
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Antitone (fun uPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam_apply]
  have hdiff := hLip ((u₂ + uMinus) / 2) ((u₁ + uMinus) / 2) ((vPlus + vMinus) / 2)
  have havg : (u₂ + uMinus) / 2 - (u₁ + uMinus) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) two_pos.le)] at hdiff
  nlinarith [(abs_le.mp hdiff).2]

/-- Strict antitonicity of `lfNumHam` in $u^+$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x < \alpha^x$. -/
theorem lfNumHam_strictAnti_uPlus {H : ℝ → ℝ → ℝ} {Lx αx αy uMinus vPlus vMinus : ℝ}
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx < αx) :
    StrictAnti (fun uPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam_apply]
  have hdiff := hLip ((u₂ + uMinus) / 2) ((u₁ + uMinus) / 2) ((vPlus + vMinus) / 2)
  have havg : (u₂ + uMinus) / 2 - (u₁ + uMinus) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_pos (div_pos (sub_pos.mpr hu) two_pos)] at hdiff
  nlinarith [(abs_le.mp hdiff).2]

/-- Monotonicity of `lfNumHam` in $u^-$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x \le \alpha^x$. -/
theorem lfNumHam_monotone_uMinus {H : ℝ → ℝ → ℝ} {Lx αx αy uPlus vPlus vMinus : ℝ}
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Monotone (fun uMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam_apply]
  have hdiff := hLip ((uPlus + u₂) / 2) ((uPlus + u₁) / 2) ((vPlus + vMinus) / 2)
  have havg : (uPlus + u₂) / 2 - (uPlus + u₁) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hu) two_pos.le)] at hdiff
  nlinarith [(abs_le.mp hdiff).1]

/-- Strict monotonicity of `lfNumHam` in $u^-$ when $H$ is $L_x$-Lipschitz in its first slot and
$L_x < \alpha^x$. -/
theorem lfNumHam_strictMono_uMinus {H : ℝ → ℝ → ℝ} {Lx αx αy uPlus vPlus vMinus : ℝ}
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx < αx) :
    StrictMono (fun uMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro u₁ u₂ hu; simp only [lfNumHam_apply]
  have hdiff := hLip ((uPlus + u₂) / 2) ((uPlus + u₁) / 2) ((vPlus + vMinus) / 2)
  have havg : (uPlus + u₂) / 2 - (uPlus + u₁) / 2 = (u₂ - u₁) / 2 := by ring
  rw [havg, abs_of_pos (div_pos (sub_pos.mpr hu) two_pos)] at hdiff
  nlinarith [(abs_le.mp hdiff).1]

/-- Antitonicity of `lfNumHam` in $v^+$ when $H$ is $L_y$-Lipschitz in its second slot and
$L_y \le \alpha^y$. -/
theorem lfNumHam_antitone_vPlus {H : ℝ → ℝ → ℝ} {Ly αx αy uPlus uMinus vMinus : ℝ}
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly ≤ αy) :
    Antitone (fun vPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro v₁ v₂ hv; dsimp only; rw [lfNumHam_swap, lfNumHam_swap H _ _ _ _ v₁]
  exact lfNumHam_antitone_uPlus (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hv

/-- Strict antitonicity of `lfNumHam` in $v^+$ when $H$ is $L_y$-Lipschitz in its second slot and
$L_y < \alpha^y$. -/
theorem lfNumHam_strictAnti_vPlus {H : ℝ → ℝ → ℝ} {Ly αx αy uPlus uMinus vMinus : ℝ}
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly < αy) :
    StrictAnti (fun vPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro v₁ v₂ hv; dsimp only; rw [lfNumHam_swap, lfNumHam_swap H _ _ _ _ v₁]
  exact lfNumHam_strictAnti_uPlus (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hv

/-- Monotonicity of `lfNumHam` in $v^-$ when $H$ is $L_y$-Lipschitz in its second slot and
$L_y \le \alpha^y$. -/
theorem lfNumHam_monotone_vMinus {H : ℝ → ℝ → ℝ} {Ly αx αy uPlus uMinus vPlus : ℝ}
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly ≤ αy) :
    Monotone (fun vMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro v₁ v₂ hv; dsimp only; rw [lfNumHam_swap, lfNumHam_swap H _ _ _ _ _ v₂]
  exact lfNumHam_monotone_uMinus (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hv

/-- Strict monotonicity of `lfNumHam` in $v^-$ when $H$ is $L_y$-Lipschitz in its second slot and
$L_y < \alpha^y$. -/
theorem lfNumHam_strictMono_vMinus {H : ℝ → ℝ → ℝ} {Ly αx αy uPlus uMinus vPlus : ℝ}
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly < αy) :
    StrictMono (fun vMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus) := by
  intro v₁ v₂ hv; dsimp only; rw [lfNumHam_swap, lfNumHam_swap H _ _ _ _ _ v₂]
  exact lfNumHam_strictMono_uMinus (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hv

/-- Local 5-point stencil residual $F_{ij}(T)$ in terms of the center value `tC` and
its west/east/south/north neighbors `tW`, `tE`, `tS`, `tN`. -/
noncomputable def lfCellStencilResidual (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tC tW tE tS tN : ℝ) : ℝ :=
  H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) -
    αx * ((tE + tW - 2 * tC) / (2 * Δx)) - αy * ((tN + tS - 2 * tC) / (2 * Δy)) - fVal
lemma lfCellStencilResidual_def (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal : ℝ) :
    lfCellStencilResidual H αx αy Δx Δy fVal = fun tC tW tE tS tN ↦
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) -
        αx * ((tE + tW - 2 * tC) / (2 * Δx)) - αy * ((tN + tS - 2 * tC) / (2 * Δy)) - fVal := rfl
@[simp, grind =]
lemma lfCellStencilResidual_apply (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tC tW tE tS tN : ℝ) :
    lfCellStencilResidual H αx αy Δx Δy fVal tC tW tE tS tN =
      H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) -
        αx * ((tE + tW - 2 * tC) / (2 * Δx)) - αy * ((tN + tS - 2 * tC) / (2 * Δy)) - fVal := rfl

/-- Exact algebraic equivalence between the stencil residual
`lfCellStencilResidual` and `lfNumHam H αx αy uPlus uMinus vPlus vMinus - fVal` whenever
`tW = tC - Δx * uMinus`, `tE = tC + Δx * uPlus`, `tS = tC - Δy * vMinus`,
`tN = tC + Δy * vPlus` (`Δx ≠ 0`, `Δy ≠ 0`). -/
theorem lfCellStencilResidual_eq_lfNumHam (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy fVal tC tW tE tS tN uPlus uMinus vPlus vMinus : ℝ}
    (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (htW : tW = tC - Δx * uMinus) (htE : tE = tC + Δx * uPlus)
    (htS : tS = tC - Δy * vMinus) (htN : tN = tC + Δy * vPlus) :
    lfCellStencilResidual H αx αy Δx Δy fVal tC tW tE tS tN =
      lfNumHam H αx αy uPlus uMinus vPlus vMinus - fVal := by
  simp only [lfCellStencilResidual_apply, lfNumHam_apply, htW, htE, htS, htN]
  have hx1 : (tC + Δx * uPlus - (tC - Δx * uMinus)) / (2 * Δx) = (uPlus + uMinus) / 2 := by
    field_simp [hΔx]; ring
  have hy1 : (tC + Δy * vPlus - (tC - Δy * vMinus)) / (2 * Δy) = (vPlus + vMinus) / 2 := by
    field_simp [hΔy]; ring
  have hx2 : (tC + Δx * uPlus + (tC - Δx * uMinus) - 2 * tC) / (2 * Δx) =
      (uPlus - uMinus) / 2 := by
    field_simp [hΔx]; ring
  have hy2 : (tC + Δy * vPlus + (tC - Δy * vMinus) - 2 * tC) / (2 * Δy) =
      (vPlus - vMinus) / 2 := by
    field_simp [hΔy]; ring
  rw [hx1, hy1, hx2, hy2]

/-- First-order finite-difference instantiation of `lfCellStencilResidual_eq_lfNumHam`:
`lfCellStencilResidual` coincides with `lfNumHam` evaluated at the first-order forward and
backward differences. -/
theorem lfCellStencilResidual_eq_lfNumHam_firstOrder (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy fVal tC tW tE tS tN : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0) :
    lfCellStencilResidual H αx αy Δx Δy fVal tC tW tE tS tN =
      lfNumHam H αx αy ((tE - tC) / Δx) ((tC - tW) / Δx)
        ((tN - tC) / Δy) ((tC - tS) / Δy) - fVal :=
  lfCellStencilResidual_eq_lfNumHam H hΔx hΔy
    (by field_simp [hΔx]; ring) (by field_simp [hΔx]; ring)
    (by field_simp [hΔy]; ring) (by field_simp [hΔy]; ring)

/-- Two-dimensional Lax–Friedrichs discrete residual $F_{ij}(T)$ on an
`M × N` grid `T : Fin M → Fin N → ℝ` at an interior node `(i, j)`. -/
noncomputable def lfResidual2D {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (T f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N) : ℝ :=
  lfCellStencilResidual (H i j) αx αy Δx Δy (f i j) (T i j)
    (T ⟨i.1 - 1, by omega⟩ j) (T ⟨i.1 + 1, hi₁⟩ j)
    (T i ⟨j.1 - 1, by omega⟩) (T i ⟨j.1 + 1, hj₁⟩)
lemma lfResidual2D_def {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (T f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N) :
    lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ =
      lfCellStencilResidual (H i j) αx αy Δx Δy (f i j) (T i j)
        (T ⟨i.1 - 1, by omega⟩ j) (T ⟨i.1 + 1, hi₁⟩ j)
        (T i ⟨j.1 - 1, by omega⟩) (T i ⟨j.1 + 1, hj₁⟩) := rfl
@[simp, grind =]
lemma lfResidual2D_apply {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ) (αx αy Δx Δy : ℝ)
    (T f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N) :
    lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ =
      lfCellStencilResidual (H i j) αx αy Δx Δy (f i j) (T i j)
        (T ⟨i.1 - 1, by omega⟩ j) (T ⟨i.1 + 1, hi₁⟩ j)
        (T i ⟨j.1 - 1, by omega⟩) (T i ⟨j.1 + 1, hj₁⟩) := rfl

/-- Bridge between the Lax–Friedrichs numerical Hamiltonian scheme and 5-point stencil residual
via neighbor reconstruction identities. -/
theorem lfResidual2D_eq_lfNumHam {M N : ℕ} (H : Fin M → Fin N → ℝ → ℝ → ℝ)
    {αx αy Δx Δy uPlus uMinus vPlus vMinus : ℝ} (hΔx : Δx ≠ 0) (hΔy : Δy ≠ 0)
    (T f : Fin M → Fin N → ℝ) (i : Fin M) (j : Fin N)
    (hi₀ : 0 < i.1) (hi₁ : i.1 + 1 < M) (hj₀ : 0 < j.1) (hj₁ : j.1 + 1 < N)
    (htW : T ⟨i.1 - 1, by omega⟩ j = T i j - Δx * uMinus)
    (htE : T ⟨i.1 + 1, hi₁⟩ j = T i j + Δx * uPlus)
    (htS : T i ⟨j.1 - 1, by omega⟩ = T i j - Δy * vMinus)
    (htN : T i ⟨j.1 + 1, hj₁⟩ = T i j + Δy * vPlus) :
    lfResidual2D H αx αy Δx Δy T f i j hi₀ hi₁ hj₀ hj₁ =
      lfNumHam (H i j) αx αy uPlus uMinus vPlus vMinus - f i j :=
  lfCellStencilResidual_eq_lfNumHam (H i j) hΔx hΔy htW htE htS htN

/-- Simplified explicit point-wise Lax–Friedrichs Gauss–Seidel update solving
`lfCellStencilResidual = 0` for the center unknown. -/
noncomputable def pointwiseLFUpdate (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tW tE tS tN : ℝ) : ℝ :=
  (1 / (αx / Δx + αy / Δy)) *
    (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
      αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy)))
lemma pointwiseLFUpdate_def (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal : ℝ) :
    pointwiseLFUpdate H αx αy Δx Δy fVal = fun tW tE tS tN ↦
      (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy))) := rfl
@[simp, grind =]
lemma pointwiseLFUpdate_apply (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tW tE tS tN : ℝ) :
    pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN =
      (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy))) := rfl

/-- Point-wise Gauss–Seidel Lax–Friedrichs sweeping step expressed in residual form
$T^{\mathrm{old}}_{i,j} - (\alpha^x / \Delta x + \alpha^y / \Delta y)^{-1} F_{ij}(T^{\mathrm{old}})$
(with `- 2 * tOld` included inside the diffusive stencil differences). -/
noncomputable def pointwiseLFStep (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) : ℝ :=
  tOld - (1 / (αx / Δx + αy / Δy)) *
    lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN
lemma pointwiseLFStep_def (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal : ℝ) :
    pointwiseLFStep H αx αy Δx Δy fVal = fun tOld tW tE tS tN ↦
      tOld - (1 / (αx / Δx + αy / Δy)) *
        lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN := rfl
@[simp, grind =]
lemma pointwiseLFStep_apply (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN =
      tOld - (1 / (αx / Δx + αy / Δy)) *
        lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN := rfl

/-- Explicit bracket expansion of `pointwiseLFStep` showing the $T^{\mathrm{old}}_{i,j} + \dots$
structure. -/
theorem pointwiseLFStep_eq_add (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tOld tW tE tS tN : ℝ) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN =
      tOld + (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW - 2 * tOld) / (2 * Δx)) +
          αy * ((tN + tS - 2 * tOld) / (2 * Δy))) := by
  simp only [pointwiseLFStep_apply, lfCellStencilResidual_apply]
  ring

private lemma linear_diff_split (a b c d : ℝ) :
    a * ((b - 2 * c) / (2 * d)) = a * (b / (2 * d)) - (a / d) * c := by
  by_cases hd : d = 0
  · simp [hd]
  · field_simp [hd]

/-- Cancellation of $T^{\mathrm{old}}_{i,j}$: whenever $\alpha^x / \Delta x + \alpha^y / \Delta y
\neq 0$, `pointwiseLFStep` coincides with `pointwiseLFUpdate` independently of `tOld`. -/
theorem pointwiseLFStep_eq_pointwiseLFUpdate (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hD : αx / Δx + αy / Δy ≠ 0) (fVal tOld tW tE tS tN : ℝ) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN =
      pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN := by
  rw [pointwiseLFStep_eq_add, pointwiseLFUpdate_apply, linear_diff_split, linear_diff_split]
  set R : ℝ := fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
    αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy))
  have hsplit : fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
      (αx * ((tE + tW) / (2 * Δx)) - αx / Δx * tOld) +
      (αy * ((tN + tS) / (2 * Δy)) - αy / Δy * tOld) =
      R - (αx / Δx + αy / Δy) * tOld := by dsimp only [R]; ring
  rw [hsplit, mul_sub, ← mul_assoc, one_div_mul_cancel hD, one_mul]
  ring

/-- Fixed-point characterization of `pointwiseLFStep`: when
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, `tOld` is fixed by `pointwiseLFStep` if and only
if the stencil residual `lfCellStencilResidual` vanishes at `tOld`. -/
theorem pointwiseLFStep_eq_self_iff (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hD : 0 < αx / Δx + αy / Δy) (fVal tOld tW tE tS tN : ℝ) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN = tOld ↔
      lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN = 0 := by
  rw [pointwiseLFStep_apply, sub_eq_self, mul_eq_zero, or_iff_right (one_div_pos.mpr hD).ne']

/-- Fixed-point characterization of `pointwiseLFUpdate` when
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$. -/
theorem pointwiseLFUpdate_eq_self_iff (H : ℝ → ℝ → ℝ)
    {αx αy Δx Δy : ℝ} (hD : 0 < αx / Δx + αy / Δy) (fVal tOld tW tE tS tN : ℝ) :
    pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN = tOld ↔
      lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN = 0 := by
  rw [← pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne' fVal tOld tW tE tS tN]
  exact pointwiseLFStep_eq_self_iff H hD fVal tOld tW tE tS tN

private lemma lf_lip_abs_le {H : ℝ → ℝ → ℝ} {Lx αx Δx d v : ℝ} (u₁ u₂ : ℝ)
    (hΔx : 0 < Δx) (hLip : ∀ a₁ a₂ b, |H a₁ b - H a₂ b| ≤ Lx * |a₁ - a₂|)
    (hL : Lx ≤ αx) (hd : 0 ≤ d) (hdiff_eq : u₁ - u₂ = d / (2 * Δx)) :
    |H u₁ v - H u₂ v| ≤ αx * (d / (2 * Δx)) := by
  have h1 := hLip u₁ u₂ v
  have hpos : 0 ≤ d / (2 * Δx) := div_nonneg hd (mul_pos two_pos hΔx).le
  rw [hdiff_eq, abs_of_nonneg hpos] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right hL hpos)

private lemma lf_lip_abs_lt {H : ℝ → ℝ → ℝ} {Lx αx Δx d v : ℝ} (u₁ u₂ : ℝ)
    (hΔx : 0 < Δx) (hLip : ∀ a₁ a₂ b, |H a₁ b - H a₂ b| ≤ Lx * |a₁ - a₂|)
    (hL : Lx < αx) (hd : 0 < d) (hdiff_eq : u₁ - u₂ = d / (2 * Δx)) :
    |H u₁ v - H u₂ v| < αx * (d / (2 * Δx)) := by
  have h1 := hLip u₁ u₂ v
  have hpos : 0 < d / (2 * Δx) := div_pos hd (mul_pos two_pos hΔx)
  rw [hdiff_eq, abs_of_pos hpos] at h1
  exact h1.trans_lt (mul_lt_mul_of_pos_right hL hpos)

/-- Monotonicity of `pointwiseLFUpdate` in the western neighbor $t_W$ under $0 < \Delta x$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_x \le \alpha^x$. -/
theorem pointwiseLFUpdate_mono_tW {H : ℝ → ℝ → ℝ} {Lx αx αy Δx Δy fVal tE tS tN : ℝ}
    (hΔx : 0 < Δx) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Monotone (fun tW ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro w₁ w₂ hw; simp only [pointwiseLFUpdate_apply]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hD).le
  have hbd := (abs_le.mp (lf_lip_abs_le ((tE - w₁) / (2 * Δx)) ((tE - w₂) / (2 * Δx))
    hΔx hLip hL (sub_nonneg.mpr hw) (v := (tN - tS) / (2 * Δy))
    (by field_simp [hΔx.ne']; ring))).1
  have hlin : αx * ((tE + w₂) / (2 * Δx)) - αx * ((tE + w₁) / (2 * Δx)) =
      αx * ((w₂ - w₁) / (2 * Δx)) := by field_simp [hΔx.ne']; ring
  linarith

/-- Strict monotonicity of `pointwiseLFUpdate` in the western neighbor $t_W$ under $0 < \Delta x$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_x < \alpha^x$. -/
theorem pointwiseLFUpdate_strictMono_tW {H : ℝ → ℝ → ℝ} {Lx αx αy Δx Δy fVal tE tS tN : ℝ}
    (hΔx : 0 < Δx) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx < αx) :
    StrictMono (fun tW ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro w₁ w₂ hw; simp only [pointwiseLFUpdate_apply]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hD)
  have hbd := (abs_lt.mp (lf_lip_abs_lt ((tE - w₁) / (2 * Δx)) ((tE - w₂) / (2 * Δx))
    hΔx hLip hL (sub_pos.mpr hw) (v := (tN - tS) / (2 * Δy))
    (by field_simp [hΔx.ne']; ring))).1
  have hlin : αx * ((tE + w₂) / (2 * Δx)) - αx * ((tE + w₁) / (2 * Δx)) =
      αx * ((w₂ - w₁) / (2 * Δx)) := by field_simp [hΔx.ne']; ring
  linarith

/-- Monotonicity of `pointwiseLFUpdate` in the eastern neighbor $t_E$ under $0 < \Delta x$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_x \le \alpha^x$. -/
theorem pointwiseLFUpdate_mono_tE {H : ℝ → ℝ → ℝ} {Lx αx αy Δx Δy fVal tW tS tN : ℝ}
    (hΔx : 0 < Δx) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx ≤ αx) :
    Monotone (fun tE ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro e₁ e₂ he; simp only [pointwiseLFUpdate_apply]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr hD).le
  have hbd := (abs_le.mp (lf_lip_abs_le ((e₂ - tW) / (2 * Δx)) ((e₁ - tW) / (2 * Δx))
    hΔx hLip hL (sub_nonneg.mpr he) (v := (tN - tS) / (2 * Δy))
    (by field_simp [hΔx.ne']; ring))).2
  have hlin : αx * ((e₂ + tW) / (2 * Δx)) - αx * ((e₁ + tW) / (2 * Δx)) =
      αx * ((e₂ - e₁) / (2 * Δx)) := by field_simp [hΔx.ne']; ring
  linarith

/-- Strict monotonicity of `pointwiseLFUpdate` in the eastern neighbor $t_E$ under $0 < \Delta x$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_x < \alpha^x$. -/
theorem pointwiseLFUpdate_strictMono_tE {H : ℝ → ℝ → ℝ} {Lx αx αy Δx Δy fVal tW tS tN : ℝ}
    (hΔx : 0 < Δx) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx < αx) :
    StrictMono (fun tE ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro e₁ e₂ he; simp only [pointwiseLFUpdate_apply]
  refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hD)
  have hbd := (abs_lt.mp (lf_lip_abs_lt ((e₂ - tW) / (2 * Δx)) ((e₁ - tW) / (2 * Δx))
    hΔx hLip hL (sub_pos.mpr he) (v := (tN - tS) / (2 * Δy))
    (by field_simp [hΔx.ne']; ring))).2
  have hlin : αx * ((e₂ + tW) / (2 * Δx)) - αx * ((e₁ + tW) / (2 * Δx)) =
      αx * ((e₂ - e₁) / (2 * Δx)) := by field_simp [hΔx.ne']; ring
  linarith

private lemma pointwiseLFUpdate_swap (H : ℝ → ℝ → ℝ) (αx αy Δx Δy fVal tW tE tS tN : ℝ) :
    pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN =
      pointwiseLFUpdate (fun v u ↦ H u v) αy αx Δy Δx fVal tS tN tW tE := by
  simp only [pointwiseLFUpdate_apply]; rw [add_comm (αy / Δy) (αx / Δx)]; ring

/-- Monotonicity of `pointwiseLFUpdate` in the southern neighbor $t_S$ under $0 < \Delta y$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_y \le \alpha^y$. -/
theorem pointwiseLFUpdate_mono_tS {H : ℝ → ℝ → ℝ} {Ly αx αy Δx Δy fVal tW tE tN : ℝ}
    (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly ≤ αy) :
    Monotone (fun tS ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro s₁ s₂ hs; dsimp only
  rw [pointwiseLFUpdate_swap, pointwiseLFUpdate_swap H αx αy Δx Δy fVal tW tE s₂ tN]
  exact pointwiseLFUpdate_mono_tW hΔy (by linarith) (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hs

/-- Strict monotonicity of `pointwiseLFUpdate` in the southern neighbor $t_S$ under $0 < \Delta y$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_y < \alpha^y$. -/
theorem pointwiseLFUpdate_strictMono_tS {H : ℝ → ℝ → ℝ} {Ly αx αy Δx Δy fVal tW tE tN : ℝ}
    (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly < αy) :
    StrictMono (fun tS ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro s₁ s₂ hs; dsimp only
  rw [pointwiseLFUpdate_swap, pointwiseLFUpdate_swap H αx αy Δx Δy fVal tW tE s₂ tN]
  exact pointwiseLFUpdate_strictMono_tW hΔy (by linarith) (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hs

/-- Monotonicity of `pointwiseLFUpdate` in the northern neighbor $t_N$ under $0 < \Delta y$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_y \le \alpha^y$. -/
theorem pointwiseLFUpdate_mono_tN {H : ℝ → ℝ → ℝ} {Ly αx αy Δx Δy fVal tW tE tS : ℝ}
    (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly ≤ αy) :
    Monotone (fun tN ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro n₁ n₂ hn; dsimp only
  rw [pointwiseLFUpdate_swap, pointwiseLFUpdate_swap H αx αy Δx Δy fVal tW tE tS n₂]
  exact pointwiseLFUpdate_mono_tE hΔy (by linarith) (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hn

/-- Strict monotonicity of `pointwiseLFUpdate` in the northern neighbor $t_N$ under $0 < \Delta y$,
$0 < \alpha^x / \Delta x + \alpha^y / \Delta y$, and $L_y < \alpha^y$. -/
theorem pointwiseLFUpdate_strictMono_tN {H : ℝ → ℝ → ℝ} {Ly αx αy Δx Δy fVal tW tE tS : ℝ}
    (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hL : Ly < αy) :
    StrictMono (fun tN ↦ pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN) := by
  intro n₁ n₂ hn; dsimp only
  rw [pointwiseLFUpdate_swap, pointwiseLFUpdate_swap H αx αy Δx Δy fVal tW tE tS n₂]
  exact pointwiseLFUpdate_strictMono_tE hΔy (by linarith) (fun v₁ v₂ u ↦ hLip u v₁ v₂) hL hn

/-- Joint monotonicity of `pointwiseLFUpdate` in all four stencil neighbors `(tW, tE, tS, tN)`. -/
theorem pointwiseLFUpdate_mono {H : ℝ → ℝ → ℝ} {Lx Ly αx αy Δx Δy fVal : ℝ}
    {tW₁ tW₂ tE₁ tE₂ tS₁ tS₂ tN₁ tN₂ : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLipX : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hLx : Lx ≤ αx)
    (hLipY : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hLy : Ly ≤ αy)
    (htW : tW₁ ≤ tW₂) (htE : tE₁ ≤ tE₂) (htS : tS₁ ≤ tS₂) (htN : tN₁ ≤ tN₂) :
    pointwiseLFUpdate H αx αy Δx Δy fVal tW₁ tE₁ tS₁ tN₁ ≤
      pointwiseLFUpdate H αx αy Δx Δy fVal tW₂ tE₂ tS₂ tN₂ :=
  (pointwiseLFUpdate_mono_tW hΔx hD hLipX hLx htW).trans <|
    (pointwiseLFUpdate_mono_tE hΔx hD hLipX hLx htE).trans <|
      (pointwiseLFUpdate_mono_tS hΔy hD hLipY hLy htS).trans
        (pointwiseLFUpdate_mono_tN hΔy hD hLipY hLy htN)

/-- Joint monotonicity of `pointwiseLFStep` in all four stencil neighbors `(tW, tE, tS, tN)`
(and independence of `tOld₁`, `tOld₂`). -/
theorem pointwiseLFStep_mono {H : ℝ → ℝ → ℝ} {Lx Ly αx αy Δx Δy fVal tOld₁ tOld₂ : ℝ}
    {tW₁ tW₂ tE₁ tE₂ tS₁ tS₂ tN₁ tN₂ : ℝ}
    (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hD : 0 < αx / Δx + αy / Δy)
    (hLipX : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hLx : Lx ≤ αx)
    (hLipY : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ Ly * |v₁ - v₂|) (hLy : Ly ≤ αy)
    (htW : tW₁ ≤ tW₂) (htE : tE₁ ≤ tE₂) (htS : tS₁ ≤ tS₂) (htN : tN₁ ≤ tN₂) :
    pointwiseLFStep H αx αy Δx Δy fVal tOld₁ tW₁ tE₁ tS₁ tN₁ ≤
      pointwiseLFStep H αx αy Δx Δy fVal tOld₂ tW₂ tE₂ tS₂ tN₂ := by
  rw [pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne',
    pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne']
  exact pointwiseLFUpdate_mono hΔx hΔy hD hLipX hLx hLipY hLy htW htE htS htN

/-- Strict monotonicity of `pointwiseLFStep` in the eastern neighbor `tE`. -/
theorem pointwiseLFStep_strictMono_tE {H : ℝ → ℝ → ℝ} {Lx αx αy Δx Δy fVal tOld tW tS tN : ℝ}
    (hΔx : 0 < Δx) (hD : 0 < αx / Δx + αy / Δy)
    (hLip : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ Lx * |u₁ - u₂|) (hL : Lx < αx) :
    StrictMono (fun tE ↦ pointwiseLFStep H αx αy Δx Δy fVal tOld tW tE tS tN) := by
  intro e₁ e₂ he
  dsimp only
  rw [pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne',
    pointwiseLFStep_eq_pointwiseLFUpdate H hD.ne']
  exact pointwiseLFUpdate_strictMono_tE hΔx hD hLip hL he

/-- Strict directional monotonicity of `lfNumHam` applied to `generalizedEikonal2D` under the
viscosity choice `αx = lfViscosityParam α boundX`, `αy = lfViscosityParam α boundY` with `1 < α`.
-/
theorem lfNumHam_generalizedEikonal2D_strictMono {v1 v2 Fval α boundX boundY : ℝ}
    (hF : 0 < Fval) (hα : 1 < α)
    (hbX0 : 0 ≤ boundX) (hbX : |v1 / Fval| ≤ boundX)
    (hbY0 : 0 ≤ boundY) (hbY : |v2 / Fval| ≤ boundY) :
    let H := generalizedEikonal2D v1 v2 Fval
    let αx := lfViscosityParam α boundX
    let αy := lfViscosityParam α boundY
    (∀ uMinus vPlus vMinus,
      StrictAnti (fun uPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus)) ∧
      (∀ uPlus vPlus vMinus,
        StrictMono (fun uMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus)) ∧
      (∀ uPlus uMinus vMinus,
        StrictAnti (fun vPlus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus)) ∧
      (∀ uPlus uMinus vPlus,
        StrictMono (fun vMinus ↦ lfNumHam H αx αy uPlus uMinus vPlus vMinus)) := by
  intro H αx αy
  have hLx : 1 + |v1 / Fval| < αx := one_add_abs_lt_lfViscosityParam hα hbX0 hbX
  have hLy : 1 + |v2 / Fval| < αy := one_add_abs_lt_lfViscosityParam hα hbY0 hbY
  have hLipX : ∀ u₁ u₂ v, |H u₁ v - H u₂ v| ≤ (1 + |v1 / Fval|) * |u₁ - u₂| :=
    fun u₁ u₂ v ↦ abs_generalizedEikonal2D_sub_le_u hF
  have hLipY : ∀ u v₁ v₂, |H u v₁ - H u v₂| ≤ (1 + |v2 / Fval|) * |v₁ - v₂| :=
    fun u v₁ v₂ ↦ abs_generalizedEikonal2D_sub_le_v hF
  exact ⟨fun uMinus vPlus vMinus ↦ lfNumHam_strictAnti_uPlus hLipX hLx,
    fun uPlus vPlus vMinus ↦ lfNumHam_strictMono_uMinus hLipX hLx,
    fun uPlus uMinus vMinus ↦ lfNumHam_strictAnti_vPlus hLipY hLy,
    fun uPlus uMinus vPlus ↦ lfNumHam_strictMono_vMinus hLipY hLy⟩

/-- Monotonicity of `pointwiseLFStep` applied to `generalizedEikonal2D` under `0 < Fval`,
`0 < Δx`, `0 < Δy`, and the Lax–Friedrichs viscosity choice `αx = lfViscosityParam α boundX`,
`αy = lfViscosityParam α boundY` with `1 ≤ α`. -/
theorem pointwiseLFStep_generalizedEikonal2D_mono
    {v1 v2 Fval α boundX boundY Δx Δy fVal tOld₁ tOld₂ : ℝ}
    {tW₁ tW₂ tE₁ tE₂ tS₁ tS₂ tN₁ tN₂ : ℝ}
    (hF : 0 < Fval) (hΔx : 0 < Δx) (hΔy : 0 < Δy) (hα : 1 ≤ α)
    (hbX0 : 0 ≤ boundX) (hbX : |v1 / Fval| ≤ boundX)
    (hbY0 : 0 ≤ boundY) (hbY : |v2 / Fval| ≤ boundY)
    (htW : tW₁ ≤ tW₂) (htE : tE₁ ≤ tE₂) (htS : tS₁ ≤ tS₂) (htN : tN₁ ≤ tN₂) :
    pointwiseLFStep (generalizedEikonal2D v1 v2 Fval)
        (lfViscosityParam α boundX) (lfViscosityParam α boundY) Δx Δy fVal
        tOld₁ tW₁ tE₁ tS₁ tN₁ ≤
      pointwiseLFStep (generalizedEikonal2D v1 v2 Fval)
        (lfViscosityParam α boundX) (lfViscosityParam α boundY) Δx Δy fVal
        tOld₂ tW₂ tE₂ tS₂ tN₂ := by
  have hLx : 1 + |v1 / Fval| ≤ lfViscosityParam α boundX :=
    one_add_abs_le_lfViscosityParam hα hbX0 hbX
  have hLy : 1 + |v2 / Fval| ≤ lfViscosityParam α boundY :=
    one_add_abs_le_lfViscosityParam hα hbY0 hbY
  have hαx_pos : 0 < lfViscosityParam α boundX :=
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).trans_le hLx
  have hαy_pos : 0 < lfViscosityParam α boundY :=
    (add_pos_of_pos_of_nonneg one_pos (abs_nonneg _)).trans_le hLy
  have hD : 0 < lfViscosityParam α boundX / Δx + lfViscosityParam α boundY / Δy :=
    add_pos (div_pos hαx_pos hΔx) (div_pos hαy_pos hΔy)
  exact pointwiseLFStep_mono hΔx hΔy hD
    (fun u₁ u₂ v ↦ abs_generalizedEikonal2D_sub_le_u hF) hLx
    (fun u v₁ v₂ ↦ abs_generalizedEikonal2D_sub_le_v hF) hLy
    htW htE htS htN

end LaxFriedrichs2DScheme

/-! ### 4. Intended-Domain Witnesses and Erratum Counterexample -/

section Witnesses

/-- Continuous intended-domain non-vacuity witness for `IsClassicalStaticHJSolutionOn` and
`generalizedEikonalHam` on `EuclideanSpace ℝ (Fin 2)` with nontrivial moving-fluid velocity
`v ≡ (1/2, 1/4)` and wave speed `F ≡ 2`. -/
theorem isClassicalStaticHJSolutionOn_generalizedEikonal_witness :
    let v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ ↦ WithLp.toLp 2 ![1 / 2, 1 / 4]
    let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
    let T : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪p, x⟫_ℝ
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 3 / 4
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
    IsClassicalStaticHJSolutionOn 2 Set.univ {0} (generalizedEikonalHam v F) f g T := by
  intro v F p T f g
  rw [isClassicalStaticHJSolutionOn_iff]
  refine ⟨Set.subset_univ _, ?_, ?_⟩
  · intro x _
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) p =
        innerSL ℝ p := by
      ext z
      simp [InnerProductSpace.toDual_apply_apply]
    have hgrad : HasGradientAt T p x := by
      rw [hasGradientAt_iff_hasFDerivAt, hdual]
      exact (innerSL ℝ p).hasFDerivAt
    refine ⟨hgrad.differentiableAt, ?_⟩
    rw [hgrad.gradient, generalizedEikonalHam_fin_two_eq]
    have hp0 : p 0 = 3 / 5 := rfl
    have hp1 : p 1 = 4 / 5 := rfl
    have hv0 : v x 0 = 1 / 2 := rfl
    have hv1 : v x 1 = 1 / 4 := rfl
    have hF : F x = 2 := rfl
    rw [hp0, hp1, hv0, hv1, hF, generalizedEikonal2D_apply]
    have hsqrt : √((3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2) = 1 := by
      rw [show (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 by norm_num, Real.sqrt_one]
    rw [hsqrt]
    norm_num [f]
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    simp [T, g]

/-- Concrete `Fin 3 × Fin 3` intended-domain witness simultaneously verifying global Lipschitz
bounds, smooth-locus partial derivatives, $\delta = 10^{-12}$ regularized derivative bounds,
Lax–Friedrichs viscosity domination, exact discrete interior residual vanishing, fixed-point
characterization, and strict monotonicity under eastern neighbor perturbation. -/
theorem generalizedEikonal_fin3_witness :
    let v1 : ℝ := 1 / 2
    let v2 : ℝ := 1 / 4
    let Fval : ℝ := 2
    let H : Fin 3 → Fin 3 → ℝ → ℝ → ℝ := fun _ _ ↦ generalizedEikonal2D v1 v2 Fval
    let Lx : ℝ := 1 + |v1 / Fval|
    let Ly : ℝ := 1 + |v2 / Fval|
    let αx : ℝ := lfViscosityParam 2 (1 / 4)
    let αy : ℝ := lfViscosityParam 2 (1 / 8)
    let Δx : ℝ := 1
    let Δy : ℝ := 1
    let u0 : ℝ := 3 / 5
    let v0 : ℝ := 4 / 5
    let δ : ℝ := (10 : ℝ) ^ (-12 : ℤ)
    let T : Fin 3 → Fin 3 → ℝ := fun i j ↦ (3 / 5 : ℝ) * (i : ℝ) + (4 / 5 : ℝ) * (j : ℝ)
    let f : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 3 / 4
    let Tpert : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = 2 ∧ j = 1 then 3 else T i j
    (∀ u₁ u₂ v, |H 1 1 u₁ v - H 1 1 u₂ v| ≤ Lx * |u₁ - u₂|) ∧
      (∀ u v₁ v₂, |H 1 1 u v₁ - H 1 1 u v₂| ≤ Ly * |v₁ - v₂|) ∧
      HasDerivAt (fun t ↦ H 1 1 t v0) (generalizedEikonalDerivU v1 v2 Fval u0 v0) u0 ∧
      HasDerivAt (fun t ↦ H 1 1 u0 t) (generalizedEikonalDerivV v1 v2 Fval u0 v0) v0 ∧
      |generalizedEikonalDerivU v1 v2 Fval u0 v0| < αx ∧
      |generalizedEikonalDerivV v1 v2 Fval u0 v0| < αy ∧
      0 < √(u0 ^ 2 + v0 ^ 2) + δ ∧
      |regEikonalDerivU δ v1 v2 Fval u0 v0| < αx ∧
      |regEikonalDerivV δ v1 v2 Fval u0 v0| < αy ∧
      lfResidual2D H αx αy Δx Δy T f 1 1 (by omega) (by omega) (by omega) (by omega) = 0 ∧
      pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) =
        T 1 1 ∧
      pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) <
        pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1)
          (Tpert 0 1) (Tpert 2 1) (Tpert 1 0) (Tpert 1 2) := by
  intro v1 v2 Fval H Lx Ly αx αy Δx Δy u0 v0 δ T f Tpert
  have hF : 0 < Fval := by norm_num [Fval]
  have hδ : 0 < δ := by positivity
  have hα : (1 : ℝ) < 2 := by norm_num
  have hLipX : ∀ u₁ u₂ v, |H 1 1 u₁ v - H 1 1 u₂ v| ≤ Lx * |u₁ - u₂| :=
    fun u₁ u₂ v ↦ abs_generalizedEikonal2D_sub_le_u hF
  have hLipY : ∀ u v₁ v₂, |H 1 1 u v₁ - H 1 1 u v₂| ≤ Ly * |v₁ - v₂| :=
    fun u v₁ v₂ ↦ abs_generalizedEikonal2D_sub_le_v hF
  have hbX : |v1 / Fval| ≤ 1 / 4 := by norm_num [v1, Fval]
  have hbY : |v2 / Fval| ≤ 1 / 8 := by norm_num [v2, Fval]
  have hLx : Lx < αx := one_add_abs_lt_lfViscosityParam hα (by norm_num) hbX
  have hLy : Ly < αy := one_add_abs_lt_lfViscosityParam hα (by norm_num) hbY
  have hD : 0 < αx / Δx + αy / Δy := by
    have hαx : 0 < αx := by norm_num [αx, lfViscosityParam]
    have hαy : 0 < αy := by norm_num [αy, lfViscosityParam]
    dsimp only [Δx, Δy]
    linarith
  have hres : lfResidual2D H αx αy Δx Δy T f 1 1
      (by omega) (by omega) (by omega) (by omega) = 0 := by
    simp only [lfResidual2D_apply, lfCellStencilResidual_apply, H, generalizedEikonal2D_apply,
      T, f, Δx, Δy, v1, v2, Fval]
    norm_num
  have hfixed :
      pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) =
        T 1 1 :=
    (pointwiseLFStep_eq_self_iff (H 1 1) hD (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0)
      (T 1 2)).mpr (by simpa [lfResidual2D_apply] using hres)
  have hpert :
      pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1) (T 0 1) (T 2 1) (T 1 0) (T 1 2) <
        pointwiseLFStep (H 1 1) αx αy Δx Δy (f 1 1) (T 1 1)
          (Tpert 0 1) (Tpert 2 1) (Tpert 1 0) (Tpert 1 2) := by
    have h01 : Tpert 0 1 = T 0 1 := by simp [Tpert]
    have h10 : Tpert 1 0 = T 1 0 := by simp [Tpert]
    have h12 : Tpert 1 2 = T 1 2 := by simp [Tpert]
    have h21 : T 2 1 < Tpert 2 1 := by
      have ht : T 2 1 = 2 := by norm_num [T]
      have hp : Tpert 2 1 = 3 := by simp [Tpert]
      linarith
    rw [h01, h10, h12]
    exact pointwiseLFStep_strictMono_tE (by norm_num [Δx]) hD hLipX hLx h21
  refine ⟨hLipX, hLipY,
    hasDerivAt_generalizedEikonal2D_u (by norm_num [u0, v0]) (by norm_num [v1, v2, u0, v0])
      hF.ne',
    hasDerivAt_generalizedEikonal2D_v (by norm_num [u0, v0]) (by norm_num [v1, v2, u0, v0])
      hF.ne',
    abs_generalizedEikonalDerivU_lt_lfViscosityParam hα (by norm_num) hbX hF,
    abs_generalizedEikonalDerivV_lt_lfViscosityParam hα (by norm_num) hbY hF,
    sqrt_sq_add_sq_add_pos hδ u0 v0,
    abs_regEikonalDerivU_lt_lfViscosityParam hδ hα (by norm_num) hbX hF,
    abs_regEikonalDerivV_lt_lfViscosityParam hδ hα (by norm_num) hbY hF,
    hres, hfixed, hpert⟩

/-- Counterexample witnessing the omission of $-2 T^{\mathrm{old}}_{i,j}$ inside the literal
point-wise update: for the isotropic Hamiltonian $H(u, v) = \sqrt{u^2 + v^2}$ with $f \equiv 0$,
$\alpha^x = \alpha^y = 1$, $\Delta x = \Delta y = 1$, and constant data $T \equiv 1$, the stencil
residual vanishes yet the uncancelled point-wise formula evaluates to $2 \neq 1$. -/
theorem not_eq_self_literal_h8_rhs :
    let H : ℝ → ℝ → ℝ := fun u v ↦ √(u ^ 2 + v ^ 2)
    let αx : ℝ := 1
    let αy : ℝ := 1
    let Δx : ℝ := 1
    let Δy : ℝ := 1
    let fVal : ℝ := 0
    let tOld : ℝ := 1
    let tW : ℝ := 1
    let tE : ℝ := 1
    let tS : ℝ := 1
    let tN : ℝ := 1
    let literalRhs : ℝ :=
      tOld + (1 / (αx / Δx + αy / Δy)) *
        (fVal - H ((tE - tW) / (2 * Δx)) ((tN - tS) / (2 * Δy)) +
          αx * ((tE + tW) / (2 * Δx)) + αy * ((tN + tS) / (2 * Δy)))
    lfCellStencilResidual H αx αy Δx Δy fVal tOld tW tE tS tN = 0 ∧
      pointwiseLFUpdate H αx αy Δx Δy fVal tW tE tS tN = tOld ∧
      literalRhs ≠ tOld := by
  intro H αx αy Δx Δy fVal tOld tW tE tS tN literalRhs
  refine ⟨?_, ?_, ?_⟩
  · simp only [lfCellStencilResidual_apply, H, αx, αy, Δx, Δy, fVal, tOld, tW, tE, tS, tN]
    norm_num
  · simp [pointwiseLFUpdate_apply, H, αx, αy, Δx, Δy, fVal, tOld, tW, tE, tS, tN]
  · simp [literalRhs, H, αx, αy, Δx, Δy, fVal, tOld, tW, tE, tS, tN]

end Witnesses

end Papers.arxiv_2608_01304
