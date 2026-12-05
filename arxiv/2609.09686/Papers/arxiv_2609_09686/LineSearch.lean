module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Diao, "Counterexamples for BFGS-type
   methods under arbitrary strong Wolfe constants", arXiv:2609.09686,
   https://arxiv.org/abs/2609.09686v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Line-Search Conditions, First Local Minimizer, and Conjugacy Class $\mathcal C$

Formalization of the line-search predicates, first-local-minimizer criterion, Class $\mathcal C$
conjugacy trajectories, and uniqueness of the conjugate descent ray from Section 2
(`\label{sec:class}`, lines 96–164) and the 1D minimality remark (line 69) of Rui Diao,
*Counterexamples for BFGS-type methods under arbitrary strong Wolfe constants*
(`main.tex`, `arXiv:2609.09686`). Concrete algorithm membership
proofs (Hestenes–Stiefel, Broyden positive family / BFGS / DFP, and L-BFGS) live in
`ClassCMethods.lean`.

## Main declarations

- **Multivariate line-search conditions on `EuclideanSpace ℝ (Fin n)`**:
  `SatisfiesArmijoStep`, `SatisfiesStrongWolfeCurvature`, `SatisfiesStrongWolfeStep`,
  `SatisfiesWeakWolfeStep`, `SatisfiesGoldsteinStep`, with `_def` / `_iff` APIs, implications
  (`SatisfiesStrongWolfeStep.satisfiesWeakWolfeStep`, `SatisfiesStrongWolfeStep.curvature_pos`,
  `SatisfiesGoldsteinStep.satisfiesArmijoStep`,
  `SatisfiesArmijoStep.satisfiesStrongWolfeStep_of_orth`), ratio characterizations
  (`satisfiesArmijoStep_iff_ratio`, `satisfiesGoldsteinStep_iff_ratio`), and 1D ray bridges
  (`hasDerivAt_ray`, `satisfiesArmijo_ray_iff`, `satisfiesWeakWolfe_ray_iff`,
  `satisfiesStrongWolfe_ray_iff`) to `Optimization.SatisfiesArmijo`,
  `Optimization.SatisfiesWeakWolfe`, and `Optimization.SatisfiesStrongWolfe`.
- **First-local-minimizer line search**:
  `IsFirstLocalMin` (`isFirstLocalMin_def`, `isFirstLocalMin_iff`),
  `isFirstLocalMin_of_strictAntiOn_strictMonoOn`, `isFirstLocalMin_of_deriv_sign`,
  `isFirstLocalMin_of_hasDerivAt_sign`, `isFirstLocalMin_comp_mul_pos_iff`,
  `isFirstLocalMin_ray_rescale`, `IsFirstLocalMin.unique`, and
  `IsFirstLocalMin.inner_gradient_eq_zero`.
- **Class $\mathcal C$ conjugacy condition and trajectories**:
  `IsClassCDirection`, `IsClassCTrajectory`.
- **Uniqueness in $\mathbb R^2$ and 1D minimality**:
  `conjugate_descent_ray_unique`, `not_exists_nonzero_orthogonal_fin1`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.09686`):
- `\label{eq:armijo}`, `\label{eq:curv}` (`lines 101–112`): `SatisfiesArmijoStep`,
  `SatisfiesStrongWolfeCurvature`, `SatisfiesStrongWolfeStep`, `SatisfiesWeakWolfeStep`,
  `SatisfiesStrongWolfeStep.satisfiesWeakWolfeStep`, `SatisfiesStrongWolfeStep.curvature_pos`.
- `\label{eq:goldstein}` (`lines 112–122`): `SatisfiesGoldsteinStep`,
  `SatisfiesGoldsteinStep.satisfiesArmijoStep`, `satisfiesGoldsteinStep_iff_ratio`.
- First-local-minimizer exactness (`lines 124–126`): `IsFirstLocalMin`,
  `IsFirstLocalMin.inner_gradient_eq_zero`, `IsFirstLocalMin.unique`.
- `\label{eq:classC}` (`lines 128–134`): `IsClassCDirection`, `IsClassCTrajectory`.
- `\label{lem:unique}` (`lines 150–160`): `conjugate_descent_ray_unique`.
- 1D minimality remark (`line 69`): `not_exists_nonzero_orthogonal_fin1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_09686

open Filter Set
open scoped Topology

/-! ### 1. Multivariate Line-Search Conditions on `EuclideanSpace ℝ (Fin n)` -/

section LineSearchConditions

variable {n : ℕ}

/-- Multivariate Armijo sufficient-decrease condition at `x` along step `s` with parameter `c₁`:
`f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s`. -/
def SatisfiesArmijoStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s

/-- Definitional unfolding of `SatisfiesArmijoStep`. -/
theorem satisfiesArmijoStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesArmijoStep f c₁ x s = (f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s) := by
  rw [SatisfiesArmijoStep]

@[simp, grind =]
theorem satisfiesArmijoStep_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesArmijoStep f c₁ x s ↔ f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s := by
  rw [SatisfiesArmijoStep]

/-- Multivariate strong Wolfe curvature condition at `x` along step `s` with parameter `c₂`:
`|inner ℝ (gradient f (x + s)) s| ≤ c₂ * |inner ℝ (gradient f x) s|`. -/
def SatisfiesStrongWolfeCurvature (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  |inner ℝ (gradient f (x + s)) s| ≤ c₂ * |inner ℝ (gradient f x) s|

/-- Definitional unfolding of `SatisfiesStrongWolfeCurvature`. -/
theorem satisfiesStrongWolfeCurvature_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStrongWolfeCurvature f c₂ x s =
      (|inner ℝ (gradient f (x + s)) s| ≤ c₂ * |inner ℝ (gradient f x) s|) := by
  rw [SatisfiesStrongWolfeCurvature]

@[simp, grind =]
theorem satisfiesStrongWolfeCurvature_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStrongWolfeCurvature f c₂ x s ↔
      |inner ℝ (gradient f (x + s)) s| ≤ c₂ * |inner ℝ (gradient f x) s| := by
  rw [SatisfiesStrongWolfeCurvature]

/-- Multivariate strong Wolfe conditions (Armijo decrease together with strong curvature) at `x`
along step `s` with parameters `(c₁, c₂)`. -/
def SatisfiesStrongWolfeStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  SatisfiesArmijoStep f c₁ x s ∧ SatisfiesStrongWolfeCurvature f c₂ x s

/-- Definitional unfolding of `SatisfiesStrongWolfeStep`. -/
theorem satisfiesStrongWolfeStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStrongWolfeStep f c₁ c₂ x s =
      (SatisfiesArmijoStep f c₁ x s ∧ SatisfiesStrongWolfeCurvature f c₂ x s) := by
  rw [SatisfiesStrongWolfeStep]

@[simp, grind =]
theorem satisfiesStrongWolfeStep_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesStrongWolfeStep f c₁ c₂ x s ↔
      f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s ∧
        |inner ℝ (gradient f (x + s)) s| ≤ c₂ * |inner ℝ (gradient f x) s| := by
  rw [SatisfiesStrongWolfeStep, satisfiesArmijoStep_def, satisfiesStrongWolfeCurvature_def]

/-- Multivariate weak Wolfe conditions (Armijo decrease together with one-sided curvature) at `x`
along step `s` with parameters `(c₁, c₂)`. -/
def SatisfiesWeakWolfeStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  SatisfiesArmijoStep f c₁ x s ∧
    c₂ * inner ℝ (gradient f x) s ≤ inner ℝ (gradient f (x + s)) s

/-- Definitional unfolding of `SatisfiesWeakWolfeStep`. -/
theorem satisfiesWeakWolfeStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesWeakWolfeStep f c₁ c₂ x s =
      (SatisfiesArmijoStep f c₁ x s ∧
        c₂ * inner ℝ (gradient f x) s ≤ inner ℝ (gradient f (x + s)) s) := by
  rw [SatisfiesWeakWolfeStep]

@[simp, grind =]
theorem satisfiesWeakWolfeStep_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesWeakWolfeStep f c₁ c₂ x s ↔
      f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s ∧
        c₂ * inner ℝ (gradient f x) s ≤ inner ℝ (gradient f (x + s)) s := by
  rw [SatisfiesWeakWolfeStep, satisfiesArmijoStep_def]

/-- Multivariate Goldstein conditions at `x` along step `s` with parameters `(c₁, c₂)`:
`f x + c₂ * inner ℝ (gradient f x) s ≤ f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s`. -/
def SatisfiesGoldsteinStep (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) : Prop :=
  f x + c₂ * inner ℝ (gradient f x) s ≤ f (x + s) ∧
    f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s

/-- Definitional unfolding of `SatisfiesGoldsteinStep`. -/
theorem satisfiesGoldsteinStep_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesGoldsteinStep f c₁ c₂ x s =
      (f x + c₂ * inner ℝ (gradient f x) s ≤ f (x + s) ∧
        f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s) := by
  rw [SatisfiesGoldsteinStep]

@[simp, grind =]
theorem satisfiesGoldsteinStep_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (c₁ c₂ : ℝ)
    (x s : EuclideanSpace ℝ (Fin n)) :
    SatisfiesGoldsteinStep f c₁ c₂ x s ↔
      f x + c₂ * inner ℝ (gradient f x) s ≤ f (x + s) ∧
        f (x + s) ≤ f x + c₁ * inner ℝ (gradient f x) s := by
  rw [SatisfiesGoldsteinStep]

variable {f : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ t : ℝ} {x s d : EuclideanSpace ℝ (Fin n)}

/-- Strong Wolfe implies weak Wolfe whenever `inner ℝ (gradient f x) s ≤ 0`. -/
theorem SatisfiesStrongWolfeStep.satisfiesWeakWolfeStep
    (h : SatisfiesStrongWolfeStep f c₁ c₂ x s) (hd : inner ℝ (gradient f x) s ≤ 0) :
    SatisfiesWeakWolfeStep f c₁ c₂ x s := by
  refine ⟨h.1, ?_⟩
  have hlow : -(c₂ * |inner ℝ (gradient f x) s|) ≤ inner ℝ (gradient f (x + s)) s :=
    (abs_le.mp h.2).1
  rw [abs_of_nonpos hd] at hlow
  linarith

/-- Any descent step satisfying strong Wolfe with `c₂ < 1` has strictly positive secant curvature
`0 < inner ℝ s (gradient f (x + s) - gradient f x)`. -/
theorem SatisfiesStrongWolfeStep.curvature_pos
    (h : SatisfiesStrongWolfeStep f c₁ c₂ x s) (hd : inner ℝ (gradient f x) s < 0)
    (hc₂ : c₂ < 1) :
    0 < inner ℝ s (gradient f (x + s) - gradient f x) := by
  have hw := h.satisfiesWeakWolfeStep hd.le
  have hlt : inner ℝ (gradient f x) s < c₂ * inner ℝ (gradient f x) s := by nlinarith
  rw [real_inner_comm, inner_sub_left]
  linarith [hw.2]

/-- Goldstein conditions imply the Armijo sufficient-decrease condition. -/
theorem SatisfiesGoldsteinStep.satisfiesArmijoStep
    (h : SatisfiesGoldsteinStep f c₁ c₂ x s) : SatisfiesArmijoStep f c₁ x s := h.2

/-- Along a descent step (`η = inner ℝ (gradient f x) s < 0`), the Armijo condition holds iff
`c₁ ≤ (f (x + s) - f x) / η`. -/
theorem satisfiesArmijoStep_iff_ratio (hη : inner ℝ (gradient f x) s < 0) :
    SatisfiesArmijoStep f c₁ x s ↔
      c₁ ≤ (f (x + s) - f x) / inner ℝ (gradient f x) s := by
  rw [satisfiesArmijoStep_iff, le_div_iff_of_neg hη]
  constructor <;> intro h <;> linarith

/-- Along a descent step (`η = inner ℝ (gradient f x) s < 0`), the Goldstein conditions hold iff
`c₁ ≤ (f (x + s) - f x) / η ≤ c₂`. -/
theorem satisfiesGoldsteinStep_iff_ratio (hη : inner ℝ (gradient f x) s < 0) :
    SatisfiesGoldsteinStep f c₁ c₂ x s ↔
      c₁ ≤ (f (x + s) - f x) / inner ℝ (gradient f x) s ∧
        (f (x + s) - f x) / inner ℝ (gradient f x) s ≤ c₂ := by
  rw [satisfiesGoldsteinStep_iff, le_div_iff_of_neg hη, div_le_iff_of_neg hη]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- An Armijo step satisfying exact orthogonality `inner ℝ (gradient f (x + s)) s = 0` also
satisfies strong Wolfe for every `c₂ ≥ 0`. -/
theorem SatisfiesArmijoStep.satisfiesStrongWolfeStep_of_orth
    (harm : SatisfiesArmijoStep f c₁ x s) (horth : inner ℝ (gradient f (x + s)) s = 0)
    (hc₂ : 0 ≤ c₂) :
    SatisfiesStrongWolfeStep f c₁ c₂ x s := by
  refine ⟨harm, ?_⟩
  rw [satisfiesStrongWolfeCurvature_iff, horth, abs_zero]
  exact mul_nonneg hc₂ (abs_nonneg _)

/-- Directional derivative along a ray `τ ↦ f (x + τ • d)` at `t` for a differentiable objective
`f : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem hasDerivAt_ray (hf : DifferentiableAt ℝ f (x + t • d)) :
    HasDerivAt (fun τ : ℝ ↦ f (x + τ • d)) (inner ℝ (gradient f (x + t • d)) d) t := by
  have hray : HasDerivAt (fun τ : ℝ ↦ x + τ • d) d t := by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
    HasFDerivAt.comp_hasDerivAt t hf.hasGradientAt.hasFDerivAt hray

/-- Exact equivalence between the 1D ray Armijo condition (`Optimization.SatisfiesArmijo`) at step
length `t > 0` and the multivariate Armijo step condition `SatisfiesArmijoStep` at `t • d`. -/
theorem satisfiesArmijo_ray_iff (hf0 : DifferentiableAt ℝ f x) (ht : 0 < t) :
    Optimization.SatisfiesArmijo (fun τ : ℝ ↦ f (x + τ • d)) c₁ t ↔
      SatisfiesArmijoStep f c₁ x (t • d) := by
  have hd0 : HasDerivAt (fun τ : ℝ ↦ f (x + τ • d)) (inner ℝ (gradient f x) d) 0 := by
    simpa using hasDerivAt_ray (x := x) (d := d) (t := 0) (by simpa using hf0)
  rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0, satisfiesArmijoStep_iff]
  simp only [zero_smul, add_zero, ht, true_and, inner_smul_right]
  rw [mul_assoc]

/-- Exact equivalence between the 1D ray weak Wolfe condition (`Optimization.SatisfiesWeakWolfe`)
at step length `t > 0` and `SatisfiesWeakWolfeStep` at `t • d`. -/
theorem satisfiesWeakWolfe_ray_iff (hf0 : DifferentiableAt ℝ f x)
    (hft : DifferentiableAt ℝ f (x + t • d)) (ht : 0 < t) :
    Optimization.SatisfiesWeakWolfe (fun τ : ℝ ↦ f (x + τ • d)) c₁ c₂ t ↔
      SatisfiesWeakWolfeStep f c₁ c₂ x (t • d) := by
  have hd0 : HasDerivAt (fun τ : ℝ ↦ f (x + τ • d)) (inner ℝ (gradient f x) d) 0 := by
    simpa using hasDerivAt_ray (x := x) (d := d) (t := 0) (by simpa using hf0)
  have hdt := hasDerivAt_ray (x := x) (d := d) (t := t) hft
  rw [Optimization.satisfiesWeakWolfe_iff_of_hasDerivAt hd0 hdt, satisfiesWeakWolfeStep_iff]
  simp only [zero_smul, add_zero, ht, true_and, inner_smul_right]
  refine and_congr (by rw [mul_assoc]) ?_
  rw [← mul_le_mul_iff_right₀ ht]
  ring_nf

/-- Exact equivalence between the 1D ray strong Wolfe condition
(`Optimization.SatisfiesStrongWolfe`) at step length `t > 0` and `SatisfiesStrongWolfeStep` at
`t • d`. -/
theorem satisfiesStrongWolfe_ray_iff (hf0 : DifferentiableAt ℝ f x)
    (hft : DifferentiableAt ℝ f (x + t • d)) (ht : 0 < t) :
    Optimization.SatisfiesStrongWolfe (fun τ : ℝ ↦ f (x + τ • d)) c₁ c₂ t ↔
      SatisfiesStrongWolfeStep f c₁ c₂ x (t • d) := by
  have hd0 : HasDerivAt (fun τ : ℝ ↦ f (x + τ • d)) (inner ℝ (gradient f x) d) 0 := by
    simpa using hasDerivAt_ray (x := x) (d := d) (t := 0) (by simpa using hf0)
  have hdt := hasDerivAt_ray (x := x) (d := d) (t := t) hft
  rw [Optimization.satisfiesStrongWolfe_iff_of_hasDerivAt hd0 hdt, satisfiesStrongWolfeStep_iff]
  simp only [zero_smul, add_zero, ht, true_and, inner_smul_right]
  refine and_congr (by rw [mul_assoc]) ?_
  rw [← mul_le_mul_iff_left₀ ht]
  have htabs : ∀ a : ℝ, |t * a| = |a| * t := fun a ↦ by rw [abs_mul, abs_of_pos ht, mul_comm]
  rw [htabs (inner ℝ (gradient f (x + t • d)) d), htabs (inner ℝ (gradient f x) d), ← mul_assoc]

end LineSearchConditions

/-! ### 2. First-Local-Minimizer Line Search -/

section FirstLocalMin

/-- `IsFirstLocalMin φ t₀` asserts that `t₀ > 0` is a local minimizer of `φ` on `[0, ∞)` and no
point `t ∈ [0, t₀)` is a local minimizer of `φ` on `[0, ∞)`. -/
def IsFirstLocalMin (φ : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  0 < t₀ ∧ IsLocalMinOn φ (Set.Ici 0) t₀ ∧ ∀ t ∈ Set.Ico 0 t₀, ¬ IsLocalMinOn φ (Set.Ici 0) t

/-- Definitional unfolding of `IsFirstLocalMin`. -/
theorem isFirstLocalMin_def (φ : ℝ → ℝ) (t₀ : ℝ) :
    IsFirstLocalMin φ t₀ =
      (0 < t₀ ∧ IsLocalMinOn φ (Set.Ici 0) t₀ ∧
        ∀ t ∈ Set.Ico 0 t₀, ¬ IsLocalMinOn φ (Set.Ici 0) t) := by
  rw [IsFirstLocalMin]

@[simp, grind =]
theorem isFirstLocalMin_iff (φ : ℝ → ℝ) (t₀ : ℝ) :
    IsFirstLocalMin φ t₀ ↔
      0 < t₀ ∧ IsLocalMinOn φ (Set.Ici 0) t₀ ∧
        ∀ t ∈ Set.Ico 0 t₀, ¬ IsLocalMinOn φ (Set.Ici 0) t := by
  rw [IsFirstLocalMin]

theorem IsFirstLocalMin.pos {φ : ℝ → ℝ} {t₀ : ℝ} (h : IsFirstLocalMin φ t₀) : 0 < t₀ := h.1

theorem IsFirstLocalMin.isLocalMinOn {φ : ℝ → ℝ} {t₀ : ℝ} (h : IsFirstLocalMin φ t₀) :
    IsLocalMinOn φ (Set.Ici 0) t₀ := h.2.1

theorem IsFirstLocalMin.not_isLocalMinOn {φ : ℝ → ℝ} {t₀ t : ℝ} (h : IsFirstLocalMin φ t₀)
    (ht : t ∈ Set.Ico 0 t₀) : ¬ IsLocalMinOn φ (Set.Ici 0) t := h.2.2 t ht

/-- If `φ` is strictly antitone on `[0, t₀]` and strictly monotone on `[t₀, t₁]` with
`0 < t₀ < t₁`, then `t₀` is the first local minimizer of `φ` on `[0, ∞)`. -/
theorem isFirstLocalMin_of_strictAntiOn_strictMonoOn {φ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : t₀ < t₁)
    (hanti : StrictAntiOn φ (Set.Icc 0 t₀)) (hmono : StrictMonoOn φ (Set.Icc t₀ t₁)) :
    IsFirstLocalMin φ t₀ := by
  refine ⟨ht₀, ?_, fun t ht hmin ↦ ?_⟩
  · have hloc : IsLocalMin φ t₀ := by
      rw [IsLocalMin, IsMinFilter, eventually_iff_exists_mem]
      refine ⟨Set.Ioo 0 t₁, Ioo_mem_nhds ht₀ ht₁, fun u hu ↦ ?_⟩
      rcases le_or_gt u t₀ with hle | hgt
      · exact hanti.antitoneOn ⟨hu.1.le, hle⟩ ⟨ht₀.le, le_rfl⟩ hle
      · exact hmono.monotoneOn ⟨le_rfl, ht₁.le⟩ ⟨hgt.le, hu.2.le⟩ hgt.le
    exact hloc.isLocalMinOn (Set.Ici 0)
  · rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmin
    rcases hmin with ⟨ε, hε, hball⟩
    let δ : ℝ := min (ε / 2) ((t₀ - t) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos (sub_pos.mpr ht.2))
    have hdist : dist (t + δ) t < ε := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hu_nonneg : t + δ ∈ Set.Ici 0 := Set.mem_Ici.mpr (by linarith [ht.1, hδ_pos])
    have hle : φ t ≤ φ (t + δ) := hball hdist hu_nonneg
    have hu_lt : t + δ < t₀ := by
      have hhalf : δ ≤ (t₀ - t) / 2 := min_le_right _ _
      linarith [ht.2]
    have hlt : φ (t + δ) < φ t :=
      hanti ⟨ht.1, ht.2.le⟩ ⟨hu_nonneg, hu_lt.le⟩ (lt_add_of_pos_right t hδ_pos)
    linarith

/-- Derivative-sign criterion for the first local minimizer: if `0 < t₀ < t₁`, `φ` is continuous
on `[0, t₁]`, `deriv φ < 0` on `(0, t₀)`, and `deriv φ > 0` on `(t₀, t₁)`, then `t₀` is the first
local minimizer of `φ` on `[0, ∞)`. -/
theorem isFirstLocalMin_of_deriv_sign {φ : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : t₀ < t₁) (hcont : ContinuousOn φ (Set.Icc 0 t₁))
    (hneg : ∀ t ∈ Set.Ioo 0 t₀, deriv φ t < 0) (hpos : ∀ t ∈ Set.Ioo t₀ t₁, 0 < deriv φ t) :
    IsFirstLocalMin φ t₀ := by
  have hanti : StrictAntiOn φ (Set.Icc 0 t₀) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 t₀)
      (hcont.mono (Set.Icc_subset_Icc_right ht₁.le)) (by simpa [interior_Icc] using hneg)
  have hmono : StrictMonoOn φ (Set.Icc t₀ t₁) :=
    strictMonoOn_of_deriv_pos (convex_Icc t₀ t₁)
      (hcont.mono (Set.Icc_subset_Icc_left ht₀.le)) (by simpa [interior_Icc] using hpos)
  exact isFirstLocalMin_of_strictAntiOn_strictMonoOn ht₀ ht₁ hanti hmono

/-- `HasDerivAt` variant of `isFirstLocalMin_of_deriv_sign`. -/
theorem isFirstLocalMin_of_hasDerivAt_sign {φ φ' : ℝ → ℝ} {t₀ t₁ : ℝ}
    (ht₀ : 0 < t₀) (ht₁ : t₀ < t₁) (hcont : ContinuousOn φ (Set.Icc 0 t₁))
    (hneg : ∀ t ∈ Set.Ioo 0 t₀, HasDerivAt φ (φ' t) t ∧ φ' t < 0)
    (hpos : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt φ (φ' t) t ∧ 0 < φ' t) :
    IsFirstLocalMin φ t₀ :=
  isFirstLocalMin_of_deriv_sign ht₀ ht₁ hcont
    (fun t ht ↦ by rw [(hneg t ht).1.deriv]; exact (hneg t ht).2)
    (fun t ht ↦ by rw [(hpos t ht).1.deriv]; exact (hpos t ht).2)

private lemma isLocalMinOn_comp_mul_pos {φ : ℝ → ℝ} {c u : ℝ} (hc : 0 < c)
    (h : IsLocalMinOn φ (Set.Ici 0) (c * u)) :
    IsLocalMinOn (fun t ↦ φ (c * t)) (Set.Ici 0) u := by
  have hcont : ContinuousWithinAt (fun t : ℝ ↦ c * t) (Set.Ici 0) u :=
    (continuous_const.mul continuous_id).continuousWithinAt
  have hmap : Set.MapsTo (fun t : ℝ ↦ c * t) (Set.Ici 0) (Set.Ici 0) :=
    fun t ht ↦ mul_nonneg hc.le ht
  exact h.comp_of_tendsto (hcont.tendsto_nhdsWithin hmap)

private lemma isLocalMinOn_of_comp_mul_pos {φ : ℝ → ℝ} {c u : ℝ} (hc : 0 < c)
    (h : IsLocalMinOn (fun t ↦ φ (c * t)) (Set.Ici 0) u) :
    IsLocalMinOn φ (Set.Ici 0) (c * u) := by
  have h' : IsLocalMinOn (fun t ↦ φ (c * t)) (Set.Ici 0) (c⁻¹ * (c * u)) := by
    simpa [inv_mul_cancel_left₀ hc.ne'] using h
  have h'' := isLocalMinOn_comp_mul_pos (φ := fun t ↦ φ (c * t)) (inv_pos.mpr hc) h'
  simpa [mul_inv_cancel_left₀ hc.ne'] using h''

/-- Positive linear rescaling invariance of `IsFirstLocalMin`. -/
theorem isFirstLocalMin_comp_mul_pos_iff {φ : ℝ → ℝ} {c τ₀ : ℝ} (hc : 0 < c) :
    IsFirstLocalMin (fun t ↦ φ (c * t)) (c⁻¹ * τ₀) ↔ IsFirstLocalMin φ τ₀ := by
  have hce : IsLocalMinOn (fun t ↦ φ (c * t)) (Set.Ici 0) (c⁻¹ * τ₀) ↔
      IsLocalMinOn φ (Set.Ici 0) τ₀ := by
    constructor
    · intro h
      simpa [mul_inv_cancel_left₀ hc.ne'] using isLocalMinOn_of_comp_mul_pos hc h
    · intro h
      exact isLocalMinOn_comp_mul_pos hc (by simpa [mul_inv_cancel_left₀ hc.ne'] using h)
  refine ⟨fun h ↦ ⟨?_, hce.mp h.2.1, fun τ hτ hmin ↦ ?_⟩,
      fun h ↦ ⟨mul_pos (inv_pos.mpr hc) h.1, hce.mpr h.2.1, fun t ht hmin ↦ ?_⟩⟩
  · have hpos := mul_pos hc h.1
    simpa [mul_inv_cancel_left₀ hc.ne'] using hpos
  · have ht : c⁻¹ * τ ∈ Set.Ico 0 (c⁻¹ * τ₀) :=
      ⟨mul_nonneg (inv_nonneg.mpr hc.le) hτ.1, mul_lt_mul_of_pos_left hτ.2 (inv_pos.mpr hc)⟩
    have hmin' : IsLocalMinOn (fun t ↦ φ (c * t)) (Set.Ici 0) (c⁻¹ * τ) :=
      isLocalMinOn_comp_mul_pos hc (by simpa [mul_inv_cancel_left₀ hc.ne'] using hmin)
    exact h.2.2 (c⁻¹ * τ) ht hmin'
  · have hτ : c * t ∈ Set.Ico 0 τ₀ :=
      ⟨mul_nonneg hc.le ht.1, by
        simpa [mul_inv_cancel_left₀ hc.ne'] using mul_lt_mul_of_pos_left ht.2 hc⟩
    exact h.2.2 (c * t) hτ (isLocalMinOn_of_comp_mul_pos hc hmin)

/-- Ray rescaling for `IsFirstLocalMin`: if `τ = 1` is the first local minimizer along `s` and
`d = c • s` with `0 < c`, then `t = c⁻¹` is the first local minimizer along `d` (with
`c⁻¹ • d = s`). -/
theorem isFirstLocalMin_ray_rescale {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x s d : EuclideanSpace ℝ (Fin n)} {c : ℝ}
    (hmin : IsFirstLocalMin (fun τ : ℝ ↦ f (x + τ • s)) 1) (hc : 0 < c) (hd : d = c • s) :
    IsFirstLocalMin (fun t : ℝ ↦ f (x + t • d)) c⁻¹ := by
  have hfun : (fun t : ℝ ↦ f (x + t • d)) = fun t : ℝ ↦ f (x + (c * t) • s) := by
    funext t; rw [hd, smul_smul, mul_comm]
  rw [hfun]
  simpa using (isFirstLocalMin_comp_mul_pos_iff (φ := fun τ : ℝ ↦ f (x + τ • s)) hc).mpr hmin

/-- Uniqueness of the first local minimizer on `[0, ∞)`. -/
theorem IsFirstLocalMin.unique {φ : ℝ → ℝ} {t₁ t₂ : ℝ}
    (h₁ : IsFirstLocalMin φ t₁) (h₂ : IsFirstLocalMin φ t₂) : t₁ = t₂ := by
  rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
  · exact absurd h₁.isLocalMinOn (h₂.not_isLocalMinOn ⟨h₁.pos.le, hlt⟩)
  · rfl
  · exact absurd h₂.isLocalMinOn (h₁.not_isLocalMinOn ⟨h₂.pos.le, hgt⟩)

/-- Exact line-search orthogonality at a differentiable first local minimizer along a ray:
`inner ℝ (gradient f (x + t₀ • d)) d = 0`. -/
theorem IsFirstLocalMin.inner_gradient_eq_zero {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmin : IsFirstLocalMin (fun t : ℝ ↦ f (x + t • d)) t₀)
    (hf : DifferentiableAt ℝ f (x + t₀ • d)) :
    inner ℝ (gradient f (x + t₀ • d)) d = 0 := by
  have hIci : Set.Ici (0 : ℝ) ∈ 𝓝 t₀ :=
    mem_of_superset (Ioi_mem_nhds hmin.pos) Ioi_subset_Ici_self
  have hloc : IsLocalMin (fun t : ℝ ↦ f (x + t • d)) t₀ := by
    simpa [IsLocalMin, IsLocalMinOn, nhdsWithin_eq_nhds.mpr hIci] using hmin.isLocalMinOn
  exact hloc.hasDerivAt_eq_zero (hasDerivAt_ray hf)

end FirstLocalMin

/-! ### 3. Class $\mathcal C$ Conjugacy Condition and Trajectories -/

section ClassC

variable {n : ℕ}

/-- Conjugacy and strict descent requirements defining Class $\mathcal C$: `inner ℝ dNext y = 0`
and `inner ℝ dNext gNext < 0`. -/
def IsClassCDirection (y gNext dNext : EuclideanSpace ℝ (Fin n)) : Prop :=
  inner ℝ dNext y = 0 ∧ inner ℝ dNext gNext < 0

/-- Definitional unfolding of `IsClassCDirection`. -/
theorem isClassCDirection_def (y gNext dNext : EuclideanSpace ℝ (Fin n)) :
    IsClassCDirection y gNext dNext = (inner ℝ dNext y = 0 ∧ inner ℝ dNext gNext < 0) := by
  rw [IsClassCDirection]

@[simp, grind =]
theorem isClassCDirection_iff (y gNext dNext : EuclideanSpace ℝ (Fin n)) :
    IsClassCDirection y gNext dNext ↔ inner ℝ dNext y = 0 ∧ inner ℝ dNext gNext < 0 := by
  rw [IsClassCDirection]

theorem IsClassCDirection.conj {y gNext dNext : EuclideanSpace ℝ (Fin n)}
    (h : IsClassCDirection y gNext dNext) : inner ℝ dNext y = 0 := h.1

theorem IsClassCDirection.descent {y gNext dNext : EuclideanSpace ℝ (Fin n)}
    (h : IsClassCDirection y gNext dNext) : inner ℝ dNext gNext < 0 := h.2

/-- A trajectory `(x, d, α)` of a Class $\mathcal C$ method on `f` starting at `x₀`:
`x 0 = x₀`, `d 0 = c • (-gradient f x₀)` for some `c > 0`, each `α k` is the first local
minimizer along `t ↦ f (x k + t • d k)`, `x (k + 1) = x k + α k • d k`, and whenever an exact step
`inner ℝ (gradient f (x (k + 1))) (d k) = 0` occurs, `d (k + 1)` satisfies `IsClassCDirection`. -/
def IsClassCTrajectory (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) : Prop :=
  x 0 = x₀ ∧
    (∃ c : ℝ, 0 < c ∧ d 0 = c • (-gradient f x₀)) ∧
    (∀ k, IsFirstLocalMin (fun t ↦ f (x k + t • d k)) (α k)) ∧
    (∀ k, x (k + 1) = x k + α k • d k) ∧
    (∀ k, inner ℝ (gradient f (x (k + 1))) (d k) = 0 →
      IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
        (gradient f (x (k + 1))) (d (k + 1)))

/-- Definitional unfolding of `IsClassCTrajectory`. -/
theorem isClassCTrajectory_def (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    IsClassCTrajectory f x₀ x d α =
      (x 0 = x₀ ∧
        (∃ c : ℝ, 0 < c ∧ d 0 = c • (-gradient f x₀)) ∧
        (∀ k, IsFirstLocalMin (fun t ↦ f (x k + t • d k)) (α k)) ∧
        (∀ k, x (k + 1) = x k + α k • d k) ∧
        (∀ k, inner ℝ (gradient f (x (k + 1))) (d k) = 0 →
          IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
            (gradient f (x (k + 1))) (d (k + 1)))) := by
  rw [IsClassCTrajectory]

@[grind =]
theorem isClassCTrajectory_iff (f : EuclideanSpace ℝ (Fin n) → ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (x d : ℕ → EuclideanSpace ℝ (Fin n)) (α : ℕ → ℝ) :
    IsClassCTrajectory f x₀ x d α ↔
      x 0 = x₀ ∧
        (∃ c : ℝ, 0 < c ∧ d 0 = c • (-gradient f x₀)) ∧
        (∀ k, IsFirstLocalMin (fun t ↦ f (x k + t • d k)) (α k)) ∧
        (∀ k, x (k + 1) = x k + α k • d k) ∧
        (∀ k, inner ℝ (gradient f (x (k + 1))) (d k) = 0 →
          IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
            (gradient f (x (k + 1))) (d (k + 1))) := by
  rw [IsClassCTrajectory]

theorem IsClassCTrajectory.x_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (h : IsClassCTrajectory f x₀ x d α) : x 0 = x₀ := h.1

theorem IsClassCTrajectory.d_zero {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (h : IsClassCTrajectory f x₀ x d α) : ∃ c : ℝ, 0 < c ∧ d 0 = c • (-gradient f x₀) := h.2.1

theorem IsClassCTrajectory.firstLocalMin {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (h : IsClassCTrajectory f x₀ x d α) (k : ℕ) :
    IsFirstLocalMin (fun t ↦ f (x k + t • d k)) (α k) := h.2.2.1 k

theorem IsClassCTrajectory.x_succ {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (h : IsClassCTrajectory f x₀ x d α) (k : ℕ) :
    x (k + 1) = x k + α k • d k := h.2.2.2.1 k

theorem IsClassCTrajectory.classC {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {x d : ℕ → EuclideanSpace ℝ (Fin n)} {α : ℕ → ℝ}
    (h : IsClassCTrajectory f x₀ x d α) {k : ℕ}
    (horth : inner ℝ (gradient f (x (k + 1))) (d k) = 0) :
    IsClassCDirection (gradient f (x (k + 1)) - gradient f (x k))
      (gradient f (x (k + 1))) (d (k + 1)) := h.2.2.2.2 k horth

end ClassC

/-! ### 4. Uniqueness of the Conjugate Descent Ray in `ℝ²` and 1D Minimality -/

section Uniqueness

/-- **Conjugate descent ray in `ℝ²`**: if `y ≠ 0` and `gNext` is not parallel to `y`, then there
exists a direction `d` satisfying `IsClassCDirection y gNext d`, and any two such directions lie on
the same open ray (`d₂ = c • d₁` for some `c > 0`). -/
theorem conjugate_descent_ray_unique {y gNext : EuclideanSpace ℝ (Fin 2)}
    (hy : y ≠ 0) (hnotpar : ∀ c : ℝ, gNext ≠ c • y) :
    (∃ d : EuclideanSpace ℝ (Fin 2), IsClassCDirection y gNext d) ∧
      ∀ d₁ d₂ : EuclideanSpace ℝ (Fin 2),
        IsClassCDirection y gNext d₁ → IsClassCDirection y gNext d₂ →
          ∃ c : ℝ, 0 < c ∧ d₂ = c • d₁ := by
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-y 1, y 0]
  have huy : inner ℝ u y = 0 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, u]
    change y 0 * (-y 1) + y 1 * y 0 = 0
    ring
  have hug_ne : inner ℝ u gNext ≠ 0 := by
    intro hug
    have heq : y 0 * gNext 1 = y 1 * gNext 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, u] at hug
      change gNext 0 * (-y 1) + gNext 1 * y 0 = 0 at hug
      linarith
    have hy01 : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hy
      ext i
      fin_cases i
      · exact h.1
      · exact h.2
    rcases hy01 with hy0 | hy1
    · apply hnotpar (gNext 0 / y 0)
      ext i
      fin_cases i
      · simp [div_mul_cancel₀ _ hy0]
      · simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        change gNext 1 = (gNext 0 / y 0) * y 1
        rw [div_mul_eq_mul_div, mul_comm (gNext 0) (y 1), ← heq, mul_div_cancel_left₀ _ hy0]
    · apply hnotpar (gNext 1 / y 1)
      ext i
      fin_cases i
      · simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul]
        change gNext 0 = (gNext 1 / y 1) * y 0
        rw [div_mul_eq_mul_div, mul_comm (gNext 1) (y 0), heq, mul_div_cancel_left₀ _ hy1]
      · simp [div_mul_cancel₀ _ hy1]
  have hcol : ∀ v : EuclideanSpace ℝ (Fin 2), inner ℝ v y = 0 →
      ∃ k : ℝ, v = k • u := by
    intro v hvy
    let denom : ℝ := y 0 ^ 2 + y 1 ^ 2
    have hdenom_pos : 0 < denom := by
      have hne : y 0 ≠ 0 ∨ y 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hy
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rcases hne with h0 | h1
      · linarith [sq_pos_of_ne_zero h0, sq_nonneg (y 1)]
      · linarith [sq_nonneg (y 0), sq_pos_of_ne_zero h1]
    refine ⟨inner ℝ v u / denom, ?_⟩
    have hvy' : y 0 * v 0 + y 1 * v 1 = 0 := by
      simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two] using hvy
    have hvu : inner ℝ v u = (-y 1) * v 0 + y 0 * v 1 := by
      simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two, u]
    have hmul0 : y 0 * (y 0 * v 0 + y 1 * v 1) = 0 := by rw [hvy', mul_zero]
    have hmul1 : y 1 * (y 0 * v 0 + y 1 * v 1) = 0 := by rw [hvy', mul_zero]
    ext i
    fin_cases i <;> simp only [Fin.isValue, PiLp.smul_apply, smul_eq_mul, u]
    · change v 0 = (inner ℝ v u / denom) * (-y 1)
      rw [hvu]
      field_simp [hdenom_pos.ne']
      dsimp [denom]
      linarith
    · change v 1 = (inner ℝ v u / denom) * y 0
      rw [hvu]
      field_simp [hdenom_pos.ne']
      dsimp [denom]
      linarith
  refine ⟨?_, fun d₁ d₂ hd₁ hd₂ ↦ ?_⟩
  · rcases lt_or_gt_of_ne hug_ne with hug_lt | hug_gt
    · exact ⟨u, huy, hug_lt⟩
    · exact ⟨-u, by rw [inner_neg_left, huy, neg_zero], by rw [inner_neg_left]; linarith⟩
  · obtain ⟨k₁, hk₁⟩ := hcol d₁ hd₁.1
    obtain ⟨k₂, hk₂⟩ := hcol d₂ hd₂.1
    have hd1_val : inner ℝ d₁ gNext = k₁ * inner ℝ u gNext := by
      rw [hk₁, inner_smul_left, conj_trivial]
    have hd2_val : inner ℝ d₂ gNext = k₂ * inner ℝ u gNext := by
      rw [hk₂, inner_smul_left, conj_trivial]
    have hk₁_ne : k₁ ≠ 0 := by
      intro h0
      have := hd₁.2
      rw [hd1_val, h0, zero_mul] at this
      exact lt_irrefl 0 this
    refine ⟨inner ℝ d₂ gNext / inner ℝ d₁ gNext, div_pos_of_neg_of_neg hd₂.2 hd₁.2, ?_⟩
    have hratio : inner ℝ d₂ gNext / inner ℝ d₁ gNext * k₁ = k₂ := by
      rw [hd1_val, hd2_val]
      field_simp [hk₁_ne, hug_ne]
    calc
      d₂ = k₂ • u := hk₂
      _ = (inner ℝ d₂ gNext / inner ℝ d₁ gNext * k₁) • u := by rw [hratio]
      _ = (inner ℝ d₂ gNext / inner ℝ d₁ gNext) • d₁ := by rw [hk₁, smul_smul]

/-- Minimal dimension `n ≥ 2`: in `EuclideanSpace ℝ (Fin 1)`, no nonzero vector can be orthogonal
to a nonzero vector `y`. -/
theorem not_exists_nonzero_orthogonal_fin1 {y : EuclideanSpace ℝ (Fin 1)} (hy : y ≠ 0) :
    ¬ ∃ d : EuclideanSpace ℝ (Fin 1), d ≠ 0 ∧ inner ℝ d y = 0 := by
  rintro ⟨d, hd, hdy⟩
  have hmul : y 0 * d 0 = 0 := by
    simpa [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_one] using hdy
  rcases mul_eq_zero.mp hmul with hy0 | hd0
  · apply hy; ext i; fin_cases i; exact hy0
  · apply hd; ext i; fin_cases i; exact hd0

end Uniqueness

end Papers.arxiv_2609_09686
