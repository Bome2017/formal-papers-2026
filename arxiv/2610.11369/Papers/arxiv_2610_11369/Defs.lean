module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bildhauer and Martin Fuchs,
   "Giaquinta's example revisited: the Liouville property for a class of nonuniformly elliptic
   equations in low dimensions", arXiv:2610.11369v1, https://arxiv.org/abs/2610.11369v1.
   Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Convex.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Definitions and Structural Conditions for Anisotropic Elliptic Equations

This module defines coordinate partial derivatives, separated-variable convex densities,
anisotropic ellipticity conditions, entire divergence-form equations, the critical growth exponent,
asymptotic growth at infinity, affine rigidity, and Giaquinta's anisotropic exponents.

## Main declarations

* `Papers.«arxiv-2610.11369».partialDeriv`: `i`-th coordinate partial derivative on
  `EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2610.11369».separableDensity`: separated-variable density `∑ i, f i (P i)`.
* `Papers.«arxiv-2610.11369».IsAnisotropicElliptic1D`,
  `Papers.«arxiv-2610.11369».IsAnisotropicElliptic`: degenerate anisotropic `p_i`-ellipticity
  conditions (`f_i ∈ C²`, `p_i ≥ 2`, `f_i'(0) = 0`,
  `λ_i |t|^{p_i - 2} ≤ f_i''(t) ≤ Λ_i |t|^{p_i - 2}`).
* `Papers.«arxiv-2610.11369».IsNondegenerateElliptic1D`: nondegenerate ellipticity condition
  `λ (1 + t²)^{(p - 2) / 2} ≤ g''(t) ≤ Λ (1 + t²)^{(p - 2) / 2}`.
* `Papers.«arxiv-2610.11369».IsEntireSeparableSolution`,
  `Papers.«arxiv-2610.11369».IsEntireConvexDivSolution`: entire `C²` divergence-form solutions.
* `Papers.«arxiv-2610.11369».pMin`, `Papers.«arxiv-2610.11369».criticalGrowthExp`,
  `Papers.«arxiv-2610.11369».HasGrowthAtInfty`, `Papers.«arxiv-2610.11369».IsAffineOnEuclidean`,
  `Papers.«arxiv-2610.11369».giaquintaExponent`, `Papers.«arxiv-2610.11369».giaquintaComponent`.

## Source correspondence

* `arXiv:2610.11369` (`Giaquinta.tex:36-108, 121-132`): Section 1 equations `(1.1)`
  (`giaquintaComponent`), `(1.2)` (`separableDensity`), `(1.3)–(1.4)` (`IsAnisotropicElliptic1D`,
  `IsAnisotropicElliptic`), `(1.5)` (`IsEntireSeparableSolution`), `(1.7)–(1.8)`
  (`HasGrowthAtInfty`, `pMin`, `criticalGrowthExp`), Remark 1.2 (`giaquintaExponent`),
  Remark 1.4 (`IsNondegenerateElliptic1D`), and Section 2 (`IsEntireConvexDivSolution` for
  Lemma 2.1).
-/

public section

noncomputable section

namespace Papers.arxiv_2610_11369

open Filter Topology
open scoped ContDiff Gradient InnerProductSpace

section CoordinateDerivatives

/-- The `i`-th coordinate partial derivative `∂_i u(x)` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def partialDeriv (n : ℕ) (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

theorem partialDeriv_def (n : ℕ) (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i u x = fderiv ℝ u x (EuclideanSpace.single i 1) := rfl

/-- Inner product of `∇ u x` with the `i`-th basis vector equals `partialDeriv n i u x`. -/
theorem inner_gradient_single (n : ℕ) (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ u x, EuclideanSpace.single i 1⟫_ℝ = partialDeriv n i u x := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, partialDeriv_def]

@[simp]
theorem gradient_apply_coord (n : ℕ) (i : Fin n) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ u x i = partialDeriv n i u x := by
  have h := inner_gradient_single n i u x
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h

/-- Expansion of the gradient `∇ u x` in the standard coordinate basis via `partialDeriv`. -/
theorem gradient_eq_sum_partialDeriv (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ u x = ∑ i : Fin n, partialDeriv n i u x • EuclideanSpace.single i 1 := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

/-- Euclidean inner product of two gradients expressed as a sum of coordinate partial
derivatives. -/
theorem inner_gradient_eq_sum (n : ℕ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪∇ u x, ∇ v x⟫_ℝ = ∑ i : Fin n, partialDeriv n i u x * partialDeriv n i v x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- Evaluation of the Fréchet derivative `fderiv ℝ u x` on a vector `v` in coordinate form. -/
theorem fderiv_apply_eq_sum_partialDeriv (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ u x v = ∑ i : Fin n, v i * partialDeriv n i u x := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i 1 := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, partialDeriv_def]

/-- Regularity transfer: if `u ∈ C^{m+1}(ℝⁿ)`, then `∂_i u ∈ C^m(ℝⁿ)`. -/
theorem contDiff_partialDeriv (n : ℕ) (i : Fin n) {m : WithTop ℕ∞}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ (m + 1) u) :
    ContDiff ℝ m (partialDeriv n i u) := by
  have h1 : ContDiff ℝ m (fderiv ℝ u) := hu.fderiv_right le_rfl
  exact h1.clm_apply contDiff_const

/-- Pointwise differentiability of `∂_i u` for `u ∈ C²(ℝⁿ)`. -/
theorem differentiableAt_partialDeriv (n : ℕ) (i : Fin n)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : ContDiff ℝ 2 u) :
    DifferentiableAt ℝ (partialDeriv n i u) x :=
  ((contDiff_partialDeriv n i (m := 1) hu).differentiable one_ne_zero) x

/-- Chain rule for coordinate partial derivatives of a scalar composition `g ∘ w`. -/
theorem partialDeriv_comp_deriv (n : ℕ) (i : Fin n) {g : ℝ → ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hg : DifferentiableAt ℝ g (w x)) (hw : DifferentiableAt ℝ w x) :
    partialDeriv n i (fun y ↦ g (w y)) x = deriv g (w x) * partialDeriv n i w x := by
  rw [partialDeriv_def, partialDeriv_def]
  change (fderiv ℝ (g ∘ w) x) (EuclideanSpace.single i 1) = _
  rw [fderiv_comp x hg.hasFDerivAt.differentiableAt hw]
  simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]

end CoordinateDerivatives

section StructureAndEquations

/-- Separated-variable density `f(P) = ∑_{i=1}^n f_i(P_i)`. -/
@[expose] def separableDensity (n : ℕ) (f : Fin n → ℝ → ℝ) (P : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, f i (P i)

theorem separableDensity_def (n : ℕ) (f : Fin n → ℝ → ℝ) (P : EuclideanSpace ℝ (Fin n)) :
    separableDensity n f P = ∑ i : Fin n, f i (P i) := rfl

/-- Single-component anisotropic ellipticity conditions: `g ∈ C²(ℝ)`, `p ≥ 2`, `0 < λ ≤ Λ`,
`g'(0) = 0`, and `λ |t|^{p-2} ≤ g''(t) ≤ Λ |t|^{p-2}` for all `t ∈ ℝ`. -/
def IsAnisotropicElliptic1D (p lam Lam : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧
  2 ≤ p ∧
  0 < lam ∧
  lam ≤ Lam ∧
  deriv g 0 = 0 ∧
  ∀ t : ℝ, lam * |t| ^ (p - 2) ≤ deriv (deriv g) t ∧ deriv (deriv g) t ≤ Lam * |t| ^ (p - 2)

/-- Full anisotropic ellipticity conditions across all `n` coordinates. -/
def IsAnisotropicElliptic (n : ℕ) (p lam Lam : Fin n → ℝ) (f : Fin n → ℝ → ℝ) : Prop :=
  ∀ i : Fin n, IsAnisotropicElliptic1D (p i) (lam i) (Lam i) (f i)

/-- Nondegenerate power-growth ellipticity condition: `g ∈ C²(ℝ)`, `p ≥ 2`, `0 < λ ≤ Λ`,
`g'(0) = 0`, and `λ (1 + t²)^{(p-2)/2} ≤ g''(t) ≤ Λ (1 + t²)^{(p-2)/2}` for all `t ∈ ℝ`. -/
def IsNondegenerateElliptic1D (p lam Lam : ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 g ∧
  2 ≤ p ∧
  0 < lam ∧
  lam ≤ Lam ∧
  deriv g 0 = 0 ∧
  ∀ t : ℝ, lam * (1 + t ^ 2) ^ ((p - 2) / 2) ≤ deriv (deriv g) t ∧
    deriv (deriv g) t ≤ Lam * (1 + t ^ 2) ^ ((p - 2) / 2)

/-- Entire `C²(ℝⁿ)` solution of the separated-variable divergence equation
`∑_{i=1}^n ∂_i(f_i'(∂_i u)) = 0` on `ℝⁿ`. -/
def IsEntireSeparableSolution (n : ℕ) (f : Fin n → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
  ∀ x : EuclideanSpace ℝ (Fin n),
    ∑ i : Fin n, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x = 0

/-- General entire `C²(ℝⁿ)` solution of `div(∇F(∇v)) = 0` for a convex `C²` density `F`. -/
def IsEntireConvexDivSolution (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ConvexOn ℝ Set.univ F ∧
  ContDiff ℝ 2 F ∧
  ContDiff ℝ 2 v ∧
  ∀ x : EuclideanSpace ℝ (Fin n),
    ∑ j : Fin n, partialDeriv n j (fun y ↦ partialDeriv n j F (∇ v y)) x = 0

theorem isAnisotropicElliptic1D_iff (p lam Lam : ℝ) (g : ℝ → ℝ) :
    IsAnisotropicElliptic1D p lam Lam g ↔
      ContDiff ℝ 2 g ∧ 2 ≤ p ∧ 0 < lam ∧ lam ≤ Lam ∧ deriv g 0 = 0 ∧
      ∀ t : ℝ, lam * |t| ^ (p - 2) ≤ deriv (deriv g) t ∧
        deriv (deriv g) t ≤ Lam * |t| ^ (p - 2) := Iff.rfl

theorem isAnisotropicElliptic_iff (n : ℕ) (p lam Lam : Fin n → ℝ) (f : Fin n → ℝ → ℝ) :
    IsAnisotropicElliptic n p lam Lam f ↔
      ∀ i : Fin n, IsAnisotropicElliptic1D (p i) (lam i) (Lam i) (f i) := Iff.rfl

theorem isNondegenerateElliptic1D_iff (p lam Lam : ℝ) (g : ℝ → ℝ) :
    IsNondegenerateElliptic1D p lam Lam g ↔
      ContDiff ℝ 2 g ∧ 2 ≤ p ∧ 0 < lam ∧ lam ≤ Lam ∧ deriv g 0 = 0 ∧
      ∀ t : ℝ, lam * (1 + t ^ 2) ^ ((p - 2) / 2) ≤ deriv (deriv g) t ∧
        deriv (deriv g) t ≤ Lam * (1 + t ^ 2) ^ ((p - 2) / 2) := Iff.rfl

theorem isEntireSeparableSolution_iff (n : ℕ) (f : Fin n → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntireSeparableSolution n f u ↔
      ContDiff ℝ 2 u ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin n, partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x = 0 :=
  Iff.rfl

theorem isEntireConvexDivSolution_iff (n : ℕ) (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsEntireConvexDivSolution n F v ↔
      ConvexOn ℝ Set.univ F ∧ ContDiff ℝ 2 F ∧ ContDiff ℝ 2 v ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ j : Fin n, partialDeriv n j (fun y ↦ partialDeriv n j F (∇ v y)) x = 0 := Iff.rfl

/-- Nonnegativity of `g''(t)` for a 1D anisotropic elliptic density. -/
theorem IsAnisotropicElliptic1D.second_deriv_nonneg {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) (t : ℝ) :
    0 ≤ deriv (deriv g) t := by
  have h1 := (hg.2.2.2.2.2 t).1
  have hpos : 0 ≤ lam * |t| ^ (p - 2) :=
    mul_nonneg hg.2.2.1.le (Real.rpow_nonneg (abs_nonneg t) _)
  exact hpos.trans h1

/-- Strict positivity of `g''(t)` away from `t = 0` for a 1D anisotropic elliptic density. -/
theorem IsAnisotropicElliptic1D.second_deriv_pos_of_ne_zero {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) {t : ℝ} (ht : t ≠ 0) :
    0 < deriv (deriv g) t := by
  have h1 := (hg.2.2.2.2.2 t).1
  have hpos : 0 < lam * |t| ^ (p - 2) :=
    mul_pos hg.2.2.1 (Real.rpow_pos_of_pos (abs_pos.mpr ht) _)
  exact hpos.trans_le h1

/-- Convexity of a 1D anisotropic elliptic density on `ℝ`. -/
theorem IsAnisotropicElliptic1D.convexOn {p lam Lam : ℝ} {g : ℝ → ℝ}
    (hg : IsAnisotropicElliptic1D p lam Lam g) :
    ConvexOn ℝ Set.univ g := by
  have hcd1 : ContDiff ℝ 1 g := hg.1.of_le (by norm_num)
  refine convexOn_of_deriv2_nonneg convex_univ hg.1.continuous.continuousOn
    (fun x _ ↦ (hcd1.differentiable one_ne_zero x).differentiableWithinAt)
    (fun x _ ↦ (hg.1.differentiable_deriv_two x).differentiableWithinAt) ?_
  intro x _
  exact hg.second_deriv_nonneg x

/-- `C²` regularity of the separated-variable density `separableDensity n f`. -/
theorem IsAnisotropicElliptic.contDiff_separableDensity {n : ℕ} {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f) :
    ContDiff ℝ 2 (separableDensity n f) := by
  have heq : separableDensity n f = fun P ↦ ∑ i : Fin n, f i (P i) :=
    funext (separableDensity_def n f)
  rw [heq]
  have hterm : ∀ i : Fin n, ContDiff ℝ 2 (fun P : EuclideanSpace ℝ (Fin n) ↦ f i (P i)) := by
    intro i
    have hproj : ContDiff ℝ 2 (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
      ContinuousLinearMap.contDiff _
    exact (hf i).1.comp hproj
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s ha ih =>
    have hfun : (fun P : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a s, f i (P i)) =
        fun P ↦ f a (P a) + ∑ i ∈ s, f i (P i) := by
      ext P; exact Finset.sum_insert ha
    rw [hfun]
    exact ContDiff.add (hterm a) ih

/-- Global convexity of the separated-variable density `separableDensity n f` on `ℝⁿ`. -/
theorem IsAnisotropicElliptic.convexOn_separableDensity {n : ℕ} {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f) :
    ConvexOn ℝ Set.univ (separableDensity n f) := by
  have heq : separableDensity n f = fun P ↦ ∑ i : Fin n, f i (P i) :=
    funext (separableDensity_def n f)
  rw [heq]
  have hterm : ∀ i : Fin n, ConvexOn ℝ Set.univ (fun P : EuclideanSpace ℝ (Fin n) ↦ f i (P i)) :=
    fun i ↦ (hf i).convexOn.comp_linearMap (EuclideanSpace.proj i).toLinearMap
  induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) convex_univ
  | @insert a s ha ih =>
    have hfun : (fun P : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a s, f i (P i)) =
        fun P ↦ f a (P a) + ∑ i ∈ s, f i (P i) := by
      ext P; exact Finset.sum_insert ha
    rw [hfun]
    exact (hterm a).add ih

/-- Coordinate partial derivative of `separableDensity n f` equals `deriv (f i) (P i)`. -/
theorem partialDeriv_separableDensity {n : ℕ} {f : Fin n → ℝ → ℝ}
    (hf : ∀ i : Fin n, Differentiable ℝ (f i)) (i : Fin n)
    (P : EuclideanSpace ℝ (Fin n)) :
    partialDeriv n i (separableDensity n f) P = deriv (f i) (P i) := by
  rw [partialDeriv_def]
  have heq : separableDensity n f =
      ∑ k ∈ Finset.univ, fun Q : EuclideanSpace ℝ (Fin n) ↦ f k (Q k) := by
    ext Q
    simp [separableDensity_def]
  rw [heq]
  have hd : HasFDerivAt (∑ k ∈ Finset.univ, fun Q : EuclideanSpace ℝ (Fin n) ↦ f k (Q k))
      (∑ k ∈ Finset.univ, deriv (f k) (P k) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) P := by
    refine HasFDerivAt.sum fun k _ ↦ ?_
    exact (hf k (P k)).hasDerivAt.comp_hasFDerivAt P
      (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  rw [hd.fderiv]
  simp [sum_apply]

/-- An entire separable divergence solution under anisotropic ellipticity satisfies the general
convex divergence equation `IsEntireConvexDivSolution`. -/
theorem IsAnisotropicElliptic.toIsEntireConvexDivSolution {n : ℕ} {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsEntireSeparableSolution n f u) :
    IsEntireConvexDivSolution n (separableDensity n f) u := by
  have hf_diff : ∀ i : Fin n, Differentiable ℝ (f i) :=
    fun i ↦ ((hf i).1.of_le (by norm_num)).differentiable one_ne_zero
  refine ⟨hf.convexOn_separableDensity, hf.contDiff_separableDensity, hu.1, fun x ↦ ?_⟩
  have heq : ∀ j : Fin n,
      (fun y ↦ partialDeriv n j (separableDensity n f) (∇ u y)) =
        (fun y ↦ deriv (f j) (partialDeriv n j u y)) := by
    intro j
    ext y
    rw [partialDeriv_separableDensity hf_diff j (∇ u y), gradient_apply_coord]
  simp_rw [heq]
  exact hu.2 x

/-- Equivalence between divergence form `∑ ∂_i (f_i'(∂_i u)) = 0` and expanded nondivergence form
`∑ f_i''(∂_i u) ∂_i ∂_i u = 0` for `C²` functions `f_i` and `u`. -/
theorem isEntireSeparableSolution_iff_second_deriv {n : ℕ} {p lam Lam : Fin n → ℝ}
    {f : Fin n → ℝ → ℝ} (hf : IsAnisotropicElliptic n p lam Lam f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsEntireSeparableSolution n f u ↔
      ContDiff ℝ 2 u ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin n, deriv (deriv (f i)) (partialDeriv n i u x) *
          partialDeriv n i (partialDeriv n i u) x = 0 := by
  refine ⟨fun hu ↦ ⟨hu.1, fun x ↦ ?_⟩, fun ⟨hu2, heq⟩ ↦ ⟨hu2, fun x ↦ ?_⟩⟩
  · have hsum := hu.2 x
    have hterm : ∀ i : Fin n,
        partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x =
          deriv (deriv (f i)) (partialDeriv n i u x) *
            partialDeriv n i (partialDeriv n i u) x := by
      intro i
      exact partialDeriv_comp_deriv n i ((hf i).1.differentiable_deriv_two _)
        (differentiableAt_partialDeriv n i hu.1)
    simp_rw [hterm] at hsum
    exact hsum
  · have hsum := heq x
    have hterm : ∀ i : Fin n,
        partialDeriv n i (fun y ↦ deriv (f i) (partialDeriv n i u y)) x =
          deriv (deriv (f i)) (partialDeriv n i u x) *
            partialDeriv n i (partialDeriv n i u) x := by
      intro i
      exact partialDeriv_comp_deriv n i ((hf i).1.differentiable_deriv_two _)
        (differentiableAt_partialDeriv n i hu2)
    simp_rw [hterm]
    exact hsum

end StructureAndEquations

section GrowthAndExponents

/-- Minimum exponent `p_min := min {p_i : i = 1, ..., n}`. -/
@[expose] def pMin (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) p

/-- Every coordinate exponent `p i` bounds `pMin n hn p` from above. -/
theorem pMin_le (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) (i : Fin n) :
    pMin n hn p ≤ p i :=
  Finset.inf'_le p (Finset.mem_univ i)

theorem le_pMin_iff (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) (c : ℝ) :
    c ≤ pMin n hn p ↔ ∀ i : Fin n, c ≤ p i := by
  simp [pMin]

/-- Critical growth exponent `β := (p_min + 2 - n) / p_min`. -/
@[expose] def criticalGrowthExp (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) : ℝ :=
  (pMin n hn p + 2 - (n : ℝ)) / pMin n hn p

theorem criticalGrowthExp_def (n : ℕ) (hn : 1 ≤ n) (p : Fin n → ℝ) :
    criticalGrowthExp n hn p = (pMin n hn p + 2 - (n : ℝ)) / pMin n hn p := rfl

/-- Nonnegativity of `criticalGrowthExp` under the low-dimensional condition `n ≤ 2 + p_min`. -/
theorem criticalGrowthExp_nonneg_of_le (n : ℕ) (hn : 1 ≤ n) {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, 2 ≤ p i) (hdim : (n : ℝ) ≤ 2 + pMin n hn p) :
    0 ≤ criticalGrowthExp n hn p := by
  rw [criticalGrowthExp_def]
  have hpmin : 2 ≤ pMin n hn p := (le_pMin_iff n hn p 2).mpr hp
  exact div_nonneg (by linarith) (by linarith)

/-- Upper bound `criticalGrowthExp n hn p ≤ 1` in dimension `n ≥ 2`. -/
theorem criticalGrowthExp_le_one (n : ℕ) (hn : 1 ≤ n) {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, 2 ≤ p i) (hn2 : 2 ≤ n) :
    criticalGrowthExp n hn p ≤ 1 := by
  rw [criticalGrowthExp_def]
  have hpmin : 2 ≤ pMin n hn p := (le_pMin_iff n hn p 2).mpr hp
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  rw [div_le_one (by linarith)]
  linarith

/-- Critical exponent inequality `(n - 2) + p_i (β - 1) ≤ 0` for all coordinates `i`. -/
theorem criticalGrowthExp_exponent_bound (n : ℕ) (hn : 1 ≤ n) {p : Fin n → ℝ}
    (hp : ∀ i : Fin n, 2 ≤ p i) (hn2 : 2 ≤ n) (i : Fin n) :
    (n : ℝ) - 2 + p i * (criticalGrowthExp n hn p - 1) ≤ 0 := by
  have hpmin : 2 ≤ pMin n hn p := (le_pMin_iff n hn p 2).mpr hp
  have hpmin_pos : 0 < pMin n hn p := by linarith
  have hβ_sub : criticalGrowthExp n hn p - 1 = (2 - (n : ℝ)) / pMin n hn p := by
    rw [criticalGrowthExp_def]
    field_simp
    ring
  have hβ_le : criticalGrowthExp n hn p ≤ 1 := criticalGrowthExp_le_one n hn hp hn2
  calc (n : ℝ) - 2 + p i * (criticalGrowthExp n hn p - 1)
      ≤ (n : ℝ) - 2 + pMin n hn p * (criticalGrowthExp n hn p - 1) := by
        have hnonpos : criticalGrowthExp n hn p - 1 ≤ 0 := sub_nonpos.mpr hβ_le
        have hpi : pMin n hn p ≤ p i := pMin_le n hn p i
        nlinarith
    _ = (n : ℝ) - 2 + pMin n hn p * ((2 - (n : ℝ)) / pMin n hn p) := by rw [hβ_sub]
    _ = 0 := by field_simp; ring

/-- Asymptotic power growth condition `limsup_{|x| → ∞} |u(x)| / |x|^β < ∞`. -/
def HasGrowthAtInfty (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) : Prop :=
  Filter.limsup (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (|u x| / ‖x‖ ^ β))
    (Filter.cocompact (EuclideanSpace ℝ (Fin n))) < ⊤

/-- Affine function `u(x) = ∑_{i=1}^n c_i x_i + c_0` on `EuclideanSpace ℝ (Fin n)`. -/
def IsAffineOnEuclidean (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ (c₀ : ℝ) (c : Fin n → ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
    u x = (∑ i : Fin n, c i * x i) + c₀

/-- Exponents of Giaquinta's example: `p_1 = ... = p_{n-1} = 2`, `p_n = 4`. -/
@[expose] def giaquintaExponent (n : ℕ) (i : Fin n) : ℝ :=
  if i.val + 1 < n then 2 else 4

/-- Component densities of Giaquinta's functional: `f_i(t) = t²` for `i < n` and
`f_n(t) = (1 / 2) t⁴`. -/
@[expose] def giaquintaComponent (n : ℕ) (i : Fin n) (t : ℝ) : ℝ :=
  if i.val + 1 < n then t ^ 2 else (1 / 2 : ℝ) * t ^ 4

theorem hasGrowthAtInfty_iff (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) (β : ℝ) :
    HasGrowthAtInfty n u β ↔
      Filter.limsup (fun x : EuclideanSpace ℝ (Fin n) ↦ ENNReal.ofReal (|u x| / ‖x‖ ^ β))
        (Filter.cocompact (EuclideanSpace ℝ (Fin n))) < ⊤ := Iff.rfl

theorem isAffineOnEuclidean_iff (n : ℕ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsAffineOnEuclidean n u ↔
      ∃ (c₀ : ℝ) (c : Fin n → ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        u x = (∑ i : Fin n, c i * x i) + c₀ := Iff.rfl

theorem giaquintaExponent_def (n : ℕ) (i : Fin n) :
    giaquintaExponent n i = if i.val + 1 < n then 2 else 4 := rfl

theorem giaquintaComponent_def (n : ℕ) (i : Fin n) (t : ℝ) :
    giaquintaComponent n i t =
      if i.val + 1 < n then t ^ 2 else (1 / 2 : ℝ) * t ^ 4 := rfl

end GrowthAndExponents

end Papers.arxiv_2610_11369

end
