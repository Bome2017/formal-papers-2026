module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ville Rinne, Yury Nikulin, Marko M. Mäkelä,
   "KKT conditions for optimization with generalized invex fuzzy functions", arXiv:2603.00125v1,
   https://arxiv.org/abs/2603.00125v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.ProperEfficiency
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Nonsmooth Scalar and Vector Invexity Definitions (`arXiv:2603.00125v1`, Sections 2–4)

Core Lipschitz, scalar nonsmooth invexity, and vector generalized invexity definitions for
`arXiv:2603.00125v1` (*KKT conditions for optimization with generalized invex fuzzy functions*,
Ville Rinne, Yury Nikulin, Marko M. Mäkelä), built on the canonical `Mathlib` and `PaperLib`
carriers `EuclideanSpace ℝ (Fin n)`, `VariationalAnalysis.IsLocallyLipschitzAt`,
`VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeGradSubdiff`,
`Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
`Multiobjective.IsGeoffrionProperlyEfficient`, and `Multiobjective.weightedObj`.

## Main declarations

- **Lipschitz regularity**: `IsLLCOn`, `IsLC`, `IsVectorLLCOn`, `IsVectorLC`.
- **Scalar nonsmooth invexity**: `reilandCone`, `IsInvexAtWRT`, `IsStrictlyInvexAtWRT`,
  `IsInvexOn`, `IsStrictlyInvexOn`, `IsPseudoinvexAtWRT`, `IsPseudoinvexOnWRT`,
  `IsPseudoinvexOn`, `IsStrictlyPseudoinvexOnWRT`, `IsQuasiinvexAtWRT`, `IsQuasiinvexOnWRT`,
  `IsQuasiinvexOn`.
- **Vector generalized invexity**: `ineqFeasibleSet`, `IsVInvexAtWRT`, `IsVInvexOn`,
  `IsVPseudoinvexAtWRT`, `IsVPseudoinvexOn`, `IsVQuasiinvexAtWRT`, `IsVQuasiinvexOn`,
  `IsVectorPseudoinvexAtWRT`, `IsVectorPseudoinvexOn`, `IsVectorQuasiinvexAtWRT`,
  `IsVectorQuasiinvexOn`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- `\label{def:LLC}` (L57–64): `IsLLCOn`, `isLLCOn_def`, `isLLCOn_iff`.
- `\label{def:LC}` (L66–72): `IsLC`, `isLC_def`, `isLC_iff`.
- Vector LLC / LC definition (L74–76): `IsVectorLLCOn`, `IsVectorLC`.
- `\label{def:Invex}` (L148–157) & `\label{thm:InvexGlobMin}` cone (L310–313): `IsInvexAtWRT`,
  `IsStrictlyInvexAtWRT`, `IsInvexOn`, `IsStrictlyInvexOn`, `reilandCone`.
- `\label{def:PInvex}` (L325–333): `IsPseudoinvexAtWRT`, `IsPseudoinvexOnWRT`, `IsPseudoinvexOn`,
  `IsStrictlyPseudoinvexOnWRT`.
- `\label{def:QInvex}` (L335–345): `IsQuasiinvexAtWRT`, `IsQuasiinvexOnWRT`, `IsQuasiinvexOn`.
- `\label{secPar}` feasible set (L356): `ineqFeasibleSet`.
- `\label{vinvex}` (L499–502): `IsVInvexAtWRT`, `IsVInvexOn`.
- `\label{q}` (L587–591): `IsVPseudoinvexAtWRT`, `IsVPseudoinvexOn`, `IsVectorPseudoinvexAtWRT`,
  `IsVectorPseudoinvexOn`.
- `\label{qq}` (L593–598): `IsVQuasiinvexAtWRT`, `IsVQuasiinvexOn`, `IsVectorQuasiinvexAtWRT`,
  `IsVectorQuasiinvexOn`.

## Formalization Notes

- `\label{def:PInvex}` (L325–333) and `\label{q}` (L587–591) write an existential Clarke
  subgradient quantifier `∃ ξ ∈ ∂_C f(u)` before the implication, whereas L331
  (`f°(u; η(x; u)) ≥ 0`), Reiland (1990), Mishra–Giorgi (2008), and the proofs in Section 6
  require the universal quantifier `∀ ξ ∈ ∂_C f(u)` (used here; see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 1. Local and Global Lipschitz Continuity on Euclidean Space -/

section Lipschitz

variable {n p : ℕ}

/-- Local Lipschitz continuity (LLC) of `f : EuclideanSpace ℝ (Fin n) → ℝ` on a set `X₀`,
requiring `VariationalAnalysis.IsLocallyLipschitzAt f x` at every `x ∈ X₀`. -/
def IsLLCOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ X₀, IsLocallyLipschitzAt f x

theorem isLLCOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLLCOn X₀ f ↔ ∀ x ∈ X₀, IsLocallyLipschitzAt f x := by rfl

@[simp, grind =]
theorem isLLCOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLLCOn X₀ f ↔ ∀ x ∈ X₀, IsLocallyLipschitzAt f x := by rfl

/-- Global Lipschitz continuity (LC) of `f : EuclideanSpace ℝ (Fin n) → ℝ` with a strictly
positive constant `L > 0`. -/
def IsLC (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ y z : EuclideanSpace ℝ (Fin n), |f y - f z| ≤ L * ‖y - z‖

theorem isLC_def (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLC f ↔ ∃ L : ℝ, 0 < L ∧ ∀ y z : EuclideanSpace ℝ (Fin n), |f y - f z| ≤ L * ‖y - z‖ := by
  rfl

@[simp, grind =]
theorem isLC_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsLC f ↔ ∃ L : ℝ, 0 < L ∧ ∀ y z : EuclideanSpace ℝ (Fin n), |f y - f z| ≤ L * ‖y - z‖ := by
  rfl

/-- Componentwise local Lipschitz continuity (LLC) of a vector-valued function
`F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ` on `X₀`. -/
def IsVectorLLCOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  ∀ i : Fin p, IsLLCOn X₀ (fun x ↦ F x i)

theorem isVectorLLCOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVectorLLCOn X₀ F ↔ ∀ i : Fin p, IsLLCOn X₀ (fun x ↦ F x i) := by rfl

@[simp, grind =]
theorem isVectorLLCOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVectorLLCOn X₀ F ↔ ∀ i : Fin p, IsLLCOn X₀ (fun x ↦ F x i) := by rfl

/-- Componentwise global Lipschitz continuity (LC) of a vector-valued function
`F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ`. -/
def IsVectorLC (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  ∀ i : Fin p, IsLC (fun x ↦ F x i)

theorem isVectorLC_def (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVectorLC F ↔ ∀ i : Fin p, IsLC (fun x ↦ F x i) := by rfl

@[simp, grind =]
theorem isVectorLC_iff {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVectorLC F ↔ ∀ i : Fin p, IsLC (fun x ↦ F x i) := by rfl

end Lipschitz

/-! ### 2. Single-Valued Nonsmooth Invex, Pseudoinvex, and Quasiinvex Functions -/

section ScalarInvex

variable {n : ℕ}

/-- Reiland's epigraphical cone `K_x(u) = ⋃_{λ ≥ 0} (λ ∂_C f(u)) × {λ (f(x) - f(u))}` in
`EuclideanSpace ℝ (Fin n) × ℝ` associated with `f` at `(x, u)`. -/
def reilandCone (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
  {z | ∃ lam : ℝ, 0 ≤ lam ∧ ∃ ξ ∈ clarkeGradSubdiff f u, z = (lam • ξ, lam * (f x - f u))}

theorem reilandCone_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    reilandCone f x u =
      {z | ∃ lam : ℝ, 0 ≤ lam ∧ ∃ ξ ∈ clarkeGradSubdiff f u,
        z = (lam • ξ, lam * (f x - f u))} := by rfl

@[simp, grind =]
theorem mem_reilandCone_iff {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x u : EuclideanSpace ℝ (Fin n)} {z : EuclideanSpace ℝ (Fin n) × ℝ} :
    z ∈ reilandCone f x u ↔
      ∃ lam : ℝ, 0 ≤ lam ∧ ∃ ξ ∈ clarkeGradSubdiff f u, z = (lam • ξ, lam * (f x - f u)) := by
  rfl

/-- Pointwise nonsmooth invexity of `f` at `u` on `X` with respect to kernel `η`: `f` is LLC at
`u` and `f x - f u ≥ ⟪ξ, η x u⟫_ℝ` for all `x ∈ X` and `ξ ∈ ∂_C f(u)`. -/
def IsInvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsLocallyLipschitzAt f u ∧
    ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u

theorem isInvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u := by rfl

@[simp, grind =]
theorem isInvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ ≤ f x - f u := by rfl

/-- Pointwise strict nonsmooth invexity of `f` at `u` on `X` with respect to `η`: `f` is LLC at
`u` and `f x - f u > ⟪ξ, η x u⟫_ℝ` for all `x ∈ X` with `x ≠ u` and `ξ ∈ ∂_C f(u)`. -/
def IsStrictlyInvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsLocallyLipschitzAt f u ∧
    ∀ x ∈ X, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ < f x - f u

theorem isStrictlyInvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsStrictlyInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ < f x - f u := by rfl

@[simp, grind =]
theorem isStrictlyInvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsStrictlyInvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u, ⟪ξ, η x u⟫_ℝ < f x - f u := by rfl

/-- Nonsmooth invexity of an LLC function `f` on `X₀` (`∃ η`, invex at every `u ∈ X₀`). -/
def IsInvexOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ u ∈ X₀, IsInvexAtWRT X₀ f u η

theorem isInvexOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsInvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsInvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isInvexOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsInvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsInvexAtWRT X₀ f u η := by rfl

/-- Strict nonsmooth invexity of an LLC function `f` on `X₀`. -/
def IsStrictlyInvexOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ u ∈ X₀, IsStrictlyInvexAtWRT X₀ f u η

theorem isStrictlyInvexOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsStrictlyInvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsStrictlyInvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isStrictlyInvexOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsStrictlyInvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsStrictlyInvexAtWRT X₀ f u η := by rfl

/-- Pointwise nonsmooth pseudoinvexity of `f` at `u` on `X` with respect to `η`: `f` is LLC at
`u` and `⟪ξ, η x u⟫_ℝ ≥ 0 ⟹ f x ≥ f u` for all `x ∈ X` and `ξ ∈ ∂_C f(u)` (equivalent to
`f°(u; η x u) ≥ 0 ⟹ f x ≥ f u`). -/
def IsPseudoinvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsLocallyLipschitzAt f u ∧
    ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, 0 ≤ ⟪ξ, η x u⟫_ℝ → f u ≤ f x

theorem isPseudoinvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPseudoinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, 0 ≤ ⟪ξ, η x u⟫_ℝ → f u ≤ f x := by rfl

@[simp, grind =]
theorem isPseudoinvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPseudoinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, 0 ≤ ⟪ξ, η x u⟫_ℝ → f u ≤ f x := by rfl

/-- Global nonsmooth pseudoinvexity of `f` on `X₀` with respect to a fixed kernel `η`. -/
def IsPseudoinvexOnWRT (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ u ∈ X₀, IsPseudoinvexAtWRT X₀ f u η

theorem isPseudoinvexOnWRT_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsPseudoinvexOnWRT X₀ f η ↔ ∀ u ∈ X₀, IsPseudoinvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isPseudoinvexOnWRT_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsPseudoinvexOnWRT X₀ f η ↔ ∀ u ∈ X₀, IsPseudoinvexAtWRT X₀ f u η := by rfl

/-- Nonsmooth pseudoinvexity of an LLC function `f` on `X₀`. -/
def IsPseudoinvexOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsPseudoinvexOnWRT X₀ f η

theorem isPseudoinvexOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPseudoinvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsPseudoinvexOnWRT X₀ f η := by rfl

@[simp, grind =]
theorem isPseudoinvexOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsPseudoinvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsPseudoinvexOnWRT X₀ f η := by rfl

/-- Strict nonsmooth pseudoinvexity of `f` on `X₀` with respect to `η`: `f` is LLC on `X₀` and for
all distinct `x, u ∈ X₀` and `ξ ∈ ∂_C f(u)`, `0 ≤ ⟪ξ, η x u⟫_ℝ` implies `f u < f x`. -/
def IsStrictlyPseudoinvexOnWRT (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsLLCOn X₀ f ∧
    ∀ u ∈ X₀, ∀ x ∈ X₀, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u, 0 ≤ ⟪ξ, η x u⟫_ℝ → f u < f x

theorem isStrictlyPseudoinvexOnWRT_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsStrictlyPseudoinvexOnWRT X₀ f η ↔
      IsLLCOn X₀ f ∧
        ∀ u ∈ X₀, ∀ x ∈ X₀, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u,
          0 ≤ ⟪ξ, η x u⟫_ℝ → f u < f x := by rfl

@[simp, grind =]
theorem isStrictlyPseudoinvexOnWRT_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsStrictlyPseudoinvexOnWRT X₀ f η ↔
      IsLLCOn X₀ f ∧
        ∀ u ∈ X₀, ∀ x ∈ X₀, x ≠ u → ∀ ξ ∈ clarkeGradSubdiff f u,
          0 ≤ ⟪ξ, η x u⟫_ℝ → f u < f x := by rfl

/-- Pointwise nonsmooth quasiinvexity of `f` at `u` on `X` with respect to `η`: `f` is LLC at `u`
and `f x ≤ f u ⟹ ⟪ξ, η x u⟫_ℝ ≤ 0` for all `x ∈ X` and `ξ ∈ ∂_C f(u)`. -/
def IsQuasiinvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  IsLocallyLipschitzAt f u ∧
    ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, f x ≤ f u → ⟪ξ, η x u⟫_ℝ ≤ 0

theorem isQuasiinvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsQuasiinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, f x ≤ f u → ⟪ξ, η x u⟫_ℝ ≤ 0 := by rfl

@[simp, grind =]
theorem isQuasiinvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsQuasiinvexAtWRT X f u η ↔
      IsLocallyLipschitzAt f u ∧
        ∀ x ∈ X, ∀ ξ ∈ clarkeGradSubdiff f u, f x ≤ f u → ⟪ξ, η x u⟫_ℝ ≤ 0 := by rfl

/-- Global nonsmooth quasiinvexity of `f` on `X₀` with respect to `η`. -/
def IsQuasiinvexOnWRT (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ u ∈ X₀, IsQuasiinvexAtWRT X₀ f u η

theorem isQuasiinvexOnWRT_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsQuasiinvexOnWRT X₀ f η ↔ ∀ u ∈ X₀, IsQuasiinvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isQuasiinvexOnWRT_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsQuasiinvexOnWRT X₀ f η ↔ ∀ u ∈ X₀, IsQuasiinvexAtWRT X₀ f u η := by rfl

/-- Nonsmooth quasiinvexity of an LLC function `f` on `X₀`. -/
def IsQuasiinvexOn (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      IsQuasiinvexOnWRT X₀ f η

theorem isQuasiinvexOn_def (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsQuasiinvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsQuasiinvexOnWRT X₀ f η := by rfl

@[simp, grind =]
theorem isQuasiinvexOn_iff {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsQuasiinvexOn X₀ f ↔
      IsLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          IsQuasiinvexOnWRT X₀ f η := by rfl

end ScalarInvex

/-! ### 3. Vector Minimization and Generalized Vector Invexity -/

section VectorInvex

variable {n m : ℕ} {ι : Type*}

/-- Inequality-constrained feasible set `{x ∈ ℝⁿ | ∀ j, g j x ≤ 0}` for Section 4 VMPs. -/
def ineqFeasibleSet (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ j : Fin m, g j x ≤ 0}

theorem ineqFeasibleSet_def (g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    ineqFeasibleSet g = {x | ∀ j : Fin m, g j x ≤ 0} := by rfl

@[simp, grind =]
theorem mem_ineqFeasibleSet_iff {g : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ ineqFeasibleSet g ↔ ∀ j : Fin m, g j x ≤ 0 := by rfl

/-- Pointwise `V`-invexity of an `ι`-indexed vector function `F` at `u` on `X` with respect to
kernel `η`: each component is LLC at `u` and admits positive scaling `β x u i > 0` with
`β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i` for all `x ∈ X` and `ξ ∈ ∂_C F_i(u)`. -/
def IsVInvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
      (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
        ∀ x ∈ X, ∀ i : ι, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
          β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i

theorem isVInvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsVInvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ i : ι, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
              β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i := by rfl

@[simp, grind =]
theorem isVInvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsVInvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ i : ι, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
              β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i := by rfl

/-- Global `V`-invexity of a vector-valued function `F : ℝⁿ → Fin p → ℝ` on `X₀`. -/
def IsVInvexOn {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  IsVectorLLCOn X₀ F ∧
    ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
      (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
        ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
          β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i

theorem isVInvexOn_def {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVInvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
              β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i := by rfl

@[simp, grind =]
theorem isVInvexOn_iff {p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVInvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, ∀ ξ ∈ clarkeGradSubdiff (fun y ↦ F y i) u,
              β x u i * ⟪ξ, η x u⟫_ℝ ≤ F x i - F u i := by rfl

/-- Pointwise `V`-pseudoinvexity of an `[Fintype ι]` vector function `F` at `u` on `X` with respect
to `η`: each component is LLC at `u` and there exist positive weights `β x u i > 0` such that
`∑ i, ⟪ξ i, η x u⟫_ℝ ≥ 0 ⟹ ∑ i, β x u i * (F x i - F u i) ≥ 0` for all `ξ i ∈ ∂_C F_i(u)`. -/
def IsVPseudoinvexAtWRT [Fintype ι] (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
      (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
        ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
          (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
            0 ≤ (∑ i : ι, ⟪ξ i, η x u⟫_ℝ) → 0 ≤ ∑ i : ι, β x u i * (F x i - F u i)

theorem isVPseudoinvexAtWRT_def [Fintype ι] (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsVPseudoinvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
              (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                0 ≤ (∑ i : ι, ⟪ξ i, η x u⟫_ℝ) → 0 ≤ ∑ i : ι, β x u i * (F x i - F u i) := by
  rfl

@[simp, grind =]
theorem isVPseudoinvexAtWRT_iff [Fintype ι] {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsVPseudoinvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
              (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                0 ≤ (∑ i : ι, ⟪ξ i, η x u⟫_ℝ) → 0 ≤ ∑ i : ι, β x u i * (F x i - F u i) := by
  rfl

/-- Global `V`-pseudoinvexity of `F : ℝⁿ → Fin p → ℝ` on `X₀`. -/
def IsVPseudoinvexOn {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  IsVectorLLCOn X₀ F ∧
    ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
      (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
        ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
          (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
            0 ≤ (∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ) →
              0 ≤ ∑ i : Fin p, β x u i * (F x i - F u i)

theorem isVPseudoinvexOn_def {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVPseudoinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
              (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                0 ≤ (∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ) →
                  0 ≤ ∑ i : Fin p, β x u i * (F x i - F u i) := by rfl

@[simp, grind =]
theorem isVPseudoinvexOn_iff {p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVPseudoinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
              (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                0 ≤ (∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ) →
                  0 ≤ ∑ i : Fin p, β x u i * (F x i - F u i) := by rfl

/-- Pointwise `V`-quasiinvexity of an `[Fintype ι]` vector function `F` at `u` on `X` with respect
to `η`: each component is LLC at `u` and there exist positive weights `β x u i > 0` such that
`∑ i, β x u i * (F x i - F u i) ≤ 0 ⟹ ∑ i, ⟪ξ i, η x u⟫_ℝ ≤ 0` for all `ξ i ∈ ∂_C F_i(u)`. -/
def IsVQuasiinvexAtWRT [Fintype ι] (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
    ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
      (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
        ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
          (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
            (∑ i : ι, β x u i * (F x i - F u i) ≤ 0) → ∑ i : ι, ⟪ξ i, η x u⟫_ℝ ≤ 0

theorem isVQuasiinvexAtWRT_def [Fintype ι] (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsVQuasiinvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
              (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                (∑ i : ι, β x u i * (F x i - F u i) ≤ 0) → ∑ i : ι, ⟪ξ i, η x u⟫_ℝ ≤ 0 := by
  rfl

@[simp, grind =]
theorem isVQuasiinvexAtWRT_iff [Fintype ι] {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsVQuasiinvexAtWRT X F u η ↔
      (∀ i : ι, IsLocallyLipschitzAt (fun y ↦ F y i) u) ∧
        ∃ β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ι → ℝ,
          (∀ x ∈ X, ∀ i : ι, 0 < β x u i) ∧
            ∀ x ∈ X, ∀ ξ : ι → EuclideanSpace ℝ (Fin n),
              (∀ i : ι, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                (∑ i : ι, β x u i * (F x i - F u i) ≤ 0) → ∑ i : ι, ⟪ξ i, η x u⟫_ℝ ≤ 0 := by
  rfl

/-- Global `V`-quasiinvexity of `F : ℝⁿ → Fin p → ℝ` on `X₀`. -/
def IsVQuasiinvexOn {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  IsVectorLLCOn X₀ F ∧
    ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
      (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
      (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
        ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
          (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
            (∑ i : Fin p, β x u i * (F x i - F u i) ≤ 0) →
              ∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ ≤ 0

theorem isVQuasiinvexOn_def {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVQuasiinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
              (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                (∑ i : Fin p, β x u i * (F x i - F u i) ≤ 0) →
                  ∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ ≤ 0 := by rfl

@[simp, grind =]
theorem isVQuasiinvexOn_iff {p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVQuasiinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
          (β : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Fin p → ℝ),
          (∀ x ∈ X₀, ∀ u ∈ X₀, ∀ i : Fin p, 0 < β x u i) ∧
            ∀ x ∈ X₀, ∀ u ∈ X₀, ∀ ξ : Fin p → EuclideanSpace ℝ (Fin n),
              (∀ i : Fin p, ξ i ∈ clarkeGradSubdiff (fun y ↦ F y i) u) →
                (∑ i : Fin p, β x u i * (F x i - F u i) ≤ 0) →
                  ∑ i : Fin p, ⟪ξ i, η x u⟫_ℝ ≤ 0 := by rfl

/-- Componentwise pseudoinvexity of a vector function `F` at `u` on `X` w.r.t. a common `η`. -/
def IsVectorPseudoinvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ i : ι, IsPseudoinvexAtWRT X (fun y ↦ F y i) u η

theorem isVectorPseudoinvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsVectorPseudoinvexAtWRT X F u η ↔ ∀ i : ι, IsPseudoinvexAtWRT X (fun y ↦ F y i) u η := by
  rfl

@[simp, grind =]
theorem isVectorPseudoinvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsVectorPseudoinvexAtWRT X F u η ↔ ∀ i : ι, IsPseudoinvexAtWRT X (fun y ↦ F y i) u η := by
  rfl

/-- Componentwise pseudoinvexity of `F : ℝⁿ → Fin p → ℝ` on `X₀` w.r.t. a common `η`. -/
def IsVectorPseudoinvexOn {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  IsVectorLLCOn X₀ F ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ i : Fin p, IsPseudoinvexOnWRT X₀ (fun y ↦ F y i) η

theorem isVectorPseudoinvexOn_def {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVectorPseudoinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ i : Fin p, IsPseudoinvexOnWRT X₀ (fun y ↦ F y i) η := by rfl

@[simp, grind =]
theorem isVectorPseudoinvexOn_iff {p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVectorPseudoinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ i : Fin p, IsPseudoinvexOnWRT X₀ (fun y ↦ F y i) η := by rfl

/-- Componentwise quasiinvexity of a vector function `F` at `u` on `X` w.r.t. a common `η`. -/
def IsVectorQuasiinvexAtWRT (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ i : ι, IsQuasiinvexAtWRT X (fun y ↦ F y i) u η

theorem isVectorQuasiinvexAtWRT_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → ι → ℝ) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsVectorQuasiinvexAtWRT X F u η ↔ ∀ i : ι, IsQuasiinvexAtWRT X (fun y ↦ F y i) u η := by
  rfl

@[simp, grind =]
theorem isVectorQuasiinvexAtWRT_iff {X : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → ι → ℝ} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsVectorQuasiinvexAtWRT X F u η ↔ ∀ i : ι, IsQuasiinvexAtWRT X (fun y ↦ F y i) u η := by
  rfl

/-- Componentwise quasiinvexity of `F : ℝⁿ → Fin p → ℝ` on `X₀` w.r.t. a common `η`. -/
def IsVectorQuasiinvexOn {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) : Prop :=
  IsVectorLLCOn X₀ F ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ i : Fin p, IsQuasiinvexOnWRT X₀ (fun y ↦ F y i) η

theorem isVectorQuasiinvexOn_def {p : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ) :
    IsVectorQuasiinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ i : Fin p, IsQuasiinvexOnWRT X₀ (fun y ↦ F y i) η := by rfl

@[simp, grind =]
theorem isVectorQuasiinvexOn_iff {p : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {F : EuclideanSpace ℝ (Fin n) → Fin p → ℝ} :
    IsVectorQuasiinvexOn X₀ F ↔
      IsVectorLLCOn X₀ F ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ i : Fin p, IsQuasiinvexOnWRT X₀ (fun y ↦ F y i) η := by rfl

end VectorInvex

end Papers.arxiv_2603_00125
