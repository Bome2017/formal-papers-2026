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

public import Papers.arxiv_2603_00125.Defs

/-!
# Fuzzy Intervals, Nondominance, and KKT Definitions (`arXiv:2603.00125v1`, Sections 5–6)

Fuzzy subsets, `α`-level sets (`α`-cuts), fuzzy intervals `ℱ(ℝ)`, endpoint functions `f^L` and
`f^R`, biobjective and scalarized `α`-cut reductions `VMP_α` and `P_α(λ(α))`, invex fuzzy
functions, fuzzy-valued optimization problems (FOP), `(weakly) f̃-nondominated` solutions, and
Clarke KKT optimality conditions for `arXiv:2603.00125v1`.

## Main declarations

- **Fuzzy sets and intervals**: `fuzzyAlphaCut`, `FuzzySubset`, `FuzzyInterval`,
  `FuzzyInterval.left`, `FuzzyInterval.right`, `fuzzyLeft`, `fuzzyRight`.
- **Fuzzy invexity and scalarization**: `vmpAlphaObj`, `scalarizedFuzzyObj`, `IsFuzzyLLCOn`,
  `IsFuzzyInvexAtWRT`, `IsStrictlyFuzzyInvexAtWRT`, `IsFuzzyInvexOn`, `IsStrictlyFuzzyInvexOn`.
- **Fuzzy optimization and KKT**: `FuzzyOptProblem`, `FuzzyOptProblem.IsFeasible`,
  `FuzzyOptProblem.feasibleSet`, `FuzzyOptProblem.activeSet`, `FuzzyOptProblem.activeFinset`,
  `FuzzyOptProblem.IsWeaklyFNondominated`, `FuzzyOptProblem.IsFNondominated`,
  `FuzzyOptProblem.SatisfiesKKTAt`.

## Source correspondence

Anchored to `paper1__1___1_.tex` (`arXiv:2603.00125v1`):

- Fuzzy subset & `α`-level set definitions (L689–708): `FuzzySubset`, `fuzzyAlphaCut`,
  `FuzzySubset.alphaCut`.
- Fuzzy-valued function & endpoint definitions (L792–815): `FuzzyInterval`, `FuzzyInterval.left`,
  `FuzzyInterval.right`, `fuzzyLeft`, `fuzzyRight`, `IsFuzzyLLCOn`.
- `\label{def:fuzzyInvex}` (L835–860): `IsFuzzyInvexAtWRT`, `IsStrictlyFuzzyInvexAtWRT`,
  `IsFuzzyInvexOn`, `IsStrictlyFuzzyInvexOn`.
- `\label{subFO}` & KKT definitions (L865–982, L1035–1052): `vmpAlphaObj`, `scalarizedFuzzyObj`,
  `FuzzyOptProblem`, `FuzzyOptProblem.IsFeasible`, `FuzzyOptProblem.feasibleSet`,
  `FuzzyOptProblem.activeSet`, `FuzzyOptProblem.activeFinset`,
  `FuzzyOptProblem.IsWeaklyFNondominated`, `FuzzyOptProblem.IsFNondominated`,
  `FuzzyOptProblem.SatisfiesKKTAt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_00125

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology Pointwise InnerProductSpace BigOperators

/-! ### 1. Fuzzy Subsets, `α`-Level Sets, and Fuzzy Intervals -/

/-- The `α`-level set (`α`-cut) `[ũ]^α` of a membership function `μ : E → ℝ`: `{x | α ≤ μ x}` for
`α ≠ 0`, and `closure (⋃_{β > 0} {x | β ≤ μ x})` when `α = 0`. -/
noncomputable def fuzzyAlphaCut {E : Type*} [TopologicalSpace E] (μ : E → ℝ) (α : ℝ) : Set E :=
  by classical exact if α = 0 then closure (⋃ β ∈ Set.Ioi (0 : ℝ), {x : E | β ≤ μ x})
    else {x : E | α ≤ μ x}

theorem fuzzyAlphaCut_def {E : Type*} [TopologicalSpace E] (μ : E → ℝ) (α : ℝ) :
    fuzzyAlphaCut μ α =
      by classical exact if α = 0 then closure (⋃ β ∈ Set.Ioi (0 : ℝ), {x : E | β ≤ μ x})
        else {x : E | α ≤ μ x} := by rfl

@[simp]
theorem fuzzyAlphaCut_zero {E : Type*} [TopologicalSpace E] (μ : E → ℝ) :
    fuzzyAlphaCut μ 0 = closure (⋃ β ∈ Set.Ioi (0 : ℝ), {x : E | β ≤ μ x}) := by
  classical simp [fuzzyAlphaCut]

theorem fuzzyAlphaCut_of_ne_zero {E : Type*} [TopologicalSpace E] (μ : E → ℝ)
    {α : ℝ} (hα : α ≠ 0) :
    fuzzyAlphaCut μ α = {x : E | α ≤ μ x} := by
  classical simp [fuzzyAlphaCut, hα]

/-- A fuzzy subset `ũ : S → [0, 1]` of an ambient space `E`, extended by `0` outside `S ⊆ E`. -/
@[ext]
structure FuzzySubset (E : Type*) where
  /-- Underlying crisp support carrier `S ⊆ E`. -/
  carrier : Set E
  /-- Degree-of-membership function `ũ : E → [0, 1]`. -/
  mem : E → ℝ
  /-- Membership values lie in `[0, 1]` on `carrier`. -/
  mem_Icc : ∀ x ∈ carrier, mem x ∈ Set.Icc (0 : ℝ) 1
  /-- Membership vanishes outside `carrier`. -/
  mem_eq_zero_of_notMem : ∀ x ∉ carrier, mem x = 0

/-- The `α`-level set `[ũ]^α` of a `FuzzySubset`. -/
noncomputable def FuzzySubset.alphaCut {E : Type*} [TopologicalSpace E]
    (u : FuzzySubset E) (α : ℝ) : Set E :=
  fuzzyAlphaCut u.mem α

theorem FuzzySubset.alphaCut_def {E : Type*} [TopologicalSpace E]
    (u : FuzzySubset E) (α : ℝ) :
    u.alphaCut α = fuzzyAlphaCut u.mem α := by rfl

@[simp]
theorem FuzzySubset.alphaCut_apply {E : Type*} [TopologicalSpace E]
    (u : FuzzySubset E) (α : ℝ) :
    u.alphaCut α = fuzzyAlphaCut u.mem α := by rfl

/-- A fuzzy interval `ũ ∈ ℱ(ℝ)` on `ℝ`: a normal, fuzzy-convex (quasi-concave) fuzzy set on `ℝ`
whose `α`-cuts `[ũ]^α` are compact for every `α ∈ [0, 1]`. -/
@[ext]
structure FuzzyInterval where
  /-- Membership function `ũ : ℝ → [0, 1]`. -/
  mem : ℝ → ℝ
  /-- Membership values lie in `[0, 1]`. -/
  mem_Icc : ∀ x : ℝ, mem x ∈ Set.Icc (0 : ℝ) 1
  /-- Normality: at least one point attains membership degree `1`. -/
  exists_mem_eq_one : ∃ x : ℝ, mem x = 1
  /-- Fuzzy convexity: `min (ũ x) (ũ y) ≤ ũ ((1 - t) x + t y)` for `t ∈ [0, 1]`. -/
  quasiconcave : ∀ ⦃x y t : ℝ⦄, 0 ≤ t → t ≤ 1 → min (mem x) (mem y) ≤ mem ((1 - t) * x + t * y)
  /-- Compactness of every `α`-level set `[ũ]^α` for `α ∈ [0, 1]`. -/
  isCompact_alphaCut : ∀ α ∈ Set.Icc (0 : ℝ) 1, IsCompact (fuzzyAlphaCut mem α)

/-- View a `FuzzyInterval` as a `FuzzySubset ℝ` with carrier `Set.univ`. -/
def FuzzyInterval.toFuzzySubset (u : FuzzyInterval) : FuzzySubset ℝ where
  carrier := Set.univ
  mem := u.mem
  mem_Icc x _ := u.mem_Icc x
  mem_eq_zero_of_notMem _ hx := False.elim (hx (Set.mem_univ _))

@[simp]
theorem FuzzyInterval.toFuzzySubset_mem (u : FuzzyInterval) : u.toFuzzySubset.mem = u.mem := by
  rfl

/-- The `α`-cut `[ũ]^α` of a `FuzzyInterval`. -/
noncomputable def FuzzyInterval.alphaCut (u : FuzzyInterval) (α : ℝ) : Set ℝ :=
  fuzzyAlphaCut u.mem α

theorem FuzzyInterval.alphaCut_def (u : FuzzyInterval) (α : ℝ) :
    u.alphaCut α = fuzzyAlphaCut u.mem α := by rfl

/-- Left endpoint `ũ^L(α) = inf [ũ]^α` of a `FuzzyInterval`. -/
noncomputable def FuzzyInterval.left (u : FuzzyInterval) (α : ℝ) : ℝ :=
  sInf (u.alphaCut α)

theorem FuzzyInterval.left_def (u : FuzzyInterval) (α : ℝ) :
    u.left α = sInf (u.alphaCut α) := by rfl

/-- Right endpoint `ũ^R(α) = sup [ũ]^α` of a `FuzzyInterval`. -/
noncomputable def FuzzyInterval.right (u : FuzzyInterval) (α : ℝ) : ℝ :=
  sSup (u.alphaCut α)

theorem FuzzyInterval.right_def (u : FuzzyInterval) (α : ℝ) :
    u.right α = sSup (u.alphaCut α) := by rfl

/-- Left-endpoint function `f^L(x, α)` of a fuzzy-valued function `f : X → ℱ(ℝ)`. -/
noncomputable def fuzzyLeft {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) : ℝ :=
  (f x).left α

theorem fuzzyLeft_def {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) :
    fuzzyLeft f x α = (f x).left α := by rfl

@[simp, grind =]
theorem fuzzyLeft_apply {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) :
    fuzzyLeft f x α = (f x).left α := by rfl

/-- Right-endpoint function `f^R(x, α)` of a fuzzy-valued function `f : X → ℱ(ℝ)`. -/
noncomputable def fuzzyRight {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) : ℝ :=
  (f x).right α

theorem fuzzyRight_def {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) :
    fuzzyRight f x α = (f x).right α := by rfl

@[simp, grind =]
theorem fuzzyRight_apply {X : Type*} (f : X → FuzzyInterval) (x : X) (α : ℝ) :
    fuzzyRight f x α = (f x).right α := by rfl

/-- Biobjective function `(f^L(·, α), f^R(·, α)) : X → Fin 2 → ℝ` of `VMP_α`. -/
noncomputable def vmpAlphaObj {X : Type*} (f : X → FuzzyInterval) (α : ℝ) (x : X) : Fin 2 → ℝ :=
  ![fuzzyLeft f x α, fuzzyRight f x α]

theorem vmpAlphaObj_def {X : Type*} (f : X → FuzzyInterval) (α : ℝ) (x : X) :
    vmpAlphaObj f α x = ![fuzzyLeft f x α, fuzzyRight f x α] := by rfl

@[simp]
theorem vmpAlphaObj_zero {X : Type*} (f : X → FuzzyInterval) (α : ℝ) (x : X) :
    vmpAlphaObj f α x 0 = fuzzyLeft f x α := by rfl

@[simp]
theorem vmpAlphaObj_one {X : Type*} (f : X → FuzzyInterval) (α : ℝ) (x : X) :
    vmpAlphaObj f α x 1 = fuzzyRight f x α := by rfl

/-- Scalarized objective `λ₁ f^L(x, α) + λ₂ f^R(x, α)` of `P_α(λ(α))`. -/
noncomputable def scalarizedFuzzyObj {X : Type*} (f : X → FuzzyInterval) (α : ℝ)
    (lam : Fin 2 → ℝ) (x : X) : ℝ :=
  lam 0 * fuzzyLeft f x α + lam 1 * fuzzyRight f x α

theorem scalarizedFuzzyObj_def {X : Type*} (f : X → FuzzyInterval) (α : ℝ)
    (lam : Fin 2 → ℝ) (x : X) :
    scalarizedFuzzyObj f α lam x = lam 0 * fuzzyLeft f x α + lam 1 * fuzzyRight f x α := by rfl

@[simp, grind =]
theorem scalarizedFuzzyObj_apply {X : Type*} (f : X → FuzzyInterval) (α : ℝ)
    (lam : Fin 2 → ℝ) (x : X) :
    scalarizedFuzzyObj f α lam x = lam 0 * fuzzyLeft f x α + lam 1 * fuzzyRight f x α := by rfl

/-! ### 2. Fuzzy Invexity, Fuzzy Optimization Problems, and Clarke KKT -/

/-- Local Lipschitz continuity of a fuzzy-valued function `f : ℝⁿ → ℱ(ℝ)` on `X₀`: both `f^L(·, α)`
and `f^R(·, α)` are LLC on `X₀` for every `α ∈ [0, 1]`. -/
def IsFuzzyLLCOn {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1,
    IsLLCOn X₀ (fun x ↦ fuzzyLeft f x α) ∧ IsLLCOn X₀ (fun x ↦ fuzzyRight f x α)

theorem isFuzzyLLCOn_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) :
    IsFuzzyLLCOn X₀ f ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsLLCOn X₀ (fun x ↦ fuzzyLeft f x α) ∧ IsLLCOn X₀ (fun x ↦ fuzzyRight f x α) := by rfl

@[simp, grind =]
theorem isFuzzyLLCOn_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} :
    IsFuzzyLLCOn X₀ f ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsLLCOn X₀ (fun x ↦ fuzzyLeft f x α) ∧ IsLLCOn X₀ (fun x ↦ fuzzyRight f x α) := by rfl

/-- Pointwise fuzzy invexity of `f : ℝⁿ → ℱ(ℝ)` at `u` on `X₀` w.r.t. `η`: for every `α ∈ [0, 1]`,
both `f^L(·, α)` and `f^R(·, α)` are LLC at `u` and satisfy the Clarke invex inequalities for all
`x ∈ X₀ \ {u}` (hence all `x ∈ X₀`). -/
def IsFuzzyInvexAtWRT {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1,
    IsLocallyLipschitzAt (fun x ↦ fuzzyLeft f x α) u ∧
    IsLocallyLipschitzAt (fun x ↦ fuzzyRight f x α) u ∧
    ∀ x ∈ X₀, x ≠ u →
      (∀ ξL ∈ clarkeGradSubdiff (fun y ↦ fuzzyLeft f y α) u,
        ⟪ξL, η x u⟫_ℝ ≤ fuzzyLeft f x α - fuzzyLeft f u α) ∧
      (∀ ξR ∈ clarkeGradSubdiff (fun y ↦ fuzzyRight f y α) u,
        ⟪ξR, η x u⟫_ℝ ≤ fuzzyRight f x α - fuzzyRight f u α)

theorem isFuzzyInvexAtWRT_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFuzzyInvexAtWRT X₀ f u η ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsLocallyLipschitzAt (fun x ↦ fuzzyLeft f x α) u ∧
        IsLocallyLipschitzAt (fun x ↦ fuzzyRight f x α) u ∧
        ∀ x ∈ X₀, x ≠ u →
          (∀ ξL ∈ clarkeGradSubdiff (fun y ↦ fuzzyLeft f y α) u,
            ⟪ξL, η x u⟫_ℝ ≤ fuzzyLeft f x α - fuzzyLeft f u α) ∧
          (∀ ξR ∈ clarkeGradSubdiff (fun y ↦ fuzzyRight f y α) u,
            ⟪ξR, η x u⟫_ℝ ≤ fuzzyRight f x α - fuzzyRight f u α) := by rfl

@[simp, grind =]
theorem isFuzzyInvexAtWRT_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsFuzzyInvexAtWRT X₀ f u η ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsLocallyLipschitzAt (fun x ↦ fuzzyLeft f x α) u ∧
        IsLocallyLipschitzAt (fun x ↦ fuzzyRight f x α) u ∧
        ∀ x ∈ X₀, x ≠ u →
          (∀ ξL ∈ clarkeGradSubdiff (fun y ↦ fuzzyLeft f y α) u,
            ⟪ξL, η x u⟫_ℝ ≤ fuzzyLeft f x α - fuzzyLeft f u α) ∧
          (∀ ξR ∈ clarkeGradSubdiff (fun y ↦ fuzzyRight f y α) u,
            ⟪ξR, η x u⟫_ℝ ≤ fuzzyRight f x α - fuzzyRight f u α) := by rfl

/-- Pointwise strict fuzzy invexity of `f : ℝⁿ → ℱ(ℝ)` at `u` on `X₀` w.r.t. `η`. -/
def IsStrictlyFuzzyInvexAtWRT {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1,
    IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
    IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η

theorem isStrictlyFuzzyInvexAtWRT_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) (u : EuclideanSpace ℝ (Fin n))
    (η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsStrictlyFuzzyInvexAtWRT X₀ f u η ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
        IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η := by rfl

@[simp, grind =]
theorem isStrictlyFuzzyInvexAtWRT_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} {u : EuclideanSpace ℝ (Fin n)}
    {η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsStrictlyFuzzyInvexAtWRT X₀ f u η ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyLeft f x α) u η ∧
        IsStrictlyInvexAtWRT X₀ (fun x ↦ fuzzyRight f x α) u η := by rfl

/-- Global fuzzy invexity of `f : ℝⁿ → ℱ(ℝ)` on `X₀`. -/
def IsFuzzyInvexOn {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) : Prop :=
  IsFuzzyLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ u ∈ X₀, IsFuzzyInvexAtWRT X₀ f u η

theorem isFuzzyInvexOn_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) :
    IsFuzzyInvexOn X₀ f ↔
      IsFuzzyLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsFuzzyInvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isFuzzyInvexOn_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} :
    IsFuzzyInvexOn X₀ f ↔
      IsFuzzyLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsFuzzyInvexAtWRT X₀ f u η := by rfl

/-- Global strict fuzzy invexity of `f : ℝⁿ → ℱ(ℝ)` on `X₀`. -/
def IsStrictlyFuzzyInvexOn {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) : Prop :=
  IsFuzzyLLCOn X₀ f ∧
    ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      ∀ u ∈ X₀, IsStrictlyFuzzyInvexAtWRT X₀ f u η

theorem isStrictlyFuzzyInvexOn_def {n : ℕ} (X₀ : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → FuzzyInterval) :
    IsStrictlyFuzzyInvexOn X₀ f ↔
      IsFuzzyLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsStrictlyFuzzyInvexAtWRT X₀ f u η := by rfl

@[simp, grind =]
theorem isStrictlyFuzzyInvexOn_iff {n : ℕ} {X₀ : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → FuzzyInterval} :
    IsStrictlyFuzzyInvexOn X₀ f ↔
      IsFuzzyLLCOn X₀ f ∧
        ∃ η : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
          ∀ u ∈ X₀, IsStrictlyFuzzyInvexAtWRT X₀ f u η := by rfl

/-- A fuzzy-valued optimization problem (FOP) on `ℝⁿ` with `m` inequality constraints `g_j(x) ≤ 0`
and `r` equality constraints `h_k(x) = 0`. -/
@[ext]
structure FuzzyOptProblem (n m r : ℕ) where
  /-- Fuzzy-valued objective function `f̃ : ℝⁿ → ℱ(ℝ)`. -/
  obj : EuclideanSpace ℝ (Fin n) → FuzzyInterval
  /-- Inequality constraint functions `g_j : ℝⁿ → ℝ` (`g_j(x) ≤ 0`). -/
  ineqCon : Fin m → EuclideanSpace ℝ (Fin n) → ℝ
  /-- Equality constraint functions `h_k : ℝⁿ → ℝ` (`h_k(x) = 0`). -/
  eqCon : Fin r → EuclideanSpace ℝ (Fin n) → ℝ

namespace FuzzyOptProblem

section FOP

variable {n m r : ℕ}

/-- Feasibility predicate `x ∈ X` for `P`: `g_j(x) ≤ 0` for all `j` and `h_k(x) = 0` for all `k`. -/
def IsFeasible (P : FuzzyOptProblem n m r) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin m, P.ineqCon j x ≤ 0) ∧ (∀ k : Fin r, P.eqCon k x = 0)

theorem isFeasible_def (P : FuzzyOptProblem n m r) (x : EuclideanSpace ℝ (Fin n)) :
    P.IsFeasible x ↔ (∀ j : Fin m, P.ineqCon j x ≤ 0) ∧ (∀ k : Fin r, P.eqCon k x = 0) := by
  rfl

@[simp, grind =]
theorem isFeasible_iff {P : FuzzyOptProblem n m r} {x : EuclideanSpace ℝ (Fin n)} :
    P.IsFeasible x ↔ (∀ j : Fin m, P.ineqCon j x ≤ 0) ∧ (∀ k : Fin r, P.eqCon k x = 0) := by
  rfl

/-- Feasible set `X = {x ∈ ℝⁿ | ∀ j, g_j(x) ≤ 0 ∧ ∀ k, h_k(x) = 0}` of `P`. -/
def feasibleSet (P : FuzzyOptProblem n m r) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | P.IsFeasible x}

theorem feasibleSet_def (P : FuzzyOptProblem n m r) :
    P.feasibleSet = {x | P.IsFeasible x} := by rfl

@[simp, grind =]
theorem mem_feasibleSet_iff {P : FuzzyOptProblem n m r} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.feasibleSet ↔ P.IsFeasible x := by rfl

/-- Set of active inequality indices `J(u) = {j : g_j(u) = 0}` at `u`. -/
def activeSet (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) : Set (Fin m) :=
  {j | P.ineqCon j u = 0}

theorem activeSet_def (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) :
    P.activeSet u = {j | P.ineqCon j u = 0} := by rfl

@[simp, grind =]
theorem mem_activeSet_iff {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} {j : Fin m} :
    j ∈ P.activeSet u ↔ P.ineqCon j u = 0 := by rfl

/-- Finite set of active inequality indices `J(u) = {j ∈ Finset.univ | g_j(u) = 0}`. -/
noncomputable def activeFinset (P : FuzzyOptProblem n m r)
    (u : EuclideanSpace ℝ (Fin n)) : Finset (Fin m) :=
  by classical exact Finset.univ.filter fun j ↦ P.ineqCon j u = 0

@[simp]
theorem mem_activeFinset_iff {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)}
    {j : Fin m} :
    j ∈ P.activeFinset u ↔ P.ineqCon j u = 0 := by
  classical simp [activeFinset]

/-- Weak `f̃`-nondominance of `u ∈ X` for `P`: `u` is feasible and there is no `x ∈ X` such that
`(∀ α ∈ [0, 1], f^L(x, α) < f^L(u, α) ∧ f^R(x, α) ≤ f^R(u, α))` or
`(∀ α ∈ [0, 1], f^L(x, α) ≤ f^L(u, α) ∧ f^R(x, α) < f^R(u, α))`. -/
def IsWeaklyFNondominated (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ P.feasibleSet ∧
    ¬ ∃ x ∈ P.feasibleSet,
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
          fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
      (∀ α ∈ Set.Icc (0 : ℝ) 1,
        fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
          fuzzyRight P.obj x α < fuzzyRight P.obj u α)

theorem isWeaklyFNondominated_def (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) :
    P.IsWeaklyFNondominated u ↔
      u ∈ P.feasibleSet ∧
        ¬ ∃ x ∈ P.feasibleSet,
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
              fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
              fuzzyRight P.obj x α < fuzzyRight P.obj u α) := by rfl

@[simp, grind =]
theorem isWeaklyFNondominated_iff {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} :
    P.IsWeaklyFNondominated u ↔
      u ∈ P.feasibleSet ∧
        ¬ ∃ x ∈ P.feasibleSet,
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
              fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
          (∀ α ∈ Set.Icc (0 : ℝ) 1,
            fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
              fuzzyRight P.obj x α < fuzzyRight P.obj u α) := by rfl

/-- `f̃`-nondominance of `u ∈ X` for `P`: `u` is feasible and there is no `x ∈ X` such that for
every `α ∈ [0, 1]`, either `(f^L(x, α) < f^L(u, α) ∧ f^R(x, α) ≤ f^R(u, α))` or
`(f^L(x, α) ≤ f^L(u, α) ∧ f^R(x, α) < f^R(u, α))`. -/
def IsFNondominated (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) : Prop :=
  u ∈ P.feasibleSet ∧
    ¬ ∃ x ∈ P.feasibleSet, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      (fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
        fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
      (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
        fuzzyRight P.obj x α < fuzzyRight P.obj u α)

theorem isFNondominated_def (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) :
    P.IsFNondominated u ↔
      u ∈ P.feasibleSet ∧
        ¬ ∃ x ∈ P.feasibleSet, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          (fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
            fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
          (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
            fuzzyRight P.obj x α < fuzzyRight P.obj u α) := by rfl

@[simp, grind =]
theorem isFNondominated_iff {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} :
    P.IsFNondominated u ↔
      u ∈ P.feasibleSet ∧
        ¬ ∃ x ∈ P.feasibleSet, ∀ α ∈ Set.Icc (0 : ℝ) 1,
          (fuzzyLeft P.obj x α < fuzzyLeft P.obj u α ∧
            fuzzyRight P.obj x α ≤ fuzzyRight P.obj u α) ∨
          (fuzzyLeft P.obj x α ≤ fuzzyLeft P.obj u α ∧
            fuzzyRight P.obj x α < fuzzyRight P.obj u α) := by rfl

/-- Nonsmooth Clarke KKT optimality conditions for `P` at `u` and level `α` with multipliers
`lam₁, lam₂ > 0`, `μ ≥ 0`, and `ϑ ∈ ℝʳ`:
`0 ∈ λ₁ ∂_C f^L(u, α) + λ₂ ∂_C f^R(u, α) + ∑_{j ∈ J(u)} μ_j ∂_C g_j(u) + ∑_k ϑ_k ∂_C h_k(u)`
and `μ_j g_j(u) = 0` for all `j`. -/
def SatisfiesKKTAt (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ) (ϑ : Fin r → ℝ) : Prop :=
  0 < lam₁ ∧ 0 < lam₂ ∧ (∀ j : Fin m, 0 ≤ μ j) ∧
    (0 : EuclideanSpace ℝ (Fin n)) ∈
      lam₁ • clarkeGradSubdiff (fun x ↦ fuzzyLeft P.obj x α) u +
      lam₂ • clarkeGradSubdiff (fun x ↦ fuzzyRight P.obj x α) u +
      (∑ j ∈ P.activeFinset u, μ j • clarkeGradSubdiff (P.ineqCon j) u) +
      (∑ k : Fin r, ϑ k • clarkeGradSubdiff (P.eqCon k) u) ∧
    ∀ j : Fin m, μ j * P.ineqCon j u = 0

theorem satisfiesKKTAt_def (P : FuzzyOptProblem n m r) (u : EuclideanSpace ℝ (Fin n)) (α : ℝ)
    (lam₁ lam₂ : ℝ) (μ : Fin m → ℝ) (ϑ : Fin r → ℝ) :
    P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ↔
      0 < lam₁ ∧ 0 < lam₂ ∧ (∀ j : Fin m, 0 ≤ μ j) ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          lam₁ • clarkeGradSubdiff (fun x ↦ fuzzyLeft P.obj x α) u +
          lam₂ • clarkeGradSubdiff (fun x ↦ fuzzyRight P.obj x α) u +
          (∑ j ∈ P.activeFinset u, μ j • clarkeGradSubdiff (P.ineqCon j) u) +
          (∑ k : Fin r, ϑ k • clarkeGradSubdiff (P.eqCon k) u) ∧
        ∀ j : Fin m, μ j * P.ineqCon j u = 0 := by rfl

@[simp, grind =]
theorem satisfiesKKTAt_iff {P : FuzzyOptProblem n m r} {u : EuclideanSpace ℝ (Fin n)} {α : ℝ}
    {lam₁ lam₂ : ℝ} {μ : Fin m → ℝ} {ϑ : Fin r → ℝ} :
    P.SatisfiesKKTAt u α lam₁ lam₂ μ ϑ ↔
      0 < lam₁ ∧ 0 < lam₂ ∧ (∀ j : Fin m, 0 ≤ μ j) ∧
        (0 : EuclideanSpace ℝ (Fin n)) ∈
          lam₁ • clarkeGradSubdiff (fun x ↦ fuzzyLeft P.obj x α) u +
          lam₂ • clarkeGradSubdiff (fun x ↦ fuzzyRight P.obj x α) u +
          (∑ j ∈ P.activeFinset u, μ j • clarkeGradSubdiff (P.ineqCon j) u) +
          (∑ k : Fin r, ϑ k • clarkeGradSubdiff (P.eqCon k) u) ∧
        ∀ j : Fin m, μ j * P.ineqCon j u = 0 := by rfl

end FOP

end FuzzyOptProblem

end Papers.arxiv_2603_00125
