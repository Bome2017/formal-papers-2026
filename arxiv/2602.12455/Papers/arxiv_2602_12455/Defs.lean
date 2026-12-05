module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. H. Alizadeh, F. Lara, "Existence Results
   and KKT Optimality Conditions for Generalized Quasiconvex Functions", arXiv:2602.12455,
   https://arxiv.org/abs/2602.12455. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12455/README.md.
-/

public import PaperLib.Analysis.Variational.InfimalConvolution
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Convex.Deriv
import TauCeti.Data.EReal.Operations

/-!
# Definitions and Basic Bridges for $e$-Quasiconvex Functions

Core definitions, real/extended-real bridges, minimal error bifunctions, pseudoconvexity, and
preliminary implications from Sections 2 and 3 of Alizadeh–Lara (`arXiv:2602.12455`).

## Main declarations

* `Papers.arxiv_2602_12455.sublevelSet`, `IsGlobalMinOn`, `argminOn`, `argmin`: sublevel sets
  and global minimizer sets for extended-real and real functions.
* `Papers.arxiv_2602_12455.IsErrorBifunction`, `IsRealErrorBifunction`, `zeroErrorBifunction`,
  `addErrorBifunction`, `smulErrorBifunction`: error bifunctions and algebraic operations.
* `Papers.arxiv_2602_12455.IsEConvex`, `IsRealEConvexOn`, `IsEQuasiconvex`,
  `IsRealEQuasiconvexOn`: $e$-convex and $e$-quasiconvex functions on vector spaces and convex
  subsets, together with indicator bridges.
* `Papers.arxiv_2602_12455.minimalConvexError`, `minimalQuasiconvexError`: minimal error
  bifunctions $e_f$ and $\widetilde{e}_f$.
* `Papers.arxiv_2602_12455.IsPseudoconvexOn`, `ConvexOn.isPseudoconvexOn`: pseudoconvexity for
  differentiable functions on real inner product spaces.
* `Papers.arxiv_2602_12455.ConvexOn.isRealEConvexOn`, `isEConvex_of_convex_epigraph`,
  `Papers.arxiv_2602_12455.IsEConvex.isEQuasiconvex`, `QuasiconvexOn.isEQuasiconvex`,
  `LipschitzWith.isRealEConvexOn`, `LipschitzWith.isRealEQuasiconvexOn`: hierarchy implications.

## Source correspondence

Read against `AL-2026.tex`:
* Section 2 (lines 127–192, Definition 1): `sublevelSet`, `IsGlobalMinOn`, `argminOn`,
  `argmin`, `IsPseudoconvexOn`, `ConvexOn.isPseudoconvexOn`, `IsErrorBifunction`, `IsEConvex`,
  `minimalConvexError`.
* Section 3 (Definition 2, lines 260–276 and 376–388):
  `IsEQuasiconvex`, `IsRealEQuasiconvexOn`, `ConvexOn.isRealEConvexOn`,
  `isEConvex_of_convex_epigraph`, `IsEConvex.isEQuasiconvex`,
  `QuasiconvexOn.isEQuasiconvex`, `LipschitzWith.isRealEConvexOn`,
  `LipschitzWith.isRealEQuasiconvexOn`, `minimalQuasiconvexError`.
-/

public section

namespace Papers.arxiv_2602_12455

open Set

/-! ### Sublevel Sets and Minimizer Sets -/

section Minimizers

variable {E : Type*}

/-- The sublevel set `S_λ(f) = {x | f x ≤ λ}` of an extended-real function `f : E → EReal`. -/
def sublevelSet (f : E → EReal) (lam : ℝ) : Set E :=
  {x : E | f x ≤ (lam : EReal)}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def (f : E → EReal) (lam : ℝ) :
    sublevelSet f lam = {x : E | f x ≤ (lam : EReal)} := (rfl)

@[simp, grind =] theorem mem_sublevelSet_iff {f : E → EReal} {lam : ℝ} {x : E} :
    x ∈ sublevelSet f lam ↔ f x ≤ (lam : EReal) := (Iff.rfl)

/-- `x₀` is a global minimizer of `f : E → EReal` on `S` if `x₀ ∈ S` and `f x₀ ≤ f x` for all
`x ∈ S`. -/
def IsGlobalMinOn (f : E → EReal) (S : Set E) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x

/-- Definitional unfolding of `IsGlobalMinOn`. -/
theorem isGlobalMinOn_def (f : E → EReal) (S : Set E) (x₀ : E) :
    IsGlobalMinOn f S x₀ = (x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x) := (rfl)

@[simp, grind =] theorem isGlobalMinOn_iff {f : E → EReal} {S : Set E} {x₀ : E} :
    IsGlobalMinOn f S x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x := (Iff.rfl)

/-- The set `argmin_S f` of global minimizers of `f : E → EReal` on `S`. -/
def argminOn (f : E → EReal) (S : Set E) : Set E :=
  {x₀ : E | IsGlobalMinOn f S x₀}

/-- Definitional unfolding of `argminOn`. -/
theorem argminOn_def (f : E → EReal) (S : Set E) :
    argminOn f S = {x₀ : E | IsGlobalMinOn f S x₀} := (rfl)

@[simp, grind =] theorem mem_argminOn_iff {f : E → EReal} {S : Set E} {x₀ : E} :
    x₀ ∈ argminOn f S ↔ IsGlobalMinOn f S x₀ := (Iff.rfl)

/-- The global minimizer set `argmin f` of `f : E → EReal` on `Set.univ`. -/
def argmin (f : E → EReal) : Set E :=
  argminOn f Set.univ

/-- Definitional unfolding of `argmin`. -/
theorem argmin_def (f : E → EReal) : argmin f = argminOn f Set.univ := (rfl)

@[simp, grind =] theorem mem_argmin_iff {f : E → EReal} {x₀ : E} :
    x₀ ∈ argmin f ↔ ∀ x : E, f x₀ ≤ f x := by
  simp [argmin_def, argminOn_def, isGlobalMinOn_iff]

/-- Real-valued global minimizer predicate on `S`. -/
def IsRealGlobalMinOn (f : E → ℝ) (S : Set E) (x₀ : E) : Prop :=
  x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x

/-- Definitional unfolding of `IsRealGlobalMinOn`. -/
theorem isRealGlobalMinOn_def (f : E → ℝ) (S : Set E) (x₀ : E) :
    IsRealGlobalMinOn f S x₀ = (x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x) := (rfl)

@[simp, grind =] theorem isRealGlobalMinOn_iff {f : E → ℝ} {S : Set E} {x₀ : E} :
    IsRealGlobalMinOn f S x₀ ↔ x₀ ∈ S ∧ ∀ x ∈ S, f x₀ ≤ f x := (Iff.rfl)

/-- Real-valued global minimizer set on `S`. -/
def realArgminOn (f : E → ℝ) (S : Set E) : Set E :=
  {x₀ : E | IsRealGlobalMinOn f S x₀}

/-- Definitional unfolding of `realArgminOn`. -/
theorem realArgminOn_def (f : E → ℝ) (S : Set E) :
    realArgminOn f S = {x₀ : E | IsRealGlobalMinOn f S x₀} := (rfl)

@[simp, grind =] theorem mem_realArgminOn_iff {f : E → ℝ} {S : Set E} {x₀ : E} :
    x₀ ∈ realArgminOn f S ↔ IsRealGlobalMinOn f S x₀ := (Iff.rfl)

theorem isRealGlobalMinOn_iff_isGlobalMinOn_coe {f : E → ℝ} {S : Set E} {x₀ : E} :
    IsRealGlobalMinOn f S x₀ ↔ IsGlobalMinOn (fun x ↦ (f x : EReal)) S x₀ := by
  simp [isRealGlobalMinOn_iff, isGlobalMinOn_iff, EReal.coe_le_coe_iff]

theorem isRealGlobalMinOn_iff_isGlobalMinOn_indicator {f : E → ℝ} {S : Set E} (hS : S.Nonempty)
    {x₀ : E} :
    IsRealGlobalMinOn f S x₀ ↔
      IsGlobalMinOn (fun x ↦ (f x : EReal) + TauCeti.erealIndicator S x) Set.univ x₀ := by
  classical
  simp only [isRealGlobalMinOn_iff, isGlobalMinOn_iff, mem_univ, true_and]
  constructor
  · rintro ⟨hx₀, hmin⟩ x
    by_cases hx : x ∈ S
    · simp [hx₀, hx, EReal.coe_le_coe_iff, hmin x hx]
    · simp [hx]
  · intro hmin
    have hx₀ : x₀ ∈ S := by
      by_contra hx₀
      obtain ⟨x₁, hx₁⟩ := hS
      have hle := hmin x₁
      simp [hx₀, hx₁, EReal.coe_ne_top] at hle
    refine ⟨hx₀, fun x hx ↦ ?_⟩
    have hle := hmin x
    simpa [hx₀, hx, EReal.coe_le_coe_iff] using hle

end Minimizers

/-! ### Error Bifunctions -/

section ErrorBifunctions

variable {E : Type*}

/-- An extended-real *error bifunction* `e : E → E → EReal` has nonempty effective domain,
takes nonnegative values (`0 ≤ e x y`), and is symmetric on its effective domain. -/
def IsErrorBifunction (e : E → E → EReal) : Prop :=
  (∃ p : E × E, e p.1 p.2 ≠ ⊤) ∧
  (∀ x y : E, 0 ≤ e x y) ∧
  (∀ x y : E, e x y ≠ ⊤ → e x y = e y x)

/-- Definitional unfolding of `IsErrorBifunction`. -/
theorem isErrorBifunction_def (e : E → E → EReal) :
    IsErrorBifunction e =
      ((∃ p : E × E, e p.1 p.2 ≠ ⊤) ∧
       (∀ x y : E, 0 ≤ e x y) ∧
       (∀ x y : E, e x y ≠ ⊤ → e x y = e y x)) := (rfl)

@[simp, grind =] theorem isErrorBifunction_iff {e : E → E → EReal} :
    IsErrorBifunction e ↔
      (∃ p : E × E, e p.1 p.2 ≠ ⊤) ∧
      (∀ x y : E, 0 ≤ e x y) ∧
      (∀ x y : E, e x y ≠ ⊤ → e x y = e y x) := (Iff.rfl)

/-- An error bifunction has nonempty effective domain. -/
theorem IsErrorBifunction.exists_ne_top {e : E → E → EReal} (he : IsErrorBifunction e) :
    ∃ p : E × E, e p.1 p.2 ≠ ⊤ :=
  he.1

/-- An error bifunction takes nonnegative values. -/
theorem IsErrorBifunction.nonneg {e : E → E → EReal} (he : IsErrorBifunction e) (x y : E) :
    0 ≤ e x y :=
  he.2.1 x y

/-- An error bifunction is symmetric on its effective domain. -/
theorem IsErrorBifunction.symm_of_ne_top {e : E → E → EReal} (he : IsErrorBifunction e)
    {x y : E} (hxy : e x y ≠ ⊤) : e x y = e y x :=
  he.2.2 x y hxy

/-- An error bifunction never takes the value `⊥`. -/
theorem IsErrorBifunction.ne_bot {e : E → E → EReal} (he : IsErrorBifunction e) (x y : E) :
    e x y ≠ ⊥ :=
  ne_bot_of_le_ne_bot (by simp) (he.2.1 x y)

/-- Symmetry of an error bifunction holds everywhere in `E × E`. -/
theorem IsErrorBifunction.symm {e : E → E → EReal} (he : IsErrorBifunction e) (x y : E) :
    e x y = e y x := by
  by_cases hxy : e x y = ⊤
  · by_cases hyx : e y x = ⊤
    · rw [hxy, hyx]
    · exact absurd (he.2.2 y x hyx) (by simp [hxy, hyx])
  · exact he.2.2 x y hxy

/-- A finite real-valued *error bifunction* `e : E → E → ℝ` is nonnegative and symmetric. -/
def IsRealErrorBifunction (e : E → E → ℝ) : Prop :=
  (∀ x y : E, 0 ≤ e x y) ∧ (∀ x y : E, e x y = e y x)

/-- Definitional unfolding of `IsRealErrorBifunction`. -/
theorem isRealErrorBifunction_def (e : E → E → ℝ) :
    IsRealErrorBifunction e = ((∀ x y : E, 0 ≤ e x y) ∧ (∀ x y : E, e x y = e y x)) := (rfl)

@[simp, grind =] theorem isRealErrorBifunction_iff {e : E → E → ℝ} :
    IsRealErrorBifunction e ↔ (∀ x y : E, 0 ≤ e x y) ∧ (∀ x y : E, e x y = e y x) := (Iff.rfl)

/-- A real-valued error bifunction is everywhere nonnegative. -/
theorem IsRealErrorBifunction.nonneg {e : E → E → ℝ} (he : IsRealErrorBifunction e) (x y : E) :
    0 ≤ e x y :=
  he.1 x y

/-- A real-valued error bifunction is symmetric. -/
theorem IsRealErrorBifunction.symm {e : E → E → ℝ} (he : IsRealErrorBifunction e) (x y : E) :
    e x y = e y x :=
  he.2 x y

theorem IsRealErrorBifunction.isErrorBifunction [Nonempty E] {e : E → E → ℝ}
    (he : IsRealErrorBifunction e) :
    IsErrorBifunction (fun x y ↦ (e x y : EReal)) := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  refine ⟨⟨(x₀, x₀), EReal.coe_ne_top _⟩, fun x y ↦ EReal.coe_nonneg.2 (he.1 x y),
    fun x y _ ↦ congrArg Real.toEReal (he.2 x y)⟩

/-- The identically zero error bifunction. -/
noncomputable def zeroErrorBifunction (E : Type*) : E → E → EReal := fun _ _ ↦ 0

@[simp, grind =] theorem zeroErrorBifunction_apply (x y : E) :
    zeroErrorBifunction E x y = 0 := (rfl)

theorem isErrorBifunction_zero [Nonempty E] :
    IsErrorBifunction (zeroErrorBifunction E) := by
  obtain ⟨x₀⟩ := ‹Nonempty E›
  exact ⟨⟨(x₀, x₀), EReal.zero_ne_top⟩, fun _ _ ↦ le_rfl, fun _ _ _ ↦ rfl⟩

/-- Pointwise sum of two error bifunctions. -/
noncomputable def addErrorBifunction (e₁ e₂ : E → E → EReal) (x y : E) : EReal :=
  e₁ x y + e₂ x y

@[simp, grind =] theorem addErrorBifunction_apply (e₁ e₂ : E → E → EReal) (x y : E) :
    addErrorBifunction e₁ e₂ x y = e₁ x y + e₂ x y := (rfl)

theorem IsErrorBifunction.add {e₁ e₂ : E → E → EReal}
    (he₁ : IsErrorBifunction e₁) (he₂ : IsErrorBifunction e₂)
    (hdom : ∃ p : E × E, e₁ p.1 p.2 ≠ ⊤ ∧ e₂ p.1 p.2 ≠ ⊤) :
    IsErrorBifunction (addErrorBifunction e₁ e₂) := by
  obtain ⟨p, hp₁, hp₂⟩ := hdom
  refine ⟨⟨p, EReal.add_ne_top hp₁ hp₂⟩,
    fun x y ↦ add_nonneg (he₁.2.1 x y) (he₂.2.1 x y),
    fun x y _ ↦ by simp only [addErrorBifunction_apply]; rw [he₁.symm x y, he₂.symm x y]⟩

/-- Nonnegative real scalar multiple of an error bifunction. -/
noncomputable def smulErrorBifunction (c : ℝ) (e : E → E → EReal) (x y : E) : EReal :=
  (c : EReal) * e x y

@[simp, grind =] theorem smulErrorBifunction_apply (c : ℝ) (e : E → E → EReal) (x y : E) :
    smulErrorBifunction c e x y = (c : EReal) * e x y := (rfl)

theorem IsErrorBifunction.smul {c : ℝ} (hc : 0 ≤ c) {e : E → E → EReal}
    (he : IsErrorBifunction e) :
    IsErrorBifunction (smulErrorBifunction c e) := by
  obtain ⟨p, hp⟩ := he.1
  refine ⟨⟨p, (EReal.mul_ne_top (c : EReal) (e p.1 p.2)).2
    ⟨Or.inl (EReal.coe_ne_bot c), Or.inr (he.ne_bot p.1 p.2),
     Or.inl (EReal.coe_ne_top c), Or.inr hp⟩⟩,
    fun x y ↦ mul_nonneg (EReal.coe_nonneg.2 hc) (he.2.1 x y),
    fun x y _ ↦ by simp only [smulErrorBifunction_apply]; rw [he.symm x y]⟩

end ErrorBifunctions

/-! ### $e$-Convexity and $e$-Quasiconvexity -/

section EConvexAndEQuasiconvex

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- A function `f : E → EReal` is *$e$-convex* with respect to an error bifunction `e` if
`dom f × dom f ⊆ dom e` and
`f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y` for all `x, y` and
`t ∈ (0, 1)`. -/
def IsEConvex (e : E → E → EReal) (f : E → EReal) : Prop :=
  IsErrorBifunction e ∧
  (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
  (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
    f (t • x + (1 - t) • y) ≤
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
        ((t * (1 - t) : ℝ) : EReal) * e x y)

/-- Definitional unfolding of `IsEConvex`. -/
theorem isEConvex_def (e : E → E → EReal) (f : E → EReal) :
    IsEConvex e f =
      (IsErrorBifunction e ∧
       (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
       (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
         f (t • x + (1 - t) • y) ≤
           (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
             ((t * (1 - t) : ℝ) : EReal) * e x y)) := (rfl)

@[simp, grind =] theorem isEConvex_iff {e : E → E → EReal} {f : E → EReal} :
    IsEConvex e f ↔
      IsErrorBifunction e ∧
      (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
      (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤
          (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
            ((t * (1 - t) : ℝ) : EReal) * e x y) := (Iff.rfl)

/-- Real-valued $e$-convexity of `f : E → ℝ` on a convex set `K ⊆ E`. -/
def IsRealEConvexOn (e : E → E → ℝ) (K : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ K ∧
  IsRealErrorBifunction e ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y)

/-- Definitional unfolding of `IsRealEConvexOn`. -/
theorem isRealEConvexOn_def (e : E → E → ℝ) (K : Set E) (f : E → ℝ) :
    IsRealEConvexOn e K f =
      (Convex ℝ K ∧
       IsRealErrorBifunction e ∧
       (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
         f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y)) := (rfl)

@[simp, grind =] theorem isRealEConvexOn_iff {e : E → E → ℝ} {K : Set E} {f : E → ℝ} :
    IsRealEConvexOn e K f ↔
      Convex ℝ K ∧
      IsRealErrorBifunction e ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y) := (Iff.rfl)

/-- Definition 2 (`\cite[Definition 3.1]{Huang 24}`): a function
`f : E → EReal` is *$e$-quasiconvex* if `e` is an error bifunction with `dom f × dom f ⊆ dom e`
and `f (t • x + (1 - t) • y) ≤ max (f x) (f y) + t * (1 - t) * e x y` for all `x, y` and
`t ∈ (0, 1)`. -/
def IsEQuasiconvex (e : E → E → EReal) (f : E → EReal) : Prop :=
  IsErrorBifunction e ∧
  (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
  (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
    f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * e x y)

/-- Definitional unfolding of `IsEQuasiconvex`. -/
theorem isEQuasiconvex_def (e : E → E → EReal) (f : E → EReal) :
    IsEQuasiconvex e f =
      (IsErrorBifunction e ∧
       (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
       (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
         f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * e x y)) := (rfl)

@[simp, grind =] theorem isEQuasiconvex_iff {e : E → E → EReal} {f : E → EReal} :
    IsEQuasiconvex e f ↔
      IsErrorBifunction e ∧
      (∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) ∧
      (∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * e x y) :=
  (Iff.rfl)

/-- Real-valued $e$-quasiconvexity of `f : E → ℝ` on a convex set `K ⊆ E`. -/
def IsRealEQuasiconvexOn (e : E → E → ℝ) (K : Set E) (f : E → ℝ) : Prop :=
  Convex ℝ K ∧
  IsRealErrorBifunction e ∧
  (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
    f (t • x + (1 - t) • y) ≤ max (f x) (f y) + t * (1 - t) * e x y)

/-- Definitional unfolding of `IsRealEQuasiconvexOn`. -/
theorem isRealEQuasiconvexOn_def (e : E → E → ℝ) (K : Set E) (f : E → ℝ) :
    IsRealEQuasiconvexOn e K f =
      (Convex ℝ K ∧
       IsRealErrorBifunction e ∧
       (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
         f (t • x + (1 - t) • y) ≤ max (f x) (f y) + t * (1 - t) * e x y)) := (rfl)

@[simp, grind =] theorem isRealEQuasiconvexOn_iff {e : E → E → ℝ} {K : Set E} {f : E → ℝ} :
    IsRealEQuasiconvexOn e K f ↔
      Convex ℝ K ∧
      IsRealErrorBifunction e ∧
      (∀ x ∈ K, ∀ y ∈ K, ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) + t * (1 - t) * e x y) := (Iff.rfl)

/-- Extract the underlying error bifunction property from `IsEConvex`. -/
theorem IsEConvex.isErrorBifunction {e : E → E → EReal} {f : E → EReal}
    (hf : IsEConvex e f) : IsErrorBifunction e :=
  hf.1

/-- Extract effective domain inclusion `dom f × dom f ⊆ dom e` from `IsEConvex`. -/
theorem IsEConvex.dom_ne_top {e : E → E → EReal} {f : E → EReal}
    (hf : IsEConvex e f) {x y : E} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) : e x y ≠ ⊤ :=
  hf.2.1 x y hx hy

/-- Extract the $e$-convexity inequality from `IsEConvex`. -/
theorem IsEConvex.ineq {e : E → E → EReal} {f : E → EReal}
    (hf : IsEConvex e f) {x y : E} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t • x + (1 - t) • y) ≤
      (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
        ((t * (1 - t) : ℝ) : EReal) * e x y :=
  hf.2.2 x y t ht0 ht1

/-- Extract convexity of the domain `K` from `IsRealEConvexOn`. -/
theorem IsRealEConvexOn.convex {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEConvexOn e K f) : Convex ℝ K :=
  hf.1

/-- Extract the real error bifunction property from `IsRealEConvexOn`. -/
theorem IsRealEConvexOn.isRealErrorBifunction {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEConvexOn e K f) : IsRealErrorBifunction e :=
  hf.2.1

/-- Extract the real $e$-convexity inequality from `IsRealEConvexOn`. -/
theorem IsRealEConvexOn.ineq {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEConvexOn e K f) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t • x + (1 - t) • y) ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y :=
  hf.2.2 x hx y hy t ht0 ht1

/-- Extract the underlying error bifunction property from `IsEQuasiconvex`. -/
theorem IsEQuasiconvex.isErrorBifunction {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) : IsErrorBifunction e :=
  hf.1

/-- Extract effective domain inclusion `dom f × dom f ⊆ dom e` from `IsEQuasiconvex`. -/
theorem IsEQuasiconvex.dom_ne_top {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) {x y : E} (hx : f x ≠ ⊤) (hy : f y ≠ ⊤) : e x y ≠ ⊤ :=
  hf.2.1 x y hx hy

/-- Extract the $e$-quasiconvexity inequality from `IsEQuasiconvex`. -/
theorem IsEQuasiconvex.ineq {e : E → E → EReal} {f : E → EReal}
    (hf : IsEQuasiconvex e f) {x y : E} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * e x y :=
  hf.2.2 x y t ht0 ht1

/-- Extract convexity of the domain `K` from `IsRealEQuasiconvexOn`. -/
theorem IsRealEQuasiconvexOn.convex {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEQuasiconvexOn e K f) : Convex ℝ K :=
  hf.1

/-- Extract the real error bifunction property from `IsRealEQuasiconvexOn`. -/
theorem IsRealEQuasiconvexOn.isRealErrorBifunction {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEQuasiconvexOn e K f) : IsRealErrorBifunction e :=
  hf.2.1

/-- Extract the real $e$-quasiconvexity inequality from `IsRealEQuasiconvexOn`. -/
theorem IsRealEQuasiconvexOn.ineq {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEQuasiconvexOn e K f) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t • x + (1 - t) • y) ≤ max (f x) (f y) + t * (1 - t) * e x y :=
  hf.2.2 x hx y hy t ht0 ht1

private theorem coe_max_ereal (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · simp [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.2 h)]
  · simp [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.2 h)]

/-- Bridge between `IsRealEQuasiconvexOn` on `K` and `IsEQuasiconvex` of the indicator
extension `(f · : EReal) + erealIndicator K`. -/
theorem isRealEQuasiconvexOn_iff_isEQuasiconvex_indicator [Nonempty E]
    {e : E → E → ℝ} (he : IsRealErrorBifunction e) {K : Set E} {f : E → ℝ} :
    IsRealEQuasiconvexOn e K f ↔
      IsEQuasiconvex (fun x y ↦ (e x y : EReal))
        (fun x ↦ (f x : EReal) + TauCeti.erealIndicator K x) := by
  classical
  constructor
  · rintro ⟨hK, _, hq⟩
    refine ⟨he.isErrorBifunction, fun x y _ _ ↦ EReal.coe_ne_top _, fun x y t ht0 ht1 ↦ ?_⟩
    have hne : ((t * (1 - t) : ℝ) : EReal) * (e x y : EReal) ≠ ⊥ := by
      rw [← EReal.coe_mul]
      exact EReal.coe_ne_bot _
    by_cases hx : x ∈ K
    · by_cases hy : y ∈ K
      · have hxy : t • x + (1 - t) • y ∈ K :=
          hK hx hy ht0.le (sub_nonneg.2 ht1.le) (add_sub_cancel t 1)
        simp only [hx, hy, hxy, TauCeti.erealIndicator_of_mem, add_zero]
        rw [← coe_max_ereal, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
        exact hq x hx y hy t ht0 ht1
      · dsimp only
        rw [TauCeti.erealIndicator_of_notMem hy, EReal.coe_add_top, max_eq_right le_top,
          EReal.top_add_of_ne_bot hne]
        exact le_top
    · dsimp only
      rw [TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top, max_eq_left le_top,
        EReal.top_add_of_ne_bot hne]
      exact le_top
  · rintro ⟨_, _, hq⟩
    refine ⟨fun x hx y hy a b ha hb hab ↦ ?_, he, fun x hx y hy t ht0 ht1 ↦ ?_⟩
    · rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; simpa using hy
      · rcases eq_or_lt_of_le hb with rfl | hb'
        · simp only [add_zero] at hab; subst hab; simpa using hx
        · have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
          have ha1 : a < 1 := by linarith
          have hstep := hq x y a ha' ha1
          rw [hb_eq]
          by_contra hnot
          dsimp only at hstep
          rw [TauCeti.erealIndicator_of_mem hx, TauCeti.erealIndicator_of_mem hy,
            TauCeti.erealIndicator_of_notMem hnot, EReal.coe_add_top] at hstep
          simp [← EReal.coe_mul, EReal.coe_ne_top] at hstep
    · have hxy : t • x + (1 - t) • y ∈ K := by
        by_contra hnot
        have hstep := hq x y t ht0 ht1
        dsimp only at hstep
        rw [TauCeti.erealIndicator_of_mem hx, TauCeti.erealIndicator_of_mem hy,
          TauCeti.erealIndicator_of_notMem hnot, EReal.coe_add_top] at hstep
        simp [← EReal.coe_mul, EReal.coe_ne_top] at hstep
      have hstep := hq x y t ht0 ht1
      simp only [hx, hy, hxy, TauCeti.erealIndicator_of_mem, add_zero] at hstep
      rw [← coe_max_ereal, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep
      exact hstep

/-- Every $e$-convex function (that does not take `⊥`) is $e$-quasiconvex. -/
theorem IsEConvex.isEQuasiconvex {e : E → E → EReal} {f : E → EReal}
    (hf : IsEConvex e f) (hbot : ∀ x : E, f x ≠ ⊥) :
    IsEQuasiconvex e f := by
  refine ⟨hf.1, hf.2.1, fun x y t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hcoeff_nonneg : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
    mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (hf.1.2.1 x y)
  have hcoeff_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) hcoeff_nonneg
  by_cases hx_top : f x = ⊤
  · simp only [hx_top, max_eq_left (le_top : f y ≤ ⊤), EReal.top_add_of_ne_bot hcoeff_ne_bot,
      le_top]
  · by_cases hy_top : f y = ⊤
    · simp only [hy_top, max_eq_right (le_top : f x ≤ ⊤), EReal.top_add_of_ne_bot hcoeff_ne_bot,
        le_top]
    · have hbase := hf.2.2 x y t ht0 ht1
      set rx : ℝ := (f x).toReal
      set ry : ℝ := (f y).toReal
      have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx_top (hbot x)).symm
      have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy_top (hbot y)).symm
      rw [hfx, hfy] at hbase ⊢
      have hconv :
          (t : EReal) * (rx : EReal) + ((1 - t : ℝ) : EReal) * (ry : EReal) ≤
            max (rx : EReal) (ry : EReal) := by
        rw [← coe_max_ereal, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
          EReal.coe_le_coe_iff]
        have hmx : rx ≤ max rx ry := le_max_left _ _
        have hmy : ry ≤ max rx ry := le_max_right _ _
        nlinarith
      exact hbase.trans (add_le_add_left hconv _)

/-- Real-valued $e$-convexity on `K` implies $e$-quasiconvexity on `K`. -/
theorem IsRealEConvexOn.isRealEQuasiconvexOn {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : IsRealEConvexOn e K f) :
    IsRealEQuasiconvexOn e K f := by
  refine ⟨hf.1, hf.2.1, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hmx : f x ≤ max (f x) (f y) := le_max_left _ _
  have hmy : f y ≤ max (f x) (f y) := le_max_right _ _
  calc
    f (t • x + (1 - t) • y)
      ≤ t * f x + (1 - t) * f y + t * (1 - t) * e x y := hf.2.2 x hx y hy t ht0 ht1
    _ ≤ t * max (f x) (f y) + (1 - t) * max (f x) (f y) + t * (1 - t) * e x y := by
        nlinarith
    _ = max (f x) (f y) + t * (1 - t) * e x y := by ring

/-- Every quasiconvex function on `{x | f x ≠ ⊤}` is $e$-quasiconvex for every error bifunction
`e` finite on `{x | f x ≠ ⊤} × {x | f x ≠ ⊤}`. -/
theorem QuasiconvexOn.isEQuasiconvex {f : E → EReal}
    (hf : QuasiconvexOn ℝ {x : E | f x ≠ ⊤} f)
    {e : E → E → EReal} (he : IsErrorBifunction e)
    (hdom : ∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) :
    IsEQuasiconvex e f := by
  refine ⟨he, hdom, fun x y t ht0 ht1 ↦ ?_⟩
  have herr : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
    mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le (sub_nonneg.2 ht1.le))) (he.2.1 x y)
  have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) herr
  by_cases hx : f x = ⊤
  · simp only [hx, max_eq_left (le_top : f y ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
  · by_cases hy : f y = ⊤
    · simp only [hy, max_eq_right (le_top : f x ≤ ⊤), EReal.top_add_of_ne_bot herr_ne_bot, le_top]
    · have hq := (quasiconvexOn_iff_le_max.1 hf).2 hx hy ht0.le (sub_nonneg.2 ht1.le)
        (add_sub_cancel t 1)
      exact hq.trans (le_add_of_nonneg_right herr)

/-- Every real-valued convex function on `K` is $e$-convex on `K` for any real error bifunction
`e` (`AL-2026.tex:182`). -/
theorem ConvexOn.isRealEConvexOn {e : E → E → ℝ} {K : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ K f) (he : IsRealErrorBifunction e) :
    IsRealEConvexOn e K f := by
  refine ⟨hf.1, he, fun x hx y hy t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hconv := hf.2 hx hy ht0.le h1t.le (add_sub_cancel t 1)
  have herr : 0 ≤ t * (1 - t) * e x y :=
    mul_nonneg (mul_nonneg ht0.le h1t.le) (he.1 x y)
  simp only [smul_eq_mul] at hconv
  linarith

/-- Every proper function with convex epigraph is $e$-convex for any error bifunction `e` finite
on `dom f × dom f` (`AL-2026.tex:182`, `AL-2026.tex:270-274`). -/
theorem isEConvex_of_convex_epigraph {f : E → EReal}
    (hproper : TauCeti.IsProper f) (hconv : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)})
    {e : E → E → EReal} (he : IsErrorBifunction e)
    (hdom : ∀ x y : E, f x ≠ ⊤ → f y ≠ ⊤ → e x y ≠ ⊤) :
    IsEConvex e f := by
  refine ⟨he, hdom, fun x y t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have herr : 0 ≤ ((t * (1 - t) : ℝ) : EReal) * e x y :=
    mul_nonneg (EReal.coe_nonneg.2 (mul_nonneg ht0.le h1t.le)) (he.2.1 x y)
  have herr_ne_bot : ((t * (1 - t) : ℝ) : EReal) * e x y ≠ ⊥ :=
    ne_bot_of_le_ne_bot (by simp) herr
  by_cases hx : f x = ⊤
  · have hy_bot : ((1 - t : ℝ) : EReal) * f y ≠ ⊥ :=
      (EReal.mul_ne_bot ((1 - t : ℝ) : EReal) (f y)).2
        ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot y),
          Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 h1t.le)⟩
    rw [hx, EReal.mul_top_of_pos (EReal.coe_pos.2 ht0),
      EReal.top_add_of_ne_bot hy_bot, EReal.top_add_of_ne_bot herr_ne_bot]
    exact le_top
  · by_cases hy : f y = ⊤
    · have hx_bot : (t : EReal) * f x ≠ ⊥ :=
        (EReal.mul_ne_bot (t : EReal) (f x)).2
          ⟨Or.inl (EReal.coe_ne_bot _), Or.inr (hproper.ne_bot x),
            Or.inl (EReal.coe_ne_top _), Or.inl (EReal.coe_nonneg.2 ht0.le)⟩
      rw [hy, EReal.mul_top_of_pos (EReal.coe_pos.2 h1t),
        EReal.add_top_of_ne_bot hx_bot, EReal.top_add_of_ne_bot herr_ne_bot]
      exact le_top
    · set rx : ℝ := (f x).toReal
      set ry : ℝ := (f y).toReal
      have hfx : f x = (rx : EReal) := (EReal.coe_toReal hx (hproper.ne_bot x)).symm
      have hfy : f y = (ry : EReal) := (EReal.coe_toReal hy (hproper.ne_bot y)).symm
      have hmem_x : (x, rx) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        simp [hfx]
      have hmem_y : (y, ry) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by
        simp [hfy]
      have hcombo := hconv hmem_x hmem_y ht0.le h1t.le (add_sub_cancel t 1)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mem_ofPred_eq] at hcombo
      rw [hfx, hfy, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add]
      exact hcombo.trans (le_add_of_nonneg_right herr)

/-- Every `L`-Lipschitz function on a convex set `K` in a real normed space is $e$-convex with
`e(x, y) = 2 * L * ‖x - y‖` (`\cite[Proposition 18]{Ali 2021}`). -/
theorem LipschitzWith.isRealEConvexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : NNReal} {K : Set F} (hK : Convex ℝ K) {f : F → ℝ} (hf : LipschitzWith L f) :
    IsRealEConvexOn (fun x y ↦ 2 * (L : ℝ) * ‖x - y‖) K f := by
  refine ⟨hK, ⟨fun x y ↦ by positivity, fun x y ↦ by dsimp only; rw [norm_sub_rev]⟩,
    fun x _ y _ t ht0 ht1 ↦ ?_⟩
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hL : 0 ≤ (L : ℝ) := L.coe_nonneg
  have hd1 : dist (f (t • x + (1 - t) • y)) (f x) ≤ (L : ℝ) * dist (t • x + (1 - t) • y) x :=
    hf.dist_le_mul _ _
  have hd2 : dist (f (t • x + (1 - t) • y)) (f y) ≤ (L : ℝ) * dist (t • x + (1 - t) • y) y :=
    hf.dist_le_mul _ _
  rw [Real.dist_eq, dist_eq_norm] at hd1 hd2
  have hvec1 : t • x + (1 - t) • y - x = (1 - t) • (y - x) := by module
  have hvec2 : t • x + (1 - t) • y - y = t • (x - y) := by module
  rw [hvec1, norm_smul, Real.norm_of_nonneg h1t.le, norm_sub_rev] at hd1
  rw [hvec2, norm_smul, Real.norm_of_nonneg ht0.le] at hd2
  have hb1 : f (t • x + (1 - t) • y) - f x ≤ (L : ℝ) * ((1 - t) * ‖x - y‖) :=
    (le_abs_self _).trans hd1
  have hb2 : f (t • x + (1 - t) • y) - f y ≤ (L : ℝ) * (t * ‖x - y‖) :=
    (le_abs_self _).trans hd2
  have hcombo :
      t * (f (t • x + (1 - t) • y) - f x) + (1 - t) * (f (t • x + (1 - t) • y) - f y) ≤
        t * ((L : ℝ) * ((1 - t) * ‖x - y‖)) + (1 - t) * ((L : ℝ) * (t * ‖x - y‖)) :=
    add_le_add (mul_le_mul_of_nonneg_left hb1 ht0.le) (mul_le_mul_of_nonneg_left hb2 h1t.le)
  linarith

/-- Every `L`-Lipschitz function on a convex set `K` in a real normed space is $e$-quasiconvex
with `e(x, y) = 2 * L * ‖x - y‖`. -/
theorem LipschitzWith.isRealEQuasiconvexOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : NNReal} {K : Set F} (hK : Convex ℝ K) {f : F → ℝ} (hf : LipschitzWith L f) :
    IsRealEQuasiconvexOn (fun x y ↦ 2 * (L : ℝ) * ‖x - y‖) K f :=
  (LipschitzWith.isRealEConvexOn hK hf).isRealEQuasiconvexOn

end EConvexAndEQuasiconvex

/-! ### Minimal Error Bifunctions $e_f$ and $\widetilde{e}_f$ -/

section MinimalErrors

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The minimal $e$-convexity error bifunction `e_f` (`AL-2026.tex:183-187`). -/
noncomputable def minimalConvexError (f : E → EReal) (x y : E) : EReal :=
  by
    classical
    exact if f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥ then
      sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤
          (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
            ((t * (1 - t) : ℝ) : EReal) * a}
    else ⊤

/-- Definitional unfolding of `minimalConvexError`. -/
theorem minimalConvexError_def (f : E → EReal) (x y : E) :
    minimalConvexError f x y =
      by
        classical
        exact if f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥ then
          sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
            f (t • x + (1 - t) • y) ≤
              (t : EReal) * f x + ((1 - t : ℝ) : EReal) * f y +
                ((t * (1 - t) : ℝ) : EReal) * a}
        else ⊤ := (rfl)

/-- The minimal $e$-quasiconvexity error bifunction `\widetilde{e}_f` (`AL-2026.tex:376-380`). -/
noncomputable def minimalQuasiconvexError (f : E → EReal) (x y : E) : EReal :=
  by
    classical
    exact if f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥ then
      sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
        f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * a}
    else ⊤

/-- Definitional unfolding of `minimalQuasiconvexError`. -/
theorem minimalQuasiconvexError_def (f : E → EReal) (x y : E) :
    minimalQuasiconvexError f x y =
      by
        classical
        exact if f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ f y ≠ ⊤ ∧ f y ≠ ⊥ then
          sInf {a : EReal | 0 ≤ a ∧ ∀ t : ℝ, 0 < t → t < 1 →
            f (t • x + (1 - t) • y) ≤ max (f x) (f y) + ((t * (1 - t) : ℝ) : EReal) * a}
        else ⊤ := (rfl)

end MinimalErrors

/-! ### Pseudoconvexity -/

section Pseudoconvexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A function `f : E → ℝ` is *pseudoconvex* on `K` (Section 2, eq. (2)) if it is
differentiable at every point of `K` and `0 ≤ ⟪gradient f x, y - x⟫_ℝ → f x ≤ f y` for all
`x, y ∈ K`. -/
def IsPseudoconvexOn (K : Set E) (f : E → ℝ) : Prop :=
  (∀ x ∈ K, DifferentiableAt ℝ f x) ∧
    ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y

/-- Definitional unfolding of `IsPseudoconvexOn`. -/
theorem isPseudoconvexOn_def (K : Set E) (f : E → ℝ) :
    IsPseudoconvexOn K f =
      ((∀ x ∈ K, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y) := (rfl)

@[simp, grind =] theorem isPseudoconvexOn_iff {K : Set E} {f : E → ℝ} :
    IsPseudoconvexOn K f ↔
      (∀ x ∈ K, DifferentiableAt ℝ f x) ∧
        ∀ x ∈ K, ∀ y ∈ K, 0 ≤ inner ℝ (gradient f x) (y - x) → f x ≤ f y := (Iff.rfl)

/-- A pseudoconvex function on `K` is differentiable at every point of `K`. -/
theorem IsPseudoconvexOn.differentiableAt {K : Set E} {f : E → ℝ}
    (hf : IsPseudoconvexOn K f) {x : E} (hx : x ∈ K) : DifferentiableAt ℝ f x :=
  hf.1 x hx

/-- Fundamental pseudoconvexity implication on `K`. -/
theorem IsPseudoconvexOn.le_of_inner_nonneg {K : Set E} {f : E → ℝ}
    (hf : IsPseudoconvexOn K f) {x y : E} (hx : x ∈ K) (hy : y ∈ K)
    (hgrad : 0 ≤ inner ℝ (gradient f x) (y - x)) : f x ≤ f y :=
  hf.2 x hx y hy hgrad

/-- Every differentiable convex function on a convex set `K` is pseudoconvex
(`AL-2026.tex:151-157`). -/
theorem ConvexOn.isPseudoconvexOn {K : Set E} {f : E → ℝ}
    (hconv : ConvexOn ℝ K f) (hdiff : ∀ x ∈ K, DifferentiableAt ℝ f x) :
    IsPseudoconvexOn K f := by
  refine ⟨hdiff, fun x hx y hy hgrad ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hfx : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
    simpa using (hdiff x hx).hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 :=
    hfx.comp_hasDerivAt (0 : ℝ) hline
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f x (y - x))) := by
    have hslope := hcomp.tendsto_slope_zero
    refine (hslope.mono_left (nhdsWithin_mono 0 (fun t (ht : t ∈ Set.Ioi 0) ↦ ne_of_gt ht))).congr'
      ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    simp
  have hle : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have h1t : 0 < 1 - t := sub_pos.2 ht.2
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hc := hconv.2 hx hy h1t.le ht.1.le (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hc
    have hdiff_le : f (x + t • (y - x)) - f x ≤ t * (f y - f x) := by linarith
    calc
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ t⁻¹ * (t * (f y - f x)) :=
        mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.2 ht.1.le)
      _ = f y - f x := by field_simp [ht.1.ne']
  have hderiv_le : fderiv ℝ f x (y - x) ≤ f y - f x :=
    le_of_tendsto htend hle
  have hgrad_eq : inner ℝ (gradient f x) (y - x) = fderiv ℝ f x (y - x) := by
    rw [real_inner_comm, inner_gradient_right]
    simp
  linarith

end Pseudoconvexity

end Papers.arxiv_2602_12455
