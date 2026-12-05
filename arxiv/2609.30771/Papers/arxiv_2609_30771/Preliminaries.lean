module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Pinch's conjecture on
   $a$-convexity", arXiv:2609.30771, https://arxiv.org/abs/2609.30771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Topology.ClusterPt

/-!
# Preliminaries on $a$-Convexity and Pinch's Set $D(a)$

This module introduces the basic definitions and preliminary results on $a$-convexity,
totally real algebraic numbers, Pinch's polynomial family $D_n(X)$ and $D(X)$, and the set
$D(a)$ from John M. Campbell's paper *Pinch's conjecture on $a$-convexity* (`arXiv:2609.30771`).

## Main declarations

* `Papers.arxiv_2609_30771.IsAConvex`, `Papers.arxiv_2609_30771.isAConvex_real_iff`:
  $a$-convex subsets of real vector spaces and of $\mathbb{R}$.
* `Papers.arxiv_2609_30771.aConvexHull`, `Papers.arxiv_2609_30771.subset_aConvexHull`,
  `Papers.arxiv_2609_30771.isAConvex_aConvexHull`,
  `Papers.arxiv_2609_30771.aConvexHull_minimal`: the $a$-convex hull of a subset.
* `Papers.arxiv_2609_30771.IsTotallyReal`,
  `Papers.arxiv_2609_30771.isTotallyReal_iff_exists_real`,
  `Papers.arxiv_2609_30771.IsNontrivialConjugate`: totally real numbers and nontrivial
  algebraic conjugates over $\mathbb{Q}$.
* `Papers.arxiv_2609_30771.DPolySeq`, `Papers.arxiv_2609_30771.DPoly`,
  `Papers.arxiv_2609_30771.DSet`, `Papers.arxiv_2609_30771.DSet_eq_aConvexHull`,
  `Papers.arxiv_2609_30771.IsSparse`: Pinch's recursive polynomial sets $D_n(X)$,
  $D(X)$, evaluation set $D(a)$ (matching the $a$-convex hull of $\{0, 1\}$), and sparsity.
* `Papers.arxiv_2609_30771.pinch_dPolySeq_eq`: explicit integer-weighted Bernstein
  characterization of $D_n(X)$.
* `Papers.arxiv_2609_30771.not_isSparse_of_exists_dPoly_eval_Ioo`: non-sparsity of $a$ from
  an element of $D(X)$ taking a value in $(0, 1)$ at $a$.

## Source correspondence

* `aconvexityV94.tex` (`arXiv:2609.30771`):
  - Section 1 (`\eqref{defineDa}`): `IsAConvex`, `aConvexHull`, `IsTotallyReal`,
    `IsNontrivialConjugate`, `DPolySeq`, `DPoly`, `DSet`, `DSet_eq_aConvexHull`, `IsSparse`.
  - Section 2: `pinch_dPolySeq_eq`.
  - Section 2: `not_isSparse_of_exists_dPoly_eval_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30771

open Polynomial

section AConvex

/-- A subset `V` of a real vector space `E` is `$a$-convex$` if `a • x + (1 - a) • y ∈ V` for all
`x, y ∈ V`. -/
def IsAConvex {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, a • x + (1 - a) • y ∈ V

/-- Definitional unfolding of `IsAConvex`. -/
theorem isAConvex_def {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) :
    IsAConvex a V = (∀ x ∈ V, ∀ y ∈ V, a • x + (1 - a) • y ∈ V) :=
  rfl

/-- Characterization of `$a$-convexity$`. -/
@[simp, grind =]
theorem isAConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) :
    IsAConvex a V ↔ ∀ x ∈ V, ∀ y ∈ V, a • x + (1 - a) • y ∈ V :=
  Iff.rfl

/-- Characterization of `$a$-convexity$` on `ℝ` in terms of multiplication. -/
theorem isAConvex_real_iff (a : ℝ) (V : Set ℝ) :
    IsAConvex a V ↔ ∀ x ∈ V, ∀ y ∈ V, a * x + (1 - a) * y ∈ V :=
  Iff.rfl

/-- The `$a$-convex$` hull of a subset `V` of a real vector space `E`, defined as the intersection
of all `$a$-convex$` sets containing `V`. -/
def aConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) : Set E :=
  ⋂₀ { S : Set E | V ⊆ S ∧ IsAConvex a S }

/-- Definitional unfolding of `aConvexHull`. -/
theorem aConvexHull_def {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) :
    aConvexHull a V = ⋂₀ { S : Set E | V ⊆ S ∧ IsAConvex a S } :=
  rfl

/-- Characterization of membership in `aConvexHull`. -/
@[simp, grind =]
theorem mem_aConvexHull_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E)
    (x : E) :
    x ∈ aConvexHull a V ↔ ∀ S : Set E, V ⊆ S → IsAConvex a S → x ∈ S := by
  rw [aConvexHull_def, Set.mem_sInter]
  exact ⟨fun h S hVS hS ↦ h S ⟨hVS, hS⟩, fun h S ⟨hVS, hS⟩ ↦ h S hVS hS⟩

/-- Every set is contained in its `$a$-convex$` hull. -/
theorem subset_aConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) :
    V ⊆ aConvexHull a V := by
  intro x hx
  exact (mem_aConvexHull_iff a V x).mpr fun S hVS _ ↦ hVS hx

/-- The `$a$-convex$` hull of a set is `$a$-convex$`. -/
theorem isAConvex_aConvexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (a : ℝ) (V : Set E) :
    IsAConvex a (aConvexHull a V) := by
  intro x hx y hy
  rw [mem_aConvexHull_iff] at hx hy ⊢
  intro S hVS hS
  exact hS _ (hx S hVS hS) _ (hy S hVS hS)

/-- The `$a$-convex$` hull of `V` is the smallest `$a$-convex$` set containing `V`. -/
theorem aConvexHull_minimal {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {V S : Set E}
    (hVS : V ⊆ S) (hS : IsAConvex a S) :
    aConvexHull a V ⊆ S := by
  intro x hx
  exact (mem_aConvexHull_iff a V x).mp hx S hVS hS

end AConvex

section Conjugates

/-- A real number `a` is totally real if every complex root of `minpoly ℚ a` has zero imaginary
part. -/
def IsTotallyReal (a : ℝ) : Prop :=
  ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → z.im = 0

/-- Definitional unfolding of `IsTotallyReal`. -/
theorem isTotallyReal_def (a : ℝ) :
    IsTotallyReal a = (∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → z.im = 0) :=
  rfl

/-- Characterization of `IsTotallyReal`. -/
@[simp, grind =]
theorem isTotallyReal_iff (a : ℝ) :
    IsTotallyReal a ↔ ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → z.im = 0 :=
  Iff.rfl

/-- A real number is totally real if and only if every complex root of `minpoly ℚ a` lies in the
image of `ℝ → ℂ`. -/
theorem isTotallyReal_iff_exists_real (a : ℝ) :
    IsTotallyReal a ↔ ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ a) = 0 → ∃ x : ℝ, (x : ℂ) = z := by
  constructor
  · intro h z hz
    exact ⟨z.re, Complex.ext rfl (h z hz).symm⟩
  · intro h z hz
    obtain ⟨x, rfl⟩ := h z hz
    exact Complex.ofReal_im x

/-- A complex number `z` is a nontrivial algebraic conjugate of `a : ℝ` if `z` is a root of
`minpoly ℚ a` distinct from `(a : ℂ)`. -/
def IsNontrivialConjugate (a : ℝ) (z : ℂ) : Prop :=
  Polynomial.aeval z (minpoly ℚ a) = 0 ∧ z ≠ (a : ℂ)

/-- Definitional unfolding of `IsNontrivialConjugate`. -/
theorem isNontrivialConjugate_def (a : ℝ) (z : ℂ) :
    IsNontrivialConjugate a z = (Polynomial.aeval z (minpoly ℚ a) = 0 ∧ z ≠ (a : ℂ)) :=
  rfl

/-- Characterization of `IsNontrivialConjugate`. -/
@[simp, grind =]
theorem isNontrivialConjugate_iff (a : ℝ) (z : ℂ) :
    IsNontrivialConjugate a z ↔ Polynomial.aeval z (minpoly ℚ a) = 0 ∧ z ≠ (a : ℂ) :=
  Iff.rfl

/-- Rational numbers have no nontrivial algebraic conjugates. -/
theorem not_isNontrivialConjugate_ratCast (q : ℚ) (z : ℂ) :
    ¬ IsNontrivialConjugate (q : ℝ) z := by
  rw [isNontrivialConjugate_iff]
  rintro ⟨hz, hne⟩
  have hmin : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q := by
    simpa [RingHom.algebraMap_toAlgebra] using minpoly.eq_X_sub_C ℝ q
  rw [hmin, map_sub, aeval_X, aeval_C, sub_eq_zero] at hz
  exact hne (by simpa [RingHom.algebraMap_toAlgebra] using hz)

/-- Rational numbers are totally real. -/
theorem isTotallyReal_ratCast (q : ℚ) : IsTotallyReal (q : ℝ) := by
  rw [isTotallyReal_iff_exists_real]
  intro z hz
  by_contra hnot
  have hne : z ≠ ((q : ℝ) : ℂ) := fun heq ↦ hnot ⟨(q : ℝ), heq.symm⟩
  exact not_isNontrivialConjugate_ratCast q z ⟨hz, hne⟩

/-- Integers have no nontrivial algebraic conjugates. -/
theorem not_isNontrivialConjugate_intCast (n : ℤ) (z : ℂ) :
    ¬ IsNontrivialConjugate (n : ℝ) z := by
  simpa using not_isNontrivialConjugate_ratCast (n : ℚ) z

/-- Integers are totally real. -/
theorem isTotallyReal_intCast (n : ℤ) : IsTotallyReal (n : ℝ) := by
  simpa using isTotallyReal_ratCast (n : ℚ)

end Conjugates

section DPolyAndDSet

/-- Recursive sequence of integer polynomial sets `$D_n(X) \subseteq \mathbb{Z}[X]$`, starting at
`DPolySeq 0 = {0, 1}` and closing under `f, g ↦ X * f + (1 - X) * g`. -/
noncomputable def DPolySeq : ℕ → Set ℤ[X]
  | 0 => {0, 1}
  | n + 1 =>
    { P | ∃ f ∈ DPolySeq n, ∃ g ∈ DPolySeq n,
      P = Polynomial.X * f + (1 - Polynomial.X) * g }

/-- Definitional equation for `DPolySeq 0`. -/
theorem dPolySeq_zero : DPolySeq 0 = ({0, 1} : Set ℤ[X]) :=
  rfl

/-- Definitional equation for `DPolySeq (n + 1)`. -/
theorem dPolySeq_succ (n : ℕ) :
    DPolySeq (n + 1) =
      { P | ∃ f ∈ DPolySeq n, ∃ g ∈ DPolySeq n,
        P = Polynomial.X * f + (1 - Polynomial.X) * g } :=
  rfl

/-- Membership characterization for `DPolySeq 0`. -/
@[simp, grind =]
theorem mem_dPolySeq_zero_iff (P : ℤ[X]) : P ∈ DPolySeq 0 ↔ P = 0 ∨ P = 1 :=
  Iff.rfl

/-- Membership characterization for `DPolySeq (n + 1)`. -/
@[simp, grind =]
theorem mem_dPolySeq_succ_iff (n : ℕ) (P : ℤ[X]) :
    P ∈ DPolySeq (n + 1) ↔
      ∃ f ∈ DPolySeq n, ∃ g ∈ DPolySeq n, P = Polynomial.X * f + (1 - Polynomial.X) * g :=
  Iff.rfl

/-- Each stage `DPolySeq n` is contained in `DPolySeq (n + 1)`. -/
theorem dPolySeq_subset_succ (n : ℕ) : DPolySeq n ⊆ DPolySeq (n + 1) := by
  intro P hP
  refine ⟨P, hP, P, hP, ?_⟩
  ring

/-- The sequence `DPolySeq` is monotone in its index. -/
theorem dPolySeq_mono {m n : ℕ} (hmn : m ≤ n) : DPolySeq m ⊆ DPolySeq n := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn
    exact Set.Subset.rfl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Set.Subset.rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (dPolySeq_subset_succ n)

/-- Zero belongs to `DPolySeq n` for every `n`. -/
theorem zero_mem_dPolySeq (n : ℕ) : (0 : ℤ[X]) ∈ DPolySeq n :=
  dPolySeq_mono (Nat.zero_le n) (Or.inl rfl)

/-- One belongs to `DPolySeq n` for every `n`. -/
theorem one_mem_dPolySeq (n : ℕ) : (1 : ℤ[X]) ∈ DPolySeq n :=
  dPolySeq_mono (Nat.zero_le n) (Or.inr rfl)

/-- The indeterminate `X` belongs to `DPolySeq 1`. -/
theorem x_mem_dPolySeq_one : (Polynomial.X : ℤ[X]) ∈ DPolySeq 1 := by
  refine ⟨1, Or.inr rfl, 0, Or.inl rfl, ?_⟩
  ring

/-- Pinch's polynomial family `$D(X) = \bigcup_{n=0}^\infty D_n(X) \subseteq \mathbb{Z}[X]$`. -/
noncomputable def DPoly : Set ℤ[X] :=
  ⋃ n : ℕ, DPolySeq n

/-- Definitional unfolding of `DPoly`. -/
theorem dPoly_def : DPoly = ⋃ n : ℕ, DPolySeq n :=
  rfl

/-- Membership characterization for `DPoly`. -/
@[simp, grind =]
theorem mem_dPoly_iff (P : ℤ[X]) : P ∈ DPoly ↔ ∃ n : ℕ, P ∈ DPolySeq n := by
  rw [dPoly_def, Set.mem_iUnion]

/-- Zero belongs to `DPoly`. -/
theorem zero_mem_dPoly : (0 : ℤ[X]) ∈ DPoly :=
  (mem_dPoly_iff 0).mpr ⟨0, zero_mem_dPolySeq 0⟩

/-- One belongs to `DPoly`. -/
theorem one_mem_dPoly : (1 : ℤ[X]) ∈ DPoly :=
  (mem_dPoly_iff 1).mpr ⟨0, one_mem_dPolySeq 0⟩

/-- The indeterminate `X` belongs to `DPoly`. -/
theorem x_mem_dPoly : (Polynomial.X : ℤ[X]) ∈ DPoly :=
  (mem_dPoly_iff Polynomial.X).mpr ⟨1, x_mem_dPolySeq_one⟩

/-- Pinch's set `$D(a) = \{ f(a) : f \in D(X) \} \subseteq \mathbb{R}$`. -/
def DSet (a : ℝ) : Set ℝ :=
  { y | ∃ f ∈ DPoly, Polynomial.aeval a f = y }

/-- Definitional unfolding of `DSet`. -/
theorem dSet_def (a : ℝ) : DSet a = { y | ∃ f ∈ DPoly, Polynomial.aeval a f = y } :=
  rfl

/-- Membership characterization for `DSet`. -/
@[simp, grind =]
theorem mem_dSet_iff (a y : ℝ) : y ∈ DSet a ↔ ∃ f ∈ DPoly, Polynomial.aeval a f = y :=
  Iff.rfl

/-- Zero belongs to `DSet a` for every `a : ℝ`. -/
theorem zero_mem_dSet (a : ℝ) : (0 : ℝ) ∈ DSet a :=
  ⟨0, zero_mem_dPoly, map_zero _⟩

/-- One belongs to `DSet a` for every `a : ℝ`. -/
theorem one_mem_dSet (a : ℝ) : (1 : ℝ) ∈ DSet a :=
  ⟨1, one_mem_dPoly, map_one _⟩

/-- The parameter `a` itself belongs to `DSet a`. -/
theorem self_mem_dSet (a : ℝ) : a ∈ DSet a :=
  ⟨Polynomial.X, x_mem_dPoly, aeval_X a⟩

/-- The set `DSet a` is `$a$-convex$`. -/
theorem isAConvex_dSet (a : ℝ) : IsAConvex a (DSet a) := by
  rw [isAConvex_real_iff]
  rintro x ⟨f, hf, rfl⟩ y ⟨g, hg, rfl⟩
  rw [mem_dPoly_iff] at hf hg
  obtain ⟨m, hm⟩ := hf
  obtain ⟨n, hn⟩ := hg
  refine ⟨Polynomial.X * f + (1 - Polynomial.X) * g, ?_, ?_⟩
  · exact (mem_dPoly_iff _).mpr ⟨max m n + 1,
      ⟨f, dPolySeq_mono (le_max_left m n) hm, g, dPolySeq_mono (le_max_right m n) hn, rfl⟩⟩
  · simp

private lemma aeval_mem_aConvexHull_of_mem_dPolySeq (a : ℝ) :
    ∀ n : ℕ, ∀ f ∈ DPolySeq n, Polynomial.aeval a f ∈ aConvexHull a {0, 1}
  | 0, f, hf => by
    rcases (mem_dPolySeq_zero_iff f).mp hf with rfl | rfl
    · simpa using subset_aConvexHull a {0, 1} (Set.mem_insert (0 : ℝ) {1})
    · simpa using subset_aConvexHull a {0, 1} (Set.mem_insert_of_mem (0 : ℝ) rfl)
  | n + 1, f, hf => by
    obtain ⟨f₁, hf₁, f₂, hf₂, rfl⟩ := (mem_dPolySeq_succ_iff n f).mp hf
    have ih₁ := aeval_mem_aConvexHull_of_mem_dPolySeq a n f₁ hf₁
    have ih₂ := aeval_mem_aConvexHull_of_mem_dPolySeq a n f₂ hf₂
    have hc := isAConvex_aConvexHull a ({0, 1} : Set ℝ) _ ih₁ _ ih₂
    simpa [smul_eq_mul] using hc

/-- Pinch's characterization: `DSet a` equals the `$a$-convex$` hull of `{0, 1}` in `ℝ`. -/
theorem DSet_eq_aConvexHull (a : ℝ) : DSet a = aConvexHull a {0, 1} := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro y ⟨f, hf, rfl⟩
    obtain ⟨n, hn⟩ := (mem_dPoly_iff f).mp hf
    exact aeval_mem_aConvexHull_of_mem_dPolySeq a n f hn
  · refine aConvexHull_minimal ?_ (isAConvex_dSet a)
    intro x hx
    rcases hx with rfl | rfl
    · exact zero_mem_dSet a
    · exact one_mem_dSet a

/-- A real parameter `a` is sparse if `DSet a` has no accumulation points in `ℝ`. -/
def IsSparse (a : ℝ) : Prop :=
  ∀ x : ℝ, ¬ AccPt x (Filter.principal (DSet a))

/-- Definitional unfolding of `IsSparse`. -/
theorem isSparse_def (a : ℝ) :
    IsSparse a = (∀ x : ℝ, ¬ AccPt x (Filter.principal (DSet a))) :=
  rfl

/-- Characterization of `IsSparse`. -/
@[simp, grind =]
theorem isSparse_iff (a : ℝ) :
    IsSparse a ↔ ∀ x : ℝ, ¬ AccPt x (Filter.principal (DSet a)) :=
  Iff.rfl

end DPolyAndDSet

section PinchLemma

private lemma sum_dPolySeq_recombine (n : ℕ) (a b : Fin (n + 1) → ℤ) (c : Fin (n + 2) → ℤ)
    (hc : ∀ j : Fin (n + 2),
      c j = (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) +
        (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0)) :
    Polynomial.X *
        (∑ k : Fin (n + 1),
          Polynomial.C (a k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))) +
      (1 - Polynomial.X) *
        (∑ k : Fin (n + 1),
          Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))) =
      ∑ j : Fin (n + 2),
        Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ)) := by
  have hleft :
      Polynomial.X *
          (∑ k : Fin (n + 1),
            Polynomial.C (a k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))) =
        ∑ k : Fin (n + 1),
          Polynomial.C (a k) * Polynomial.X ^ ((k : ℕ) + 1) *
            (1 - Polynomial.X) ^ (n + 1 - ((k : ℕ) + 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n + 1 - ((k : ℕ) + 1) = n - (k : ℕ) by omega, pow_succ]
    ring
  have hright :
      (1 - Polynomial.X) *
          (∑ k : Fin (n + 1),
            Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))) =
        ∑ k : Fin (n + 1),
          Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) *
            (1 - Polynomial.X) ^ (n + 1 - (k : ℕ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkn : (k : ℕ) ≤ n := Nat.lt_succ_iff.mp k.isLt
    rw [show n + 1 - (k : ℕ) = (n - (k : ℕ)) + 1 by omega, pow_succ]
    ring
  have hsum :
      ∑ j : Fin (n + 2),
          Polynomial.C (c j) * Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ)) =
        (∑ j : Fin (n + 2),
          Polynomial.C (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) *
            Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ))) +
        (∑ j : Fin (n + 2),
          Polynomial.C (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0) *
            Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hc j, map_add]
    ring
  have hA :
      ∑ j : Fin (n + 2),
          Polynomial.C (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) *
            Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ)) =
        ∑ k : Fin (n + 1),
          Polynomial.C (a k) * Polynomial.X ^ ((k : ℕ) + 1) *
            (1 - Polynomial.X) ^ (n + 1 - ((k : ℕ) + 1)) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, map_zero, zero_mul, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, Nat.add_one_sub_one, Fin.eta]
  have hB :
      ∑ j : Fin (n + 2),
          Polynomial.C (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0) *
            Polynomial.X ^ (j : ℕ) * (1 - Polynomial.X) ^ (n + 1 - (j : ℕ)) =
        ∑ k : Fin (n + 1),
          Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) *
            (1 - Polynomial.X) ^ (n + 1 - (k : ℕ)) := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, map_zero, zero_mul, add_zero,
      Fin.val_castSucc, Fin.is_lt, Fin.eta]
  rw [hleft, hright, hsum, hA, hB]

/-- Explicit characterization of the polynomial set `DPolySeq n` in terms of integer-weighted
Bernstein-type basis monomials `X ^ k * (1 - X) ^ (n - k)` with `0 ≤ c k ≤ n.choose k`. -/
theorem pinch_dPolySeq_eq (n : ℕ) :
    DPolySeq n =
      { P : ℤ[X] | ∃ c : Fin (n + 1) → ℤ, (∀ k, 0 ≤ c k ∧ c k ≤ (n.choose k : ℤ)) ∧
        P = ∑ k : Fin (n + 1),
          Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - k) } := by
  induction n with
  | zero =>
    ext P
    constructor
    · intro hP
      rcases (mem_dPolySeq_zero_iff P).mp hP with rfl | rfl
      · refine ⟨fun _ ↦ 0, fun k ↦ by fin_cases k; simp, by simp⟩
      · refine ⟨fun _ ↦ 1, fun k ↦ by fin_cases k; simp, by simp⟩
    · rintro ⟨c, hc, rfl⟩
      have hc0 := hc 0
      simp only [Fin.isValue, Fin.val_zero, Nat.choose_zero_right, Nat.cast_one] at hc0
      rw [Fin.sum_univ_one]
      simp only [Fin.isValue, Fin.val_zero, pow_zero, mul_one, tsub_zero]
      have h01 : c 0 = 0 ∨ c 0 = 1 := by omega
      rcases h01 with h0 | h1
      · simp [h0]
      · simp [h1]
  | succ n ih =>
    ext P
    constructor
    · intro hP
      obtain ⟨f, hf, g, hg, rfl⟩ := (mem_dPolySeq_succ_iff n P).mp hP
      rw [ih] at hf hg
      obtain ⟨a, ha, rfl⟩ := hf
      obtain ⟨b, hb, rfl⟩ := hg
      let c : Fin (n + 2) → ℤ := fun j ↦
        (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) +
          (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0)
      refine ⟨c, fun j ↦ ?_, ?_⟩
      · have h1 : 0 ≤ (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) := by
          split_ifs with hj
          · exact (ha _).1
          · exact le_rfl
        have h2 : 0 ≤ (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0) := by
          split_ifs with hj
          · exact (hb _).1
          · exact le_rfl
        refine ⟨add_nonneg h1 h2, ?_⟩
        by_cases hj0 : 0 < (j : ℕ)
        · have hpas : (n + 1).choose (j : ℕ) = n.choose ((j : ℕ) - 1) + n.choose (j : ℕ) :=
            Nat.choose_succ_left n j hj0
          have hu1 : a ⟨(j : ℕ) - 1, by omega⟩ ≤ (n.choose ((j : ℕ) - 1) : ℤ) :=
            (ha ⟨(j : ℕ) - 1, by omega⟩).2
          have hu2 : (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0) ≤
              (n.choose (j : ℕ) : ℤ) := by
            split_ifs with hjn
            · exact (hb ⟨(j : ℕ), hjn⟩).2
            · exact Int.natCast_nonneg _
          dsimp [c]
          rw [dite_eq_left hj0]
          omega
        · have hjz : (j : ℕ) = 0 := by omega
          have hu2 : b ⟨(j : ℕ), by omega⟩ ≤ (n.choose (j : ℕ) : ℤ) := (hb _).2
          dsimp [c]
          rw [dite_eq_right hj0, dite_eq_left (by omega), zero_add]
          simpa [hjz] using hu2
      · exact sum_dPolySeq_recombine n a b c fun j ↦ rfl
    · rintro ⟨c, hc, rfl⟩
      let a : Fin (n + 1) → ℤ := fun k ↦ min (c k.succ) (n.choose (k : ℕ) : ℤ)
      let b : Fin (n + 1) → ℤ := fun k ↦
        c k.castSucc - if hk : 0 < (k : ℕ) then a ⟨(k : ℕ) - 1, by omega⟩ else 0
      have ha : ∀ k : Fin (n + 1), 0 ≤ a k ∧ a k ≤ (n.choose (k : ℕ) : ℤ) := by
        intro k
        exact ⟨le_min (hc k.succ).1 (Int.natCast_nonneg _), min_le_right _ _⟩
      have hb : ∀ k : Fin (n + 1), 0 ≤ b k ∧ b k ≤ (n.choose (k : ℕ) : ℤ) := by
        intro k
        by_cases hk : 0 < (k : ℕ)
        · have hpas : (n + 1).choose (k : ℕ) = n.choose ((k : ℕ) - 1) + n.choose (k : ℕ) :=
            Nat.choose_succ_left n k hk
          have hck := hc k.castSucc
          simp only [Fin.val_castSucc] at hck
          have ha_prev : a ⟨(k : ℕ) - 1, by omega⟩ =
              min (c k.castSucc) (n.choose ((k : ℕ) - 1) : ℤ) := by
            have hidx : (⟨(k : ℕ) - 1, by omega⟩ : Fin (n + 1)).succ = k.castSucc := by
              ext
              simp only [Fin.val_succ, Fin.val_castSucc]
              omega
            simp only [a, hidx]
          dsimp [b]
          rw [dite_eq_left hk, ha_prev]
          omega
        · have hkz : (k : ℕ) = 0 := by omega
          have hck := hc k.castSucc
          simp only [Fin.val_castSucc, hkz, Nat.choose_zero_right, Nat.cast_one] at hck
          dsimp [b]
          rw [dite_eq_right hk, sub_zero]
          simpa [hkz] using hck
      have hc_decomp : ∀ j : Fin (n + 2),
          c j = (if hj : 0 < (j : ℕ) then a ⟨(j : ℕ) - 1, by omega⟩ else 0) +
            (if hj : (j : ℕ) < n + 1 then b ⟨(j : ℕ), hj⟩ else 0) := by
        intro j
        by_cases hj0 : 0 < (j : ℕ)
        · by_cases hjn : (j : ℕ) < n + 1
          · dsimp [b]
            rw [dite_eq_left hj0, dite_eq_left hjn, dite_eq_left hj0]
            ring
          · have hjl : (j : ℕ) = n + 1 := by omega
            have hcj := hc j
            rw [hjl, Nat.choose_self, Nat.cast_one] at hcj
            have hchn : (n.choose ((j : ℕ) - 1) : ℤ) = 1 := by
              rw [show (j : ℕ) - 1 = n by omega, Nat.choose_self, Nat.cast_one]
            rw [dite_eq_left hj0, dite_eq_right hjn, add_zero]
            dsimp [a]
            rw [show (⟨(j : ℕ) - 1 + 1, by omega⟩ : Fin (n + 2)) = j from
              Fin.ext (by simp; omega), hchn]
            omega
        · have hjz : (j : ℕ) = 0 := by omega
          rw [dite_eq_right hj0, dite_eq_left (by omega), zero_add]
          dsimp [b]
          rw [dite_eq_right hj0, sub_zero]
      let f : ℤ[X] := ∑ k : Fin (n + 1),
        Polynomial.C (a k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))
      let g : ℤ[X] := ∑ k : Fin (n + 1),
        Polynomial.C (b k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (n - (k : ℕ))
      refine (mem_dPolySeq_succ_iff n _).mpr ⟨f, ?_, g, ?_, ?_⟩
      · rw [ih]
        exact ⟨a, ha, rfl⟩
      · rw [ih]
        exact ⟨b, hb, rfl⟩
      · exact (sum_dPolySeq_recombine n a b c hc_decomp).symm

end PinchLemma

section PinchNotSparse

/-- If `S` is `$a$-convex$` in a real vector space `E`, then `S` is `$P(a)$-convex$` for every
`P ∈ DPolySeq n`. -/
theorem isAConvex_of_mem_dPolySeq {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {S : Set E}
    (hS : IsAConvex a S) :
    ∀ n : ℕ, ∀ P ∈ DPolySeq n, IsAConvex (Polynomial.aeval a P) S
  | 0, P, hP => by
    intro u hu v hv
    rcases (mem_dPolySeq_zero_iff P).mp hP with rfl | rfl
    · simpa using hv
    · simpa using hu
  | n + 1, P, hP => by
    obtain ⟨f, hf, g, hg, rfl⟩ := (mem_dPolySeq_succ_iff n P).mp hP
    have ihf := isAConvex_of_mem_dPolySeq hS n f hf
    have ihg := isAConvex_of_mem_dPolySeq hS n g hg
    intro u hu v hv
    have hcomb := hS _ (ihf u hu v hv) _ (ihg u hu v hv)
    have hlin :
        a • (Polynomial.aeval a f • u + (1 - Polynomial.aeval a f) • v) +
            (1 - a) • (Polynomial.aeval a g • u + (1 - Polynomial.aeval a g) • v) =
          Polynomial.aeval a (Polynomial.X * f + (1 - Polynomial.X) * g) • u +
            (1 - Polynomial.aeval a (Polynomial.X * f + (1 - Polynomial.X) * g)) • v := by
      simp only [map_add, map_mul, aeval_X, map_sub, map_one, smul_add, smul_smul]
      rw [add_add_add_comm, ← add_smul, ← add_smul]
      congr 2
      ring
    rwa [← hlin]

/-- If `S` is `$a$-convex$` in a real vector space `E`, then `S` is `$P(a)$-convex$` for every
`P ∈ DPoly`. -/
theorem isAConvex_of_mem_dPoly {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {S : Set E}
    (hS : IsAConvex a S) {P : ℤ[X]} (hP : P ∈ DPoly) :
    IsAConvex (Polynomial.aeval a P) S := by
  obtain ⟨n, hn⟩ := (mem_dPoly_iff P).mp hP
  exact isAConvex_of_mem_dPolySeq hS n P hn

/-- For any `P ∈ DPoly`, every nonnegative integer power of `Polynomial.aeval a P` belongs to
`DSet a`. -/
theorem pow_mem_dSet_of_mem_dPoly {a : ℝ} {P : ℤ[X]} (hP : P ∈ DPoly) :
    ∀ k : ℕ, (Polynomial.aeval a P) ^ k ∈ DSet a
  | 0 => by simpa using one_mem_dSet a
  | k + 1 => by
    have hconv := isAConvex_of_mem_dPoly (isAConvex_dSet a) hP
    have hk := hconv _ (pow_mem_dSet_of_mem_dPoly hP k) _ (zero_mem_dSet a)
    simpa [smul_eq_mul, pow_succ'] using hk

/-- If there exists `P ∈ DPoly` with `0 < Polynomial.aeval a P < 1`, then `a` is not sparse. -/
theorem not_isSparse_of_exists_dPoly_eval_Ioo {a : ℝ}
    (h : ∃ P ∈ DPoly, 0 < Polynomial.aeval a P ∧ Polynomial.aeval a P < 1) :
    ¬ IsSparse a := by
  obtain ⟨P, hP, hy0, hy1⟩ := h
  set y : ℝ := Polynomial.aeval a P
  have htend : Filter.Tendsto (fun k : ℕ ↦ y ^ (k + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hy0.le hy1).comp (Filter.tendsto_add_atTop_nat 1)
  have hacc : AccPt (0 : ℝ) (Filter.principal (DSet a)) := by
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨k, hk⟩ := (htend.eventually hU).exists
    exact ⟨y ^ (k + 1), ⟨hk, pow_mem_dSet_of_mem_dPoly hP (k + 1)⟩, (pow_pos hy0 (k + 1)).ne'⟩
  intro hsparse
  exact hsparse 0 hacc

end PinchNotSparse

end Papers.arxiv_2609_30771
