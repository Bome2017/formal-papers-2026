module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Spherical Codes", arXiv:2602.01638 (v1), https://arxiv.org/abs/2602.01638 (DOI:
   10.26117/2079-6641-2025-52-3-44-52). Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions

/-!
# Noncommutative Spherical Codes: Core Definitions and Inner Product API

Core definitions for noncommutative spherical codes in standard left Hilbert C⋆-modules
`C⋆ᵐᵒᵈ(A, Fin d → A)` over a unital C⋆-algebra `A`.

## Main declarations

- `Papers.arxiv_2602_01638.leftInner`: left-linear `A`-valued inner product
  `leftInner A x y := ⟪y, x⟫_A` on a `CStarModule A E`, together with sesquilinearity, adjoint,
  positivity, norm, and standard module coordinate lemmas
  (`Papers.arxiv_2602_01638.leftInner_std_eq`, `Papers.arxiv_2602_01638.norm_std_eq`).
- `Papers.arxiv_2602_01638.positiveCone`: positive cone `{a : A | ∃ b : A, star b * b = a}` of
  a non-unital C⋆-algebra `A`, identified with `{a : A | 0 ≤ a}` via
  `Papers.arxiv_2602_01638.mem_positiveCone_iff_nonneg`.
- `Papers.arxiv_2602_01638.IsNoncommSphericalCode` (and its synonym
  `Papers.arxiv_2602_01638.IsModularCode`): predicate for a noncommutative `(d, n, θ)`-spherical
  code (or `(d, n, θ)`-modular code) in `C⋆ᵐᵒᵈ(A, Fin d → A)`, together with the polarization
  reformulation `Papers.arxiv_2602_01638.isNoncommSphericalCode_iff_two_sub`, cosine monotonicity
  `Papers.arxiv_2602_01638.IsNoncommSphericalCode.mono_of_cos_le`, the empty-code lemma
  `Papers.arxiv_2602_01638.isNoncommSphericalCode_zero`, and the commutative `A = ℂ`
  specialization `Papers.arxiv_2602_01638.isNoncommSphericalCode_complex_iff`.
- `Papers.arxiv_2602_01638.IsOrthonormalFamily`, `Papers.arxiv_2602_01638.IsOrthonormalBasis`,
  `Papers.arxiv_2602_01638.stdBasisVec`, and
  `Papers.arxiv_2602_01638.isOrthonormalBasis_stdBasisVec`: orthonormal families, finite
  orthonormal bases, and the standard basis of `C⋆ᵐᵒᵈ(A, Fin d → A)`.

## Source correspondence

Formalizes the Hilbert C⋆-module inner product and norm conventions, Definition 2.1,
Eq. (2), the commutative `A = ℂ` remark, the positive cone `A⁺`, and the orthonormal basis
setup from Section 2 of `CODES.tex` (`arXiv:2602.01638v1`).
-/

public section

namespace Papers.arxiv_2602_01638

open scoped WithCStarModule

/-- The positive cone `{a : A | ∃ b : A, star b * b = a}` in a non-unital C⋆-algebra `A`. -/
@[expose]
def positiveCone (A : Type*) [NonUnitalCStarAlgebra A] : Set A :=
  {a : A | ∃ b : A, star b * b = a}

/-- Definitional equality for `Papers.arxiv_2602_01638.positiveCone`. -/
lemma positiveCone_def (A : Type*) [NonUnitalCStarAlgebra A] :
    positiveCone A = {a : A | ∃ b : A, star b * b = a} :=
  rfl

@[simp, grind =]
lemma mem_positiveCone_iff {A : Type*} [NonUnitalCStarAlgebra A] {a : A} :
    a ∈ positiveCone A ↔ ∃ b : A, star b * b = a :=
  Iff.rfl

/-- An element of a non-unital C⋆-algebra lies in `Papers.arxiv_2602_01638.positiveCone A` if
and only if it is nonnegative in the C⋆-algebraic partial order. -/
theorem mem_positiveCone_iff_nonneg {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {a : A} :
    a ∈ positiveCone A ↔ 0 ≤ a := by
  rw [mem_positiveCone_iff, CStarAlgebra.nonneg_iff_eq_star_mul_self]
  simp only [eq_comm]

/-- Zero belongs to the positive cone of any non-unital C⋆-algebra. -/
lemma zero_mem_positiveCone (A : Type*) [NonUnitalCStarAlgebra A] :
    (0 : A) ∈ positiveCone A :=
  ⟨0, by simp⟩

/-- Every element of the form `star b * b` belongs to the positive cone. -/
lemma star_mul_self_mem_positiveCone {A : Type*} [NonUnitalCStarAlgebra A] (b : A) :
    star b * b ∈ positiveCone A :=
  ⟨b, rfl⟩

section LeftInner

open scoped InnerProductSpace

/-- Left-linear `A`-valued inner product on a Hilbert C⋆-module `E`, obtained by swapping the
arguments of Mathlib's right-linear `CStarModule` inner product: `leftInner A x y = ⟪y, x⟫_A`. -/
@[expose]
def leftInner (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E]
    [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]
    (x y : E) : A :=
  ⟪y, x⟫_A

/-- Definitional equality for `Papers.arxiv_2602_01638.leftInner` as a two-argument map. -/
lemma leftInner_def (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E]
    [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E] :
    (leftInner A : E → E → A) = fun x y ↦ ⟪y, x⟫_A :=
  rfl

/-- Evaluation of `Papers.arxiv_2602_01638.leftInner` in terms of Mathlib's `CStarModule` inner
product. -/
lemma leftInner_apply (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E]
    [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]
    (x y : E) :
    leftInner A x y = ⟪y, x⟫_A :=
  rfl

/-- The C⋆-module norm equals the square root of the norm of the left self-inner product. -/
lemma norm_eq_sqrt_norm_leftInner_self (A : Type*) {E : Type*} [NonUnitalRing A] [StarRing A]
    [AddCommGroup E] [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E]
    [CStarModule A E] (x : E) :
    ‖x‖ = √‖leftInner A x x‖ :=
  CStarModule.norm_eq_sqrt_norm_inner_self x

section General

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
  [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]

@[simp]
lemma star_leftInner (x y : E) : star (leftInner A x y) = leftInner A y x :=
  CStarModule.star_inner y x

@[simp]
lemma isSelfAdjoint_leftInner_self (x : E) : IsSelfAdjoint (leftInner A x x) :=
  star_leftInner x x

/-- The left inner product of a vector with itself is nonnegative. -/
lemma leftInner_self_nonneg {x : E} : 0 ≤ leftInner A x x :=
  CStarModule.inner_self_nonneg

/-- A vector has zero left self-inner product if and only if it is zero. -/
lemma leftInner_self_eq_zero {x : E} : leftInner A x x = 0 ↔ x = 0 :=
  CStarModule.inner_self

end General

section NormSq

variable {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [AddCommGroup E]
  [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- The square of the C⋆-module norm equals the norm of the left self-inner product. -/
lemma norm_sq_eq_norm_leftInner_self (x : E) : ‖x‖ ^ 2 = ‖leftInner A x x‖ := by
  rw [norm_eq_sqrt_norm_leftInner_self A x, Real.sq_sqrt (norm_nonneg (leftInner A x x))]

end NormSq

section General

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
  [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]

@[simp]
lemma leftInner_add_left (x y z : E) :
    leftInner A (x + y) z = leftInner A x z + leftInner A y z :=
  CStarModule.inner_add_right

@[simp]
lemma leftInner_add_right (x y z : E) :
    leftInner A x (y + z) = leftInner A x y + leftInner A x z :=
  CStarModule.inner_add_left

@[simp]
lemma leftInner_op_smul_left (a : A) (x y : E) :
    leftInner A (a • x) y = a * leftInner A x y :=
  CStarModule.inner_op_smul_right

@[simp]
lemma leftInner_op_smul_right (a : A) (x y : E) :
    leftInner A x (a • y) = leftInner A x y * star a :=
  CStarModule.inner_op_smul_left

@[simp]
lemma leftInner_smul_left_complex (z : ℂ) (x y : E) :
    leftInner A (z • x) y = z • leftInner A x y :=
  CStarModule.inner_smul_right_complex

@[simp]
lemma leftInner_zero_left (y : E) : leftInner A (0 : E) y = 0 := by
  have h : leftInner A (0 : E) y + leftInner A (0 : E) y = 0 + leftInner A (0 : E) y := by
    rw [← leftInner_add_left, zero_add, zero_add]
  exact add_right_cancel h

@[simp]
lemma leftInner_zero_right (x : E) : leftInner A x (0 : E) = 0 := by
  have h : leftInner A x (0 : E) + leftInner A x (0 : E) = 0 + leftInner A x (0 : E) := by
    rw [← leftInner_add_right, zero_add, zero_add]
  exact add_right_cancel h

@[simp]
lemma leftInner_neg_left (x y : E) : leftInner A (-x) y = -leftInner A x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← leftInner_add_left, neg_add_cancel, leftInner_zero_left]

@[simp]
lemma leftInner_neg_right (x y : E) : leftInner A x (-y) = -leftInner A x y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← leftInner_add_right, neg_add_cancel, leftInner_zero_right]

@[simp]
lemma leftInner_sub_left (x y z : E) :
    leftInner A (x - y) z = leftInner A x z - leftInner A y z := by
  simp only [sub_eq_add_neg, leftInner_add_left, leftInner_neg_left]

@[simp]
lemma leftInner_sub_right (x y z : E) :
    leftInner A x (y - z) = leftInner A x y - leftInner A x z := by
  simp only [sub_eq_add_neg, leftInner_add_right, leftInner_neg_right]

@[simp]
lemma leftInner_sum_left {ι : Type*} (s : Finset ι) (x : ι → E) (y : E) :
    leftInner A (∑ i ∈ s, x i) y = ∑ i ∈ s, leftInner A (x i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

@[simp]
lemma leftInner_sum_right {ι : Type*} (s : Finset ι) (x : E) (y : ι → E) :
    leftInner A x (∑ i ∈ s, y i) = ∑ i ∈ s, leftInner A x (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, ih]

@[simp]
lemma leftInner_smul_left_real (r : ℝ) (x y : E) :
    leftInner A (r • x) y = r • leftInner A x y := by
  have h1 : r • x = (r : ℂ) • x := by simp
  have h2 : r • leftInner A x y = (r : ℂ) • leftInner A x y := by simp
  rw [h1, h2, leftInner_smul_left_complex]

section StarModule

variable [StarModule ℂ A]

@[simp]
lemma leftInner_smul_right_complex (z : ℂ) (x y : E) :
    leftInner A x (z • y) = star z • leftInner A x y :=
  CStarModule.inner_smul_left_complex

@[simp]
lemma leftInner_smul_right_real (r : ℝ) (x y : E) :
    leftInner A x (r • y) = r • leftInner A x y :=
  CStarModule.inner_smul_left_real

end StarModule

end General

section Std

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- On `A` viewed as a C⋆-module over itself, `leftInner A a b = a * star b`. -/
lemma leftInner_self_algebra_eq (a b : A) : leftInner A a b = a * star b :=
  WithCStarModule.inner_def b a

/-- On a finite product Hilbert C⋆-module `C⋆ᵐᵒᵈ(A, Π i, E i)`, the left inner product splits
as the sum of the component left inner products. -/
lemma leftInner_pi {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, Module ℂ (E i)] [∀ i, SMul A (E i)]
    [∀ i, CStarModule A (E i)] (x y : C⋆ᵐᵒᵈ(A, Π i, E i)) :
    leftInner A x y = ∑ i : ι, leftInner A (x i) (y i) :=
  WithCStarModule.pi_inner y x

/-- Coordinate formula for `Papers.arxiv_2602_01638.leftInner` on the standard Hilbert
C⋆-module `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem leftInner_std_eq {d : ℕ} (x y : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    leftInner A x y = ∑ j : Fin d, x j * star (y j) := by
  rw [leftInner_apply, WithCStarModule.pi_inner]
  simp [WithCStarModule.inner_def]

/-- Coordinate formula for the Hilbert C⋆-module norm on `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem norm_std_eq {d : ℕ} (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    ‖x‖ = √‖∑ j : Fin d, x j * star (x j)‖ := by
  rw [norm_eq_sqrt_norm_leftInner_self A x, leftInner_std_eq]

end Std

end LeftInner

section NoncommSphericalCode

/-- A family `τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)` in the standard left Hilbert C⋆-module over a
unital C⋆-algebra `A` is a noncommutative `(d, n, θ)`-spherical code (or `(d, n, θ)`-modular
code) if each `τ j` satisfies `leftInner A (τ j) (τ j) = 1` and
`algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k)` for all `j ≠ k`. -/
@[expose]
def IsNoncommSphericalCode {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (d n : ℕ) (θ : ℝ) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) : Prop :=
  (∀ j : Fin n, leftInner A (τ j) (τ j) = 1) ∧
    ∀ j k : Fin n, j ≠ k →
      algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k)

/-- Synonym for `IsNoncommSphericalCode`: a `(d, n, θ)`-modular code in `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
abbrev IsModularCode := @IsNoncommSphericalCode

/-- Definitional characterization of `Papers.arxiv_2602_01638.IsNoncommSphericalCode`. -/
lemma isNoncommSphericalCode_def {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d n : ℕ) (θ : ℝ) (τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    IsNoncommSphericalCode d n θ τ ↔
      (∀ j : Fin n, leftInner A (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k →
          algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k) :=
  Iff.rfl

@[simp, grind =]
lemma isNoncommSphericalCode_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} :
    IsNoncommSphericalCode d n θ τ ↔
      (∀ j : Fin n, leftInner A (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k →
          algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k) :=
  Iff.rfl

/-- Each vector in a noncommutative spherical code has left self-inner product `1`. -/
lemma IsNoncommSphericalCode.inner_self_eq_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsNoncommSphericalCode d n θ τ) (j : Fin n) :
    leftInner A (τ j) (τ j) = 1 :=
  hτ.1 j

/-- Distinct vectors in a noncommutative `(d, n, θ)`-spherical code satisfy the positive-cone
separation bound `algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k)`. -/
lemma IsNoncommSphericalCode.le_inner_sub {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsNoncommSphericalCode d n θ τ) {j k : Fin n} (hjk : j ≠ k) :
    algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ leftInner A (τ j - τ k) (τ j - τ k) :=
  hτ.2 j k hjk

/-- Polarization identity for vectors with left self-inner product `1` in a Hilbert C⋆-module:
`2 - leftInner A x y - leftInner A y x = leftInner A (x - y) (x - y)`. -/
lemma leftInner_sub_self_eq_two_sub {A E : Type*} [Ring A] [StarRing A] [AddCommGroup E]
    [Module ℂ A] [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]
    {x y : E} (hx : leftInner A x x = 1) (hy : leftInner A y y = 1) :
    2 - leftInner A x y - leftInner A y x = leftInner A (x - y) (x - y) := by
  simp only [leftInner_sub_left, leftInner_sub_right, hx, hy]
  rw [← one_add_one_eq_two]
  abel

/-- Equivalence between `IsNoncommSphericalCode` and the expanded inner-product inequality
`algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤ 2 - leftInner A (τ j) (τ k) - leftInner A (τ k) (τ j)`. -/
theorem isNoncommSphericalCode_iff_two_sub {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} :
    IsNoncommSphericalCode d n θ τ ↔
      (∀ j : Fin n, leftInner A (τ j) (τ j) = 1) ∧
        ∀ j k : Fin n, j ≠ k →
          algebraMap ℝ A (2 * (1 - Real.cos θ)) ≤
            2 - leftInner A (τ j) (τ k) - leftInner A (τ k) (τ j) := by
  rw [isNoncommSphericalCode_iff]
  refine and_congr_right fun h1 ↦ ?_
  refine forall₃_congr fun j k _ ↦ ?_
  rw [leftInner_sub_self_eq_two_sub (h1 j) (h1 k)]

/-- A noncommutative `(d, n, θ₁)`-spherical code is also a `(d, n, θ₂)`-spherical code whenever
`Real.cos θ₁ ≤ Real.cos θ₂`. -/
theorem IsNoncommSphericalCode.mono_of_cos_le {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {θ₁ θ₂ : ℝ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)}
    (hτ : IsNoncommSphericalCode d n θ₁ τ) (hcos : Real.cos θ₁ ≤ Real.cos θ₂) :
    IsNoncommSphericalCode d n θ₂ τ := by
  refine ⟨hτ.inner_self_eq_one, fun j k hjk ↦ le_trans ?_ (hτ.le_inner_sub hjk)⟩
  rw [← sub_nonneg, ← map_sub]
  have hdiff : 0 ≤ 2 * (1 - Real.cos θ₁) - 2 * (1 - Real.cos θ₂) := by linarith
  rw [← Real.mul_self_sqrt hdiff, map_mul]
  have hsa :
      IsSelfAdjoint (algebraMap ℝ A √(2 * (1 - Real.cos θ₁) - 2 * (1 - Real.cos θ₂))) :=
    IsSelfAdjoint.algebraMap A (star_trivial _)
  simpa [hsa.star_eq] using
    star_mul_self_nonneg (algebraMap ℝ A √(2 * (1 - Real.cos θ₁) - 2 * (1 - Real.cos θ₂)))

/-- Any empty family `Fin 0 → C⋆ᵐᵒᵈ(A, Fin d → A)` is a noncommutative `(d, 0, θ)`-spherical
code. -/
theorem isNoncommSphericalCode_zero {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : ℕ) (θ : ℝ) (τ : Fin 0 → C⋆ᵐᵒᵈ(A, Fin d → A)) :
    IsNoncommSphericalCode d 0 θ τ := by
  simp

/-- At `θ = 0`, `IsNoncommSphericalCode d n 0 τ` reduces to every vector having left self-inner
product `1`. -/
theorem isNoncommSphericalCode_zero_angle_iff {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] {d n : ℕ} {τ : Fin n → C⋆ᵐᵒᵈ(A, Fin d → A)} :
    IsNoncommSphericalCode d n 0 τ ↔ ∀ j : Fin n, leftInner A (τ j) (τ j) = 1 := by
  constructor
  · intro hτ
    exact hτ.inner_self_eq_one
  · intro h
    refine ⟨h, fun j k _ ↦ ?_⟩
    simpa using leftInner_self_nonneg (A := A) (x := τ j - τ k)

section Complex

open scoped ComplexOrder

private lemma leftInner_complex_self_eq_one_iff_norm {d : ℕ} (x : C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)) :
    leftInner ℂ x x = 1 ↔ ‖x‖ = 1 := by
  constructor
  · intro h
    rw [norm_eq_sqrt_norm_leftInner_self ℂ x, h, norm_one, Real.sqrt_one]
  · intro h
    have hnn : 0 ≤ leftInner ℂ x x := leftInner_self_nonneg
    have hnorm : ‖leftInner ℂ x x‖ = 1 := by
      have hsq := congrArg (· ^ 2) (norm_eq_sqrt_norm_leftInner_self ℂ x)
      rw [h, one_pow, Real.sq_sqrt (norm_nonneg _)] at hsq
      exact hsq.symm
    have hre : (leftInner ℂ x x).re = 1 := by
      rw [Complex.re_eq_norm.mpr hnn, hnorm]
    have him : (leftInner ℂ x x).im = 0 := (Complex.nonneg_iff.mp hnn).2.symm
    exact Complex.ext hre him

/-- Specialization of `IsNoncommSphericalCode` to the commutative C⋆-algebra `A = ℂ`: a family
`τ : Fin n → C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)` is a noncommutative `(d, n, θ)`-spherical code if and only
if every `τ j` has norm `1` and `(leftInner ℂ (τ j) (τ k)).re ≤ Real.cos θ` for all `j ≠ k`. -/
theorem isNoncommSphericalCode_complex_iff {d n : ℕ} {θ : ℝ}
    {τ : Fin n → C⋆ᵐᵒᵈ(ℂ, Fin d → ℂ)} :
    IsNoncommSphericalCode d n θ τ ↔
      (∀ j : Fin n, ‖τ j‖ = 1) ∧
        ∀ j k : Fin n, j ≠ k → (leftInner ℂ (τ j) (τ k)).re ≤ Real.cos θ := by
  rw [isNoncommSphericalCode_iff_two_sub]
  refine and_congr (forall_congr' fun j ↦ leftInner_complex_self_eq_one_iff_norm (τ j)) ?_
  refine forall₃_congr fun j k _ ↦ ?_
  rw [← star_leftInner (τ j) (τ k), Complex.le_def]
  simp only [Complex.coe_algebraMap, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat, Complex.star_def, Complex.conj_re,
    Complex.conj_im, sub_neg_eq_add, zero_sub]
  constructor <;> intro h
  · linarith [h.1]
  · exact ⟨by linarith, by ring⟩

end Complex

end NoncommSphericalCode

section Orthonormal

section Abstract

variable (A : Type*) {E ι : Type*} [Ring A] [StarRing A] [AddCommGroup E] [Module ℂ A]
  [Module ℂ E] [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]

/-- A family `v : ι → E` in a left Hilbert C⋆-module over a unital ring `A` is orthonormal if
`leftInner A (v i) (v i) = 1` for every `i` and `leftInner A (v i) (v j) = 0` for all `i ≠ j`. -/
@[expose]
def IsOrthonormalFamily (v : ι → E) : Prop :=
  (∀ i : ι, leftInner A (v i) (v i) = 1) ∧ ∀ i j : ι, i ≠ j → leftInner A (v i) (v j) = 0

/-- Definitional characterization of `Papers.arxiv_2602_01638.IsOrthonormalFamily`. -/
lemma isOrthonormalFamily_def (v : ι → E) :
    IsOrthonormalFamily A v ↔
      (∀ i : ι, leftInner A (v i) (v i) = 1) ∧ ∀ i j : ι, i ≠ j → leftInner A (v i) (v j) = 0 :=
  Iff.rfl

@[simp, grind =]
lemma isOrthonormalFamily_iff {v : ι → E} :
    IsOrthonormalFamily A v ↔
      (∀ i : ι, leftInner A (v i) (v i) = 1) ∧ ∀ i j : ι, i ≠ j → leftInner A (v i) (v j) = 0 :=
  Iff.rfl

/-- Characterization of an orthonormal family using Kronecker-delta `if`-expressions. -/
lemma isOrthonormalFamily_iff_ite [DecidableEq ι] (v : ι → E) :
    IsOrthonormalFamily A v ↔ ∀ i j : ι, leftInner A (v i) (v j) = if i = j then 1 else 0 := by
  constructor
  · intro hv i j
    split_ifs with hij
    · subst hij; exact hv.1 i
    · exact hv.2 i j hij
  · intro h
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · simpa using h i i
    · simpa [hij] using h i j

/-- A finite family `v : ι → E` in a left Hilbert C⋆-module over a unital ring `A` is an
orthonormal basis if it is an orthonormal family and every vector `x : E` equals
`∑ i : ι, leftInner A x (v i) • v i`. -/
@[expose]
def IsOrthonormalBasis [Fintype ι] (v : ι → E) : Prop :=
  IsOrthonormalFamily A v ∧ ∀ x : E, x = ∑ i : ι, leftInner A x (v i) • v i

/-- Definitional characterization of `Papers.arxiv_2602_01638.IsOrthonormalBasis`. -/
lemma isOrthonormalBasis_def [Fintype ι] (v : ι → E) :
    IsOrthonormalBasis A v ↔
      IsOrthonormalFamily A v ∧ ∀ x : E, x = ∑ i : ι, leftInner A x (v i) • v i :=
  Iff.rfl

@[simp, grind =]
lemma isOrthonormalBasis_iff [Fintype ι] {v : ι → E} :
    IsOrthonormalBasis A v ↔
      IsOrthonormalFamily A v ∧ ∀ x : E, x = ∑ i : ι, leftInner A x (v i) • v i :=
  Iff.rfl

end Abstract

section OrthonormalProj

variable {A E ι : Type*} [Ring A] [StarRing A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
  [PartialOrder A] [SMul A E] [Norm A] [Norm E] [CStarModule A E]

/-- Diagonal condition for an orthonormal family: `leftInner A (v i) (v i) = 1`. -/
lemma IsOrthonormalFamily.inner_self_eq_one {v : ι → E} (hv : IsOrthonormalFamily A v)
    (i : ι) : leftInner A (v i) (v i) = 1 :=
  hv.1 i

/-- Off-diagonal condition for an orthonormal family: `leftInner A (v i) (v j) = 0` for `i ≠ j`. -/
lemma IsOrthonormalFamily.inner_ne {v : ι → E} (hv : IsOrthonormalFamily A v) {i j : ι}
    (hij : i ≠ j) : leftInner A (v i) (v j) = 0 :=
  hv.2 i j hij

/-- Left inner product of the difference of two distinct vectors in an orthonormal family equals
`2`. -/
lemma IsOrthonormalFamily.leftInner_sub_self {v : ι → E} (hv : IsOrthonormalFamily A v)
    {i j : ι} (hij : i ≠ j) : leftInner A (v i - v j) (v i - v j) = 2 := by
  rw [← leftInner_sub_self_eq_two_sub (hv.inner_self_eq_one i) (hv.inner_self_eq_one j),
    hv.inner_ne hij, hv.inner_ne hij.symm, sub_zero, sub_zero]

/-- An orthonormal basis is in particular an orthonormal family. -/
lemma IsOrthonormalBasis.isOrthonormalFamily [Fintype ι] {v : ι → E}
    (hv : IsOrthonormalBasis A v) : IsOrthonormalFamily A v :=
  hv.1

/-- Fourier expansion of any vector with respect to a finite orthonormal basis. -/
lemma IsOrthonormalBasis.eq_sum_leftInner_smul [Fintype ι] {v : ι → E}
    (hv : IsOrthonormalBasis A v) (x : E) :
    x = ∑ i : ι, leftInner A x (v i) • v i :=
  hv.2 x

end OrthonormalProj

section OrthonormalModule

variable {A E ι : Type*} [Ring A] [StarRing A] [AddCommGroup E] [Module ℂ A] [Module ℂ E]
  [PartialOrder A] [Module A E] [Norm A] [Norm E] [CStarModule A E] [Fintype ι]

/-- An orthonormal basis is linearly independent over `A`. -/
lemma IsOrthonormalBasis.linearIndependent {v : ι → E} (hv : IsOrthonormalBasis A v) :
    LinearIndependent A v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hinner := congrArg (leftInner A · (v j)) hc
  simp only [leftInner_sum_left, leftInner_op_smul_left, leftInner_zero_left] at hinner
  rw [Finset.sum_eq_single j] at hinner
  · simpa [hv.isOrthonormalFamily.inner_self_eq_one j] using hinner
  · intro i _ hij
    simp [hv.isOrthonormalFamily.inner_ne hij]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

/-- A finite orthonormal basis spans the ambient left `A`-module `E`. -/
lemma IsOrthonormalBasis.span_eq_top {v : ι → E} (hv : IsOrthonormalBasis A v) :
    Submodule.span A (Set.range v) = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro x
  rw [hv.eq_sum_leftInner_smul x]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- A finite orthonormal family in a left `A`-module is an orthonormal basis if and only if its
`A`-linear span is all of `E`. -/
theorem isOrthonormalBasis_iff_span_eq_top {v : ι → E} :
    IsOrthonormalBasis A v ↔ IsOrthonormalFamily A v ∧ Submodule.span A (Set.range v) = ⊤ := by
  refine ⟨fun hv ↦ ⟨hv.isOrthonormalFamily, hv.span_eq_top⟩, fun ⟨hfam, hspan⟩ ↦ ⟨hfam, ?_⟩⟩
  intro x
  have hx : x ∈ Submodule.span A (Set.range v) := hspan ▸ Submodule.mem_top
  rw [Submodule.mem_span_range_iff_exists_fun] at hx
  obtain ⟨c, rfl⟩ := hx
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hc : leftInner A (∑ i : ι, c i • v i) (v j) = c j := by
    simp only [leftInner_sum_left, leftInner_op_smul_left]
    rw [Finset.sum_eq_single j]
    · simp [hfam.inner_self_eq_one j]
    · intro i _ hij
      simp [hfam.inner_ne hij]
    · intro hj
      exact (hj (Finset.mem_univ j)).elim
  rw [hc]

end OrthonormalModule

section StdBasis

/-- The `i`-th standard basis vector in the standard left Hilbert C⋆-module
`C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
@[expose]
def stdBasisVec (A : Type*) [Zero A] [One A] (d : ℕ) (i : Fin d) : C⋆ᵐᵒᵈ(A, Fin d → A) :=
  (WithCStarModule.equiv A (Fin d → A)).symm (Pi.single i 1)

/-- Definitional equality for `Papers.arxiv_2602_01638.stdBasisVec`. -/
lemma stdBasisVec_def (A : Type*) [Zero A] [One A] (d : ℕ) (i : Fin d) :
    stdBasisVec A d i = (WithCStarModule.equiv A (Fin d → A)).symm (Pi.single i 1) :=
  rfl

@[simp, grind =]
lemma stdBasisVec_apply {A : Type*} [Zero A] [One A] {d : ℕ} (i j : Fin d) :
    stdBasisVec A d i j = if j = i then 1 else 0 := by
  simp [stdBasisVec_def, Pi.single_apply]

private lemma std_sum_apply {A : Type*} [NonUnitalRing A] {ι : Type*} {d : ℕ} (s : Finset ι)
    (f : ι → C⋆ᵐᵒᵈ(A, Fin d → A)) (j : Fin d) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  change WithCStarModule.addEquiv A (Fin d → A) (∑ i ∈ s, f i) j = _
  rw [map_sum, Finset.sum_apply]
  rfl

section StdBasisCStar

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

@[simp]
lemma leftInner_stdBasisVec_right {d : ℕ} (x : C⋆ᵐᵒᵈ(A, Fin d → A)) (i : Fin d) :
    leftInner A x (stdBasisVec A d i) = x i := by
  rw [leftInner_apply, stdBasisVec_def, WithCStarModule.inner_single_left,
    WithCStarModule.inner_def]
  simp

@[simp]
lemma leftInner_stdBasisVec_left {d : ℕ} (i : Fin d) (x : C⋆ᵐᵒᵈ(A, Fin d → A)) :
    leftInner A (stdBasisVec A d i) x = star (x i) := by
  rw [leftInner_apply, stdBasisVec_def, WithCStarModule.inner_single_right,
    WithCStarModule.inner_def]
  simp

end StdBasisCStar

/-- The standard basis vectors form an orthonormal family in `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem isOrthonormalFamily_stdBasisVec (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : ℕ) :
    IsOrthonormalFamily A (stdBasisVec A d) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · simp
  · simp [hij.symm]

/-- The standard basis vectors form an orthonormal basis of `C⋆ᵐᵒᵈ(A, Fin d → A)`. -/
theorem isOrthonormalBasis_stdBasisVec (A : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (d : ℕ) :
    IsOrthonormalBasis A (stdBasisVec A d) := by
  refine ⟨isOrthonormalFamily_stdBasisVec A d, fun x ↦ ?_⟩
  ext j
  rw [std_sum_apply]
  simp only [WithCStarModule.smul_apply, leftInner_stdBasisVec_right, stdBasisVec_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij.symm]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

end StdBasis

end Orthonormal

end Papers.arxiv_2602_01638

end
