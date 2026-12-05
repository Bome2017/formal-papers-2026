module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2602_12519.Defs

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# $\frac{1}{2}$-Derivations and Solvable Transposed Novikov-Poisson Algebras

This module formalizes Sections 3.1 and 3.2 of Jiarou Jin and Yanyong Hong, *Transposed
Novikov-Poisson algebras* (`arXiv:2602.12519v1`), establishing the structural correspondence
between $\frac{1}{2}$-derivations of left Novikov algebras and transposed Novikov-Poisson
algebra structures, higher identities and Hom-Novikov bridges, the full three-way equivalence
between right nilpotency, nilpotency of the square subalgebra, and solvability for left Novikov
algebras, annihilator ideal properties, existence criteria for nontrivial $\frac{1}{2}$-derivations
and transposed Novikov-Poisson structures, and the vacuity resolution and repair of the
`Ann_A(A ∘ A)` constructions. Concrete complex coordinate models and errata witnesses are
formalized in `Papers/arxiv_2602_12519/SolvableExamples.lean`.

## Main declarations

- `Papers.arxiv_2602_12519.isHalfDerivation_smul_id`,
  `Papers.arxiv_2602_12519.isTrivialHalfDerivation_smul_id`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isHalfDerivation_leftMul`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isHalfDerivation_rightMul`:
  scalar $\frac{1}{2}$-derivations and left/right dot-multiplication $\frac{1}{2}$-derivations.
- `Papers.arxiv_2602_12519.laurent_mul_isLeftNovikovBilin`,
  `Papers.arxiv_2602_12519.laurent_isHalfDerivation_iff`,
  `Papers.arxiv_2602_12519.laurent_isHalfDerivation_iff_exists_sum`,
  `Papers.arxiv_2602_12519.laurentWeightedDot`,
  `Papers.arxiv_2602_12519.isTransposedNovikovPoisson_laurent_iff`:
  classification of $\frac{1}{2}$-derivations and transposed Novikov-Poisson structures on
  `R[T;T⁻¹]`.
- `Papers.arxiv_2602_12519.eq_zero_of_only_trivial_halfDerivations`,
  `Papers.arxiv_2602_12519.eq_zero_of_only_trivial_halfDerivations_of_finrank`:
  triviality of all transposed Novikov-Poisson structures in dimension at least `2` when every
  $\frac{1}{2}$-derivation is scalar.
- `Papers.arxiv_2602_12519.IsHalfDerivation.mul_apply_eq`,
  `Papers.arxiv_2602_12519.IsHalfDerivation.commutator_mul_apply`,
  `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson.isHomNovikov_leftMul`:
  cubic $\frac{1}{2}$-derivation identities and induced Hom-Novikov structures.
- `Papers.arxiv_2602_12519.squareSubalgebra`,
  `Papers.arxiv_2602_12519.isRightNilpotent_iff_isNilpotent_squareSubalgebra`,
  `Papers.arxiv_2602_12519.isNilpotent_squareSubalgebra_iff_isSolvable`,
  `Papers.arxiv_2602_12519.isRightNilpotent_iff_isSolvable`:
  unconditional proof of the Shestakov–Zhang equivalence for left Novikov algebras.
- `Papers.arxiv_2602_12519.isTwoSidedIdealSubmodule_leftAnnihilator`,
  `Papers.arxiv_2602_12519.isTwoSidedIdealSubmodule_annihilatorSubmodule`,
  `Papers.arxiv_2602_12519.exists_isNontrivialHalfDerivation_of_decomposable`,
  `Papers.arxiv_2602_12519.exists_isNontrivialHalfDerivation_of_annihilator_ne_bot`,
  `Papers.arxiv_2602_12519.exists_nontrivial_transposedNovikovPoisson_of_annihilator_ne_bot`,
  `Papers.arxiv_2602_12519.exists_nontrivial_transposedNovikovPoisson_of_isSolvable`:
  annihilator ideals and existence of nontrivial $\frac{1}{2}$-derivations and transposed
  Novikov-Poisson structures when `Ann_A(A) ≠ ⊥`.
- `Papers.arxiv_2602_12519.annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot`,
  `Papers.arxiv_2602_12519.exists_isNontrivialHalfDerivation_of_mem_annihilator_square`,
  `Papers.arxiv_2602_12519.exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square`:
  vacuity resolution and repaired `Ann_A(A ∘ A)` constructions.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`:
  - Remark 3.2 (L1247–1255): `isHalfDerivation_smul_id`, `isTrivialHalfDerivation_smul_id`.
  - Lemma 3.3 (`\label{1/2derivationintheT}`, L1258–1263):
    `IsTransposedNovikovPoisson.isHalfDerivation_leftMul`,
    `IsTransposedNovikovPoisson.isHalfDerivation_rightMul`.
  - Example 3.4 (L1268–1284): `laurent_mul_isLeftNovikovBilin`, `laurent_isHalfDerivation_iff`,
    `laurent_isHalfDerivation_iff_exists_sum`, `laurentWeightedDot`,
    `laurentWeightedDot_T_eq_sum`, `isTransposedNovikovPoisson_laurentWeightedDot`,
    `isTransposedNovikovPoisson_laurent_iff`.
  - Theorem 3.5 (`\label{1/2-trans}`, L1287–1293): `eq_zero_of_only_trivial_halfDerivations`,
    `isTrivialTransposedNovikovPoisson_of_only_trivial_halfDerivations`,
    `eq_zero_of_only_trivial_halfDerivations_of_finrank`,
    `isTrivialTransposedNovikovPoisson_of_only_trivial_halfDerivations_of_finrank`.
  - Lemma 3.6 (`\label{1/2id,1/2id1,1/2id2}`, L1296–1334):
    `IsHalfDerivation.mul_apply_eq`, `IsHalfDerivation.commutator_mul_apply`.
  - Proposition 3.8 (L1348–1359): `IsTransposedNovikovPoisson.isHomNovikov_leftMul`.
  - Remark 3.10 (`\label{rmk-equiv}`, L1370–1372): `squareSubalgebra`,
    `isRightNilpotent_iff_isNilpotent_squareSubalgebra`,
    `isNilpotent_squareSubalgebra_iff_isSolvable`, `isRightNilpotent_iff_isSolvable`.
  - Lemma 3.11 (`\label{Ann}`, L1388–1394): `isTwoSidedIdealSubmodule_leftAnnihilator`,
    `isTwoSidedIdealSubmodule_annihilatorSubmodule`, `isTwoSidedIdealSubmodule_annihilator`.
  - Lemma 3.12 (`\label{decomposable}`, L1408–1420):
    `exists_isNontrivialHalfDerivation_of_decomposable`.
  - Lemma 3.13 (`\label{1/2-solvable1}`, L1423–1439):
    `exists_isNontrivialHalfDerivation_of_annihilator_ne_bot`,
    `exists_isNontrivialHalfDerivation_of_square_nontrivial`.
  - Theorem 3.14 (`\label{Annnot0}`, L1442–1463) & Corollary 3.15 (L1466–1471):
    `exists_nontrivial_transposedNovikovPoisson_of_annihilator_ne_bot`,
    `exists_nontrivial_transposedNovikovPoisson_of_isSolvable`.
  - Lemma 3.19 (`\label{spec}`, L1506–1525) & Theorem 3.20 (L1527–1560):
    `annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot`,
    `not_exists_mem_annihilator_square_notMem_leftAnnihilator_of_annihilator_eq_bot`,
    `exists_isNontrivialHalfDerivation_of_mem_annihilator_square`,
    `exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square`.

## Formalization Notes

1. **Lemma 3.13 (`arXiv:2602.12519v1`, L1423–1428)**: When `A ∘ A = 0` and `dim A = 1`, every
   linear endomorphism of `A` is a scalar multiple of the identity (`IsTrivialHalfDerivation`), so
   no nontrivial $\frac{1}{2}$-derivation exists (verified in `SolvableExamples.lean`), even though
   `Ann_A(A) = A ≠ 0` and `A ∘ A = 0 ≠ A`. Adding `2 ≤ finrank k A` repairs Lemma 3.13 across all
   cases (`exists_isNontrivialHalfDerivation_of_annihilator_ne_bot`), and when `A ∘ A ≠ 0` as well,
   `2 ≤ finrank k A` holds automatically (`exists_isNontrivialHalfDerivation_of_square_nontrivial`).
2. **Example 3.18 (`arXiv:2602.12519v1`, L1495–1501)**: For the 3-dimensional transitive Novikov
   algebra `e₂ ∘ e₂ = e₁`, `e₃ ∘ e₁ = e₁`, `e₃ ∘ e₂ = (1/2) e₂`, L1500 asserts that every
   transposed Novikov-Poisson structure is trivial. In fact, `e₂ · e₂ = c e₁` (all other basis
   products zero) defines a transposed Novikov-Poisson algebra for every `c : ℂ`, nontrivial for
   `c ≠ 0` (classified in `SolvableExamples.lean` alongside the genuine 3-dimensional solvable
   `Ann_A(A) = 0` rigid witness `e₃ ∘ e₁ = -e₁`, `e₃ ∘ e₂ = -e₂`).
3. **Lemma 3.19 & Theorem 3.20 (`arXiv:2602.12519v1`, L1506–1560)**: In *every* left Novikov
   algebra, `w ∈ Ann_A(A ∘ A)` implies `(w ∘ x) ∘ y ∈ Ann_A(A)` and `y ∘ (w ∘ x) = -((w ∘ x) ∘ y)`
   for all `x, y ∈ A`. Consequently, `Ann_A(A) = 0` forces `Ann_A(A ∘ A) ⊆ Ann_L(A)`
   (`annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot`), making the literal
   hypotheses `Ann_A(A) = 0` and `Ann_A(A ∘ A) \ Ann_L(A) ≠ ∅` mutually contradictory
   (`not_exists_mem_annihilator_square_notMem_leftAnnihilator_of_annihilator_eq_bot`). Dropping the
   contradictory `Ann_A(A) = 0` assumption in Lemma 3.19
   (`exists_isNontrivialHalfDerivation_of_mem_annihilator_square`) and requiring `∃ x, w ∘ x ∉
   Ann_A(A)` (`exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square`) preserves
   the paper's exact proofs `φ(x) = w ∘ x` and `x · y = (w ∘ x) ∘ y` verbatim, witnessed
   non-vacuously on a 4-dimensional solvable Novikov algebra in `SolvableExamples.lean`.
-/

public section

namespace Papers.arxiv_2602_12519

open LaurentPolynomial

/-! ### 1. Scalar $\frac{1}{2}$-derivations and multiplication operators -/

section BasicHalfDerivations

variable {R A : Type*} [CommRing R]

/-- Every scalar multiple `α • id` of the identity map on a nonassociative `R`-algebra is a
$\frac{1}{2}$-derivation. -/
theorem isHalfDerivation_smul_id [NonUnitalNonAssocRing A] [Module R A]
    [IsScalarTower R A A] [SMulCommClass R A A] (α : R) :
    IsHalfDerivation (α • (LinearMap.id : A →ₗ[R] A)) := by
  rw [isHalfDerivation_iff]
  intro x y
  simp [two_nsmul, smul_mul_assoc, mul_smul_comm]

/-- Every scalar multiple `α • id` of the identity map is a trivial $\frac{1}{2}$-derivation. -/
theorem isTrivialHalfDerivation_smul_id [NonUnitalNonAssocRing A] [Module R A] (α : R) :
    IsTrivialHalfDerivation (α • (LinearMap.id : A →ₗ[R] A)) :=
  isTrivialHalfDerivation_iff.mpr ⟨α, rfl⟩

/-- Left multiplication `dot z` by any element `z` in a transposed Novikov-Poisson algebra is a
$\frac{1}{2}$-derivation of the underlying Novikov algebra. -/
theorem IsTransposedNovikovPoisson.isHalfDerivation_leftMul
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] {dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul R A)) (z : A) :
    IsHalfDerivation (dot z) := by
  rw [isHalfDerivation_iff]
  intro x y
  simpa using h.two_nsmul_dot_circ x y z

/-- Right multiplication `dot.flip z` by any element `z` in a transposed Novikov-Poisson algebra is
a $\frac{1}{2}$-derivation of the underlying Novikov algebra. -/
theorem IsTransposedNovikovPoisson.isHalfDerivation_rightMul
    [LeftNovikovRing A] [LeftNovikovAlgebra R A] {dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul R A)) (z : A) :
    IsHalfDerivation (dot.flip z) := by
  have hflip : dot.flip z = dot z := by
    ext w
    exact h.commAssoc.comm w z
  rw [hflip]
  exact h.isHalfDerivation_leftMul z

end BasicHalfDerivations

/-! ### 2. Laurent polynomial Novikov algebra `R[T;T⁻¹]` -/

section LaurentExample

variable {R : Type*} [CommRing R]

/-- Multiplication on `R[T;T⁻¹]` (`T i * T j = T (i + j)`) is a left Novikov `R`-bilinear
operation. -/
theorem laurent_mul_isLeftNovikovBilin :
    IsLeftNovikovBilin (LinearMap.mul R R[T;T⁻¹]) :=
  isCommAssocBilin_mul.isLeftNovikovBilin

private lemma laurent_eq_sum_T (a : R[T;T⁻¹]) :
    a = ∑ k ∈ a.coeff.support, a.coeff k • (T k : R[T;T⁻¹]) := by
  have h1 : a.coeff = ∑ k ∈ a.coeff.support, Finsupp.single k (a.coeff k) :=
    (Finsupp.sum_single a.coeff).symm
  apply AddMonoidAlgebra.coeff_injective
  rw [AddMonoidAlgebra.coeff_sum]
  calc
    a.coeff = ∑ k ∈ a.coeff.support, Finsupp.single k (a.coeff k) := h1
    _ = ∑ k ∈ a.coeff.support, (a.coeff k • (T k : R[T;T⁻¹])).coeff := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [LaurentPolynomial.smul_eq_C_mul, ← LaurentPolynomial.single_eq_C_mul_T,
        AddMonoidAlgebra.coeff_single]

private lemma laurent_T_mul_eq_sum (a : R[T;T⁻¹]) (i : ℤ) :
    T i * a = ∑ k ∈ a.coeff.support, a.coeff k • (T (i + k) : R[T;T⁻¹]) := by
  conv_lhs => rw [laurent_eq_sum_T a]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [mul_smul_comm, ← LaurentPolynomial.T_add]

/-- On the Laurent polynomial Novikov algebra `R[T;T⁻¹]`, an `R`-linear map `φ` is a
$\frac{1}{2}$-derivation if and only if `φ(f) = f * φ(1)` for all `f` (equivalently
`φ = LinearMap.mulRight R (φ 1)`). -/
theorem laurent_isHalfDerivation_iff (φ : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]) :
    IsHalfDerivation φ ↔ ∀ f : R[T;T⁻¹], φ f = f * φ 1 := by
  constructor
  · intro hφ f
    have h1 := (isHalfDerivation_iff.mp hφ) f 1
    rw [mul_one, mul_one, two_nsmul] at h1
    exact add_left_cancel h1
  · intro hmul
    rw [isHalfDerivation_iff]
    intro f g
    rw [hmul (f * g), hmul f, hmul g, two_nsmul]
    ring

/-- Basis-expansion characterization of $\frac{1}{2}$-derivations on `R[T;T⁻¹]`: `φ` is a
$\frac{1}{2}$-derivation if and only if there exists `a : R[T;T⁻¹]` such that
`φ (T i) = ∑ k ∈ a.coeff.support, a.coeff k • T (i + k)` for every `i : ℤ`. -/
theorem laurent_isHalfDerivation_iff_exists_sum
    (φ : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]) :
    IsHalfDerivation φ ↔
      ∃ a : R[T;T⁻¹], ∀ i : ℤ,
        φ (T i) = ∑ k ∈ a.coeff.support, a.coeff k • (T (i + k) : R[T;T⁻¹]) := by
  rw [laurent_isHalfDerivation_iff]
  constructor
  · intro hmul
    refine ⟨φ 1, fun i ↦ ?_⟩
    rw [hmul (T i), laurent_T_mul_eq_sum]
  · rintro ⟨a, ha⟩
    have hT : ∀ i : ℤ, φ (T i) = T i * a := fun i ↦ by
      rw [ha i, ← laurent_T_mul_eq_sum]
    have h1 : φ 1 = a := by
      have := hT 0
      simpa [LaurentPolynomial.T_zero] using this
    intro f
    rw [h1]
    refine LaurentPolynomial.induction_on' f (fun p q hp hq ↦ ?_) (fun n r ↦ ?_)
    · rw [map_add, hp, hq, add_mul]
    · rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, hT n, smul_mul_assoc]

/-- The weighted commutative associative product `f · g = a * f * g` on `R[T;T⁻¹]` associated to
`a : R[T;T⁻¹]`. -/
noncomputable def laurentWeightedDot (a : R[T;T⁻¹]) :
    R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  LinearMap.mk₂ R (fun f g ↦ a * f * g)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp)

theorem laurentWeightedDot_def (a : R[T;T⁻¹]) :
    laurentWeightedDot a = LinearMap.mk₂ R (fun f g ↦ a * f * g)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by ring) (fun _ _ _ ↦ by simp) := by rfl

@[simp]
theorem laurentWeightedDot_apply (a f g : R[T;T⁻¹]) :
    laurentWeightedDot a f g = a * f * g := by rfl

/-- Explicit basis expansion `T i · T j = ∑ k ∈ a.coeff.support, a.coeff k • T (k + i + j)` of
`laurentWeightedDot a`. -/
theorem laurentWeightedDot_T_eq_sum (a : R[T;T⁻¹]) (i j : ℤ) :
    laurentWeightedDot a (T i) (T j) =
      ∑ k ∈ a.coeff.support, a.coeff k • (T (k + i + j) : R[T;T⁻¹]) := by
  rw [laurentWeightedDot_apply, mul_assoc, ← LaurentPolynomial.T_add, mul_comm a,
    laurent_T_mul_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 2
  ring

/-- Every weighted product `laurentWeightedDot a` defines a transposed Novikov-Poisson structure on
the Laurent polynomial Novikov algebra `R[T;T⁻¹]`. -/
theorem isTransposedNovikovPoisson_laurentWeightedDot (a : R[T;T⁻¹]) :
    IsTransposedNovikovPoisson (laurentWeightedDot a) (LinearMap.mul R R[T;T⁻¹]) := by
  rw [isTransposedNovikovPoisson_iff]
  refine ⟨?_, laurent_mul_isLeftNovikovBilin, ?_, ?_⟩
  · rw [isCommAssocBilin_iff]
    exact ⟨fun f g h ↦ by simp only [laurentWeightedDot_apply]; ring,
      fun f g ↦ by simp only [laurentWeightedDot_apply]; ring⟩
  · intro f g h
    simp only [LinearMap.mul_apply', laurentWeightedDot_apply]
    ring
  · intro f g h
    simp only [LinearMap.mul_apply', laurentWeightedDot_apply, two_nsmul]
    ring

/-- Classification of transposed Novikov-Poisson structures on `R[T;T⁻¹]`: `dot` forms a
transposed Novikov-Poisson algebra with the Laurent polynomial multiplication if and only if
`dot = laurentWeightedDot a` for some `a : R[T;T⁻¹]` (namely `a = dot 1 1`). -/
theorem isTransposedNovikovPoisson_laurent_iff
    (dot : R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹]) :
    IsTransposedNovikovPoisson dot (LinearMap.mul R R[T;T⁻¹]) ↔
      ∃ a : R[T;T⁻¹], dot = laurentWeightedDot a := by
  constructor
  · intro h
    refine ⟨dot 1 1, ?_⟩
    refine LinearMap.ext fun f ↦ LinearMap.ext fun g ↦ ?_
    have hL : ∀ x y : R[T;T⁻¹], dot x y = y * dot x 1 := fun x y ↦ by
      have hx : IsHalfDerivation (dot x) := by
        rw [isHalfDerivation_iff]
        intro u v
        simpa using h.two_nsmul_dot_circ u v x
      exact (laurent_isHalfDerivation_iff (dot x)).mp hx y
    rw [laurentWeightedDot_apply, hL f g, h.commAssoc.comm f 1, hL 1 f]
    ring
  · rintro ⟨a, rfl⟩
    exact isTransposedNovikovPoisson_laurentWeightedDot a

end LaurentExample

/-! ### 3. Triviality when only scalar $\frac{1}{2}$-derivations exist -/

section OnlyTrivialHalfDerivations

variable {k A : Type*} [Field k] [LeftNovikovRing A] [LeftNovikovAlgebra k A]

/-- If a left Novikov `k`-algebra `A` of dimension at least `2` admits only trivial (scalar)
$\frac{1}{2}$-derivations, then every transposed Novikov-Poisson structure on `A` has `dot = 0`. -/
theorem eq_zero_of_only_trivial_halfDerivations
    (hdim : (2 : Cardinal) ≤ Module.rank k A)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    dot = 0 := by
  ext x z
  rw [LinearMap.zero_apply, LinearMap.zero_apply]
  by_cases hx : x = 0
  · simp [hx]
  · obtain ⟨κx, hκx⟩ :=
      isTrivialHalfDerivation_iff.mp (htriv (dot x) (h.isHalfDerivation_leftMul x))
    have hspan_ne : Submodule.span k ({x} : Set A) ≠ ⊤ := by
      intro htop
      have hle : Module.rank k A ≤ 1 := by
        calc
          Module.rank k A = Module.rank k (⊤ : Submodule k A) := (rank_top k A).symm
          _ = Module.rank k (Submodule.span k ({x} : Set A)) := by rw [htop]
          _ ≤ Cardinal.mk ({x} : Set A) := rank_span_le _
          _ = 1 := by simp
      have h21 : (2 : Cardinal) ≤ 1 := le_trans hdim hle
      norm_num at h21
    have hex : ∃ y : A, y ∉ Submodule.span k ({x} : Set A) := by
      by_contra hall
      push Not at hall
      exact hspan_ne (eq_top_iff.mpr fun y _ ↦ hall y)
    obtain ⟨y, hy⟩ := hex
    obtain ⟨κy, hκy⟩ :=
      isTrivialHalfDerivation_iff.mp (htriv (dot y) (h.isHalfDerivation_leftMul y))
    have hxy : κx • y = κy • x := by
      have h1 : dot x y = κx • y := by simpa using LinearMap.congr_fun hκx y
      have h2 : dot y x = κy • x := by simpa using LinearMap.congr_fun hκy x
      rw [← h1, h.commAssoc.comm x y, h2]
    have hκx0 : κx = 0 := by
      by_contra hne
      have hy_mem : y ∈ Submodule.span k ({x} : Set A) := by
        rw [Submodule.mem_span_singleton]
        refine ⟨κx⁻¹ * κy, ?_⟩
        rw [mul_smul, ← hxy, inv_smul_smul₀ hne]
      exact hy hy_mem
    have hxz : dot x z = κx • z := by simpa using LinearMap.congr_fun hκx z
    rw [hxz, hκx0, zero_smul]

/-- Every transposed Novikov-Poisson structure on a left Novikov `k`-algebra of dimension at least
`2` admitting only scalar $\frac{1}{2}$-derivations is trivial. -/
theorem isTrivialTransposedNovikovPoisson_of_only_trivial_halfDerivations
    (hdim : (2 : Cardinal) ≤ Module.rank k A)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k A) :=
  isTrivialTransposedNovikovPoisson_iff.mpr
    (Or.inl (eq_zero_of_only_trivial_halfDerivations hdim htriv h))

/-- Finite-dimensional `finrank` form: if `2 ≤ Module.finrank k A` and every
$\frac{1}{2}$-derivation of `A` is scalar, then every transposed Novikov-Poisson structure on `A`
satisfies `dot = 0`. -/
theorem eq_zero_of_only_trivial_halfDerivations_of_finrank [FiniteDimensional k A]
    (hdim : 2 ≤ Module.finrank k A)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    dot = 0 := by
  apply eq_zero_of_only_trivial_halfDerivations _ htriv h
  rw [← Module.finrank_eq_rank]
  exact_mod_cast hdim

/-- Finite-dimensional `finrank` triviality corollary for transposed Novikov-Poisson structures. -/
theorem isTrivialTransposedNovikovPoisson_of_only_trivial_halfDerivations_of_finrank
    [FiniteDimensional k A] (hdim : 2 ≤ Module.finrank k A)
    (htriv : ∀ φ : A →ₗ[k] A, IsHalfDerivation φ → IsTrivialHalfDerivation φ)
    {dot : A →ₗ[k] A →ₗ[k] A} (h : IsTransposedNovikovPoisson dot (LinearMap.mul k A)) :
    IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k A) :=
  isTrivialTransposedNovikovPoisson_iff.mpr
    (Or.inl (eq_zero_of_only_trivial_halfDerivations_of_finrank hdim htriv h))

end OnlyTrivialHalfDerivations

/-! ### 4. Higher $\frac{1}{2}$-derivation identities and Hom-Novikov algebras -/

section HalfDerivationIdentities

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

private lemma four_smul_apply_mul_mul {φ : A →ₗ[R] A} (hφ : IsHalfDerivation φ) (x y z : A) :
    (4 : R) • φ ((x * y) * z) =
      (φ x * y) * z + (x * φ y) * z + (2 : R) • ((x * y) * φ z) := by
  have h1 := (isHalfDerivation_iff_two_smul.mp hφ) (x * y) z
  have h2 := (isHalfDerivation_iff_two_smul.mp hφ) x y
  calc
    (4 : R) • φ ((x * y) * z) = (2 : R) • ((2 : R) • φ ((x * y) * z)) := by
      rw [smul_smul]; norm_num
    _ = (2 : R) • (φ (x * y) * z + (x * y) * φ z) := by rw [h1]
    _ = ((2 : R) • φ (x * y)) * z + (2 : R) • ((x * y) * φ z) := by
      rw [smul_add, smul_mul_assoc]
    _ = (φ x * y + x * φ y) * z + (2 : R) • ((x * y) * φ z) := by rw [h2]
    _ = (φ x * y) * z + (x * φ y) * z + (2 : R) • ((x * y) * φ z) := by rw [add_mul]

private lemma four_smul_apply_mul_mul_right {φ : A →ₗ[R] A} (hφ : IsHalfDerivation φ)
    (x y z : A) :
    (4 : R) • φ (x * (y * z)) =
      (2 : R) • (φ x * (y * z)) + x * (φ y * z) + x * (y * φ z) := by
  have h1 := (isHalfDerivation_iff_two_smul.mp hφ) x (y * z)
  have h2 := (isHalfDerivation_iff_two_smul.mp hφ) y z
  calc
    (4 : R) • φ (x * (y * z)) = (2 : R) • ((2 : R) • φ (x * (y * z))) := by
      rw [smul_smul]; norm_num
    _ = (2 : R) • (φ x * (y * z) + x * φ (y * z)) := by rw [h1]
    _ = (2 : R) • (φ x * (y * z)) + x * ((2 : R) • φ (y * z)) := by
      rw [smul_add, mul_smul_comm]
    _ = (2 : R) • (φ x * (y * z)) + x * (φ y * z + y * φ z) := by rw [h2]
    _ = (2 : R) • (φ x * (y * z)) + x * (φ y * z) + x * (y * φ z) := by
      rw [mul_add, add_assoc]

/-- First cubic identity for a $\frac{1}{2}$-derivation `φ` of a left Novikov algebra:
`(x * y) * φ z = (x * φ y) * z`. -/
theorem IsHalfDerivation.mul_apply_eq {φ : A →ₗ[R] A} (hφ : IsHalfDerivation φ) (x y z : A) :
    (x * y) * φ z = (x * φ y) * z := by
  have hA := four_smul_apply_mul_mul hφ x y z
  have hB := four_smul_apply_mul_mul hφ x z y
  rw [LeftNovikovRing.mul_right_comm x z y] at hB
  have hEq : (φ x * y) * z + (x * φ y) * z + (2 : R) • ((x * y) * φ z) =
      (φ x * z) * y + (x * φ z) * y + (2 : R) • ((x * z) * φ y) := hA.symm.trans hB
  rw [LeftNovikovRing.mul_right_comm (φ x) z y,
    LeftNovikovRing.mul_right_comm x (φ z) y,
    LeftNovikovRing.mul_right_comm x z (φ y)] at hEq
  have hzero : (x * y) * φ z - (x * φ y) * z = 0 := by
    have hsub := sub_eq_zero.mpr hEq
    calc
      (x * y) * φ z - (x * φ y) * z
          = ((φ x * y) * z + (x * φ y) * z + (2 : R) • ((x * y) * φ z)) -
              ((φ x * y) * z + (x * y) * φ z + (2 : R) • ((x * φ y) * z)) := by
            simp only [two_smul]
            abel
      _ = 0 := hsub
  exact sub_eq_zero.mp hzero

/-- Second cubic identity for a $\frac{1}{2}$-derivation `φ` of a left Novikov algebra:
`(x * y) * φ z - (y * x) * φ z = φ x * (y * z) - φ y * (x * z)`. -/
theorem IsHalfDerivation.commutator_mul_apply {φ : A →ₗ[R] A} (hφ : IsHalfDerivation φ)
    (x y z : A) :
    (x * y) * φ z - (y * x) * φ z = φ x * (y * z) - φ y * (x * z) := by
  have h1 := four_smul_apply_mul_mul hφ x y z
  have h2 := four_smul_apply_mul_mul hφ y x z
  have h3 := four_smul_apply_mul_mul_right hφ x y z
  have h4 := four_smul_apply_mul_mul_right hφ y x z
  have hzero : φ ((x * y) * z - (y * x) * z - x * (y * z) + y * (x * z)) = 0 := by
    have hs := LeftPreLieRing.assoc_symm x y z
    simp only [associator_apply] at hs
    have harg : (x * y) * z - (y * x) * z - x * (y * z) + y * (x * z) = 0 := by
      rw [← sub_eq_zero] at hs
      calc
        (x * y) * z - (y * x) * z - x * (y * z) + y * (x * z)
            = (x * y) * z - x * (y * z) - ((y * x) * z - y * (x * z)) := by abel
        _ = 0 := hs
    rw [harg, map_zero]
  have hcomb : (4 : R) • φ ((x * y) * z) - (4 : R) • φ ((y * x) * z) -
      (4 : R) • φ (x * (y * z)) + (4 : R) • φ (y * (x * z)) = 0 := by
    rw [← smul_sub, ← smul_sub, ← smul_add, ← map_sub, ← map_sub, ← map_add, hzero, smul_zero]
  rw [h1, h2, h3, h4] at hcomb
  have ha1 : (x * y) * φ z - x * (y * φ z) = (y * x) * φ z - y * (x * φ z) := by
    simpa [associator_apply] using LeftPreLieRing.assoc_symm x y (φ z)
  have ha2 : (φ x * y) * z - φ x * (y * z) = (y * φ x) * z - y * (φ x * z) := by
    simpa [associator_apply] using LeftPreLieRing.assoc_symm (φ x) y z
  have ha3 : (x * φ y) * z - x * (φ y * z) = (φ y * x) * z - φ y * (x * z) := by
    simpa [associator_apply] using LeftPreLieRing.assoc_symm x (φ y) z
  have hcancel :
      ((x * y) * φ z - (y * x) * φ z) - (φ x * (y * z) - φ y * (x * z)) = 0 := by
    have hdiff :
        ((φ x * y) * z + (x * φ y) * z + (2 : R) • ((x * y) * φ z)) -
        ((φ y * x) * z + (y * φ x) * z + (2 : R) • ((y * x) * φ z)) -
        ((2 : R) • (φ x * (y * z)) + x * (φ y * z) + x * (y * φ z)) +
        ((2 : R) • (φ y * (x * z)) + y * (φ x * z) + y * (x * φ z)) =
        ((x * y) * φ z - x * (y * φ z) - ((y * x) * φ z - y * (x * φ z))) +
        ((φ x * y) * z - φ x * (y * z) - ((y * φ x) * z - y * (φ x * z))) +
        ((x * φ y) * z - x * (φ y * z) - ((φ y * x) * z - φ y * (x * z))) +
        (((x * y) * φ z - (y * x) * φ z) - (φ x * (y * z) - φ y * (x * z))) := by
      simp only [two_smul]
      abel
    rw [hdiff, sub_eq_zero.mpr ha1, sub_eq_zero.mpr ha2, sub_eq_zero.mpr ha3] at hcomb
    simpa using hcomb
  exact sub_eq_zero.mp hcancel

/-- If `(A, dot, *)` is a transposed Novikov-Poisson algebra and left multiplication `dot p` is an
algebra endomorphism of `(A, *)`, then `(A, *, dot p)` is a Hom-Novikov algebra. -/
theorem IsTransposedNovikovPoisson.isHomNovikov_leftMul {dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot (LinearMap.mul R A)) (p : A)
    (hhom : ∀ x y : A, dot p (x * y) = dot p x * dot p y) :
    IsHomNovikov (dot p) := by
  have hφ : IsHalfDerivation (dot p) := h.isHalfDerivation_leftMul p
  rw [isHomNovikov_iff]
  refine ⟨hhom, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · have hcomm := hφ.commutator_mul_apply x y z
    rw [← sub_eq_zero] at hcomm ⊢
    calc
      (x * y) * dot p z - dot p x * (y * z) - ((y * x) * dot p z - dot p y * (x * z))
          = (x * y) * dot p z - (y * x) * dot p z - (dot p x * (y * z) - dot p y * (x * z)) := by
            abel
      _ = 0 := hcomm
  · rw [hφ.mul_apply_eq x y z, LeftNovikovRing.mul_right_comm x (dot p y) z]

end HalfDerivationIdentities

/-! ### 5. Right nilpotency, nilpotency of `A²`, and solvability (Shestakov–Zhang equivalence) -/

section SolvableEquivalence

variable (R A : Type*) [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- The square `A²` of a left Novikov `R`-algebra `A` as a `NonUnitalSubalgebra R A`. -/
def squareSubalgebra : NonUnitalSubalgebra R A :=
  (NonAssocAlgebra.squareSubmodule R A).toNonUnitalSubalgebra fun x y _ _ ↦
    NonAssocAlgebra.mul_mem_squareSubmodule x y

theorem squareSubalgebra_def :
    squareSubalgebra R A =
      (NonAssocAlgebra.squareSubmodule R A).toNonUnitalSubalgebra fun x y _ _ ↦
        NonAssocAlgebra.mul_mem_squareSubmodule x y := by rfl

@[simp]
theorem mem_squareSubalgebra_iff {x : A} :
    x ∈ squareSubalgebra R A ↔ x ∈ NonAssocAlgebra.squareSubmodule R A := Iff.rfl

@[simp]
theorem squareSubalgebra_toSubmodule :
    (squareSubalgebra R A).toSubmodule = NonAssocAlgebra.squareSubmodule R A := by rfl

variable {R A}

private lemma assoc_left_expand (u x y : A) :
    u * (x * y) = (u * x) * y - (x * u) * y + x * (u * y) := by
  have h := LeftPreLieRing.assoc_symm u x y
  simp only [associator_apply] at h
  have h' : (u * x) * y - u * (x * y) - ((x * u) * y - x * (u * y)) = 0 := sub_eq_zero.mpr h
  rw [← sub_eq_zero]
  calc
    u * (x * y) - ((u * x) * y - (x * u) * y + x * (u * y))
        = -((u * x) * y - u * (x * y) - ((x * u) * y - x * (u * y))) := by abel
    _ = 0 := by rw [h', neg_zero]

private lemma rightPower_antitone_succ (m : ℕ) :
    NonAssocAlgebra.rightPower R A (m + 1) ≤ NonAssocAlgebra.rightPower R A m := by
  induction m with
  | zero => exact le_top
  | succ m ih =>
    cases m with
    | zero =>
      rw [NonAssocAlgebra.rightPower_one]
      exact le_top
    | succ m =>
      rw [NonAssocAlgebra.rightPower_succ R A (by omega),
        NonAssocAlgebra.rightPower_succ R A (by omega)]
      exact NonAssocAlgebra.mulSubmodule_mono ih le_rfl

private lemma isTwoSidedIdealSubmodule_rightPower (m : ℕ) (hm : 1 ≤ m) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.rightPower R A m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  induction k with
  | zero =>
    rw [Nat.zero_add, NonAssocAlgebra.rightPower_one]
    exact NonAssocAlgebra.isTwoSidedIdealSubmodule_top R
  | succ k ih =>
    have hsucc : NonAssocAlgebra.rightPower R A (k + 1 + 1) =
        NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A (k + 1)) ⊤ :=
      NonAssocAlgebra.rightPower_succ R A (by omega)
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
      NonAssocAlgebra.isRightIdealSubmodule_iff]
    refine ⟨?_, ?_⟩
    · intro u z hz
      rw [hsucc] at hz ⊢
      rw [NonAssocAlgebra.mulSubmodule_def] at hz
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, _, rfl⟩
        rw [assoc_left_expand u x y]
        exact Submodule.add_mem _
          (Submodule.sub_mem _
            (NonAssocAlgebra.mul_mem_mulSubmodule (ih.1 u x hx) Submodule.mem_top)
            (NonAssocAlgebra.mul_mem_mulSubmodule (ih.2 x hx u) Submodule.mem_top))
          (NonAssocAlgebra.mul_mem_mulSubmodule hx Submodule.mem_top)
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    · intro z hz a
      have hmem : z * a ∈ NonAssocAlgebra.rightPower R A (k + 1 + 1 + 1) := by
        rw [NonAssocAlgebra.rightPower_succ R A (by omega)]
        exact NonAssocAlgebra.mul_mem_mulSubmodule hz Submodule.mem_top
      exact rightPower_antitone_succ (k + 1 + 1) hmem

private lemma mulSubmodule_rightPower_le (i m : ℕ) (hi : 1 ≤ i) (hm : 1 ≤ m) :
    NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A i)
      (NonAssocAlgebra.rightPower R A m) ≤
      NonAssocAlgebra.rightPower R A (i + m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  clear hi
  induction k with
  | zero =>
    rw [Nat.zero_add, NonAssocAlgebra.rightPower_one, Nat.add_sub_cancel_left]
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x _ y hy
    exact (isTwoSidedIdealSubmodule_rightPower m hm).1 x y hy
  | succ k ih =>
    rw [NonAssocAlgebra.rightPower_succ R A (by omega), NonAssocAlgebra.mulSubmodule_le_iff]
    intro z hz w hw
    rw [NonAssocAlgebra.mulSubmodule_def] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨x, hx, y, _, rfl⟩
      rw [LeftNovikovRing.mul_right_comm x y w]
      have hxw : x * w ∈ NonAssocAlgebra.rightPower R A (k + 1 + m - 1) :=
        ih (NonAssocAlgebra.mul_mem_mulSubmodule hx hw)
      have hstep : (x * w) * y ∈ NonAssocAlgebra.rightPower R A (k + 1 + m - 1 + 1) := by
        rw [NonAssocAlgebra.rightPower_succ R A (by omega)]
        exact NonAssocAlgebra.mul_mem_mulSubmodule hxw Submodule.mem_top
      have heq : k + 1 + m - 1 + 1 = k + 1 + 1 + m - 1 := by omega
      rwa [heq] at hstep
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private def squareVal : squareSubalgebra R A →ₗ[R] A where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
private lemma squareVal_apply (x : squareSubalgebra R A) : squareVal x = x.1 := rfl

private lemma map_mulSubmodule_squareSubalgebra_val (I J : Submodule R (squareSubalgebra R A)) :
    (NonAssocAlgebra.mulSubmodule R I J).map (squareVal (R := R) (A := A)) =
      NonAssocAlgebra.mulSubmodule R
        (I.map (squareVal (R := R) (A := A)))
        (J.map (squareVal (R := R) (A := A))) := by
  rw [NonAssocAlgebra.mulSubmodule_def, NonAssocAlgebra.mulSubmodule_def, Submodule.map_span]
  congr 1; ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map, squareVal_apply]
  constructor
  · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, h⟩
    exact h ▸ ⟨(x : A), ⟨x, hx, rfl⟩, (y : A), ⟨y, hy, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, hx'⟩, _, ⟨y, hy, hy'⟩, rfl⟩
    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, by rw [NonUnitalSubalgebra.coe_mul, hx', hy']⟩

private lemma map_top_squareSubalgebra_val :
    (⊤ : Submodule R (squareSubalgebra R A)).map (squareVal (R := R) (A := A)) =
      NonAssocAlgebra.squareSubmodule R A := by
  ext a
  simp only [Submodule.mem_map, Submodule.mem_top, true_and, squareVal_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩

private lemma lowerPower_squareSubalgebra_map_le :
    ∀ k : ℕ, 1 ≤ k →
      (NonAssocAlgebra.lowerPower R (squareSubalgebra R A) k).map (squareVal (R := R) (A := A)) ≤
        NonAssocAlgebra.rightPower R A (k + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1
      rw [NonAssocAlgebra.lowerPower_one, map_top_squareSubalgebra_val,
        NonAssocAlgebra.rightPower_succ R A (by omega),
        NonAssocAlgebra.rightPower_one, NonAssocAlgebra.squareSubmodule_def]
    · have hk2 : 2 ≤ k := by omega
      rw [NonAssocAlgebra.lowerPower_eq_iSup R (squareSubalgebra R A) hk2, Submodule.map_iSup]
      refine iSup_le fun i ↦ ?_
      rw [Submodule.map_iSup]
      refine iSup_le fun hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [map_mulSubmodule_squareSubalgebra_val]
      have hle := NonAssocAlgebra.mulSubmodule_mono (ih i hi.2 hi.1)
        (ih (k - i) (by omega) (by omega))
      have hprod := mulSubmodule_rightPower_le (R := R) (A := A) (i + 1) (k - i + 1)
        (by omega) (by omega)
      have heq : i + 1 + (k - i + 1) - 1 = k + 1 := by omega
      rw [heq] at hprod
      exact le_trans hle hprod

private lemma derivedSeries_le_lowerPower {B : Type*} [NonUnitalNonAssocRing B] [Module R B]
    (m : ℕ) :
    NonAssocAlgebra.derivedSeries R B m ≤ NonAssocAlgebra.lowerPower R B (2 ^ m) := by
  induction m with
  | zero =>
    rw [pow_zero, NonAssocAlgebra.derivedSeries_zero, NonAssocAlgebra.lowerPower_one]
  | succ m ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y hy
    have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    rw [hpow]
    exact NonAssocAlgebra.mul_mem_lowerPower Nat.one_le_two_pow Nat.one_le_two_pow
      (ih hx) (ih hy)

private lemma derivedSeries_squareSubalgebra_map (m : ℕ) :
    (NonAssocAlgebra.derivedSeries R (squareSubalgebra R A) m).map (squareVal (R := R) (A := A)) =
      NonAssocAlgebra.derivedSeries R A (m + 1) := by
  induction m with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero, map_top_squareSubalgebra_val,
      NonAssocAlgebra.derivedSeries_one]
  | succ m ih =>
    rw [NonAssocAlgebra.derivedSeries_succ, map_mulSubmodule_squareSubalgebra_val, ih,
      ← NonAssocAlgebra.derivedSeries_succ]

private lemma isTwoSidedIdealSubmodule_derivedSeries (d : ℕ) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.derivedSeries R A d) := by
  induction d with
  | zero =>
    rw [NonAssocAlgebra.derivedSeries_zero]
    exact NonAssocAlgebra.isTwoSidedIdealSubmodule_top R
  | succ d ih =>
    rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
      NonAssocAlgebra.isRightIdealSubmodule_iff]
    refine ⟨?_, ?_⟩
    · intro u z hz
      rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_def] at hz
      rw [NonAssocAlgebra.derivedSeries_succ]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [assoc_left_expand u x y]
        exact Submodule.add_mem _
          (Submodule.sub_mem _
            (NonAssocAlgebra.mul_mem_mulSubmodule (ih.1 u x hx) hy)
            (NonAssocAlgebra.mul_mem_mulSubmodule (ih.2 x hx u) hy))
          (NonAssocAlgebra.mul_mem_mulSubmodule hx (ih.1 u y hy))
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
    · intro z hz u
      rw [NonAssocAlgebra.derivedSeries_succ, NonAssocAlgebra.mulSubmodule_def] at hz
      rw [NonAssocAlgebra.derivedSeries_succ]
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
      · rintro _ ⟨x, hx, y, hy, rfl⟩
        rw [LeftNovikovRing.mul_right_comm x y u]
        exact NonAssocAlgebra.mul_mem_mulSubmodule (ih.2 x hx u) hy
      · rw [zero_mul]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private def iterRight (S : Submodule R A) : ℕ → Submodule R A
  | 0 => S
  | n + 1 => NonAssocAlgebra.mulSubmodule R (iterRight S n) ⊤

private lemma iterRight_mono {S T : Submodule R A} (hST : S ≤ T) (n : ℕ) :
    iterRight S n ≤ iterRight T n := by
  induction n with
  | zero => exact hST
  | succ n ih => exact NonAssocAlgebra.mulSubmodule_mono ih le_rfl

private lemma iterRight_add (S : Submodule R A) (n₁ n₂ : ℕ) :
    iterRight S (n₁ + n₂) = iterRight (iterRight S n₁) n₂ := by
  induction n₂ with
  | zero => rfl
  | succ n₂ ih =>
    change NonAssocAlgebra.mulSubmodule R (iterRight S (n₁ + n₂)) ⊤ =
      NonAssocAlgebra.mulSubmodule R (iterRight (iterRight S n₁) n₂) ⊤
    rw [ih]

private lemma iterRight_rightPower (m n : ℕ) (hm : 1 ≤ m) :
    iterRight (NonAssocAlgebra.rightPower R A m) n =
      NonAssocAlgebra.rightPower R A (m + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change NonAssocAlgebra.mulSubmodule R
      (iterRight (NonAssocAlgebra.rightPower R A m) n) ⊤ = _
    rw [ih, ← Nat.add_assoc, NonAssocAlgebra.rightPower_succ R A (by omega)]

private lemma iterRight_le_of_isRightIdeal {J : Submodule R A}
    (hJ : NonAssocAlgebra.IsRightIdealSubmodule R J) (n : ℕ) :
    iterRight J n ≤ J := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change NonAssocAlgebra.mulSubmodule R (iterRight J n) ⊤ ≤ J
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y _
    exact hJ x (ih hx) y

private lemma iterRight_sup_le (P Q : Submodule R A) (n : ℕ) :
    iterRight (P ⊔ Q) n ≤ iterRight P n ⊔ iterRight Q n := by
  induction n with
  | zero => exact le_rfl
  | succ n ihn =>
    change NonAssocAlgebra.mulSubmodule R (iterRight (P ⊔ Q) n) ⊤ ≤
      NonAssocAlgebra.mulSubmodule R (iterRight P n) ⊤ ⊔
        NonAssocAlgebra.mulSubmodule R (iterRight Q n) ⊤
    refine le_trans (NonAssocAlgebra.mulSubmodule_mono ihn le_rfl) ?_
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro x hx y _
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    rw [add_mul]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (NonAssocAlgebra.mul_mem_mulSubmodule hu Submodule.mem_top))
      (Submodule.mem_sup_right (NonAssocAlgebra.mul_mem_mulSubmodule hv Submodule.mem_top))

private lemma iterRight_mulSubmodule_right_le {S T : Submodule R A} (n : ℕ) :
    iterRight (NonAssocAlgebra.mulSubmodule R S T) n ≤
      NonAssocAlgebra.mulSubmodule R (iterRight S n) T := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    change NonAssocAlgebra.mulSubmodule R (iterRight (NonAssocAlgebra.mulSubmodule R S T) n) ⊤ ≤
      NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.mulSubmodule R (iterRight S n) ⊤) T
    refine le_trans (NonAssocAlgebra.mulSubmodule_mono ih le_rfl) ?_
    rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro z hz c _
    rw [NonAssocAlgebra.mulSubmodule_def] at hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨w, hw, x, hx, rfl⟩
      rw [LeftNovikovRing.mul_right_comm w x c]
      exact NonAssocAlgebra.mul_mem_mulSubmodule
        (NonAssocAlgebra.mul_mem_mulSubmodule hw Submodule.mem_top) hx
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

private lemma novikov_four_step_identity (x z a b : A) :
    ((x * z) * a) * b =
      (x * (z * a)) * b + ((z * a) * b) * x - (z * b) * (x * a) := by
  have h1 := LeftPreLieRing.assoc_symm x z a
  simp only [associator_apply] at h1
  have h1b := congrArg (fun t : A ↦ t * b) h1
  simp only [sub_mul] at h1b
  rw [LeftNovikovRing.mul_right_comm z x a,
    LeftNovikovRing.mul_right_comm (z * a) x b,
    LeftNovikovRing.mul_right_comm z (x * a) b] at h1b
  have hsub := sub_eq_zero.mpr h1b
  rw [← sub_eq_zero]
  calc
    ((x * z) * a) * b - ((x * (z * a)) * b + ((z * a) * b) * x - (z * b) * (x * a))
        = ((x * z) * a) * b - (x * (z * a)) * b - (((z * a) * b) * x - (z * b) * (x * a)) := by
          abel
    _ = 0 := hsub

private lemma rightPower_le_of_derivedSeries_le :
    ∀ d : ℕ, ∀ J : Submodule R A,
      NonAssocAlgebra.IsTwoSidedIdealSubmodule R J →
      NonAssocAlgebra.derivedSeries R A d ≤ J →
      ∃ k ≥ 1, NonAssocAlgebra.rightPower R A k ≤ J := by
  intro d
  induction d with
  | zero =>
    intro J _ hJ
    refine ⟨1, le_rfl, ?_⟩
    rw [NonAssocAlgebra.rightPower_one]
    simpa [NonAssocAlgebra.derivedSeries_zero] using hJ
  | succ d ih =>
    intro J hJ hle
    let I : Submodule R A := NonAssocAlgebra.derivedSeries R A d ⊔ J
    have hI_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I := by
      have hd := isTwoSidedIdealSubmodule_derivedSeries (R := R) (A := A) d
      rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff,
        NonAssocAlgebra.isLeftIdealSubmodule_iff, NonAssocAlgebra.isRightIdealSubmodule_iff]
      refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
        rw [mul_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hd.1 a u hu))
          (Submodule.mem_sup_right (hJ.1 a v hv))
      · obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
        rw [add_mul]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hd.2 u hu a))
          (Submodule.mem_sup_right (hJ.2 v hv a))
    have hII : NonAssocAlgebra.mulSubmodule R I I ≤ J := by
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro x hx y hy
      obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Submodule.mem_sup.mp hy
      rw [add_mul, mul_add, mul_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ (hJ.1 u₁ v₂ hv₂))
        (Submodule.add_mem _ (hJ.2 v₁ hv₁ u₂) (hJ.2 v₁ hv₁ v₂))
      exact hle (NonAssocAlgebra.mul_mem_mulSubmodule hu₁ hu₂)
    obtain ⟨k, hk1, hkI⟩ := ih I hI_ideal le_sup_left
    have hleft : ∀ m : ℕ, 1 ≤ m → m ≤ k →
        iterRight (NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A m) I) (k - m) ≤
          J := fun m hm hmk ↦ by
      calc
        iterRight (NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A m) I) (k - m)
            ≤ NonAssocAlgebra.mulSubmodule R
                (iterRight (NonAssocAlgebra.rightPower R A m) (k - m)) I :=
              iterRight_mulSubmodule_right_le (k - m)
        _ = NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A k) I := by
              rw [iterRight_rightPower m (k - m) hm, Nat.add_sub_of_le hmk]
        _ ≤ NonAssocAlgebra.mulSubmodule R I I :=
              NonAssocAlgebra.mulSubmodule_mono hkI le_rfl
        _ ≤ J := hII
    have hright : ∀ r : ℕ, r ≤ k - 1 →
        iterRight (NonAssocAlgebra.mulSubmodule R I (NonAssocAlgebra.rightPower R A (k - r)))
          (2 * r) ≤ J := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Nat.sub_zero, iterRight]
        exact le_trans (NonAssocAlgebra.mulSubmodule_mono le_rfl hkI) hII
      | succ r ihr =>
        intro hr
        have hm1 : 1 ≤ k - (r + 1) := by omega
        have hm2 : k - (r + 1) + 1 = k - r := by omega
        have hstep2 :
            iterRight (NonAssocAlgebra.mulSubmodule R I
              (NonAssocAlgebra.rightPower R A (k - (r + 1)))) 2 ≤
              NonAssocAlgebra.mulSubmodule R I (NonAssocAlgebra.rightPower R A (k - r)) ⊔
                NonAssocAlgebra.mulSubmodule R
                  (NonAssocAlgebra.rightPower R A (k - r)) I ⊔ J := by
          change NonAssocAlgebra.mulSubmodule R
            (NonAssocAlgebra.mulSubmodule R
              (NonAssocAlgebra.mulSubmodule R I
                (NonAssocAlgebra.rightPower R A (k - (r + 1)))) ⊤) ⊤ ≤ _
          rw [NonAssocAlgebra.mulSubmodule_le_iff]
          intro p hp b _
          rw [NonAssocAlgebra.mulSubmodule_def] at hp
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
          · rintro _ ⟨q, hq, a, _, rfl⟩
            rw [NonAssocAlgebra.mulSubmodule_def] at hq
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
            · rintro _ ⟨x, hx, z, hz, rfl⟩
              rw [novikov_four_step_identity x z a b]
              have hza : z * a ∈ NonAssocAlgebra.rightPower R A (k - r) := by
                rw [← hm2, NonAssocAlgebra.rightPower_succ R A hm1]
                exact NonAssocAlgebra.mul_mem_mulSubmodule hz Submodule.mem_top
              have hterm1 : (x * (z * a)) * b ∈
                  NonAssocAlgebra.mulSubmodule R I (NonAssocAlgebra.rightPower R A (k - r)) := by
                rw [LeftNovikovRing.mul_right_comm x (z * a) b]
                exact NonAssocAlgebra.mul_mem_mulSubmodule (hI_ideal.2 x hx b) hza
              have hterm2 : ((z * a) * b) * x ∈
                  NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A (k - r)) I :=
                NonAssocAlgebra.mul_mem_mulSubmodule
                  ((isTwoSidedIdealSubmodule_rightPower (k - r) (by omega)).2 (z * a) hza b) hx
              have hterm3 : (z * b) * (x * a) ∈
                  NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A (k - r)) I := by
                have hzb : z * b ∈ NonAssocAlgebra.rightPower R A (k - r) := by
                  rw [← hm2, NonAssocAlgebra.rightPower_succ R A hm1]
                  exact NonAssocAlgebra.mul_mem_mulSubmodule hz Submodule.mem_top
                exact NonAssocAlgebra.mul_mem_mulSubmodule hzb (hI_ideal.2 x hx a)
              exact Submodule.sub_mem _
                (Submodule.add_mem _
                  (Submodule.mem_sup_left (Submodule.mem_sup_left hterm1))
                  (Submodule.mem_sup_left (Submodule.mem_sup_right hterm2)))
                (Submodule.mem_sup_left (Submodule.mem_sup_right hterm3))
            · rw [zero_mul, zero_mul]; exact Submodule.zero_mem _
            · intro u v _ _ hu hv
              rw [add_mul, add_mul]; exact Submodule.add_mem _ hu hv
            · intro c u _ hu
              rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ c hu
          · rw [zero_mul]; exact Submodule.zero_mem _
          · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
          · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu
        have h2r : 2 * (r + 1) = 2 + 2 * r := by ring
        rw [h2r, iterRight_add]
        refine le_trans (iterRight_mono hstep2 (2 * r)) ?_
        refine le_trans (iterRight_sup_le _ J (2 * r)) ?_
        refine sup_le ?_ (iterRight_le_of_isRightIdeal hJ.2 (2 * r))
        refine le_trans (iterRight_sup_le _ _ (2 * r)) ?_
        refine sup_le (ihr (by omega)) ?_
        have hsplit : 2 * r = r + r := by omega
        rw [hsplit, iterRight_add]
        have hkr : k - (k - r) = r := by omega
        have hmid : iterRight (NonAssocAlgebra.mulSubmodule R
            (NonAssocAlgebra.rightPower R A (k - r)) I) r ≤ J := by
          simpa [hkr] using hleft (k - r) (by omega) (by omega)
        exact le_trans (iterRight_mono hmid r) (iterRight_le_of_isRightIdeal hJ.2 r)
    refine ⟨k + 1 + 2 * (k - 1), by omega, ?_⟩
    rw [← iterRight_rightPower (k + 1) (2 * (k - 1)) (by omega),
      NonAssocAlgebra.rightPower_succ R A hk1]
    have h1 : NonAssocAlgebra.mulSubmodule R (NonAssocAlgebra.rightPower R A k) ⊤ ≤
        NonAssocAlgebra.mulSubmodule R I (NonAssocAlgebra.rightPower R A (k - (k - 1))) := by
      have hksub : k - (k - 1) = 1 := by omega
      rw [hksub, NonAssocAlgebra.rightPower_one]
      exact NonAssocAlgebra.mulSubmodule_mono hkI le_rfl
    exact le_trans (iterRight_mono h1 (2 * (k - 1))) (hright (k - 1) le_rfl)

private lemma isSolvable_of_isNilpotent_squareSubalgebra
    (hnil : NonAssocAlgebra.IsNilpotent R (squareSubalgebra R A)) :
    NonAssocAlgebra.IsSolvable R A := by
  obtain ⟨k, hk1, hkbot⟩ := (NonAssocAlgebra.isNilpotent_iff R (squareSubalgebra R A)).mp hnil
  refine (NonAssocAlgebra.isSolvable_iff R A).mpr ⟨k + 1, ?_⟩
  rw [← derivedSeries_squareSubalgebra_map (R := R) (A := A) k]
  have hle : NonAssocAlgebra.derivedSeries R (squareSubalgebra R A) k ≤ ⊥ :=
    le_trans (derivedSeries_le_lowerPower k)
      (le_trans
        (NonAssocAlgebra.lowerPower_antitone R (squareSubalgebra R A) hk1
          (le_of_lt Nat.lt_two_pow_self))
        (le_of_eq hkbot))
  rw [le_bot_iff.mp hle, Submodule.map_bot]

/-- A left Novikov `R`-algebra `A` is right nilpotent if and only if its square subalgebra
`squareSubalgebra R A` is nilpotent. -/
theorem isRightNilpotent_iff_isNilpotent_squareSubalgebra :
    NonAssocAlgebra.IsRightNilpotent R A ↔
      NonAssocAlgebra.IsNilpotent R (squareSubalgebra R A) := by
  constructor
  · intro hrn
    obtain ⟨m, hm1, hmbot⟩ := (NonAssocAlgebra.isRightNilpotent_iff R A).mp hrn
    refine (NonAssocAlgebra.isNilpotent_iff R (squareSubalgebra R A)).mpr ⟨m, hm1, ?_⟩
    have hmap := lowerPower_squareSubalgebra_map_le (R := R) (A := A) m hm1
    have hm1bot : NonAssocAlgebra.rightPower R A (m + 1) = ⊥ :=
      le_bot_iff.mp (hmbot ▸ rightPower_antitone_succ m)
    rw [hm1bot, le_bot_iff] at hmap
    ext x
    constructor
    · intro hx
      have hx0 : (x : A) ∈ (⊥ : Submodule R A) := hmap ▸ ⟨x, hx, rfl⟩
      rw [Submodule.mem_bot] at hx0 ⊢
      exact Subtype.ext hx0
    · intro hx
      rw [Submodule.mem_bot] at hx; rw [hx]; exact Submodule.zero_mem _
  · intro hnil
    obtain ⟨d, hd⟩ := (NonAssocAlgebra.isSolvable_iff R A).mp
      (isSolvable_of_isNilpotent_squareSubalgebra hnil)
    obtain ⟨m, hm1, hmle⟩ := rightPower_le_of_derivedSeries_le (R := R) (A := A) d ⊥
      (NonAssocAlgebra.isTwoSidedIdealSubmodule_bot R) (le_of_eq hd)
    exact ⟨m, hm1, le_bot_iff.mp hmle⟩

/-- The square subalgebra `squareSubalgebra R A` of a left Novikov `R`-algebra `A` is nilpotent if
and only if `A` is solvable. -/
theorem isNilpotent_squareSubalgebra_iff_isSolvable :
    NonAssocAlgebra.IsNilpotent R (squareSubalgebra R A) ↔ NonAssocAlgebra.IsSolvable R A := by
  refine ⟨isSolvable_of_isNilpotent_squareSubalgebra, fun hsolv ↦ ?_⟩
  rw [← isRightNilpotent_iff_isNilpotent_squareSubalgebra]
  obtain ⟨d, hd⟩ := (NonAssocAlgebra.isSolvable_iff R A).mp hsolv
  obtain ⟨m, hm1, hmle⟩ := rightPower_le_of_derivedSeries_le (R := R) (A := A) d ⊥
    (NonAssocAlgebra.isTwoSidedIdealSubmodule_bot R) (le_of_eq hd)
  exact ⟨m, hm1, le_bot_iff.mp hmle⟩

/-- A left Novikov `R`-algebra `A` is right nilpotent if and only if it is solvable. -/
theorem isRightNilpotent_iff_isSolvable :
    NonAssocAlgebra.IsRightNilpotent R A ↔ NonAssocAlgebra.IsSolvable R A :=
  isRightNilpotent_iff_isNilpotent_squareSubalgebra.trans
    isNilpotent_squareSubalgebra_iff_isSolvable

end SolvableEquivalence

/-! ### 6. Annihilator ideals, decomposable algebras, and `Ann_A(A) ≠ 0` existence theorems -/

section AnnihilatorsAndExistence

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

/-- If `I` is a left ideal of a left Novikov algebra `A`, then its left annihilator
`leftAnnihilatorSubmodule R (I : Set A)` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdealSubmodule_leftAnnihilator {I : Submodule R A}
    (hI : NonAssocAlgebra.IsLeftIdealSubmodule R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (leftAnnihilatorSubmodule R (I : Set A)) := by
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rw [mem_leftAnnihilatorSubmodule_iff] at hx ⊢
    intro i hi
    have hs := LeftPreLieRing.assoc_symm a x i
    simp only [associator_apply] at hs
    have hxi : x * i = 0 := hx i hi
    have hxai : (x * a) * i = 0 := by rw [LeftNovikovRing.mul_right_comm x a i, hxi, zero_mul]
    have hx_ai : x * (a * i) = 0 := hx (a * i) (hI a i hi)
    rw [hxi, mul_zero, sub_zero, hxai, hx_ai, sub_zero] at hs
    exact hs
  · rw [mem_leftAnnihilatorSubmodule_iff] at hx ⊢
    intro i hi
    rw [LeftNovikovRing.mul_right_comm x a i, hx i hi, zero_mul]

/-- If `I` is a two-sided ideal of a left Novikov algebra `A`, then its annihilator
`annihilatorSubmodule R (I : Set A)` is a two-sided ideal of `A`. -/
theorem isTwoSidedIdealSubmodule_annihilatorSubmodule {I : Submodule R A}
    (hI : NonAssocAlgebra.IsTwoSidedIdealSubmodule R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (annihilatorSubmodule R (I : Set A)) := by
  have hL := isTwoSidedIdealSubmodule_leftAnnihilator hI.1
  rw [NonAssocAlgebra.isTwoSidedIdealSubmodule_iff, NonAssocAlgebra.isLeftIdealSubmodule_iff,
    NonAssocAlgebra.isRightIdealSubmodule_iff]
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rw [mem_annihilatorSubmodule_iff] at hx ⊢
    have hxL : x ∈ leftAnnihilatorSubmodule R (I : Set A) :=
      mem_leftAnnihilatorSubmodule_iff.mpr hx.1
    refine ⟨mem_leftAnnihilatorSubmodule_iff.mp (hL.1 a x hxL), fun i hi ↦ ?_⟩
    rw [assoc_left_expand i a x, hx.2 (i * a) (hI.2 i hi a),
      hx.2 (a * i) (hI.1 a i hi), hx.2 i hi, mul_zero]
    abel
  · rw [mem_annihilatorSubmodule_iff] at hx ⊢
    have hxL : x ∈ leftAnnihilatorSubmodule R (I : Set A) :=
      mem_leftAnnihilatorSubmodule_iff.mpr hx.1
    refine ⟨mem_leftAnnihilatorSubmodule_iff.mp (hL.2 x hxL a), fun i hi ↦ ?_⟩
    rw [assoc_left_expand i x a, hx.2 i hi, zero_mul, hx.1 i hi, zero_mul,
      hx.1 (i * a) (hI.2 i hi a)]
    abel

/-- The total annihilator `NonAssocAlgebra.annihilator R A` of a left Novikov algebra is a
two-sided ideal. -/
theorem isTwoSidedIdealSubmodule_annihilator :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (NonAssocAlgebra.annihilator R A) := by
  have htop : ((⊤ : Submodule R A) : Set A) = Set.univ := by ext; simp
  rw [← annihilatorSubmodule_univ, ← htop]
  exact isTwoSidedIdealSubmodule_annihilatorSubmodule
    (NonAssocAlgebra.isTwoSidedIdealSubmodule_top R)

/-- Every decomposable left Novikov algebra (`A = I₁ ⊕ I₂` for nonzero two-sided ideals `I₁, I₂`)
over a field admits a nontrivial $\frac{1}{2}$-derivation. -/
theorem exists_isNontrivialHalfDerivation_of_decomposable {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B] {I₁ I₂ : Submodule k B}
    (hI₁ : NonAssocAlgebra.IsTwoSidedIdealSubmodule k I₁)
    (hI₂ : NonAssocAlgebra.IsTwoSidedIdealSubmodule k I₂)
    (hne₁ : I₁ ≠ ⊥) (hne₂ : I₂ ≠ ⊥) (hcompl : IsCompl I₁ I₂) :
    ∃ φ : B →ₗ[k] B, IsNontrivialHalfDerivation φ := by
  let φ : B →ₗ[k] B := I₂.projection I₁ hcompl.symm
  have hcross₁₂ : ∀ y ∈ I₁, ∀ z ∈ I₂, y * z = 0 := fun y hy z hz ↦ by
    have hmem : y * z ∈ I₁ ⊓ I₂ := ⟨hI₁.2 y hy z, hI₂.1 y z hz⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  have hcross₂₁ : ∀ z ∈ I₂, ∀ y ∈ I₁, z * y = 0 := fun z hz y hy ↦ by
    have hmem : z * y ∈ I₁ ⊓ I₂ := ⟨hI₁.1 z y hy, hI₂.2 z hz y⟩
    rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hmem
    exact hmem
  refine ⟨φ, isNontrivialHalfDerivation_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isHalfDerivation_iff]
    intro x₁ x₂
    set y₁ := I₁.projection I₂ hcompl x₁
    set z₁ := I₂.projection I₁ hcompl.symm x₁
    set y₂ := I₁.projection I₂ hcompl x₂
    set z₂ := I₂.projection I₁ hcompl.symm x₂
    have hx₁ : y₁ + z₁ = x₁ := Submodule.projection_add_projection_eq_self hcompl x₁
    have hx₂ : y₂ + z₂ = x₂ := Submodule.projection_add_projection_eq_self hcompl x₂
    have hy₁ : y₁ ∈ I₁ := Submodule.projection_apply_mem hcompl x₁
    have hz₁ : z₁ ∈ I₂ := Submodule.projection_apply_mem hcompl.symm x₁
    have hy₂ : y₂ ∈ I₁ := Submodule.projection_apply_mem hcompl x₂
    have hz₂ : z₂ ∈ I₂ := Submodule.projection_apply_mem hcompl.symm x₂
    have hprod : x₁ * x₂ = y₁ * y₂ + z₁ * z₂ := by
      rw [← hx₁, ← hx₂, add_mul, mul_add, mul_add,
        hcross₁₂ y₁ hy₁ z₂ hz₂, hcross₂₁ z₁ hz₁ y₂ hy₂, add_zero, zero_add]
    have hφ1 : φ x₁ = z₁ := rfl
    have hφ2 : φ x₂ = z₂ := rfl
    have hφy : φ (y₁ * y₂) = 0 :=
      (Submodule.projection_apply_eq_zero_iff hcompl.symm).mpr (hI₁.2 y₁ hy₁ y₂)
    have hφz : φ (z₁ * z₂) = z₁ * z₂ :=
      Submodule.projection_apply_of_mem_left hcompl.symm (hI₂.2 z₁ hz₁ z₂)
    have hlhs : φ (x₁ * x₂) = z₁ * z₂ := by rw [hprod, map_add, hφy, hφz, zero_add]
    have hrhs1 : φ x₁ * x₂ = z₁ * z₂ := by
      rw [hφ1, ← hx₂, mul_add, hcross₂₁ z₁ hz₁ y₂ hy₂, zero_add]
    have hrhs2 : x₁ * φ x₂ = z₁ * z₂ := by
      rw [hφ2, ← hx₁, add_mul, hcross₁₂ y₁ hy₁ z₂ hz₂, zero_add]
    rw [hlhs, hrhs1, hrhs2, two_nsmul]
  · intro htriv
    obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp htriv
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₁
    obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne₂
    have h1 : α • y = 0 := by
      have := LinearMap.congr_fun hα y
      have hφy : φ y = 0 := (Submodule.projection_apply_eq_zero_iff hcompl.symm).mpr hy
      simpa [hφy] using this.symm
    have hα0 : α = 0 := (smul_eq_zero.mp h1).resolve_right hy0
    have h2 : z = α • z := by
      have := LinearMap.congr_fun hα z
      have hφz : φ z = z := Submodule.projection_apply_of_mem_left hcompl.symm hz
      simpa [hφz] using this
    rw [hα0, zero_smul] at h2
    exact hz0 h2

/-- Repaired existence of nontrivial $\frac{1}{2}$-derivations when `Ann_A(A) ≠ ⊥`,
`A ∘ A ≠ ⊤`, and `2 ≤ finrank k A` (fixing the missing `2 ≤ dim A` hypothesis when `A ∘ A = ⊥`). -/
theorem exists_isNontrivialHalfDerivation_of_annihilator_ne_bot {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B]
    (hdim : 2 ≤ Module.finrank k B)
    (hann : NonAssocAlgebra.annihilator k B ≠ ⊥)
    (hsq : NonAssocAlgebra.squareSubmodule k B ≠ ⊤) :
    ∃ φ : B →ₗ[k] B, IsNontrivialHalfDerivation φ := by
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  have hsq_lt : NonAssocAlgebra.squareSubmodule k B < ⊤ := lt_top_iff_ne_top.mpr hsq
  obtain ⟨f, hf_ne, hsq_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hsq_lt
  let φ : B →ₗ[k] B := f.smulRight x₁
  refine ⟨φ, isNontrivialHalfDerivation_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isHalfDerivation_iff]
    intro x y
    have hxy : f (x * y) = 0 := hsq_ker (NonAssocAlgebra.mul_mem_squareSubmodule x y)
    have hax := (NonAssocAlgebra.mem_annihilator_iff.mp hx₁_mem)
    simp only [φ, LinearMap.smulRight_apply, hxy, zero_smul, smul_zero, smul_mul_assoc,
      mul_smul_comm, (hax y).1, (hax x).2, add_zero]
  · intro htriv
    obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp htriv
    have hker_ne : LinearMap.ker f ≠ ⊥ := by
      intro hbot
      have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
      have hle : Module.finrank k B ≤ Module.finrank k k :=
        LinearMap.finrank_le_finrank_of_injective hinj
      rw [Module.finrank_self] at hle
      omega
    obtain ⟨u, hu_ker, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
    have hαu : α • u = 0 := by
      have := LinearMap.congr_fun hα u
      simpa [φ, LinearMap.smulRight_apply, LinearMap.mem_ker.mp hu_ker] using this.symm
    have hα0 : α = 0 := (smul_eq_zero.mp hαu).resolve_right hu_ne
    apply hf_ne
    ext v
    have hv := LinearMap.congr_fun hα v
    simp only [φ, LinearMap.smulRight_apply, hα0, zero_smul, LinearMap.zero_apply] at hv
    exact (smul_eq_zero.mp hv).resolve_right hx₁_ne

/-- If `A ∘ A ≠ ⊥`, `A ∘ A ≠ ⊤`, and `Ann_A(A) ≠ ⊥`, then `2 ≤ finrank k A` holds automatically
and `A` admits a nontrivial $\frac{1}{2}$-derivation. -/
theorem exists_isNontrivialHalfDerivation_of_square_nontrivial {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B] [FiniteDimensional k B]
    (hsq_ne_bot : NonAssocAlgebra.squareSubmodule k B ≠ ⊥)
    (hsq_ne_top : NonAssocAlgebra.squareSubmodule k B ≠ ⊤)
    (hann : NonAssocAlgebra.annihilator k B ≠ ⊥) :
    ∃ φ : B →ₗ[k] B, IsNontrivialHalfDerivation φ := by
  have h0lt : 0 < Module.finrank k (NonAssocAlgebra.squareSubmodule k B) := by
    rw [← finrank_bot k B]
    exact Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hsq_ne_bot)
  have hlttop : Module.finrank k (NonAssocAlgebra.squareSubmodule k B) < Module.finrank k B := by
    rw [← finrank_top k B]
    exact Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hsq_ne_top)
  exact exists_isNontrivialHalfDerivation_of_annihilator_ne_bot (by omega) hann hsq_ne_top

/-- Existence of a nontrivial transposed Novikov-Poisson structure on a left Novikov algebra with
`A ∘ A ≠ ⊥`, `A ∘ A ≠ ⊤`, and `Ann_A(A) ≠ ⊥`. -/
theorem exists_nontrivial_transposedNovikovPoisson_of_annihilator_ne_bot {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B]
    (hsq_ne_bot : NonAssocAlgebra.squareSubmodule k B ≠ ⊥)
    (hsq_ne_top : NonAssocAlgebra.squareSubmodule k B ≠ ⊤)
    (hann : NonAssocAlgebra.annihilator k B ≠ ⊥) :
    ∃ dot : B →ₗ[k] B →ₗ[k] B,
      IsTransposedNovikovPoisson dot (LinearMap.mul k B) ∧
        ¬ IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k B) := by
  obtain ⟨x₁, hx₁_mem, hx₁_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hann
  have hsq_lt : NonAssocAlgebra.squareSubmodule k B < ⊤ := lt_top_iff_ne_top.mpr hsq_ne_top
  obtain ⟨f, hf_ne, hsq_ker⟩ := Submodule.exists_le_ker_of_lt_top _ hsq_lt
  let dot : B →ₗ[k] B →ₗ[k] B :=
    LinearMap.mk₂ k (fun x y ↦ (f x * f y) • x₁)
      (fun x₁' x₂' y ↦ by simp [add_mul, add_smul])
      (fun c x y ↦ by simp [mul_assoc, smul_smul])
      (fun x y₁ y₂ ↦ by simp [mul_add, add_smul])
      (fun c x y ↦ by simp [mul_left_comm, smul_smul])
  have hax := NonAssocAlgebra.mem_annihilator_iff.mp hx₁_mem
  refine ⟨dot, ?_, ?_⟩
  · rw [isTransposedNovikovPoisson_iff]
    refine ⟨?_, isLeftNovikovBilin_mul, ?_, ?_⟩
    · rw [isCommAssocBilin_iff]
      refine ⟨fun x y z ↦ ?_, fun x y ↦ by simp only [dot, LinearMap.mk₂_apply, mul_comm]⟩
      simp only [dot, LinearMap.mk₂_apply, map_smul, LinearMap.smul_apply, smul_smul]
      congr 1
      ring
    · intro x y z
      simp only [dot, LinearMap.mul_apply', LinearMap.mk₂_apply, smul_mul_assoc,
        (hax z).1, (hax y).1, smul_zero]
    · intro x y z
      have hxy : f (x * y) = 0 := hsq_ker (NonAssocAlgebra.mul_mem_squareSubmodule x y)
      simp only [dot, LinearMap.mul_apply', LinearMap.mk₂_apply, hxy, mul_zero, zero_smul,
        smul_zero, smul_mul_assoc, mul_smul_comm, (hax y).1, (hax x).2, add_zero]
  · rw [isTrivialTransposedNovikovPoisson_iff]; push Not
    refine ⟨fun hdot0 ↦ ?_, fun hmul0 ↦ hsq_ne_bot ?_⟩
    · have hex : ∃ w : B, f w ≠ 0 := by
        by_contra hall; push Not at hall; exact hf_ne (LinearMap.ext hall)
      obtain ⟨w, hw⟩ := hex
      have hww : (f w * f w) • x₁ = 0 := by
        simpa [dot] using LinearMap.congr_fun (LinearMap.congr_fun hdot0 w) w
      exact hw (mul_self_eq_zero.mp ((smul_eq_zero.mp hww).resolve_right hx₁_ne))
    · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_def,
        Submodule.span_eq_bot]
      rintro z ⟨x, _, y, _, rfl⟩
      simpa using LinearMap.congr_fun (LinearMap.congr_fun hmul0 x) y

/-- Every solvable left Novikov algebra with `A ∘ A ≠ ⊥` and `Ann_A(A) ≠ ⊥` admits a nontrivial
transposed Novikov-Poisson algebra structure. -/
theorem exists_nontrivial_transposedNovikovPoisson_of_isSolvable {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B]
    (hsolv : NonAssocAlgebra.IsSolvable k B)
    (hsq_ne_bot : NonAssocAlgebra.squareSubmodule k B ≠ ⊥)
    (hann : NonAssocAlgebra.annihilator k B ≠ ⊥) :
    ∃ dot : B →ₗ[k] B →ₗ[k] B,
      IsTransposedNovikovPoisson dot (LinearMap.mul k B) ∧
        ¬ IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k B) := by
  have hsq_ne_top : NonAssocAlgebra.squareSubmodule k B ≠ ⊤ := by
    intro htop
    have hall : ∀ n : ℕ, NonAssocAlgebra.derivedSeries k B n = ⊤ := fun n ↦ by
      induction n with
      | zero => exact NonAssocAlgebra.derivedSeries_zero k B
      | succ n ih =>
        rw [NonAssocAlgebra.derivedSeries_succ, ih, ← NonAssocAlgebra.squareSubmodule_def, htop]
    obtain ⟨m, hm⟩ := (NonAssocAlgebra.isSolvable_iff k B).mp hsolv
    rw [hall m] at hm
    exact hsq_ne_bot (htop.trans hm)
  exact exists_nontrivial_transposedNovikovPoisson_of_annihilator_ne_bot
    hsq_ne_bot hsq_ne_top hann

end AnnihilatorsAndExistence

/-! ### 7. Annihilator of `A ∘ A`, vacuity proof, and repaired constructions -/

section AnnihilatorOfSquare

variable {R A : Type*} [CommRing R] [LeftNovikovRing A] [LeftNovikovAlgebra R A]

private lemma neg_mul_left_of_mem_annihilator_square {w : A}
    (hw : w ∈ annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A))
    (x y : A) :
    y * (w * x) = -((w * x) * y) := by
  rw [mem_annihilatorSubmodule_iff] at hw
  have h1 : (y * w) * x = 0 := by
    rw [LeftNovikovRing.mul_right_comm y w x]
    exact hw.2 (y * x) (NonAssocAlgebra.mul_mem_squareSubmodule y x)
  have h2 : w * (y * x) = 0 :=
    hw.1 (y * x) (NonAssocAlgebra.mul_mem_squareSubmodule y x)
  rw [assoc_left_expand y w x, h1, h2, LeftNovikovRing.mul_right_comm w y x]
  abel

private lemma mul_mul_mem_annihilator_of_mem_annihilator_square {w : A}
    (hw : w ∈ annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A))
    (x y : A) :
    (w * x) * y ∈ NonAssocAlgebra.annihilator R A := by
  have hsq_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule R
      (NonAssocAlgebra.squareSubmodule R A) := by
    rw [← NonAssocAlgebra.derivedSeries_one]
    exact isTwoSidedIdealSubmodule_derivedSeries 1
  have hann_ideal := isTwoSidedIdealSubmodule_annihilatorSubmodule (R := R) (A := A) hsq_ideal
  have hwx_ann : w * x ∈ annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A) :=
    hann_ideal.2 w hw x
  have hwy_ann : w * y ∈ annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A) :=
    hann_ideal.2 w hw y
  have hleft : ∀ u : A, ((w * x) * y) * u = 0 := by
    intro u
    have hneg : (w * x) * y = -(x * (w * y)) := by
      have := neg_mul_left_of_mem_annihilator_square hw y x
      rw [LeftNovikovRing.mul_right_comm w y x] at this
      rw [this, neg_neg]
    rw [hneg, neg_mul, LeftNovikovRing.mul_right_comm x (w * y) u,
      (mem_annihilatorSubmodule_iff.mp hwy_ann).2 (x * u)
        (NonAssocAlgebra.mul_mem_squareSubmodule x u), neg_zero]
  rw [NonAssocAlgebra.mem_annihilator_iff]
  refine fun u ↦ ⟨hleft u, ?_⟩
  rw [assoc_left_expand u (w * x) y,
    LeftNovikovRing.mul_right_comm u (w * x) y,
    (mem_annihilatorSubmodule_iff.mp hwx_ann).2 (u * y)
      (NonAssocAlgebra.mul_mem_squareSubmodule u y),
    LeftNovikovRing.mul_right_comm (w * x) u y, hleft u,
    (mem_annihilatorSubmodule_iff.mp hwx_ann).1 (u * y)
      (NonAssocAlgebra.mul_mem_squareSubmodule u y)]
  abel

/-- Universal obstruction showing that in any left Novikov algebra with `Ann_A(A) = ⊥`, the
annihilator `Ann_A(A ∘ A)` is contained in `Ann_L(A)`. -/
theorem annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot
    (hann : NonAssocAlgebra.annihilator R A = ⊥) :
    annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A) ≤
      leftAnnihilatorSubmodule R (Set.univ : Set A) := by
  intro w hw
  rw [mem_leftAnnihilatorSubmodule_iff]
  intro x _
  have hwx_ann : w * x ∈ NonAssocAlgebra.annihilator R A := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    have hxy0 : (w * x) * y = 0 := by
      have hmem := mul_mul_mem_annihilator_of_mem_annihilator_square hw x y
      rw [hann, Submodule.mem_bot] at hmem
      exact hmem
    refine ⟨hxy0, ?_⟩
    rw [neg_mul_left_of_mem_annihilator_square hw x y, hxy0, neg_zero]
  rw [hann, Submodule.mem_bot] at hwx_ann
  exact hwx_ann

/-- Direct vacuity statement: no left Novikov algebra can simultaneously satisfy `Ann_A(A) = ⊥`
and `∃ w ∈ Ann_A(A ∘ A), w ∉ Ann_L(A)`. -/
theorem not_exists_mem_annihilator_square_notMem_leftAnnihilator_of_annihilator_eq_bot
    (hann : NonAssocAlgebra.annihilator R A = ⊥) :
    ¬ ∃ w ∈ annihilatorSubmodule R (NonAssocAlgebra.squareSubmodule R A : Set A),
        w ∉ leftAnnihilatorSubmodule R (Set.univ : Set A) := by
  rintro ⟨w, hw, hnot⟩
  exact hnot (annihilator_squareSubmodule_le_leftAnnihilator_of_annihilator_eq_bot hann hw)

/-- Repaired non-vacuous construction of a nontrivial $\frac{1}{2}$-derivation `φ(x) = w * x` from
an element `w ∈ Ann_A(A ∘ A) \ Ann_L(A)` in a left Novikov algebra with `A ∘ A ≠ ⊥`. -/
theorem exists_isNontrivialHalfDerivation_of_mem_annihilator_square {k B : Type*} [Field k]
    [LeftNovikovRing B] [LeftNovikovAlgebra k B]
    (hsq_ne_bot : NonAssocAlgebra.squareSubmodule k B ≠ ⊥)
    (hw_ex : ∃ w ∈ annihilatorSubmodule k (NonAssocAlgebra.squareSubmodule k B : Set B),
      w ∉ leftAnnihilatorSubmodule k (Set.univ : Set B)) :
    ∃ φ : B →ₗ[k] B, IsNontrivialHalfDerivation φ := by
  obtain ⟨w, hw_ann, hw_notL⟩ := hw_ex
  let φ : B →ₗ[k] B := LinearMap.mul k B w
  refine ⟨φ, isNontrivialHalfDerivation_iff.mpr ⟨?_, ?_⟩⟩
  · rw [isHalfDerivation_iff]
    intro x y
    have hxy_ann := mem_annihilatorSubmodule_iff.mp hw_ann
    have hlhs : φ (x * y) = 0 := hxy_ann.1 (x * y) (NonAssocAlgebra.mul_mem_squareSubmodule x y)
    have hrhs : (w * x) * y + x * (w * y) = 0 := by
      have := neg_mul_left_of_mem_annihilator_square hw_ann y x
      rw [LeftNovikovRing.mul_right_comm w y x] at this
      rw [this]
      abel
    simpa [φ, hlhs] using hrhs.symm
  · intro htriv
    obtain ⟨α, hα⟩ := isTrivialHalfDerivation_iff.mp htriv
    have hα0 : α = 0 := by
      obtain ⟨z, hz_mem, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hsq_ne_bot
      have h1 : α • z = 0 := by
        have := LinearMap.congr_fun hα z
        have hwz : w * z = 0 := (mem_annihilatorSubmodule_iff.mp hw_ann).1 z hz_mem
        simpa [φ, hwz] using this.symm
      exact (smul_eq_zero.mp h1).resolve_right hz_ne
    apply hw_notL
    rw [mem_leftAnnihilatorSubmodule_iff]
    intro x _
    have := LinearMap.congr_fun hα x
    simpa [φ, hα0] using this

/-- Repaired non-vacuous construction of a nontrivial transposed Novikov-Poisson algebra structure
`x · y = (w * x) * y` from an element `w ∈ Ann_A(A ∘ A)` with `∃ x, w * x ∉ Ann_A(A)`. -/
theorem exists_nontrivial_transposedNovikovPoisson_of_mem_annihilator_square {k B : Type*}
    [Field k] [LeftNovikovRing B] [LeftNovikovAlgebra k B]
    (hw_ex : ∃ w ∈ annihilatorSubmodule k (NonAssocAlgebra.squareSubmodule k B : Set B),
      ∃ x : B, w * x ∉ NonAssocAlgebra.annihilator k B) :
    ∃ dot : B →ₗ[k] B →ₗ[k] B,
      IsTransposedNovikovPoisson dot (LinearMap.mul k B) ∧
        ¬ IsTrivialTransposedNovikovPoisson dot (LinearMap.mul k B) := by
  obtain ⟨w, hw_ann, x₀, hx₀_not_ann⟩ := hw_ex
  have hsq_ideal : NonAssocAlgebra.IsTwoSidedIdealSubmodule k
      (NonAssocAlgebra.squareSubmodule k B) := by
    rw [← NonAssocAlgebra.derivedSeries_one]
    exact isTwoSidedIdealSubmodule_derivedSeries 1
  have hann_ideal := isTwoSidedIdealSubmodule_annihilatorSubmodule (R := k) (A := B) hsq_ideal
  let dot : B →ₗ[k] B →ₗ[k] B :=
    LinearMap.mk₂ k (fun x y ↦ (w * x) * y)
      (fun x₁ x₂ y ↦ by rw [mul_add, add_mul])
      (fun c x y ↦ by rw [mul_smul_comm, smul_mul_assoc])
      (fun x y₁ y₂ ↦ by rw [mul_add])
      (fun c x y ↦ by rw [mul_smul_comm])
  have hw_parts := mem_annihilatorSubmodule_iff.mp hw_ann
  refine ⟨dot, ?_, ?_⟩
  · rw [isTransposedNovikovPoisson_iff]
    refine ⟨?_, isLeftNovikovBilin_mul, ?_, ?_⟩
    · rw [isCommAssocBilin_iff]
      refine ⟨fun x y z ↦ ?_, fun x y ↦ LeftNovikovRing.mul_right_comm w x y⟩
      simp only [dot, LinearMap.mk₂_apply]
      have hl : (w * ((w * x) * y)) * z = 0 := by
        rw [hw_parts.1 ((w * x) * y) (NonAssocAlgebra.mul_mem_squareSubmodule (w * x) y), zero_mul]
      have hr : (w * x) * ((w * y) * z) = 0 := by
        rw [LeftNovikovRing.mul_right_comm w x ((w * y) * z),
          hw_parts.1 ((w * y) * z) (NonAssocAlgebra.mul_mem_squareSubmodule (w * y) z), zero_mul]
      rw [hl, hr]
    · intro x y z
      simp only [dot, LinearMap.mul_apply', LinearMap.mk₂_apply]
      exact LeftNovikovRing.mul_right_comm (w * x) y z
    · intro x y z
      simp only [dot, LinearMap.mul_apply', LinearMap.mk₂_apply]
      have hl : (w * z) * (x * y) = 0 := by
        rw [LeftNovikovRing.mul_right_comm w z (x * y),
          hw_parts.1 (x * y) (NonAssocAlgebra.mul_mem_squareSubmodule x y), zero_mul]
      have hwz_ann : w * z ∈ annihilatorSubmodule k (NonAssocAlgebra.squareSubmodule k B : Set B) :=
        hann_ideal.2 w hw_ann z
      have hr : ((w * z) * x) * y + x * ((w * z) * y) = 0 := by
        have := neg_mul_left_of_mem_annihilator_square hwz_ann y x
        rw [LeftNovikovRing.mul_right_comm (w * z) y x] at this
        rw [this]
        abel
      rw [hl, smul_zero, hr]
  · rw [isTrivialTransposedNovikovPoisson_iff]; push Not
    refine ⟨fun hdot0 ↦ hx₀_not_ann ?_, fun hmul0 ↦ hx₀_not_ann ?_⟩
    · rw [NonAssocAlgebra.mem_annihilator_iff]
      intro y
      have hxy0 : (w * x₀) * y = 0 := by
        simpa [dot] using LinearMap.congr_fun (LinearMap.congr_fun hdot0 x₀) y
      exact ⟨hxy0, by rw [neg_mul_left_of_mem_annihilator_square hw_ann x₀ y, hxy0, neg_zero]⟩
    · rw [NonAssocAlgebra.mem_annihilator_iff]
      intro y
      exact ⟨by simpa using LinearMap.congr_fun (LinearMap.congr_fun hmul0 (w * x₀)) y,
        by simpa using LinearMap.congr_fun (LinearMap.congr_fun hmul0 y) (w * x₀)⟩

end AnnihilatorOfSquare

end Papers.arxiv_2602_12519
