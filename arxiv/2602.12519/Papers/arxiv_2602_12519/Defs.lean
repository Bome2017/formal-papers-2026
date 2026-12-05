module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Transposed
   Novikov-Poisson algebras", arXiv:2602.12519, https://arxiv.org/abs/2602.12519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12519/README.md.
-/

public import PaperLib.Algebra.EvolutionAlgebra.Basic
public import PaperLib.Algebra.NonAssoc.LeftSymmetric
public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.NonAssociative.DeltaDerivation.Basic
public import PaperLib.Algebra.TransposedPoisson.Basic
public import TauCeti.Algebra.CharP.Invertible
public import TauCeti.Algebra.Polynomial.Laurent.Derivative

/-!
# Core Definitions for Transposed Novikov-Poisson Algebras

This module defines the core algebraic structures and bilinear operations studied in Jiarou Jin
and Yanyong Hong, *Transposed Novikov-Poisson algebras* (`arXiv:2602.12519v1`), connecting them
directly to canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`LeftNovikovRing`,
`LeftNovikovAlgebra`, `RightNovikovRing`, `RightNovikovAlgebra`, `NonUnitalCommRing`,
`LinearMap.IsTransposedPoissonBracket`, `NonAssocRing.IsCentroidMap`,
`NonAssocRing.IsDeltaDerivation`, `NonAssocAlgebra.IsSimple`, `NonAssocAlgebra.annihilator`,
`NonAssocAlgebra.squareSubmodule`, `NonAssocAlgebra.IsSolvable`, `LaurentPolynomial`).

## Main declarations

- `Papers.arxiv_2602_12519.IsCommAssocBilin`, `IsLeftNovikovBilin`, `IsRightNovikovBilin`:
  bilinear-operation predicates and canonical `LinearMap.BilinAlg` ring/algebra instances.
- `Papers.arxiv_2602_12519.IsTransposedNovikovPoisson`, `IsTrivialTransposedNovikovPoisson`,
  `TransposedNovikovPoissonEquiv`: transposed Novikov-Poisson algebras, triviality, and
  isomorphisms.
- `Papers.arxiv_2602_12519.IsTransposedPoissonPair`: transposed Poisson algebra pairs with
  equivalence to `LinearMap.IsTransposedPoissonBracket`.
- `Papers.arxiv_2602_12519.IsRightDiffNovikovPoisson`, `IsDiffNovikovPoisson`,
  `IsNovikovPoisson`: right differential, differential, and classical Novikov-Poisson algebras.
- `Papers.arxiv_2602_12519.tensorBilin`, `tensorLieBracket`, `laurentRightDiffMul`,
  `laurentDot`, `laurentNovikovBracket`, `tensorCirc`: tensor-product and Laurent affinization
  operations.
- `Papers.arxiv_2602_12519.leftKantorProduct`, `rescaleBilin`, `deformCirc`: left Kantor
  products and linear deformations.
- `Papers.arxiv_2602_12519.IsHalfDerivation`, `IsTrivialHalfDerivation`,
  `IsNontrivialHalfDerivation`, `IsHomNovikovBilin`, `IsHomNovikov`: $\frac{1}{2}$-derivations
  (with scalar triviality) and Hom-Novikov algebras.
- `Papers.arxiv_2602_12519.leftAnnihilatorSubmodule`, `rightAnnihilatorSubmodule`,
  `annihilatorSubmodule`: subset annihilators in nonassociative algebras.
- `Papers.arxiv_2602_12519.IsIdealBilin`, `IsTransposedNovikovPoissonIdeal`,
  `IsSimpleTransposedNovikovPoisson`, `IsTransposedQuasiIdeal`: ideals, simplicity, and
  transposed quasi-ideals of transposed Novikov-Poisson algebras.

## Source correspondence

- `Transposed_Novikov-Poisson_algebras-Final-new.tex`, Definition 1.2 (`\label{transNP1,transNP2}`,
  L349–357), Definition 2.5 (`\label{rightdiffNovikov1,rightdiffNovikov2}`, L534–541), Remark 2.6
  (L542–544), Definition 2.11 (L626–628), Definition 2.16 (`\label{NP1,NP2}`, L714–721), Kantor
  product (L1110–1114), Definition 3.1 (`\label{derivation}`, L1240–1245), Remark 3.2 (L1247–1255),
  Definition 3.7 (L1340–1346), Definition 3.9 & annihilators (L1366–1386), Definition 4.1
  (L1570–1574), Definition 4.4 (L1599–1601).

## Formalization Notes

None in definitions.
-/

public section

namespace Papers.arxiv_2602_12519

open scoped TensorProduct
open LaurentPolynomial

/-! ### 1. Bilinear-operation predicates and canonical `LinearMap.BilinAlg` bridges -/

section BilinearCarriers

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- An `R`-bilinear multiplication `dot` on `A` is commutative and associative. -/
def IsCommAssocBilin (dot : A →ₗ[R] A →ₗ[R] A) : Prop :=
  dot.IsAssociative ∧ ∀ x y : A, dot x y = dot y x

theorem isCommAssocBilin_def (dot : A →ₗ[R] A →ₗ[R] A) :
    IsCommAssocBilin dot = (dot.IsAssociative ∧ ∀ x y : A, dot x y = dot y x) := by rfl

theorem isCommAssocBilin_iff {dot : A →ₗ[R] A →ₗ[R] A} :
    IsCommAssocBilin dot ↔
      (∀ x y z : A, dot (dot x y) z = dot x (dot y z)) ∧ ∀ x y : A, dot x y = dot y x :=
  Iff.rfl

theorem IsCommAssocBilin.assoc {dot : A →ₗ[R] A →ₗ[R] A} (h : IsCommAssocBilin dot)
    (x y z : A) : dot (dot x y) z = dot x (dot y z) :=
  h.1 x y z

theorem IsCommAssocBilin.comm {dot : A →ₗ[R] A →ₗ[R] A} (h : IsCommAssocBilin dot)
    (x y : A) : dot x y = dot y x :=
  h.2 x y

@[simp]
theorem isCommAssocBilin_zero : IsCommAssocBilin (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- Canonical `NonUnitalCommRing` structure on `LinearMap.BilinAlg dot` induced by
`IsCommAssocBilin dot`. -/
@[expose, instance_reducible]
def IsCommAssocBilin.nonUnitalCommRing {dot : A →ₗ[R] A →ₗ[R] A} (h : IsCommAssocBilin dot) :
    NonUnitalCommRing (LinearMap.BilinAlg dot) where
  mul_assoc x y z := by exact LinearMap.BilinAlg.ext (h.assoc x.val y.val z.val)
  mul_comm x y := by exact LinearMap.BilinAlg.ext (h.comm x.val y.val)

@[simp]
theorem isCommAssocBilin_mul {C : Type*} [NonUnitalCommRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] :
    IsCommAssocBilin (LinearMap.mul R C) :=
  ⟨fun x y z ↦ mul_assoc x y z, fun x y ↦ mul_comm x y⟩

/-- An `R`-bilinear multiplication `circ` on `A` defines a (left) Novikov algebra if it is
left-symmetric and right multiplications commute: `(x ∘ y) ∘ z = (x ∘ z) ∘ y`. -/
def IsLeftNovikovBilin (circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  circ.IsLeftSymmetric ∧ ∀ x y z : A, circ (circ x y) z = circ (circ x z) y

theorem isLeftNovikovBilin_def (circ : A →ₗ[R] A →ₗ[R] A) :
    IsLeftNovikovBilin circ =
      (circ.IsLeftSymmetric ∧ ∀ x y z : A, circ (circ x y) z = circ (circ x z) y) := by rfl

theorem isLeftNovikovBilin_iff {circ : A →ₗ[R] A →ₗ[R] A} :
    IsLeftNovikovBilin circ ↔
      (∀ x y z : A, circ (circ x y) z - circ x (circ y z) =
        circ (circ y x) z - circ y (circ x z)) ∧
      (∀ x y z : A, circ (circ x y) z = circ (circ x z) y) := by
  simp only [IsLeftNovikovBilin, LinearMap.isLeftSymmetric_iff]

theorem IsLeftNovikovBilin.left_symm {circ : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin circ)
    (x y z : A) :
    circ (circ x y) z - circ x (circ y z) = circ (circ y x) z - circ y (circ x z) :=
  (LinearMap.isLeftSymmetric_iff _).mp h.1 x y z

theorem IsLeftNovikovBilin.mul_right_comm {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin circ) (x y z : A) :
    circ (circ x y) z = circ (circ x z) y :=
  h.2 x y z

@[simp]
theorem isLeftNovikovBilin_zero : IsLeftNovikovBilin (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨fun _ _ _ ↦ by simp [LinearMap.mulAssociator_apply], fun _ _ _ ↦ rfl⟩

theorem IsCommAssocBilin.isLeftNovikovBilin {dot : A →ₗ[R] A →ₗ[R] A} (h : IsCommAssocBilin dot) :
    IsLeftNovikovBilin dot := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp [LinearMap.mulAssociator_apply, h.assoc]
  · rw [h.assoc, h.comm y z, ← h.assoc]

/-- Canonical `LeftNovikovRing` instance on `LinearMap.BilinAlg circ`. -/
@[expose, instance_reducible]
def IsLeftNovikovBilin.leftNovikovRing {circ : A →ₗ[R] A →ₗ[R] A} (h : IsLeftNovikovBilin circ) :
    LeftNovikovRing (LinearMap.BilinAlg circ) where
  assoc_symm' x y z := by
    ext; simp only [associator_apply, LinearMap.BilinAlg.sub_val, LinearMap.BilinAlg.mul_val]
    exact h.left_symm x.val y.val z.val
  mul_right_comm' x y z := by exact LinearMap.BilinAlg.ext (h.mul_right_comm x.val y.val z.val)

/-- Canonical `LeftNovikovAlgebra` instance on `LinearMap.BilinAlg circ`. -/
@[expose, instance_reducible]
def IsLeftNovikovBilin.leftNovikovAlgebra {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin circ) :
    @LeftNovikovAlgebra R (LinearMap.BilinAlg circ) _ h.leftNovikovRing :=
  let _ := h.leftNovikovRing
  @LeftNovikovAlgebra.mk R (LinearMap.BilinAlg circ) _ h.leftNovikovRing
    (@LeftPreLieAlgebra.mk R _ (LinearMap.BilinAlg circ)
      h.leftNovikovRing.toLeftPreLieRing _ _ _)

@[simp]
theorem isLeftNovikovBilin_mul {N : Type*} [LeftNovikovRing N] [LeftNovikovAlgebra R N] :
    IsLeftNovikovBilin (LinearMap.mul R N) := by
  rw [isLeftNovikovBilin_iff]
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ LeftNovikovRing.mul_right_comm x y z⟩
  simpa [associator_apply] using LeftPreLieRing.assoc_symm x y z

/-- An `R`-bilinear multiplication `diam` on `B` defines a right Novikov algebra if its opposite
operation `(a, b) ↦ b ⋄ a` is a left Novikov algebra. -/
def IsRightNovikovBilin (diam : B →ₗ[R] B →ₗ[R] B) : Prop :=
  IsLeftNovikovBilin diam.flip

theorem isRightNovikovBilin_def (diam : B →ₗ[R] B →ₗ[R] B) :
    IsRightNovikovBilin diam = IsLeftNovikovBilin diam.flip := by rfl

theorem isRightNovikovBilin_iff {diam : B →ₗ[R] B →ₗ[R] B} :
    IsRightNovikovBilin diam ↔
      (∀ a b c : B, diam (diam a b) c - diam a (diam b c) =
        diam (diam a c) b - diam a (diam c b)) ∧
      (∀ a b c : B, diam a (diam b c) = diam b (diam a c)) := by
  rw [isRightNovikovBilin_def, isLeftNovikovBilin_iff]
  constructor
  · rintro ⟨hs, hrc⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ by simpa only [LinearMap.flip_apply] using hrc c b a⟩
    have h1 := hs b c a
    simp only [LinearMap.flip_apply] at h1
    rw [← neg_inj]
    simp only [neg_sub]
    exact h1.symm
  · rintro ⟨hrs, hlc⟩
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ by simpa only [LinearMap.flip_apply] using hlc z y x⟩
    have h1 := hrs z x y
    simp only [LinearMap.flip_apply]
    rw [← neg_inj]
    simp only [neg_sub]
    exact h1.symm

/-- Canonical `RightNovikovRing` instance on `LinearMap.BilinAlg diam`. -/
@[expose, instance_reducible]
def IsRightNovikovBilin.rightNovikovRing {diam : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovBilin diam) :
    RightNovikovRing (LinearMap.BilinAlg diam) where
  assoc_symm' x y z := by
    obtain ⟨hrs, _⟩ := isRightNovikovBilin_iff.mp h
    ext
    simpa [associator_apply] using hrs x.val y.val z.val
  mul_left_comm' x y z := by
    obtain ⟨_, hlc⟩ := isRightNovikovBilin_iff.mp h
    exact LinearMap.BilinAlg.ext (hlc x.val y.val z.val)

/-- Canonical `RightNovikovAlgebra` instance on `LinearMap.BilinAlg diam`. -/
@[expose, instance_reducible]
def IsRightNovikovBilin.rightNovikovAlgebra {diam : B →ₗ[R] B →ₗ[R] B}
    (h : IsRightNovikovBilin diam) :
    @RightNovikovAlgebra R (LinearMap.BilinAlg diam) _ h.rightNovikovRing :=
  let _ := h.rightNovikovRing
  @RightNovikovAlgebra.mk R (LinearMap.BilinAlg diam) _ h.rightNovikovRing
    (@RightPreLieAlgebra.mk R _ (LinearMap.BilinAlg diam)
      h.rightNovikovRing.toRightPreLieRing _ _ _)

@[simp]
theorem isRightNovikovBilin_mul {N : Type*} [RightNovikovRing N] [RightNovikovAlgebra R N] :
    IsRightNovikovBilin (LinearMap.mul R N) := by
  rw [isRightNovikovBilin_iff]
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ RightNovikovRing.mul_left_comm a b c⟩
  simpa [associator_apply] using RightPreLieRing.assoc_symm a b c

end BilinearCarriers

/-! ### 2. Transposed Novikov-Poisson, transposed Poisson, and Novikov-Poisson algebras -/

section CoreAlgebras

variable {R A B L : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup L] [Module R L]

/-- A triple `(A, dot, circ)` is a *transposed Novikov-Poisson algebra* if `(A, dot)` is a
commutative associative `R`-algebra, `(A, circ)` is a (left) Novikov `R`-algebra, and for all
`x, y, z : A`, `(x · y) ∘ z = (x · z) ∘ y` and `2 z · (x ∘ y) = (z · x) ∘ y + x ∘ (z · y)`. -/
def IsTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
    (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
    (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y))

theorem isTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsTransposedNovikovPoisson dot circ =
      (IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
        (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y))) := by rfl

theorem isTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsTransposedNovikovPoisson dot circ ↔
      IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = circ (dot x z) y) ∧
        (∀ x y z : A, (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y)) :=
  Iff.rfl

theorem IsTransposedNovikovPoisson.commAssoc {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) : IsCommAssocBilin dot := h.1

theorem IsTransposedNovikovPoisson.leftNovikov {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) : IsLeftNovikovBilin circ := h.2.1

theorem IsTransposedNovikovPoisson.mul_circ_comm {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    circ (dot x y) z = circ (dot x z) y := h.2.2.1 x y z

theorem IsTransposedNovikovPoisson.two_nsmul_dot_circ {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    (2 : ℕ) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y) := h.2.2.2 x y z

theorem IsTransposedNovikovPoisson.two_smul_dot_circ {dot circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    (2 : R) • dot z (circ x y) = circ (dot z x) y + circ x (dot z y) := by
  have h2 : (2 : R) • dot z (circ x y) = ((2 : ℕ) : R) • dot z (circ x y) := by norm_num
  rw [h2, Nat.cast_smul_eq_nsmul]
  exact h.two_nsmul_dot_circ x y z

theorem IsTransposedNovikovPoisson.dot_circ_eq_invOf_two [Invertible (2 : R)]
    {dot circ : A →ₗ[R] A →ₗ[R] A} (h : IsTransposedNovikovPoisson dot circ) (x y z : A) :
    dot z (circ x y) = ⅟(2 : R) • (circ (dot z x) y + circ x (dot z y)) := by
  rw [← h.two_smul_dot_circ x y z, invOf_smul_smul]

/-- A transposed Novikov-Poisson algebra `(A, dot, circ)` is *trivial* if either the commutative
associative multiplication `dot` is zero or the Novikov multiplication `circ` is zero. -/
def IsTrivialTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  dot = 0 ∨ circ = 0

theorem isTrivialTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsTrivialTransposedNovikovPoisson dot circ = (dot = 0 ∨ circ = 0) := by rfl

@[simp]
theorem isTrivialTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsTrivialTransposedNovikovPoisson dot circ ↔ dot = 0 ∨ circ = 0 := Iff.rfl

/-- Any Novikov multiplication `circ` with the zero commutative associative product forms a
trivial transposed Novikov-Poisson algebra. -/
theorem isTransposedNovikovPoisson_zero_left {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsLeftNovikovBilin circ) :
    IsTransposedNovikovPoisson (0 : A →ₗ[R] A →ₗ[R] A) circ :=
  ⟨isCommAssocBilin_zero, h, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Any commutative associative multiplication `dot` with the zero Novikov product forms a trivial
transposed Novikov-Poisson algebra. -/
theorem isTransposedNovikovPoisson_zero_right {dot : A →ₗ[R] A →ₗ[R] A}
    (h : IsCommAssocBilin dot) :
    IsTransposedNovikovPoisson dot (0 : A →ₗ[R] A →ₗ[R] A) :=
  ⟨h, isLeftNovikovBilin_zero, fun _ _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Bundled `R`-linear isomorphism between pairs of bilinear operations `(dot₁, circ₁)` and
`(dot₂, circ₂)`. -/
@[ext]
structure TransposedNovikovPoissonEquiv (dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A)
    (dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B) extends A ≃ₗ[R] B where
  /-- Compatibility with the first multiplication `dot`. -/
  map_dot' : ∀ x y : A, toFun (dot₁ x y) = dot₂ (toFun x) (toFun y)
  /-- Compatibility with the second multiplication `circ`. -/
  map_circ' : ∀ x y : A, toFun (circ₁ x y) = circ₂ (toFun x) (toFun y)

@[simp]
theorem TransposedNovikovPoissonEquiv.map_dot
    {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}
    (e : TransposedNovikovPoissonEquiv dot₁ circ₁ dot₂ circ₂) (x y : A) :
    e.toLinearEquiv (dot₁ x y) = dot₂ (e.toLinearEquiv x) (e.toLinearEquiv y) :=
  e.map_dot' x y

@[simp]
theorem TransposedNovikovPoissonEquiv.map_circ
    {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}
    (e : TransposedNovikovPoissonEquiv dot₁ circ₁ dot₂ circ₂) (x y : A) :
    e.toLinearEquiv (circ₁ x y) = circ₂ (e.toLinearEquiv x) (e.toLinearEquiv y) :=
  e.map_circ' x y

/-- Reflexive isomorphism of a bilinear-operation pair. -/
def TransposedNovikovPoissonEquiv.refl (dot circ : A →ₗ[R] A →ₗ[R] A) :
    TransposedNovikovPoissonEquiv dot circ dot circ where
  __ := LinearEquiv.refl R A
  map_dot' _ _ := by rfl
  map_circ' _ _ := by rfl

/-- Inverse of a `TransposedNovikovPoissonEquiv`. -/
def TransposedNovikovPoissonEquiv.symm
    {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}
    (e : TransposedNovikovPoissonEquiv dot₁ circ₁ dot₂ circ₂) :
    TransposedNovikovPoissonEquiv dot₂ circ₂ dot₁ circ₁ where
  __ := e.toLinearEquiv.symm
  map_dot' x y := e.toLinearEquiv.injective (by simp [e.map_dot])
  map_circ' x y := e.toLinearEquiv.injective (by simp [e.map_circ])

/-- Composition of two `TransposedNovikovPoissonEquiv` equivalences. -/
def TransposedNovikovPoissonEquiv.trans {C : Type*} [AddCommGroup C] [Module R C]
    {dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A} {dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B}
    {dot₃ circ₃ : C →ₗ[R] C →ₗ[R] C}
    (e₁ : TransposedNovikovPoissonEquiv dot₁ circ₁ dot₂ circ₂)
    (e₂ : TransposedNovikovPoissonEquiv dot₂ circ₂ dot₃ circ₃) :
    TransposedNovikovPoissonEquiv dot₁ circ₁ dot₃ circ₃ where
  __ := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_dot' x y := by simp [e₁.map_dot, e₂.map_dot]
  map_circ' x y := by simp [e₁.map_circ, e₂.map_circ]

/-- A pair `(dot, bracket)` of `R`-bilinear maps on `L` forms a *transposed Poisson algebra* if
`dot` is commutative associative, `bracket` is a Lie bracket, and the transposed Leibniz identity
`2 z · [x, y] = [z · x, y] + [x, z · y]` holds. -/
def IsTransposedPoissonPair (dot bracket : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
    ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) = bracket (dot z x) y + bracket x (dot z y)

theorem isTransposedPoissonPair_def (dot bracket : L →ₗ[R] L →ₗ[R] L) :
    IsTransposedPoissonPair dot bracket =
      (IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
        ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) =
          bracket (dot z x) y + bracket x (dot z y)) := by rfl

theorem isTransposedPoissonPair_iff {dot bracket : L →ₗ[R] L →ₗ[R] L} :
    IsTransposedPoissonPair dot bracket ↔
      IsCommAssocBilin dot ∧ bracket.IsLieBracket ∧
        ∀ x y z : L, (2 : ℕ) • dot z (bracket x y) =
          bracket (dot z x) y + bracket x (dot z y) := Iff.rfl

/-- Bridge to canonical `LinearMap.IsTransposedPoissonBracket` on any `NonUnitalCommRing`. -/
@[simp]
theorem isTransposedPoissonPair_mul_iff {C : Type*} [NonUnitalCommRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] {B : C →ₗ[R] C →ₗ[R] C} :
    IsTransposedPoissonPair (LinearMap.mul R C) B ↔ B.IsTransposedPoissonBracket := by
  rw [isTransposedPoissonPair_iff, LinearMap.isTransposedPoissonBracket_iff,
    LinearMap.isTransposedLeibniz_iff]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨isCommAssocBilin_mul, h1, h2⟩⟩

/-- Transport an `R`-bilinear map across `LinearMap.toBilinAlg dot`. -/
def bilinAlgTransport (dot op : L →ₗ[R] L →ₗ[R] L) :
    LinearMap.BilinAlg dot →ₗ[R] LinearMap.BilinAlg dot →ₗ[R] LinearMap.BilinAlg dot :=
  LinearMap.mk₂ R (fun x y ↦ LinearMap.toBilinAlg dot (op x.val y.val))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

@[simp]
theorem bilinAlgTransport_apply_val (dot op : L →ₗ[R] L →ₗ[R] L)
    (x y : LinearMap.BilinAlg dot) :
    (bilinAlgTransport dot op x y).val = op x.val y.val := by rfl

/-- `IsTransposedPoissonPair dot bracket` holds iff `dot` is commutative associative and the
transported bracket on `LinearMap.BilinAlg dot` satisfies `LinearMap.IsTransposedPoissonBracket`. -/
theorem isTransposedPoissonPair_iff_bilinAlg {dot bracket : L →ₗ[R] L →ₗ[R] L}
    (hdot : IsCommAssocBilin dot) :
    IsTransposedPoissonPair dot bracket ↔
      @LinearMap.IsTransposedPoissonBracket R (LinearMap.BilinAlg dot) _
        hdot.nonUnitalCommRing _ (bilinAlgTransport dot bracket) := by
  let _ : NonUnitalCommRing (LinearMap.BilinAlg dot) := hdot.nonUnitalCommRing
  constructor
  · rintro ⟨_, ⟨hself, hjac⟩, htl⟩
    refine ⟨⟨fun x ↦ LinearMap.BilinAlg.ext (hself x.val), fun x y z ↦
      LinearMap.BilinAlg.ext (hjac x.val y.val z.val)⟩, fun x y z ↦
      LinearMap.BilinAlg.ext (htl x.val y.val z.val)⟩
  · rintro ⟨⟨hself, hjac⟩, htl⟩
    refine ⟨hdot, ⟨fun x ↦ congrArg LinearMap.BilinAlg.val (hself ⟨x⟩),
      fun x y z ↦ congrArg LinearMap.BilinAlg.val (hjac ⟨x⟩ ⟨y⟩ ⟨z⟩)⟩,
      fun x y z ↦ congrArg LinearMap.BilinAlg.val (htl ⟨x⟩ ⟨y⟩ ⟨z⟩)⟩

/-- A triple `(B, dot, diam)` is a *right differential Novikov-Poisson algebra* if `(B, dot)` is
commutative associative, `(B, diam)` is right Novikov, `(a ⋄ b) · c = a ⋄ (b · c)`, and
`(a · b) ⋄ c = (a ⋄ c) · b + a · (b ⋄ c)`. -/
def IsRightDiffNovikovPoisson (dot diam : B →ₗ[R] B →ₗ[R] B) : Prop :=
  IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
    (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
    (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c))

theorem isRightDiffNovikovPoisson_def (dot diam : B →ₗ[R] B →ₗ[R] B) :
    IsRightDiffNovikovPoisson dot diam =
      (IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
        (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
        (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c))) := by rfl

theorem isRightDiffNovikovPoisson_iff {dot diam : B →ₗ[R] B →ₗ[R] B} :
    IsRightDiffNovikovPoisson dot diam ↔
      IsCommAssocBilin dot ∧ IsRightNovikovBilin diam ∧
        (∀ a b c : B, dot (diam a b) c = diam a (dot b c)) ∧
        (∀ a b c : B, diam (dot a b) c = dot (diam a c) b + dot a (diam b c)) := Iff.rfl

/-- A triple `(A, dot, circ)` is a *differential Novikov-Poisson algebra* if `(A, dot, circ.flip)`
is a right differential Novikov-Poisson algebra. -/
def IsDiffNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
    (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
    (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b))

theorem isDiffNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsDiffNovikovPoisson dot circ =
      (IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
        (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b))) := by rfl

theorem isDiffNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsDiffNovikovPoisson dot circ ↔
      IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ a b c : A, dot (circ b a) c = circ (dot b c) a) ∧
        (∀ a b c : A, circ c (dot a b) = dot (circ c a) b + dot a (circ c b)) := Iff.rfl

/-- A triple `(A, dot, circ)` is a *Novikov-Poisson algebra* if `(A, dot)` is commutative
associative, `(A, circ)` is left Novikov, `(x · y) ∘ z = x · (y ∘ z)`, and
`(x ∘ y) · z - (y ∘ x) · z = x ∘ (y · z) - y ∘ (x · z)`. -/
def IsNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
    (∀ x y z : A, circ (dot x y) z = dot x (circ y z)) ∧
    (∀ x y z : A, dot (circ x y) z - dot (circ y x) z = circ x (dot y z) - circ y (dot x z))

theorem isNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsNovikovPoisson dot circ =
      (IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = dot x (circ y z)) ∧
        (∀ x y z : A, dot (circ x y) z - dot (circ y x) z =
          circ x (dot y z) - circ y (dot x z))) := by rfl

theorem isNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsNovikovPoisson dot circ ↔
      IsCommAssocBilin dot ∧ IsLeftNovikovBilin circ ∧
        (∀ x y z : A, circ (dot x y) z = dot x (circ y z)) ∧
        (∀ x y z : A, dot (circ x y) z - dot (circ y x) z =
          circ x (dot y z) - circ y (dot x z)) := Iff.rfl

/-- Centroid predicate for an arbitrary `R`-bilinear multiplication `op` on `A`. -/
def IsBilinCentroid (op : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y

theorem isBilinCentroid_def (op : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) :
    IsBilinCentroid op φ = (∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y) := by rfl

theorem isBilinCentroid_iff {op : A →ₗ[R] A →ₗ[R] A} {φ : A →ₗ[R] A} :
    IsBilinCentroid op φ ↔ ∀ x y : A, φ (op x y) = op x (φ y) ∧ φ (op x y) = op (φ x) y :=
  Iff.rfl

@[simp]
theorem isBilinCentroid_mul_iff {C : Type*} [NonUnitalNonAssocRing C] [Module R C]
    [IsScalarTower R C C] [SMulCommClass R C C] {φ : C →ₗ[R] C} :
    IsBilinCentroid (LinearMap.mul R C) φ ↔ NonAssocRing.IsCentroidMap φ := by
  simp [isBilinCentroid_iff, NonAssocRing.isCentroidMap_iff, and_comm]

end CoreAlgebras

/-! ### 3. Tensor-product operations, Laurent affinization, Kantor products, and deformations -/

section TensorAndConstructions

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Tensor product of two `R`-bilinear operations
`(x₁ ⊗ₜ x₂, y₁ ⊗ₜ y₂) ↦ op₁ x₁ y₁ ⊗ₜ op₂ x₂ y₂`. -/
noncomputable def tensorBilin (op₁ : A →ₗ[R] A →ₗ[R] A) (op₂ : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id R) A B A B).compl₁₂ op₁ op₂)

theorem tensorBilin_def (op₁ : A →ₗ[R] A →ₗ[R] A) (op₂ : B →ₗ[R] B →ₗ[R] B) :
    tensorBilin op₁ op₂ =
      TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id R) A B A B).compl₁₂ op₁ op₂) :=
  by rfl

@[simp]
theorem tensorBilin_tmul (op₁ : A →ₗ[R] A →ₗ[R] A) (op₂ : B →ₗ[R] B →ₗ[R] B)
    (x y : A) (a b : B) :
    tensorBilin op₁ op₂ (x ⊗ₜ[R] a) (y ⊗ₜ[R] b) = op₁ x y ⊗ₜ[R] op₂ a b := by rfl

/-- Skew-symmetrized tensor bracket `[x ⊗ a, y ⊗ b] = (x ∘ y) ⊗ (a ⋄ b) - (y ∘ x) ⊗ (b ⋄ a)`. -/
noncomputable def tensorLieBracket (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  (tensorBilin circ diam).commBracket

theorem tensorLieBracket_def (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B) :
    tensorLieBracket circ diam = (tensorBilin circ diam).commBracket := by rfl

@[simp]
theorem tensorLieBracket_tmul (circ : A →ₗ[R] A →ₗ[R] A) (diam : B →ₗ[R] B →ₗ[R] B)
    (x y : A) (a b : B) :
    tensorLieBracket circ diam (x ⊗ₜ[R] a) (y ⊗ₜ[R] b) =
      circ x y ⊗ₜ[R] diam a b - circ y x ⊗ₜ[R] diam b a := by rfl

/-- Right Novikov multiplication `a ⋄ b := D(a) · b` induced by a derivation `D` on a
commutative associative `R`-algebra. -/
def rightDiffMulOfDerivation {C : Type*} [CommRing C] [Algebra R C] (D : Derivation R C C) :
    C →ₗ[R] C →ₗ[R] C :=
  (LinearMap.mul R C).comp D.toLinearMap

theorem rightDiffMulOfDerivation_def {C : Type*} [CommRing C] [Algebra R C]
    (D : Derivation R C C) :
    rightDiffMulOfDerivation D = (LinearMap.mul R C).comp D.toLinearMap := by rfl

@[simp]
theorem rightDiffMulOfDerivation_apply {C : Type*} [CommRing C] [Algebra R C]
    (D : Derivation R C C) (a b : C) :
    rightDiffMulOfDerivation D a b = D a * b := by rfl

variable (R) in
/-- Canonical right differential Novikov multiplication `f ⋄ g = (df/dt) * g` on `R[T;T⁻¹]`. -/
noncomputable def laurentRightDiffMul :
    R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] →ₗ[R] R[T;T⁻¹] :=
  rightDiffMulOfDerivation (LaurentPolynomial.derivative' (R := R))

variable (R) in
theorem laurentRightDiffMul_def :
    laurentRightDiffMul R =
      rightDiffMulOfDerivation (LaurentPolynomial.derivative' (R := R)) := by rfl

@[simp]
theorem laurentRightDiffMul_apply (f g : R[T;T⁻¹]) :
    laurentRightDiffMul R f g = LaurentPolynomial.derivative f * g := by
  rw [laurentRightDiffMul_def, rightDiffMulOfDerivation_apply, LaurentPolynomial.derivative'_apply]

theorem laurentRightDiffMul_T (m n : ℤ) :
    laurentRightDiffMul R (T m) (T n) = m • (T (m + n - 1) : R[T;T⁻¹]) := by
  rw [laurentRightDiffMul_apply, LaurentPolynomial.derivative_T, mul_assoc, ← T_add,
    sub_add_eq_add_sub, zsmul_eq_mul]

/-- Affinized commutative multiplication `(x t^m) · (y t^n) = (x · y) t^{m+n}` on
`A ⊗[R] R[T;T⁻¹]`. -/
noncomputable def laurentDot (dot : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) :=
  tensorBilin dot (LinearMap.mul R R[T;T⁻¹])

theorem laurentDot_def (dot : A →ₗ[R] A →ₗ[R] A) :
    laurentDot dot = tensorBilin dot (LinearMap.mul R R[T;T⁻¹]) := by rfl

@[simp]
theorem laurentDot_tmul (dot : A →ₗ[R] A →ₗ[R] A) (x y : A) (f g : R[T;T⁻¹]) :
    laurentDot dot (x ⊗ₜ[R] f) (y ⊗ₜ[R] g) = dot x y ⊗ₜ[R] (f * g) := by rfl

theorem laurentDot_tmul_T (dot : A →ₗ[R] A →ₗ[R] A) (x y : A) (m n : ℤ) :
    laurentDot dot (x ⊗ₜ[R] (T m : R[T;T⁻¹])) (y ⊗ₜ[R] T n) = dot x y ⊗ₜ[R] T (m + n) := by
  rw [laurentDot_tmul, T_add]

/-- Balinsky–Novikov affinized bracket `[x t^m, y t^n] = m (x ∘ y) t^{m+n-1} - n (y ∘ x) t^{m+n-1}`
on `A ⊗[R] R[T;T⁻¹]`. -/
noncomputable def laurentNovikovBracket (circ : A →ₗ[R] A →ₗ[R] A) :
    (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) →ₗ[R] (A ⊗[R] R[T;T⁻¹]) :=
  tensorLieBracket circ (laurentRightDiffMul R)

theorem laurentNovikovBracket_def (circ : A →ₗ[R] A →ₗ[R] A) :
    laurentNovikovBracket circ = tensorLieBracket circ (laurentRightDiffMul R) := by rfl

@[simp]
theorem laurentNovikovBracket_tmul_T (circ : A →ₗ[R] A →ₗ[R] A) (x y : A) (m n : ℤ) :
    laurentNovikovBracket circ (x ⊗ₜ[R] (T m : R[T;T⁻¹])) (y ⊗ₜ[R] T n) =
      (m • circ x y - n • circ y x) ⊗ₜ[R] T (m + n - 1) := by
  rw [laurentNovikovBracket_def, tensorLieBracket_tmul, laurentRightDiffMul_T,
    laurentRightDiffMul_T, add_comm n m, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
    ← TensorProduct.sub_tmul]

/-- Tensor Novikov multiplication `(a₁ ⊗ a₂) ∘ (b₁ ⊗ b₂) = (a₁ ·₁ b₁) ⊗ (a₂ ∘₂ b₂) +
(a₁ ∘₁ b₁) ⊗ (a₂ ·₂ b₂)` on `A ⊗[R] B`. -/
noncomputable def tensorCirc (dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A) (dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  tensorBilin dot₁ circ₂ + tensorBilin circ₁ dot₂

theorem tensorCirc_def (dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A) (dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B) :
    tensorCirc dot₁ circ₁ dot₂ circ₂ = tensorBilin dot₁ circ₂ + tensorBilin circ₁ dot₂ := by rfl

@[simp]
theorem tensorCirc_tmul (dot₁ circ₁ : A →ₗ[R] A →ₗ[R] A) (dot₂ circ₂ : B →ₗ[R] B →ₗ[R] B)
    (a₁ b₁ : A) (a₂ b₂ : B) :
    tensorCirc dot₁ circ₁ dot₂ circ₂ (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) =
      dot₁ a₁ b₁ ⊗ₜ[R] circ₂ a₂ b₂ + circ₁ a₁ b₁ ⊗ₜ[R] dot₂ a₂ b₂ := by rfl

/-- Derivation-twisted Novikov commutator `[x, y]_D = D(x) ∘ y - D(y) ∘ x`. -/
def derivationNovikovBracket (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    A →ₗ[R] A →ₗ[R] A :=
  (circ.comp D).commBracket

theorem derivationNovikovBracket_def (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) :
    derivationNovikovBracket circ D = (circ.comp D).commBracket := by rfl

@[simp]
theorem derivationNovikovBracket_apply (circ : A →ₗ[R] A →ₗ[R] A) (D : A →ₗ[R] A) (x y : A) :
    derivationNovikovBracket circ D x y = circ (D x) y - circ (D y) x := by rfl

/-- Centroid-induced Novikov product `x ∘ y := x · φ(y)` on `(A, dot)`. -/
def centroidNovikovMul (dot : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ dot x (φ y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem centroidNovikovMul_def (dot : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) :
    centroidNovikovMul dot φ = LinearMap.mk₂ R (fun x y ↦ dot x (φ y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) :=
  by rfl

@[simp]
theorem centroidNovikovMul_apply (dot : A →ₗ[R] A →ₗ[R] A) (φ : A →ₗ[R] A) (x y : A) :
    centroidNovikovMul dot φ x y = dot x (φ y) := by rfl

/-- Left Kantor product `[op₁, op₂]_u (x, y) = op₁ u (op₂ x y) - op₂ (op₁ u x) y -
op₂ x (op₁ u y)` of two bilinear operations at a fixed element `u : A`. -/
def leftKantorProduct (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u : A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y))
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_sub])
    (fun _ _ _ ↦ by simp; abel)
    (fun _ _ _ ↦ by simp [smul_sub])

theorem leftKantorProduct_def (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u : A) :
    leftKantorProduct op₁ op₂ u =
      LinearMap.mk₂ R (fun x y ↦ op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y))
        (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub])
        (fun _ _ _ ↦ by simp; abel) (fun _ _ _ ↦ by simp [smul_sub]) := by rfl

@[simp]
theorem leftKantorProduct_apply (op₁ op₂ : A →ₗ[R] A →ₗ[R] A) (u x y : A) :
    leftKantorProduct op₁ op₂ u x y = op₁ u (op₂ x y) - op₂ (op₁ u x) y - op₂ x (op₁ u y) := by rfl

/-- Element-rescaled bilinear product `(x, y) ↦ dot p (op x y)` on `(A, dot)`. -/
def rescaleBilin (dot op : A →ₗ[R] A →ₗ[R] A) (p : A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun x y ↦ dot p (op x y))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem rescaleBilin_def (dot op : A →ₗ[R] A →ₗ[R] A) (p : A) :
    rescaleBilin dot op p = LinearMap.mk₂ R (fun x y ↦ dot p (op x y))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) :=
  by rfl

@[simp]
theorem rescaleBilin_apply (dot op : A →ₗ[R] A →ₗ[R] A) (p x y : A) :
    rescaleBilin dot op p x y = dot p (op x y) := by rfl

/-- Linear deformation `x ∘_q y = x ∘ y + q · (x · y)` of `circ` by `dot` at `q : A`. -/
def deformCirc (dot circ : A →ₗ[R] A →ₗ[R] A) (q : A) : A →ₗ[R] A →ₗ[R] A :=
  circ + rescaleBilin dot dot q

theorem deformCirc_def (dot circ : A →ₗ[R] A →ₗ[R] A) (q : A) :
    deformCirc dot circ q = circ + rescaleBilin dot dot q := by rfl

@[simp]
theorem deformCirc_apply (dot circ : A →ₗ[R] A →ₗ[R] A) (q x y : A) :
    deformCirc dot circ q x y = circ x y + dot q (dot x y) := by rfl

end TensorAndConstructions

/-! ### 4. Half-derivations, Hom-Novikov algebras, and subset annihilators -/

section HalfDerivationsAndAnnihilators

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- An `R`-linear endomorphism `φ : A →ₗ[R] A` is a $\frac{1}{2}$-derivation of `(A, *)` if
`2 φ(x * y) = φ(x) * y + x * φ(y)` for all `x, y : A`. -/
def IsHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y

theorem isHalfDerivation_def (φ : A →ₗ[R] A) :
    IsHalfDerivation φ = ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y := by rfl

theorem isHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ ∀ x y : A, (2 : ℕ) • φ (x * y) = φ x * y + x * φ y := Iff.rfl

theorem isHalfDerivation_iff_two_smul {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ ∀ x y : A, (2 : R) • φ (x * y) = φ x * y + x * φ y := by
  have h2 : ((2 : ℕ) : R) = (2 : R) := by norm_num
  simp only [isHalfDerivation_iff, ← Nat.cast_smul_eq_nsmul R 2, h2]

/-- Bridge between `IsHalfDerivation` and canonical `NonAssocRing.IsDeltaDerivation` at `⅟2`. -/
theorem isHalfDerivation_iff_isDeltaDerivation_invOf [Invertible (2 : R)] {φ : A →ₗ[R] A} :
    IsHalfDerivation φ ↔ NonAssocRing.IsDeltaDerivation (⅟(2 : R)) φ := by
  rw [isHalfDerivation_iff_two_smul, NonAssocRing.isDeltaDerivation_iff]
  constructor
  · intro h x y
    rw [← h x y, invOf_smul_smul]
  · intro h x y
    rw [h x y, smul_invOf_smul]

/-- Bridge between `IsHalfDerivation` and `NonAssocRing.IsDeltaDerivation (2⁻¹ : k)` over a field
of characteristic not `2`. -/
theorem isHalfDerivation_iff_isDeltaDerivation_inv {k B : Type*} [Field k]
    [NonUnitalNonAssocRing B] [Module k B] (h2 : (2 : k) ≠ 0) {φ : B →ₗ[k] B} :
    IsHalfDerivation φ ↔ NonAssocRing.IsDeltaDerivation (2⁻¹ : k) φ := by
  let _ : Invertible (2 : k) := invertibleOfNonzero h2
  simpa [invOf_eq_inv] using isHalfDerivation_iff_isDeltaDerivation_invOf (R := k) (φ := φ)

/-- Following Ferreira–Kaygorodov–Lopatkin and Remark 3.2 of the source paper, a
$\frac{1}{2}$-derivation `φ` is *trivial* if it is a scalar multiple `α • LinearMap.id` of the
identity map. -/
def IsTrivialHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  ∃ α : R, φ = α • LinearMap.id

theorem isTrivialHalfDerivation_def (φ : A →ₗ[R] A) :
    IsTrivialHalfDerivation φ = (∃ α : R, φ = α • LinearMap.id) := by rfl

@[simp]
theorem isTrivialHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsTrivialHalfDerivation φ ↔ ∃ α : R, φ = α • LinearMap.id := Iff.rfl

/-- An endomorphism `φ` is a *nontrivial* $\frac{1}{2}$-derivation if it is a
$\frac{1}{2}$-derivation and is not a scalar multiple of the identity. -/
def IsNontrivialHalfDerivation (φ : A →ₗ[R] A) : Prop :=
  IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ

theorem isNontrivialHalfDerivation_def (φ : A →ₗ[R] A) :
    IsNontrivialHalfDerivation φ = (IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ) := by rfl

theorem isNontrivialHalfDerivation_iff {φ : A →ₗ[R] A} :
    IsNontrivialHalfDerivation φ ↔ IsHalfDerivation φ ∧ ¬ IsTrivialHalfDerivation φ := Iff.rfl

/-- A triple `(A, circ, α)` is a *Hom-Novikov algebra* if `α` is an algebra endomorphism of
`(A, circ)` satisfying `(x ∘ y) ∘ α(z) - α(x) ∘ (y ∘ z) = (y ∘ x) ∘ α(z) - α(y) ∘ (x ∘ z)` and
`(x ∘ y) ∘ α(z) = (x ∘ z) ∘ α(y)`. -/
def IsHomNovikovBilin {M : Type*} [AddCommGroup M] [Module R M]
    (circ : M →ₗ[R] M →ₗ[R] M) (α : M →ₗ[R] M) : Prop :=
  (∀ x y : M, α (circ x y) = circ (α x) (α y)) ∧
    (∀ x y z : M, circ (circ x y) (α z) - circ (α x) (circ y z) =
      circ (circ y x) (α z) - circ (α y) (circ x z)) ∧
    (∀ x y z : M, circ (circ x y) (α z) = circ (circ x z) (α y))

theorem isHomNovikovBilin_def {M : Type*} [AddCommGroup M] [Module R M]
    (circ : M →ₗ[R] M →ₗ[R] M) (α : M →ₗ[R] M) :
    IsHomNovikovBilin circ α =
      ((∀ x y : M, α (circ x y) = circ (α x) (α y)) ∧
        (∀ x y z : M, circ (circ x y) (α z) - circ (α x) (circ y z) =
          circ (circ y x) (α z) - circ (α y) (circ x z)) ∧
        (∀ x y z : M, circ (circ x y) (α z) = circ (circ x z) (α y))) := by rfl

theorem isHomNovikovBilin_iff {M : Type*} [AddCommGroup M] [Module R M]
    {circ : M →ₗ[R] M →ₗ[R] M} {α : M →ₗ[R] M} :
    IsHomNovikovBilin circ α ↔
      (∀ x y : M, α (circ x y) = circ (α x) (α y)) ∧
        (∀ x y z : M, circ (circ x y) (α z) - circ (α x) (circ y z) =
          circ (circ y x) (α z) - circ (α y) (circ x z)) ∧
        (∀ x y z : M, circ (circ x y) (α z) = circ (circ x z) (α y)) := Iff.rfl

/-- Hom-Novikov predicate on a canonical non-unital `R`-algebra `(A, *)`. -/
def IsHomNovikov (α : A →ₗ[R] A) : Prop :=
  (∀ x y : A, α (x * y) = α x * α y) ∧
    (∀ x y z : A, (x * y) * α z - α x * (y * z) = (y * x) * α z - α y * (x * z)) ∧
    (∀ x y z : A, (x * y) * α z = (x * z) * α y)

theorem isHomNovikov_def (α : A →ₗ[R] A) :
    IsHomNovikov α =
      ((∀ x y : A, α (x * y) = α x * α y) ∧
        (∀ x y z : A, (x * y) * α z - α x * (y * z) = (y * x) * α z - α y * (x * z)) ∧
        (∀ x y z : A, (x * y) * α z = (x * z) * α y)) := by rfl

theorem isHomNovikov_iff {α : A →ₗ[R] A} :
    IsHomNovikov α ↔
      (∀ x y : A, α (x * y) = α x * α y) ∧
        (∀ x y z : A, (x * y) * α z - α x * (y * z) = (y * x) * α z - α y * (x * z)) ∧
        (∀ x y z : A, (x * y) * α z = (x * z) * α y) := Iff.rfl

@[simp]
theorem isHomNovikovBilin_mul_iff [IsScalarTower R A A] [SMulCommClass R A A] {α : A →ₗ[R] A} :
    IsHomNovikovBilin (LinearMap.mul R A) α ↔ IsHomNovikov α := Iff.rfl

end HalfDerivationsAndAnnihilators

section Annihilators

variable {R A : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]

variable (R) in
/-- Left annihilator submodule `Ann_L(S) = {a ∈ A | ∀ s ∈ S, a * s = 0}` of a subset `S ⊆ A`. -/
def leftAnnihilatorSubmodule [IsScalarTower R A A] (S : Set A) : Submodule R A where
  carrier := {a : A | ∀ s ∈ S, a * s = 0}
  zero_mem' _ _ := zero_mul _
  add_mem' ha hb s hs := by rw [add_mul, ha s hs, hb s hs, add_zero]
  smul_mem' r a ha s hs := by rw [smul_mul_assoc, ha s hs, smul_zero]

@[simp]
theorem mem_leftAnnihilatorSubmodule_iff [IsScalarTower R A A]
    {S : Set A} {a : A} :
    a ∈ leftAnnihilatorSubmodule R S ↔ ∀ s ∈ S, a * s = 0 := Iff.rfl

variable (R) in
/-- Right annihilator submodule `Ann_R(S) = {a ∈ A | ∀ s ∈ S, s * a = 0}` of a subset `S ⊆ A`. -/
def rightAnnihilatorSubmodule [SMulCommClass R A A] (S : Set A) : Submodule R A where
  carrier := {a : A | ∀ s ∈ S, s * a = 0}
  zero_mem' _ _ := mul_zero _
  add_mem' ha hb s hs := by rw [mul_add, ha s hs, hb s hs, add_zero]
  smul_mem' r a ha s hs := by rw [mul_smul_comm, ha s hs, smul_zero]

@[simp]
theorem mem_rightAnnihilatorSubmodule_iff [SMulCommClass R A A]
    {S : Set A} {a : A} :
    a ∈ rightAnnihilatorSubmodule R S ↔ ∀ s ∈ S, s * a = 0 := Iff.rfl

variable (R) in
/-- Two-sided annihilator submodule `Ann_A(S) = Ann_L(S) ⊓ Ann_R(S)` of a subset `S ⊆ A`. -/
def annihilatorSubmodule [SMulCommClass R A A] [IsScalarTower R A A] (S : Set A) :
    Submodule R A :=
  leftAnnihilatorSubmodule R S ⊓ rightAnnihilatorSubmodule R S

theorem annihilatorSubmodule_def [SMulCommClass R A A] [IsScalarTower R A A] (S : Set A) :
    annihilatorSubmodule R S =
      leftAnnihilatorSubmodule R S ⊓ rightAnnihilatorSubmodule R S := by rfl

@[simp]
theorem mem_annihilatorSubmodule_iff [SMulCommClass R A A] [IsScalarTower R A A]
    {S : Set A} {a : A} :
    a ∈ annihilatorSubmodule R S ↔ (∀ s ∈ S, a * s = 0) ∧ (∀ s ∈ S, s * a = 0) := Iff.rfl

/-- Bridge to canonical `NonAssocAlgebra.annihilator R A` when `S = Set.univ`. -/
@[simp]
theorem annihilatorSubmodule_univ [SMulCommClass R A A] [IsScalarTower R A A] :
    annihilatorSubmodule R (Set.univ : Set A) = NonAssocAlgebra.annihilator R A := by
  ext a
  simp [NonAssocAlgebra.mem_annihilator_iff, forall_and]

end Annihilators

/-! ### 5. Ideals, simplicity, and transposed quasi-ideals -/

section SimpleAndQuasiIdeals

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Two-sided ideal predicate for an `R`-bilinear multiplication `op` on `A`. -/
def IsIdealBilin (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  (∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I)

theorem isIdealBilin_def (op : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsIdealBilin op I = ((∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I)) := by rfl

theorem isIdealBilin_iff {op : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsIdealBilin op I ↔ (∀ a : A, ∀ x ∈ I, op a x ∈ I) ∧ (∀ x ∈ I, ∀ a : A, op x a ∈ I) :=
  Iff.rfl

@[simp]
theorem isIdealBilin_mul_iff {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] {I : Submodule R N} :
    IsIdealBilin (LinearMap.mul R N) I ↔ NonAssocAlgebra.IsTwoSidedIdealSubmodule R I := by
  simp [isIdealBilin_iff, NonAssocAlgebra.isTwoSidedIdealSubmodule_iff,
    NonAssocAlgebra.isLeftIdealSubmodule_iff, NonAssocAlgebra.isRightIdealSubmodule_iff]

/-- Square submodule `span_R {op x y | x, y ∈ A}` of an `R`-bilinear operation `op`. -/
def bilinSquareSubmodule (op : A →ₗ[R] A →ₗ[R] A) : Submodule R A :=
  Submodule.span R {z : A | ∃ x y : A, z = op x y}

theorem bilinSquareSubmodule_def (op : A →ₗ[R] A →ₗ[R] A) :
    bilinSquareSubmodule op = Submodule.span R {z : A | ∃ x y : A, z = op x y} := by rfl

theorem apply_mem_bilinSquareSubmodule (op : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    op x y ∈ bilinSquareSubmodule op :=
  Submodule.subset_span ⟨x, y, rfl⟩

@[simp]
theorem bilinSquareSubmodule_mul {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] :
    bilinSquareSubmodule (LinearMap.mul R N) = NonAssocAlgebra.squareSubmodule R N := by
  rw [bilinSquareSubmodule_def, NonAssocAlgebra.squareSubmodule_def,
    NonAssocAlgebra.mulSubmodule_def]
  congr 1; ext z; simp

/-- Simplicity of an `R`-bilinear operation `op`: nonzero multiplication and no ideals other than
`⊥` and `⊤`. -/
def IsSimpleBilin (op : A →ₗ[R] A →ₗ[R] A) : Prop :=
  op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤

theorem isSimpleBilin_def (op : A →ₗ[R] A →ₗ[R] A) :
    IsSimpleBilin op = (op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤) := by rfl

theorem isSimpleBilin_iff {op : A →ₗ[R] A →ₗ[R] A} :
    IsSimpleBilin op ↔ op ≠ 0 ∧ ∀ I : Submodule R A, IsIdealBilin op I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

@[simp]
theorem isSimpleBilin_mul_iff {N : Type*} [NonUnitalNonAssocRing N] [Module R N]
    [IsScalarTower R N N] [SMulCommClass R N N] :
    IsSimpleBilin (LinearMap.mul R N) ↔ NonAssocAlgebra.IsSimple R N := by
  rw [isSimpleBilin_iff, NonAssocAlgebra.isSimple_iff]
  refine and_congr ?_ (forall_congr' fun I ↦ by rw [isIdealBilin_mul_iff])
  constructor
  · intro hne
    by_contra hz
    rw [NonAssocAlgebra.isNonZeroMul_iff] at hz
    push Not at hz
    apply hne
    ext x y
    exact hz x y
  · rintro ⟨x, y, hxy⟩ hzero
    exact hxy (by simpa using LinearMap.congr_fun (LinearMap.congr_fun hzero x) y)

/-- An *ideal* of a transposed Novikov-Poisson algebra `(A, dot, circ)` is an `R`-submodule `I`
that is a two-sided ideal of both `(A, dot)` and `(A, circ)`. -/
def IsTransposedNovikovPoissonIdeal (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  IsIdealBilin dot I ∧ IsIdealBilin circ I

theorem isTransposedNovikovPoissonIdeal_def (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTransposedNovikovPoissonIdeal dot circ I =
      (IsIdealBilin dot I ∧ IsIdealBilin circ I) := by rfl

theorem isTransposedNovikovPoissonIdeal_iff {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsTransposedNovikovPoissonIdeal dot circ I ↔ IsIdealBilin dot I ∧ IsIdealBilin circ I :=
  Iff.rfl

/-- A transposed Novikov-Poisson algebra `(A, dot, circ)` is *simple* if it is a nontrivial
transposed Novikov-Poisson algebra (`dot ≠ 0` and `circ ≠ 0`) and its only ideals are `⊥` and
`⊤`. -/
def IsSimpleTransposedNovikovPoisson (dot circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
    ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤

theorem isSimpleTransposedNovikovPoisson_def (dot circ : A →ₗ[R] A →ₗ[R] A) :
    IsSimpleTransposedNovikovPoisson dot circ =
      (IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
        ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤) := by rfl

theorem isSimpleTransposedNovikovPoisson_iff {dot circ : A →ₗ[R] A →ₗ[R] A} :
    IsSimpleTransposedNovikovPoisson dot circ ↔
      IsTransposedNovikovPoisson dot circ ∧ ¬ IsTrivialTransposedNovikovPoisson dot circ ∧
        ∀ I : Submodule R A, IsTransposedNovikovPoissonIdeal dot circ I → I = ⊥ ∨ I = ⊤ :=
  Iff.rfl

/-- A *transposed quasi-ideal* of `(A, dot, circ)` is a nontrivial submodule `I` (`I ≠ ⊥`,
`I ≠ ⊤`) that is an ideal of `(A, circ)` and satisfies `(A · I) ∘ A ⊆ I` and `A ∘ (A · I) ⊆ I`. -/
def IsTransposedQuasiIdeal (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
    (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
    (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I)

theorem isTransposedQuasiIdeal_def (dot circ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTransposedQuasiIdeal dot circ I =
      (I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
        (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
        (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I)) := by rfl

theorem isTransposedQuasiIdeal_iff {dot circ : A →ₗ[R] A →ₗ[R] A} {I : Submodule R A} :
    IsTransposedQuasiIdeal dot circ I ↔
      I ≠ ⊥ ∧ I ≠ ⊤ ∧ IsIdealBilin circ I ∧
        (∀ a : A, ∀ x ∈ I, ∀ b : A, circ (dot a x) b ∈ I) ∧
        (∀ b a : A, ∀ x ∈ I, circ b (dot a x) ∈ I) := Iff.rfl

end SimpleAndQuasiIdeals

end Papers.arxiv_2602_12519
