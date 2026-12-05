module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengyang Lu, Yanyong Hong, "Jacobi
   algebras and Jacobi Novikov-Poisson algebras", arXiv:2602.12516,
   https://arxiv.org/abs/2602.12516. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2602_12516/README.md.
-/

public import PaperLib.Algebra.NonAssoc.Novikov
public import PaperLib.Algebra.TransposedPoisson.Basic
public import PaperLib.Geometry.Manifold.JacobiManifold.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.TensorProduct.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Core Definitions for Jacobi Novikov-Poisson Algebras

This module defines Novikov, right Novikov, differential Novikov-Poisson, Jacobi Novikov-Poisson,
right Jacobi Novikov-Poisson, quadratic Jacobi Novikov-Poisson, and Frobenius Jacobi algebra
predicates on `R`-bilinear maps `A →ₗ[R] A →ₗ[R] A` over a commutative `R`-algebra `A`,
interoperating with `LinearMap.IsJacobiBracket`, `LinearMap.IsPoissonBracket`,
`LinearMap.IsTransposedPoissonBracket`, `LeftNovikovAlgebra`, `RightNovikovAlgebra`,
`LinearMap.BilinForm`, and `LinearMap.IsFrobeniusFunctional`.

We also establish the fundamental structural characterization of Jacobi Novikov-Poisson algebras
(`isJacobiNovikovPoisson_iff_exists_derivation_and_shift`): a bilinear product `∘` on a unital
commutative associative algebra `(A, ·)` makes `(A, ·, ∘)` a Jacobi Novikov-Poisson algebra if and
only if `a ∘ b = a * P b + ξ * a * b` for a unique derivation `P : Derivation R A A` and shift
element `ξ : A`.

## Main declarations

- `IsNovikov`, `IsRightNovikov`, `IsSimpleBilin`: bilinear Novikov and simplicity predicates with
  bridges to `LeftNovikovRing`/`RightNovikovRing` via `LinearMap.BilinAlg`.
- `IsDiffNovikovPoisson`, `IsJacobiNovikovPoisson`, `IsRightJacobiNovikovPoisson`,
  `IsUnitalAdmissibleDiff`: core Novikov-Poisson structures and admissible differential algebras.
- `IsJacobiNovikovPoissonHom`, `JacobiNovikovPoissonEquiv`, `QuadraticJacobiNovikovPoissonEquiv`:
  homomorphisms and isomorphisms of (quadratic) Jacobi Novikov-Poisson algebras.
- `derivationJNPA`, `shiftMul`, `kantorProduct`, `rightConformalDeform`, `admissibleDeform`,
  `tensorJacobiBracket`: canonical algebraic constructions and evaluation APIs.
- `derivationOfJNPA`, `shiftOfJNPA`, `isJacobiNovikovPoisson_iff_exists_derivation_and_shift`:
  structural decomposition of every Jacobi Novikov-Poisson product into `(P, ξ)`.
- `isDiffNovikovPoisson_derivationJNPA`, `IsDiffNovikovPoisson.isJacobiNovikovPoisson`,
  `isDiffNovikovPoisson_iff_isJacobiNovikovPoisson_apply_one`,
  `isJacobiNovikovPoisson_admissibleDeform`: Remark 2.2, Remark 2.4, and Proposition 2.5.
- `IsIntegral`, `IsNondegenerateIntegral`, `IsJNPAInvariantBilinForm`, `IsQuadraticJNPA`,
  `IsQuadraticRightJNPA`, `IsFrobeniusJacobiAlgebra`: core bilinear-form and integral definitions.

## Source correspondence

From `arXiv:2602.12516`
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` (`arXiv:2602.12516`):
- Eqs. `\label{NA1}`, `\label{NA2}` (lines 394–404): `IsNovikov`, `IsRightNovikov`.
- Definition 2.1 (`\label{DNPA1}`, lines 438–446): `IsDiffNovikovPoisson`.
- Remark 2.2 (`\label{DNP-Laurent}`, lines 447–459): `derivationJNPA`,
  `isDiffNovikovPoisson_derivationJNPA`.
- Definition 2.3 (`\label{JacNPdef}`, lines 462–476):
  `IsJacobiNovikovPoisson`, `IsRightJacobiNovikovPoisson`.
- Remark 2.4 (`\label{JNP-Laurent}`, lines 480–486): `IsDiffNovikovPoisson.isJacobiNovikovPoisson`,
  `isDiffNovikovPoisson_iff_isJacobiNovikovPoisson_apply_one`,
  `isJacobiNovikovPoisson_derivationJNPA`.
- Proposition 2.5 (`\label{circ-q}`, lines 527–547): `IsUnitalAdmissibleDiff`,
  `admissibleDeform`, `isJacobiNovikovPoisson_admissibleDeform`.
- Section 2.2 isomorphism definition (lines 761–765): `IsJacobiNovikovPoissonHom`,
  `JacobiNovikovPoissonEquiv`.
- Definitions 3.4, 3.6 (`\label{integral}`, lines 1353–1375):
  `IsIntegral`, `IsNondegenerateIntegral`, `IsJNPAInvariantBilinForm`, `IsQuadraticJNPA`,
  `IsQuadraticRightJNPA`, `QuadraticJacobiNovikovPoissonEquiv`.
- Frobenius Jacobi algebra definition (`\label{ass-inv}`, lines 1575–1580):
  `IsFrobeniusJacobiAlgebra`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2602_12516

/-! ### 1. Bilinear Novikov Algebras and Simplicity -/

section NovikovBilin

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- An `R`-bilinear product `circ : V →ₗ[R] V →ₗ[R] V` defines a (left) Novikov algebra if it is
left-symmetric (`NA1`) and right-commutative (`NA2`). -/
def IsNovikov (circ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  LinearMap.IsLeftSymmetric circ ∧ ∀ a b c : V, circ (circ a b) c = circ (circ a c) b

/-- Definitional unfolding of `IsNovikov`. -/
theorem isNovikov_def (circ : V →ₗ[R] V →ₗ[R] V) :
    IsNovikov circ =
      (LinearMap.IsLeftSymmetric circ ∧ ∀ a b c : V, circ (circ a b) c = circ (circ a c) b) := by
  rfl

/-- Characterization of `IsNovikov` via the left-symmetry and right-commutativity identities. -/
@[simp]
theorem isNovikov_iff (circ : V →ₗ[R] V →ₗ[R] V) :
    IsNovikov circ ↔
      (∀ a b c : V,
        circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c)) ∧
      (∀ a b c : V, circ (circ a b) c = circ (circ a c) b) := by
  simp only [isNovikov_def, LinearMap.isLeftSymmetric_iff]

/-- Left-symmetry identity `NA1` for a Novikov product. -/
theorem IsNovikov.left_symm {circ : V →ₗ[R] V →ₗ[R] V} (h : IsNovikov circ) (a b c : V) :
    circ (circ a b) c - circ a (circ b c) = circ (circ b a) c - circ b (circ a c) :=
  ((isNovikov_iff circ).mp h).1 a b c

/-- Right-commutativity identity `NA2` for a Novikov product. -/
theorem IsNovikov.right_comm {circ : V →ₗ[R] V →ₗ[R] V} (h : IsNovikov circ) (a b c : V) :
    circ (circ a b) c = circ (circ a c) b :=
  ((isNovikov_iff circ).mp h).2 a b c

/-- Bridge from `IsNovikov circ` to `LeftNovikovRing (LinearMap.BilinAlg circ)`. -/
@[instance_reducible]
def IsNovikov.leftNovikovRing {circ : V →ₗ[R] V →ₗ[R] V} (h : IsNovikov circ) :
    LeftNovikovRing (LinearMap.BilinAlg circ) :=
  { LinearMap.BilinAlg.leftPreLieRing h.1 with
    mul_right_comm' := fun x y z ↦ by
      ext
      exact h.right_comm x.val y.val z.val }

/-- Bridge from `IsNovikov circ` to `LeftNovikovAlgebra R (LinearMap.BilinAlg circ)`. -/
@[instance_reducible]
def IsNovikov.leftNovikovAlgebra {circ : V →ₗ[R] V →ₗ[R] V} (h : IsNovikov circ) :
    @LeftNovikovAlgebra R (LinearMap.BilinAlg circ) _ h.leftNovikovRing :=
  let _ := h.leftNovikovRing
  { LinearMap.BilinAlg.instModule, LinearMap.BilinAlg.instIsScalarTower,
    LinearMap.BilinAlg.instSMulCommClass with }

/-- An `R`-bilinear product `diamond : V →ₗ[R] V →ₗ[R] V` defines a right Novikov algebra if its
opposite `diamond.flip` defines a left Novikov algebra. -/
def IsRightNovikov (diamond : V →ₗ[R] V →ₗ[R] V) : Prop :=
  IsNovikov diamond.flip

/-- Definitional unfolding of `IsRightNovikov`. -/
theorem isRightNovikov_def (diamond : V →ₗ[R] V →ₗ[R] V) :
    IsRightNovikov diamond = IsNovikov diamond.flip := by
  rfl

/-- Characterization of `IsRightNovikov` via right-symmetry (`RNA1`) and left-commutativity
(`RNA2`). -/
@[simp]
theorem isRightNovikov_iff (diamond : V →ₗ[R] V →ₗ[R] V) :
    IsRightNovikov diamond ↔
      (∀ a b c : V,
        diamond (diamond a b) c - diamond a (diamond b c) =
          diamond (diamond a c) b - diamond a (diamond c b)) ∧
      (∀ a b c : V, diamond a (diamond b c) = diamond b (diamond a c)) := by
  rw [isRightNovikov_def, isNovikov_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have h := h1 c b a
      simp only [LinearMap.flip_apply] at h
      calc diamond (diamond a b) c - diamond a (diamond b c)
          = -(diamond a (diamond b c) - diamond (diamond a b) c) := by abel
        _ = -(diamond a (diamond c b) - diamond (diamond a c) b) := by rw [h]
        _ = diamond (diamond a c) b - diamond a (diamond c b) := by abel
    · simpa only [LinearMap.flip_apply] using h2 c b a
  · rintro ⟨h1, h2⟩
    refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
    · have h := h1 c b a
      simp only [LinearMap.flip_apply]
      calc diamond c (diamond b a) - diamond (diamond c b) a
          = -(diamond (diamond c b) a - diamond c (diamond b a)) := by abel
        _ = -(diamond (diamond c a) b - diamond c (diamond a b)) := by rw [h]
        _ = diamond c (diamond a b) - diamond (diamond c a) b := by abel
    · simpa only [LinearMap.flip_apply] using h2 c b a

/-- Right-symmetry identity `RNA1` for a right Novikov product. -/
theorem IsRightNovikov.right_symm {diamond : V →ₗ[R] V →ₗ[R] V} (h : IsRightNovikov diamond)
    (a b c : V) :
    diamond (diamond a b) c - diamond a (diamond b c) =
      diamond (diamond a c) b - diamond a (diamond c b) :=
  ((isRightNovikov_iff diamond).mp h).1 a b c

/-- Left-commutativity identity `RNA2` for a right Novikov product. -/
theorem IsRightNovikov.left_comm {diamond : V →ₗ[R] V →ₗ[R] V} (h : IsRightNovikov diamond)
    (a b c : V) : diamond a (diamond b c) = diamond b (diamond a c) :=
  ((isRightNovikov_iff diamond).mp h).2 a b c

/-- Bridge from `IsRightNovikov diamond` to `RightNovikovRing (LinearMap.BilinAlg diamond)`. -/
@[instance_reducible]
def IsRightNovikov.rightNovikovRing {diamond : V →ₗ[R] V →ₗ[R] V} (h : IsRightNovikov diamond) :
    RightNovikovRing (LinearMap.BilinAlg diamond) :=
  { (inferInstance : NonUnitalNonAssocRing (LinearMap.BilinAlg diamond)) with
    assoc_symm' := fun x y z ↦ by
      ext
      simpa [associator] using h.right_symm x.val y.val z.val
    mul_left_comm' := fun x y z ↦ by
      ext
      exact h.left_comm x.val y.val z.val }

/-- Bridge from `IsRightNovikov diamond` to `RightNovikovAlgebra R (LinearMap.BilinAlg diamond)`. -/
@[instance_reducible]
def IsRightNovikov.rightNovikovAlgebra {diamond : V →ₗ[R] V →ₗ[R] V} (h : IsRightNovikov diamond) :
    @RightNovikovAlgebra R (LinearMap.BilinAlg diamond) _ h.rightNovikovRing :=
  let _ := h.rightNovikovRing
  { LinearMap.BilinAlg.instModule, LinearMap.BilinAlg.instIsScalarTower,
    LinearMap.BilinAlg.instSMulCommClass with }

/-- A submodule `I` of `V` is a two-sided ideal for a bilinear product `circ : V →ₗ[R] V →ₗ[R] V`
if it is closed under left and right multiplication by all elements of `V`. -/
def IsBilinIdeal (circ : V →ₗ[R] V →ₗ[R] V) (I : Submodule R V) : Prop :=
  (∀ a : V, ∀ x ∈ I, circ a x ∈ I) ∧ ∀ x ∈ I, ∀ a : V, circ x a ∈ I

/-- Definitional unfolding of `IsBilinIdeal`. -/
theorem isBilinIdeal_def (circ : V →ₗ[R] V →ₗ[R] V) (I : Submodule R V) :
    IsBilinIdeal circ I =
      ((∀ a : V, ∀ x ∈ I, circ a x ∈ I) ∧ ∀ x ∈ I, ∀ a : V, circ x a ∈ I) := by
  rfl

/-- Characterization of `IsBilinIdeal`. -/
@[simp]
theorem isBilinIdeal_iff (circ : V →ₗ[R] V →ₗ[R] V) (I : Submodule R V) :
    IsBilinIdeal circ I ↔
      (∀ a : V, ∀ x ∈ I, circ a x ∈ I) ∧ ∀ x ∈ I, ∀ a : V, circ x a ∈ I := by
  rfl

/-- An algebra `(V, circ)` is simple if `circ ≠ 0` (i.e., `V ∘ V ≠ 0`) and its only two-sided
ideals are `⊥` and `⊤`. -/
def IsSimpleBilin (circ : V →ₗ[R] V →ₗ[R] V) : Prop :=
  (∃ a b : V, circ a b ≠ 0) ∧ ∀ I : Submodule R V, IsBilinIdeal circ I → I = ⊥ ∨ I = ⊤

/-- Definitional unfolding of `IsSimpleBilin`. -/
theorem isSimpleBilin_def (circ : V →ₗ[R] V →ₗ[R] V) :
    IsSimpleBilin circ =
      ((∃ a b : V, circ a b ≠ 0) ∧ ∀ I : Submodule R V, IsBilinIdeal circ I → I = ⊥ ∨ I = ⊤) := by
  rfl

/-- Characterization of `IsSimpleBilin`. -/
@[simp]
theorem isSimpleBilin_iff (circ : V →ₗ[R] V →ₗ[R] V) :
    IsSimpleBilin circ ↔
      (∃ a b : V, circ a b ≠ 0) ∧ ∀ I : Submodule R V, IsBilinIdeal circ I → I = ⊥ ∨ I = ⊤ := by
  rfl

/-- Transfer of `IsSimpleBilin` along a linear equivalence intertwining bilinear products. -/
theorem IsSimpleBilin.of_linearEquiv {W : Type*} [AddCommGroup W] [Module R W]
    {circ₁ : V →ₗ[R] V →ₗ[R] V} {circ₂ : W →ₗ[R] W →ₗ[R] W}
    (e : V ≃ₗ[R] W) (he : ∀ a b : V, e (circ₁ a b) = circ₂ (e a) (e b))
    (h : IsSimpleBilin circ₁) : IsSimpleBilin circ₂ := by
  refine ⟨?_, fun I hI ↦ ?_⟩
  · rcases h.1 with ⟨a, b, hab⟩
    refine ⟨e a, e b, fun h0 ↦ hab (e.injective ?_)⟩
    rw [he, h0, map_zero]
  · have hcomap : IsBilinIdeal circ₁ (I.comap e.toLinearMap) := by
      refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
      · change e (circ₁ a x) ∈ I; rw [he]; exact hI.1 (e a) (e x) hx
      · change e (circ₁ x a) ∈ I; rw [he]; exact hI.2 (e x) hx (e a)
    rcases h.2 _ hcomap with hbot | htop
    · left
      ext w
      constructor
      · intro hw
        have hmem : e.symm w ∈ I.comap e.toLinearMap := by
          change e (e.symm w) ∈ I; simpa using hw
        rw [hbot, Submodule.mem_bot] at hmem
        have : w = 0 := by simpa using congrArg e hmem
        simp [this]
      · intro hw
        rw [Submodule.mem_bot] at hw
        rw [hw]
        exact I.zero_mem
    · right
      ext w
      refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      have hmem : e.symm w ∈ I.comap e.toLinearMap := by rw [htop]; trivial
      simpa using hmem

end NovikovBilin

/-! ### 2. Differential and Jacobi Novikov-Poisson Algebras -/

section CoreAlgebras

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Definition 2.1: A unital differential Novikov-Poisson algebra `(A, ·, ∘)` is a unital
commutative associative algebra `(A, ·)` together with a Novikov product `∘` satisfying
`(a * b) ∘ c = a * (b ∘ c)` and `a ∘ (b * c) = (a ∘ b) * c + b * (a ∘ c)`. -/
def IsDiffNovikovPoisson (circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsNovikov circ ∧
    (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
    (∀ a b c : A, circ a (b * c) = circ a b * c + b * circ a c)

/-- Definitional unfolding of `IsDiffNovikovPoisson`. -/
theorem isDiffNovikovPoisson_def (circ : A →ₗ[R] A →ₗ[R] A) :
    IsDiffNovikovPoisson circ =
      (IsNovikov circ ∧
        (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
        (∀ a b c : A, circ a (b * c) = circ a b * c + b * circ a c)) := by
  rfl

/-- Characterization of `IsDiffNovikovPoisson`. -/
@[simp]
theorem isDiffNovikovPoisson_iff (circ : A →ₗ[R] A →ₗ[R] A) :
    IsDiffNovikovPoisson circ ↔
      IsNovikov circ ∧
        (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
        (∀ a b c : A, circ a (b * c) = circ a b * c + b * circ a c) := by
  rfl

/-- Definition 2.3: A Jacobi Novikov-Poisson algebra `(A, ·, ∘)` is a unital commutative
associative algebra `(A, ·)` together with a Novikov product `∘` satisfying
`(a * b) ∘ c = a * (b ∘ c)` (`JNPA1`) and
`c ∘ (a * b) = (c ∘ a) * b + a * (c ∘ b) - a * b * (c ∘ 1)` (`JNPA2`). -/
def IsJacobiNovikovPoisson (circ : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsNovikov circ ∧
    (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
    (∀ a b c : A, circ c (a * b) = circ c a * b + a * circ c b - a * b * circ c 1)

/-- Definitional unfolding of `IsJacobiNovikovPoisson`. -/
theorem isJacobiNovikovPoisson_def (circ : A →ₗ[R] A →ₗ[R] A) :
    IsJacobiNovikovPoisson circ =
      (IsNovikov circ ∧
        (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
        (∀ a b c : A, circ c (a * b) = circ c a * b + a * circ c b - a * b * circ c 1)) := by
  rfl

/-- Characterization of `IsJacobiNovikovPoisson`. -/
@[simp]
theorem isJacobiNovikovPoisson_iff (circ : A →ₗ[R] A →ₗ[R] A) :
    IsJacobiNovikovPoisson circ ↔
      IsNovikov circ ∧
        (∀ a b c : A, circ (a * b) c = a * circ b c) ∧
        (∀ a b c : A, circ c (a * b) = circ c a * b + a * circ c b - a * b * circ c 1) := by
  rfl

/-- Underlying Novikov property of a Jacobi Novikov-Poisson algebra. -/
theorem IsJacobiNovikovPoisson.isNovikov {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) : IsNovikov circ :=
  h.1

/-- Left `A`-linearity `JNPA1`: `(a * b) ∘ c = a * (b ∘ c)`. -/
theorem IsJacobiNovikovPoisson.mul_circ {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) (a b c : A) : circ (a * b) c = a * circ b c :=
  h.2.1 a b c

/-- Modified Leibniz rule `JNPA2` for a Jacobi Novikov-Poisson algebra. -/
theorem IsJacobiNovikovPoisson.circ_mul {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) (a b c : A) :
    circ c (a * b) = circ c a * b + a * circ c b - a * b * circ c 1 :=
  h.2.2 a b c

/-- Consequence of `JNPA1`: `a ∘ b = a * (1 ∘ b)`. -/
theorem IsJacobiNovikovPoisson.eq_mul_one_circ {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) (a b : A) : circ a b = a * circ 1 b := by
  simpa only [mul_one] using h.mul_circ a 1 b

/-- Definition 2.3 (right version): A right Jacobi Novikov-Poisson algebra `(B, ·, ⋄)` has its
opposite product `a ∘ b := b ⋄ a` forming a Jacobi Novikov-Poisson algebra. -/
def IsRightJacobiNovikovPoisson (diamond : A →ₗ[R] A →ₗ[R] A) : Prop :=
  IsJacobiNovikovPoisson diamond.flip

/-- Definitional unfolding of `IsRightJacobiNovikovPoisson`. -/
theorem isRightJacobiNovikovPoisson_def (diamond : A →ₗ[R] A →ₗ[R] A) :
    IsRightJacobiNovikovPoisson diamond = IsJacobiNovikovPoisson diamond.flip := by
  rfl

/-- Explicit right-handed characterization of `IsRightJacobiNovikovPoisson`. -/
@[simp]
theorem isRightJacobiNovikovPoisson_iff (diamond : A →ₗ[R] A →ₗ[R] A) :
    IsRightJacobiNovikovPoisson diamond ↔
      IsRightNovikov diamond ∧
        (∀ a b c : A, diamond c (a * b) = a * diamond c b) ∧
        (∀ a b c : A,
          diamond (a * b) c = diamond a c * b + a * diamond b c - a * b * diamond 1 c) := by
  simp only [isRightJacobiNovikovPoisson_def, isJacobiNovikovPoisson_iff, isRightNovikov_def,
    LinearMap.flip_apply]

/-- Consequence of right `JNPA1`: `a ⋄ b = (a ⋄ 1) * b`. -/
theorem IsRightJacobiNovikovPoisson.eq_diamond_one_mul {diamond : A →ₗ[R] A →ₗ[R] A}
    (h : IsRightJacobiNovikovPoisson diamond) (a b : A) : diamond a b = diamond a 1 * b := by
  have h' := ((isRightJacobiNovikovPoisson_iff diamond).mp h).2.1 b 1 a
  simpa only [mul_one, mul_comm] using h'

/-- Remark 2.4: In a unital differential Novikov-Poisson algebra, `a ∘ 1 = 0` for every `a`. -/
theorem IsDiffNovikovPoisson.apply_one {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDiffNovikovPoisson circ) (a : A) : circ a 1 = 0 := by
  have h1 := h.2.2 a 1 1
  simp only [mul_one, one_mul] at h1
  linear_combination -h1

/-- Remark 2.4: Every unital differential Novikov-Poisson algebra is a Jacobi Novikov-Poisson
algebra. -/
theorem IsDiffNovikovPoisson.isJacobiNovikovPoisson {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsDiffNovikovPoisson circ) : IsJacobiNovikovPoisson circ := by
  refine ⟨h.1, h.2.1, fun a b c ↦ ?_⟩
  rw [h.apply_one c, mul_zero, sub_zero]
  exact h.2.2 c a b

/-- Remark 2.4: A product `∘` makes `(A, ·, ∘)` a unital differential Novikov-Poisson algebra if
and only if it is a Jacobi Novikov-Poisson algebra satisfying `a ∘ 1 = 0` for all `a`. -/
theorem isDiffNovikovPoisson_iff_isJacobiNovikovPoisson_apply_one (circ : A →ₗ[R] A →ₗ[R] A) :
    IsDiffNovikovPoisson circ ↔ IsJacobiNovikovPoisson circ ∧ ∀ a : A, circ a 1 = 0 := by
  refine ⟨fun h ↦ ⟨h.isJacobiNovikovPoisson, h.apply_one⟩, fun ⟨h, hone⟩ ↦ ⟨h.1, h.2.1, ?_⟩⟩
  intro a b c
  have h2 := h.2.2 b c a
  rw [hone a, mul_zero, sub_zero] at h2
  exact h2

/-- A unital admissible commutative differential algebra `(A, ·, P, Q)` satisfies Eq. `eq:RSI1`:
`Q (a * b) = Q a * b - a * P b` for all `a, b : A`. -/
def IsUnitalAdmissibleDiff (P : Derivation R A A) (Q : A →ₗ[R] A) : Prop :=
  ∀ a b : A, Q (a * b) = Q a * b - a * P b

/-- Definitional unfolding of `IsUnitalAdmissibleDiff`. -/
theorem isUnitalAdmissibleDiff_def (P : Derivation R A A) (Q : A →ₗ[R] A) :
    IsUnitalAdmissibleDiff P Q = ∀ a b : A, Q (a * b) = Q a * b - a * P b := by
  rfl

/-- Characterization of `IsUnitalAdmissibleDiff`. -/
@[simp]
theorem isUnitalAdmissibleDiff_iff (P : Derivation R A A) (Q : A →ₗ[R] A) :
    IsUnitalAdmissibleDiff P Q ↔ ∀ a b : A, Q (a * b) = Q a * b - a * P b := by
  rfl

/-- In a unital admissible commutative differential algebra `(A, ·, P, Q)`, the operator `Q` is
determined by `Q 1` and `P` via `Q b = Q 1 * b - P b`. -/
theorem IsUnitalAdmissibleDiff.eq_mul_sub {P : Derivation R A A} {Q : A →ₗ[R] A}
    (h : IsUnitalAdmissibleDiff P Q) (b : A) : Q b = Q 1 * b - P b := by
  simpa only [one_mul] using h 1 b

end CoreAlgebras

/-! ### 3. Homomorphisms and Isomorphisms of Jacobi Novikov-Poisson Algebras -/

section Morphisms

/-- Section 2.2: An isomorphism of Jacobi Novikov-Poisson algebras is a unital `R`-algebra
equivalence `toAlgEquiv : A₁ ≃ₐ[R] A₂` preserving the Novikov product `∘`. -/
structure JacobiNovikovPoissonEquiv (R : Type*) {A₁ A₂ : Type*} [CommRing R] [CommRing A₁]
    [Algebra R A₁] [CommRing A₂] [Algebra R A₂]
    (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) where
  /-- The underlying unital commutative `R`-algebra equivalence. -/
  toAlgEquiv : A₁ ≃ₐ[R] A₂
  /-- Preservation of the Novikov product. -/
  map_circ' : ∀ a b : A₁, toAlgEquiv (circ₁ a b) = circ₂ (toAlgEquiv a) (toAlgEquiv b)

/-- Reflexive isomorphism of a Jacobi Novikov-Poisson algebra. -/
def JacobiNovikovPoissonEquiv.refl (R : Type*) {A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (circ : A →ₗ[R] A →ₗ[R] A) : JacobiNovikovPoissonEquiv R circ circ where
  toAlgEquiv := AlgEquiv.refl
  map_circ' _ _ := rfl

/-- An isomorphism of quadratic Jacobi Novikov-Poisson algebras is a `JacobiNovikovPoissonEquiv`
preserving the bilinear form. -/
structure QuadraticJacobiNovikovPoissonEquiv (R : Type*) {A₁ A₂ : Type*} [CommRing R] [CommRing A₁]
    [Algebra R A₁] [CommRing A₂] [Algebra R A₂]
    (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (B₁ : LinearMap.BilinForm R A₁)
    (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (B₂ : LinearMap.BilinForm R A₂)
    extends JacobiNovikovPoissonEquiv R circ₁ circ₂ where
  /-- Preservation of the bilinear form: `B₂ (e a) (e b) = B₁ a b`. -/
  map_bilin' : ∀ a b : A₁, B₂ (toAlgEquiv a) (toAlgEquiv b) = B₁ a b

/-- Reflexive isomorphism of a quadratic Jacobi Novikov-Poisson algebra. -/
def QuadraticJacobiNovikovPoissonEquiv.refl (R : Type*) {A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] (circ : A →ₗ[R] A →ₗ[R] A) (B : LinearMap.BilinForm R A) :
    QuadraticJacobiNovikovPoissonEquiv R circ B circ B where
  toJacobiNovikovPoissonEquiv := JacobiNovikovPoissonEquiv.refl R circ
  map_bilin' _ _ := rfl

variable {R A₁ A₂ : Type*} [CommRing R] [CommRing A₁] [Algebra R A₁] [CommRing A₂] [Algebra R A₂]

/-- A unital `R`-algebra homomorphism `φ : A₁ →ₐ[R] A₂` is a homomorphism of Jacobi
Novikov-Poisson algebras if it intertwines the Novikov products. -/
def IsJacobiNovikovPoissonHom (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁) (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂)
    (φ : A₁ →ₐ[R] A₂) : Prop :=
  ∀ a b : A₁, φ (circ₁ a b) = circ₂ (φ a) (φ b)

/-- Definitional unfolding of `IsJacobiNovikovPoissonHom`. -/
theorem isJacobiNovikovPoissonHom_def (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (φ : A₁ →ₐ[R] A₂) :
    IsJacobiNovikovPoissonHom circ₁ circ₂ φ =
      ∀ a b : A₁, φ (circ₁ a b) = circ₂ (φ a) (φ b) := by
  rfl

/-- Characterization of `IsJacobiNovikovPoissonHom`. -/
@[simp]
theorem isJacobiNovikovPoissonHom_iff (circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁)
    (circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂) (φ : A₁ →ₐ[R] A₂) :
    IsJacobiNovikovPoissonHom circ₁ circ₂ φ ↔
      ∀ a b : A₁, φ (circ₁ a b) = circ₂ (φ a) (φ b) := by
  rfl

/-- Coercion of a `JacobiNovikovPoissonEquiv` to a function. -/
instance instFunLikeJNPAEquiv {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} :
    FunLike (JacobiNovikovPoissonEquiv R circ₁ circ₂) A₁ A₂ where
  coe e := e.toAlgEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr 1; exact DFunLike.coe_injective h

/-- Evaluation of a `JacobiNovikovPoissonEquiv` on the Novikov product. -/
@[simp]
theorem JacobiNovikovPoissonEquiv.map_circ {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} (e : JacobiNovikovPoissonEquiv R circ₁ circ₂) (a b : A₁) :
    e (circ₁ a b) = circ₂ (e a) (e b) :=
  e.map_circ' a b

/-- Inverse of a `JacobiNovikovPoissonEquiv`. -/
def JacobiNovikovPoissonEquiv.symm {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    (e : JacobiNovikovPoissonEquiv R circ₁ circ₂) : JacobiNovikovPoissonEquiv R circ₂ circ₁ where
  toAlgEquiv := e.toAlgEquiv.symm
  map_circ' a b := by
    apply e.toAlgEquiv.injective
    simp only [AlgEquiv.apply_symm_apply, e.map_circ']

/-- Underlying algebra equivalence of `JacobiNovikovPoissonEquiv.symm`. -/
@[simp]
theorem JacobiNovikovPoissonEquiv.symm_toAlgEquiv {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} (e : JacobiNovikovPoissonEquiv R circ₁ circ₂) :
    e.symm.toAlgEquiv = e.toAlgEquiv.symm := by
  rfl

/-- Composition of two `JacobiNovikovPoissonEquiv`s. -/
def JacobiNovikovPoissonEquiv.trans {A₃ : Type*} [CommRing A₃] [Algebra R A₃]
    {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {circ₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃}
    (e₁ : JacobiNovikovPoissonEquiv R circ₁ circ₂)
    (e₂ : JacobiNovikovPoissonEquiv R circ₂ circ₃) :
    JacobiNovikovPoissonEquiv R circ₁ circ₃ where
  toAlgEquiv := e₁.toAlgEquiv.trans e₂.toAlgEquiv
  map_circ' a b := by
    simp only [AlgEquiv.trans_apply, e₁.map_circ', e₂.map_circ']

/-- Underlying algebra equivalence of `JacobiNovikovPoissonEquiv.trans`. -/
@[simp]
theorem JacobiNovikovPoissonEquiv.trans_toAlgEquiv {A₃ : Type*} [CommRing A₃] [Algebra R A₃]
    {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {circ₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃}
    (e₁ : JacobiNovikovPoissonEquiv R circ₁ circ₂)
    (e₂ : JacobiNovikovPoissonEquiv R circ₂ circ₃) :
    (e₁.trans e₂).toAlgEquiv = e₁.toAlgEquiv.trans e₂.toAlgEquiv := by
  rfl

/-- Transfer of `IsJacobiNovikovPoisson` along a `JacobiNovikovPoissonEquiv`. -/
theorem IsJacobiNovikovPoisson.of_equiv {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} (e : JacobiNovikovPoissonEquiv R circ₁ circ₂)
    (h : IsJacobiNovikovPoisson circ₁) : IsJacobiNovikovPoisson circ₂ := by
  have he : ∀ x y : A₂, circ₂ x y = e.toAlgEquiv (circ₁ (e.toAlgEquiv.symm x)
      (e.toAlgEquiv.symm y)) := fun x y ↦ by
    rw [e.map_circ', AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  refine ⟨(isNovikov_iff circ₂).mpr ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_,
    fun a b c ↦ ?_⟩
  · simp only [he, AlgEquiv.symm_apply_apply, ← map_sub]
    exact congrArg e.toAlgEquiv (h.isNovikov.left_symm _ _ _)
  · simp only [he, AlgEquiv.symm_apply_apply]
    exact congrArg e.toAlgEquiv (h.isNovikov.right_comm _ _ _)
  · rw [he (a * b) c, he b c, map_mul, h.mul_circ, map_mul, AlgEquiv.apply_symm_apply]
  · rw [he c (a * b), he c a, he c b, he c 1, map_mul, map_one, h.circ_mul]
    simp only [map_sub, map_add, map_mul, AlgEquiv.apply_symm_apply]

/-- Inverse of a `QuadraticJacobiNovikovPoissonEquiv`. -/
def QuadraticJacobiNovikovPoissonEquiv.symm {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁}
    {B₁ : LinearMap.BilinForm R A₁} {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂}
    {B₂ : LinearMap.BilinForm R A₂}
    (e : QuadraticJacobiNovikovPoissonEquiv R circ₁ B₁ circ₂ B₂) :
    QuadraticJacobiNovikovPoissonEquiv R circ₂ B₂ circ₁ B₁ where
  toJacobiNovikovPoissonEquiv := e.toJacobiNovikovPoissonEquiv.symm
  map_bilin' a b := by
    have h := e.map_bilin' (e.toAlgEquiv.symm a) (e.toAlgEquiv.symm b)
    rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm

/-- Composition of two `QuadraticJacobiNovikovPoissonEquiv`s. -/
def QuadraticJacobiNovikovPoissonEquiv.trans {A₃ : Type*} [CommRing A₃] [Algebra R A₃]
    {circ₁ : A₁ →ₗ[R] A₁ →ₗ[R] A₁} {B₁ : LinearMap.BilinForm R A₁}
    {circ₂ : A₂ →ₗ[R] A₂ →ₗ[R] A₂} {B₂ : LinearMap.BilinForm R A₂}
    {circ₃ : A₃ →ₗ[R] A₃ →ₗ[R] A₃} {B₃ : LinearMap.BilinForm R A₃}
    (e₁ : QuadraticJacobiNovikovPoissonEquiv R circ₁ B₁ circ₂ B₂)
    (e₂ : QuadraticJacobiNovikovPoissonEquiv R circ₂ B₂ circ₃ B₃) :
    QuadraticJacobiNovikovPoissonEquiv R circ₁ B₁ circ₃ B₃ where
  toJacobiNovikovPoissonEquiv := e₁.toJacobiNovikovPoissonEquiv.trans e₂.toJacobiNovikovPoissonEquiv
  map_bilin' a b := by
    rw [JacobiNovikovPoissonEquiv.trans_toAlgEquiv, AlgEquiv.trans_apply, AlgEquiv.trans_apply,
      e₂.map_bilin', e₁.map_bilin']

end Morphisms

/-! ### 4. Core Constructions and the `(P, ξ)` Structural Theorem -/

section Constructions

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Remark 2.2 / Eq. `derivation`: The differential Novikov-Poisson product `a ∘ b = a * P b`
associated to an `R`-derivation `P : Derivation R A A`. -/
def derivationJNPA (P : Derivation R A A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ a * P b)
    (fun _ _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ smul_mul_assoc _ _ _)
    (fun a b c ↦ by rw [P.map_add, mul_add])
    (fun r a b ↦ by rw [P.map_smul, mul_smul_comm])

/-- Definitional unfolding of `derivationJNPA`. -/
theorem derivationJNPA_def (P : Derivation R A A) (a b : A) :
    derivationJNPA P a b = a * P b := by
  rfl

/-- Pointwise evaluation of `derivationJNPA`. -/
@[simp]
theorem derivationJNPA_apply (P : Derivation R A A) (a b : A) :
    derivationJNPA P a b = a * P b := by
  rfl

/-- Proposition 2.15: Shifting a bilinear product `circ` by `ξ : A` gives
`a × b = a ∘ b + ξ * a * b`. -/
def shiftMul (ξ : A) (circ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ circ a b + ξ * a * b)
    (fun a₁ a₂ b ↦ by simp only [map_add, LinearMap.add_apply]; ring)
    (fun r a b ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, Algebra.mul_smul_comm,
      Algebra.smul_mul_assoc])
    (fun a b₁ b₂ ↦ by simp only [map_add]; ring)
    (fun r a b ↦ by simp only [map_smul, smul_add, Algebra.mul_smul_comm])

/-- Definitional unfolding of `shiftMul`. -/
theorem shiftMul_def (ξ : A) (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    shiftMul ξ circ a b = circ a b + ξ * a * b := by
  rfl

/-- Pointwise evaluation of `shiftMul`. -/
@[simp]
theorem shiftMul_apply (ξ : A) (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    shiftMul ξ circ a b = circ a b + ξ * a * b := by
  rfl

/-- Proposition 2.18 / Eq. `*-Kantor`: The Kantor product / `u`-conformal deformation
`a ∘_u b = a ∘ (u * b)`. -/
def kantorProduct (u : A) (circ : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ circ a (u * b))
    (fun a₁ a₂ b ↦ by simp only [map_add, LinearMap.add_apply])
    (fun r a b ↦ by simp only [map_smul, LinearMap.smul_apply])
    (fun a b₁ b₂ ↦ by simp only [mul_add, map_add])
    (fun r a b ↦ by simp only [mul_smul_comm, map_smul])

/-- Definitional unfolding of `kantorProduct`. -/
theorem kantorProduct_def (u : A) (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    kantorProduct u circ a b = circ a (u * b) := by
  rfl

/-- Pointwise evaluation of `kantorProduct`. -/
@[simp]
theorem kantorProduct_apply (u : A) (circ : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    kantorProduct u circ a b = circ a (u * b) := by
  rfl

/-- Remark 2.19: The right `v`-conformal deformation `a ⋄_v b = (v * a) ⋄ b`. -/
def rightConformalDeform (v : A) (diamond : A →ₗ[R] A →ₗ[R] A) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ diamond (v * a) b)
    (fun a₁ a₂ b ↦ by simp only [mul_add, map_add, LinearMap.add_apply])
    (fun r a b ↦ by simp only [mul_smul_comm, map_smul, LinearMap.smul_apply])
    (fun a b₁ b₂ ↦ by simp only [map_add])
    (fun r a b ↦ by simp only [map_smul])

/-- Definitional unfolding of `rightConformalDeform`. -/
theorem rightConformalDeform_def (v : A) (diamond : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    rightConformalDeform v diamond a b = diamond (v * a) b := by
  rfl

/-- Pointwise evaluation of `rightConformalDeform`. -/
@[simp]
theorem rightConformalDeform_apply (v : A) (diamond : A →ₗ[R] A →ₗ[R] A) (a b : A) :
    rightConformalDeform v diamond a b = diamond (v * a) b := by
  rfl

/-- Proposition 2.5: The deformed product `a ∘_q b = a * (P b + q • Q b)` associated to a unital
admissible commutative differential algebra `(A, ·, P, Q)` and scalar `q : R`. -/
def admissibleDeform (P : Derivation R A A) (Q : A →ₗ[R] A) (q : R) : A →ₗ[R] A →ₗ[R] A :=
  LinearMap.mk₂ R (fun a b ↦ a * (P b + q • Q b))
    (fun _ _ _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ smul_mul_assoc _ _ _)
    (fun a b c ↦ by simp only [map_add, smul_add]; ring)
    (fun r a b ↦ by
      rw [P.map_smul, Q.map_smul, smul_comm q r, ← smul_add, Algebra.mul_smul_comm])

/-- Definitional unfolding of `admissibleDeform`. -/
theorem admissibleDeform_def (P : Derivation R A A) (Q : A →ₗ[R] A) (q : R) (a b : A) :
    admissibleDeform P Q q a b = a * (P b + q • Q b) := by
  rfl

/-- Pointwise evaluation of `admissibleDeform`. -/
@[simp]
theorem admissibleDeform_apply (P : Derivation R A A) (Q : A →ₗ[R] A) (q : R) (a b : A) :
    admissibleDeform P Q q a b = a * (P b + q • Q b) := by
  rfl

/-- Remark 2.2 (`DNP-Laurent`): For any derivation `P : Derivation R A A`, `(A, ·, a ↦ b ↦ a * P b)`
is a unital differential Novikov-Poisson algebra. -/
theorem isDiffNovikovPoisson_derivationJNPA (P : Derivation R A A) :
    IsDiffNovikovPoisson (derivationJNPA P) := by
  refine ⟨(isNovikov_iff _).mpr ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_,
    fun a b c ↦ ?_⟩
  · simp only [derivationJNPA_apply, Derivation.leibniz, smul_eq_mul]
    ring
  · simp only [derivationJNPA_apply]
    ring
  · simp only [derivationJNPA_apply]
    ring
  · simp only [derivationJNPA_apply, Derivation.leibniz, smul_eq_mul]
    ring

/-- Remark 2.4 (`JNP-Laurent`): For any derivation `P : Derivation R A A`, `derivationJNPA P` is a
Jacobi Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_derivationJNPA (P : Derivation R A A) :
    IsJacobiNovikovPoisson (derivationJNPA P) :=
  (isDiffNovikovPoisson_derivationJNPA P).isJacobiNovikovPoisson

/-- Every shifted derivation product `a ∘ b = a * P b + ξ * a * b` defines a Jacobi Novikov-Poisson
algebra. -/
theorem isJacobiNovikovPoisson_shiftMul_derivationJNPA (P : Derivation R A A) (ξ : A) :
    IsJacobiNovikovPoisson (shiftMul ξ (derivationJNPA P)) := by
  refine ⟨(isNovikov_iff _).mpr ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_,
    fun a b c ↦ ?_⟩
  · simp only [shiftMul_apply, derivationJNPA_apply, P.map_add, Derivation.leibniz, smul_eq_mul]
    ring
  · simp only [shiftMul_apply, derivationJNPA_apply]
    ring
  · simp only [shiftMul_apply, derivationJNPA_apply]
    ring
  · simp only [shiftMul_apply, derivationJNPA_apply, Derivation.leibniz, Derivation.map_one_eq_zero,
      smul_eq_mul]
    ring

/-- The canonical shift element `ξ = 1 ∘ 1` of a Jacobi Novikov-Poisson algebra. -/
def shiftOfJNPA (circ : A →ₗ[R] A →ₗ[R] A) : A :=
  circ 1 1

/-- Definitional unfolding of `shiftOfJNPA`. -/
@[simp]
theorem shiftOfJNPA_def (circ : A →ₗ[R] A →ₗ[R] A) : shiftOfJNPA circ = circ 1 1 := by
  rfl

/-- The canonical `R`-derivation `P(b) = 1 ∘ b - (1 ∘ 1) * b` of a Jacobi Novikov-Poisson algebra.
-/
def derivationOfJNPA {circ : A →ₗ[R] A →ₗ[R] A} (h : IsJacobiNovikovPoisson circ) :
    Derivation R A A :=
  Derivation.mk' (circ 1 - LinearMap.mulLeft R (circ 1 1)) fun a b ↦ by
    simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, smul_eq_mul, h.circ_mul a b 1]
    ring

/-- Evaluation of `derivationOfJNPA`: `derivationOfJNPA h b = 1 ∘ b - (1 ∘ 1) * b`. -/
@[simp]
theorem derivationOfJNPA_apply {circ : A →ₗ[R] A →ₗ[R] A} (h : IsJacobiNovikovPoisson circ)
    (b : A) : derivationOfJNPA h b = circ 1 b - circ 1 1 * b := by
  rfl

/-- Reconstruction formula: every Jacobi Novikov-Poisson product equals
`a * derivationOfJNPA h b + shiftOfJNPA circ * a * b`. -/
theorem IsJacobiNovikovPoisson.eq_shiftMul_derivationOfJNPA {circ : A →ₗ[R] A →ₗ[R] A}
    (h : IsJacobiNovikovPoisson circ) :
    circ = shiftMul (shiftOfJNPA circ) (derivationJNPA (derivationOfJNPA h)) := by
  ext a b
  rw [h.eq_mul_one_circ a b, shiftMul_apply, derivationJNPA_apply, derivationOfJNPA_apply,
    shiftOfJNPA_def]
  ring

/-- Structural characterization of Jacobi Novikov-Poisson algebras: a bilinear product `∘` on a
unital commutative associative `R`-algebra `A` satisfies `IsJacobiNovikovPoisson` if and only if
there exist a derivation `P : Derivation R A A` and an element `ξ : A` such that
`a ∘ b = a * P b + ξ * a * b` for all `a, b : A`. -/
theorem isJacobiNovikovPoisson_iff_exists_derivation_and_shift (circ : A →ₗ[R] A →ₗ[R] A) :
    IsJacobiNovikovPoisson circ ↔
      ∃ (P : Derivation R A A) (ξ : A), circ = shiftMul ξ (derivationJNPA P) := by
  refine ⟨fun h ↦ ⟨derivationOfJNPA h, shiftOfJNPA circ, h.eq_shiftMul_derivationOfJNPA⟩, ?_⟩
  rintro ⟨P, ξ, rfl⟩
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA P ξ

/-- Proposition 2.5 (`circ-q`): If `(A, ·, P, Q)` is a unital admissible commutative differential
algebra and `q : R`, then `(A, ·, ∘_q)` with `a ∘_q b = a * (P + q Q)(b)` is a Jacobi
Novikov-Poisson algebra. -/
theorem isJacobiNovikovPoisson_admissibleDeform {P : Derivation R A A} {Q : A →ₗ[R] A}
    (h : IsUnitalAdmissibleDiff P Q) (q : R) :
    IsJacobiNovikovPoisson (admissibleDeform P Q q) := by
  have heq : admissibleDeform P Q q = shiftMul (q • Q 1) (derivationJNPA ((1 - q) • P)) := by
    ext a b
    simp only [admissibleDeform_apply, shiftMul_apply, derivationJNPA_apply, h.eq_mul_sub b,
      sub_smul, one_smul, sub_apply, smul_apply, smul_sub, mul_add, mul_sub,
      Algebra.smul_mul_assoc, mul_smul_comm, mul_assoc]
    rw [mul_left_comm a (Q 1) b]
    abel
  rw [heq]
  exact isJacobiNovikovPoisson_shiftMul_derivationJNPA _ _

/-- Theorem 2.9 / Eq. `af2`: The tensor-product bracket
`[a₁ ⊗ a₂, b₁ ⊗ b₂] = (a₁ ∘ b₁) ⊗ (a₂ ⋄ b₂) - (b₁ ∘ a₁) ⊗ (b₂ ⋄ a₂)` on `A ⊗[R] B`. -/
def tensorJacobiBracket {B : Type*} [CommRing B] [Algebra R B]
    (circ : A →ₗ[R] A →ₗ[R] A) (diamond : B →ₗ[R] B →ₗ[R] B) :
    (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) →ₗ[R] (A ⊗[R] B) :=
  TensorProduct.map₂ circ diamond - TensorProduct.map₂ circ.flip diamond.flip

/-- Definitional unfolding of `tensorJacobiBracket`. -/
theorem tensorJacobiBracket_def {B : Type*} [CommRing B] [Algebra R B]
    (circ : A →ₗ[R] A →ₗ[R] A) (diamond : B →ₗ[R] B →ₗ[R] B) :
    tensorJacobiBracket circ diamond =
      TensorProduct.map₂ circ diamond - TensorProduct.map₂ circ.flip diamond.flip := by
  rfl

/-- Evaluation of `tensorJacobiBracket` on pure tensors. -/
@[simp]
theorem tensorJacobiBracket_tmul {B : Type*} [CommRing B] [Algebra R B]
    (circ : A →ₗ[R] A →ₗ[R] A) (diamond : B →ₗ[R] B →ₗ[R] B) (a₁ b₁ : A) (a₂ b₂ : B) :
    tensorJacobiBracket circ diamond (a₁ ⊗ₜ[R] a₂) (b₁ ⊗ₜ[R] b₂) =
      circ a₁ b₁ ⊗ₜ[R] diamond a₂ b₂ - circ b₁ a₁ ⊗ₜ[R] diamond b₂ a₂ := by
  simp only [tensorJacobiBracket_def, LinearMap.sub_apply, TensorProduct.map₂_apply_tmul,
    TensorProduct.map_tmul, LinearMap.flip_apply]

end Constructions

/-! ### 5. Integrals, Invariant Bilinear Forms, and Quadratic / Frobenius Structures -/

section BilinearDefs

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Definition 3.4 / Eq. `integral`: A linear functional `v : Module.Dual k A` is an integral on
`(A, ·, ∘)` if `v ((a ∘ b) * c) = -v (b * (a ∘ c + c ∘ a))` for all `a, b, c : A`. -/
def IsIntegral (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) : Prop :=
  ∀ a b c : A, v (circ a b * c) = -v (b * (circ a c + circ c a))

/-- Definitional unfolding of `IsIntegral`. -/
theorem isIntegral_def (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) :
    IsIntegral circ v =
      ∀ a b c : A, v (circ a b * c) = -v (b * (circ a c + circ c a)) := by
  rfl

/-- Characterization of `IsIntegral`. -/
@[simp]
theorem isIntegral_iff (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) :
    IsIntegral circ v ↔
      ∀ a b c : A, v (circ a b * c) = -v (b * (circ a c + circ c a)) := by
  rfl

/-- Definition 3.4: A linear functional `v : Module.Dual k A` is nondegenerate if
`(∀ b, v (a * b) = 0) → a = 0`. -/
def IsNondegenerateIntegral (v : Module.Dual k A) : Prop :=
  ∀ a : A, (∀ b : A, v (a * b) = 0) → a = 0

/-- Definitional unfolding of `IsNondegenerateIntegral`. -/
theorem isNondegenerateIntegral_def (v : Module.Dual k A) :
    IsNondegenerateIntegral v = ∀ a : A, (∀ b : A, v (a * b) = 0) → a = 0 := by
  rfl

/-- Characterization of `IsNondegenerateIntegral`. -/
@[simp]
theorem isNondegenerateIntegral_iff (v : Module.Dual k A) :
    IsNondegenerateIntegral v ↔ ∀ a : A, (∀ b : A, v (a * b) = 0) → a = 0 := by
  rfl

/-- Bridge to `TauCeti`: on a commutative algebra `A`, `IsNondegenerateIntegral v` is equivalent to
`LinearMap.IsFrobeniusFunctional v`. -/
theorem isNondegenerateIntegral_iff_isFrobeniusFunctional (v : Module.Dual k A) :
    IsNondegenerateIntegral v ↔ v.IsFrobeniusFunctional := by
  rw [isNondegenerateIntegral_iff, LinearMap.isFrobeniusFunctional_iff]
  refine ⟨fun h ↦ ⟨h, fun b hb ↦ h b fun a ↦ by rw [mul_comm]; exact hb a⟩, fun h ↦ h.1⟩

/-- Definition 3.6 / Eqs. `quaJNP1`, `quaJNP2`: A bilinear form `B : LinearMap.BilinForm k A` is
invariant on `(A, ·, ∘)` if `B (a * b) c = B a (b * c)` and
`B (a ∘ b) c = -B b (a ∘ c + c ∘ a)` for all `a, b, c : A`. -/
def IsJNPAInvariantBilinForm (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) : Prop :=
  (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
    ∀ a b c : A, B (circ a b) c = -B b (circ a c + circ c a)

/-- Definitional unfolding of `IsJNPAInvariantBilinForm`. -/
theorem isJNPAInvariantBilinForm_def (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsJNPAInvariantBilinForm circ B =
      ((∀ a b c : A, B (a * b) c = B a (b * c)) ∧
        ∀ a b c : A, B (circ a b) c = -B b (circ a c + circ c a)) := by
  rfl

/-- Characterization of `IsJNPAInvariantBilinForm`. -/
@[simp]
theorem isJNPAInvariantBilinForm_iff (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsJNPAInvariantBilinForm circ B ↔
      (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
        ∀ a b c : A, B (circ a b) c = -B b (circ a c + circ c a) := by
  rfl

/-- Definition 3.6: A quadratic Jacobi Novikov-Poisson algebra `(A, ·, ∘, B)` consists of a Jacobi
Novikov-Poisson algebra `(A, ·, ∘)` and a nondegenerate symmetric invariant bilinear form `B`. -/
def IsQuadraticJNPA (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) : Prop :=
  IsJacobiNovikovPoisson circ ∧ B.IsSymm ∧ B.Nondegenerate ∧ IsJNPAInvariantBilinForm circ B

/-- Definitional unfolding of `IsQuadraticJNPA`. -/
theorem isQuadraticJNPA_def (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsQuadraticJNPA circ B =
      (IsJacobiNovikovPoisson circ ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsJNPAInvariantBilinForm circ B) := by
  rfl

/-- Characterization of `IsQuadraticJNPA`. -/
@[simp]
theorem isQuadraticJNPA_iff (circ : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsQuadraticJNPA circ B ↔
      IsJacobiNovikovPoisson circ ∧ B.IsSymm ∧ B.Nondegenerate ∧
        IsJNPAInvariantBilinForm circ B := by
  rfl

/-- Definition 3.6 (right version): A quadratic right Jacobi Novikov-Poisson algebra
`(B, ·, ⋄, B_0)` has its opposite product `a ∘ b := b ⋄ a` forming a quadratic Jacobi
Novikov-Poisson algebra with the same bilinear form `B_0`. -/
def IsQuadraticRightJNPA (diamond : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) : Prop :=
  IsQuadraticJNPA diamond.flip B

/-- Definitional unfolding of `IsQuadraticRightJNPA`. -/
theorem isQuadraticRightJNPA_def (diamond : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsQuadraticRightJNPA diamond B = IsQuadraticJNPA diamond.flip B := by
  rfl

/-- Characterization of `IsQuadraticRightJNPA`. -/
@[simp]
theorem isQuadraticRightJNPA_iff (diamond : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsQuadraticRightJNPA diamond B ↔ IsQuadraticJNPA diamond.flip B := by
  rfl

/-- Transfer of `IsQuadraticJNPA` along a `QuadraticJacobiNovikovPoissonEquiv`. -/
theorem IsQuadraticJNPA.of_equiv {A₂ : Type*} [CommRing A₂] [Algebra k A₂]
    {circ₁ : A →ₗ[k] A →ₗ[k] A} {B₁ : LinearMap.BilinForm k A}
    {circ₂ : A₂ →ₗ[k] A₂ →ₗ[k] A₂} {B₂ : LinearMap.BilinForm k A₂}
    (e : QuadraticJacobiNovikovPoissonEquiv k circ₁ B₁ circ₂ B₂)
    (h : IsQuadraticJNPA circ₁ B₁) : IsQuadraticJNPA circ₂ B₂ := by
  have hB : ∀ x y : A₂, B₂ x y = B₁ (e.toAlgEquiv.symm x) (e.toAlgEquiv.symm y) := fun x y ↦ by
    have hm := e.map_bilin' (e.toAlgEquiv.symm x) (e.toAlgEquiv.symm y)
    simpa only [AlgEquiv.apply_symm_apply] using hm
  have hcirc : ∀ x y : A₂,
      e.toAlgEquiv.symm (circ₂ x y) = circ₁ (e.toAlgEquiv.symm x) (e.toAlgEquiv.symm y) :=
    fun x y ↦ e.toJacobiNovikovPoissonEquiv.symm.map_circ' x y
  refine ⟨h.1.of_equiv e.toJacobiNovikovPoissonEquiv, ?_, ?_, ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · rw [LinearMap.BilinForm.isSymm_def]
    intro x y; rw [hB x y, hB y x]; exact h.2.1.eq _ _
  · have hcongr : LinearMap.BilinForm.congr e.toAlgEquiv.toLinearEquiv B₁ = B₂ := by
      ext x y
      exact (hB x y).symm
    rw [← hcongr]
    exact h.2.2.1.congr e.toAlgEquiv.toLinearEquiv
  · simp only [hB, map_mul]; exact h.2.2.2.1 _ _ _
  · rw [hB, hB, hcirc, map_add, hcirc, hcirc]
    exact h.2.2.2.2 _ _ _

/-- Section 3.2 (Eqs. `ass-inv`, `Lie-inv`): A Frobenius Jacobi algebra `(J, ·, [·, ·], B)` is a
finite-dimensional Jacobi algebra equipped with a nondegenerate symmetric bilinear form invariant
under both the commutative associative multiplication and the Jacobi bracket. -/
def IsFrobeniusJacobiAlgebra (J : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) : Prop :=
  FiniteDimensional k A ∧ J.IsJacobiBracket ∧ B.IsSymm ∧ B.Nondegenerate ∧
    (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
    (∀ a b c : A, B (J a b) c = B a (J b c))

/-- Definitional unfolding of `IsFrobeniusJacobiAlgebra`. -/
theorem isFrobeniusJacobiAlgebra_def (J : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsFrobeniusJacobiAlgebra J B =
      (FiniteDimensional k A ∧ J.IsJacobiBracket ∧ B.IsSymm ∧ B.Nondegenerate ∧
        (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
        (∀ a b c : A, B (J a b) c = B a (J b c))) := by
  rfl

/-- Characterization of `IsFrobeniusJacobiAlgebra`. -/
@[simp]
theorem isFrobeniusJacobiAlgebra_iff (J : A →ₗ[k] A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsFrobeniusJacobiAlgebra J B ↔
      FiniteDimensional k A ∧ J.IsJacobiBracket ∧ B.IsSymm ∧ B.Nondegenerate ∧
        (∀ a b c : A, B (a * b) c = B a (b * c)) ∧
        (∀ a b c : A, B (J a b) c = B a (J b c)) := by
  rfl

end BilinearDefs

end Papers.arxiv_2602_12516
