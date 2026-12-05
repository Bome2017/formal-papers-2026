module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhangqiuyu Jiang, Chuangchuang Kang,
   Jiafeng Lü, "Universal Enveloping Algebras of Hom-Lie Algebras with α-Derivations",
   arXiv:2609.23522, https://arxiv.org/abs/2609.23522. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.HomAlgebra.Basic
public import PaperLib.Algebra.HomAlgebra.Bimodule
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Functor.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Algebra.Lie.Derivation.Basic

/-!
# Preliminaries on Hom-Lie and Hom-Associative Algebras with α-Derivations

Foundational algebraic and categorical structures for Hom-Lie and Hom-associative algebras with
$\alpha$-derivations over a commutative ring `R`, with characteristic-zero field specializations
for skew-symmetry equivalence and the 3-dimensional Heisenberg Hom-Lie algebra example.

## Main declarations

- `NonMultHomLieAlgebra`, `HomLieAlgebra`, `HomLieAlgebra.IsRegular`,
  `forall_bracket_self_iff_skewSymm`, `HomLieAlgebra.mkOfSkewSymm`
- `IsHomLieAlphaDerivation`, `HomLieDerAlgebra`, `HomLieDerAlgebra.IsRegular`
- `NonMultHomAlgebra`, `NonMultHomAlgebraHom`, `HomAlgebra.toNonMultHomAlgebra`,
  `IsRegularHomAlgebra`
- `semidirectHomAlgebra`, `semidirectFstHom`, `directSumHomLieAlgebra`
- `IsHomAlphaDerivation`, `HomNonAssocDerAlgebra`, `HomAssocDerAlgebra`
- `IsTwoSidedMulIdeal`, `IsHomIdeal`, `quotientHomAlgebra`, `quotientMkHomAlgebraHom`,
  `quotientLiftHomAlgebraHom`, `quotientHomNonAssocDerAlgebra`, `quotientHomAssocDerAlgebra`
- `twistHomLieOfLie`, `twistHomLieDerOfLie`, `twistHomAssocDerOfNonUnitalAlg`, `HeisenbergLie`,
  `heisenbergBasis`, `heisenbergAlpha`, `heisenbergDelta`, `heisenbergHomLieDer`
- `HomLieModule`, `HomLieModule.adjoint`, `HomLieModule.ofHomAssocLeftModule`
- `HomLieDerHom`, `HomLieDerEquiv`, `HomAssocDerHom`, `HomAssocDerEquiv`, `HomLieDerCat`,
  `HomAsDerCat`, `commutatorHomLieAlgebra`, `commutatorHomLieDer`,
  `HomAssocDerHom.toCommutatorHomLieDerHom`, `homLieDerFunctor`

## Source correspondence

- `UEHom.tex`, Section 2 (lines 313–706):
  - `\label{Liemultiplicativity}` & Remark (l. 339): `HomLieAlgebra`, `NonMultHomLieAlgebra`,
    `forall_bracket_self_iff_skewSymm`, `HomLieAlgebra.mkOfSkewSymm`
  - Definition (l. 344): `IsHomLieAlphaDerivation`, `HomLieDerAlgebra`
  - `\label{def:hom-ass-nonass}` & Remark (l. 376): `HomAlgebra`, `HomAlgebra.IsHomAssociative`,
    `IsRegularHomAlgebra`, `NonMultHomAlgebra`, `NonMultHomAlgebraHom`
  - `\label{prop:semidirect-HNA}` & `\label{prop:HomLie-direct-sum}`: `semidirectHomAlgebra`,
    `semidirectFstHom`, `directSumHomLieAlgebra`
  - `\label{daidaozidehomnonassociativedaishu}` & `\label{def:hom-ideal}`: `IsHomAlphaDerivation`,
    `HomNonAssocDerAlgebra`, `HomAssocDerAlgebra`, `IsTwoSidedMulIdeal`, `IsHomIdeal`,
    `quotientHomAlgebra`, `quotientHomNonAssocDerAlgebra`, `quotientHomAssocDerAlgebra`
  - `\label{diyigelizi}`, Example (l. 541), Proposition (l. 563): `twistHomLieOfLie`,
    `twistHomLieDerOfLie`, `HeisenbergLie`, `heisenbergHomLieDer`, `twistHomAssocDerOfNonUnitalAlg`
  - `\label{def:hom-module}`, `\label{def:hom-ass-module}`:
    `HomModule`, `HomModuleHom`, `HomLieModule`, `HomLieModule.adjoint`, `HomAlgebra.LeftAction`,
    `HomAlgebra.IsHomAssocLeftModule`, `HomLieModule.ofHomAssocLeftModule`
  - Subsection 2.3 (`\label{prop:commutator}`, l. 621–705):
    `HomLieDerHom`, `HomLieDerEquiv`, `HomLieDerCat`, `HomAssocDerHom`, `HomAssocDerEquiv`,
    `HomAsDerCat`, `commutatorHomLieAlgebra`, `commutatorHomLieDer`,
    `HomAssocDerHom.toCommutatorHomLieDerHom`, `homLieDerFunctor`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_23522

open CategoryTheory

universe u v w

/-! ### 1. Hom-Lie Algebras and Skew-Symmetry -/

/-- Non-multiplicative Hom-Lie algebra `(g, [·, ·], α)` over `R`. -/
@[ext]
structure NonMultHomLieAlgebra (R : Type u) (g : Type v) [CommRing R] [AddCommGroup g]
    [Module R g] extends HomModule R g where
  /-- Bilinear bracket map `[·, ·] : g →ₗ[R] g →ₗ[R] g`. -/
  bracket : g →ₗ[R] g →ₗ[R] g
  bracket_self' : ∀ x : g, bracket x x = 0
  hom_jacobi' : ∀ x y z : g,
    bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
      bracket (twist z) (bracket x y) = 0

namespace NonMultHomLieAlgebra

variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

@[simp, grind =] theorem bracket_self (L : NonMultHomLieAlgebra R g) (x : g) : L.bracket x x = 0 :=
  L.bracket_self' x

theorem hom_jacobi (L : NonMultHomLieAlgebra R g) (x y z : g) :
    L.bracket (L.twist x) (L.bracket y z) + L.bracket (L.twist y) (L.bracket z x) +
      L.bracket (L.twist z) (L.bracket x y) = 0 := L.hom_jacobi' x y z

/-- Skew-symmetry `[x, y] = -[y, x]` derived from `[x + y, x + y] = 0`. -/
theorem bracket_skew (L : NonMultHomLieAlgebra R g) (x y : g) : L.bracket x y = -L.bracket y x := by
  have h := L.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, L.bracket_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

end NonMultHomLieAlgebra

/-- Multiplicative Hom-Lie algebra `(g, [·, ·], α)` over `R`. -/
@[ext]
structure HomLieAlgebra (R : Type u) (g : Type v) [CommRing R] [AddCommGroup g]
    [Module R g] extends HomModule R g where
  /-- Bilinear bracket map `[·, ·] : g →ₗ[R] g →ₗ[R] g`. -/
  bracket : g →ₗ[R] g →ₗ[R] g
  bracket_self' : ∀ x : g, bracket x x = 0
  hom_jacobi' : ∀ x y z : g,
    bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
      bracket (twist z) (bracket x y) = 0
  map_bracket' : ∀ x y : g, twist (bracket x y) = bracket (twist x) (twist y)

namespace HomLieAlgebra

variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

/-- Underlying `NonMultHomLieAlgebra` obtained by forgetting multiplicativity. -/
def toNonMultHomLieAlgebra (L : HomLieAlgebra R g) : NonMultHomLieAlgebra R g := { L with }

@[simp, grind =] theorem bracket_self (L : HomLieAlgebra R g) (x : g) : L.bracket x x = 0 :=
  L.bracket_self' x
@[simp, grind =] theorem map_bracket (L : HomLieAlgebra R g) (x y : g) :
    L.twist (L.bracket x y) = L.bracket (L.twist x) (L.twist y) := L.map_bracket' x y

theorem hom_jacobi (L : HomLieAlgebra R g) (x y z : g) :
    L.bracket (L.twist x) (L.bracket y z) + L.bracket (L.twist y) (L.bracket z x) +
      L.bracket (L.twist z) (L.bracket x y) = 0 := L.hom_jacobi' x y z

theorem bracket_skew (L : HomLieAlgebra R g) (x y : g) : L.bracket x y = -L.bracket y x :=
  L.toNonMultHomLieAlgebra.bracket_skew x y

@[simp, grind =] theorem map_twistPow_bracket (L : HomLieAlgebra R g) (n : ℕ) (x y : g) :
    L.twistPow n (L.bracket x y) = L.bracket (L.twistPow n x) (L.twistPow n y) := by
  induction n with | zero => simp | succ _ ih => simp [ih]

/-- A Hom-Lie algebra is *regular* if its twisting endomorphism is bijective. -/
def IsRegular (L : HomLieAlgebra R g) : Prop := Function.Bijective L.twist
theorem isRegular_def (L : HomLieAlgebra R g) : L.IsRegular = Function.Bijective L.twist := rfl
@[simp, grind =] theorem isRegular_iff (L : HomLieAlgebra R g) :
    L.IsRegular ↔ Function.Bijective L.twist := Iff.rfl

end HomLieAlgebra

/-- Over a characteristic-zero field, alternating and skew-symmetric bilinear maps coincide. -/
theorem forall_bracket_self_iff_skewSymm {𝕜 : Type u} {g : Type v} [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup g] [Module 𝕜 g] (B : g →ₗ[𝕜] g →ₗ[𝕜] g) :
    (∀ x : g, B x x = 0) ↔ ∀ x y : g, B x y = -B y x := by
  refine ⟨fun halt x y ↦ ?_, fun hskew x ↦ ?_⟩
  · have h := halt (x + y)
    simp only [map_add, LinearMap.add_apply, halt, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  · have h2 : (2 : 𝕜) • B x x = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (hskew x x)
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Constructor for `HomLieAlgebra` over a characteristic-zero field from skew-symmetry. -/
def HomLieAlgebra.mkOfSkewSymm {𝕜 : Type u} {g : Type v} [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup g] [Module 𝕜 g] (twist : g →ₗ[𝕜] g) (bracket : g →ₗ[𝕜] g →ₗ[𝕜] g)
    (hskew : ∀ x y : g, bracket x y = -bracket y x)
    (hjacobi : ∀ x y z : g,
      bracket (twist x) (bracket y z) + bracket (twist y) (bracket z x) +
        bracket (twist z) (bracket x y) = 0)
    (hmult : ∀ x y : g, twist (bracket x y) = bracket (twist x) (twist y)) :
    HomLieAlgebra 𝕜 g :=
  { twist, bracket, bracket_self' := (forall_bracket_self_iff_skewSymm bracket).mpr hskew
    hom_jacobi' := hjacobi, map_bracket' := hmult }

/-! ### 2. Hom-Lie Algebras with α-Derivations -/

section HomLieDer

variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

/-- Predicate that `d : g →ₗ[R] g` is an $\alpha$-derivation of a Hom-Lie algebra `L`. -/
def IsHomLieAlphaDerivation (L : HomLieAlgebra R g) (d : g →ₗ[R] g) : Prop :=
  (∀ x : g, d (L.twist x) = L.twist (d x)) ∧
    ∀ x y : g, d (L.bracket x y) = L.bracket (d x) (L.twist y) + L.bracket (L.twist x) (d y)

theorem isHomLieAlphaDerivation_def (L : HomLieAlgebra R g) (d : g →ₗ[R] g) :
    IsHomLieAlphaDerivation L d =
      ((∀ x : g, d (L.twist x) = L.twist (d x)) ∧
        ∀ x y : g,
          d (L.bracket x y) = L.bracket (d x) (L.twist y) + L.bracket (L.twist x) (d y)) := rfl

@[simp, grind =] theorem isHomLieAlphaDerivation_iff (L : HomLieAlgebra R g) (d : g →ₗ[R] g) :
    IsHomLieAlphaDerivation L d ↔
      (∀ x : g, d (L.twist x) = L.twist (d x)) ∧
        ∀ x y : g,
          d (L.bracket x y) = L.bracket (d x) (L.twist y) + L.bracket (L.twist x) (d y) := Iff.rfl

end HomLieDer

/-- Hom-Lie algebra `(g, [·, ·], α, d)` equipped with an $\alpha$-derivation. -/
@[ext]
structure HomLieDerAlgebra (R : Type u) (g : Type v) [CommRing R] [AddCommGroup g] [Module R g]
    extends HomLieAlgebra R g where
  /-- Distinguished $\alpha$-derivation `d : g →ₗ[R] g`. -/
  deriv : g →ₗ[R] g
  deriv_twist' : ∀ x : g, deriv (twist x) = twist (deriv x)
  deriv_bracket' : ∀ x y : g,
    deriv (bracket x y) = bracket (deriv x) (twist y) + bracket (twist x) (deriv y)

namespace HomLieDerAlgebra

variable {R : Type u} {g : Type v} [CommRing R] [AddCommGroup g] [Module R g]

@[simp, grind =] theorem deriv_twist (L : HomLieDerAlgebra R g) (x : g) :
    L.deriv (L.twist x) = L.twist (L.deriv x) := L.deriv_twist' x
@[simp, grind =] theorem deriv_bracket (L : HomLieDerAlgebra R g) (x y : g) :
    L.deriv (L.bracket x y) =
      L.bracket (L.deriv x) (L.twist y) + L.bracket (L.twist x) (L.deriv y) := L.deriv_bracket' x y

theorem isHomLieAlphaDerivation_deriv (L : HomLieDerAlgebra R g) :
    IsHomLieAlphaDerivation L.toHomLieAlgebra L.deriv := ⟨L.deriv_twist, L.deriv_bracket⟩

@[simp, grind =] theorem deriv_twistPow (L : HomLieDerAlgebra R g) (n : ℕ) (x : g) :
    L.deriv (L.twistPow n x) = L.twistPow n (L.deriv x) := by
  induction n with | zero => simp | succ _ ih => simp [ih]

/-- Regularity predicate (bijectivity of `twist`) on a `HomLieDerAlgebra`. -/
def IsRegular (L : HomLieDerAlgebra R g) : Prop := Function.Bijective L.twist
theorem isRegular_def (L : HomLieDerAlgebra R g) : L.IsRegular = Function.Bijective L.twist := rfl
@[simp, grind =] theorem isRegular_iff (L : HomLieDerAlgebra R g) :
    L.IsRegular ↔ Function.Bijective L.twist := Iff.rfl

end HomLieDerAlgebra

/-! ### 3. Non-Multiplicative Hom-Algebras and Regularity -/

/-- Non-multiplicative Hom-nonassociative algebra `(A, μ, α)` over `R`. -/
@[ext]
structure NonMultHomAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomModule R A where
  /-- Bilinear multiplication map `μ : A →ₗ[R] A →ₗ[R] A`. -/
  mul : A →ₗ[R] A →ₗ[R] A

/-- Morphism of non-multiplicative Hom-nonassociative algebras. -/
@[ext]
structure NonMultHomAlgebraHom {R : Type u} [CommRing R]
    {A : Type v} [AddCommGroup A] [Module R A] {B : Type w} [AddCommGroup B] [Module R B]
    (H₁ : NonMultHomAlgebra R A) (H₂ : NonMultHomAlgebra R B)
    extends HomModuleHom H₁.toHomModule H₂.toHomModule where
  map_mul' : ∀ x y : A, toLinearMap (H₁.mul x y) = H₂.mul (toLinearMap x) (toLinearMap y)

namespace NonMultHomAlgebraHom

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]
variable {C : Type*} [AddCommGroup C] [Module R C]
variable {H₁ : NonMultHomAlgebra R A} {H₂ : NonMultHomAlgebra R B} {H₃ : NonMultHomAlgebra R C}

instance : FunLike (NonMultHomAlgebraHom H₁ H₂) A B where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

instance : LinearMapClass (NonMultHomAlgebraHom H₁ H₂) R A B where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =] theorem coe_toHomModuleHom (f : NonMultHomAlgebraHom H₁ H₂) (x : A) :
    f.toHomModuleHom x = f x := rfl
@[simp, grind =] theorem coe_toLinearMap (f : NonMultHomAlgebraHom H₁ H₂) (x : A) :
    f.toLinearMap x = f x := rfl
@[simp, grind =] theorem map_twist (f : NonMultHomAlgebraHom H₁ H₂) (x : A) :
    f (H₁.twist x) = H₂.twist (f x) := f.map_twist' x
@[simp, grind =] theorem map_mul (f : NonMultHomAlgebraHom H₁ H₂) (x y : A) :
    f (H₁.mul x y) = H₂.mul (f x) (f y) := f.map_mul' x y

/-- Identity morphism on a `NonMultHomAlgebra`. -/
def id (H : NonMultHomAlgebra R A) : NonMultHomAlgebraHom H H :=
  { HomModuleHom.id H.toHomModule with map_mul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem id_apply (H : NonMultHomAlgebra R A) (x : A) :
    NonMultHomAlgebraHom.id H x = x := rfl

/-- Composition of `NonMultHomAlgebraHom` morphisms. -/
def comp (g : NonMultHomAlgebraHom H₂ H₃) (f : NonMultHomAlgebraHom H₁ H₂) :
    NonMultHomAlgebraHom H₁ H₃ :=
  { g.toHomModuleHom.comp f.toHomModuleHom with
    map_mul' := fun x y ↦ by change g (f (H₁.mul x y)) = _; simp }
@[simp, grind =]
theorem comp_apply (g : NonMultHomAlgebraHom H₂ H₃) (f : NonMultHomAlgebraHom H₁ H₂) (x : A) :
    (g.comp f) x = g (f x) := rfl

end NonMultHomAlgebraHom

section NonMultBridges

variable {R : Type u} [CommRing R]
variable {A : Type v} [AddCommGroup A] [Module R A]
variable {B : Type w} [AddCommGroup B] [Module R B]

/-- Underlying `NonMultHomAlgebra` of a multiplicative `HomAlgebra`. -/
def HomAlgebra.toNonMultHomAlgebra (H : HomAlgebra R A) : NonMultHomAlgebra R A := { H with }
@[simp, grind =] theorem HomAlgebra.toNonMultHomAlgebra_twist (H : HomAlgebra R A) :
    (HomAlgebra.toNonMultHomAlgebra H).twist = H.twist := rfl
@[simp, grind =] theorem HomAlgebra.toNonMultHomAlgebra_mul (H : HomAlgebra R A) :
    (HomAlgebra.toNonMultHomAlgebra H).mul = H.mul := rfl

/-- Underlying `NonMultHomAlgebraHom` of a `HomAlgebraHom`. -/
def HomAlgebraHom.toNonMultHomAlgebraHom {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B}
    (f : HomAlgebraHom H₁ H₂) :
    NonMultHomAlgebraHom (HomAlgebra.toNonMultHomAlgebra H₁)
      (HomAlgebra.toNonMultHomAlgebra H₂) := { f with }
@[simp, grind =]
theorem HomAlgebraHom.toNonMultHomAlgebraHom_apply {H₁ : HomAlgebra R A} {H₂ : HomAlgebra R B}
    (f : HomAlgebraHom H₁ H₂) (x : A) : HomAlgebraHom.toNonMultHomAlgebraHom f x = f x := rfl

/-- Regularity predicate (bijectivity of `twist`) on a multiplicative `HomAlgebra`. -/
def IsRegularHomAlgebra (H : HomAlgebra R A) : Prop := Function.Bijective H.twist
theorem isRegularHomAlgebra_def (H : HomAlgebra R A) :
    IsRegularHomAlgebra H = Function.Bijective H.twist := rfl
@[simp, grind =] theorem isRegularHomAlgebra_iff (H : HomAlgebra R A) :
    IsRegularHomAlgebra H ↔ Function.Bijective H.twist := Iff.rfl

end NonMultBridges

/-! ### 4. Direct-Sum Constructions for Hom-Nonassociative and Hom-Lie Algebras -/

section DirectSumConstructions

variable {R : Type u} {A : Type v} {g : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup g] [Module R g]

/-- Direct-sum Hom-nonassociative algebra `(A × A, ⋆, α̃)` with
`(a, u) ⋆ (b, v) = (a b, u α(b) + α(a) v)`. -/
def semidirectHomAlgebra (H : HomAlgebra R A) : HomAlgebra R (A × A) where
  twist := (H.toHomModule.prod H.toHomModule).twist
  mul :=
    { toFun := fun p ↦
        { toFun := fun q ↦ (H.mul p.1 q.1, H.mul p.2 (H.twist q.1) + H.mul (H.twist p.1) q.2)
          map_add' := fun _ _ ↦ by ext <;> simp [map_add]; abel
          map_smul' := fun _ _ ↦ by ext <;> simp [map_smul, smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [map_add]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [map_smul, smul_add] }
  map_mul' p q := by
    ext
    · exact H.map_mul p.1 q.1
    · simp only [HomModule.prod_twist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add, H.map_mul]

@[simp, grind =] theorem semidirectHomAlgebra_twist_apply (H : HomAlgebra R A) (p : A × A) :
    (semidirectHomAlgebra H).twist p = (H.twist p.1, H.twist p.2) := rfl
@[simp, grind =] theorem semidirectHomAlgebra_mul_apply (H : HomAlgebra R A) (p q : A × A) :
    (semidirectHomAlgebra H).mul p q =
      (H.mul p.1 q.1, H.mul p.2 (H.twist q.1) + H.mul (H.twist p.1) q.2) := rfl

/-- First projection `p₁ : A × A → A` as a `HomAlgebraHom` from `semidirectHomAlgebra H` to `H`. -/
def semidirectFstHom (H : HomAlgebra R A) : HomAlgebraHom (semidirectHomAlgebra H) H :=
  { toLinearMap := LinearMap.fst R A A, map_twist' := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem semidirectFstHom_apply (H : HomAlgebra R A) (p : A × A) :
    semidirectFstHom H p = p.1 := rfl

/-- Direct-sum Hom-Lie algebra `(g × g, [·, ·]_{g⊕g}, α̃)` with
`[(x, u), (y, v)] = ([x, y], [u, α(y)] + [α(x), v])`. -/
def directSumHomLieAlgebra (L : HomLieAlgebra R g) : HomLieAlgebra R (g × g) where
  twist := (L.toHomModule.prod L.toHomModule).twist
  bracket :=
    { toFun := fun p ↦
        { toFun := fun q ↦
            (L.bracket p.1 q.1, L.bracket p.2 (L.twist q.1) + L.bracket (L.twist p.1) q.2)
          map_add' := fun _ _ ↦ by ext <;> simp [map_add]; abel
          map_smul' := fun _ _ ↦ by ext <;> simp [map_smul, smul_add] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [map_add]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [map_smul, smul_add] }
  bracket_self' p := by
    ext
    · exact L.bracket_self p.1
    · simp only [LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_zero]
      rw [L.bracket_skew p.2 (L.twist p.1), neg_add_cancel]
  hom_jacobi' p q r := by
    ext
    · exact L.hom_jacobi p.1 q.1 r.1
    · simp only [HomModule.prod_twist_apply, LinearMap.coe_mk, AddHom.coe_mk, Prod.snd_add,
        Prod.snd_zero, map_add, L.map_bracket]
      have h1 := L.hom_jacobi p.2 (L.twist q.1) (L.twist r.1)
      have h2 := L.hom_jacobi q.2 (L.twist r.1) (L.twist p.1)
      have h3 := L.hom_jacobi r.2 (L.twist p.1) (L.twist q.1)
      trans (L.bracket (L.twist p.2) (L.bracket (L.twist q.1) (L.twist r.1)) +
          L.bracket (L.twist (L.twist q.1)) (L.bracket (L.twist r.1) p.2) +
          L.bracket (L.twist (L.twist r.1)) (L.bracket p.2 (L.twist q.1))) +
        (L.bracket (L.twist q.2) (L.bracket (L.twist r.1) (L.twist p.1)) +
          L.bracket (L.twist (L.twist r.1)) (L.bracket (L.twist p.1) q.2) +
          L.bracket (L.twist (L.twist p.1)) (L.bracket q.2 (L.twist r.1))) +
        (L.bracket (L.twist r.2) (L.bracket (L.twist p.1) (L.twist q.1)) +
          L.bracket (L.twist (L.twist p.1)) (L.bracket (L.twist q.1) r.2) +
          L.bracket (L.twist (L.twist q.1)) (L.bracket r.2 (L.twist p.1)))
      · abel
      · rw [h1, h2, h3, add_zero, add_zero]
  map_bracket' p q := by
    ext
    · exact L.map_bracket p.1 q.1
    · simp only [HomModule.prod_twist_apply, LinearMap.coe_mk, AddHom.coe_mk, map_add,
        L.map_bracket]

@[simp, grind =] theorem directSumHomLieAlgebra_twist_apply (L : HomLieAlgebra R g) (p : g × g) :
    (directSumHomLieAlgebra L).twist p = (L.twist p.1, L.twist p.2) := rfl
@[simp, grind =]
theorem directSumHomLieAlgebra_bracket_apply (L : HomLieAlgebra R g) (p q : g × g) :
    (directSumHomLieAlgebra L).bracket p q =
      (L.bracket p.1 q.1, L.bracket p.2 (L.twist q.1) + L.bracket (L.twist p.1) q.2) := rfl

end DirectSumConstructions

/-! ### 5. Hom-Nonassociative and Hom-Associative Algebras with α-Derivations -/

section HomAlphaDer

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Predicate that `D : A →ₗ[R] A` is an $\alpha$-derivation of a Hom-nonassociative algebra `H`. -/
def IsHomAlphaDerivation (H : HomAlgebra R A) (D : A →ₗ[R] A) : Prop :=
  (∀ a : A, D (H.twist a) = H.twist (D a)) ∧
    ∀ a b : A, D (H.mul a b) = H.mul (D a) (H.twist b) + H.mul (H.twist a) (D b)

theorem isHomAlphaDerivation_def (H : HomAlgebra R A) (D : A →ₗ[R] A) :
    IsHomAlphaDerivation H D =
      ((∀ a : A, D (H.twist a) = H.twist (D a)) ∧
        ∀ a b : A, D (H.mul a b) = H.mul (D a) (H.twist b) + H.mul (H.twist a) (D b)) := rfl

@[simp, grind =] theorem isHomAlphaDerivation_iff (H : HomAlgebra R A) (D : A →ₗ[R] A) :
    IsHomAlphaDerivation H D ↔
      (∀ a : A, D (H.twist a) = H.twist (D a)) ∧
        ∀ a b : A, D (H.mul a b) = H.mul (D a) (H.twist b) + H.mul (H.twist a) (D b) := Iff.rfl

end HomAlphaDer

/-- Hom-nonassociative algebra `(A, μ, α, D)` equipped with an $\alpha$-derivation. -/
@[ext]
structure HomNonAssocDerAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A]
    [Module R A] extends HomAlgebra R A where
  /-- Distinguished $\alpha$-derivation `D : A →ₗ[R] A`. -/
  deriv : A →ₗ[R] A
  deriv_twist' : ∀ a : A, deriv (twist a) = twist (deriv a)
  deriv_mul' : ∀ a b : A, deriv (mul a b) = mul (deriv a) (twist b) + mul (twist a) (deriv b)

namespace HomNonAssocDerAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

@[simp, grind =] theorem deriv_twist (H : HomNonAssocDerAlgebra R A) (a : A) :
    H.deriv (H.twist a) = H.twist (H.deriv a) := H.deriv_twist' a
@[simp, grind =] theorem deriv_mul (H : HomNonAssocDerAlgebra R A) (a b : A) :
    H.deriv (H.mul a b) = H.mul (H.deriv a) (H.twist b) + H.mul (H.twist a) (H.deriv b) :=
  H.deriv_mul' a b

theorem isHomAlphaDerivation_deriv (H : HomNonAssocDerAlgebra R A) :
    IsHomAlphaDerivation H.toHomAlgebra H.deriv := ⟨H.deriv_twist, H.deriv_mul⟩

/-- Three-term twisted Leibniz expansion of `deriv` on `homAssociator`. -/
theorem deriv_homAssociator (H : HomNonAssocDerAlgebra R A) (u v w : A) :
    H.deriv (H.toHomAlgebra.homAssociator u v w) =
      H.toHomAlgebra.homAssociator (H.deriv u) (H.twist v) (H.twist w) +
        H.toHomAlgebra.homAssociator (H.twist u) (H.deriv v) (H.twist w) +
        H.toHomAlgebra.homAssociator (H.twist u) (H.twist v) (H.deriv w) := by
  simp only [HomAlgebra.homAssociator_def, map_sub, H.deriv_mul, H.deriv_twist, H.map_mul,
    map_add, LinearMap.add_apply]; abel

end HomNonAssocDerAlgebra

/-- Hom-associative algebra `(A, μ, α, D)` equipped with an $\alpha$-derivation. -/
@[ext]
structure HomAssocDerAlgebra (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
    extends HomNonAssocDerAlgebra R A where
  homAssociator_eq_zero' : ∀ a b c : A, toHomAlgebra.homAssociator a b c = 0

namespace HomAssocDerAlgebra

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

instance instIsHomAssociative (H : HomAssocDerAlgebra R A) : H.toHomAlgebra.IsHomAssociative where
  homAssociator_eq_zero := H.homAssociator_eq_zero'

@[simp, grind =] theorem homAssociator_eq_zero (H : HomAssocDerAlgebra R A) (a b c : A) :
    H.toHomAlgebra.homAssociator a b c = 0 := H.homAssociator_eq_zero' a b c

/-- Hom-associativity in equality form `α(a) (b c) = (a b) α(c)`. -/
theorem mul_twist_assoc (H : HomAssocDerAlgebra R A) (a b c : A) :
    H.mul (H.twist a) (H.mul b c) = H.mul (H.mul a b) (H.twist c) :=
  (HomAlgebra.IsHomAssociative.mul_mul_twist (H := H.toHomAlgebra) a b c).symm

/-- Regularity predicate (bijectivity of `twist`) on a `HomAssocDerAlgebra`. -/
def IsRegular (H : HomAssocDerAlgebra R A) : Prop := Function.Bijective H.twist
theorem isRegular_def (H : HomAssocDerAlgebra R A) :
    H.IsRegular = Function.Bijective H.twist := rfl
@[simp, grind =] theorem isRegular_iff (H : HomAssocDerAlgebra R A) :
    H.IsRegular ↔ Function.Bijective H.twist := Iff.rfl

end HomAssocDerAlgebra

/-! ### 6. Hom-Ideals and Quotient Hom-Algebras -/

section Quotients

variable {R : Type u} {A : Type v} {B : Type w} [CommRing R]
variable [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Two-sided multiplicative ideal predicate under `μ : A →ₗ[R] A →ₗ[R] A`. -/
def IsTwoSidedMulIdeal (μ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) : Prop :=
  ∀ a x : A, x ∈ I → μ a x ∈ I ∧ μ x a ∈ I
theorem isTwoSidedMulIdeal_def (μ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTwoSidedMulIdeal μ I = ∀ a x : A, x ∈ I → μ a x ∈ I ∧ μ x a ∈ I := rfl
@[simp, grind =] theorem isTwoSidedMulIdeal_iff (μ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) :
    IsTwoSidedMulIdeal μ I ↔ ∀ a x : A, x ∈ I → μ a x ∈ I ∧ μ x a ∈ I := Iff.rfl

/-- Hom-ideal predicate: two-sided multiplicative ideal invariant under `H.twist`. -/
def IsHomIdeal (H : HomAlgebra R A) (I : Submodule R A) : Prop :=
  IsTwoSidedMulIdeal H.mul I ∧ ∀ x ∈ I, H.twist x ∈ I
theorem isHomIdeal_def (H : HomAlgebra R A) (I : Submodule R A) :
    IsHomIdeal H I = (IsTwoSidedMulIdeal H.mul I ∧ ∀ x ∈ I, H.twist x ∈ I) := rfl
@[simp, grind =] theorem isHomIdeal_iff (H : HomAlgebra R A) (I : Submodule R A) :
    IsHomIdeal H I ↔ IsTwoSidedMulIdeal H.mul I ∧ ∀ x ∈ I, H.twist x ∈ I := Iff.rfl

/-- Induced bilinear multiplication on `A ⧸ I` from a two-sided multiplicative ideal `I`. -/
def quotientMul (μ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) (hI : IsTwoSidedMulIdeal μ I) :
    (A ⧸ I) →ₗ[R] (A ⧸ I) →ₗ[R] (A ⧸ I) :=
  LinearMap.liftQ₂ I I (LinearMap.compr₂ μ I.mkQ)
    (fun x hx ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun y ↦ by
      simp [Submodule.Quotient.mk_eq_zero, (hI y x hx).2])
    (fun y hy ↦ LinearMap.mem_ker.mpr <| LinearMap.ext fun x ↦ by
      simp [Submodule.Quotient.mk_eq_zero, (hI x y hy).1])

@[simp, grind =]
theorem quotientMul_mk (μ : A →ₗ[R] A →ₗ[R] A) (I : Submodule R A) (hI : IsTwoSidedMulIdeal μ I)
    (x y : A) :
    quotientMul μ I hI (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (μ x y) := rfl

/-- Quotient Hom-nonassociative algebra `H / I` by a Hom-ideal `I`. -/
def quotientHomAlgebra (H : HomAlgebra R A) (I : Submodule R A) (hI : IsHomIdeal H I) :
    HomAlgebra R (A ⧸ I) where
  twist := I.mapQ I H.twist (fun x hx ↦ hI.2 x hx)
  mul := quotientMul H.mul I hI.1
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact congrArg Submodule.Quotient.mk (H.map_mul x y)

@[simp, grind =] theorem quotientHomAlgebra_twist_mk (H : HomAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H I) (x : A) :
    (quotientHomAlgebra H I hI).twist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.twist x) := rfl
@[simp, grind =] theorem quotientHomAlgebra_mul_mk (H : HomAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H I) (x y : A) :
    (quotientHomAlgebra H I hI).mul (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.mul x y) := rfl

/-- Canonical quotient morphism `π : H → H / I` of Hom-nonassociative algebras. -/
def quotientMkHomAlgebraHom (H : HomAlgebra R A) (I : Submodule R A) (hI : IsHomIdeal H I) :
    HomAlgebraHom H (quotientHomAlgebra H I hI) :=
  { toLinearMap := I.mkQ, map_twist' := fun _ ↦ rfl, map_mul' := fun _ _ ↦ rfl }
@[simp, grind =] theorem quotientMkHomAlgebraHom_apply (H : HomAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H I) (x : A) :
    quotientMkHomAlgebraHom H I hI x = Submodule.Quotient.mk x := rfl

/-- Universal lifting of a Hom-algebra morphism `f : H → H₂` vanishing on `I` to `H / I → H₂`. -/
def quotientLiftHomAlgebraHom {H : HomAlgebra R A} {H₂ : HomAlgebra R B} (I : Submodule R A)
    (hI : IsHomIdeal H I) (f : HomAlgebraHom H H₂) (hf : ∀ x ∈ I, f x = 0) :
    HomAlgebraHom (quotientHomAlgebra H I hI) H₂ where
  toLinearMap := I.liftQ f.toLinearMap (fun x hx ↦ LinearMap.mem_ker.mpr (hf x hx))
  map_twist' := by rintro ⟨x⟩; exact f.map_twist x
  map_mul' := by rintro ⟨x⟩ ⟨y⟩; exact f.map_mul x y

@[simp, grind =] theorem quotientLiftHomAlgebraHom_mk {H : HomAlgebra R A} {H₂ : HomAlgebra R B}
    (I : Submodule R A) (hI : IsHomIdeal H I) (f : HomAlgebraHom H H₂)
    (hf : ∀ x ∈ I, f x = 0) (x : A) :
    quotientLiftHomAlgebraHom I hI f hf (Submodule.Quotient.mk x) = f x := rfl

/-- Quotient `HomNonAssocDerAlgebra` by a `deriv`-invariant Hom-ideal `I`. -/
def quotientHomNonAssocDerAlgebra (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I) :
    HomNonAssocDerAlgebra R (A ⧸ I) where
  toHomAlgebra := quotientHomAlgebra H.toHomAlgebra I hI
  deriv := I.mapQ I H.deriv (fun x hx ↦ hD x hx)
  deriv_twist' := by rintro ⟨x⟩; exact congrArg Submodule.Quotient.mk (H.deriv_twist x)
  deriv_mul' := by
    rintro ⟨x⟩ ⟨y⟩
    change Submodule.Quotient.mk (H.deriv (H.mul x y)) =
      Submodule.Quotient.mk (H.mul (H.deriv x) (H.twist y) + H.mul (H.twist x) (H.deriv y))
    exact congrArg Submodule.Quotient.mk (H.deriv_mul x y)

@[simp, grind =]
theorem quotientHomNonAssocDerAlgebra_deriv_mk (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I) (x : A) :
    (quotientHomNonAssocDerAlgebra H I hI hD).deriv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.deriv x) := rfl

/-- Quotient `HomAssocDerAlgebra` when `I` contains all Hom-associators of `H`. -/
def quotientHomAssocDerAlgebra (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I)
    (hAssoc : ∀ u v w : A, H.toHomAlgebra.homAssociator u v w ∈ I) :
    HomAssocDerAlgebra R (A ⧸ I) where
  toHomNonAssocDerAlgebra := quotientHomNonAssocDerAlgebra H I hI hD
  homAssociator_eq_zero' := by
    rintro ⟨u⟩ ⟨v⟩ ⟨w⟩; exact (Submodule.Quotient.mk_eq_zero I).mpr (hAssoc u v w)

@[simp, grind =]
theorem quotientHomAssocDerAlgebra_twist_mk (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I)
    (hAssoc : ∀ u v w : A, H.toHomAlgebra.homAssociator u v w ∈ I) (x : A) :
    (quotientHomAssocDerAlgebra H I hI hD hAssoc).twist (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.twist x) := rfl
@[simp, grind =]
theorem quotientHomAssocDerAlgebra_mul_mk (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I)
    (hAssoc : ∀ u v w : A, H.toHomAlgebra.homAssociator u v w ∈ I) (x y : A) :
    (quotientHomAssocDerAlgebra H I hI hD hAssoc).mul
        (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (H.mul x y) := rfl
@[simp, grind =]
theorem quotientHomAssocDerAlgebra_deriv_mk (H : HomNonAssocDerAlgebra R A) (I : Submodule R A)
    (hI : IsHomIdeal H.toHomAlgebra I) (hD : ∀ x ∈ I, H.deriv x ∈ I)
    (hAssoc : ∀ u v w : A, H.toHomAlgebra.homAssociator u v w ∈ I) (x : A) :
    (quotientHomAssocDerAlgebra H I hI hD hAssoc).deriv (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (H.deriv x) := rfl

end Quotients

/-! ### 7. Yau Twisting of Lie and Associative Algebras with Derivations & Heisenberg Example -/

section YauTwisting

variable {R : Type u} {g : Type v} [CommRing R] [LieRing g] [LieAlgebra R g]

/-- Yau twist `(g, α ∘ [·, ·], α)` of a Lie algebra `g` along `α : g →ₗ⁅R⁆ g`. -/
def twistHomLieOfLie (α : g →ₗ⁅R⁆ g) : HomLieAlgebra R g where
  twist := α.toLinearMap
  bracket :=
    { toFun := fun x ↦ α.toLinearMap.comp (LieAlgebra.ad R g x)
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  bracket_self' _ := by simp
  hom_jacobi' x y z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LieHom.coe_toLinearMap,
      LieAlgebra.ad_apply, ← α.map_lie]
    rw [← map_add, ← map_add, ← map_add, ← map_add, lie_jacobi, map_zero, map_zero]
  map_bracket' _ _ := by simp

@[simp, grind =] theorem twistHomLieOfLie_twist_apply (α : g →ₗ⁅R⁆ g) (x : g) :
    (twistHomLieOfLie α).twist x = α x := rfl
@[simp, grind =] theorem twistHomLieOfLie_bracket_apply (α : g →ₗ⁅R⁆ g) (x y : g) :
    (twistHomLieOfLie α).bracket x y = α ⁅x, y⁆ := rfl

/-- Yau twist `(g, α ∘ [·, ·], α, α ∘ δ)` of a Lie algebra `g` with derivation `δ` along a
commuting Lie algebra endomorphism `α`. -/
def twistHomLieDerOfLie (δ : LieDerivation R g g) (α : g →ₗ⁅R⁆ g)
    (hcomm : ∀ x : g, α (δ x) = δ (α x)) : HomLieDerAlgebra R g where
  toHomLieAlgebra := twistHomLieOfLie α
  deriv := α.toLinearMap.comp (δ : g →ₗ[R] g)
  deriv_twist' x := by change α (δ (α x)) = α (α (δ x)); rw [← hcomm]
  deriv_bracket' x y := by
    change α (δ (α ⁅x, y⁆)) = α ⁅α (δ x), α y⁆ + α ⁅α x, α (δ y)⁆
    have h1 : α (δ (α ⁅x, y⁆)) = α (α (δ ⁅x, y⁆)) := congrArg α (hcomm ⁅x, y⁆).symm
    rw [h1, δ.apply_lie_eq_add x y, map_add, map_add, add_comm]
    congr 1 <;> simp

@[simp, grind =] theorem twistHomLieDerOfLie_twist_apply (δ : LieDerivation R g g)
    (α : g →ₗ⁅R⁆ g) (hcomm : ∀ x : g, α (δ x) = δ (α x)) (x : g) :
    (twistHomLieDerOfLie δ α hcomm).twist x = α x := rfl
@[simp, grind =] theorem twistHomLieDerOfLie_bracket_apply (δ : LieDerivation R g g)
    (α : g →ₗ⁅R⁆ g) (hcomm : ∀ x : g, α (δ x) = δ (α x)) (x y : g) :
    (twistHomLieDerOfLie δ α hcomm).bracket x y = α ⁅x, y⁆ := rfl
@[simp, grind =] theorem twistHomLieDerOfLie_deriv_apply (δ : LieDerivation R g g)
    (α : g →ₗ⁅R⁆ g) (hcomm : ∀ x : g, α (δ x) = δ (α x)) (x : g) :
    (twistHomLieDerOfLie δ α hcomm).deriv x = α (δ x) := rfl

end YauTwisting

/-- 3-dimensional Heisenberg Lie algebra `𝔥` over `𝕜` with `[x, y] = z` and central `z`. -/
@[ext]
structure HeisenbergLie (𝕜 : Type u) where
  /-- First generator coordinate (`x`). -/
  xCoord : 𝕜
  /-- Second generator coordinate (`y`). -/
  yCoord : 𝕜
  /-- Central generator coordinate (`z`). -/
  zCoord : 𝕜

namespace HeisenbergLie

variable {𝕜 : Type u} [CommRing 𝕜]

instance : Zero (HeisenbergLie 𝕜) := ⟨⟨0, 0, 0⟩⟩
instance : Add (HeisenbergLie 𝕜) :=
  ⟨fun u v ↦ ⟨u.xCoord + v.xCoord, u.yCoord + v.yCoord, u.zCoord + v.zCoord⟩⟩
instance : Neg (HeisenbergLie 𝕜) := ⟨fun u ↦ ⟨-u.xCoord, -u.yCoord, -u.zCoord⟩⟩
instance : Sub (HeisenbergLie 𝕜) :=
  ⟨fun u v ↦ ⟨u.xCoord - v.xCoord, u.yCoord - v.yCoord, u.zCoord - v.zCoord⟩⟩
instance : SMul ℕ (HeisenbergLie 𝕜) := ⟨fun n u ↦ ⟨n • u.xCoord, n • u.yCoord, n • u.zCoord⟩⟩
instance : SMul ℤ (HeisenbergLie 𝕜) := ⟨fun n u ↦ ⟨n • u.xCoord, n • u.yCoord, n • u.zCoord⟩⟩
instance : SMul 𝕜 (HeisenbergLie 𝕜) := ⟨fun r u ↦ ⟨r * u.xCoord, r * u.yCoord, r * u.zCoord⟩⟩

@[simp] theorem zero_xCoord : (0 : HeisenbergLie 𝕜).xCoord = 0 := rfl
@[simp] theorem zero_yCoord : (0 : HeisenbergLie 𝕜).yCoord = 0 := rfl
@[simp] theorem zero_zCoord : (0 : HeisenbergLie 𝕜).zCoord = 0 := rfl
@[simp] theorem add_xCoord (u v : HeisenbergLie 𝕜) : (u + v).xCoord = u.xCoord + v.xCoord := rfl
@[simp] theorem add_yCoord (u v : HeisenbergLie 𝕜) : (u + v).yCoord = u.yCoord + v.yCoord := rfl
@[simp] theorem add_zCoord (u v : HeisenbergLie 𝕜) : (u + v).zCoord = u.zCoord + v.zCoord := rfl
@[simp] theorem neg_xCoord (u : HeisenbergLie 𝕜) : (-u).xCoord = -u.xCoord := rfl
@[simp] theorem neg_yCoord (u : HeisenbergLie 𝕜) : (-u).yCoord = -u.yCoord := rfl
@[simp] theorem neg_zCoord (u : HeisenbergLie 𝕜) : (-u).zCoord = -u.zCoord := rfl
@[simp] theorem sub_xCoord (u v : HeisenbergLie 𝕜) : (u - v).xCoord = u.xCoord - v.xCoord := rfl
@[simp] theorem sub_yCoord (u v : HeisenbergLie 𝕜) : (u - v).yCoord = u.yCoord - v.yCoord := rfl
@[simp] theorem sub_zCoord (u v : HeisenbergLie 𝕜) : (u - v).zCoord = u.zCoord - v.zCoord := rfl
@[simp] theorem smul_xCoord (r : 𝕜) (u : HeisenbergLie 𝕜) : (r • u).xCoord = r * u.xCoord := rfl
@[simp] theorem smul_yCoord (r : 𝕜) (u : HeisenbergLie 𝕜) : (r • u).yCoord = r * u.yCoord := rfl
@[simp] theorem smul_zCoord (r : 𝕜) (u : HeisenbergLie 𝕜) : (r • u).zCoord = r * u.zCoord := rfl

instance : AddCommGroup (HeisenbergLie 𝕜) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul n u := n • u
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul n u := n • u
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _

instance : Module 𝕜 (HeisenbergLie 𝕜) where
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

instance : Bracket (HeisenbergLie 𝕜) (HeisenbergLie 𝕜) :=
  ⟨fun u v ↦ ⟨0, 0, u.xCoord * v.yCoord - u.yCoord * v.xCoord⟩⟩

@[simp] theorem bracket_def (u v : HeisenbergLie 𝕜) :
    ⁅u, v⁆ = ⟨0, 0, u.xCoord * v.yCoord - u.yCoord * v.xCoord⟩ := rfl

instance : LieRing (HeisenbergLie 𝕜) where
  add_lie _ _ _ := by ext <;> simp; ring
  lie_add _ _ _ := by ext <;> simp; ring
  lie_self _ := by ext <;> simp; ring
  leibniz_lie _ _ _ := by ext <;> simp

instance : LieAlgebra 𝕜 (HeisenbergLie 𝕜) where lie_smul _ _ _ := by ext <;> simp; ring

variable (𝕜) in
/-- Linear equivalence between `HeisenbergLie 𝕜` and `Fin 3 → 𝕜`. -/
def equivFin3 : HeisenbergLie 𝕜 ≃ₗ[𝕜] (Fin 3 → 𝕜) where
  toFun u := ![u.xCoord, u.yCoord, u.zCoord]
  invFun f := ⟨f 0, f 1, f 2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by funext i; fin_cases i <;> rfl
  map_add' _ _ := by funext i; fin_cases i <;> rfl
  map_smul' _ _ := by funext i; fin_cases i <;> rfl

end HeisenbergLie

section HeisenbergExample

variable {𝕜 : Type u} [CommRing 𝕜]

/-- Basis generator `x = (1, 0, 0)` of `HeisenbergLie 𝕜`. -/
def heisenbergX : HeisenbergLie 𝕜 := ⟨1, 0, 0⟩
/-- Basis generator `y = (0, 1, 0)` of `HeisenbergLie 𝕜`. -/
def heisenbergY : HeisenbergLie 𝕜 := ⟨0, 1, 0⟩
/-- Central basis generator `z = (0, 0, 1)` of `HeisenbergLie 𝕜`. -/
def heisenbergZ : HeisenbergLie 𝕜 := ⟨0, 0, 1⟩

variable (𝕜) in
/-- Standard `Fin 3`-indexed basis `(x, y, z)` of `HeisenbergLie 𝕜`. -/
noncomputable def heisenbergBasis : Module.Basis (Fin 3) 𝕜 (HeisenbergLie 𝕜) :=
  (Pi.basisFun 𝕜 (Fin 3)).map (HeisenbergLie.equivFin3 𝕜).symm

@[simp] theorem heisenbergBasis_zero : heisenbergBasis 𝕜 0 = heisenbergX := by
  ext <;> simp [heisenbergBasis, HeisenbergLie.equivFin3, heisenbergX]
@[simp] theorem heisenbergBasis_one : heisenbergBasis 𝕜 1 = heisenbergY := by
  ext <;> simp [heisenbergBasis, HeisenbergLie.equivFin3, heisenbergY]
@[simp] theorem heisenbergBasis_two : heisenbergBasis 𝕜 2 = heisenbergZ := by
  ext <;> simp [heisenbergBasis, HeisenbergLie.equivFin3, heisenbergZ]

theorem heisenberg_lie_x_y :
    ⁅(heisenbergX : HeisenbergLie 𝕜), (heisenbergY : HeisenbergLie 𝕜)⁆ =
      (heisenbergZ : HeisenbergLie 𝕜) := by
  ext <;> simp [heisenbergX, heisenbergY, heisenbergZ]
theorem heisenberg_lie_x_z :
    ⁅(heisenbergX : HeisenbergLie 𝕜), (heisenbergZ : HeisenbergLie 𝕜)⁆ =
      (0 : HeisenbergLie 𝕜) := by
  ext <;> simp [heisenbergX, heisenbergZ]
theorem heisenberg_lie_y_z :
    ⁅(heisenbergY : HeisenbergLie 𝕜), (heisenbergZ : HeisenbergLie 𝕜)⁆ =
      (0 : HeisenbergLie 𝕜) := by
  ext <;> simp [heisenbergY, heisenbergZ]

variable (𝕜) in
/-- Diagonal Lie algebra endomorphism `α(x) = 2x, α(y) = 3y, α(z) = 6z` of `HeisenbergLie 𝕜`. -/
def heisenbergAlpha : HeisenbergLie 𝕜 →ₗ⁅𝕜⁆ HeisenbergLie 𝕜 where
  toFun u := ⟨2 * u.xCoord, 3 * u.yCoord, 6 * u.zCoord⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  map_lie' := by intro _ _; ext <;> simp; ring

variable (𝕜) in
/-- Diagonal Lie derivation `δ(x) = x, δ(y) = 2y, δ(z) = 3z` of `HeisenbergLie 𝕜`. -/
def heisenbergDelta : LieDerivation 𝕜 (HeisenbergLie 𝕜) (HeisenbergLie 𝕜) where
  toFun u := ⟨u.xCoord, 2 * u.yCoord, 3 * u.zCoord⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring
  leibniz' _ _ := by ext <;> simp; ring

variable (𝕜) in
theorem heisenbergAlpha_comm_delta (u : HeisenbergLie 𝕜) :
    heisenbergAlpha 𝕜 (heisenbergDelta 𝕜 u) = heisenbergDelta 𝕜 (heisenbergAlpha 𝕜 u) := by
  ext <;> simp [heisenbergAlpha, heisenbergDelta] <;> ring

variable (𝕜) in
/-- Twisted Heisenberg `HomLieDerAlgebra` `(𝔥, [·, ·]_α, α, α ∘ δ)`. -/
def heisenbergHomLieDer : HomLieDerAlgebra 𝕜 (HeisenbergLie 𝕜) :=
  twistHomLieDerOfLie (heisenbergDelta 𝕜) (heisenbergAlpha 𝕜) (heisenbergAlpha_comm_delta 𝕜)

@[simp] theorem heisenbergHomLieDer_bracket_x_y :
    (heisenbergHomLieDer 𝕜).bracket heisenbergX heisenbergY = (6 : 𝕜) • heisenbergZ := by
  ext <;> simp [heisenbergHomLieDer, heisenbergAlpha, heisenbergX, heisenbergY, heisenbergZ]
@[simp] theorem heisenbergHomLieDer_deriv_x :
    (heisenbergHomLieDer 𝕜).deriv heisenbergX = (2 : 𝕜) • heisenbergX := by
  ext <;> simp [heisenbergHomLieDer, heisenbergAlpha, heisenbergDelta, heisenbergX]
@[simp] theorem heisenbergHomLieDer_deriv_y :
    (heisenbergHomLieDer 𝕜).deriv heisenbergY = (6 : 𝕜) • heisenbergY := by
  ext <;> simp [heisenbergHomLieDer, heisenbergAlpha, heisenbergDelta, heisenbergY]; ring
@[simp] theorem heisenbergHomLieDer_deriv_z :
    (heisenbergHomLieDer 𝕜).deriv heisenbergZ = (18 : 𝕜) • heisenbergZ := by
  ext <;> simp [heisenbergHomLieDer, heisenbergAlpha, heisenbergDelta, heisenbergZ]; ring

end HeisenbergExample

instance instFiniteDimensionalHeisenbergLie (𝕜 : Type u) [Field 𝕜] :
    FiniteDimensional 𝕜 (HeisenbergLie 𝕜) :=
  (heisenbergBasis 𝕜).finiteDimensional_of_finite

/-- Over a field `𝕜` of characteristic zero, `heisenbergHomLieDer 𝕜` is regular. -/
theorem heisenbergHomLieDer_isRegular (𝕜 : Type u) [Field 𝕜] [CharZero 𝕜] :
    (heisenbergHomLieDer 𝕜).IsRegular := by
  rw [HomLieDerAlgebra.isRegular_iff]
  have h2 : (2 : 𝕜) ≠ 0 := by norm_num
  have h3 : (3 : 𝕜) ≠ 0 := by norm_num
  have h6 : (6 : 𝕜) ≠ 0 := by norm_num
  refine ⟨fun u v huv ↦ ?_, fun v ↦ ⟨⟨2⁻¹ * v.xCoord, 3⁻¹ * v.yCoord, 6⁻¹ * v.zCoord⟩, ?_⟩⟩
  · ext
    · exact mul_left_cancel₀ h2 (congrArg HeisenbergLie.xCoord huv)
    · exact mul_left_cancel₀ h3 (congrArg HeisenbergLie.yCoord huv)
    · exact mul_left_cancel₀ h6 (congrArg HeisenbergLie.zCoord huv)
  · ext <;> simp [heisenbergHomLieDer, heisenbergAlpha, h2, h3, h6]

section TwistNonUnitalAlg

variable {R : Type u} {A : Type v} [CommRing R] [NonUnitalRing A]
variable [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]

/-- Twisting a non-unital associative `R`-algebra `A` with derivation `Δ ∈ Der_R(A)` along a
commuting algebra endomorphism `α` yields `(A, α ∘ *, α, α ∘ Δ)`. -/
def twistHomAssocDerOfNonUnitalAlg (Δ : TauCeti.derivationLieAlgebra R A) (α : A →ₙₐ[R] A)
    (hcomm : ∀ a : A, α ((Δ : Module.End R A) a) = (Δ : Module.End R A) (α a)) :
    HomAssocDerAlgebra R A where
  toHomAlgebra := HomAlgebra.ofNonUnitalAlgTwist α
  deriv := (α : A →ₗ[R] A).comp (Δ : Module.End R A)
  deriv_twist' a := by
    change α ((Δ : Module.End R A) (α a)) = α (α ((Δ : Module.End R A) a))
    rw [← hcomm]
  deriv_mul' a b := by
    change α ((Δ : Module.End R A) (α (a * b))) =
      α (α ((Δ : Module.End R A) a) * α b) + α (α a * α ((Δ : Module.End R A) b))
    rw [← hcomm (a * b), TauCeti.derivationLieAlgebra.leibniz Δ a b, map_add, map_add]
    congr 2 <;> exact _root_.map_mul α _ _
  homAssociator_eq_zero' :=
    (HomAlgebra.isHomAssociative_ofNonUnitalAlgTwist α).homAssociator_eq_zero

@[simp, grind =]
theorem twistHomAssocDerOfNonUnitalAlg_twist_apply (Δ : TauCeti.derivationLieAlgebra R A)
    (α : A →ₙₐ[R] A) (hcomm : ∀ a : A, α ((Δ : Module.End R A) a) = (Δ : Module.End R A) (α a))
    (a : A) : (twistHomAssocDerOfNonUnitalAlg Δ α hcomm).twist a = α a := rfl
@[simp, grind =]
theorem twistHomAssocDerOfNonUnitalAlg_mul_apply (Δ : TauCeti.derivationLieAlgebra R A)
    (α : A →ₙₐ[R] A) (hcomm : ∀ a : A, α ((Δ : Module.End R A) a) = (Δ : Module.End R A) (α a))
    (a b : A) : (twistHomAssocDerOfNonUnitalAlg Δ α hcomm).mul a b = α (a * b) := rfl
@[simp, grind =]
theorem twistHomAssocDerOfNonUnitalAlg_deriv_apply (Δ : TauCeti.derivationLieAlgebra R A)
    (α : A →ₙₐ[R] A) (hcomm : ∀ a : A, α ((Δ : Module.End R A) a) = (Δ : Module.End R A) (α a))
    (a : A) :
    (twistHomAssocDerOfNonUnitalAlg Δ α hcomm).deriv a = α ((Δ : Module.End R A) a) := rfl

end TwistNonUnitalAlg

/-! ### 8. Hom-Modules, Hom-Lie Modules, and Left Hom-Associative Modules -/

/-- Hom-Lie module `(V, α_V, ρ)` over a Hom-Lie algebra `L = (g, [·, ·], α)`. -/
@[ext]
structure HomLieModule {R : Type u} {g : Type v} {M : Type w} [CommRing R]
    [AddCommGroup g] [Module R g] [AddCommGroup M] [Module R M]
    (L : HomLieAlgebra R g) (V : HomModule R M) where
  /-- Representation map `ρ : g →ₗ[R] Module.End R M`. -/
  rho : g →ₗ[R] Module.End R M
  rho_twist' : ∀ (x : g) (v : M), rho (L.twist x) (V.twist v) = V.twist (rho x v)
  rho_bracket' : ∀ (x y : g) (v : M),
    rho (L.bracket x y) (V.twist v) = rho (L.twist x) (rho y v) - rho (L.twist y) (rho x v)

namespace HomLieModule

variable {R : Type u} {g : Type v} {M : Type w} [CommRing R]
variable [AddCommGroup g] [Module R g] [AddCommGroup M] [Module R M]
variable {L : HomLieAlgebra R g} {V : HomModule R M}

@[simp, grind =] theorem rho_twist (P : HomLieModule L V) (x : g) (v : M) :
    P.rho (L.twist x) (V.twist v) = V.twist (P.rho x v) := P.rho_twist' x v
theorem rho_comp_twist (P : HomLieModule L V) (x : g) :
    (P.rho (L.twist x)).comp V.twist = V.twist.comp (P.rho x) := LinearMap.ext (P.rho_twist x)

@[simp, grind =] theorem rho_bracket (P : HomLieModule L V) (x y : g) (v : M) :
    P.rho (L.bracket x y) (V.twist v) =
      P.rho (L.twist x) (P.rho y v) - P.rho (L.twist y) (P.rho x v) := P.rho_bracket' x y v
theorem rho_bracket_comp_twist (P : HomLieModule L V) (x y : g) :
    (P.rho (L.bracket x y)).comp V.twist =
      (P.rho (L.twist x)).comp (P.rho y) - (P.rho (L.twist y)).comp (P.rho x) :=
  LinearMap.ext (P.rho_bracket x y)

/-- Adjoint `HomLieModule` of a Hom-Lie algebra `L` on `L.toHomModule` (`ρ(x)(y) = [x, y]`). -/
def adjoint (L : HomLieAlgebra R g) : HomLieModule L L.toHomModule where
  rho := L.bracket
  rho_twist' x v := (L.map_bracket x v).symm
  rho_bracket' x y v := by
    have hj := L.hom_jacobi v x y
    rw [L.bracket_skew (L.twist v) (L.bracket x y), L.bracket_skew v x, map_neg] at hj
    exact eq_of_sub_eq_zero (by
      trans -(-L.bracket (L.bracket x y) (L.twist v) +
        L.bracket (L.twist x) (L.bracket y v) + -L.bracket (L.twist y) (L.bracket x v))
      · abel
      · rw [hj, neg_zero])

@[simp, grind =] theorem adjoint_rho_apply (L : HomLieAlgebra R g) (x y : g) :
    (adjoint L).rho x y = L.bracket x y := rfl

end HomLieModule

/-! ### 9. Categories `HomLieDer_α` and `HomAsDer_α`, and the Commutator Functor -/

/-- Morphism in $\mathbf{HomLieDer}_\alpha$, preserving brackets, twists, and derivations. -/
@[ext]
structure HomLieDerHom {R : Type u} [CommRing R]
    {g₁ : Type v} [AddCommGroup g₁] [Module R g₁] {g₂ : Type w} [AddCommGroup g₂] [Module R g₂]
    (L₁ : HomLieDerAlgebra R g₁) (L₂ : HomLieDerAlgebra R g₂)
    extends HomModuleHom L₁.toHomModule L₂.toHomModule where
  map_bracket' : ∀ x y : g₁,
    toLinearMap (L₁.bracket x y) = L₂.bracket (toLinearMap x) (toLinearMap y)
  map_deriv' : ∀ x : g₁, toLinearMap (L₁.deriv x) = L₂.deriv (toLinearMap x)

namespace HomLieDerHom

variable {R : Type u} [CommRing R]
variable {g₁ : Type v} [AddCommGroup g₁] [Module R g₁]
variable {g₂ : Type w} [AddCommGroup g₂] [Module R g₂]
variable {g₃ : Type*} [AddCommGroup g₃] [Module R g₃]
variable {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} {L₃ : HomLieDerAlgebra R g₃}

instance : FunLike (HomLieDerHom L₁ L₂) g₁ g₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr; exact HomModuleHom.ext (LinearMap.ext fun x ↦ congrFun h x)

instance : LinearMapClass (HomLieDerHom L₁ L₂) R g₁ g₂ where
  map_add f := f.toLinearMap.map_add'
  map_smulₛₗ f := f.toLinearMap.map_smul

@[simp, grind =] theorem coe_toHomModuleHom (f : HomLieDerHom L₁ L₂) (x : g₁) :
    f.toHomModuleHom x = f x := rfl
@[simp, grind =] theorem coe_toLinearMap (f : HomLieDerHom L₁ L₂) (x : g₁) :
    f.toLinearMap x = f x := rfl
@[simp, grind =] theorem map_twist (f : HomLieDerHom L₁ L₂) (x : g₁) :
    f (L₁.twist x) = L₂.twist (f x) := f.map_twist' x
@[simp, grind =] theorem map_bracket (f : HomLieDerHom L₁ L₂) (x y : g₁) :
    f (L₁.bracket x y) = L₂.bracket (f x) (f y) := f.map_bracket' x y
@[simp, grind =] theorem map_deriv (f : HomLieDerHom L₁ L₂) (x : g₁) :
    f (L₁.deriv x) = L₂.deriv (f x) := f.map_deriv' x

/-- Identity morphism on a `HomLieDerAlgebra`. -/
def id (L : HomLieDerAlgebra R g₁) : HomLieDerHom L L :=
  { HomModuleHom.id L.toHomModule with map_bracket' := fun _ _ ↦ rfl, map_deriv' := fun _ ↦ rfl }
@[simp, grind =] theorem id_apply (L : HomLieDerAlgebra R g₁) (x : g₁) :
    HomLieDerHom.id L x = x := rfl

/-- Composition of `HomLieDerHom` morphisms. -/
def comp (g : HomLieDerHom L₂ L₃) (f : HomLieDerHom L₁ L₂) : HomLieDerHom L₁ L₃ :=
  { g.toHomModuleHom.comp f.toHomModuleHom with
    map_bracket' := fun x y ↦ by change g (f (L₁.bracket x y)) = _; simp
    map_deriv' := fun x ↦ by change g (f (L₁.deriv x)) = _; simp }
@[simp, grind =]
theorem comp_apply (g : HomLieDerHom L₂ L₃) (f : HomLieDerHom L₁ L₂) (x : g₁) :
    (g.comp f) x = g (f x) := rfl

end HomLieDerHom

/-- Isomorphism (equivalence) of Hom-Lie algebras with $\alpha$-derivations. -/
@[ext]
structure HomLieDerEquiv {R : Type u} [CommRing R]
    {g₁ : Type v} [AddCommGroup g₁] [Module R g₁] {g₂ : Type w} [AddCommGroup g₂] [Module R g₂]
    (L₁ : HomLieDerAlgebra R g₁) (L₂ : HomLieDerAlgebra R g₂)
    extends HomModuleEquiv L₁.toHomModule L₂.toHomModule where
  map_bracket' : ∀ x y : g₁,
    toLinearEquiv (L₁.bracket x y) = L₂.bracket (toLinearEquiv x) (toLinearEquiv y)
  map_deriv' : ∀ x : g₁, toLinearEquiv (L₁.deriv x) = L₂.deriv (toLinearEquiv x)

namespace HomLieDerEquiv

variable {R : Type u} [CommRing R]
variable {g₁ : Type v} [AddCommGroup g₁] [Module R g₁]
variable {g₂ : Type w} [AddCommGroup g₂] [Module R g₂]
variable {g₃ : Type*} [AddCommGroup g₃] [Module R g₃]
variable {L₁ : HomLieDerAlgebra R g₁} {L₂ : HomLieDerAlgebra R g₂} {L₃ : HomLieDerAlgebra R g₃}

instance : FunLike (HomLieDerEquiv L₁ L₂) g₁ g₂ where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact HomModuleEquiv.ext (LinearEquiv.ext fun x ↦ congrFun h x)

instance : LinearMapClass (HomLieDerEquiv L₁ L₂) R g₁ g₂ where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, grind =] theorem map_twist (e : HomLieDerEquiv L₁ L₂) (x : g₁) :
    e (L₁.twist x) = L₂.twist (e x) := e.map_twist' x
@[simp, grind =] theorem map_bracket (e : HomLieDerEquiv L₁ L₂) (x y : g₁) :
    e (L₁.bracket x y) = L₂.bracket (e x) (e y) := e.map_bracket' x y
@[simp, grind =] theorem map_deriv (e : HomLieDerEquiv L₁ L₂) (x : g₁) :
    e (L₁.deriv x) = L₂.deriv (e x) := e.map_deriv' x

/-- Underlying `HomLieDerHom` of a `HomLieDerEquiv`. -/
def toHomLieDerHom (e : HomLieDerEquiv L₁ L₂) : HomLieDerHom L₁ L₂ :=
  { e.toHomModuleEquiv.toHomModuleHom with
    map_bracket' := e.map_bracket', map_deriv' := e.map_deriv' }
@[simp, grind =] theorem toHomLieDerHom_apply (e : HomLieDerEquiv L₁ L₂) (x : g₁) :
    e.toHomLieDerHom x = e x := rfl

/-- Identity equivalence on a `HomLieDerAlgebra`. -/
def refl (L : HomLieDerAlgebra R g₁) : HomLieDerEquiv L L :=
  { toLinearEquiv := LinearEquiv.refl R g₁, map_twist' := fun _ ↦ rfl
    map_bracket' := fun _ _ ↦ rfl, map_deriv' := fun _ ↦ rfl }
@[simp, grind =] theorem refl_apply (L : HomLieDerAlgebra R g₁) (x : g₁) :
    HomLieDerEquiv.refl L x = x := rfl

/-- Inverse of a `HomLieDerEquiv`. -/
def symm (e : HomLieDerEquiv L₁ L₂) : HomLieDerEquiv L₂ L₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_bracket' x y := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (L₂.bracket x y)) =
      e.toLinearEquiv (L₁.bracket (e.toLinearEquiv.symm x) (e.toLinearEquiv.symm y))
    rw [e.map_bracket', e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply])
  map_deriv' x := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (L₂.deriv x)) =
      e.toLinearEquiv (L₁.deriv (e.toLinearEquiv.symm x))
    rw [e.map_deriv', e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply])

@[simp, grind =] theorem symm_apply_apply (e : HomLieDerEquiv L₁ L₂) (x : g₁) :
    e.symm (e x) = x := e.toLinearEquiv.symm_apply_apply x
@[simp, grind =] theorem apply_symm_apply (e : HomLieDerEquiv L₁ L₂) (y : g₂) :
    e (e.symm y) = y := e.toLinearEquiv.apply_symm_apply y

/-- Composition of `HomLieDerEquiv` equivalences. -/
def trans (e₁ : HomLieDerEquiv L₁ L₂) (e₂ : HomLieDerEquiv L₂ L₃) : HomLieDerEquiv L₁ L₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' x := by change e₂ (e₁ (L₁.twist x)) = L₃.twist (e₂ (e₁ x)); simp
  map_bracket' x y := by change e₂ (e₁ (L₁.bracket x y)) = L₃.bracket (e₂ (e₁ x)) (e₂ (e₁ y)); simp
  map_deriv' x := by change e₂ (e₁ (L₁.deriv x)) = L₃.deriv (e₂ (e₁ x)); simp

@[simp, grind =]
theorem trans_apply (e₁ : HomLieDerEquiv L₁ L₂) (e₂ : HomLieDerEquiv L₂ L₃) (x : g₁) :
    (e₁.trans e₂) x = e₂ (e₁ x) := rfl

/-- Constructing a `HomLieDerEquiv` from mutually inverse `HomLieDerHom` morphisms. -/
def ofHomInv (f : HomLieDerHom L₁ L₂) (g : HomLieDerHom L₂ L₁)
    (hfg : g.comp f = HomLieDerHom.id L₁) (hgf : f.comp g = HomLieDerHom.id L₂) :
    HomLieDerEquiv L₁ L₂ where
  toLinearEquiv := LinearEquiv.ofLinearMap f.toLinearMap g.toLinearMap
    (LinearMap.ext fun y ↦ congrArg (· y) hgf) (LinearMap.ext fun x ↦ congrArg (· x) hfg)
  map_twist' := f.map_twist
  map_bracket' := f.map_bracket
  map_deriv' := f.map_deriv

@[simp, grind =] theorem ofHomInv_apply (f : HomLieDerHom L₁ L₂) (g : HomLieDerHom L₂ L₁)
    (hfg : g.comp f = HomLieDerHom.id L₁) (hgf : f.comp g = HomLieDerHom.id L₂) (x : g₁) :
    ofHomInv f g hfg hgf x = f x := rfl

/-- Constructing a `HomLieDerEquiv` from a bijective `HomLieDerHom`. -/
noncomputable def ofBijective (f : HomLieDerHom L₁ L₂) (hf : Function.Bijective f) :
    HomLieDerEquiv L₁ L₂ :=
  { toLinearEquiv := LinearEquiv.ofBijective f.toLinearMap hf, map_twist' := f.map_twist
    map_bracket' := f.map_bracket, map_deriv' := f.map_deriv }
@[simp, grind =] theorem ofBijective_apply (f : HomLieDerHom L₁ L₂) (hf : Function.Bijective f)
    (x : g₁) : ofBijective f hf x = f x := rfl

end HomLieDerEquiv

/-- Morphism in $\mathbf{HomAsDer}_\alpha$, preserving products, twists, and derivations. -/
@[ext]
structure HomAssocDerHom {R : Type u} [CommRing R]
    {B₁ : Type v} [AddCommGroup B₁] [Module R B₁] {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
    (A₁ : HomAssocDerAlgebra R B₁) (A₂ : HomAssocDerAlgebra R B₂)
    extends HomAlgebraHom A₁.toHomAlgebra A₂.toHomAlgebra where
  map_deriv' : ∀ a : B₁, toLinearMap (A₁.deriv a) = A₂.deriv (toLinearMap a)

namespace HomAssocDerHom

variable {R : Type u} [CommRing R]
variable {B₁ : Type v} [AddCommGroup B₁] [Module R B₁]
variable {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
variable {B₃ : Type*} [AddCommGroup B₃] [Module R B₃]
variable {A₁ : HomAssocDerAlgebra R B₁} {A₂ : HomAssocDerAlgebra R B₂}
variable {A₃ : HomAssocDerAlgebra R B₃}

instance : FunLike (HomAssocDerHom A₁ A₂) B₁ B₂ where
  coe F := F.toLinearMap
  coe_injective F G h := by
    cases F; cases G; congr; exact HomAlgebraHom.ext (LinearMap.ext fun a ↦ congrFun h a)

instance : LinearMapClass (HomAssocDerHom A₁ A₂) R B₁ B₂ where
  map_add F := F.toLinearMap.map_add'
  map_smulₛₗ F := F.toLinearMap.map_smul

@[simp, grind =] theorem coe_toHomAlgebraHom (F : HomAssocDerHom A₁ A₂) (a : B₁) :
    F.toHomAlgebraHom a = F a := rfl
@[simp, grind =] theorem coe_toLinearMap (F : HomAssocDerHom A₁ A₂) (a : B₁) :
    F.toLinearMap a = F a := rfl
@[simp, grind =] theorem map_twist (F : HomAssocDerHom A₁ A₂) (a : B₁) :
    F (A₁.twist a) = A₂.twist (F a) := F.map_twist' a
@[simp, grind =] theorem map_mul (F : HomAssocDerHom A₁ A₂) (a b : B₁) :
    F (A₁.mul a b) = A₂.mul (F a) (F b) := F.map_mul' a b
@[simp, grind =] theorem map_deriv (F : HomAssocDerHom A₁ A₂) (a : B₁) :
    F (A₁.deriv a) = A₂.deriv (F a) := F.map_deriv' a

/-- Identity morphism on a `HomAssocDerAlgebra`. -/
def id (A : HomAssocDerAlgebra R B₁) : HomAssocDerHom A A :=
  { HomAlgebraHom.id A.toHomAlgebra with map_deriv' := fun _ ↦ rfl }
@[simp, grind =] theorem id_apply (A : HomAssocDerAlgebra R B₁) (a : B₁) :
    HomAssocDerHom.id A a = a := rfl

/-- Composition of `HomAssocDerHom` morphisms. -/
def comp (G : HomAssocDerHom A₂ A₃) (F : HomAssocDerHom A₁ A₂) : HomAssocDerHom A₁ A₃ :=
  { G.toHomAlgebraHom.comp F.toHomAlgebraHom with
    map_deriv' := fun a ↦ by change G (F (A₁.deriv a)) = _; simp }
@[simp, grind =]
theorem comp_apply (G : HomAssocDerHom A₂ A₃) (F : HomAssocDerHom A₁ A₂) (a : B₁) :
    (G.comp F) a = G (F a) := rfl

end HomAssocDerHom

/-- Isomorphism (equivalence) of Hom-associative algebras with $\alpha$-derivations. -/
@[ext]
structure HomAssocDerEquiv {R : Type u} [CommRing R]
    {B₁ : Type v} [AddCommGroup B₁] [Module R B₁] {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
    (A₁ : HomAssocDerAlgebra R B₁) (A₂ : HomAssocDerAlgebra R B₂)
    extends HomModuleEquiv A₁.toHomModule A₂.toHomModule where
  map_mul' : ∀ a b : B₁, toLinearEquiv (A₁.mul a b) = A₂.mul (toLinearEquiv a) (toLinearEquiv b)
  map_deriv' : ∀ a : B₁, toLinearEquiv (A₁.deriv a) = A₂.deriv (toLinearEquiv a)

namespace HomAssocDerEquiv

variable {R : Type u} [CommRing R]
variable {B₁ : Type v} [AddCommGroup B₁] [Module R B₁]
variable {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
variable {B₃ : Type*} [AddCommGroup B₃] [Module R B₃]
variable {A₁ : HomAssocDerAlgebra R B₁} {A₂ : HomAssocDerAlgebra R B₂}
variable {A₃ : HomAssocDerAlgebra R B₃}

instance : FunLike (HomAssocDerEquiv A₁ A₂) B₁ B₂ where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr; exact HomModuleEquiv.ext (LinearEquiv.ext fun a ↦ congrFun h a)

instance : LinearMapClass (HomAssocDerEquiv A₁ A₂) R B₁ B₂ where
  map_add e := e.toLinearEquiv.map_add'
  map_smulₛₗ e := e.toLinearEquiv.map_smul

@[simp, grind =] theorem map_twist (e : HomAssocDerEquiv A₁ A₂) (a : B₁) :
    e (A₁.twist a) = A₂.twist (e a) := e.map_twist' a
@[simp, grind =] theorem map_mul (e : HomAssocDerEquiv A₁ A₂) (a b : B₁) :
    e (A₁.mul a b) = A₂.mul (e a) (e b) := e.map_mul' a b
@[simp, grind =] theorem map_deriv (e : HomAssocDerEquiv A₁ A₂) (a : B₁) :
    e (A₁.deriv a) = A₂.deriv (e a) := e.map_deriv' a

/-- Underlying `HomAssocDerHom` of a `HomAssocDerEquiv`. -/
def toHomAssocDerHom (e : HomAssocDerEquiv A₁ A₂) : HomAssocDerHom A₁ A₂ :=
  { e.toHomModuleEquiv.toHomModuleHom with map_mul' := e.map_mul', map_deriv' := e.map_deriv' }
@[simp, grind =] theorem toHomAssocDerHom_apply (e : HomAssocDerEquiv A₁ A₂) (a : B₁) :
    e.toHomAssocDerHom a = e a := rfl

/-- Identity equivalence on a `HomAssocDerAlgebra`. -/
def refl (A : HomAssocDerAlgebra R B₁) : HomAssocDerEquiv A A :=
  { toLinearEquiv := LinearEquiv.refl R B₁, map_twist' := fun _ ↦ rfl
    map_mul' := fun _ _ ↦ rfl, map_deriv' := fun _ ↦ rfl }
@[simp, grind =] theorem refl_apply (A : HomAssocDerAlgebra R B₁) (a : B₁) :
    HomAssocDerEquiv.refl A a = a := rfl

/-- Inverse of a `HomAssocDerEquiv`. -/
def symm (e : HomAssocDerEquiv A₁ A₂) : HomAssocDerEquiv A₂ A₁ where
  toHomModuleEquiv := e.toHomModuleEquiv.symm
  map_mul' a b := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (A₂.mul a b)) =
      e.toLinearEquiv (A₁.mul (e.toLinearEquiv.symm a) (e.toLinearEquiv.symm b))
    rw [e.map_mul', e.toLinearEquiv.apply_symm_apply,
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply])
  map_deriv' a := e.toLinearEquiv.injective (by
    change e.toLinearEquiv (e.toLinearEquiv.symm (A₂.deriv a)) =
      e.toLinearEquiv (A₁.deriv (e.toLinearEquiv.symm a))
    rw [e.map_deriv', e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply])

@[simp, grind =] theorem symm_apply_apply (e : HomAssocDerEquiv A₁ A₂) (a : B₁) :
    e.symm (e a) = a := e.toLinearEquiv.symm_apply_apply a
@[simp, grind =] theorem apply_symm_apply (e : HomAssocDerEquiv A₁ A₂) (b : B₂) :
    e (e.symm b) = b := e.toLinearEquiv.apply_symm_apply b

/-- Composition of `HomAssocDerEquiv` equivalences. -/
def trans (e₁ : HomAssocDerEquiv A₁ A₂) (e₂ : HomAssocDerEquiv A₂ A₃) :
    HomAssocDerEquiv A₁ A₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_twist' a := by change e₂ (e₁ (A₁.twist a)) = A₃.twist (e₂ (e₁ a)); simp
  map_mul' a b := by change e₂ (e₁ (A₁.mul a b)) = A₃.mul (e₂ (e₁ a)) (e₂ (e₁ b)); simp
  map_deriv' a := by change e₂ (e₁ (A₁.deriv a)) = A₃.deriv (e₂ (e₁ a)); simp

@[simp, grind =]
theorem trans_apply (e₁ : HomAssocDerEquiv A₁ A₂) (e₂ : HomAssocDerEquiv A₂ A₃) (a : B₁) :
    (e₁.trans e₂) a = e₂ (e₁ a) := rfl

/-- Constructing a `HomAssocDerEquiv` from mutually inverse `HomAssocDerHom` morphisms. -/
def ofHomInv (F : HomAssocDerHom A₁ A₂) (G : HomAssocDerHom A₂ A₁)
    (hFG : G.comp F = HomAssocDerHom.id A₁) (hGF : F.comp G = HomAssocDerHom.id A₂) :
    HomAssocDerEquiv A₁ A₂ where
  toLinearEquiv := LinearEquiv.ofLinearMap F.toLinearMap G.toLinearMap
    (LinearMap.ext fun b ↦ congrArg (· b) hGF) (LinearMap.ext fun a ↦ congrArg (· a) hFG)
  map_twist' := F.map_twist
  map_mul' := F.map_mul
  map_deriv' := F.map_deriv

@[simp, grind =] theorem ofHomInv_apply (F : HomAssocDerHom A₁ A₂) (G : HomAssocDerHom A₂ A₁)
    (hFG : G.comp F = HomAssocDerHom.id A₁) (hGF : F.comp G = HomAssocDerHom.id A₂) (a : B₁) :
    ofHomInv F G hFG hGF a = F a := rfl

/-- Constructing a `HomAssocDerEquiv` from a bijective `HomAssocDerHom`. -/
noncomputable def ofBijective (F : HomAssocDerHom A₁ A₂) (hF : Function.Bijective F) :
    HomAssocDerEquiv A₁ A₂ :=
  { toLinearEquiv := LinearEquiv.ofBijective F.toLinearMap hF, map_twist' := F.map_twist
    map_mul' := F.map_mul, map_deriv' := F.map_deriv }
@[simp, grind =] theorem ofBijective_apply (F : HomAssocDerHom A₁ A₂) (hF : Function.Bijective F)
    (a : B₁) : ofBijective F hF a = F a := rfl

end HomAssocDerEquiv

/-- Bundled category $\mathbf{HomLieDer}_\alpha$ of Hom-Lie algebras over `R` with an
$\alpha$-derivation. -/
structure HomLieDerCat.{u₁, v₁} (R : Type u₁) [CommRing R] where
  /-- Underlying module type of the object. -/
  carrier : Type (max u₁ v₁)
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  /-- Equipped `HomLieDerAlgebra` structure on `carrier`. -/
  str : HomLieDerAlgebra R carrier

attribute [instance] HomLieDerCat.isAddCommGroup HomLieDerCat.isModule

namespace HomLieDerCat

variable {R : Type u} [CommRing R]

instance : CoeSort (HomLieDerCat.{u, v} R) (Type (max u v)) := ⟨HomLieDerCat.carrier⟩

/-- Bundling a `HomLieDerAlgebra` into an object of `HomLieDerCat`. -/
def of {g : Type (max u v)} [AddCommGroup g] [Module R g] (L : HomLieDerAlgebra R g) :
    HomLieDerCat.{u, v} R := ⟨g, L⟩

@[simp] theorem coe_of {g : Type (max u v)} [AddCommGroup g] [Module R g]
    (L : HomLieDerAlgebra R g) : (of L : Type (max u v)) = g := rfl
@[simp] theorem str_of {g : Type (max u v)} [AddCommGroup g] [Module R g]
    (L : HomLieDerAlgebra R g) : (of L).str = L := rfl

instance : Category.{max u v} (HomLieDerCat.{u, v} R) where
  Hom X Y := HomLieDerHom X.str Y.str
  id X := HomLieDerHom.id X.str
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : HomLieDerCat.{u, v} R} {f g : X ⟶ Y}
    (h : ∀ x : X, DFunLike.coe (F := HomLieDerHom X.str Y.str) f x =
      DFunLike.coe (F := HomLieDerHom X.str Y.str) g x) : f = g :=
  HomLieDerHom.ext (LinearMap.ext h)

@[simp] theorem id_hom (X : HomLieDerCat.{u, v} R) : (𝟙 X : X ⟶ X) = HomLieDerHom.id X.str := rfl
@[simp] theorem comp_hom {X Y Z : HomLieDerCat.{u, v} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g : X ⟶ Z) = HomLieDerHom.comp g f := rfl

end HomLieDerCat

/-- Bundled category $\mathbf{HomAsDer}_\alpha$ of Hom-associative algebras over `R` with an
$\alpha$-derivation. -/
structure HomAsDerCat.{u₁, v₁} (R : Type u₁) [CommRing R] where
  /-- Underlying module type of the object. -/
  carrier : Type (max u₁ v₁)
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module R carrier]
  /-- Equipped `HomAssocDerAlgebra` structure on `carrier`. -/
  str : HomAssocDerAlgebra R carrier

attribute [instance] HomAsDerCat.isAddCommGroup HomAsDerCat.isModule

namespace HomAsDerCat

variable {R : Type u} [CommRing R]

instance : CoeSort (HomAsDerCat.{u, v} R) (Type (max u v)) := ⟨HomAsDerCat.carrier⟩

/-- Bundling a `HomAssocDerAlgebra` into an object of `HomAsDerCat`. -/
def of {B : Type (max u v)} [AddCommGroup B] [Module R B] (A : HomAssocDerAlgebra R B) :
    HomAsDerCat.{u, v} R := ⟨B, A⟩

@[simp] theorem coe_of {B : Type (max u v)} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) : (of A : Type (max u v)) = B := rfl
@[simp] theorem str_of {B : Type (max u v)} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) : (of A).str = A := rfl

instance : Category.{max u v} (HomAsDerCat.{u, v} R) where
  Hom X Y := HomAssocDerHom X.str Y.str
  id X := HomAssocDerHom.id X.str
  comp F G := G.comp F
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[ext] theorem hom_ext {X Y : HomAsDerCat.{u, v} R} {F G : X ⟶ Y}
    (h : ∀ x : X, DFunLike.coe (F := HomAssocDerHom X.str Y.str) F x =
      DFunLike.coe (F := HomAssocDerHom X.str Y.str) G x) : F = G :=
  HomAssocDerHom.ext (LinearMap.ext h)

@[simp] theorem id_hom (X : HomAsDerCat.{u, v} R) : (𝟙 X : X ⟶ X) = HomAssocDerHom.id X.str := rfl
@[simp] theorem comp_hom {X Y Z : HomAsDerCat.{u, v} R} (F : X ⟶ Y) (G : Y ⟶ Z) :
    (F ≫ G : X ⟶ Z) = HomAssocDerHom.comp G F := rfl

end HomAsDerCat

section CommutatorFunctor

variable {R : Type u} [CommRing R]

/-- Commutator Hom-Lie algebra `(A, [a, b]_A = a b - b a, α)` of a Hom-associative algebra `H`. -/
def commutatorHomLieAlgebra {A : Type v} [AddCommGroup A] [Module R A]
    (H : HomAlgebra R A) [H.IsHomAssociative] : HomLieAlgebra R A where
  twist := H.twist
  bracket :=
    { toFun := fun a ↦
        { toFun := fun b ↦ H.mul a b - H.mul b a
          map_add' := fun _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel
          map_smul' := fun _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_sub]; rfl }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk]; abel
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_sub]; rfl }
  bracket_self' a := sub_self (H.mul a a)
  hom_jacobi' x y z := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub]
    rw [← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) x y z,
      ← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) x z y,
      ← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) y z x,
      ← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) y x z,
      ← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) z x y,
      ← HomAlgebra.IsHomAssociative.mul_mul_twist (H := H) z y x]
    abel
  map_bracket' _ _ := by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, H.map_mul]

@[simp, grind =] theorem commutatorHomLieAlgebra_twist {A : Type v} [AddCommGroup A] [Module R A]
    (H : HomAlgebra R A) [H.IsHomAssociative] : (commutatorHomLieAlgebra H).twist = H.twist := rfl
@[simp, grind =]
theorem commutatorHomLieAlgebra_bracket_apply {A : Type v} [AddCommGroup A] [Module R A]
    (H : HomAlgebra R A) [H.IsHomAssociative] (a b : A) :
    (commutatorHomLieAlgebra H).bracket a b = H.mul a b - H.mul b a := rfl

/-- Commutator `HomLieModule` associated to a left Hom-associative module `(M, α_M, ρ)`. -/
def HomLieModule.ofHomAssocLeftModule {A : Type v} {V : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    {H : HomAlgebra R A} [H.IsHomAssociative] {M : HomModule R V}
    (ρ : HomAlgebra.LeftAction H M) [HomAlgebra.IsHomAssocLeftModule ρ] :
    HomLieModule (commutatorHomLieAlgebra H) M where
  rho := ρ.act
  rho_twist' a v := (ρ.map_twist a v).symm
  rho_bracket' a b v := by
    simp only [commutatorHomLieAlgebra_bracket_apply, commutatorHomLieAlgebra_twist,
      map_sub, LinearMap.sub_apply, HomAlgebra.IsHomAssocLeftModule.act_mul_twist (ρ := ρ)]

@[simp, grind =]
theorem HomLieModule.ofHomAssocLeftModule_rho_apply {A : Type v} {V : Type w}
    [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    {H : HomAlgebra R A} [H.IsHomAssociative] {M : HomModule R V}
    (ρ : HomAlgebra.LeftAction H M) [HomAlgebra.IsHomAssocLeftModule ρ] (a : A) (v : V) :
    (HomLieModule.ofHomAssocLeftModule ρ).rho a v = ρ.act a v := rfl

/-- Commutator `HomLieDerAlgebra` `(B, [a, b]_B = a b - b a, α, D)` of `A : HomAssocDerAlgebra`. -/
def commutatorHomLieDer {B : Type v} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) : HomLieDerAlgebra R B where
  toHomLieAlgebra := commutatorHomLieAlgebra A.toHomAlgebra
  deriv := A.deriv
  deriv_twist' := A.deriv_twist
  deriv_bracket' a b := by
    simp only [commutatorHomLieAlgebra_bracket_apply, commutatorHomLieAlgebra_twist,
      map_sub, A.deriv_mul]; abel

@[simp, grind =] theorem commutatorHomLieDer_twist_apply {B : Type v} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) (a : B) : (commutatorHomLieDer A).twist a = A.twist a := rfl
@[simp, grind =]
theorem commutatorHomLieDer_bracket_apply {B : Type v} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) (a b : B) :
    (commutatorHomLieDer A).bracket a b = A.mul a b - A.mul b a := rfl
@[simp, grind =] theorem commutatorHomLieDer_deriv_apply {B : Type v} [AddCommGroup B] [Module R B]
    (A : HomAssocDerAlgebra R B) (a : B) : (commutatorHomLieDer A).deriv a = A.deriv a := rfl

/-- Morphism action of the commutator construction on `HomAssocDerHom`. -/
def HomAssocDerHom.toCommutatorHomLieDerHom
    {B₁ : Type v} [AddCommGroup B₁] [Module R B₁] {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
    {A : HomAssocDerAlgebra R B₁} {B : HomAssocDerAlgebra R B₂} (F : HomAssocDerHom A B) :
    HomLieDerHom (commutatorHomLieDer A) (commutatorHomLieDer B) where
  toLinearMap := F.toLinearMap
  map_twist' := F.map_twist
  map_bracket' a b := by
    change F (A.mul a b - A.mul b a) = B.mul (F a) (F b) - B.mul (F b) (F a); simp
  map_deriv' := F.map_deriv

@[simp, grind =] theorem HomAssocDerHom.toCommutatorHomLieDerHom_apply
    {B₁ : Type v} [AddCommGroup B₁] [Module R B₁] {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
    {A : HomAssocDerAlgebra R B₁} {B : HomAssocDerAlgebra R B₂}
    (F : HomAssocDerHom A B) (a : B₁) : F.toCommutatorHomLieDerHom a = F a := rfl
@[simp, grind =] theorem HomAssocDerHom.toCommutatorHomLieDerHom_toLinearMap
    {B₁ : Type v} [AddCommGroup B₁] [Module R B₁] {B₂ : Type w} [AddCommGroup B₂] [Module R B₂]
    {A : HomAssocDerAlgebra R B₁} {B : HomAssocDerAlgebra R B₂} (F : HomAssocDerHom A B) :
    F.toCommutatorHomLieDerHom.toLinearMap = F.toLinearMap := rfl

variable (R) in
/-- Commutator functor $HLie_{\mathrm{Der}_\alpha} : \mathbf{HomAsDer}_\alpha \to
\mathbf{HomLieDer}_\alpha$. -/
def homLieDerFunctor : HomAsDerCat.{u, v} R ⥤ HomLieDerCat.{u, v} R where
  obj X := HomLieDerCat.of (commutatorHomLieDer X.str)
  map F := F.toCommutatorHomLieDerHom
  map_id _ := rfl
  map_comp _ _ := rfl

@[simp] theorem homLieDerFunctor_obj (X : HomAsDerCat.{u, v} R) :
    (homLieDerFunctor R).obj X = HomLieDerCat.of (commutatorHomLieDer X.str) := rfl
@[simp] theorem homLieDerFunctor_map {X Y : HomAsDerCat.{u, v} R} (F : X ⟶ Y) :
    (homLieDerFunctor R).map F = F.toCommutatorHomLieDerHom := rfl

end CommutatorFunctor

end Papers.arxiv_2609_23522
