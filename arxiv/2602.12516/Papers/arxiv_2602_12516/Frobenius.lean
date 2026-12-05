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

public import Papers.arxiv_2602_12516.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.Tactic.TFAE

/-!
# Frobenius Jacobi Novikov-Poisson Algebras and Frobenius Jacobi Algebras

This module formalizes Section 3.1 and the Frobenius Jacobi algebra construction of Section 3.2
of Lu and Hong (*Jacobi algebras and Jacobi Novikov-Poisson algebras*, `arXiv:2602.12516`).

We develop the representation theory of Jacobi Novikov-Poisson algebras (modules, adjoint and dual
representations, Frobenius JNPAs), the correspondence between integrals and invariant symmetric
bilinear forms, the construction of quadratic JNPAs from unital commutative differential Frobenius
algebras, the four-way equivalence characterizing finite-dimensional Frobenius JNPAs (via dual
adjoint isomorphisms, quadratic structures, nondegenerate integrals, and Frobenius pairs), and the
tensor-product construction of Frobenius Jacobi algebras together with worked examples.

## Main declarations

- `IsAssocModuleRep`, `IsNovikovBimodule`, `IsJNPAModule`, `adjointLeft`, `adjointRight`,
  `adjointAssoc`, `IsJacobiNovikovPoisson.isJNPAModule_adjoint`: Definition 3.1 and the adjoint
  module.
- `dualRep`, `IsNovikovBimodule.dual`, `IsAssocModuleRep.dual`, `IsJNPAModule.dual`:
  Proposition 3.2 (dual module of a JNPA module).
- `IsJNPAModuleEquiv`, `IsFrobeniusJNPA`: Definition 3.3 (Frobenius JNPA).
- `integralSubmodule`, `IsIntegral.two_mul_apply_circ_one`,
  `IsJacobiNovikovPoisson.isIntegral_iff_apply_add_two_mul`: Definition 3.4 and Remark 3.5.
- `invariantSymmBilinFormSubmodule`, `integralEquivInvariantSymmBilinForm`: Lemma 3.9
  (bijection between integrals and invariant symmetric bilinear forms).
- `IsCommDiffFrobenius`, `isUnitalAdmissibleDiff_of_isCommDiffFrobenius`,
  `isQuadraticJNPA_admissibleDeform_iff`: Proposition 3.7.
- `Ex38Alg`, `ex38Deriv`, `ex38Bilin`, `ex38Adjoint`, `isQuadraticJNPA_ex38`,
  `ex38Deform_basis`: Example 3.8.
- `IsJNPFrobeniusPair`, `eulerCasimir`, `frobeniusJNPA_tfae`: Theorem 3.10.
- `tensorBilinForm`, `tensorBilinForm_nondegenerate`, `isFrobeniusJacobiAlgebra_tensor`:
  Theorem 3.13 (tensor construction of Frobenius Jacobi algebras).
- `Ex314Alg`, `ex314Circ`, `ex314Diamond`, `ex314Bilin`, `isFrobeniusJacobiAlgebra_ex314`,
  `ex314_tensor_formulas`: Example 3.14.

## Source correspondence

From `arXiv:2602.12516`
`Jacobi_algebras_and_Jacobi_Novikov_Poisson_algebras_Lu_Hong_Final_add.tex` (`arXiv:2602.12516`):
- Definition 3.1 (`\label{module1}`–`\label{module4}`, lines 1270–1298): `IsAssocModuleRep`,
  `IsNovikovBimodule`, `IsJNPAModule`, `IsJacobiNovikovPoisson.isJNPAModule_adjoint`.
- Proposition 3.2 (lines 1299–1344): `dualRep`, `IsJNPAModule.dual`.
- Definition 3.3 (lines 1348–1350): `IsJNPAModuleEquiv`, `IsFrobeniusJNPA`.
- Definition 3.4 & Remark 3.5 (`\label{integral}`, lines 1353–1363): `integralSubmodule`,
  `IsIntegral.two_mul_apply_circ_one`, `IsJacobiNovikovPoisson.isIntegral_iff_apply_add_two_mul`.
- Proposition 3.7 (`\label{FroJNP}`, lines 1377–1396): `IsCommDiffFrobenius`,
  `isUnitalAdmissibleDiff_of_isCommDiffFrobenius`, `isQuadraticJNPA_admissibleDeform_iff`.
- Example 3.8 (lines 1397–1420): `Ex38Alg`, `isQuadraticJNPA_ex38`, `ex38Deform_basis`.
- Lemma 3.9 (`\label{lem-bij}`, lines 1422–1442): `invariantSymmBilinFormSubmodule`,
  `integralEquivInvariantSymmBilinForm`.
- Theorem 3.10 (`\label{equivalent}`, lines 1451–1494): `IsJNPFrobeniusPair`,
  `eulerCasimir`, `frobeniusJNPA_tfae`.
- Theorem 3.13 (`\label{biliJac}`, lines 1584–1605): `tensorBilinForm`,
  `isFrobeniusJacobiAlgebra_tensor`.
- Example 3.14 (lines 1608–1635): `Ex314Alg`, `isFrobeniusJacobiAlgebra_ex314`,
  `ex314_tensor_formulas`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2602_12516

/-! ### 1. Modules, Dual Modules, and Frobenius JNPAs (Def. 3.1, Prop. 3.2, Def. 3.3) -/

section Modules

variable {R A V W : Type*} [CommRing R]

/-- A representation `σ : A →ₗ[R] Module.End R V` of a unital commutative associative algebra
`(A, ·)` satisfies `σ (a * b) v = σ a (σ b v)` and `σ 1 v = v`. -/
def IsAssocModuleRep [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    (σ : A →ₗ[R] Module.End R V) : Prop :=
  (∀ a b : A, ∀ v : V, σ (a * b) v = σ a (σ b v)) ∧ ∀ v : V, σ 1 v = v

/-- Characterization of `IsAssocModuleRep`. -/
@[simp]
theorem isAssocModuleRep_iff [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    (σ : A →ₗ[R] Module.End R V) :
    IsAssocModuleRep σ ↔
      (∀ a b : A, ∀ v : V, σ (a * b) v = σ a (σ b v)) ∧ ∀ v : V, σ 1 v = v := by rfl

/-- A bimodule `(V, l, r)` of a Novikov algebra `(A, ∘)` satisfies the four Osborn identities
(lines 1273–1276). -/
def IsNovikovBimodule [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (circ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) : Prop :=
  (∀ a b : A, ∀ v : V, l a (l b v) - l (circ a b) v = l b (l a v) - l (circ b a) v) ∧
  (∀ a b : A, ∀ v : V, l a (r b v) - r b (l a v) = r (circ a b) v - r b (r a v)) ∧
  (∀ a b : A, ∀ v : V, l (circ a b) v = r b (l a v)) ∧
  (∀ a b : A, ∀ v : V, r a (r b v) = r b (r a v))

/-- Characterization of `IsNovikovBimodule`. -/
@[simp]
theorem isNovikovBimodule_iff [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (circ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsNovikovBimodule circ l r ↔
      (∀ a b : A, ∀ v : V, l a (l b v) - l (circ a b) v = l b (l a v) - l (circ b a) v) ∧
      (∀ a b : A, ∀ v : V, l a (r b v) - r b (l a v) = r (circ a b) v - r b (r a v)) ∧
      (∀ a b : A, ∀ v : V, l (circ a b) v = r b (l a v)) ∧
      (∀ a b : A, ∀ v : V, r a (r b v) = r b (r a v)) := by rfl

/-- Definition 3.1 (`module1`–`module4`): A module `(V, l, r, σ)` of a Jacobi Novikov-Poisson
algebra `(A, ·, ∘)`. -/
def IsJNPAModule [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    (circ : A →ₗ[R] A →ₗ[R] A) (l r σ : A →ₗ[R] Module.End R V) : Prop :=
  IsNovikovBimodule circ l r ∧ IsAssocModuleRep σ ∧
    (∀ a b : A, ∀ v : V, r b (σ a v) = σ a (r b v) ∧ σ a (r b v) = σ (circ a b) v) ∧
    (∀ a b : A, ∀ v : V, l (a * b) v = σ a (l b v)) ∧
    (∀ a b : A, ∀ v : V,
      l a (σ b v) - σ b (l a v) = σ (circ a b) v - σ (circ a 1) (σ b v)) ∧
    (∀ a b : A, ∀ v : V,
      r (a * b) v - σ b (r a v) = σ a (r b v) - σ (a * b) (r 1 v))

/-- Characterization of `IsJNPAModule`. -/
@[simp]
theorem isJNPAModule_iff [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    (circ : A →ₗ[R] A →ₗ[R] A) (l r σ : A →ₗ[R] Module.End R V) :
    IsJNPAModule circ l r σ ↔
      IsNovikovBimodule circ l r ∧ IsAssocModuleRep σ ∧
        (∀ a b : A, ∀ v : V, r b (σ a v) = σ a (r b v) ∧ σ a (r b v) = σ (circ a b) v) ∧
        (∀ a b : A, ∀ v : V, l (a * b) v = σ a (l b v)) ∧
        (∀ a b : A, ∀ v : V,
          l a (σ b v) - σ b (l a v) = σ (circ a b) v - σ (circ a 1) (σ b v)) ∧
        (∀ a b : A, ∀ v : V,
          r (a * b) v - σ b (r a v) = σ a (r b v) - σ (a * b) (r 1 v)) := by rfl

/-- Left multiplication operator `L_{A,∘}` of the adjoint module. -/
def adjointLeft [AddCommGroup A] [Module R A] (circ : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R A :=
  circ

/-- Pointwise evaluation of `adjointLeft`. -/
@[simp]
theorem adjointLeft_apply [AddCommGroup A] [Module R A] (circ : A →ₗ[R] A →ₗ[R] A) (a x : A) :
    adjointLeft circ a x = circ a x := by rfl

/-- Right multiplication operator `R_{A,∘}` of the adjoint module. -/
def adjointRight [AddCommGroup A] [Module R A] (circ : A →ₗ[R] A →ₗ[R] A) :
    A →ₗ[R] Module.End R A :=
  circ.flip

/-- Pointwise evaluation of `adjointRight`. -/
@[simp]
theorem adjointRight_apply [AddCommGroup A] [Module R A] (circ : A →ₗ[R] A →ₗ[R] A) (a x : A) :
    adjointRight circ a x = circ x a := by rfl

end Modules

/-- Associative left multiplication operator `L_{A,·}` of the adjoint module. -/
def adjointAssoc (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    A →ₗ[R] Module.End R A :=
  LinearMap.mul R A

section Modules

variable {R A V W : Type*} [CommRing R]

/-- Pointwise evaluation of `adjointAssoc`. -/
@[simp]
theorem adjointAssoc_apply [CommRing A] [Algebra R A] (a x : A) :
    adjointAssoc R A a x = a * x := by rfl

/-- Definition 3.1 (line 1297): `(A, L_{A,∘}, R_{A,∘}, L_{A,·})` is a module of `(A, ·, ∘)`,
called the adjoint module. -/
theorem IsJacobiNovikovPoisson.isJNPAModule_adjoint [CommRing A] [Algebra R A]
    {circ : A →ₗ[R] A →ₗ[R] A} (h : IsJacobiNovikovPoisson circ) :
    IsJNPAModule circ (adjointLeft circ) (adjointRight circ) (adjointAssoc R A) := by
  refine ⟨⟨fun a b v ↦ ?_, fun a b v ↦ ?_, fun a b v ↦ ?_, fun a b v ↦ ?_⟩,
    ⟨fun a b v ↦ by simp [mul_assoc], fun v ↦ by simp⟩,
    fun a b v ↦ ⟨?_, ?_⟩, fun a b v ↦ ?_, fun a b v ↦ ?_, fun a b v ↦ ?_⟩
  · have h1 := h.isNovikov.left_symm a b v
    simp only [adjointLeft_apply]; linear_combination -h1
  · have h1 := h.isNovikov.left_symm a v b
    simp only [adjointLeft_apply, adjointRight_apply]; linear_combination -h1
  · simp only [adjointLeft_apply, adjointRight_apply]; exact h.isNovikov.right_comm a b v
  · simp only [adjointRight_apply]; exact h.isNovikov.right_comm v b a
  · simp only [adjointRight_apply, adjointAssoc_apply]; exact h.mul_circ a v b
  · simp only [adjointRight_apply, adjointAssoc_apply]
    rw [h.eq_mul_one_circ v b, h.eq_mul_one_circ a b]; ring
  · simp only [adjointLeft_apply, adjointAssoc_apply]; exact h.mul_circ a b v
  · simp only [adjointLeft_apply, adjointAssoc_apply, h.circ_mul b v a]; ring
  · simp only [adjointRight_apply, adjointAssoc_apply, h.circ_mul a b v]; ring

/-- The contragredient map `φ^* : A →ₗ[R] Module.End R (Module.Dual R V)` given by
`(φ^* a f) v = -f (φ a v)` (line 1300). -/
def dualRep [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (φ : A →ₗ[R] Module.End R V) : A →ₗ[R] Module.End R (Module.Dual R V) :=
  LinearMap.mk₂ R (fun a f ↦ -(f ∘ₗ φ a))
    (fun a₁ a₂ f ↦ by ext v; simp; abel)
    (fun r a f ↦ by ext v; simp)
    (fun a f₁ f₂ ↦ by ext v; simp; abel)
    (fun r a f ↦ by ext v; simp)

/-- Pointwise evaluation of `dualRep`. -/
@[simp]
theorem dualRep_apply [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    (φ : A →ₗ[R] Module.End R V) (a : A) (f : Module.Dual R V) (v : V) :
    dualRep φ a f v = -f (φ a v) := by rfl

/-- Dual of a Novikov bimodule (`[HBG]` Proposition 3.3, proved directly):
`(V^*, l^* + r^*, -r^*)` is a Novikov bimodule of `(A, ∘)`. -/
theorem IsNovikovBimodule.dual [AddCommGroup A] [Module R A] [AddCommGroup V] [Module R V]
    {circ : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    (h : IsNovikovBimodule circ l r) :
    IsNovikovBimodule circ (dualRep l + dualRep r) (-dualRep r) := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨fun a b f ↦ ?_, fun a b f ↦ ?_, fun a b f ↦ ?_, fun a b f ↦ ?_⟩
  · ext v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, dualRep_apply, map_add]
    have h1' := congrArg f (h1 a b v)
    have h2a := congrArg f (h2 a b v)
    have h2b := congrArg f (h2 b a v)
    have h4' := congrArg f (h4 a b v)
    simp only [map_sub] at h1' h2a h2b
    linear_combination -h1' - h2a + h2b - 2 * h4'
  · ext v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply,
      map_add, neg_neg]
    have h2' := congrArg f (h2 a b v)
    have h4' := congrArg f (h4 a b v)
    simp only [map_sub] at h2'
    linear_combination h2' + 2 * h4'
  · ext v
    simp only [LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply, map_add, neg_neg]
    have h2' := congrArg f (h2 a b v)
    have h3' := congrArg f (h3 a b v)
    have h4' := congrArg f (h4 a b v)
    simp only [map_sub] at h2'
    linear_combination h2' - h3' + h4'
  · ext v
    simp only [LinearMap.neg_apply, dualRep_apply, neg_neg]
    exact congrArg f (h4 b a v)

/-- Dual of a commutative associative algebra representation: `(V^*, -σ^*)` is a representation. -/
theorem IsAssocModuleRep.dual [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    {σ : A →ₗ[R] Module.End R V} (h : IsAssocModuleRep σ) :
    IsAssocModuleRep (-dualRep σ) := by
  refine ⟨fun a b f ↦ ?_, fun f ↦ ?_⟩
  · ext v
    simp only [LinearMap.neg_apply, dualRep_apply, neg_neg]
    rw [mul_comm, h.1 b a v]
  · ext v
    simp only [LinearMap.neg_apply, dualRep_apply, neg_neg, h.2 v]

/-- Proposition 3.2: If `(V, l, r, σ)` is a module of a Jacobi Novikov-Poisson algebra
`(A, ·, ∘)`, then `(V^*, l^* + r^*, -r^*, -σ^*)` is also a module of `(A, ·, ∘)`. -/
theorem IsJNPAModule.dual [CommRing A] [Algebra R A] [AddCommGroup V] [Module R V]
    {circ : A →ₗ[R] A →ₗ[R] A} {l r σ : A →ₗ[R] Module.End R V}
    (hA : IsJacobiNovikovPoisson circ) (hM : IsJNPAModule circ l r σ) :
    IsJNPAModule circ (dualRep l + dualRep r) (-dualRep r) (-dualRep σ) := by
  rcases hM with ⟨hNov, hAssoc, hM1, hM2, hM3, hM4⟩
  refine ⟨hNov.dual, hAssoc.dual, fun a b f ↦ ⟨?_, ?_⟩, fun a b f ↦ ?_, fun a b f ↦ ?_,
    fun a b f ↦ ?_⟩
  · ext v
    simp only [LinearMap.neg_apply, dualRep_apply, neg_neg]
    exact congrArg f (hM1 a b v).1.symm
  · ext v
    simp only [LinearMap.neg_apply, dualRep_apply, neg_neg]
    exact congrArg f ((hM1 a b v).1.trans (hM1 a b v).2)
  · ext v
    simp only [LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply, neg_neg]
    have h2 := congrArg f (hM2 a b v)
    have h4 := congrArg f (hM4 a b v)
    have h3 := congrArg f (hM3 b a v)
    have h1a := congrArg f (hM1 a b v).1
    have h1b := congrArg f (hM1 b a v).2
    have h1c : f (σ (circ b 1) (σ a v)) = f (σ (a * b) (r 1 v)) := by
      rw [← hAssoc.1 (circ b 1) a v, mul_comm (circ b 1) a, ← hA.mul_circ a b 1,
        (hM1 (a * b) 1 v).2]
    simp only [map_sub] at h4 h3
    linear_combination -h2 - h4 + h3 + h1a - h1b - h1c
  · ext v
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply, dualRep_apply,
      map_add, neg_neg]
    have h3 := congrArg f (hM3 a b v)
    have h1 := congrArg f (hM1 b a v).1
    have hcomm : f (σ b (σ (circ a 1) v)) = f (σ (circ a 1) (σ b v)) := by
      rw [← hAssoc.1 b (circ a 1) v, mul_comm b (circ a 1), hAssoc.1 (circ a 1) b v]
    simp only [map_sub] at h3
    linear_combination h3 + h1 + hcomm
  · ext v
    simp only [LinearMap.sub_apply, LinearMap.neg_apply, dualRep_apply, neg_neg]
    have h4 := congrArg f (hM4 a b v)
    have h1a := congrArg f (hM1 b a v).1
    have h1b := congrArg f (hM1 a b v).1
    have h1c := congrArg f (hM1 (a * b) 1 v).1
    simp only [map_sub] at h4
    linear_combination h4 - h1a - h1b + h1c

/-- A linear equivalence `f : V ≃ₗ[R] W` intertwining two JNPA module structures. -/
def IsJNPAModuleEquiv [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup A] [Module R A]
    (l₁ r₁ σ₁ : A →ₗ[R] Module.End R V) (l₂ r₂ σ₂ : A →ₗ[R] Module.End R W)
    (f : V ≃ₗ[R] W) : Prop :=
  (∀ a : A, ∀ v : V, f (l₁ a v) = l₂ a (f v)) ∧
  (∀ a : A, ∀ v : V, f (r₁ a v) = r₂ a (f v)) ∧
  (∀ a : A, ∀ v : V, f (σ₁ a v) = σ₂ a (f v))

/-- Characterization of `IsJNPAModuleEquiv`. -/
@[simp]
theorem isJNPAModuleEquiv_iff [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    [AddCommGroup A] [Module R A]
    (l₁ r₁ σ₁ : A →ₗ[R] Module.End R V) (l₂ r₂ σ₂ : A →ₗ[R] Module.End R W)
    (f : V ≃ₗ[R] W) :
    IsJNPAModuleEquiv l₁ r₁ σ₁ l₂ r₂ σ₂ f ↔
      (∀ a : A, ∀ v : V, f (l₁ a v) = l₂ a (f v)) ∧
      (∀ a : A, ∀ v : V, f (r₁ a v) = r₂ a (f v)) ∧
      (∀ a : A, ∀ v : V, f (σ₁ a v) = σ₂ a (f v)) := by rfl

/-- Definition 3.3: A finite-dimensional Jacobi Novikov-Poisson algebra `(A, ·, ∘)` is Frobenius
if its adjoint module `(A, L_{A,∘}, R_{A,∘}, L_{A,·})` is isomorphic to the dual adjoint module
`(A^*, L_{A,∘}^* + R_{A,∘}^*, -R_{A,∘}^*, -L_{A,·}^*)`. -/
def IsFrobeniusJNPA {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (circ : A →ₗ[k] A →ₗ[k] A) : Prop :=
  IsJacobiNovikovPoisson circ ∧ FiniteDimensional k A ∧
    ∃ f : A ≃ₗ[k] Module.Dual k A,
      IsJNPAModuleEquiv (adjointLeft circ) (adjointRight circ) (adjointAssoc k A)
        (dualRep (adjointLeft circ) + dualRep (adjointRight circ))
        (-dualRep (adjointRight circ)) (-dualRep (adjointAssoc k A)) f

/-- Characterization of `IsFrobeniusJNPA`. -/
@[simp]
theorem isFrobeniusJNPA_iff {k A : Type*} [Field k] [CommRing A] [Algebra k A]
    (circ : A →ₗ[k] A →ₗ[k] A) :
    IsFrobeniusJNPA circ ↔
      IsJacobiNovikovPoisson circ ∧ FiniteDimensional k A ∧
        ∃ f : A ≃ₗ[k] Module.Dual k A,
          IsJNPAModuleEquiv (adjointLeft circ) (adjointRight circ) (adjointAssoc k A)
            (dualRep (adjointLeft circ) + dualRep (adjointRight circ))
            (-dualRep (adjointRight circ)) (-dualRep (adjointAssoc k A)) f := by rfl

end Modules

/-! ### 2. Integrals and Invariant Symmetric Bilinear Forms (Def. 3.4, Rmk. 3.5, Lem. 3.9) -/

section IntegralsDefs

variable (k A : Type*) [Field k] [CommRing A] [Algebra k A]

/-- Definition 3.4: The vector space `∫_A` of integrals on `(A, ·, ∘)`. -/
def integralSubmodule (circ : A →ₗ[k] A →ₗ[k] A) : Submodule k (Module.Dual k A) where
  carrier := { v | IsIntegral circ v }
  zero_mem' := (isIntegral_iff circ 0).mpr fun _ _ _ ↦ by simp
  add_mem' {u v} hu hv := (isIntegral_iff circ (u + v)).mpr fun a b c ↦ by
    have hu' := (isIntegral_iff circ u).mp hu a b c
    have hv' := (isIntegral_iff circ v).mp hv a b c
    simp only [LinearMap.add_apply, hu', hv', neg_add]
  smul_mem' r {v} hv := (isIntegral_iff circ (r • v)).mpr fun a b c ↦ by
    have hv' := (isIntegral_iff circ v).mp hv a b c
    simp only [LinearMap.smul_apply, hv', smul_neg]

/-- The submodule of symmetric invariant bilinear forms on `(A, ·, ∘)`. -/
def invariantSymmBilinFormSubmodule (circ : A →ₗ[k] A →ₗ[k] A) :
    Submodule k (LinearMap.BilinForm k A) where
  carrier := { B | B.IsSymm ∧ IsJNPAInvariantBilinForm circ B }
  zero_mem' := ⟨LinearMap.BilinForm.isSymm_zero,
    (isJNPAInvariantBilinForm_iff circ 0).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩⟩
  add_mem' {B₁ B₂} h₁ h₂ := by
    have h1inv := (isJNPAInvariantBilinForm_iff circ B₁).mp h₁.2
    have h2inv := (isJNPAInvariantBilinForm_iff circ B₂).mp h₂.2
    refine ⟨h₁.1.add h₂.1, (isJNPAInvariantBilinForm_iff circ (B₁ + B₂)).mpr ⟨fun a b c ↦ ?_,
      fun a b c ↦ ?_⟩⟩
    · simp only [LinearMap.add_apply, h1inv.1 a b c, h2inv.1 a b c]
    · simp only [LinearMap.add_apply, h1inv.2 a b c, h2inv.2 a b c, neg_add]
  smul_mem' r {B} hB := by
    have hinv := (isJNPAInvariantBilinForm_iff circ B).mp hB.2
    refine ⟨hB.1.smul r, (isJNPAInvariantBilinForm_iff circ (r • B)).mpr ⟨fun a b c ↦ ?_,
      fun a b c ↦ ?_⟩⟩
    · simp only [LinearMap.smul_apply, hinv.1 a b c]
    · simp only [LinearMap.smul_apply, hinv.2 a b c, smul_neg]

/-- Lemma 3.9 (`lem-bij`): Linear isomorphism between `∫_A` and the space of invariant symmetric
bilinear forms on `(A, ·, ∘)`, given by `v ↦ ((a, b) ↦ v (a * b))` and `B ↦ (a ↦ B a 1)`. -/
def integralEquivInvariantSymmBilinForm (circ : A →ₗ[k] A →ₗ[k] A) :
    integralSubmodule k A circ ≃ₗ[k] invariantSymmBilinFormSubmodule k A circ where
  toFun v :=
    ⟨(LinearMap.mul k A).compr₂ v.1, by
      refine ⟨⟨fun a b ↦ ?_⟩, (isJNPAInvariantBilinForm_iff _ _).mpr ⟨fun a b c ↦ ?_,
        fun a b c ↦ ?_⟩⟩
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_comm]
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', mul_assoc]
      · simp only [LinearMap.compr₂_apply, LinearMap.mul_apply']
        exact ((isIntegral_iff circ v.1).mp v.2) a b c⟩
  map_add' u v := by ext a b; simp [LinearMap.compr₂_apply]
  map_smul' r v := by ext a b; simp [LinearMap.compr₂_apply]
  invFun B :=
    ⟨B.1.flip 1, by
      change IsIntegral circ (B.1.flip 1)
      rw [isIntegral_iff]
      intro a b c
      have hsymm := B.2.1
      have hinv := (isJNPAInvariantBilinForm_iff circ B.1).mp B.2.2
      change B.1 (circ a b * c) 1 = -B.1 (b * (circ a c + circ c a)) 1
      calc B.1 (circ a b * c) 1
          = B.1 (circ a b) (c * 1) := hinv.1 (circ a b) c 1
        _ = B.1 (circ a b) c := by rw [mul_one]
        _ = -B.1 b (circ a c + circ c a) := hinv.2 a b c
        _ = -B.1 (circ a c + circ c a) b := by rw [hsymm.eq]
        _ = -B.1 (circ a c + circ c a) (b * 1) := by rw [mul_one]
        _ = -B.1 ((circ a c + circ c a) * b) 1 := by rw [hinv.1]
        _ = -B.1 (b * (circ a c + circ c a)) 1 := by rw [mul_comm]⟩
  left_inv v := by ext a; simp [LinearMap.compr₂_apply]
  right_inv B := by
    ext a b
    have hinv := (isJNPAInvariantBilinForm_iff circ B.1).mp B.2.2
    change B.1 (a * b) 1 = B.1 a b
    rw [hinv.1 a b 1, mul_one]

end IntegralsDefs

section Integrals

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Membership characterization of `integralSubmodule`. -/
@[simp]
theorem mem_integralSubmodule (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) :
    v ∈ integralSubmodule k A circ ↔ IsIntegral circ v := by rfl

/-- Remark 3.5: Taking `b = c = 1` in Eq. `integral` yields `2 • v (a ∘ 1) = -v (1 ∘ a)`. -/
theorem IsIntegral.two_mul_apply_circ_one {circ : A →ₗ[k] A →ₗ[k] A} {v : Module.Dual k A}
    (hv : IsIntegral circ v) (a : A) :
    (2 : ℕ) • v (circ a 1) = -v (circ 1 a) := by
  have h := (isIntegral_iff circ v).mp hv a 1 1
  simp only [mul_one, one_mul, map_add] at h
  rw [two_smul]; linear_combination h

/-- Characterization of integrals on a JNPA: `v` is an integral if and only if
`v (1 ∘ x + 2 • ((1 ∘ 1) * x)) = 0` for every `x : A`. -/
theorem IsJacobiNovikovPoisson.isIntegral_iff_apply_add_two_mul
    {circ : A →ₗ[k] A →ₗ[k] A} (hA : IsJacobiNovikovPoisson circ) (v : Module.Dual k A) :
    IsIntegral circ v ↔ ∀ x : A, v (circ 1 x + (2 : ℕ) • (circ 1 1 * x)) = 0 := by
  rw [isIntegral_iff]
  constructor
  · intro hv x
    have h := hv 1 1 x
    rw [one_mul, hA.eq_mul_one_circ x 1, mul_comm x (circ 1 1)] at h
    simp only [map_add, two_smul] at h ⊢; linear_combination h
  · intro hv a b c
    have hid : circ a b * c + b * (circ a c + circ c a) =
        circ 1 (a * b * c) + (2 : ℕ) • (circ 1 1 * (a * b * c)) := by
      have hP := hA.eq_shiftMul_derivationOfJNPA
      set P := derivationOfJNPA hA; set ξ := shiftOfJNPA circ
      have heval : ∀ x y : A, circ x y = x * P y + ξ * x * y := fun x y ↦ by
        conv_lhs => rw [hP]
        rw [shiftMul_apply, derivationJNPA_apply]
      rw [heval a b, heval a c, heval c a, heval 1 (a * b * c), heval 1 1,
        Derivation.leibniz, Derivation.leibniz, Derivation.map_one_eq_zero]
      simp only [smul_eq_mul, two_smul]; ring
    have h0 := hv (a * b * c)
    rw [← hid, map_add] at h0; exact eq_neg_of_add_eq_zero_left h0

/-- Membership characterization of `invariantSymmBilinFormSubmodule`. -/
@[simp]
theorem mem_invariantSymmBilinFormSubmodule (circ : A →ₗ[k] A →ₗ[k] A)
    (B : LinearMap.BilinForm k A) :
    B ∈ invariantSymmBilinFormSubmodule k A circ ↔
      B.IsSymm ∧ IsJNPAInvariantBilinForm circ B := by rfl

/-- Pointwise evaluation of `integralEquivInvariantSymmBilinForm`. -/
@[simp]
theorem integralEquivInvariantSymmBilinForm_apply_apply (circ : A →ₗ[k] A →ₗ[k] A)
    (v : integralSubmodule k A circ) (a b : A) :
    (integralEquivInvariantSymmBilinForm k A circ v : LinearMap.BilinForm k A) a b =
      v.1 (a * b) := by rfl

/-- Pointwise evaluation of the inverse of `integralEquivInvariantSymmBilinForm`. -/
@[simp]
theorem integralEquivInvariantSymmBilinForm_symm_apply_apply (circ : A →ₗ[k] A →ₗ[k] A)
    (B : invariantSymmBilinFormSubmodule k A circ) (a : A) :
    ((integralEquivInvariantSymmBilinForm k A circ).symm B : Module.Dual k A) a = B.1 a 1 := by rfl

/-- Under Lemma 3.9, an integral `v` is nondegenerate if and only if its corresponding symmetric
invariant bilinear form `B_v` is nondegenerate. -/
theorem isNondegenerateIntegral_iff_bilinForm_nondegenerate (circ : A →ₗ[k] A →ₗ[k] A)
    (v : integralSubmodule k A circ) :
    IsNondegenerateIntegral v.1 ↔
      (integralEquivInvariantSymmBilinForm k A circ v : LinearMap.BilinForm k A).Nondegenerate := by
  rw [isNondegenerateIntegral_iff]
  refine ⟨fun hv ↦ ⟨fun a ha ↦ hv a ha, fun b hb ↦ hv b fun a ↦ ?_⟩, fun hB a ha ↦ hB.1 a ha⟩
  rw [mul_comm]; exact hb a

end Integrals

/-! ### 3. Differential Frobenius Algebras and Example 3.8 (Prop. 3.7, Ex. 3.8) -/

section DiffFrobenius

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- A unital commutative differential Frobenius algebra `(A, ·, P, B)` consists of a derivation
`P : A →ₗ[k] A` and a nondegenerate symmetric associative bilinear form `B` on `(A, ·)`. -/
def IsCommDiffFrobenius (P : A →ₗ[k] A) (B : LinearMap.BilinForm k A) : Prop :=
  (∀ a b : A, P (a * b) = P a * b + a * P b) ∧
    B.IsSymm ∧ B.Nondegenerate ∧ ∀ a b c : A, B (a * b) c = B a (b * c)

/-- Characterization of `IsCommDiffFrobenius`. -/
@[simp]
theorem isCommDiffFrobenius_iff (P : A →ₗ[k] A) (B : LinearMap.BilinForm k A) :
    IsCommDiffFrobenius P B ↔
      (∀ a b : A, P (a * b) = P a * b + a * P b) ∧
        B.IsSymm ∧ B.Nondegenerate ∧ ∀ a b c : A, B (a * b) c = B a (b * c) := by rfl

/-- For a derivation `P : Derivation k A A`, `IsCommDiffFrobenius P.toLinearMap B` holds if and
only if `B` is symmetric, nondegenerate, and associative. -/
theorem isCommDiffFrobenius_derivation_iff (P : Derivation k A A) (B : LinearMap.BilinForm k A) :
    IsCommDiffFrobenius P.toLinearMap B ↔
      B.IsSymm ∧ B.Nondegenerate ∧ ∀ a b c : A, B (a * b) c = B a (b * c) := by
  rw [isCommDiffFrobenius_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun a b ↦ ?_, h⟩⟩
  change P (a * b) = P a * b + a * P b
  rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring

/-- `[LLB]` Proposition 3.3 (proved directly): The adjoint `Phat` of a derivation `P` with respect
to a commutative differential Frobenius bilinear form `B` makes `(A, ·, P, Phat)` a unital
admissible commutative differential algebra. -/
theorem isUnitalAdmissibleDiff_of_isCommDiffFrobenius {P : Derivation k A A}
    {B : LinearMap.BilinForm k A} {Phat : A →ₗ[k] A}
    (hFrob : IsCommDiffFrobenius P.toLinearMap B) (hAdj : ∀ a b : A, B (P a) b = B a (Phat b)) :
    IsUnitalAdmissibleDiff P Phat := by
  rcases hFrob with ⟨_, _, hND, hAssoc⟩
  rw [isUnitalAdmissibleDiff_iff]
  intro a b
  apply sub_eq_zero.mp
  apply hND.2
  intro c
  rw [map_sub]
  have hc : B c (Phat (a * b)) = B c (Phat a * b - a * P b) := by
    have hleib : P c * b = P (c * b) - c * P b := by
      have hl := P.leibniz c b; simp only [smul_eq_mul] at hl; linear_combination -hl
    calc B c (Phat (a * b))
        = B (P c) (a * b) := (hAdj c (a * b)).symm
      _ = B (P c) (b * a) := by rw [mul_comm a b]
      _ = B (P c * b) a := (hAssoc (P c) b a).symm
      _ = B (P (c * b) - c * P b) a := by rw [hleib]
      _ = B (P (c * b)) a - B (c * P b) a := by simp only [map_sub, LinearMap.sub_apply]
      _ = B (c * b) (Phat a) - B c (P b * a) := by rw [hAdj (c * b) a, hAssoc c (P b) a]
      _ = B c (b * Phat a) - B c (a * P b) := by rw [hAssoc c b (Phat a), mul_comm (P b) a]
      _ = B c (Phat a * b - a * P b) := by rw [mul_comm b (Phat a), ← map_sub]
  rw [hc, sub_self]

/-- Proposition 3.7 (`FroJNP`): Given a unital commutative differential Frobenius algebra
`(A, ·, P, B)` over a field `k` with `char k ≠ 2` and the `B`-adjoint `Phat` of `P`, the
deformed algebra `(A, ·, ∘_q, B)` is a quadratic JNPA if and only if `q = -1/2` or `Phat` is a
derivation of `(A, ·)`. -/
theorem isQuadraticJNPA_admissibleDeform_iff (h2 : (2 : k) ≠ 0) {P : Derivation k A A}
    {B : LinearMap.BilinForm k A} {Phat : A →ₗ[k] A}
    (hFrob : IsCommDiffFrobenius P.toLinearMap B)
    (hAdj : ∀ a b : A, B (P a) b = B a (Phat b)) (q : k) :
    IsQuadraticJNPA (admissibleDeform P Phat q) B ↔
      q = -(2 : k)⁻¹ ∨ ∀ a b : A, Phat (a * b) = Phat a * b + a * Phat b := by
  have hAdm := isUnitalAdmissibleDiff_of_isCommDiffFrobenius hFrob hAdj
  have hJNPA := isJacobiNovikovPoisson_admissibleDeform hAdm q
  rcases hFrob with ⟨_, hSymm, hND, hAssoc⟩
  have hAdj' : ∀ x y : A, B (Phat x) y = B x (P y) := fun x y ↦ by
    rw [hSymm.eq (Phat x) y, ← hAdj y x, hSymm.eq (P y) x]
  have hkey : ∀ a b c : A,
      B (admissibleDeform P Phat q a b) c +
          B b (admissibleDeform P Phat q a c + admissibleDeform P Phat q c a) =
        B a ((1 + 2 * q) • (Phat 1 * b * c)) := fun a b c ↦ by
    have ht3 : B b (admissibleDeform P Phat q c a) = B a (Phat (b * c) + q • P (b * c)) := by
      calc B b (admissibleDeform P Phat q c a)
          = B b (c * (P a + q • Phat a)) := by rw [admissibleDeform_apply]
        _ = B (c * (P a + q • Phat a)) b := hSymm.eq _ _
        _ = B ((P a + q • Phat a) * c) b := by rw [mul_comm c]
        _ = B (P a + q • Phat a) (c * b) := hAssoc _ _ _
        _ = B (P a + q • Phat a) (b * c) := by rw [mul_comm c b]
        _ = B (P a) (b * c) + q * B (Phat a) (b * c) := by
            simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
        _ = B a (Phat (b * c)) + q * B a (P (b * c)) := by rw [hAdj, hAdj']
        _ = B a (Phat (b * c) + q • P (b * c)) := by simp only [map_add, map_smul, smul_eq_mul]
    have hsum :
        (P b + q • Phat b) * c + (P c + q • Phat c) * b + (Phat (b * c) + q • P (b * c)) =
          (1 + 2 * q) • (Phat 1 * b * c) := by
      rw [hAdm.eq_mul_sub b, hAdm.eq_mul_sub c, hAdm.eq_mul_sub (b * c), Derivation.leibniz]
      simp only [smul_eq_mul, smul_sub, smul_add, add_smul, one_smul, add_mul, sub_mul,
        Algebra.smul_mul_assoc]
      have h2q : (2 * q) • (Phat 1 * b * c) = q • (Phat 1 * b * c) + q • (Phat 1 * b * c) := by
        rw [two_mul, add_smul]
      have hc1 : q • (Phat 1 * c * b) = q • (Phat 1 * b * c) := by congr 1; ring
      have hc2 : Phat 1 * (b * c) = Phat 1 * b * c := by ring
      have hc3 : b * P c = P c * b := mul_comm _ _
      have hc4 : c * P b = P b * c := mul_comm _ _
      rw [h2q, hc1, hc2, hc3, hc4]; abel
    calc B (admissibleDeform P Phat q a b) c +
            B b (admissibleDeform P Phat q a c + admissibleDeform P Phat q c a)
        = B (a * (P b + q • Phat b)) c + B b (a * (P c + q • Phat c)) +
            B b (admissibleDeform P Phat q c a) := by
          simp only [admissibleDeform_apply, map_add, add_assoc]
      _ = B a ((P b + q • Phat b) * c) + B a ((P c + q • Phat c) * b) +
            B a (Phat (b * c) + q • P (b * c)) := by
          rw [hAssoc, hSymm.eq b (a * _), hAssoc, ht3]
      _ = B a ((P b + q • Phat b) * c + (P c + q • Phat c) * b +
            (Phat (b * c) + q • P (b * c))) := by simp only [map_add]
      _ = B a ((1 + 2 * q) • (Phat 1 * b * c)) := by rw [hsum]
  have hder : (∀ a b : A, Phat (a * b) = Phat a * b + a * Phat b) ↔ Phat 1 = 0 := by
    refine ⟨fun h ↦ by have h1 := h 1 1; simp only [mul_one, one_mul] at h1; linear_combination -h1,
      fun h1 a b ↦ by
        rw [hAdm.eq_mul_sub (a * b), hAdm.eq_mul_sub a, hAdm.eq_mul_sub b, h1, zero_mul, zero_sub,
          Derivation.leibniz]; simp only [smul_eq_mul]; ring⟩
  have hq : 1 + 2 * q = 0 ↔ q = -(2 : k)⁻¹ := by
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; have := mul_inv_cancel₀ h2; linear_combination -this⟩
    have h' : 2 * q = -1 := by linear_combination h
    calc q = (2 : k)⁻¹ * (2 * q) := by rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]
      _ = -(2 : k)⁻¹ := by rw [h']; ring
  rw [isQuadraticJNPA_iff, isJNPAInvariantBilinForm_iff, hder]
  refine ⟨fun hQ ↦ ?_, fun hcase ↦ ⟨hJNPA, hSymm, hND, hAssoc, fun a b c ↦ ?_⟩⟩
  · have h0 : ∀ a : A, B a ((1 + 2 * q) • Phat 1) = 0 := fun a ↦ by
      have h := hkey a 1 1; rw [mul_one, mul_one, hQ.2.2.2.2 a 1 1, neg_add_cancel] at h
      exact h.symm
    exact (smul_eq_zero.mp (hND.2 _ h0)).imp hq.mp id
  · apply eq_neg_of_add_eq_zero_left; rw [hkey a b c]
    rcases hcase with rfl | hP1
    · rw [hq.mpr rfl, zero_smul, map_zero]
    · rw [hP1, zero_mul, zero_mul, smul_zero, map_zero]

end DiffFrobenius

/-! #### Example 3.8 -/

section Example38

/-- Underlying 4-dimensional commutative algebra `k[x]/(x^4)` of Example 3.8, with basis
`e₁ = (1, 0, 0, 0)`, `e₂ = (0, 1, 0, 0)`, `e₃ = (0, 0, 1, 0)`, `e₄ = (0, 0, 0, 1)`. -/
@[ext]
structure Ex38Alg (k : Type*) where
  /-- Coordinate along `e₁ = 1`. -/
  c1 : k
  /-- Coordinate along `e₂`. -/
  c2 : k
  /-- Coordinate along `e₃ = e₂²`. -/
  c3 : k
  /-- Coordinate along `e₄ = e₂³`. -/
  c4 : k

variable {k : Type*} [Field k]

/-- Basis vector `e₁ = 1` of `Ex38Alg k`. -/
def ex38E1 : Ex38Alg k := ⟨1, 0, 0, 0⟩

/-- Basis vector `e₂` of `Ex38Alg k`. -/
def ex38E2 : Ex38Alg k := ⟨0, 1, 0, 0⟩

/-- Basis vector `e₃` of `Ex38Alg k`. -/
def ex38E3 : Ex38Alg k := ⟨0, 0, 1, 0⟩

/-- Basis vector `e₄` of `Ex38Alg k`. -/
def ex38E4 : Ex38Alg k := ⟨0, 0, 0, 1⟩

instance instAddCommGroupEx38Alg : AddCommGroup (Ex38Alg k) where
  zero := ⟨0, 0, 0, 0⟩
  add x y := ⟨x.c1 + y.c1, x.c2 + y.c2, x.c3 + y.c3, x.c4 + y.c4⟩
  neg x := ⟨-x.c1, -x.c2, -x.c3, -x.c4⟩
  sub x y := ⟨x.c1 - y.c1, x.c2 - y.c2, x.c3 - y.c3, x.c4 - y.c4⟩
  nsmul n x := ⟨n • x.c1, n • x.c2, n • x.c3, n • x.c4⟩
  zsmul n x := ⟨n • x.c1, n • x.c2, n • x.c3, n • x.c4⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

@[simp] private theorem ex38_zero_c1 : (0 : Ex38Alg k).c1 = 0 := rfl
@[simp] private theorem ex38_zero_c2 : (0 : Ex38Alg k).c2 = 0 := rfl
@[simp] private theorem ex38_zero_c3 : (0 : Ex38Alg k).c3 = 0 := rfl
@[simp] private theorem ex38_zero_c4 : (0 : Ex38Alg k).c4 = 0 := rfl
@[simp] private theorem ex38_add_c1 (x y : Ex38Alg k) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private theorem ex38_add_c2 (x y : Ex38Alg k) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] private theorem ex38_add_c3 (x y : Ex38Alg k) : (x + y).c3 = x.c3 + y.c3 := rfl
@[simp] private theorem ex38_add_c4 (x y : Ex38Alg k) : (x + y).c4 = x.c4 + y.c4 := rfl
@[simp] private theorem ex38_sub_c1 (x y : Ex38Alg k) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] private theorem ex38_sub_c2 (x y : Ex38Alg k) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] private theorem ex38_sub_c3 (x y : Ex38Alg k) : (x - y).c3 = x.c3 - y.c3 := rfl
@[simp] private theorem ex38_sub_c4 (x y : Ex38Alg k) : (x - y).c4 = x.c4 - y.c4 := rfl
@[simp] private theorem ex38_neg_c1 (x : Ex38Alg k) : (-x).c1 = -x.c1 := rfl
@[simp] private theorem ex38_neg_c2 (x : Ex38Alg k) : (-x).c2 = -x.c2 := rfl
@[simp] private theorem ex38_neg_c3 (x : Ex38Alg k) : (-x).c3 = -x.c3 := rfl
@[simp] private theorem ex38_neg_c4 (x : Ex38Alg k) : (-x).c4 = -x.c4 := rfl

/-- Associative multiplication on `Ex38Alg k` (`k[x]/(x^4)`). -/
def Ex38Alg.mul (x y : Ex38Alg k) : Ex38Alg k :=
  ⟨x.c1 * y.c1, x.c1 * y.c2 + x.c2 * y.c1, x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1,
    x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1⟩

instance instCommRingEx38Alg : CommRing (Ex38Alg k) where
  one := ⟨1, 0, 0, 0⟩
  mul := Ex38Alg.mul
  left_distrib a b c := show Ex38Alg.mul a (b + c) = Ex38Alg.mul a b + Ex38Alg.mul a c by
    ext <;> simp [Ex38Alg.mul] <;> ring
  right_distrib a b c := show Ex38Alg.mul (a + b) c = Ex38Alg.mul a c + Ex38Alg.mul b c by
    ext <;> simp [Ex38Alg.mul] <;> ring
  zero_mul a := show Ex38Alg.mul 0 a = 0 by ext <;> simp [Ex38Alg.mul]
  mul_zero a := show Ex38Alg.mul a 0 = 0 by ext <;> simp [Ex38Alg.mul]
  mul_assoc a b c := show Ex38Alg.mul (Ex38Alg.mul a b) c = Ex38Alg.mul a (Ex38Alg.mul b c) by
    ext <;> simp [Ex38Alg.mul] <;> ring
  one_mul a := show Ex38Alg.mul ⟨1, 0, 0, 0⟩ a = a by ext <;> simp [Ex38Alg.mul]
  mul_one a := show Ex38Alg.mul a ⟨1, 0, 0, 0⟩ = a by ext <;> simp [Ex38Alg.mul]
  mul_comm a b := show Ex38Alg.mul a b = Ex38Alg.mul b a by
    ext <;> simp [Ex38Alg.mul] <;> ring

@[simp] private theorem ex38_mul_c1 (x y : Ex38Alg k) : (x * y).c1 = x.c1 * y.c1 := rfl
@[simp] private theorem ex38_mul_c2 (x y : Ex38Alg k) :
    (x * y).c2 = x.c1 * y.c2 + x.c2 * y.c1 := rfl
@[simp] private theorem ex38_mul_c3 (x y : Ex38Alg k) :
    (x * y).c3 = x.c1 * y.c3 + x.c2 * y.c2 + x.c3 * y.c1 := rfl
@[simp] private theorem ex38_mul_c4 (x y : Ex38Alg k) :
    (x * y).c4 = x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 := rfl

instance instModuleEx38Alg : Module k (Ex38Alg k) where
  smul r x := ⟨r * x.c1, r * x.c2, r * x.c3, r * x.c4⟩
  one_smul x := by ext <;> exact one_mul _
  mul_smul r s x := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r x y := by ext <;> exact mul_add _ _ _
  add_smul r s x := by ext <;> exact add_mul _ _ _
  zero_smul x := by ext <;> exact zero_mul _

@[simp] private theorem ex38_smul_c1 (r : k) (x : Ex38Alg k) : (r • x).c1 = r * x.c1 := rfl
@[simp] private theorem ex38_smul_c2 (r : k) (x : Ex38Alg k) : (r • x).c2 = r * x.c2 := rfl
@[simp] private theorem ex38_smul_c3 (r : k) (x : Ex38Alg k) : (r • x).c3 = r * x.c3 := rfl
@[simp] private theorem ex38_smul_c4 (r : k) (x : Ex38Alg k) : (r • x).c4 = r * x.c4 := rfl

instance instAlgebraEx38Alg : Algebra k (Ex38Alg k) :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

end Example38

section Example38Defs

variable (k : Type*) [Field k]

/-- The derivation `P` of Example 3.8 over a field of characteristic zero. -/
def ex38Deriv [CharZero k] : Derivation k (Ex38Alg k) (Ex38Alg k) :=
  Derivation.mk'
    { toFun := fun x ↦
        ⟨0, (3 : k)⁻¹ * x.c2, (2 : k)⁻¹ * x.c2 + (2 / 3 : k) * x.c3, x.c2 + x.c3 + x.c4⟩
      map_add' := fun x y ↦ by ext <;> simp <;> ring
      map_smul' := fun r x ↦ by ext <;> simp <;> ring }
    (fun x y ↦ by
      have h3 : (3 : k) ≠ 0 := by norm_num
      ext <;> simp only [smul_eq_mul, ex38_add_c1, ex38_add_c2, ex38_add_c3, ex38_add_c4,
        ex38_mul_c1, ex38_mul_c2, ex38_mul_c3, ex38_mul_c4, LinearMap.coe_mk, AddHom.coe_mk] <;>
        field_simp [h3] <;> ring)

/-- The symmetric bilinear form `B` of Example 3.8 (`B (x, y) = (x * y).c4`). -/
def ex38Bilin : LinearMap.BilinForm k (Ex38Alg k) :=
  LinearMap.mk₂ k (fun x y ↦ x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- The adjoint linear operator `Phat` of Example 3.8. -/
def ex38Adjoint : Ex38Alg k →ₗ[k] Ex38Alg k where
  toFun y := ⟨y.c1, y.c1 + (2 / 3 : k) * y.c2, y.c1 + (2 : k)⁻¹ * y.c2 + (3 : k)⁻¹ * y.c3, 0⟩
  map_add' _ _ := by ext <;> simp <;> ring
  map_smul' _ _ := by ext <;> simp <;> ring

end Example38Defs

section Example38

variable {k : Type*} [Field k]

/-- Pointwise evaluation of `ex38Deriv`. -/
@[simp]
theorem ex38Deriv_apply [CharZero k] (x : Ex38Alg k) :
    ex38Deriv k x =
      ⟨0, (3 : k)⁻¹ * x.c2, (2 : k)⁻¹ * x.c2 + (2 / 3 : k) * x.c3, x.c2 + x.c3 + x.c4⟩ := by rfl

/-- Pointwise evaluation of `ex38Bilin`. -/
@[simp]
theorem ex38Bilin_apply (x y : Ex38Alg k) :
    ex38Bilin k x y = x.c1 * y.c4 + x.c2 * y.c3 + x.c3 * y.c2 + x.c4 * y.c1 := by rfl

/-- Pointwise evaluation of `ex38Adjoint`. -/
@[simp]
theorem ex38Adjoint_apply (y : Ex38Alg k) :
    ex38Adjoint k y =
      ⟨y.c1, y.c1 + (2 / 3 : k) * y.c2, y.c1 + (2 : k)⁻¹ * y.c2 + (3 : k)⁻¹ * y.c3, 0⟩ := by rfl

/-- Example 3.8: `(Ex38Alg k, ·, ex38Deriv k, ex38Bilin k)` is a unital commutative differential
Frobenius algebra over any field `k` of characteristic zero. -/
theorem isCommDiffFrobenius_ex38 [CharZero k] :
    IsCommDiffFrobenius (ex38Deriv k).toLinearMap (ex38Bilin k) := by
  rw [isCommDiffFrobenius_derivation_iff]
  have hsymm : (ex38Bilin k).IsSymm := ⟨fun x y ↦ by simp only [ex38Bilin_apply]; ring⟩
  have hsepL : ∀ x : Ex38Alg k, (∀ y : Ex38Alg k, ex38Bilin k x y = 0) → x = 0 := fun x hx ↦ by
    have h4 := hx ex38E4; have h3 := hx ex38E3; have h2 := hx ex38E2; have h1 := hx ex38E1
    simp only [ex38Bilin_apply, ex38E1, ex38E2, ex38E3, ex38E4, mul_zero, mul_one, zero_add,
      add_zero] at h1 h2 h3 h4
    ext <;> simp [h1, h2, h3, h4]
  refine ⟨hsymm, ⟨hsepL, fun y hy ↦ hsepL y fun x ↦ by rw [hsymm.eq]; exact hy x⟩,
    fun x y z ↦ by simp only [ex38Bilin_apply, ex38_mul_c1, ex38_mul_c2, ex38_mul_c3,
      ex38_mul_c4]; ring⟩

/-- Example 3.8: `ex38Adjoint k` is the `ex38Bilin k`-adjoint of `ex38Deriv k`. -/
theorem ex38Bilin_deriv_adjoint [CharZero k] (x y : Ex38Alg k) :
    ex38Bilin k (ex38Deriv k x) y = ex38Bilin k x (ex38Adjoint k y) := by
  simp only [ex38Bilin_apply, ex38Deriv_apply, ex38Adjoint_apply]
  ring

/-- Example 3.8 (line 1412): Exact values of `ex38Adjoint k` on the four basis elements. -/
theorem ex38Adjoint_basis :
    ex38Adjoint k ex38E1 = ex38E1 + ex38E2 + ex38E3 ∧
    ex38Adjoint k ex38E2 = (2 / 3 : k) • ex38E2 + (2 : k)⁻¹ • ex38E3 ∧
    ex38Adjoint k ex38E3 = (3 : k)⁻¹ • ex38E3 ∧
    ex38Adjoint k ex38E4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [ex38E1, ex38E2, ex38E3, ex38E4])

/-- Example 3.8: By Proposition 3.7, `(Ex38Alg k, ·, ∘_{-1/2}, ex38Bilin k)` is a quadratic
Jacobi Novikov-Poisson algebra. -/
theorem isQuadraticJNPA_ex38 [CharZero k] :
    IsQuadraticJNPA (admissibleDeform (ex38Deriv k) (ex38Adjoint k) (-(2 : k)⁻¹))
      (ex38Bilin k) := by
  have h2 : (2 : k) ≠ 0 := by norm_num
  exact (isQuadraticJNPA_admissibleDeform_iff h2 isCommDiffFrobenius_ex38
    ex38Bilin_deriv_adjoint (-(2 : k)⁻¹)).mpr (Or.inl rfl)

/-- Example 3.8 (lines 1416–1418): All nine nonzero basis products of `∘_{-1/2}`. -/
theorem ex38Deform_basis [CharZero k] :
    let c := admissibleDeform (ex38Deriv k) (ex38Adjoint k) (-(2 : k)⁻¹)
    c ex38E1 ex38E1 = -(2 : k)⁻¹ • ex38E1 - (2 : k)⁻¹ • ex38E2 - (2 : k)⁻¹ • ex38E3 ∧
    c ex38E1 ex38E2 = (4 : k)⁻¹ • ex38E3 + ex38E4 ∧
    c ex38E1 ex38E3 = (2 : k)⁻¹ • ex38E3 + ex38E4 ∧
    c ex38E1 ex38E4 = ex38E4 ∧
    c ex38E2 ex38E1 = -(2 : k)⁻¹ • ex38E2 - (2 : k)⁻¹ • ex38E3 - (2 : k)⁻¹ • ex38E4 ∧
    c ex38E2 ex38E2 = (4 : k)⁻¹ • ex38E4 ∧
    c ex38E2 ex38E3 = (2 : k)⁻¹ • ex38E4 ∧
    c ex38E3 ex38E1 = -(2 : k)⁻¹ • ex38E3 - (2 : k)⁻¹ • ex38E4 ∧
    c ex38E4 ex38E1 = -(2 : k)⁻¹ • ex38E4 := by
  have h2 : (2 : k) ≠ 0 := by norm_num
  have h3 : (3 : k) ≠ 0 := by norm_num
  have h4 : (4 : k) ≠ 0 := by norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (ext <;> simp [ex38E1, ex38E2, ex38E3, ex38E4] <;> field_simp [h2, h3, h4] <;> ring)

end Example38

/-! ### 4. Equivalent Characterizations of Frobenius JNPAs (Theorem 3.10) -/

section FrobeniusEquiv

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- Theorem 3.10 (`pair`): A Jacobi Novikov-Poisson-Frobenius pair `(v, e)` consists of an
integral `v ∈ ∫_A` and an element `e = ∑ e¹ ⊗ e² ∈ A ⊗[k] A` satisfying
`∑ (a · e¹) ⊗ e² = ∑ e¹ ⊗ (e² · a)` and `∑ v(e¹) • e² = ∑ v(e²) • e¹ = 1`. -/
def IsJNPFrobeniusPair (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) (e : A ⊗[k] A) : Prop :=
  IsIntegral circ v ∧
    (∀ a : A, (LinearMap.mulLeft k a).rTensor A e = (LinearMap.mulRight k a).lTensor A e) ∧
    (TensorProduct.lid k A (v.rTensor A e) = 1) ∧
    (TensorProduct.rid k A (v.lTensor A e) = 1)

/-- Characterization of `IsJNPFrobeniusPair`. -/
@[simp]
theorem isJNPFrobeniusPair_iff (circ : A →ₗ[k] A →ₗ[k] A) (v : Module.Dual k A) (e : A ⊗[k] A) :
    IsJNPFrobeniusPair circ v e ↔
      IsIntegral circ v ∧
        (∀ a : A, (LinearMap.mulLeft k a).rTensor A e = (LinearMap.mulRight k a).lTensor A e) ∧
        (TensorProduct.lid k A (v.rTensor A e) = 1) ∧
        (TensorProduct.rid k A (v.lTensor A e) = 1) := by rfl

/-- Theorem 3.10: The Euler-Casimir element `ω_A = ∑ e¹ · e² ∈ A` associated to `e ∈ A ⊗[k] A`. -/
def eulerCasimir (e : A ⊗[k] A) : A :=
  LinearMap.mul' k A e

/-- Evaluation of `eulerCasimir` on a pure tensor. -/
@[simp]
theorem eulerCasimir_tmul (a b : A) : eulerCasimir (a ⊗ₜ[k] b) = a * b := by rfl

/-- Key invariance identity for an associative bilinear form on a JNPA: `B (a ∘ b) c = B a (c ∘ b)`.
-/
theorem IsJacobiNovikovPoisson.bilin_circ_left {circ : A →ₗ[k] A →ₗ[k] A}
    {B : LinearMap.BilinForm k A} (hA : IsJacobiNovikovPoisson circ)
    (hAssoc : ∀ a b c : A, B (a * b) c = B a (b * c)) (a b c : A) :
    B (circ a b) c = B a (circ c b) := by
  rw [hA.eq_mul_one_circ a b, hA.eq_mul_one_circ c b, hAssoc, mul_comm (circ 1 b) c]

/-- Theorem 3.10 (`equivalent`): Four equivalent characterizations of a finite-dimensional
Frobenius Jacobi Novikov-Poisson algebra `(A, ·, ∘)`. -/
theorem frobeniusJNPA_tfae [FiniteDimensional k A] {circ : A →ₗ[k] A →ₗ[k] A}
    (hA : IsJacobiNovikovPoisson circ) :
    List.TFAE [
      IsFrobeniusJNPA circ,
      ∃ B : LinearMap.BilinForm k A, IsQuadraticJNPA circ B,
      ∃ v : Module.Dual k A, IsIntegral circ v ∧ IsNondegenerateIntegral v,
      ∃ (v : Module.Dual k A) (e : A ⊗[k] A), IsJNPFrobeniusPair circ v e
    ] := by
  tfae_have 1 → 2 := by
    intro hF
    rcases ((isFrobeniusJNPA_iff circ).mp hF).2.2 with ⟨f, hfl, _, hfσ⟩
    have hsym : ∀ a b : A, f a b = f b a := fun a b ↦ by
      have ha := LinearMap.congr_fun (hfσ a 1) b
      have hb := LinearMap.congr_fun (hfσ b 1) a
      simp only [adjointAssoc_apply, mul_one, LinearMap.neg_apply, dualRep_apply, neg_neg] at ha hb
      rw [ha, mul_comm, ← hb]
    have hsep : ∀ a : A, (∀ b : A, f a b = 0) → a = 0 := fun a ha ↦
      f.injective (LinearMap.ext fun b ↦ by rw [map_zero, LinearMap.zero_apply]; exact ha b)
    refine ⟨f.toLinearMap, (isQuadraticJNPA_iff circ f.toLinearMap).mpr
      ⟨hA, ⟨hsym⟩, ⟨hsep, fun b hb ↦ hsep b fun a ↦ by rw [hsym]; exact hb a⟩,
        (isJNPAInvariantBilinForm_iff _ _).mpr ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩⟩
    · have h := LinearMap.congr_fun (hfσ b a) c
      simp only [adjointAssoc_apply, LinearMap.neg_apply, dualRep_apply, neg_neg] at h
      change f (a * b) c = f a (b * c); rw [mul_comm a b, h]
    · have h := LinearMap.congr_fun (hfl a b) c
      simp only [adjointLeft_apply, adjointRight_apply, LinearMap.add_apply, dualRep_apply] at h
      change f (circ a b) c = -f b (circ a c + circ c a); rw [h, map_add, neg_add]
  tfae_have 2 → 1 := by
    rintro ⟨B, hQ⟩
    rcases (isQuadraticJNPA_iff circ B).mp hQ with ⟨_, _, hND, hInv⟩
    rcases (isJNPAInvariantBilinForm_iff circ B).mp hInv with ⟨hAssoc, hCirc⟩
    rw [isFrobeniusJNPA_iff]
    refine ⟨hA, inferInstance, B.toDual hND, ⟨fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_⟩⟩
    · ext c
      simp only [adjointLeft_apply, adjointRight_apply, LinearMap.add_apply, dualRep_apply,
        LinearMap.BilinForm.toDual_def]
      rw [hCirc a b c, map_add, neg_add]
    · ext c
      simp only [adjointRight_apply, LinearMap.neg_apply, dualRep_apply, neg_neg,
        LinearMap.BilinForm.toDual_def]
      exact hA.bilin_circ_left hAssoc b a c
    · ext c
      simp only [adjointAssoc_apply, LinearMap.neg_apply, dualRep_apply, neg_neg,
        LinearMap.BilinForm.toDual_def]
      rw [mul_comm a b, hAssoc b a c]
  tfae_have 2 → 3 := by
    rintro ⟨B, hQ⟩
    rcases (isQuadraticJNPA_iff circ B).mp hQ with ⟨_, hSymm, hND, hInv⟩
    set Bsub : invariantSymmBilinFormSubmodule k A circ := ⟨B, hSymm, hInv⟩
    set vsub := (integralEquivInvariantSymmBilinForm k A circ).symm Bsub
    refine ⟨vsub.1, vsub.2, (isNondegenerateIntegral_iff_bilinForm_nondegenerate circ vsub).mpr ?_⟩
    simpa [vsub, Bsub] using hND
  tfae_have 3 → 2 := by
    rintro ⟨v, hv, hnd⟩
    set vsub : integralSubmodule k A circ := ⟨v, hv⟩
    set Bsub := integralEquivInvariantSymmBilinForm k A circ vsub
    refine ⟨Bsub.1, (isQuadraticJNPA_iff circ Bsub.1).mpr ⟨hA, Bsub.2.1, ?_, Bsub.2.2⟩⟩
    exact (isNondegenerateIntegral_iff_bilinForm_nondegenerate circ vsub).mp hnd
  tfae_have 2 → 4 := by
    rintro ⟨B, hQ⟩
    rcases (isQuadraticJNPA_iff circ B).mp hQ with ⟨_, hSymm, hND, hInv⟩
    have hAssoc := ((isJNPAInvariantBilinForm_iff circ B).mp hInv).1
    set Bsub : invariantSymmBilinFormSubmodule k A circ := ⟨B, hSymm, hInv⟩
    set vsub := (integralEquivInvariantSymmBilinForm k A circ).symm Bsub
    let b := Module.finBasis k A
    let d := B.dualBasis hND b
    let e : A ⊗[k] A := ∑ i, b i ⊗ₜ[k] d i
    have hdd : B.dualBasis hND d = b := LinearMap.BilinForm.dualBasis_dualBasis hND hSymm b
    refine ⟨vsub.1, e, (isJNPFrobeniusPair_iff circ vsub.1 e).mpr ⟨vsub.2, fun a ↦ ?_, ?_, ?_⟩⟩
    · have hbd : ∀ x : A, x = ∑ j, B x (d j) • b j := fun x ↦ by
        conv_lhs => rw [← b.sum_repr x]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hr : b.repr x j = B x (d j) := by rw [← hdd, LinearMap.BilinForm.dualBasis_repr_apply]
        rw [hr]
      have hdb : ∀ x : A, x = ∑ i, B x (b i) • d i := fun x ↦ by
        conv_lhs => rw [← d.sum_repr x]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.BilinForm.dualBasis_repr_apply]
      calc (LinearMap.mulLeft k a).rTensor A e
          = ∑ i, (a * b i) ⊗ₜ[k] d i := by simp [e, map_sum]
        _ = ∑ i, (∑ j, B (a * b i) (d j) • b j) ⊗ₜ[k] d i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [← hbd (a * b i)]
        _ = ∑ i, ∑ j, B (a * b i) (d j) • (b j ⊗ₜ[k] d i) := by
            simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul']
        _ = ∑ j, ∑ i, B (d j * a) (b i) • (b j ⊗ₜ[k] d i) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; rw [mul_comm a (b i), hAssoc (b i) a (d j), hSymm.eq, mul_comm a (d j)]
        _ = ∑ j, b j ⊗ₜ[k] (∑ i, B (d j * a) (b i) • d i) := by
            simp only [TensorProduct.tmul_sum, TensorProduct.smul_tmul', TensorProduct.smul_tmul]
        _ = ∑ j, b j ⊗ₜ[k] (d j * a) := Finset.sum_congr rfl fun j _ ↦ by rw [← hdb (d j * a)]
        _ = (LinearMap.mulRight k a).lTensor A e := by simp [e, map_sum]
    · simp only [e, map_sum, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
      conv_rhs => rw [← d.sum_repr 1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [LinearMap.BilinForm.dualBasis_repr_apply, hSymm.eq 1 (b i)]; rfl
    · simp only [e, map_sum, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
      conv_rhs => rw [← b.sum_repr 1]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hr : b.repr 1 i = B 1 (d i) := by rw [← hdd, LinearMap.BilinForm.dualBasis_repr_apply]
      rw [hr, hSymm.eq 1 (d i)]; rfl
  tfae_have 4 → 3 := by
    rintro ⟨v, e, hv, hbal, hlid, _⟩
    refine ⟨v, hv, (isNondegenerateIntegral_iff v).mpr fun a ha ↦ ?_⟩
    let φ : A ⊗[k] A →ₗ[k] A := (TensorProduct.lid k A).toLinearMap.comp (v.rTensor A)
    have hL : φ.comp ((LinearMap.mulLeft k a).rTensor A) = 0 :=
      TensorProduct.ext' fun x y ↦ by
        simp only [φ, LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.mulLeft_apply,
          LinearEquiv.coe_coe, TensorProduct.lid_tmul, ha x, zero_smul, LinearMap.zero_apply]
    have hR : φ.comp ((LinearMap.mulRight k a).lTensor A) = (LinearMap.mulRight k a).comp φ :=
      TensorProduct.ext' fun x y ↦ by
        simp only [φ, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.mulRight_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
          Algebra.smul_mul_assoc]
    have h1 : φ ((LinearMap.mulLeft k a).rTensor A e) = 0 := by
      simpa only [LinearMap.comp_apply, LinearMap.zero_apply] using LinearMap.congr_fun hL e
    have h2 : φ ((LinearMap.mulRight k a).lTensor A e) = φ e * a := by
      simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using LinearMap.congr_fun hR e
    have h3 : φ e = 1 := hlid
    rw [hbal a, h2, h3, one_mul] at h1
    exact h1
  tfae_finish

end FrobeniusEquiv

/-! ### 5. Tensor Construction of Frobenius Jacobi Algebras (Thm. 3.13, Ex. 3.14) -/

section FrobeniusJacobi

variable {k A B : Type*} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

/-- Theorem 3.13 (`FroJacobi`): The tensor product bilinear form
`(a₁ ⊗ a₂, b₁ ⊗ b₂)_J = B₁(a₁, b₁) * B₂(a₂, b₂)` on `A ⊗[k] B`. -/
def tensorBilinForm (B₁ : LinearMap.BilinForm k A) (B₂ : LinearMap.BilinForm k B) :
    LinearMap.BilinForm k (A ⊗[k] B) :=
  LinearMap.BilinForm.tensorDistrib k k (B₁ ⊗ₜ[k] B₂)

/-- Definitional unfolding of `tensorBilinForm`. -/
theorem tensorBilinForm_def (B₁ : LinearMap.BilinForm k A) (B₂ : LinearMap.BilinForm k B) :
    tensorBilinForm B₁ B₂ = LinearMap.BilinForm.tensorDistrib k k (B₁ ⊗ₜ[k] B₂) := by rfl

/-- Evaluation of `tensorBilinForm` on pure tensors. -/
@[simp]
theorem tensorBilinForm_tmul (B₁ : LinearMap.BilinForm k A) (B₂ : LinearMap.BilinForm k B)
    (a₁ b₁ : A) (a₂ b₂ : B) :
    tensorBilinForm B₁ B₂ (a₁ ⊗ₜ[k] a₂) (b₁ ⊗ₜ[k] b₂) = B₁ a₁ b₁ * B₂ a₂ b₂ := by
  rw [tensorBilinForm_def, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul, mul_comm]

/-- Symmetry of the tensor product of symmetric bilinear forms. -/
theorem tensorBilinForm_isSymm {B₁ : LinearMap.BilinForm k A} {B₂ : LinearMap.BilinForm k B}
    (h₁ : B₁.IsSymm) (h₂ : B₂.IsSymm) : (tensorBilinForm B₁ B₂).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr <|
    LinearMap.IsSymm.tmul (LinearMap.BilinForm.isSymm_iff.mp h₁)
      (LinearMap.BilinForm.isSymm_iff.mp h₂)

/-- Right separation of the tensor product of nondegenerate bilinear forms on finite-dimensional
spaces. -/
private theorem tensorBilinForm_separatingRight [FiniteDimensional k A] [FiniteDimensional k B]
    {B₁ : LinearMap.BilinForm k A} {B₂ : LinearMap.BilinForm k B}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) :
    (tensorBilinForm B₁ B₂).SeparatingRight := by
  let b₁ := Module.finBasis k A
  let b₂ := Module.finBasis k B
  let b := b₁.tensorProduct b₂
  let d₁ := B₁.dualBasis h₁ b₁
  let d₂ := B₂.dualBasis h₂ b₂
  intro y hy
  apply b.ext_elem
  rintro ⟨i, j⟩
  have h0 := hy (d₁ i ⊗ₜ[k] d₂ j)
  rw [← b.sum_repr y] at h0
  simp only [b, map_sum, map_smul, Module.Basis.tensorProduct_apply', tensorBilinForm_tmul,
    smul_eq_mul] at h0
  have heval :
      ∀ p : Fin (Module.finrank k A) × Fin (Module.finrank k B),
        b.repr y p * (B₁ (d₁ i) (b₁ p.1) * B₂ (d₂ j) (b₂ p.2)) =
          if p = (i, j) then b.repr y p else 0 := fun p ↦ by
    rw [LinearMap.BilinForm.apply_dualBasis_left h₁ b₁ i p.1,
      LinearMap.BilinForm.apply_dualBasis_left h₂ b₂ j p.2]
    by_cases hpi : p.1 = i <;> by_cases hpj : p.2 = j <;> simp [Prod.ext_iff, hpi, hpj]
  simp only [b] at heval
  simp only [heval, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h0
  rw [h0, map_zero, Finsupp.zero_apply]

/-- Nondegeneracy of the tensor product of nondegenerate bilinear forms on finite-dimensional
spaces. -/
theorem tensorBilinForm_nondegenerate [FiniteDimensional k A] [FiniteDimensional k B]
    {B₁ : LinearMap.BilinForm k A} {B₂ : LinearMap.BilinForm k B}
    (h₁ : B₁.Nondegenerate) (h₂ : B₂.Nondegenerate) :
    (tensorBilinForm B₁ B₂).Nondegenerate := by
  refine ⟨fun x hx ↦ tensorBilinForm_separatingRight h₁.flip h₂.flip x fun y ↦ ?_,
    tensorBilinForm_separatingRight h₁ h₂⟩
  have hflip : ∀ u v : A ⊗[k] B,
      tensorBilinForm B₁.flip B₂.flip u v = tensorBilinForm B₁ B₂ v u := fun u v ↦ by
    induction u using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction v using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp only [tensorBilinForm_tmul]; rfl
      | add v₁ v₂ hv₁ hv₂ => simp only [map_add, LinearMap.add_apply, hv₁, hv₂]
    | add u₁ u₂ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂]
  rw [hflip]
  exact hx y

/-- Helper for verifying an additive trilinear identity on `A ⊗[k] B` via pure tensors. -/
private theorem tensor_trilin_eq_zero {M : Type*} [AddCommGroup M]
    (F : (A ⊗[k] B) → (A ⊗[k] B) → (A ⊗[k] B) → M)
    (h1 : ∀ x₁ x₂ y z, F (x₁ + x₂) y z = F x₁ y z + F x₂ y z)
    (h2 : ∀ x y₁ y₂ z, F x (y₁ + y₂) z = F x y₁ z + F x y₂ z)
    (h3 : ∀ x y z₁ z₂, F x y (z₁ + z₂) = F x y z₁ + F x y z₂)
    (htmul : ∀ a₁ b₁ c₁ a₂ b₂ c₂, F (a₁ ⊗ₜ[k] a₂) (b₁ ⊗ₜ[k] b₂) (c₁ ⊗ₜ[k] c₂) = 0) :
    ∀ x y z, F x y z = 0 := fun x y z ↦ by
  induction x using TensorProduct.inductionOn with
  | tmul a₁ a₂ =>
    induction y using TensorProduct.inductionOn with
    | tmul b₁ b₂ =>
      induction z using TensorProduct.inductionOn with
      | tmul c₁ c₂ => exact htmul a₁ b₁ c₁ a₂ b₂ c₂
      | add z₁ z₂ hz₁ hz₂ => rw [h3, hz₁, hz₂, add_zero]
    | add y₁ y₂ hy₁ hy₂ => rw [h2, hy₁, hy₂, add_zero]
  | add x₁ x₂ hx₁ hx₂ => rw [h1, hx₁, hx₂, add_zero]

/-- Self-contained proof that the tensor bracket of a JNPA and a right JNPA is a Jacobi bracket. -/
private theorem isJacobiBracket_tensorJacobiBracket_aux
    {circ : A →ₗ[k] A →ₗ[k] A} {diamond : B →ₗ[k] B →ₗ[k] B}
    (hA : IsJacobiNovikovPoisson circ) (hB : IsRightJacobiNovikovPoisson diamond) :
    (tensorJacobiBracket circ diamond).IsJacobiBracket := by
  let J := tensorJacobiBracket circ diamond
  have hskew : ∀ x y : A ⊗[k] B, J x y = -J y x := fun x y ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | tmul b₁ b₂ => simp only [J, tensorJacobiBracket_tmul, neg_sub]
      | add y₁ y₂ hy₁ hy₂ => simp only [map_add, LinearMap.add_apply, hy₁, hy₂, neg_add]
    | add x₁ x₂ hx₁ hx₂ => simp only [map_add, LinearMap.add_apply, hx₁, hx₂, neg_add]
  have halt : ∀ x : A ⊗[k] B, J x x = 0 := fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a₁ a₂ => simp [J]
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [map_add, LinearMap.add_apply, hx₁, hx₂, zero_add, add_zero, hskew x₂ x₁]; abel
  have hBiff := (isRightJacobiNovikovPoisson_iff diamond).mp hB
  have hjac : ∀ x y z : A ⊗[k] B, J x (J y z) + J y (J z x) + J z (J x y) = 0 :=
    tensor_trilin_eq_zero (fun x y z ↦ J x (J y z) + J y (J z x) + J z (J x y))
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; abel)
      fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
        simp only [J, tensorJacobiBracket_tmul, map_sub]
        have hP : ∀ u₁ v₁ w₁ u₂ v₂ w₂,
            circ u₁ (circ v₁ w₁) ⊗ₜ[k] diamond u₂ (diamond v₂ w₂) -
              circ v₁ (circ u₁ w₁) ⊗ₜ[k] diamond v₂ (diamond u₂ w₂) =
            circ (circ u₁ v₁) w₁ ⊗ₜ[k] diamond u₂ (diamond v₂ w₂) -
              circ (circ v₁ w₁) u₁ ⊗ₜ[k] diamond u₂ (diamond v₂ w₂) := fun u₁ v₁ w₁ u₂ v₂ w₂ ↦ by
          have h1 : circ u₁ (circ v₁ w₁) - circ v₁ (circ u₁ w₁) =
              circ (circ u₁ v₁) w₁ - circ (circ v₁ u₁) w₁ := by
            linear_combination -(hA.isNovikov.left_symm u₁ v₁ w₁)
          rw [hBiff.1.left_comm v₂ u₂ w₂, ← TensorProduct.sub_tmul, h1,
            hA.isNovikov.right_comm v₁ u₁ w₁, TensorProduct.sub_tmul]
        have hQ : ∀ u₁ v₁ w₁ u₂ v₂ w₂,
            circ (circ u₁ w₁) v₁ ⊗ₜ[k] diamond (diamond u₂ w₂) v₂ -
              circ (circ u₁ v₁) w₁ ⊗ₜ[k] diamond (diamond u₂ v₂) w₂ =
            circ (circ u₁ v₁) w₁ ⊗ₜ[k] diamond w₂ (diamond u₂ v₂) -
              circ (circ u₁ v₁) w₁ ⊗ₜ[k] diamond u₂ (diamond v₂ w₂) := fun u₁ v₁ w₁ u₂ v₂ w₂ ↦ by
          have h1 : diamond (diamond u₂ w₂) v₂ - diamond (diamond u₂ v₂) w₂ =
              diamond u₂ (diamond w₂ v₂) - diamond u₂ (diamond v₂ w₂) := by
            linear_combination -(hBiff.1.right_symm u₂ v₂ w₂)
          rw [hA.isNovikov.right_comm u₁ w₁ v₁, ← TensorProduct.tmul_sub, h1,
            hBiff.1.left_comm u₂ w₂ v₂, TensorProduct.tmul_sub]
        have hp1 := hP a₁ b₁ c₁ a₂ b₂ c₂; have hp2 := hP b₁ c₁ a₁ b₂ c₂ a₂
        have hp3 := hP c₁ a₁ b₁ c₂ a₂ b₂; have hq1 := hQ a₁ b₁ c₁ a₂ b₂ c₂
        have hq2 := hQ b₁ c₁ a₁ b₂ c₂ a₂; have hq3 := hQ c₁ a₁ b₁ c₂ a₂ b₂
        have hsum : (circ a₁ (circ b₁ c₁) ⊗ₜ[k] diamond a₂ (diamond b₂ c₂) -
              circ b₁ (circ a₁ c₁) ⊗ₜ[k] diamond b₂ (diamond a₂ c₂)) +
            (circ b₁ (circ c₁ a₁) ⊗ₜ[k] diamond b₂ (diamond c₂ a₂) -
              circ c₁ (circ b₁ a₁) ⊗ₜ[k] diamond c₂ (diamond b₂ a₂)) +
            (circ c₁ (circ a₁ b₁) ⊗ₜ[k] diamond c₂ (diamond a₂ b₂) -
              circ a₁ (circ c₁ b₁) ⊗ₜ[k] diamond a₂ (diamond c₂ b₂)) +
            (circ (circ a₁ c₁) b₁ ⊗ₜ[k] diamond (diamond a₂ c₂) b₂ -
              circ (circ a₁ b₁) c₁ ⊗ₜ[k] diamond (diamond a₂ b₂) c₂) +
            (circ (circ b₁ a₁) c₁ ⊗ₜ[k] diamond (diamond b₂ a₂) c₂ -
              circ (circ b₁ c₁) a₁ ⊗ₜ[k] diamond (diamond b₂ c₂) a₂) +
            (circ (circ c₁ b₁) a₁ ⊗ₜ[k] diamond (diamond c₂ b₂) a₂ -
              circ (circ c₁ a₁) b₁ ⊗ₜ[k] diamond (diamond c₂ a₂) b₂) = 0 := by
          rw [hp1, hp2, hp3, hq1, hq2, hq3]; abel
        rw [← hsum]; abel
  have hleib : ∀ x y z : A ⊗[k] B, J x (y * z) = y * J x z + z * J x y - y * z * J x 1 := by
    intro x y z
    apply sub_eq_zero.mp
    exact tensor_trilin_eq_zero (fun x y z ↦ J x (y * z) - (y * J x z + z * J x y - y * z * J x 1))
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, mul_add]; abel)
      (fun _ _ _ _ ↦ by simp only [mul_add, add_mul, map_add]; abel)
      (fun _ _ _ _ ↦ by simp only [mul_add, add_mul, map_add]; abel)
      (fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
        simp only [J, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def,
          tensorJacobiBracket_tmul, mul_sub]
        have h1 : circ a₁ (b₁ * c₁) ⊗ₜ[k] diamond a₂ (b₂ * c₂) =
            (b₁ * circ a₁ c₁) ⊗ₜ[k] (b₂ * diamond a₂ c₂) +
            (c₁ * circ a₁ b₁) ⊗ₜ[k] (c₂ * diamond a₂ b₂) -
            (b₁ * c₁ * circ a₁ 1) ⊗ₜ[k] (b₂ * c₂ * diamond a₂ 1) := by
          rw [hA.circ_mul b₁ c₁ a₁, TensorProduct.sub_tmul, TensorProduct.add_tmul,
            mul_comm (circ a₁ b₁) c₁]
          have hr1 : diamond a₂ (b₂ * c₂) = c₂ * diamond a₂ b₂ := by
            rw [mul_comm b₂ c₂]; exact hBiff.2.1 c₂ b₂ a₂
          have hr2 : diamond a₂ (b₂ * c₂) = b₂ * diamond a₂ c₂ := hBiff.2.1 b₂ c₂ a₂
          have hr3 : diamond a₂ (b₂ * c₂) = b₂ * c₂ * diamond a₂ 1 := by
            rw [hB.eq_diamond_one_mul a₂ (b₂ * c₂), mul_comm (diamond a₂ 1)]
          conv_lhs => arg 1; arg 1; rw [hr1]
          conv_lhs => arg 1; arg 2; rw [hr2]
          conv_lhs => arg 2; rw [hr3]
          abel
        have h2 : circ (b₁ * c₁) a₁ ⊗ₜ[k] diamond (b₂ * c₂) a₂ =
            (b₁ * circ c₁ a₁) ⊗ₜ[k] (b₂ * diamond c₂ a₂) +
            (c₁ * circ b₁ a₁) ⊗ₜ[k] (c₂ * diamond b₂ a₂) -
            (b₁ * c₁ * circ 1 a₁) ⊗ₜ[k] (b₂ * c₂ * diamond 1 a₂) := by
          rw [hBiff.2.2 b₂ c₂ a₂, TensorProduct.tmul_sub, TensorProduct.tmul_add,
            mul_comm (diamond b₂ a₂) c₂]
          have hl1 : circ (b₁ * c₁) a₁ = c₁ * circ b₁ a₁ := by
            rw [mul_comm b₁ c₁]; exact hA.mul_circ c₁ b₁ a₁
          have hl2 : circ (b₁ * c₁) a₁ = b₁ * circ c₁ a₁ := hA.mul_circ b₁ c₁ a₁
          have hl3 : circ (b₁ * c₁) a₁ = b₁ * c₁ * circ 1 a₁ := hA.eq_mul_one_circ (b₁ * c₁) a₁
          conv_lhs => arg 1; arg 1; rw [hl1]
          conv_lhs => arg 1; arg 2; rw [hl2]
          conv_lhs => arg 2; rw [hl3]
          abel
        rw [h1, h2]; abel) x y z
  exact (LinearMap.isJacobiBracket_iff_leibniz J).mpr ⟨halt, hjac, hleib⟩

/-- Theorem 3.13 (`biliJac`): The tensor product of a finite-dimensional quadratic JNPA
`(A, ·, ∘, B₁)` and a finite-dimensional quadratic right JNPA `(B, ·, ⋄, B₂)` is a Frobenius
Jacobi algebra with bracket `tensorJacobiBracket circ diamond` and form `tensorBilinForm B₁ B₂`. -/
theorem isFrobeniusJacobiAlgebra_tensor [FiniteDimensional k A] [FiniteDimensional k B]
    {circ : A →ₗ[k] A →ₗ[k] A} {diamond : B →ₗ[k] B →ₗ[k] B}
    {B₁ : LinearMap.BilinForm k A} {B₂ : LinearMap.BilinForm k B}
    (h₁ : IsQuadraticJNPA circ B₁) (h₂ : IsQuadraticRightJNPA diamond B₂) :
    IsFrobeniusJacobiAlgebra (tensorJacobiBracket circ diamond) (tensorBilinForm B₁ B₂) := by
  have hQ₁ := (isQuadraticJNPA_iff circ B₁).mp h₁
  have hQ₂ := (isQuadraticJNPA_iff diamond.flip B₂).mp ((isQuadraticRightJNPA_iff diamond B₂).mp h₂)
  have hInv₁ := (isJNPAInvariantBilinForm_iff circ B₁).mp hQ₁.2.2.2
  have hInv₂ := (isJNPAInvariantBilinForm_iff diamond.flip B₂).mp hQ₂.2.2.2
  have hB : IsRightJacobiNovikovPoisson diamond :=
    (isRightJacobiNovikovPoisson_def diamond).symm ▸ hQ₂.1
  rw [isFrobeniusJacobiAlgebra_iff]
  refine ⟨inferInstance, isJacobiBracket_tensorJacobiBracket_aux hQ₁.1 hB,
    tensorBilinForm_isSymm hQ₁.2.1 hQ₂.2.1, tensorBilinForm_nondegenerate hQ₁.2.2.1 hQ₂.2.2.1,
    fun x y z ↦ sub_eq_zero.mp ?_, fun x y z ↦ sub_eq_zero.mp ?_⟩
  · exact tensor_trilin_eq_zero
      (fun x y z ↦ tensorBilinForm B₁ B₂ (x * y) z - tensorBilinForm B₁ B₂ x (y * z))
      (fun _ _ _ _ ↦ by simp only [add_mul, map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ _ ↦ by simp only [mul_add, add_mul, map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ _ ↦ by simp only [map_add, mul_add]; ring)
      (fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorBilinForm_tmul,
          hInv₁.1 a₁ b₁ c₁, hInv₂.1 a₂ b₂ c₂, sub_self]) x y z
  · exact tensor_trilin_eq_zero
      (fun x y z ↦ tensorBilinForm B₁ B₂ (tensorJacobiBracket circ diamond x y) z -
        tensorBilinForm B₁ B₂ x (tensorJacobiBracket circ diamond y z))
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ _ ↦ by simp only [map_add, LinearMap.add_apply]; ring)
      (fun _ _ _ _ ↦ by simp only [map_add]; ring)
      (fun a₁ b₁ c₁ a₂ b₂ c₂ ↦ by
        simp only [tensorJacobiBracket_tmul, map_sub, LinearMap.sub_apply, tensorBilinForm_tmul]
        have hA1 : B₁ (circ a₁ b₁) c₁ = B₁ a₁ (circ c₁ b₁) :=
          hQ₁.1.bilin_circ_left hInv₁.1 a₁ b₁ c₁
        have hA2 : B₁ (circ b₁ a₁) c₁ = -B₁ a₁ (circ b₁ c₁) - B₁ a₁ (circ c₁ b₁) := by
          rw [hInv₁.2 b₁ a₁ c₁, map_add]; ring
        have hB1 : B₂ (diamond b₂ a₂) c₂ = B₂ a₂ (diamond b₂ c₂) :=
          hQ₂.1.bilin_circ_left hInv₂.1 a₂ b₂ c₂
        have hB2 : B₂ (diamond a₂ b₂) c₂ = -B₂ a₂ (diamond c₂ b₂) - B₂ a₂ (diamond b₂ c₂) := by
          have h := hInv₂.2 b₂ a₂ c₂
          simp only [LinearMap.flip_apply, map_add] at h
          linear_combination h
        rw [hA1, hA2, hB1, hB2]; ring) x y z

end FrobeniusJacobi

/-! #### Example 3.14 -/

/-- The 2-dimensional complex commutative algebra `ℂ[x]/(x^2)` of Example 3.14, with basis
`e₁ = (1, 0)` and `e₂ = (0, 1)`. -/
@[ext]
structure Ex314Alg where
  /-- Coordinate along `e₁ = 1`. -/
  c1 : ℂ
  /-- Coordinate along `e₂` (`e₂² = 0`). -/
  c2 : ℂ

/-- Basis vector `e₁ = 1` of `Ex314Alg`. -/
def ex314E1 : Ex314Alg := ⟨1, 0⟩

/-- Basis vector `e₂` of `Ex314Alg`. -/
def ex314E2 : Ex314Alg := ⟨0, 1⟩

instance instAddCommGroupEx314Alg : AddCommGroup Ex314Alg where
  zero := ⟨0, 0⟩
  add x y := ⟨x.c1 + y.c1, x.c2 + y.c2⟩
  neg x := ⟨-x.c1, -x.c2⟩
  sub x y := ⟨x.c1 - y.c1, x.c2 - y.c2⟩
  nsmul n x := ⟨n • x.c1, n • x.c2⟩
  zsmul n x := ⟨n • x.c1, n • x.c2⟩
  add_assoc a b c := by ext <;> exact add_assoc _ _ _
  zero_add a := by ext <;> exact zero_add _
  add_zero a := by ext <;> exact add_zero _
  nsmul_zero a := by ext <;> exact zero_nsmul _
  nsmul_succ n a := by ext <;> exact succ_nsmul _ _
  zsmul_zero' a := by ext <;> exact zero_zsmul _
  zsmul_succ' n a := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n a := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel a := by ext <;> exact neg_add_cancel _
  add_comm a b := by ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by ext <;> exact sub_eq_add_neg _ _

@[simp] private theorem ex314_zero_c1 : (0 : Ex314Alg).c1 = 0 := rfl
@[simp] private theorem ex314_zero_c2 : (0 : Ex314Alg).c2 = 0 := rfl
@[simp] private theorem ex314_add_c1 (x y : Ex314Alg) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] private theorem ex314_add_c2 (x y : Ex314Alg) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] private theorem ex314_sub_c1 (x y : Ex314Alg) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] private theorem ex314_sub_c2 (x y : Ex314Alg) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] private theorem ex314_neg_c1 (x : Ex314Alg) : (-x).c1 = -x.c1 := rfl
@[simp] private theorem ex314_neg_c2 (x : Ex314Alg) : (-x).c2 = -x.c2 := rfl

/-- Associative multiplication on `Ex314Alg` (`e₁ = 1`, `e₂² = 0`). -/
def Ex314Alg.mul (x y : Ex314Alg) : Ex314Alg :=
  ⟨x.c1 * y.c1, x.c1 * y.c2 + x.c2 * y.c1⟩

instance instCommRingEx314Alg : CommRing Ex314Alg where
  one := ⟨1, 0⟩
  mul := Ex314Alg.mul
  left_distrib a b c := show Ex314Alg.mul a (b + c) = Ex314Alg.mul a b + Ex314Alg.mul a c by
    ext <;> simp [Ex314Alg.mul] <;> ring
  right_distrib a b c := show Ex314Alg.mul (a + b) c = Ex314Alg.mul a c + Ex314Alg.mul b c by
    ext <;> simp [Ex314Alg.mul] <;> ring
  zero_mul a := show Ex314Alg.mul 0 a = 0 by ext <;> simp [Ex314Alg.mul]
  mul_zero a := show Ex314Alg.mul a 0 = 0 by ext <;> simp [Ex314Alg.mul]
  mul_assoc a b c := show Ex314Alg.mul (Ex314Alg.mul a b) c = Ex314Alg.mul a (Ex314Alg.mul b c) by
    ext <;> simp [Ex314Alg.mul] <;> ring
  one_mul a := show Ex314Alg.mul ⟨1, 0⟩ a = a by ext <;> simp [Ex314Alg.mul]
  mul_one a := show Ex314Alg.mul a ⟨1, 0⟩ = a by ext <;> simp [Ex314Alg.mul]
  mul_comm a b := show Ex314Alg.mul a b = Ex314Alg.mul b a by ext <;> simp [Ex314Alg.mul] <;> ring

@[simp] private theorem ex314_one_c1 : (1 : Ex314Alg).c1 = 1 := rfl
@[simp] private theorem ex314_one_c2 : (1 : Ex314Alg).c2 = 0 := rfl
@[simp] private theorem ex314_mul_c1 (x y : Ex314Alg) : (x * y).c1 = x.c1 * y.c1 := rfl
@[simp] private theorem ex314_mul_c2 (x y : Ex314Alg) :
    (x * y).c2 = x.c1 * y.c2 + x.c2 * y.c1 := rfl

instance instModuleEx314Alg : Module ℂ Ex314Alg where
  smul r x := ⟨r * x.c1, r * x.c2⟩
  one_smul x := by ext <;> exact one_mul _
  mul_smul r s x := by ext <;> exact mul_assoc _ _ _
  smul_zero r := by ext <;> exact mul_zero _
  smul_add r x y := by ext <;> exact mul_add _ _ _
  add_smul r s x := by ext <;> exact add_mul _ _ _
  zero_smul x := by ext <;> exact zero_mul _

@[simp] private theorem ex314_smul_c1 (r : ℂ) (x : Ex314Alg) : (r • x).c1 = r * x.c1 := rfl
@[simp] private theorem ex314_smul_c2 (r : ℂ) (x : Ex314Alg) : (r • x).c2 = r * x.c2 := rfl

instance instAlgebraEx314Alg : Algebra ℂ Ex314Alg :=
  Algebra.ofModule (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Linear equivalence `Ex314Alg ≃ₗ[ℂ] (Fin 2 → ℂ)` establishing `FiniteDimensional ℂ Ex314Alg`. -/
def ex314EquivFin2 : Ex314Alg ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun x i := if i = 0 then x.c1 else x.c2
  invFun f := ⟨f 0, f 1⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv x := by ext <;> rfl
  right_inv f := by ext i; fin_cases i <;> rfl

instance instFiniteDimensionalEx314Alg : FiniteDimensional ℂ Ex314Alg :=
  Module.Finite.equiv ex314EquivFin2.symm

/-- The Novikov product `∘` of Example 3.14 (`e₁ ∘ e₁ = e₁`, `e₁ ∘ e₂ = -2 e₂`, `e₂ ∘ e₁ = e₂`). -/
def ex314Circ : Ex314Alg →ₗ[ℂ] Ex314Alg →ₗ[ℂ] Ex314Alg :=
  LinearMap.mk₂ ℂ (fun x y ↦ ⟨x.c1 * y.c1, x.c2 * y.c1 - 2 * x.c1 * y.c2⟩)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)
    (fun _ _ _ ↦ by ext <;> simp <;> ring) (fun _ _ _ ↦ by ext <;> simp <;> ring)

/-- Pointwise evaluation of `ex314Circ`. -/
@[simp]
theorem ex314Circ_apply (x y : Ex314Alg) :
    ex314Circ x y = ⟨x.c1 * y.c1, x.c2 * y.c1 - 2 * x.c1 * y.c2⟩ := by rfl

/-- The right Novikov product `⋄` of Example 3.14 (`a ⋄ b = b ∘ a`). -/
def ex314Diamond : Ex314Alg →ₗ[ℂ] Ex314Alg →ₗ[ℂ] Ex314Alg :=
  ex314Circ.flip

/-- Pointwise evaluation of `ex314Diamond`. -/
@[simp]
theorem ex314Diamond_apply (x y : Ex314Alg) :
    ex314Diamond x y = ⟨y.c1 * x.c1, y.c2 * x.c1 - 2 * y.c1 * x.c2⟩ := by rfl

/-- The symmetric bilinear form `B` of Example 3.14 (`B(e₁, e₂) = B(e₂, e₁) = 1`). -/
def ex314Bilin : LinearMap.BilinForm ℂ Ex314Alg :=
  LinearMap.mk₂ ℂ (fun x y ↦ x.c1 * y.c2 + x.c2 * y.c1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp; ring)

/-- Pointwise evaluation of `ex314Bilin`. -/
@[simp]
theorem ex314Bilin_apply (x y : Ex314Alg) :
    ex314Bilin x y = x.c1 * y.c2 + x.c2 * y.c1 := by rfl

/-- Example 3.14: `(Ex314Alg, ·, ex314Circ, ex314Bilin)` is a quadratic JNPA. -/
theorem isQuadraticJNPA_ex314Circ : IsQuadraticJNPA ex314Circ ex314Bilin := by
  rw [isQuadraticJNPA_iff, isJacobiNovikovPoisson_iff, isNovikov_iff,
    isJNPAInvariantBilinForm_iff]
  have hsymm : ex314Bilin.IsSymm := ⟨fun x y ↦ by simp only [ex314Bilin_apply]; ring⟩
  have hsepL : ∀ x : Ex314Alg, (∀ y : Ex314Alg, ex314Bilin x y = 0) → x = 0 := fun x hx ↦ by
    have h2 := hx ex314E2; have h1 := hx ex314E1
    simp only [ex314Bilin_apply, ex314E1, ex314E2, mul_zero, mul_one, zero_add, add_zero] at h1 h2
    ext <;> simp [h1, h2]
  refine ⟨⟨⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩, fun a b c ↦ ?_, fun a b c ↦ ?_⟩,
    hsymm, ⟨hsepL, fun y hy ↦ hsepL y fun x ↦ by rw [hsymm.eq]; exact hy x⟩,
    ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩⟩
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · ext <;> simp <;> ring
  · simp only [ex314Bilin_apply, ex314_mul_c1, ex314_mul_c2]; ring
  · simp only [ex314Bilin_apply, ex314Circ_apply, ex314_add_c1, ex314_add_c2]; ring

/-- Example 3.14: `(Ex314Alg, ·, ex314Diamond, ex314Bilin)` is a quadratic right JNPA. -/
theorem isQuadraticRightJNPA_ex314Diamond : IsQuadraticRightJNPA ex314Diamond ex314Bilin := by
  rw [isQuadraticRightJNPA_iff]
  exact isQuadraticJNPA_ex314Circ

/-- Example 3.14: Applying Theorem 3.13 produces a 4-dimensional Frobenius Jacobi algebra on
`Ex314Alg ⊗[ℂ] Ex314Alg`. -/
theorem isFrobeniusJacobiAlgebra_ex314 :
    IsFrobeniusJacobiAlgebra (tensorJacobiBracket ex314Circ ex314Diamond)
      (tensorBilinForm ex314Bilin ex314Bilin) :=
  isFrobeniusJacobiAlgebra_tensor isQuadraticJNPA_ex314Circ isQuadraticRightJNPA_ex314Diamond

/-- Example 3.14 (lines 1621–1634): All multiplication, Jacobi bracket, and bilinear form
formulas on basis tensors `eᵢ ⊗ₜ[ℂ] eⱼ`. -/
theorem ex314_tensor_formulas :
    let J := tensorJacobiBracket ex314Circ ex314Diamond
    let B := tensorBilinForm ex314Bilin ex314Bilin
    let t11 : Ex314Alg ⊗[ℂ] Ex314Alg := ex314E1 ⊗ₜ[ℂ] ex314E1
    let t12 : Ex314Alg ⊗[ℂ] Ex314Alg := ex314E1 ⊗ₜ[ℂ] ex314E2
    let t21 : Ex314Alg ⊗[ℂ] Ex314Alg := ex314E2 ⊗ₜ[ℂ] ex314E1
    let t22 : Ex314Alg ⊗[ℂ] Ex314Alg := ex314E2 ⊗ₜ[ℂ] ex314E2
    (t11 * t11 = t11 ∧ t11 * t12 = t12 ∧ t12 * t11 = t12 ∧
      t11 * t21 = t21 ∧ t21 * t11 = t21 ∧ t11 * t22 = t22 ∧ t22 * t11 = t22 ∧
      t12 * t21 = t22 ∧ t21 * t12 = t22 ∧ t12 * t12 = 0 ∧ t21 * t21 = 0 ∧
      t12 * t22 = 0 ∧ t21 * t22 = 0 ∧ t22 * t22 = 0) ∧
    (J t11 t12 = (3 : ℂ) • t12 ∧ J t12 t11 = -(3 : ℂ) • t12 ∧
      J t11 t21 = -(3 : ℂ) • t21 ∧ J t21 t11 = (3 : ℂ) • t21 ∧
      J t12 t21 = (3 : ℂ) • t22 ∧ J t21 t12 = -(3 : ℂ) • t22 ∧
      J t11 t22 = 0 ∧ J t12 t22 = 0 ∧ J t21 t22 = 0) ∧
    (B t11 t22 = 1 ∧ B t22 t11 = 1 ∧ B t12 t21 = 1 ∧ B t21 t12 = 1 ∧
      B t11 t11 = 0 ∧ B t11 t12 = 0 ∧ B t11 t21 = 0 ∧ B t12 t11 = 0 ∧
      B t12 t12 = 0 ∧ B t12 t22 = 0 ∧ B t21 t11 = 0 ∧ B t21 t21 = 0 ∧
      B t21 t22 = 0 ∧ B t22 t12 = 0 ∧ B t22 t21 = 0 ∧ B t22 t22 = 0) := by
  have hmul : ex314E1 * ex314E1 = ex314E1 ∧ ex314E1 * ex314E2 = ex314E2 ∧
      ex314E2 * ex314E1 = ex314E2 ∧ ex314E2 * ex314E2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [ex314E1, ex314E2])
  have hcirc : ex314Circ ex314E1 ex314E1 = ex314E1 ∧
      ex314Circ ex314E1 ex314E2 = (-2 : ℂ) • ex314E2 ∧
      ex314Circ ex314E2 ex314E1 = ex314E2 ∧ ex314Circ ex314E2 ex314E2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [ex314E1, ex314E2])
  have hdiam : ex314Diamond ex314E1 ex314E1 = ex314E1 ∧
      ex314Diamond ex314E1 ex314E2 = ex314E2 ∧
      ex314Diamond ex314E2 ex314E1 = (-2 : ℂ) • ex314E2 ∧ ex314Diamond ex314E2 ex314E2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (ext <;> simp [ex314E1, ex314E2])
  have hbil : ex314Bilin ex314E1 ex314E2 = 1 ∧ ex314Bilin ex314E2 ex314E1 = 1 ∧
      ex314Bilin ex314E1 ex314E1 = 0 ∧ ex314Bilin ex314E2 ex314E2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ex314E1, ex314E2]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [Algebra.TensorProduct.tmul_mul_tmul, tensorJacobiBracket_tmul,
      tensorBilinForm_tmul, hmul, hcirc, hdiam, hbil, TensorProduct.zero_tmul,
      TensorProduct.tmul_zero, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
      smul_smul, smul_zero, mul_zero, mul_one, sub_self]
  all_goals module

end Papers.arxiv_2602_12516
