module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yining Sun, Zeyu Hao, Ziyi Zhang, Liangyun
   Chen, "$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations",
   arXiv:2606.04041 (v1), https://arxiv.org/abs/2606.04041. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2606.04041/README.md.
-/

public import Papers.arxiv_2606_04041.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Factorizable Solutions and Generalized Quadratic Rota--Baxter Pre-Lie Algebras

This file formalizes Section 3.4 of Y. Sun, Z. Hao, Z. Zhang, and L. Chen,
*$A$-Generalized Hessian pre-Lie algebras and $A$-Generalized Yang--Baxter Equations*
(`arXiv:2606.04041v1`).

We prove under standard Lean axioms:
1. The `r_-` characterizations of factorizable solutions of the classical and `u`-generalized
   Yang--Baxter equations (Lemmas 3.18 and 3.24).
2. The one-to-one correspondence between (generalized) quadratic Rota--Baxter pre-Lie algebras
   of nonzero weight and factorizable solutions of the (generalized) Yang--Baxter equation
   (Theorems 3.22, 3.23, 3.27, and 3.28).
3. The equivalence between `u`-generalized quadratic Rota--Baxter pre-Lie algebras and
   `u`-generalized Rota--Baxter symplectic Lie algebras (Proposition 3.30), together with the
   rigidity theorem that any `u`-generalized Rota--Baxter symplectic Lie algebra of nonzero weight
   with `u ≠ 0` is two-dimensional and abelian (Theorem 3.31), plus a two-dimensional witness.
-/

public section

namespace Papers.arxiv_2606_04041

open TensorProduct LinearMap

/-! ### 1. Factorizable `r_-` Criterion (Lemmas 3.18 and 3.24) -/

section FactorizableCriterion

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- Expansion of `dualMul` in terms of `rMinus` and `rPlus`. -/
theorem dualMul_eq_apply_rMinus_add_rPlus (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A)
    (a b : Module.Dual F A) (z : A) :
    dualMul mul r a b z = a (mul z (rMinus r b)) + b (commBracket mul z (rPlus r a)) := by
  rw [dualMul_apply]
  induction r using TensorProduct.inductionOn with
  | tmul x y => simp [alphaMap_tmul, mul_comm]
  | add r₁ r₂ h₁ h₂ =>
    rw [alphaMap_add_r, map_add, h₁, h₂, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply, map_add, map_add, map_add, map_add]
    ring

/-- Pairing `a ⊗ b` against `α_{r - σ(r)}(z)` expressed in terms of `rDiff r`. -/
theorem pair2_alphaMap_sub_comm (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A)
    (a b : Module.Dual F A) (z : A) :
    pair2 a b (alphaMap mul (r - TensorProduct.comm F A A r) z) =
      -a (mul z (rDiff r b)) + b (commBracket mul z (rDiff r a)) := by
  have h := dualMul_eq_apply_rMinus_add_rPlus mul (r - TensorProduct.comm F A A r) a b z
  rw [dualMul_apply] at h
  rw [h, map_sub, map_sub, rMinus_comm, rPlus_comm, LinearMap.sub_apply, LinearMap.sub_apply]
  have h1 : rMinus r b - rPlus r b = -rDiff r b := by rw [rDiff_apply]; abel
  rw [h1, map_neg, map_neg, ← rDiff_apply]

private theorem apply_contract13_preLieCYBEBilin (mul : A →ₗ[F] A →ₗ[F] A) (r₁ r₂ : A ⊗[F] A)
    (ξ ζ η : Module.Dual F A) :
    ζ (contract13 ξ η (preLieCYBEBilin mul r₁ r₂)) =
      ξ (mul (rMinus r₁ η) (rMinus r₂ ζ)) - ζ (mul (rMinus r₁ η) (rMinus r₂ ξ)) +
        ζ (commBracket mul (rMinus r₁ η) (rPlus r₂ ξ)) -
        ξ (commBracket mul (rMinus r₁ η) (rPlus r₂ ζ)) -
        η (commBracket mul (rPlus r₁ ξ) (rPlus r₂ ζ)) := by
  induction r₁ using TensorProduct.inductionOn with
  | tmul x₁ y₁ =>
    induction r₂ using TensorProduct.inductionOn with
    | tmul x₂ y₂ =>
      simp only [preLieCYBEBilin_tmul, map_sub, map_add, contract13_tmul, map_smul,
        rMinus_tmul_apply, rPlus_tmul_apply, smul_eq_mul, LinearMap.smul_apply]
      ring
    | add s₁ s₂ hs₁ hs₂ => simp only [map_add, hs₁, hs₂, LinearMap.add_apply]; ring
  | add t₁ t₂ ht₁ ht₂ => simp only [map_add, LinearMap.add_apply, ht₁, ht₂]; ring

/-- Pairing identity for the `(1, 3)`-contraction of `preLieCYBE mul r`. -/
theorem apply_contract13_preLieCYBE (mul : A →ₗ[F] A →ₗ[F] A) (r : A ⊗[F] A)
    (ξ ζ η : Module.Dual F A) :
    ζ (contract13 ξ η (preLieCYBE mul r)) =
      ζ (rMinus r (dualMul mul r ξ η) - mul (rMinus r ξ) (rMinus r η)) +
        pair2 ξ ζ (alphaMap mul (r - TensorProduct.comm F A A r) (rMinus r η)) := by
  rw [preLieCYBE_def, apply_contract13_preLieCYBEBilin, map_sub,
    ← pair2_eq_apply_rMinus, pair2_eq_apply_rPlus, dualMul_eq_apply_rMinus_add_rPlus,
    pair2_alphaMap_sub_comm]
  have h1 : commBracket mul (rPlus r ζ) (rPlus r ξ) =
      -commBracket mul (rPlus r ξ) (rPlus r ζ) := by simp [commBracket_apply]
  have h2 : commBracket mul (rMinus r η) (rDiff r ξ) =
      commBracket mul (rMinus r η) (rPlus r ξ) -
        (mul (rMinus r η) (rMinus r ξ) - mul (rMinus r ξ) (rMinus r η)) := by
    rw [rDiff_apply, map_sub]; congr 1
  have h3 : mul (rMinus r η) (rDiff r ζ) =
      mul (rMinus r η) (rPlus r ζ) - mul (rMinus r η) (rMinus r ζ) := by
    rw [rDiff_apply, map_sub]
  have h4 : commBracket mul (rMinus r η) (rPlus r ζ) =
      mul (rMinus r η) (rPlus r ζ) - mul (rPlus r ζ) (rMinus r η) :=
    commBracket_apply mul _ _
  rw [h1, h2, h3, h4, map_neg, map_sub, map_sub, map_sub, map_sub]
  ring

/-- Contraction of `uTerm u r` along the first and third tensor factors. -/
theorem contract13_uTerm_eq (u : A) (r : A ⊗[F] A) (ξ η : Module.Dual F A) :
    contract13 ξ η (uTerm u r) = ξ u • rMinus r η - pair2 ξ η r • u := by
  induction r using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [uTerm_tmul, map_sub, contract13_tmul, rMinus_tmul_apply, pair2_tmul, smul_smul]
  | add r₁ r₂ h₁ h₂ =>
    simp only [map_add, h₁, h₂, LinearMap.add_apply, smul_add, add_smul]; abel

/-- Bijectivity of `rDiff r` extracted from a factorizable generalized CYBE solution. -/
theorem IsFactorizableGenCYBESolution.bijective_rDiff {mul : A →ₗ[F] A →ₗ[F] A} {u : A}
    {r : A ⊗[F] A} (hr : IsFactorizableGenCYBESolution mul u r) :
    Function.Bijective (rDiff r) :=
  (isFactorizableGenCYBESolution_iff.mp hr).2.2

/-- Bijectivity of `rDiff r` extracted from a factorizable CYBE solution. -/
theorem IsFactorizableCYBESolution.bijective_rDiff {mul : A →ₗ[F] A →ₗ[F] A} {r : A ⊗[F] A}
    (hr : IsFactorizableCYBESolution mul r) :
    Function.Bijective (rDiff r) :=
  (isFactorizableCYBESolution_iff.mp hr).2.2

end FactorizableCriterion

private theorem eq_of_forall_dual_apply (F : Type*) {A : Type*} [Field F] [AddCommGroup A]
    [Module F A] [Module.Finite F A] {x y : A}
    (h : ∀ ζ : Module.Dual F A, ζ x = ζ y) : x = y := by
  let b := Module.finBasis F A
  rw [← b.sum_repr x, ← b.sum_repr y]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := h (b.dualBasis i)
  simp only [Module.Basis.dualBasis_apply] at hi
  rw [hi]

section FieldFactorizableCriterion

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

/-- Under `(L, ad)`-invariance of `r - σ(r)`, the `(1, 3)`-contraction of `[[r, r]]` equals
`r_-(ξ ∘ η) - r_-(ξ) · r_-(η)`. -/
theorem contract13_preLieCYBE_eq (mul : A →ₗ[F] A →ₗ[F] A) {r : A ⊗[F] A}
    (hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r)) (ξ η : Module.Dual F A) :
    contract13 ξ η (preLieCYBE mul r) =
      rMinus r (dualMul mul r ξ η) - mul (rMinus r ξ) (rMinus r η) := by
  refine eq_of_forall_dual_apply F fun ζ => ?_
  rw [apply_contract13_preLieCYBE, (isLAdInvariant_iff.mp hinv) (rMinus r η), map_zero, add_zero]

/-- Under `(L, ad)`-invariance of `r - σ(r)`, the `(1, 3)`-contraction of `[[r, r]]_u` equals
`r_-(ξ ∘_u η) - r_-(ξ) · r_-(η) - ⟨ξ ⊗ η, r⟩ u`. -/
theorem contract13_genCYBE_eq (mul : A →ₗ[F] A →ₗ[F] A) (u : A) {r : A ⊗[F] A}
    (hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r)) (ξ η : Module.Dual F A) :
    contract13 ξ η (genCYBE mul u r) =
      rMinus r (dualMulGen mul u r ξ η) - mul (rMinus r ξ) (rMinus r η) - pair2 ξ η r • u := by
  rw [genCYBE_def, map_add, contract13_preLieCYBE_eq mul hinv, contract13_uTerm_eq]
  have hdual : dualMulGen mul u r ξ η = dualMul mul r ξ η + ξ u • η := by ext x; simp
  rw [hdual, map_add, map_smul]; abel

-- Lemma 3.24 (`lem:u-factorizable-r-minus`)
/-- Characterization of factorizable solutions of the `u`-generalized Yang--Baxter equation via
`r_-`. -/
theorem isFactorizableGenCYBESolution_iff_rMinus (mul : A →ₗ[F] A →ₗ[F] A) (u : A)
    {r : A ⊗[F] A} (hbij : Function.Bijective (rDiff r))
    (hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r)) :
    IsFactorizableGenCYBESolution mul u r ↔
      ∀ ξ η : Module.Dual F A,
        rMinus r (dualMulGen mul u r ξ η) =
          mul (rMinus r ξ) (rMinus r η) + pair2 ξ η r • u := by
  rw [isFactorizableGenCYBESolution_iff]
  refine ⟨fun h ξ η => ?_, fun h => ⟨?_, hinv, hbij⟩⟩
  · have hc : contract13 ξ η (genCYBE mul u r) = 0 := by rw [h.1, map_zero]
    rw [contract13_genCYBE_eq mul u hinv] at hc
    exact eq_of_sub_eq_zero (by rw [← hc]; abel)
  · refine tensor3_eq_zero_of_contract13_eq_zero fun ξ η => ?_
    rw [contract13_genCYBE_eq mul u hinv, h ξ η]; abel

-- Lemma 3.18 (`lem:factorizable-r-minus`)
/-- Characterization of factorizable solutions of the classical Yang--Baxter equation via `r_-`. -/
theorem isFactorizableCYBESolution_iff_rMinus (mul : A →ₗ[F] A →ₗ[F] A) {r : A ⊗[F] A}
    (hbij : Function.Bijective (rDiff r))
    (hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r)) :
    IsFactorizableCYBESolution mul r ↔
      ∀ ξ η : Module.Dual F A,
        rMinus r (dualMul mul r ξ η) = mul (rMinus r ξ) (rMinus r η) := by
  simpa using isFactorizableGenCYBESolution_iff_rMinus mul (0 : A) hbij hinv

end FieldFactorizableCriterion

/-! ### 2. (Generalized) Quadratic Rota--Baxter Pre-Lie Algebras -/

section RotaBaxterDefs

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

/-- A linear operator `R : A →ₗ[F] A` is a *Rota--Baxter operator of weight `lam`* on `(A, mul)`
if `R(x) · R(y) = R(R(x) · y + x · R(y) + lam • (x · y))` for all `x, y ∈ A`. -/
def IsRotaBaxterOp (mul : A →ₗ[F] A →ₗ[F] A) (lam : F) (R : Module.End F A) : Prop :=
  ∀ x y : A, mul (R x) (R y) = R (mul (R x) y + mul x (R y) + lam • mul x y)

@[simp]
theorem isRotaBaxterOp_iff {mul : A →ₗ[F] A →ₗ[F] A} {lam : F} {R : Module.End F A} :
    IsRotaBaxterOp mul lam R ↔
      ∀ x y : A, mul (R x) (R y) = R (mul (R x) y + mul x (R y) + lam • mul x y) := by
  exact Iff.rfl

/-- Compatibility of a bilinear form `S` and an operator `R` of weight `lam`:
`S(x, R(y)) + S(R(x), y) + lam * S(x, y) = 0`. -/
def IsBilinCompatible (S : LinearMap.BilinForm F A) (lam : F) (R : Module.End F A) : Prop :=
  ∀ x y : A, S x (R y) + S (R x) y + lam * S x y = 0

@[simp]
theorem isBilinCompatible_iff {S : LinearMap.BilinForm F A} {lam : F} {R : Module.End F A} :
    IsBilinCompatible S lam R ↔
      ∀ x y : A, S x (R y) + S (R x) y + lam * S x y = 0 := by exact Iff.rfl

/-- A *quadratic Rota--Baxter pre-Lie algebra of weight `lam`* consists of a quadratic pre-Lie
algebra `(A, mul, S)` and a compatible Rota--Baxter operator `R` of weight `lam`. -/
def IsQuadraticRotaBaxterPreLie (mul : A →ₗ[F] A →ₗ[F] A) (lam : F)
    (R : Module.End F A) (S : LinearMap.BilinForm F A) : Prop :=
  IsQuadraticPreLie mul S ∧ IsRotaBaxterOp mul lam R ∧ IsBilinCompatible S lam R

@[simp]
theorem isQuadraticRotaBaxterPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A} :
    IsQuadraticRotaBaxterPreLie mul lam R S ↔
      IsQuadraticPreLie mul S ∧ IsRotaBaxterOp mul lam R ∧ IsBilinCompatible S lam R := by
  exact Iff.rfl

theorem IsQuadraticRotaBaxterPreLie.nondegenerate {mul : A →ₗ[F] A →ₗ[F] A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A}
    (h : IsQuadraticRotaBaxterPreLie mul lam R S) : S.Nondegenerate :=
  (isQuadraticPreLie_iff.mp (isQuadraticRotaBaxterPreLie_iff.mp h).1).2.2.1

/-- A linear operator `R : A →ₗ[F] A` is a *`u`-generalized Rota--Baxter operator of weight `lam`*
with respect to `(mul, S)` if
`R(x) · R(y) = R(R(x)·y + x·R(y) + lam•(x·y) + (lam*S(x,u))•y) - (lam*S(x,R(y)))•u`. -/
def IsGenRotaBaxterOp (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (lam : F)
    (S : LinearMap.BilinForm F A) (R : Module.End F A) : Prop :=
  ∀ x y : A,
    mul (R x) (R y) =
      R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) -
        (lam * S x (R y)) • u

@[simp]
theorem isGenRotaBaxterOp_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {S : LinearMap.BilinForm F A} {R : Module.End F A} :
    IsGenRotaBaxterOp mul u lam S R ↔
      ∀ x y : A,
        mul (R x) (R y) =
          R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) -
            (lam * S x (R y)) • u := by exact Iff.rfl

theorem isGenRotaBaxterOp_zero (mul : A →ₗ[F] A →ₗ[F] A) (lam : F)
    (S : LinearMap.BilinForm F A) (R : Module.End F A) :
    IsGenRotaBaxterOp mul 0 lam S R ↔ IsRotaBaxterOp mul lam R := by
  simp

/-- A *`u`-generalized quadratic Rota--Baxter pre-Lie algebra of weight `lam`* consists of a
quadratic pre-Lie algebra `(A, mul, S)`, an annihilator element `u ∈ Ann(A)`, and a compatible
`u`-generalized Rota--Baxter operator `R` of weight `lam`. -/
def IsGenQuadraticRotaBaxterPreLie (mul : A →ₗ[F] A →ₗ[F] A) (u : A) (lam : F)
    (R : Module.End F A) (S : LinearMap.BilinForm F A) : Prop :=
  IsQuadraticPreLie mul S ∧ u ∈ annihilator mul ∧ IsGenRotaBaxterOp mul u lam S R ∧
    IsBilinCompatible S lam R

@[simp]
theorem isGenQuadraticRotaBaxterPreLie_iff {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A} :
    IsGenQuadraticRotaBaxterPreLie mul u lam R S ↔
      IsQuadraticPreLie mul S ∧ u ∈ annihilator mul ∧ IsGenRotaBaxterOp mul u lam S R ∧
        IsBilinCompatible S lam R := by exact Iff.rfl

theorem isGenQuadraticRotaBaxterPreLie_zero (mul : A →ₗ[F] A →ₗ[F] A) (lam : F)
    (R : Module.End F A) (S : LinearMap.BilinForm F A) :
    IsGenQuadraticRotaBaxterPreLie mul 0 lam R S ↔ IsQuadraticRotaBaxterPreLie mul lam R S := by
  simp

theorem IsGenQuadraticRotaBaxterPreLie.nondegenerate {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A}
    (h : IsGenQuadraticRotaBaxterPreLie mul u lam R S) : S.Nondegenerate :=
  (isQuadraticPreLie_iff.mp (isGenQuadraticRotaBaxterPreLie_iff.mp h).1).2.2.1

/-- The bilinear form `S_I(x, y) = ⟨I⁻¹(x), y⟩` induced by `I : A* ≃ₗ[F] A`. -/
def bilinOfIso (I : Module.Dual F A ≃ₗ[F] A) : LinearMap.BilinForm F A :=
  I.symm.toLinearMap

@[simp]
theorem bilinOfIso_apply (I : Module.Dual F A ≃ₗ[F] A) (x y : A) :
    bilinOfIso I x y = I.symm x y := by rfl

/-- The bilinear form `S_I` induced by a bijective skew-difference map `I = r_+ - r_-` is
alternating. -/
theorem bilinOfIso_isAlt_of_rDiff {r : A ⊗[F] A} (hbij : Function.Bijective (rDiff r)) :
    (bilinOfIso (LinearEquiv.ofBijective (rDiff r) hbij)).IsAlt := by
  let I := LinearEquiv.ofBijective (rDiff r) hbij
  intro x
  set a := I.symm x
  have hx : x = rDiff r a := (I.apply_symm_apply x).symm
  rw [bilinOfIso_apply]
  change a x = 0
  rw [hx, apply_rDiff_eq_pair2, map_sub, pair2_comm, sub_self]

/-- The operator `R = lam • (r_- ∘ I⁻¹) : A →ₗ[F] A` associated to a factorizable tensor `r`
and weight `lam`. -/
noncomputable def rbOpOfFactorizable (lam : F) (r : A ⊗[F] A)
    (hbij : Function.Bijective (rDiff r)) : Module.End F A :=
  lam • (rMinus r).comp (LinearEquiv.ofBijective (rDiff r) hbij).symm.toLinearMap

@[simp]
theorem rbOpOfFactorizable_apply (lam : F) (r : A ⊗[F] A)
    (hbij : Function.Bijective (rDiff r)) (x : A) :
    rbOpOfFactorizable lam r hbij x =
      lam • rMinus r ((LinearEquiv.ofBijective (rDiff r) hbij).symm x) := by rfl

end RotaBaxterDefs

/-! ### 3. Correspondence with Factorizable Solutions (Theorems 3.22, 3.23, 3.27, and 3.28) -/

section Correspondence

variable {F A : Type*} [Field F] [AddCommGroup A] [Module F A] [Module.Finite F A]

/-- Linear isomorphism `I_S : A* ≃ₗ[F] A` determined by `S(I_S(ξ), y) = ⟨ξ, y⟩` for a
nondegenerate bilinear form `S` on a finite-dimensional vector space `A`. -/
noncomputable def bilinIso (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate) :
    Module.Dual F A ≃ₗ[F] A := by
  have hinj : Function.Injective S := fun x y hxy =>
    sub_eq_zero.mp (hS.1 (x - y) fun z => by rw [map_sub, LinearMap.sub_apply, hxy, sub_self])
  have hfr : Module.finrank F A = Module.finrank F (Module.Dual F A) :=
    (Subspace.dual_finrank_eq (K := F) (V := A)).symm
  exact (LinearEquiv.ofBijective S
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfr).mp hinj⟩).symm

@[simp]
theorem bilin_bilinIso_apply (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate)
    (ξ : Module.Dual F A) (y : A) :
    S (bilinIso S hS ξ) y = ξ y := by
  change (bilinIso S hS).symm (bilinIso S hS ξ) y = ξ y
  rw [LinearEquiv.symm_apply_apply]

@[simp]
theorem bilinIso_symm_apply (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate) (x y : A) :
    (bilinIso S hS).symm x y = S x y := by rfl

theorem bilinOfIso_nondegenerate (I : Module.Dual F A ≃ₗ[F] A) :
    (bilinOfIso I).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · have h0 : I.symm x = 0 := by ext z; exact hx z
    exact I.symm.injective (by rw [h0, map_zero])
  · refine eq_of_forall_dual_apply F fun ξ => ?_
    have h := hy (I ξ)
    rw [bilinOfIso_apply, I.symm_apply_apply] at h
    simpa using h

theorem bilinOfIso_bilinIso (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate) :
    bilinOfIso (bilinIso S hS) = S := by
  ext x y; rfl

theorem bilinIso_bilinOfIso (I : Module.Dual F A ≃ₗ[F] A) :
    bilinIso (bilinOfIso I) (bilinOfIso_nondegenerate I) = I := by
  ext ξ
  refine sub_eq_zero.mp ((bilinOfIso_nondegenerate I).1 _ fun y => ?_)
  rw [map_sub, LinearMap.sub_apply, bilin_bilinIso_apply, bilinOfIso_apply,
    LinearEquiv.symm_apply_apply, sub_self]

/-- Equivalence between `(L, ad)`-invariance of `r - σ(r)` and the Chu invariance condition
for `S_I` when `I = r_+ - r_-` is bijective. -/
theorem isLAdInvariant_sub_comm_iff_isChuProduct (mul : A →ₗ[F] A →ₗ[F] A) {r : A ⊗[F] A}
    (hbij : Function.Bijective (rDiff r)) :
    IsLAdInvariant mul (r - TensorProduct.comm F A A r) ↔
      IsChuProduct (commBracket mul) (bilinOfIso (LinearEquiv.ofBijective (rDiff r) hbij)) mul := by
  let I := LinearEquiv.ofBijective (rDiff r) hbij
  have halt : (bilinOfIso I).IsAlt := bilinOfIso_isAlt_of_rDiff hbij
  rw [isLAdInvariant_iff, isChuProduct_iff]
  refine ⟨fun hinv x y z => ?_, fun hchu z => ?_⟩
  · set a := I.symm z
    set b := I.symm y
    have h0 : pair2 a b (alphaMap mul (r - TensorProduct.comm F A A r) x) = 0 := by
      rw [hinv x, map_zero]
    have hIa : rDiff r a = z := I.apply_symm_apply z
    have hIb : rDiff r b = y := I.apply_symm_apply y
    rw [pair2_alphaMap_sub_comm, hIa, hIb] at h0
    change -bilinOfIso I z (mul x y) + bilinOfIso I y (commBracket mul x z) = 0 at h0
    rw [halt.neg_eq z (mul x y)] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · refine tensor2_eq_zero_of_pair2_eq_zero fun a b => ?_
    rw [pair2_alphaMap_sub_comm]
    set x := I a
    set y := I b
    have ha : a (mul z y) = bilinOfIso I x (mul z y) := by
      rw [bilinOfIso_apply, I.symm_apply_apply]
    have hb : b (commBracket mul z x) = bilinOfIso I y (commBracket mul z x) := by
      rw [bilinOfIso_apply, I.symm_apply_apply]
    change -a (mul z y) + b (commBracket mul z x) = 0
    rw [ha, hb, halt.neg_eq x (mul z y), hchu z y x, neg_add_cancel]

/-- The classical factorizable relation
`I(ξ ∘ η) = r_-(ξ) · I(η) + I(ξ) · r_-(η) + I(ξ) · I(η)` when `r - σ(r)` is `(L, ad)`-invariant
and `I = r_+ - r_-` is bijective. -/
theorem rDiff_apply_dualMul (mul : A →ₗ[F] A →ₗ[F] A) {r : A ⊗[F] A}
    (hbij : Function.Bijective (rDiff r))
    (hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r))
    (ξ η : Module.Dual F A) :
    let I := LinearEquiv.ofBijective (rDiff r) hbij
    I (dualMul mul r ξ η) =
      mul (rMinus r ξ) (I η) + mul (I ξ) (rMinus r η) + mul (I ξ) (I η) := by
  intro I
  have halt : (bilinOfIso I).IsAlt := bilinOfIso_isAlt_of_rDiff hbij
  have hnd : (bilinOfIso I).Nondegenerate := bilinOfIso_nondegenerate I
  have hchu : IsChuProduct (commBracket mul) (bilinOfIso I) mul :=
    (isLAdInvariant_sub_comm_iff_isChuProduct mul hbij).mp hinv
  refine sub_eq_zero.mp (hnd.1 _ fun z => ?_)
  rw [map_sub, LinearMap.sub_apply, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
  have hL : bilinOfIso I (I (dualMul mul r ξ η)) z = dualMul mul r ξ η z := by
    rw [bilinOfIso_apply, I.symm_apply_apply]
  rw [hL, dualMul_eq_apply_rMinus_add_rPlus]
  have hξ : ∀ w, ξ w = bilinOfIso I (I ξ) w := fun w => by
    rw [bilinOfIso_apply, I.symm_apply_apply]
  have hη : ∀ w, η w = bilinOfIso I (I η) w := fun w => by
    rw [bilinOfIso_apply, I.symm_apply_apply]
  have hrp : rPlus r ξ = I ξ + rMinus r ξ := by
    change rPlus r ξ = rDiff r ξ + rMinus r ξ; rw [rDiff_apply]; abel
  have hskew : ∀ a b : A, commBracket mul a b = -commBracket mul b a := fun a b => by
    simp [commBracket_apply]
  have h1 : bilinOfIso I (mul (rMinus r ξ) (I η)) z =
      bilinOfIso I (I η) (commBracket mul z (rMinus r ξ)) := by
    rw [hchu (rMinus r ξ) (I η) z, hskew (rMinus r ξ) z, map_neg, neg_neg]
  have h2 : bilinOfIso I (mul (I ξ) (I η)) z =
      bilinOfIso I (I η) (commBracket mul z (I ξ)) := by
    rw [hchu (I ξ) (I η) z, hskew (I ξ) z, map_neg, neg_neg]
  have h3 : bilinOfIso I (mul (I ξ) (rMinus r η)) z =
      bilinOfIso I (I ξ) (mul z (rMinus r η)) := by
    calc
      bilinOfIso I (mul (I ξ) (rMinus r η)) z
          = -bilinOfIso I (rMinus r η) (commBracket mul (I ξ) z) := hchu (I ξ) (rMinus r η) z
      _ = bilinOfIso I (rMinus r η) (commBracket mul z (I ξ)) := by
          rw [hskew (I ξ) z, map_neg, neg_neg]
      _ = -bilinOfIso I (mul z (rMinus r η)) (I ξ) := by
          rw [hchu z (rMinus r η) (I ξ), neg_neg]
      _ = bilinOfIso I (I ξ) (mul z (rMinus r η)) :=
          halt.neg_eq (mul z (rMinus r η)) (I ξ)
  rw [hξ, hη, hrp, map_add, map_add, h1, h2, h3]
  ring

/-- The 2-tensor `r ∈ A ⊗[F] A` constructed from a (generalized) quadratic Rota--Baxter
pre-Lie algebra `(A, mul, R, S)` of nonzero weight `lam`, with `r_- = lam⁻¹ • (R ∘ I_S)`. -/
noncomputable def factorizableTensorOfQRB (lam : F) (R : Module.End F A)
    (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate) : A ⊗[F] A :=
  tensorOfLinearMap (Module.finBasis F A) (lam⁻¹ • (R.comp (bilinIso S hS).toLinearMap))

theorem rMinus_factorizableTensorOfQRB (lam : F) (R : Module.End F A)
    (S : LinearMap.BilinForm F A) (hS : S.Nondegenerate) :
    rMinus (factorizableTensorOfQRB lam R S hS) =
      lam⁻¹ • (R.comp (bilinIso S hS).toLinearMap) :=
  rMinus_tensorOfLinearMap (Module.finBasis F A) _

theorem rDiff_factorizableTensorOfQRB {lam : F} (hlam : lam ≠ 0) {R : Module.End F A}
    {S : LinearMap.BilinForm F A} (hSalt : S.IsAlt) (hS : S.Nondegenerate)
    (hcomp : IsBilinCompatible S lam R) :
    rDiff (factorizableTensorOfQRB lam R S hS) = (bilinIso S hS).toLinearMap := by
  ext ξ
  refine eq_of_forall_dual_apply F fun η => ?_
  set r := factorizableTensorOfQRB lam R S hS
  set x := bilinIso S hS ξ
  set y := bilinIso S hS η
  have hrm : ∀ α, rMinus r α = lam⁻¹ • R (bilinIso S hS α) := fun α => by
    rw [rMinus_factorizableTensorOfQRB]; rfl
  have h1 : η (rPlus r ξ) = lam⁻¹ * S x (R y) := by
    rw [← pair2_eq_apply_rPlus, pair2_eq_apply_rMinus, hrm η, map_smul, smul_eq_mul,
      ← bilin_bilinIso_apply S hS ξ (R y)]
  have h2 : η (rMinus r ξ) = lam⁻¹ * S y (R x) := by
    rw [hrm ξ, map_smul, smul_eq_mul, ← bilin_bilinIso_apply S hS η (R x)]
  rw [rDiff_apply, map_sub, h1, h2]
  have h3 : S x (R y) - S y (R x) = lam * S y x := by
    have hc := (isBilinCompatible_iff.mp hcomp) x y
    rw [sub_eq_add_neg, hSalt.neg_eq y (R x), ← hSalt.neg_eq x y]
    linear_combination hc
  calc
    lam⁻¹ * S x (R y) - lam⁻¹ * S y (R x) = lam⁻¹ * (S x (R y) - S y (R x)) := by ring
    _ = (lam⁻¹ * lam) * S y x := by rw [h3]; ring
    _ = η x := by rw [inv_mul_cancel₀ hlam, one_mul, bilin_bilinIso_apply S hS η x]

-- Theorem 3.27 (`thm:generalized-quadratic-RB-to-u-factorizable`)
/-- Construction of factorizable solutions of the `u`-generalized Yang--Baxter equation from
`u`-generalized quadratic Rota--Baxter pre-Lie algebras of nonzero weight. -/
theorem isFactorizableGenCYBESolution_of_genQRB {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A}
    (h : IsGenQuadraticRotaBaxterPreLie mul u lam R S) (hlam : lam ≠ 0) :
    IsFactorizableGenCYBESolution mul u (factorizableTensorOfQRB lam R S h.nondegenerate) := by
  have h' := isGenQuadraticRotaBaxterPreLie_iff.mp h
  rcases isQuadraticPreLie_iff.mp h'.1 with ⟨_, hSalt, hS, hchu⟩
  rcases h'.2 with ⟨_, hRB, hcomp⟩
  set r := factorizableTensorOfQRB lam R S h.nondegenerate
  have hrdiff : rDiff r = (bilinIso S hS).toLinearMap :=
    rDiff_factorizableTensorOfQRB hlam hSalt hS hcomp
  have hbij : Function.Bijective (rDiff r) := by rw [hrdiff]; exact (bilinIso S hS).bijective
  have hIeq : LinearEquiv.ofBijective (rDiff r) hbij = bilinIso S hS := by
    ext ξ; exact congrArg (fun f : Module.Dual F A →ₗ[F] A => f ξ) hrdiff
  have hinv : IsLAdInvariant mul (r - TensorProduct.comm F A A r) := by
    rw [isLAdInvariant_sub_comm_iff_isChuProduct mul hbij, hIeq, bilinOfIso_bilinIso]; exact hchu
  rw [isFactorizableGenCYBESolution_iff_rMinus mul u hbij hinv]
  intro ξ η
  set x := bilinIso S hS ξ; set y := bilinIso S hS η
  have hrm : ∀ α, rMinus r α = lam⁻¹ • R (bilinIso S hS α) := fun α => by
    rw [rMinus_factorizableTensorOfQRB]; rfl
  have hclass : bilinIso S hS (dualMul mul r ξ η) =
      lam⁻¹ • (mul (R x) y + mul x (R y) + lam • mul x y) := by
    have hc := rDiff_apply_dualMul mul hbij hinv ξ η; rw [hIeq] at hc
    rw [hc, hrm ξ, hrm η]
    simp only [map_smul, LinearMap.smul_apply, smul_add, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    rfl
  have hgen : bilinIso S hS (dualMulGen mul u r ξ η) =
      lam⁻¹ • (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) := by
    have hdu : dualMulGen mul u r ξ η = dualMul mul r ξ η + ξ u • η := by ext z; simp
    rw [hdu, map_add, map_smul, hclass, ← bilin_bilinIso_apply S hS ξ u]
    simp only [smul_add, smul_smul, inv_mul_cancel_left₀ hlam]; rfl
  have hpair : pair2 ξ η r = lam⁻¹ * S x (R y) := by
    rw [pair2_eq_apply_rMinus, hrm η, map_smul, smul_eq_mul, bilin_bilinIso_apply]
  have hrb' : R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) =
      mul (R x) (R y) + (lam * S x (R y)) • u :=
    eq_add_of_sub_eq ((isGenRotaBaxterOp_iff.mp hRB) x y).symm
  rw [hrm (dualMulGen mul u r ξ η), hgen, map_smul, smul_smul, hrm ξ, hrm η, hpair, hrb']
  simp only [map_smul, LinearMap.smul_apply, smul_add, smul_smul]
  rw [show lam⁻¹ * lam⁻¹ * (lam * S x (R y)) = lam⁻¹ * S x (R y) by
    rw [mul_assoc, inv_mul_cancel_left₀ hlam]]

-- Theorem 3.22
/-- Construction of factorizable solutions of the classical Yang--Baxter equation from quadratic
Rota--Baxter pre-Lie algebras of nonzero weight. -/
theorem isFactorizableCYBESolution_of_qrb {mul : A →ₗ[F] A →ₗ[F] A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A}
    (h : IsQuadraticRotaBaxterPreLie mul lam R S) (hlam : lam ≠ 0) :
    IsFactorizableCYBESolution mul (factorizableTensorOfQRB lam R S h.nondegenerate) :=
  (isFactorizableGenCYBESolution_zero mul _).mp
    (isFactorizableGenCYBESolution_of_genQRB
      ((isGenQuadraticRotaBaxterPreLie_zero mul lam R S).mpr h) hlam)

-- Theorem 3.28 (`thm:u-factorizable-to-generalized-quadratic-RB`)
/-- Construction of `u`-generalized quadratic Rota--Baxter pre-Lie algebras of weight `lam`
from factorizable solutions of the `u`-generalized Yang--Baxter equation. -/
theorem isGenQRB_of_factorizableGenCYBESolution {mul : A →ₗ[F] A →ₗ[F] A}
    (hmul : IsLeftSymmetric mul) {u : A} (hu : u ∈ annihilator mul) {r : A ⊗[F] A}
    (hr : IsFactorizableGenCYBESolution mul u r) (lam : F) :
    IsGenQuadraticRotaBaxterPreLie mul u lam (rbOpOfFactorizable lam r hr.bijective_rDiff)
      (bilinOfIso (LinearEquiv.ofBijective (rDiff r) hr.bijective_rDiff)) := by
  have hinv := (isFactorizableGenCYBESolution_iff.mp hr).2.1
  have hbij := hr.bijective_rDiff
  let I := LinearEquiv.ofBijective (rDiff r) hbij
  set R := rbOpOfFactorizable lam r hbij; set S := bilinOfIso I
  have halt : S.IsAlt := bilinOfIso_isAlt_of_rDiff hbij
  have hnd : S.Nondegenerate := bilinOfIso_nondegenerate I
  have hchu : IsChuProduct (commBracket mul) S mul :=
    (isLAdInvariant_sub_comm_iff_isChuProduct mul hbij).mp hinv
  have hquad : IsQuadraticPreLie mul S := isQuadraticPreLie_iff.mpr ⟨hmul, halt, hnd, hchu⟩
  have hcomp : IsBilinCompatible S lam R := by
    rw [isBilinCompatible_iff]; intro x y
    set ξ := I.symm x; set η := I.symm y
    have h1 : S x (R y) = lam * ξ (rMinus r η) := by
      rw [bilinOfIso_apply, rbOpOfFactorizable_apply, map_smul, smul_eq_mul]
    have h2 : S (R x) y = -lam * η (rMinus r ξ) := by
      rw [← halt.neg_eq y (R x), bilinOfIso_apply, rbOpOfFactorizable_apply, map_smul,
        smul_eq_mul]; ring
    have h3 : S x y = η (rMinus r ξ) - ξ (rMinus r η) := by
      have hy : y = rDiff r η := (I.apply_symm_apply y).symm
      rw [bilinOfIso_apply]; change ξ y = _
      rw [hy, rDiff_apply, map_sub, ← pair2_eq_apply_rPlus, pair2_eq_apply_rMinus]
    rw [h1, h2, h3]; ring
  have hRB : IsGenRotaBaxterOp mul u lam S R := by
    rw [isGenRotaBaxterOp_iff]; intro x y
    set ξ := I.symm x; set η := I.symm y
    have hx : I ξ = x := I.apply_symm_apply x; have hy : I η = y := I.apply_symm_apply y
    have hRx : R x = lam • rMinus r ξ := by rw [rbOpOfFactorizable_apply]
    have hRy : R y = lam • rMinus r η := by rw [rbOpOfFactorizable_apply]
    have hclass : lam • I (dualMul mul r ξ η) =
        mul (R x) y + mul x (R y) + lam • mul x y := by
      have hc := rDiff_apply_dualMul mul hbij hinv ξ η
      change I (dualMul mul r ξ η) =
        mul (rMinus r ξ) (I η) + mul (I ξ) (rMinus r η) + mul (I ξ) (I η) at hc
      rw [hc, hx, hy, hRx, hRy]; simp only [map_smul, LinearMap.smul_apply, smul_add]
    have hgen : lam • I (dualMulGen mul u r ξ η) =
        mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y := by
      have hdu : dualMulGen mul u r ξ η = dualMul mul r ξ η + ξ u • η := by ext z; simp
      rw [hdu, map_add, map_smul, smul_add, hclass, hy, smul_smul]; rfl
    have hR_I : ∀ α, R (I α) = lam • rMinus r α := fun α => by
      rw [rbOpOfFactorizable_apply, I.symm_apply_apply]
    have hrm_eq := (isFactorizableGenCYBESolution_iff_rMinus mul u hbij hinv).mp hr ξ η
    have hSxRy : S x (R y) = lam * pair2 ξ η r := by
      rw [bilinOfIso_apply, hRy, map_smul, smul_eq_mul, pair2_eq_apply_rMinus]
    rw [← hgen, map_smul, hR_I, hrm_eq, hSxRy, hRx, hRy]
    simp only [map_smul, LinearMap.smul_apply, smul_add, smul_smul]; abel
  exact isGenQuadraticRotaBaxterPreLie_iff.mpr ⟨hquad, hu, hRB, hcomp⟩

-- Theorem 3.23
/-- Construction of quadratic Rota--Baxter pre-Lie algebras of weight `lam` from factorizable
solutions of the classical Yang--Baxter equation. -/
theorem isQRB_of_factorizableCYBESolution {mul : A →ₗ[F] A →ₗ[F] A}
    (hmul : IsLeftSymmetric mul) {r : A ⊗[F] A}
    (hr : IsFactorizableCYBESolution mul r) (lam : F) :
    IsQuadraticRotaBaxterPreLie mul lam (rbOpOfFactorizable lam r hr.bijective_rDiff)
      (bilinOfIso (LinearEquiv.ofBijective (rDiff r) hr.bijective_rDiff)) :=
  (isGenQuadraticRotaBaxterPreLie_zero mul lam _ _).mp
    (isGenQRB_of_factorizableGenCYBESolution hmul (zero_mem (annihilator mul))
      ((isFactorizableGenCYBESolution_zero mul r).mpr hr) lam)

/-- The forward and backward constructions between generalized quadratic Rota--Baxter pre-Lie
algebras and factorizable solutions recover both `R` and `S`. -/
theorem qrb_of_factorizableTensorOfQRB {mul : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A}
    (h : IsGenQuadraticRotaBaxterPreLie mul u lam R S) (hlam : lam ≠ 0) :
    let hr := isFactorizableGenCYBESolution_of_genQRB h hlam
    rbOpOfFactorizable lam (factorizableTensorOfQRB lam R S h.nondegenerate)
        hr.bijective_rDiff = R ∧
      bilinOfIso (LinearEquiv.ofBijective
        (rDiff (factorizableTensorOfQRB lam R S h.nondegenerate)) hr.bijective_rDiff) = S := by
  intro hr
  have h' := isGenQuadraticRotaBaxterPreLie_iff.mp h
  have hrdiff : rDiff (factorizableTensorOfQRB lam R S h.nondegenerate) =
      (bilinIso S h.nondegenerate).toLinearMap :=
    rDiff_factorizableTensorOfQRB hlam (isQuadraticPreLie_iff.mp h'.1).2.1 h.nondegenerate h'.2.2.2
  have hIeq : LinearEquiv.ofBijective
      (rDiff (factorizableTensorOfQRB lam R S h.nondegenerate)) hr.bijective_rDiff =
      bilinIso S h.nondegenerate := by
    ext ξ; exact congrArg (fun f : Module.Dual F A →ₗ[F] A => f ξ) hrdiff
  refine ⟨?_, by rw [hIeq, bilinOfIso_bilinIso]⟩
  ext x
  rw [rbOpOfFactorizable_apply, hIeq, rMinus_factorizableTensorOfQRB]
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ hlam, one_smul]

/-- The backward and forward constructions between factorizable solutions and generalized
quadratic Rota--Baxter pre-Lie algebras recover the tensor `r`. -/
theorem factorizableTensorOfQRB_of_factorizable {r : A ⊗[F] A}
    (hbij : Function.Bijective (rDiff r)) {lam : F} (hlam : lam ≠ 0) :
    factorizableTensorOfQRB lam (rbOpOfFactorizable lam r hbij)
      (bilinOfIso (LinearEquiv.ofBijective (rDiff r) hbij))
      (bilinOfIso_nondegenerate _) = r := by
  let I := LinearEquiv.ofBijective (rDiff r) hbij
  unfold factorizableTensorOfQRB
  have hlin : lam⁻¹ • ((rbOpOfFactorizable lam r hbij).comp
      (bilinIso (bilinOfIso I) (bilinOfIso_nondegenerate I)).toLinearMap) = rMinus r := by
    ext ξ
    rw [bilinIso_bilinOfIso]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      rbOpOfFactorizable_apply, smul_smul, inv_mul_cancel₀ hlam, one_smul]
    dsimp only [I]; rw [LinearEquiv.symm_apply_apply]
  rw [hlin, tensorOfLinearMap_rMinus]

end Correspondence

/-! ### 4. Symplectic Lie Algebras & 2-Dimensional Abelian Rigidity -/

section SymplecticLie

variable {F A : Type*} [CommRing F] [AddCommGroup A] [Module F A]

-- Definition 3.29
/-- A *`u`-generalized Rota--Baxter symplectic Lie algebra of weight `lam`* consists of a
symplectic Lie algebra `(g, bracket, S)`, a central element `u ∈ C(g)`, and an `S`-compatible
operator `R` satisfying the `u`-generalized symplectic Lie Rota--Baxter identity. -/
def IsGenRotaBaxterSymplecticLie (bracket : A →ₗ[F] A →ₗ[F] A) (u : A) (lam : F)
    (R : Module.End F A) (S : LinearMap.BilinForm F A) : Prop :=
  IsSymplecticLieAlgebra bracket S ∧ u ∈ lieCenter bracket ∧ IsBilinCompatible S lam R ∧
    ∀ x y : A,
      bracket (R x) (R y) =
        R (bracket (R x) y + bracket x (R y) + lam • bracket x y) +
          (lam * S x u) • (R y + lam • y) + (lam * S u y) • (R x + lam • x)

theorem isGenRotaBaxterSymplecticLie_iff {bracket : A →ₗ[F] A →ₗ[F] A} {u : A} {lam : F}
    {R : Module.End F A} {S : LinearMap.BilinForm F A} :
    IsGenRotaBaxterSymplecticLie bracket u lam R S ↔
      IsSymplecticLieAlgebra bracket S ∧ u ∈ lieCenter bracket ∧ IsBilinCompatible S lam R ∧
        ∀ x y : A,
          bracket (R x) (R y) =
            R (bracket (R x) y + bracket x (R y) + lam • bracket x y) +
              (lam * S x u) • (R y + lam • y) + (lam * S u y) • (R x + lam • x) := by
  exact Iff.rfl

/-- Every quadratic pre-Lie algebra `(A, mul, S)` induces a symplectic Lie algebra on its
commutator bracket `commBracket mul`. -/
theorem IsQuadraticPreLie.isSymplecticLieAlgebra {mul : A →ₗ[F] A →ₗ[F] A}
    {S : LinearMap.BilinForm F A} (h : IsQuadraticPreLie mul S) :
    IsSymplecticLieAlgebra (commBracket mul) S := by
  rcases isQuadraticPreLie_iff.mp h with ⟨hLS, hSalt, hSnd, hchu⟩
  refine isSymplecticLieAlgebra_iff.mpr
    ⟨hLS.isLieAdmissible.isLieBracket_commBracket, hSalt, hSnd, ?_⟩
  rw [isSymplecticCocycle_iff]; intro x y z
  have h1 : S (commBracket mul x y) z =
      -S y (commBracket mul x z) + S x (commBracket mul y z) := by
    rw [commBracket_apply, map_sub, LinearMap.sub_apply, hchu x y z, hchu y x z, sub_neg_eq_add]
  have h2 : -S y (commBracket mul x z) = -S (commBracket mul z x) y := by
    rw [hSalt.neg_eq y (commBracket mul x z)]
    have hzx : commBracket mul x z = -commBracket mul z x := by simp [commBracket_apply]
    rw [hzx, map_neg, LinearMap.neg_apply]
  have h3 : S x (commBracket mul y z) = -S (commBracket mul y z) x :=
    (hSalt.neg_eq (commBracket mul y z) x).symm
  rw [h1, h2, h3]; ring

-- Proposition 3.30 (`thm:u-QRB-LSA-symplectic-Lie`)
/-- Equivalence between `u`-generalized quadratic Rota--Baxter pre-Lie algebras and
`u`-generalized Rota--Baxter symplectic Lie algebras. -/
theorem isGenQuadraticRotaBaxterPreLie_iff_symplecticLie {mul : A →ₗ[F] A →ₗ[F] A}
    {S : LinearMap.BilinForm F A} (hQ : IsQuadraticPreLie mul S)
    {u : A} (hu : u ∈ annihilator mul) (lam : F) (R : Module.End F A) :
    IsGenQuadraticRotaBaxterPreLie mul u lam R S ↔
      IsGenRotaBaxterSymplecticLie (commBracket mul) u lam R S := by
  rcases isQuadraticPreLie_iff.mp hQ with ⟨_, hSalt, hSnd, hchu⟩
  have hsymp : IsSymplecticLieAlgebra (commBracket mul) S := hQ.isSymplecticLieAlgebra
  have hcent : u ∈ lieCenter (commBracket mul) := annihilator_le_lieCenter mul hu
  have hkey : ∀ (hcomp : IsBilinCompatible S lam R) (x y z : A),
      S (mul (R x) (R y) -
          R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) +
          (lam * S x (R y)) • u) z =
        S y (R (commBracket mul (R x) z + commBracket mul x (R z) +
              lam • commBracket mul x z) +
            (lam * S x u) • (R z + lam • z) + (lam * S u z) • (R x + lam • x) -
            commBracket mul (R x) (R z)) := by
    intro hcomp x y z
    have hR1 : ∀ a b : A, S (R a) b = -S a (R b + lam • b) := fun a b => by
      have hc := (isBilinCompatible_iff.mp hcomp) a b
      rw [map_add, map_smul, smul_eq_mul]; linear_combination hc
    have hR2 : ∀ a b : A, S a (R b) = S b (R a + lam • a) := fun a b => by
      have hc := (isBilinCompatible_iff.mp hcomp) a b
      rw [map_add, map_smul, smul_eq_mul, ← hSalt.neg_eq (R a) b, ← hSalt.neg_eq a b]
      linear_combination hc
    simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, smul_eq_mul, hR1, hR2 x y, isChuProduct_iff.mp hchu]
    ring
  rw [isGenQuadraticRotaBaxterPreLie_iff, isGenRotaBaxterSymplecticLie_iff]
  refine ⟨fun ⟨_, _, hRB, hcomp⟩ => ⟨hsymp, hcent, hcomp, fun x z => ?_⟩,
    fun ⟨_, _, hcomp, hLieRB⟩ => ⟨hQ, hu, fun x y => ?_, hcomp⟩⟩
  · refine eq_of_sub_eq_zero (neg_eq_zero.mp (hSnd.2 _ fun y => ?_))
    have h0 := hkey hcomp x y z
    rw [show mul (R x) (R y) -
        R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) +
        (lam * S x (R y)) • u = 0 by rw [(isGenRotaBaxterOp_iff.mp hRB) x y]; abel,
      map_zero, LinearMap.zero_apply] at h0
    rw [show -(commBracket mul (R x) (R z) -
        (R (commBracket mul (R x) z + commBracket mul x (R z) + lam • commBracket mul x z) +
          (lam * S x u) • (R z + lam • z) + (lam * S u z) • (R x + lam • x))) =
        R (commBracket mul (R x) z + commBracket mul x (R z) + lam • commBracket mul x z) +
          (lam * S x u) • (R z + lam • z) + (lam * S u z) • (R x + lam • x) -
          commBracket mul (R x) (R z) by abel, ← h0]
  · refine eq_of_sub_eq_zero (hSnd.1 _ fun z => ?_)
    have h0 := hkey hcomp x y z
    rw [show R (commBracket mul (R x) z + commBracket mul x (R z) + lam • commBracket mul x z) +
          (lam * S x u) • (R z + lam • z) + (lam * S u z) • (R x + lam • x) -
          commBracket mul (R x) (R z) = 0 by rw [hLieRB x z]; abel, map_zero] at h0
    rw [show mul (R x) (R y) -
        (R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) -
          (lam * S x (R y)) • u) =
        mul (R x) (R y) -
          R (mul (R x) y + mul x (R y) + lam • mul x y + (lam * S x u) • y) +
          (lam * S x (R y)) • u by abel, h0]

end SymplecticLie

section Rigidity

variable {F g : Type*} [Field F] [AddCommGroup g] [Module F g]

-- Theorem 3.31 (`two-dimensionalabelian`)
/-- Rigidity theorem: every `u`-generalized Rota--Baxter symplectic Lie algebra of nonzero weight
`lam` with `u ≠ 0` (over a field of characteristic `≠ 2`) is two-dimensional and abelian. -/
theorem finrank_eq_two_and_bracket_eq_zero_of_genRBSymplecticLie
    {bracket : g →ₗ[F] g →ₗ[F] g} {u : g} {lam : F} {R : Module.End F g}
    {S : LinearMap.BilinForm F g}
    (h2 : (2 : F) ≠ 0) (hlam : lam ≠ 0) (hu : u ≠ 0)
    (h : IsGenRotaBaxterSymplecticLie bracket u lam R S) :
    Module.finrank F g = 2 ∧ bracket = 0 := by
  rcases isGenRotaBaxterSymplecticLie_iff.mp h with ⟨hsymp, hcent, hcomp, hRB⟩
  rcases isSymplecticLieAlgebra_iff.mp hsymp with ⟨hlie, hSalt, hSnd, hcoc⟩
  set half : F := (2 : F)⁻¹
  have h2half : 2 * half = 1 := mul_inv_cancel₀ h2
  let P : Module.End F g := R + (lam * half) • LinearMap.id
  let Q : Module.End F g := P + (lam * half) • LinearMap.id
  have hcoeff : lam * half + lam * half = lam := by linear_combination lam * h2half
  have hQ_eq : ∀ x : g, Q x = R x + lam • x := fun x => by
    simp only [Q, P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [add_assoc, ← add_smul, hcoeff]
  have hPskew : ∀ x y : g, S (P x) y = -S x (P y) := fun x y => by
    have hc := (isBilinCompatible_iff.mp hcomp) x y
    simp only [P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, smul_eq_mul]
    linear_combination hc + (lam * S x y) * h2half
  have hQskew : ∀ a b : g, S (Q a) b - S (Q b) a = lam * S a b := fun a b => by
    have hPa : S (P b) a = S (P a) b := by rw [hPskew b a, hSalt.neg_eq b (P a)]
    have hba : S b a = -S a b := (hSalt.neg_eq a b).symm
    simp only [Q, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      map_add, map_smul, smul_eq_mul]
    rw [hPa, hba]
    linear_combination (lam * S a b) * h2half
  let T : g → g → g := fun x y =>
    bracket (P x) (P y) + (lam * lam * half * half) • bracket x y -
      P (bracket (P x) y + bracket x (P y))
  have hT_eq : ∀ x y : g, T x y = lam • (S x u • Q y - S y u • Q x) := fun x y => by
    have hbr : T x y =
        bracket (R x) (R y) - R (bracket (R x) y + bracket x (R y) + lam • bracket x y) := by
      simp only [T, P, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
        map_add, map_smul, smul_add, smul_smul]
      have hsq : lam * half * (lam * half) = lam * lam * half * half := by ring
      rw [hsq]
      abel_nf
      have h2R : (-2 : ℤ) • (lam * half) • R (bracket x y) =
          (-1 : ℤ) • lam • R (bracket x y) := by
        rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, neg_zsmul, two_zsmul, ← add_smul, hcoeff,
          neg_one_zsmul]
      rw [h2R]
      abel
    rw [hbr, hRB x y, hQ_eq x, hQ_eq y]
    have hsuy : S u y = -S y u := (hSalt.neg_eq y u).symm
    rw [hsuy, smul_sub, smul_smul, smul_smul, mul_neg, neg_smul]; abel
  have hcycT : ∀ x y z : g, S (T x y) z + S (T y z) x + S (T z x) y = 0 := fun x y z => by
    have hST : ∀ a b c : g, S (T a b) c =
        S (bracket (P a) (P b)) c + (lam * lam * half * half) * S (bracket a b) c +
          S (bracket (P a) b) (P c) + S (bracket a (P b)) (P c) := fun a b c => by
      simp only [T, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, hPskew _ c]; ring
    rw [hST x y z, hST y z x, hST z x y]
    have hc0 := (isSymplecticCocycle_iff.mp hcoc) x y z
    have hc1 := (isSymplecticCocycle_iff.mp hcoc) (P x) (P y) z
    have hc2 := (isSymplecticCocycle_iff.mp hcoc) (P y) (P z) x
    have hc3 := (isSymplecticCocycle_iff.mp hcoc) (P z) (P x) y
    linear_combination (lam * lam * half * half) * hc0 + hc1 + hc2 + hc3
  have hwedge : ∀ x y z : g, S x u * S y z + S y u * S z x + S z u * S x y = 0 := fun x y z => by
    have h0 := hcycT x y z
    rw [hT_eq x y, hT_eq y z, hT_eq z x] at h0
    simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at h0
    have h1 : lam * lam * (S x u * S y z + S y u * S z x + S z u * S x y) = 0 := by
      have hqy := hQskew y z
      have hqz := hQskew z x
      have hqx := hQskew x y
      linear_combination h0 - lam * S x u * hqy - lam * S y u * hqz - lam * S z u * hqx
    exact (mul_eq_zero.mp h1).resolve_left (mul_ne_zero hlam hlam)
  have he_ex : ∃ e : g, S u e ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hu (hSnd.1 u hall)
  rcases he_ex with ⟨e, hue⟩
  have heu : S e u ≠ 0 := fun h0 => hue (by rw [← hSalt.neg_eq e u, h0, neg_zero])
  let π : g → g := fun w => w - (S w u / S e u) • e - (S w e / S u e) • u
  have hπu : ∀ w : g, S (π w) u = 0 := fun w => by
    simp only [π, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hSalt u, mul_zero, div_mul_cancel₀ _ heu, sub_self]
  have hπe : ∀ w : g, S (π w) e = 0 := fun w => by
    simp only [π, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      hSalt e, mul_zero, sub_zero, div_mul_cancel₀ _ hue, sub_self]
  have hππ : ∀ w z : g, S (π w) (π z) = 0 := fun w z => by
    have hw := hwedge e (π w) (π z)
    rw [hπu w, hπu z, zero_mul, zero_mul, add_zero, add_zero] at hw
    exact (mul_eq_zero.mp hw).resolve_left heu
  have hπ_zero : ∀ w : g, π w = 0 := fun w => by
    refine hSnd.1 (π w) fun z => ?_
    have hz : z = π z + (S z u / S e u) • e + (S z e / S u e) • u := by simp only [π]; abel
    conv_lhs => rw [hz]
    simp only [map_add, map_smul, smul_eq_mul, hππ w z, hπe w, hπu w, mul_zero, add_zero]
  have hdecomp : ∀ w : g, w = (S w u / S e u) • e + (S w e / S u e) • u := fun w => by
    have h0 := hπ_zero w; simp only [π] at h0
    exact eq_of_sub_eq_zero (by rw [← h0]; abel)
  let equiv : g ≃ₗ[F] F × F :=
    { toFun := fun w => (S w u / S e u, S w e / S u e)
      map_add' := fun w₁ w₂ => by ext <;> simp [add_div]
      map_smul' := fun c w => by ext <;> simp [mul_div_assoc]
      invFun := fun p => p.1 • e + p.2 • u
      left_inv := fun w => (hdecomp w).symm
      right_inv := fun ⟨a, b⟩ => by
        ext
        · simp [hSalt u, mul_div_cancel_right₀ _ heu]
        · simp [hSalt e, mul_div_cancel_right₀ _ hue] }
  refine ⟨?_, ?_⟩
  · rw [equiv.finrank_eq, Module.finrank_prod, Module.finrank_self]
  · ext x y
    rw [hdecomp x, hdecomp y]
    have hux : ∀ z : g, bracket u z = 0 := fun z => (mem_lieCenter.mp hcent) z
    have hxu : ∀ z : g, bracket z u = 0 := fun z => by
      rw [hlie.skew u z, hux z, neg_zero]
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hlie.1 e,
      hux, hxu, smul_zero, add_zero, LinearMap.zero_apply]

end Rigidity

/-! ### 5. Explicit Two-Dimensional Non-Vacuity Witness -/

section NonVacuityWitness

variable {F : Type*} [Field F]

/-- Standard symplectic bilinear form `S(x, y) = x₀ y₁ - x₁ y₀` on `Fin 2 → F`. -/
def witnessSympForm : LinearMap.BilinForm F (Fin 2 → F) :=
  LinearMap.mk₂ F (fun x y => x 0 * y 1 - x 1 * y 0)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Pi.add_apply]; ring)
    (fun _ _ _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring)

@[simp]
theorem witnessSympForm_apply (x y : Fin 2 → F) :
    witnessSympForm x y = x 0 * y 1 - x 1 * y 0 := by rfl

theorem witnessSympForm_isAlt : (witnessSympForm (F := F)).IsAlt := fun x => by
  simp only [witnessSympForm_apply]; ring

theorem witnessSympForm_nondegenerate : (witnessSympForm (F := F)).Nondegenerate := by
  refine ⟨fun x hx => ?_, fun y hy => ?_⟩
  · ext i; fin_cases i
    · simpa [witnessSympForm_apply] using hx ![0, 1]
    · simpa [witnessSympForm_apply] using hx ![1, 0]
  · ext i; fin_cases i
    · simpa [witnessSympForm_apply] using hy ![0, 1]
    · simpa [witnessSympForm_apply] using hy ![1, 0]

/-- Distinguished nonzero central element `u = (1, 0)` on `Fin 2 → F`. -/
def witnessU : Fin 2 → F := ![1, 0]

theorem witnessU_ne_zero : (witnessU (F := F)) ≠ 0 := fun h => by
  have h0 : witnessU (F := F) 0 = (0 : Fin 2 → F) 0 := congrFun h 0
  simp [witnessU] at h0

/-- Explicit `u`-generalized Rota--Baxter operator `R(x₀, x₁) = (-lam x₀ + c x₁, 0)` on
`Fin 2 → F`. -/
def witnessR (lam c : F) : Module.End F (Fin 2 → F) where
  toFun x := ![-lam * x 0 + c * x 1, 0]
  map_add' x y := by
    ext i; fin_cases i
    · simp; ring
    · simp
  map_smul' a x := by
    ext i; fin_cases i
    · simp; ring
    · simp

@[simp]
theorem witnessR_apply_zero (lam c : F) (x : Fin 2 → F) :
    witnessR lam c x 0 = -lam * x 0 + c * x 1 := by rfl

@[simp]
theorem witnessR_apply_one (lam c : F) (x : Fin 2 → F) :
    witnessR lam c x 1 = 0 := by rfl

/-- Non-vacuity witness: the two-dimensional abelian pre-Lie algebra `(Fin 2 → F, 0)` with
`witnessSympForm`, `witnessU ≠ 0`, and `witnessR lam c` is a `u`-generalized quadratic
Rota--Baxter pre-Lie algebra of weight `lam`. -/
theorem witness_isGenQRB (lam c : F) :
    IsGenQuadraticRotaBaxterPreLie (0 : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F))
      witnessU lam (witnessR lam c) witnessSympForm := by
  rw [isGenQuadraticRotaBaxterPreLie_iff, isQuadraticPreLie_iff, mem_annihilator,
    isGenRotaBaxterOp_iff, isBilinCompatible_iff]
  refine ⟨⟨?_, witnessSympForm_isAlt, witnessSympForm_nondegenerate, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z; simp
  · intro x y z; simp [commBracket_apply]
  · intro x; simp
  · intro x y
    ext i; fin_cases i
    · simp [witnessSympForm_apply, witnessU]; ring
    · simp [witnessSympForm_apply, witnessU]
  · intro x y
    simp only [witnessSympForm_apply, witnessR_apply_zero, witnessR_apply_one]; ring

/-- The same two-dimensional witness is a `u`-generalized Rota--Baxter symplectic Lie algebra
of weight `lam`. -/
theorem witness_isGenRBSymplecticLie (lam c : F) :
    IsGenRotaBaxterSymplecticLie
      (commBracket (0 : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F)))
      witnessU lam (witnessR lam c) witnessSympForm := by
  have h := isGenQuadraticRotaBaxterPreLie_iff.mp (witness_isGenQRB lam c)
  exact (isGenQuadraticRotaBaxterPreLie_iff_symplecticLie h.1 h.2.1 lam
    (witnessR lam c)).mp (witness_isGenQRB lam c)

/-- For any `lam ≠ 0` and `c : F`, the two-dimensional witness yields an explicit factorizable
solution of the `u`-generalized Yang--Baxter equation with `u ≠ 0`. -/
theorem witness_isFactorizableGenCYBESolution {lam : F} (hlam : lam ≠ 0) (c : F) :
    IsFactorizableGenCYBESolution (0 : (Fin 2 → F) →ₗ[F] (Fin 2 → F) →ₗ[F] (Fin 2 → F))
      witnessU
      (factorizableTensorOfQRB lam (witnessR lam c) witnessSympForm
        witnessSympForm_nondegenerate) :=
  isFactorizableGenCYBESolution_of_genQRB (witness_isGenQRB lam c) hlam

end NonVacuityWitness

end Papers.arxiv_2606_04041
