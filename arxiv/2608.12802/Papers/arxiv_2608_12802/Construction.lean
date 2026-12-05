module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Pei, Yunhe Sheng, "From
   Lie--Rinehart Algebras to $F$-Manifold Algebras", arXiv:2608.12802 (v1),
   https://arxiv.org/abs/2608.12802v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieRinehartAlgebra.Basic.Action
public import PaperLib.Algebra.TransposedPoisson.Basic
public import PaperLib.Algebra.TransposedPoisson.SchoutenRinehart
public import PaperLib.RingTheory.Poisson.Module.Cotangent
public import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Construction of the Associated $F$-Manifold Algebra on $A \oplus L$

This module formalizes the construction of the $F$-manifold algebra associated to a Lie--Rinehart
algebra `(A, L)` on the direct sum `A ⊕ L` (`FManifoldCarrier A L`), together with its canonical
examples, Leibnizator formula, Poisson specialization criterion, and polynomial counterexample.

## Main declarations

- **Bridge between bundled and typeclass Lie--Rinehart algebras**:
  `LieRinehartCarrier`, `LieRinehartCarrier.toLieEquiv`,
  `LieRinehartCarrier.toLieEquivR`, `LieRinehartCarrier.anchor_apply`,
  `LieRinehartCarrier.bracket_apply`, `LieRinehartCarrier.lie_apply`,
  `LieRinehartCarrier.equivOfLieRinehartAlgebra`.
- **Canonical Lie--Rinehart and $F$-manifold examples**:
  `subsingleton_derivation_field`, `anchor_trivial_eq_zero'`,
  `anchor_eq_zero_of_field`, `anchor_derivation_eq_id`,
  `lie_smul_of_anchor_eq_zero`, `anchor_eq_zero_iff_lie_smul`,
  `lieAlgebraOfAnchorEqZero`, `cotangentLieRinehart_anchor_D`,
  `cotangentLieRinehart_bracket_D_D`, `isFManifoldAlgebra_of_isPoissonBracket`,
  `hertlingManinDefect_eq_zero_of_isPoissonBracket`.
- **Direct-sum carrier and semidirect bracket**:
  `FManifoldCarrier`, `FManifoldCarrier.inlAlgHom`, `FManifoldCarrier.inrLinearMap`,
  `FManifoldCarrier.inr_mul_inr`, `FManifoldCarrier.inl_mul_inr`,
  `FManifoldCarrier.inr_mul_inl`, `FManifoldCarrier.mk_eq_inl_add_inr`,
  `FManifoldCarrier.trivSqZeroExtAlgEquiv`, `semidirectBracket`.
- **Leibnizator formula, $F$-manifold theorem, and Poisson specialization**:
  `leibnizator_formula`, `leibnizator_formula_apply`,
  `isFManifoldAlgebra_semidirectBracket`, `isFManifoldAlgebra_semidirectBracket'`,
  `isPoissonBracket_semidirectBracket_iff`, `isPoissonBracket_semidirectBracket_iff'`,
  `not_isPoissonBracket_semidirectBracket_polynomial`.

## Source correspondence

From `From_Lie-Rinehart_Algebras_to_F-Manifold_Algebras_final.tex`
(Section 2, `sec:construction`):
- Ordinary Lie algebras over a field: `subsingleton_derivation_field`, `anchor_trivial_eq_zero'`,
  `anchor_eq_zero_of_field`.
- Derivation Lie--Rinehart algebra: `anchor_derivation_eq_id`.
- Zero-anchor Lie--Rinehart algebras (Lie $A$-algebras): `lie_smul_of_anchor_eq_zero`,
  `anchor_eq_zero_iff_lie_smul`, `lieAlgebraOfAnchorEqZero`.
- Kähler differentials of a Poisson algebra: `cotangentLieRinehart_anchor_D`,
  `cotangentLieRinehart_bracket_D_D`.
- Poisson algebras as $F$-manifold algebras: `isFManifoldAlgebra_of_isPoissonBracket`,
  `hertlingManinDefect_eq_zero_of_isPoissonBracket`.
- Direct-sum commutative algebra and semidirect bracket: `FManifoldCarrier`,
  `FManifoldCarrier.trivSqZeroExtAlgEquiv`, `semidirectBracket`.
- Lemma `lem:Leibnizator-formula`: `leibnizator_formula`, `leibnizator_formula_apply`.
- Theorem `thm:LR-to-FMan`: `isFManifoldAlgebra_semidirectBracket`,
  `isFManifoldAlgebra_semidirectBracket'`.
- Corollary `cor:poisson-specialization`: `isPoissonBracket_semidirectBracket_iff`,
  `isPoissonBracket_semidirectBracket_iff'`.
- Remark `rem:LV-poisson-claim`: `not_isPoissonBracket_semidirectBracket_polynomial`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped LieRinehartAlgebra

namespace Papers.arxiv_2608_12802

/-! ### 1. Bridge Between Bundled `LieRinehartStructure` and `LieRinehartAlgebra` -/

section Bridge

/-- Wrapper carrier equipping a bundled `S : LieRinehartStructure R A L` with Mathlib's
`LieRinehartAlgebra R A` typeclass hierarchy. -/
@[ext]
structure LieRinehartCarrier {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] (S : LieRinehartStructure R A L) where
  /-- Underlying element of `L`. -/
  toLie : L

namespace LieRinehartCarrier

section Instances

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] {S : LieRinehartStructure R A L}

theorem toLie_mk (x : L) : (⟨x⟩ : LieRinehartCarrier S).toLie = x := rfl

theorem mk_toLie (x : LieRinehartCarrier S) : (⟨x.toLie⟩ : LieRinehartCarrier S) = x := rfl

instance instAddCommGroup : AddCommGroup (LieRinehartCarrier S) where
  zero := ⟨0⟩
  add x y := ⟨x.toLie + y.toLie⟩
  neg x := ⟨-x.toLie⟩
  sub x y := ⟨x.toLie - y.toLie⟩
  nsmul n x := ⟨n • x.toLie⟩
  zsmul z x := ⟨z • x.toLie⟩
  add_assoc x y z := LieRinehartCarrier.ext (add_assoc x.toLie y.toLie z.toLie)
  zero_add x := LieRinehartCarrier.ext (zero_add x.toLie)
  add_zero x := LieRinehartCarrier.ext (add_zero x.toLie)
  neg_add_cancel x := LieRinehartCarrier.ext (neg_add_cancel x.toLie)
  add_comm x y := LieRinehartCarrier.ext (add_comm x.toLie y.toLie)
  sub_eq_add_neg x y := LieRinehartCarrier.ext (sub_eq_add_neg x.toLie y.toLie)
  nsmul_zero x := LieRinehartCarrier.ext (zero_smul ℕ x.toLie)
  nsmul_succ n x := LieRinehartCarrier.ext (succ_nsmul x.toLie n)
  zsmul_zero' x := LieRinehartCarrier.ext (zero_smul ℤ x.toLie)
  zsmul_succ' n x := LieRinehartCarrier.ext (SubNegMonoid.zsmul_succ' n x.toLie)
  zsmul_neg' n x := LieRinehartCarrier.ext (SubNegMonoid.zsmul_neg' n x.toLie)

@[simp, grind =]
theorem zero_toLie : (0 : LieRinehartCarrier S).toLie = 0 := rfl

@[simp, grind =]
theorem add_toLie (x y : LieRinehartCarrier S) : (x + y).toLie = x.toLie + y.toLie := rfl

@[simp, grind =]
theorem neg_toLie (x : LieRinehartCarrier S) : (-x).toLie = -x.toLie := rfl

@[simp, grind =]
theorem sub_toLie (x y : LieRinehartCarrier S) : (x - y).toLie = x.toLie - y.toLie := rfl

instance instModule {T : Type*} [CommRing T] [Module T L] :
    Module T (LieRinehartCarrier S) where
  smul t x := ⟨t • x.toLie⟩
  one_smul x := LieRinehartCarrier.ext (one_smul T x.toLie)
  mul_smul t₁ t₂ x := LieRinehartCarrier.ext (mul_smul t₁ t₂ x.toLie)
  smul_zero t := LieRinehartCarrier.ext (smul_zero t)
  smul_add t x y := LieRinehartCarrier.ext (smul_add t x.toLie y.toLie)
  add_smul t₁ t₂ x := LieRinehartCarrier.ext (add_smul t₁ t₂ x.toLie)
  zero_smul x := LieRinehartCarrier.ext (zero_smul T x.toLie)

@[simp, grind =]
theorem smul_toLie {T : Type*} [CommRing T] [Module T L]
    (t : T) (x : LieRinehartCarrier S) : (t • x).toLie = t • x.toLie := rfl

instance instIsScalarTower [IsScalarTower R A L] :
    IsScalarTower R A (LieRinehartCarrier S) :=
  ⟨fun r a x ↦ LieRinehartCarrier.ext (smul_assoc r a x.toLie)⟩

instance instLieRing : LieRing (LieRinehartCarrier S) where
  bracket x y := ⟨S.bracket x.toLie y.toLie⟩
  add_lie x y z := LieRinehartCarrier.ext <| by
    change S.bracket (x.toLie + y.toLie) z.toLie =
      S.bracket x.toLie z.toLie + S.bracket y.toLie z.toLie
    simp
  lie_add x y z := LieRinehartCarrier.ext <| by
    change S.bracket x.toLie (y.toLie + z.toLie) =
      S.bracket x.toLie y.toLie + S.bracket x.toLie z.toLie
    simp
  lie_self x := LieRinehartCarrier.ext (S.bracket_self x.toLie)
  leibniz_lie x y z := LieRinehartCarrier.ext (S.bracket_jacobi x.toLie y.toLie z.toLie)

@[simp, grind =]
theorem bracket_apply (x y : LieRinehartCarrier S) :
    ⁅x, y⁆ = (⟨S.bracket x.toLie y.toLie⟩ : LieRinehartCarrier S) := rfl

instance instLieAlgebra : LieAlgebra R (LieRinehartCarrier S) where
  lie_smul r x y := LieRinehartCarrier.ext ((S.bracket x.toLie).map_smul r y.toLie)

instance instLieRingModule : LieRingModule (LieRinehartCarrier S) A where
  bracket x a := S.anchor x.toLie a
  add_lie x y a := by
    change S.anchor (x.toLie + y.toLie) a = S.anchor x.toLie a + S.anchor y.toLie a
    simp
  lie_add x a b := map_add (S.anchor x.toLie) a b
  leibniz_lie x y a := by
    change S.anchor x.toLie (S.anchor y.toLie a) =
      S.anchor (S.bracket x.toLie y.toLie) a + S.anchor y.toLie (S.anchor x.toLie a)
    rw [S.anchor_bracket, Derivation.commutator_apply, sub_add_cancel]

@[simp, grind =]
theorem lie_apply (x : LieRinehartCarrier S) (a : A) : ⁅x, a⁆ = S.anchor x.toLie a := rfl

instance instLieModule [IsScalarTower R A L] : LieModule R (LieRinehartCarrier S) A where
  smul_lie r x a := by
    change S.anchor (r • x.toLie) a = r • S.anchor x.toLie a
    rw [← algebraMap_smul A r x.toLie, map_smul, smul_apply, algebraMap_smul]
  lie_smul r x a := (S.anchor x.toLie).map_smul r a

instance instLieRinehartRing : LieRinehartRing A (LieRinehartCarrier S) where
  lie_smul_eq_mul' a b x := by
    change S.anchor (a • x.toLie) b = a * S.anchor x.toLie b
    rw [map_smul, smul_apply, smul_eq_mul]
  leibniz_mul_right' x a b := by
    change S.anchor x.toLie (a * b) = a • S.anchor x.toLie b + S.anchor x.toLie a * b
    rw [(S.anchor x.toLie).leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
  leibniz_smul_right' x y a :=
    LieRinehartCarrier.ext (S.bracket_smul_right x.toLie y.toLie a)

instance instLieRinehartAlgebra [IsScalarTower R A L] :
    LieRinehartAlgebra R A (LieRinehartCarrier S) where

@[simp, grind =]
theorem anchor_apply [IsScalarTower R A L] (x : LieRinehartCarrier S) :
    LieRinehartAlgebra.anchor R A (LieRinehartCarrier S) x = S.anchor x.toLie := by
  ext a; rfl

variable (S) in
/-- Canonical `A`-linear equivalence `LieRinehartCarrier S ≃ₗ[A] L`. -/
def toLieEquiv : LieRinehartCarrier S ≃ₗ[A] L where
  toFun := toLie
  invFun := LieRinehartCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLieEquiv_apply (x : LieRinehartCarrier S) : toLieEquiv S x = x.toLie := rfl

@[simp, grind =]
theorem toLieEquiv_symm_apply (x : L) : (toLieEquiv S).symm x = ⟨x⟩ := rfl

variable (S) in
/-- Canonical `R`-linear equivalence `LieRinehartCarrier S ≃ₗ[R] L`. -/
def toLieEquivR : LieRinehartCarrier S ≃ₗ[R] L where
  toFun := toLie
  invFun := LieRinehartCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem toLieEquivR_apply (x : LieRinehartCarrier S) : toLieEquivR S x = x.toLie := rfl

@[simp, grind =]
theorem toLieEquivR_symm_apply (x : L) : (toLieEquivR S).symm x = ⟨x⟩ := rfl

end Instances

section Roundtrip

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
  [LieAlgebra R L] [LieRinehartAlgebra R A L]

/-- Canonical base-preserving Lie--Rinehart equivalence identifying
`LieRinehartCarrier (LieRinehartStructure.ofLieRinehartAlgebra R A L)` with `L`. -/
def equivOfLieRinehartAlgebra :
    LieRinehartCarrier (LieRinehartStructure.ofLieRinehartAlgebra R A L) ≃ₗ⁅
      (AlgEquiv.refl : A ≃ₐ[R] A)⁆ L where
  toFun := toLie
  invFun := LieRinehartCarrier.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl
  map_smul_apply' _ _ := rfl
  apply_lie' _ _ := rfl

@[simp, grind =]
theorem equivOfLieRinehartAlgebra_apply
    (x : LieRinehartCarrier (LieRinehartStructure.ofLieRinehartAlgebra R A L)) :
    equivOfLieRinehartAlgebra R A L x = x.toLie := rfl

@[simp, grind =]
theorem equivOfLieRinehartAlgebra_symm_apply (x : L) :
    (equivOfLieRinehartAlgebra R A L).symm x = ⟨x⟩ := rfl

end Roundtrip

end LieRinehartCarrier

end Bridge

/-! ### 2. Canonical Lie--Rinehart and $F$-Manifold Examples -/

section Examples

/-- Over any field `𝕜`, the derivation module `Derivation 𝕜 𝕜 𝕜` is subsingleton (zero). -/
instance subsingleton_derivation_field (𝕜 : Type*) [Field 𝕜] :
    Subsingleton (Derivation 𝕜 𝕜 𝕜) := by
  refine ⟨fun D₁ D₂ ↦ Derivation.ext fun x ↦ ?_⟩
  have hzero : ∀ D : Derivation 𝕜 𝕜 𝕜, D x = 0 := fun D ↦ by
    calc D x = D (x • (1 : 𝕜)) := by rw [smul_eq_mul, mul_one]
      _ = x • D 1 := D.map_smul x 1
      _ = 0 := by rw [D.map_one_eq_zero, smul_zero]
  rw [hzero D₁, hzero D₂]

/-- Every Lie--Rinehart algebra over a field `𝕜` (with base algebra `𝕜`) has zero anchor. -/
theorem anchor_trivial_eq_zero' (𝕜 L : Type*) [Field 𝕜] [LieRing L] [LieAlgebra 𝕜 L]
    [LieRingModule L 𝕜] [LieRinehartRing 𝕜 L] [LieRinehartAlgebra 𝕜 𝕜 L]
    (u : L) : LieRinehartAlgebra.anchor 𝕜 𝕜 L u = 0 :=
  Subsingleton.elim _ 0

/-- Every bundled `LieRinehartStructure 𝕜 𝕜 L` over a field `𝕜` has zero anchor. -/
theorem anchor_eq_zero_of_field (𝕜 L : Type*) [Field 𝕜] [AddCommGroup L] [Module 𝕜 L]
    (S : LieRinehartStructure 𝕜 𝕜 L) : S.anchor = 0 := by
  ext u x
  exact congrArg (fun D : Derivation 𝕜 𝕜 𝕜 ↦ D x) (Subsingleton.elim (S.anchor u) 0)

/-- For any commutative `R`-algebra `A`, the anchor of `Derivation R A A` is the identity
Lie--Rinehart morphism. -/
theorem anchor_derivation_eq_id (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :
    LieRinehartAlgebra.anchor R A (Derivation R A A) = LieRinehartAlgebra.Hom.id :=
  LieRinehartAlgebra.anchor_derivation

/-- If a Lie--Rinehart structure has zero anchor, its bracket is `A`-linear in the right slot. -/
theorem lie_smul_of_anchor_eq_zero {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] (S : LieRinehartStructure R A L)
    (h0 : S.anchor = 0) (a : A) (X Y : L) :
    S.bracket X (a • Y) = a • S.bracket X Y := by
  rw [S.bracket_smul_right, h0, LinearMap.zero_apply]; simp

/-- For a faithful `A`-module `L`, vanishing of the anchor is equivalent to `A`-linearity of the
Lie bracket in its second argument. -/
theorem anchor_eq_zero_iff_lie_smul {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [FaithfulSMul A L]
    (S : LieRinehartStructure R A L) :
    S.anchor = 0 ↔ ∀ (a : A) (X Y : L), S.bracket X (a • Y) = a • S.bracket X Y := by
  refine ⟨lie_smul_of_anchor_eq_zero S, fun h ↦ ?_⟩
  ext X a
  apply eq_of_smul_eq_smul (α := L)
  intro Y
  have hXY := h a X Y
  rw [S.bracket_smul_right, add_eq_left] at hXY
  simp [hXY]

/-- A zero-anchor Lie--Rinehart algebra is a Lie `A`-algebra. -/
@[instance_reducible]
def lieAlgebraOfAnchorEqZero {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] (S : LieRinehartStructure R A L)
    (h0 : S.anchor = 0) : LieAlgebra A (LieRinehartCarrier S) where
  lie_smul a X Y := LieRinehartCarrier.ext (lie_smul_of_anchor_eq_zero S h0 a X.toLie Y.toLie)

/-- The cotangent Lie--Rinehart anchor on Kähler differentials of a Poisson algebra evaluates on
exact differentials as `π♯(df)(g) = {f, g}`. -/
theorem cotangentLieRinehart_anchor_D {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (f g : A) :
    LieRinehartAlgebra.anchor R A hB.CotangentLieRinehart
      (hB.toCotangentLieRinehart (KaehlerDifferential.D R A f)) g = B f g := by
  rw [hB.anchor_cotangentLieRinehart_apply, hB.toCotangentLieRinehart.symm_apply_apply,
    hB.cotangentAnchor_D, hB.hamiltonianDerivation_apply]

/-- The Koszul bracket on Kähler differentials of a Poisson algebra satisfies
`[df, dg]_π = d{f, g}`. -/
theorem cotangentLieRinehart_bracket_D_D {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (f g : A) :
    ⁅hB.toCotangentLieRinehart (KaehlerDifferential.D R A f),
      hB.toCotangentLieRinehart (KaehlerDifferential.D R A g)⁆ =
      hB.toCotangentLieRinehart (KaehlerDifferential.D R A (B f g)) :=
  hB.lie_toCotangentLieRinehart_D f g

/-- Every Poisson algebra is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_of_isPoissonBracket {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) :
    B.IsFManifoldAlgebra :=
  hB.isFManifoldAlgebra

/-- In any Poisson algebra, the Leibnizator vanishes identically. -/
theorem hertlingManinDefect_eq_zero_of_isPoissonBracket {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {B : A →ₗ[R] A →ₗ[R] A} (hB : B.IsPoissonBracket) (x y z : A) :
    B.hertlingManinDefect x y z = 0 :=
  hB.hertlingManinDefect_eq_zero x y z

end Examples

/-! ### 3. Direct-Sum Commutative Algebra Carrier `FManifoldCarrier` -/

/-- Direct-sum commutative algebra carrier `A ⊕ L` equipped with the square-zero multiplication
`(a + X) * (b + Y) = a * b + (a • Y + b • X)`. -/
@[ext]
structure FManifoldCarrier (A L : Type*) where
  /-- Base algebra component. -/
  fst : A
  /-- Module component. -/
  snd : L

namespace FManifoldCarrier

section Additive

variable {A L : Type*} [AddCommGroup A] [AddCommGroup L]

instance instAddCommGroup : AddCommGroup (FManifoldCarrier A L) where
  zero := ⟨0, 0⟩
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  neg x := ⟨-x.fst, -x.snd⟩
  sub x y := ⟨x.fst - y.fst, x.snd - y.snd⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul z x := ⟨z • x.fst, z • x.snd⟩
  add_assoc x y z := FManifoldCarrier.ext (add_assoc x.fst y.fst z.fst)
    (add_assoc x.snd y.snd z.snd)
  zero_add x := FManifoldCarrier.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := FManifoldCarrier.ext (add_zero x.fst) (add_zero x.snd)
  neg_add_cancel x := FManifoldCarrier.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)
  add_comm x y := FManifoldCarrier.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)
  sub_eq_add_neg x y := FManifoldCarrier.ext (sub_eq_add_neg x.fst y.fst)
    (sub_eq_add_neg x.snd y.snd)
  nsmul_zero x := FManifoldCarrier.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := FManifoldCarrier.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  zsmul_zero' x := FManifoldCarrier.ext (zero_smul ℤ x.fst) (zero_smul ℤ x.snd)
  zsmul_succ' n x := FManifoldCarrier.ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := FManifoldCarrier.ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd)

@[simp, grind =]
theorem zero_fst : (0 : FManifoldCarrier A L).fst = 0 := rfl

@[simp, grind =]
theorem zero_snd : (0 : FManifoldCarrier A L).snd = 0 := rfl

@[simp, grind =]
theorem add_fst (x y : FManifoldCarrier A L) : (x + y).fst = x.fst + y.fst := rfl

@[simp, grind =]
theorem add_snd (x y : FManifoldCarrier A L) : (x + y).snd = x.snd + y.snd := rfl

@[simp, grind =]
theorem neg_fst (x : FManifoldCarrier A L) : (-x).fst = -x.fst := rfl

@[simp, grind =]
theorem neg_snd (x : FManifoldCarrier A L) : (-x).snd = -x.snd := rfl

@[simp, grind =]
theorem sub_fst (x y : FManifoldCarrier A L) : (x - y).fst = x.fst - y.fst := rfl

@[simp, grind =]
theorem sub_snd (x y : FManifoldCarrier A L) : (x - y).snd = x.snd - y.snd := rfl

end Additive

section RingAndAlgebra

variable {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]

instance instCommRing : CommRing (FManifoldCarrier A L) where
  one := ⟨1, 0⟩
  mul x y := ⟨x.fst * y.fst, x.fst • y.snd + y.fst • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast z := ⟨z, 0⟩
  left_distrib x y z := FManifoldCarrier.ext (mul_add x.fst y.fst z.fst) <| by
    change x.fst • (y.snd + z.snd) + (y.fst + z.fst) • x.snd =
      (x.fst • y.snd + y.fst • x.snd) + (x.fst • z.snd + z.fst • x.snd)
    rw [smul_add, add_smul]; abel
  right_distrib x y z := FManifoldCarrier.ext (add_mul x.fst y.fst z.fst) <| by
    change (x.fst + y.fst) • z.snd + z.fst • (x.snd + y.snd) =
      (x.fst • z.snd + z.fst • x.snd) + (y.fst • z.snd + z.fst • y.snd)
    rw [add_smul, smul_add]; abel
  zero_mul x := FManifoldCarrier.ext (zero_mul x.fst) <| by
    change (0 : A) • x.snd + x.fst • (0 : L) = 0
    rw [zero_smul, smul_zero, add_zero]
  mul_zero x := FManifoldCarrier.ext (mul_zero x.fst) <| by
    change x.fst • (0 : L) + (0 : A) • x.snd = 0
    rw [smul_zero, zero_smul, add_zero]
  mul_assoc x y z := FManifoldCarrier.ext (mul_assoc x.fst y.fst z.fst) <| by
    change (x.fst * y.fst) • z.snd + z.fst • (x.fst • y.snd + y.fst • x.snd) =
      x.fst • (y.fst • z.snd + z.fst • y.snd) + (y.fst * z.fst) • x.snd
    rw [smul_add, smul_add, mul_smul, mul_smul, smul_comm z.fst x.fst, smul_comm z.fst y.fst]
    abel
  one_mul x := FManifoldCarrier.ext (one_mul x.fst) <| by
    change (1 : A) • x.snd + x.fst • (0 : L) = x.snd
    rw [one_smul, smul_zero, add_zero]
  mul_one x := FManifoldCarrier.ext (mul_one x.fst) <| by
    change x.fst • (0 : L) + (1 : A) • x.snd = x.snd
    rw [smul_zero, one_smul, zero_add]
  mul_comm x y := FManifoldCarrier.ext (mul_comm x.fst y.fst) <| by
    change x.fst • y.snd + y.fst • x.snd = y.fst • x.snd + x.fst • y.snd
    exact add_comm _ _
  natCast_zero := FManifoldCarrier.ext Nat.cast_zero rfl
  natCast_succ n := FManifoldCarrier.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := FManifoldCarrier.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := FManifoldCarrier.ext (Int.cast_negSucc n) neg_zero.symm

@[simp, grind =]
theorem one_fst : (1 : FManifoldCarrier A L).fst = 1 := rfl

@[simp, grind =]
theorem one_snd : (1 : FManifoldCarrier A L).snd = 0 := rfl

@[simp, grind =]
theorem mul_fst (x y : FManifoldCarrier A L) : (x * y).fst = x.fst * y.fst := rfl

@[simp, grind =]
theorem mul_snd (x y : FManifoldCarrier A L) :
    (x * y).snd = x.fst • y.snd + y.fst • x.snd := rfl

instance instAlgebra {T : Type*} [CommRing T] [Algebra T A]
    [Module T L] [IsScalarTower T A L] :
    Algebra T (FManifoldCarrier A L) where
  smul t x := ⟨t • x.fst, t • x.snd⟩
  algebraMap :=
    { toFun := fun t ↦ ⟨algebraMap T A t, 0⟩
      map_one' := FManifoldCarrier.ext (map_one _) rfl
      map_mul' := fun t₁ t₂ ↦ FManifoldCarrier.ext (map_mul _ _ _) <| by
        change (0 : L) = algebraMap T A t₁ • (0 : L) + algebraMap T A t₂ • (0 : L)
        rw [smul_zero, smul_zero, add_zero]
      map_zero' := FManifoldCarrier.ext (map_zero _) rfl
      map_add' := fun t₁ t₂ ↦ FManifoldCarrier.ext (map_add _ _ _) (add_zero 0).symm }
  commutes' t x := mul_comm _ _
  smul_def' t x := FManifoldCarrier.ext (Algebra.smul_def _ _) <| by
    change t • x.snd = algebraMap T A t • x.snd + x.fst • (0 : L)
    rw [smul_zero, add_zero, algebraMap_smul]

@[simp, grind =]
theorem smul_fst {R : Type*} [CommRing R] [Algebra R A] [Module R L] [IsScalarTower R A L]
    (r : R) (x : FManifoldCarrier A L) : (r • x).fst = r • x.fst := rfl

@[simp, grind =]
theorem smul_snd {R : Type*} [CommRing R] [Algebra R A] [Module R L] [IsScalarTower R A L]
    (r : R) (x : FManifoldCarrier A L) : (r • x).snd = r • x.snd := rfl

@[simp, grind =]
theorem algebraMap_apply (R : Type*) [CommRing R] [Algebra R A] [Module R L]
    [IsScalarTower R A L] (r : R) :
    algebraMap R (FManifoldCarrier A L) r = ⟨algebraMap R A r, 0⟩ := rfl

instance instIsScalarTower {R : Type*} [CommRing R] [Algebra R A]
    [Module R L] [IsScalarTower R A L] :
    IsScalarTower R A (FManifoldCarrier A L) :=
  ⟨fun r a x ↦ FManifoldCarrier.ext (smul_assoc r a x.fst) (smul_assoc r a x.snd)⟩

end RingAndAlgebra

section Embeddings

variable (R A L : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- Canonical `R`-algebra embedding `a ↦ ⟨a, 0⟩` of `A` into `FManifoldCarrier A L`. -/
def inlAlgHom : A →ₐ[R] FManifoldCarrier A L where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' _ _ := FManifoldCarrier.ext rfl (by simp)
  map_zero' := rfl
  map_add' _ _ := FManifoldCarrier.ext rfl (add_zero 0).symm
  commutes' _ := rfl

variable {R A L}

theorem inlAlgHom_apply (a : A) : inlAlgHom R A L a = ⟨a, 0⟩ := rfl

@[simp, grind =]
theorem inlAlgHom_fst (a : A) : (inlAlgHom R A L a).fst = a := rfl

@[simp, grind =]
theorem inlAlgHom_snd (a : A) : (inlAlgHom R A L a).snd = 0 := rfl

variable (A L) in
/-- Canonical `A`-linear embedding `X ↦ ⟨0, X⟩` of `L` into `FManifoldCarrier A L`. -/
def inrLinearMap : L →ₗ[A] FManifoldCarrier A L where
  toFun X := ⟨0, X⟩
  map_add' _ _ := FManifoldCarrier.ext (add_zero 0).symm rfl
  map_smul' a _ := FManifoldCarrier.ext (mul_zero a).symm rfl

theorem inrLinearMap_apply (X : L) : inrLinearMap A L X = ⟨0, X⟩ := rfl

@[simp, grind =]
theorem inrLinearMap_fst (X : L) : (inrLinearMap A L X).fst = 0 := rfl

@[simp, grind =]
theorem inrLinearMap_snd (X : L) : (inrLinearMap A L X).snd = X := rfl

@[simp, grind =]
theorem inr_mul_inr (X Y : L) :
    inrLinearMap A L X * inrLinearMap A L Y = 0 :=
  FManifoldCarrier.ext (mul_zero 0) (by simp)

@[simp, grind =]
theorem inl_mul_inr (a : A) (X : L) :
    inlAlgHom R A L a * inrLinearMap A L X = inrLinearMap A L (a • X) :=
  FManifoldCarrier.ext (mul_zero a) (by simp)

@[simp, grind =]
theorem inr_mul_inl (X : L) (a : A) :
    inrLinearMap A L X * inlAlgHom R A L a = inrLinearMap A L (a • X) :=
  FManifoldCarrier.ext (zero_mul a) (by simp)

theorem mk_eq_inl_add_inr (a : A) (X : L) :
    (⟨a, X⟩ : FManifoldCarrier A L) = inlAlgHom R A L a + inrLinearMap A L X :=
  FManifoldCarrier.ext (add_zero a).symm (zero_add X).symm

end Embeddings

section TrivSqZeroExtEquiv

/-- Local opposite-module structure on `L` induced by commutativity of `A`. -/
local instance instModuleOpposite (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    Module Aᵐᵒᵖ L where
  smul a x := a.unop • x
  one_smul x := one_smul A x
  mul_smul a b x := by
    change (a * b).unop • x = a.unop • (b.unop • x)
    rw [MulOpposite.unop_mul, mul_comm, mul_smul]
  smul_zero a := smul_zero a.unop
  smul_add a x y := smul_add a.unop x y
  add_smul a b x := add_smul a.unop b.unop x
  zero_smul x := zero_smul A x

/-- Local central-scalar compatibility for the opposite action on `L`. -/
local instance instIsCentralScalar (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    IsCentralScalar A L where
  op_smul_eq_smul _ _ := rfl

/-- Canonical `A`-algebra isomorphism identifying `FManifoldCarrier A L` with
`TrivSqZeroExt A L`. -/
def trivSqZeroExtAlgEquiv (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    FManifoldCarrier A L ≃ₐ[A] TrivSqZeroExt A L where
  toFun x := TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd
  invFun y := ⟨y.fst, y.snd⟩
  left_inv x := FManifoldCarrier.ext (by simp) (by simp)
  right_inv y := TrivSqZeroExt.inl_fst_add_inr_snd_eq y
  map_mul' x₁ x₂ := by
    ext
    · simp
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_inr, zero_add, mul_snd]
      rfl
  map_add' x₁ x₂ := by
    ext <;> simp
  commutes' a := by
    ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl]

@[simp, grind =]
theorem trivSqZeroExtAlgEquiv_apply (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (x : FManifoldCarrier A L) :
    trivSqZeroExtAlgEquiv A L x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := rfl

@[simp, grind =]
theorem trivSqZeroExtAlgEquiv_symm_apply (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (y : TrivSqZeroExt A L) :
    (trivSqZeroExtAlgEquiv A L).symm y = ⟨y.fst, y.snd⟩ := rfl

end TrivSqZeroExtEquiv

end FManifoldCarrier

/-! ### 4. Semidirect Lie Bracket, Leibnizator Formula, and $F$-Manifold Theorem -/

section SemidirectBracket

variable {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]

/-- Semidirect Lie bracket on `FManifoldCarrier A L` determined by a Lie--Rinehart structure
`S : LieRinehartStructure R A L`:
`[⟨a, X⟩, ⟨b, Y⟩] = ⟨S.anchor X b - S.anchor Y a, S.bracket X Y⟩`. -/
def semidirectBracket (S : LieRinehartStructure R A L) :
    FManifoldCarrier A L →ₗ[R] FManifoldCarrier A L →ₗ[R] FManifoldCarrier A L where
  toFun x :=
    { toFun := fun y ↦ ⟨S.anchor x.snd y.fst - S.anchor y.snd x.fst, S.bracket x.snd y.snd⟩
      map_add' := fun y₁ y₂ ↦ FManifoldCarrier.ext
        (by simp only [FManifoldCarrier.add_fst, FManifoldCarrier.add_snd, map_add,
          add_apply]; abel)
        (by simp)
      map_smul' := fun r y ↦ FManifoldCarrier.ext
        (by
          simp only [FManifoldCarrier.smul_fst, FManifoldCarrier.smul_snd, RingHom.id_apply,
            Derivation.map_smul]
          rw [← algebraMap_smul A r y.snd, map_smul, smul_apply, algebraMap_smul, smul_sub])
        (by simp) }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ FManifoldCarrier.ext
    (by simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      FManifoldCarrier.add_fst, FManifoldCarrier.add_snd, map_add, add_apply]; abel)
    (by simp)
  map_smul' r x := LinearMap.ext fun y ↦ FManifoldCarrier.ext
    (by
      simp only [LinearMap.smul_apply, RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk,
        FManifoldCarrier.smul_fst, FManifoldCarrier.smul_snd, Derivation.map_smul]
      rw [← algebraMap_smul A r x.snd, map_smul, smul_apply, algebraMap_smul, smul_sub])
    (by simp)

theorem semidirectBracket_def (S : LieRinehartStructure R A L)
    (x y : FManifoldCarrier A L) :
    semidirectBracket S x y =
      ⟨S.anchor x.snd y.fst - S.anchor y.snd x.fst, S.bracket x.snd y.snd⟩ := rfl

@[simp, grind =]
theorem semidirectBracket_mk (S : LieRinehartStructure R A L)
    (a b : A) (X Y : L) :
    semidirectBracket S ⟨a, X⟩ ⟨b, Y⟩ =
      ⟨S.anchor X b - S.anchor Y a, S.bracket X Y⟩ := rfl

@[simp, grind =]
theorem semidirectBracket_fst (S : LieRinehartStructure R A L)
    (x y : FManifoldCarrier A L) :
    (semidirectBracket S x y).fst = S.anchor x.snd y.fst - S.anchor y.snd x.fst := rfl

@[simp, grind =]
theorem semidirectBracket_snd (S : LieRinehartStructure R A L)
    (x y : FManifoldCarrier A L) :
    (semidirectBracket S x y).snd = S.bracket x.snd y.snd := rfl

@[simp, grind =]
theorem semidirectBracket_inl_inl (S : LieRinehartStructure R A L) (a b : A) :
    semidirectBracket S (FManifoldCarrier.inlAlgHom R A L a)
      (FManifoldCarrier.inlAlgHom R A L b) = 0 :=
  FManifoldCarrier.ext (by simp) (by simp)

@[simp, grind =]
theorem semidirectBracket_inr_inl (S : LieRinehartStructure R A L) (X : L) (a : A) :
    semidirectBracket S (FManifoldCarrier.inrLinearMap A L X)
      (FManifoldCarrier.inlAlgHom R A L a) =
      FManifoldCarrier.inlAlgHom R A L (S.anchor X a) :=
  FManifoldCarrier.ext (by simp) (by simp)

@[simp, grind =]
theorem semidirectBracket_inl_inr (S : LieRinehartStructure R A L) (a : A) (X : L) :
    semidirectBracket S (FManifoldCarrier.inlAlgHom R A L a)
      (FManifoldCarrier.inrLinearMap A L X) =
      -FManifoldCarrier.inlAlgHom R A L (S.anchor X a) :=
  FManifoldCarrier.ext (by simp) (by simp)

@[simp, grind =]
theorem semidirectBracket_inr_inr (S : LieRinehartStructure R A L) (X Y : L) :
    semidirectBracket S (FManifoldCarrier.inrLinearMap A L X)
      (FManifoldCarrier.inrLinearMap A L Y) =
      FManifoldCarrier.inrLinearMap A L (S.bracket X Y) :=
  FManifoldCarrier.ext (by simp) (by simp)

/-- Closed formula for the Leibnizator (Hertling--Manin defect tensor) of `semidirectBracket S`:
`P_{a+X}(b+Y, c+Z) = ⟨0, S.anchor Y a • Z + S.anchor Z a • Y⟩`. -/
theorem leibnizator_formula (S : LieRinehartStructure R A L)
    (a b c : A) (X Y Z : L) :
    LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a, X⟩ ⟨b, Y⟩ ⟨c, Z⟩ =
      ⟨0, S.anchor Y a • Z + S.anchor Z a • Y⟩ := by
  rw [LinearMap.hertlingManinDefect_apply]
  refine FManifoldCarrier.ext ?_ ?_
  · simp only [FManifoldCarrier.sub_fst, FManifoldCarrier.mul_fst, FManifoldCarrier.mul_snd,
      semidirectBracket_fst, map_add, map_smul, add_apply, smul_apply, Derivation.leibniz,
      smul_eq_mul]
    ring
  · simp only [FManifoldCarrier.sub_snd, FManifoldCarrier.mul_snd, semidirectBracket_snd,
      semidirectBracket_fst, map_add, S.bracket_smul_right, sub_smul]
    abel

/-- Pointwise Leibnizator formula on arbitrary elements of `FManifoldCarrier A L`. -/
theorem leibnizator_formula_apply (S : LieRinehartStructure R A L)
    (x y z : FManifoldCarrier A L) :
    LinearMap.hertlingManinDefect (semidirectBracket S) x y z =
      ⟨0, S.anchor y.snd x.fst • z.snd + S.anchor z.snd x.fst • y.snd⟩ :=
  leibnizator_formula S x.fst y.fst z.fst x.snd y.snd z.snd

private lemma isLieBracket_semidirectBracket (S : LieRinehartStructure R A L) :
    (semidirectBracket S).IsLieBracket := by
  refine ⟨fun x ↦ FManifoldCarrier.ext (sub_self _) (S.bracket_self x.snd), fun x y z ↦ ?_⟩
  refine FManifoldCarrier.ext ?_ ?_
  · simp only [LinearMap.cyclicSum_apply, FManifoldCarrier.add_fst, FManifoldCarrier.zero_fst,
      semidirectBracket_fst, semidirectBracket_snd, map_sub, S.anchor_bracket,
      Derivation.commutator_apply]
    abel
  · simp only [LinearMap.cyclicSum_apply, FManifoldCarrier.add_snd, FManifoldCarrier.zero_snd,
      semidirectBracket_snd]
    have hjac := S.bracket_jacobi x.snd y.snd z.snd
    rw [S.bracket_skew z.snd (S.bracket x.snd y.snd),
      S.bracket_skew z.snd x.snd, map_neg] at hjac
    rw [hjac]
    abel

/-- For every Lie--Rinehart structure `S`, `FManifoldCarrier A L` with `semidirectBracket S`
is an $F$-manifold algebra. -/
theorem isFManifoldAlgebra_semidirectBracket (S : LieRinehartStructure R A L) :
    (semidirectBracket S).IsFManifoldAlgebra := by
  refine ⟨isLieBracket_semidirectBracket S, fun x y z w ↦ ?_⟩
  rw [leibnizator_formula_apply, leibnizator_formula_apply, leibnizator_formula_apply]
  refine FManifoldCarrier.ext ?_ ?_
  · simp
  · simp only [FManifoldCarrier.mul_fst, FManifoldCarrier.add_snd, FManifoldCarrier.mul_snd,
      zero_smul, add_zero, Derivation.leibniz, smul_eq_mul, add_smul, smul_add, mul_smul]
    abel

/-- The associated $F$-manifold algebra `(FManifoldCarrier A L, *, semidirectBracket S)` is a
Poisson algebra if and only if `S.anchor Y a • Z + S.anchor Z a • Y = 0` for all `a : A` and
`Y, Z : L`. -/
theorem isPoissonBracket_semidirectBracket_iff (S : LieRinehartStructure R A L) :
    (semidirectBracket S).IsPoissonBracket ↔
      ∀ (a : A) (Y Z : L), S.anchor Y a • Z + S.anchor Z a • Y = 0 := by
  refine ⟨fun hP a Y Z ↦ ?_, fun h ↦ ?_⟩
  · have hdef := hP.hertlingManinDefect_eq_zero ⟨a, 0⟩ ⟨0, Y⟩ ⟨0, Z⟩
    rw [leibnizator_formula] at hdef
    exact congrArg FManifoldCarrier.snd hdef
  · have hLie := (isFManifoldAlgebra_semidirectBracket S).1
    rw [LinearMap.isPoissonBracket_iff]
    refine ⟨hLie.1, hLie.2, (LinearMap.hertlingManinDefect_eq_zero_iff _).mp fun x y z ↦ ?_⟩
    rw [leibnizator_formula_apply, h x.fst y.snd z.snd]
    rfl

end SemidirectBracket

section TypeclassSemidirect

/-- Typeclass version of `isFManifoldAlgebra_semidirectBracket` for `[LieRinehartAlgebra R A L]`. -/
theorem isFManifoldAlgebra_semidirectBracket' {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieAlgebra R L] [LieRinehartAlgebra R A L] :
    (semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra R A L)).IsFManifoldAlgebra :=
  isFManifoldAlgebra_semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra R A L)

/-- Typeclass version of `isPoissonBracket_semidirectBracket_iff` for
`[LieRinehartAlgebra R A L]`. -/
theorem isPoissonBracket_semidirectBracket_iff' {R A L : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieAlgebra R L] [LieRinehartAlgebra R A L] :
    (semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra R A L)).IsPoissonBracket ↔
      ∀ (a : A) (Y Z : L), ⁅Y, a⁆ • Z + ⁅Z, a⁆ • Y = 0 := by
  simpa using isPoissonBracket_semidirectBracket_iff
    (LieRinehartStructure.ofLieRinehartAlgebra R A L)

/-- Over any characteristic-zero field `𝕜`, the direct sum `𝕜[X] ⊕ Der_𝕜(𝕜[X])` is an
$F$-manifold algebra whose semidirect bracket is not a Poisson bracket. -/
theorem not_isPoissonBracket_semidirectBracket_polynomial (𝕜 : Type*) [Field 𝕜] [CharZero 𝕜] :
    (semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra 𝕜 (Polynomial 𝕜)
        (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)))).IsFManifoldAlgebra ∧
      ¬ (semidirectBracket (LieRinehartStructure.ofLieRinehartAlgebra 𝕜 (Polynomial 𝕜)
        (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)))).IsPoissonBracket := by
  refine ⟨isFManifoldAlgebra_semidirectBracket', fun hP ↦ ?_⟩
  have hcond := (isPoissonBracket_semidirectBracket_iff
    (LieRinehartStructure.ofLieRinehartAlgebra 𝕜 (Polynomial 𝕜)
      (Derivation 𝕜 (Polynomial 𝕜) (Polynomial 𝕜)))).mp hP
    Polynomial.X Polynomial.derivative' Polynomial.derivative'
  have heval := Derivation.congr_fun hcond Polynomial.X
  change ((Polynomial.derivative Polynomial.X : Polynomial 𝕜) * Polynomial.derivative Polynomial.X +
      (Polynomial.derivative Polynomial.X : Polynomial 𝕜) * Polynomial.derivative Polynomial.X) =
      0 at heval
  rw [Polynomial.derivative_X, mul_one, one_add_one_eq_two] at heval
  exact (two_ne_zero : (2 : Polynomial 𝕜) ≠ 0) heval

end TypeclassSemidirect

end Papers.arxiv_2608_12802
