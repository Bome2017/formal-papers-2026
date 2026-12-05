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

public import PaperLib.Algebra.QuantizationMomentumMap.PoissonAlgebra
public import PaperLib.Algebra.TransposedPoisson.SchoutenRinehart
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Grading

/-!
# Linear Poisson Bracket on Symmetric Algebras of Lie–Rinehart Algebras

This module formalizes the canonical linear Poisson bracket on the symmetric algebra
`SymmetricAlgebra A L` of a Lie–Rinehart algebra `(A, L)` over a commutative ring `R`, together with
its degree-`-1` grading law, the positive-degree ideal `I` and its powers `I^n`, the coisotropic
property of `I`, the Lie–Rinehart differential `d_L`, and the degree-`-1` contraction maps `j_n`.

## Main declarations

- `Papers.arxiv_2608_12802.mkDerivationOverBase`,
  `Papers.arxiv_2608_12802.symmAlg_derivation_ext`: universal derivation builder on
  `SymmetricAlgebra A L` extending a base derivation `δ : Derivation R A M` and an `R`-linear map
  `φ : L →ₗ[R] M` compatible with the `A`-module action, plus generator extensionality.
- `Papers.arxiv_2608_12802.linearPoissonBracket`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_def`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_algebraMap_algebraMap`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_ι_algebraMap`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_algebraMap_ι`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_ι_ι`,
  `Papers.arxiv_2608_12802.isPoissonBracket_linearPoissonBracket`,
  `Papers.arxiv_2608_12802.isPoissonBracket_linearPoissonBracket'`,
  `Papers.arxiv_2608_12802.eq_linearPoissonBracket_of_generators`: existence and uniqueness of
  the canonical linear Poisson bracket on `SymmetricAlgebra A L`.
- `Papers.arxiv_2608_12802.symmHomogeneousInt`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_mem_symmHomogeneousInt`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_mem_homogeneousSubmodule`,
  `Papers.arxiv_2608_12802.linearPoissonBracket_zero_zero`: degree-`-1` homogeneity of the
  linear Poisson bracket.
- `Papers.arxiv_2608_12802.posDegIdeal`, `Papers.arxiv_2608_12802.posDegIdeal_eq_span_ι`,
  `Papers.arxiv_2608_12802.mem_posDegIdeal_pow_iff_decompose`,
  `Papers.arxiv_2608_12802.homogeneousSubmodule_le_posDegIdeal_pow`,
  `Papers.arxiv_2608_12802.posDegIdeal_pow_eq_iSup`,
  `Papers.arxiv_2608_12802.isCoisotropicIdeal_posDegIdeal`: the positive-degree ideal `I`, its
  powers `I^n`, and coisotropicity of `I`.
- `Papers.arxiv_2608_12802.lieRinehartDiff`, `Papers.arxiv_2608_12802.lieRinehartDiff_apply`,
  `Papers.arxiv_2608_12802.lieRinehartDiff_mul`, `Papers.arxiv_2608_12802.contractionMap`,
  `Papers.arxiv_2608_12802.coe_contractionMap_apply`,
  `Papers.arxiv_2608_12802.contractionMap_prod`: the Lie–Rinehart differential on `A` and
  contraction maps on homogeneous components of `SymmetricAlgebra A L`.

## Source correspondence

From `From_Lie-Rinehart_Algebras_to_F-Manifold_Algebras_final.tex`
(arXiv:2608.12802v1):
- `\label{prop:linear-poisson-prelim}`: `linearPoissonBracket`,
  `linearPoissonBracket_algebraMap_algebraMap`, `linearPoissonBracket_ι_algebraMap`,
  `linearPoissonBracket_algebraMap_ι`, `linearPoissonBracket_ι_ι`,
  `isPoissonBracket_linearPoissonBracket`, `isPoissonBracket_linearPoissonBracket'`,
  `eq_linearPoissonBracket_of_generators`, `symmHomogeneousInt`,
  `linearPoissonBracket_mem_symmHomogeneousInt`, `linearPoissonBracket_mem_homogeneousSubmodule`,
  `linearPoissonBracket_zero_zero`.
- `\label{rem:coisotropic-not-poisson}` and positive-degree ideal powers:
  `posDegIdeal`, `posDegIdeal_eq_span_ι`, `mem_posDegIdeal_pow_iff_decompose`,
  `homogeneousSubmodule_le_posDegIdeal_pow`, `posDegIdeal_pow_eq_iSup`,
  `isCoisotropicIdeal_posDegIdeal`.
- `\label{eq:jn-map}` and Lie–Rinehart differential:
  `lieRinehartDiff`, `lieRinehartDiff_apply`, `lieRinehartDiff_mul`,
  `contractionMap`, `coe_contractionMap_apply`, `contractionMap_prod`.

## Formalization Notes

None.
-/

public section

open scoped DirectSum

namespace Papers.arxiv_2608_12802

/-! ### 1. Derivations on `SymmetricAlgebra A L` over the base algebra `A` -/

section DerivationBuilder

@[ext]
private structure DerivJet (S M : Type*) where
  fst : S
  snd : M

private def derivJetEquiv (S M : Type*) : DerivJet S M ≃ TrivSqZeroExt S M where
  toFun x := (x.fst, x.snd)
  invFun x := ⟨x.fst, x.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl

private instance instAddCommGroupDerivJet (S M : Type*) [AddCommGroup S] [AddCommGroup M] :
    AddCommGroup (DerivJet S M) :=
  (derivJetEquiv S M).addCommGroup

private instance instCommRingDerivJet (S M : Type*) [CommRing S] [AddCommGroup M]
    [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M] :
    CommRing (DerivJet S M) :=
  (derivJetEquiv S M).commRing

private lemma derivJet_one_eq {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M] :
    (1 : DerivJet S M) = ⟨1, 0⟩ :=
  rfl

private lemma derivJet_zero_eq {S M : Type*} [AddCommGroup S] [AddCommGroup M] :
    (0 : DerivJet S M) = ⟨0, 0⟩ :=
  rfl

private lemma derivJet_add_eq {S M : Type*} [AddCommGroup S] [AddCommGroup M]
    (s₁ s₂ : S) (m₁ m₂ : M) :
    (⟨s₁, m₁⟩ + ⟨s₂, m₂⟩ : DerivJet S M) = ⟨s₁ + s₂, m₁ + m₂⟩ :=
  rfl

private lemma derivJet_mul_eq {S M : Type*} [CommRing S] [AddCommGroup M]
    [Module S M] [Module Sᵐᵒᵖ M] [IsCentralScalar S M]
    (s₁ s₂ : S) (m₁ m₂ : M) :
    (⟨s₁, m₁⟩ * ⟨s₂, m₂⟩ : DerivJet S M) =
      ⟨s₁ * s₂, s₁ • m₂ + MulOpposite.op s₂ • m₁⟩ :=
  rfl

/-- Two `R`-derivations from `SymmetricAlgebra A L` into a `SymmetricAlgebra A L`-module `M`
agree if and only if they agree on base scalars `algebraMap A _ a` and module generators
`SymmetricAlgebra.ι A L X`. -/
theorem symmAlg_derivation_ext
    {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    [AddCommGroup M] [Module R M] [Module (SymmetricAlgebra A L) M]
    (D₁ D₂ : Derivation R (SymmetricAlgebra A L) M) :
    D₁ = D₂ ↔
      (∀ a : A, D₁ (algebraMap A (SymmetricAlgebra A L) a) =
        D₂ (algebraMap A (SymmetricAlgebra A L) a)) ∧
      (∀ X : L, D₁ (SymmetricAlgebra.ι A L X) = D₂ (SymmetricAlgebra.ι A L X)) := by
  refine ⟨by rintro rfl; exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨hA, hL⟩ ↦ ?_⟩
  ext x
  induction x using SymmetricAlgebra.induction with
  | algebraMap a => exact hA a
  | ι X => exact hL X
  | mul x y hx hy => simp only [Derivation.leibniz, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

private def derivJetBaseHom
    {R A : Type*} (L : Type*) {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M]
    [Module (SymmetricAlgebra A L)ᵐᵒᵖ M] [IsCentralScalar (SymmetricAlgebra A L) M]
    (δ : Derivation R A M) :
    A →+* DerivJet (SymmetricAlgebra A L) M where
  toFun a := ⟨algebraMap A (SymmetricAlgebra A L) a, δ a⟩
  map_one' := by simp [derivJet_one_eq]
  map_mul' a b := by
    rw [derivJet_mul_eq, map_mul, op_smul_eq_smul, algebraMap_smul, algebraMap_smul, δ.leibniz]
  map_zero' := by simp [derivJet_zero_eq]
  map_add' a b := by rw [derivJet_add_eq, map_add, map_add]

private noncomputable def derivJetLift
    {R A : Type*} (L : Type*) {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M]
    [Module (SymmetricAlgebra A L)ᵐᵒᵖ M] [IsCentralScalar (SymmetricAlgebra A L) M]
    [Algebra A (DerivJet (SymmetricAlgebra A L) M)]
    (δ : Derivation R A M)
    (hAlg : ∀ a : A, algebraMap A (DerivJet (SymmetricAlgebra A L) M) a =
      ⟨algebraMap A (SymmetricAlgebra A L) a, δ a⟩)
    (φ : L →ₗ[R] M)
    (hφ : ∀ (a : A) (X : L), φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a) :
    SymmetricAlgebra A L →ₐ[A] DerivJet (SymmetricAlgebra A L) M :=
  SymmetricAlgebra.lift
    { toFun := fun X ↦ ⟨SymmetricAlgebra.ι A L X, φ X⟩
      map_add' := fun X Y ↦ by rw [derivJet_add_eq, map_add, map_add]
      map_smul' := fun a X ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, hAlg a, derivJet_mul_eq, map_smul,
          Algebra.smul_def, op_smul_eq_smul, algebraMap_smul, hφ a X] }

private lemma derivJetLift_fst
    {R A : Type*} (L : Type*) {M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M]
    [Module (SymmetricAlgebra A L)ᵐᵒᵖ M] [IsCentralScalar (SymmetricAlgebra A L) M]
    [Algebra A (DerivJet (SymmetricAlgebra A L) M)]
    (δ : Derivation R A M)
    (hAlg : ∀ a : A, algebraMap A (DerivJet (SymmetricAlgebra A L) M) a =
      ⟨algebraMap A (SymmetricAlgebra A L) a, δ a⟩)
    (φ : L →ₗ[R] M)
    (hφ : ∀ (a : A) (X : L), φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a)
    (x : SymmetricAlgebra A L) :
    (derivJetLift L δ hAlg φ hφ x).fst = x := by
  let fstRing : DerivJet (SymmetricAlgebra A L) M →+* SymmetricAlgebra A L :=
    { toFun := DerivJet.fst
      map_one' := rfl
      map_mul' := fun x y ↦ by rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; rfl
      map_zero' := rfl
      map_add' := fun x y ↦ by rcases x with ⟨_, _⟩; rcases y with ⟨_, _⟩; rfl }
  have hcomp : fstRing.comp (derivJetLift L δ hAlg φ hφ).toRingHom =
      RingHom.id (SymmetricAlgebra A L) := by
    refine SymmetricAlgebra.ringHom_ext (RingHom.ext fun a ↦ ?_) (fun X ↦ ?_)
    · change (derivJetLift L δ hAlg φ hφ (algebraMap A (SymmetricAlgebra A L) a)).fst =
        algebraMap A (SymmetricAlgebra A L) a
      rw [AlgHom.commutes, hAlg a]
    · exact congrArg DerivJet.fst (SymmetricAlgebra.lift_ι_apply _ X)
  exact RingHom.congr_fun hcomp x

/-- Universal `R`-derivation on `SymmetricAlgebra A L` valued in a `SymmetricAlgebra A L`-module
`M`, extending a base derivation `δ : Derivation R A M` and an `R`-linear map `φ : L →ₗ[R] M`
satisfying `φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a`. -/
noncomputable def mkDerivationOverBase
    {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M] [IsScalarTower R (SymmetricAlgebra A L) M]
    (δ : Derivation R A M) (φ : L →ₗ[R] M)
    (hφ : ∀ (a : A) (X : L), φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a) :
    Derivation R (SymmetricAlgebra A L) M :=
  let _ : Module (SymmetricAlgebra A L)ᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite (SymmetricAlgebra A L)).symm.toRingHom
  have _ : IsCentralScalar (SymmetricAlgebra A L) M := ⟨fun _ _ ↦ rfl⟩
  let _ : Algebra A (DerivJet (SymmetricAlgebra A L) M) := (derivJetBaseHom L δ).toAlgebra
  let liftHom := derivJetLift L δ (fun _ ↦ rfl) φ hφ
  { toFun := fun x ↦ (liftHom x).snd
    map_add' := fun x y ↦ by rw [map_add]; rfl
    map_smul' := fun r x ↦ by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply R A (SymmetricAlgebra A L),
        map_mul, AlgHom.commutes]
      change (⟨algebraMap A (SymmetricAlgebra A L) (algebraMap R A r),
          δ (algebraMap R A r)⟩ * liftHom x).snd = r • (liftHom x).snd
      rcases liftHom x with ⟨xf, xs⟩
      rw [derivJet_mul_eq, Derivation.map_algebraMap, op_smul_eq_smul, smul_zero, add_zero,
        ← IsScalarTower.algebraMap_apply R A (SymmetricAlgebra A L), algebraMap_smul]
    map_one_eq_zero' := by
      change (liftHom 1).snd = 0
      rw [map_one]
      rfl
    leibniz' := fun x y ↦ by
      change (liftHom (x * y)).snd = x • (liftHom y).snd + y • (liftHom x).snd
      rw [map_mul]
      have hx : (liftHom x).fst = x := derivJetLift_fst L δ (fun _ ↦ rfl) φ hφ x
      have hy : (liftHom y).fst = y := derivJetLift_fst L δ (fun _ ↦ rfl) φ hφ y
      change (⟨(liftHom x).fst, (liftHom x).snd⟩ *
        (⟨(liftHom y).fst, (liftHom y).snd⟩ : DerivJet (SymmetricAlgebra A L) M)).snd =
        x • (liftHom y).snd + y • (liftHom x).snd
      rw [derivJet_mul_eq, op_smul_eq_smul, hx, hy] }

/-- Evaluation of `mkDerivationOverBase` on a base scalar `algebraMap A _ a`. -/
@[simp, grind =]
theorem mkDerivationOverBase_algebraMap
    {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M] [IsScalarTower R (SymmetricAlgebra A L) M]
    (δ : Derivation R A M) (φ : L →ₗ[R] M)
    (hφ : ∀ (a : A) (X : L), φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a) (a : A) :
    mkDerivationOverBase δ φ hφ (algebraMap A (SymmetricAlgebra A L) a) = δ a := by
  let _ : Module (SymmetricAlgebra A L)ᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite (SymmetricAlgebra A L)).symm.toRingHom
  have _ : IsCentralScalar (SymmetricAlgebra A L) M := ⟨fun _ _ ↦ rfl⟩
  let _ : Algebra A (DerivJet (SymmetricAlgebra A L) M) := (derivJetBaseHom L δ).toAlgebra
  change (derivJetLift L δ (fun _ ↦ rfl) φ hφ (algebraMap A (SymmetricAlgebra A L) a)).snd = δ a
  rw [AlgHom.commutes]
  rfl

/-- Evaluation of `mkDerivationOverBase` on a canonical generator `SymmetricAlgebra.ι A L X`. -/
@[simp, grind =]
theorem mkDerivationOverBase_ι
    {R A L M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    [AddCommGroup M] [Module R M] [Module A M] [Module (SymmetricAlgebra A L) M]
    [IsScalarTower A (SymmetricAlgebra A L) M] [IsScalarTower R (SymmetricAlgebra A L) M]
    (δ : Derivation R A M) (φ : L →ₗ[R] M)
    (hφ : ∀ (a : A) (X : L), φ (a • X) = a • φ X + SymmetricAlgebra.ι A L X • δ a) (X : L) :
    mkDerivationOverBase δ φ hφ (SymmetricAlgebra.ι A L X) = φ X := by
  let _ : Module (SymmetricAlgebra A L)ᵐᵒᵖ M :=
    Module.compHom M (RingEquiv.toOpposite (SymmetricAlgebra A L)).symm.toRingHom
  have _ : IsCentralScalar (SymmetricAlgebra A L) M := ⟨fun _ _ ↦ rfl⟩
  let _ : Algebra A (DerivJet (SymmetricAlgebra A L) M) := (derivJetBaseHom L δ).toAlgebra
  exact congrArg DerivJet.snd (SymmetricAlgebra.lift_ι_apply _ X)

end DerivationBuilder

/-! ### 2. Linear Poisson bracket on `SymmetricAlgebra A L` -/

section LinearPoisson

private noncomputable def hamBaseDeriv
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) :
    Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) :=
  mkDerivationOverBase 0
    { toFun := fun X ↦ -algebraMap A (SymmetricAlgebra A L) (S.anchor X a)
      map_add' := fun X Y ↦ by rw [map_add S.anchor X Y, add_apply, map_add, neg_add]
      map_smul' := fun r X ↦ by
        rw [RingHom.id_apply, LinearMap.map_smul_of_tower S.anchor r X, smul_apply,
          Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R A (SymmetricAlgebra A L),
          ← Algebra.smul_def, smul_neg] }
    (fun b X ↦ by
      change -algebraMap A (SymmetricAlgebra A L) (S.anchor (b • X) a) =
        b • (-algebraMap A (SymmetricAlgebra A L) (S.anchor X a)) +
          SymmetricAlgebra.ι A L X • (0 : Derivation R A (SymmetricAlgebra A L)) b
      rw [map_smul, smul_apply, smul_eq_mul, map_mul, Algebra.smul_def,
        zero_apply, smul_zero, add_zero, mul_neg])

@[simp]
private lemma hamBaseDeriv_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a b : A) :
    hamBaseDeriv S a (algebraMap A (SymmetricAlgebra A L) b) = 0 :=
  mkDerivationOverBase_algebraMap _ _ _ b

@[simp]
private lemma hamBaseDeriv_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X : L) :
    hamBaseDeriv S a (SymmetricAlgebra.ι A L X) =
      -algebraMap A (SymmetricAlgebra A L) (S.anchor X a) :=
  mkDerivationOverBase_ι _ _ _ X

private noncomputable def hamModuleDeriv
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X : L) :
    Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) :=
  mkDerivationOverBase
    ((Algebra.linearMap A (SymmetricAlgebra A L)).compDer (S.anchor X))
    { toFun := fun Y ↦ SymmetricAlgebra.ι A L (S.bracket X Y)
      map_add' := fun Y Z ↦ by simp only [map_add]
      map_smul' := fun r Y ↦ by rw [RingHom.id_apply, map_smul, LinearMap.map_smul_of_tower] }
    (fun a Y ↦ by
      change SymmetricAlgebra.ι A L (S.bracket X (a • Y)) =
        a • SymmetricAlgebra.ι A L (S.bracket X Y) +
          SymmetricAlgebra.ι A L Y • algebraMap A (SymmetricAlgebra A L) (S.anchor X a)
      rw [S.bracket_smul_right, map_add, map_smul, map_smul, Algebra.smul_def, Algebra.smul_def,
        smul_eq_mul, mul_comm (SymmetricAlgebra.ι A L Y)])

@[simp]
private lemma hamModuleDeriv_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X : L) (a : A) :
    hamModuleDeriv S X (algebraMap A (SymmetricAlgebra A L) a) =
      algebraMap A (SymmetricAlgebra A L) (S.anchor X a) :=
  mkDerivationOverBase_algebraMap _ _ _ a

@[simp]
private lemma hamModuleDeriv_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X Y : L) :
    hamModuleDeriv S X (SymmetricAlgebra.ι A L Y) =
      SymmetricAlgebra.ι A L (S.bracket X Y) :=
  mkDerivationOverBase_ι _ _ _ Y

private noncomputable def linearPoissonBaseMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    Derivation R A (Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L)) where
  toFun := hamBaseDeriv S
  map_add' a b := (symmAlg_derivation_ext _ _).mpr
    ⟨fun c ↦ by simp, fun X ↦ by simp [add_comm]⟩
  map_smul' r a := (symmAlg_derivation_ext _ _).mpr
    ⟨fun c ↦ by simp, fun X ↦ by
      rw [RingHom.id_apply, smul_apply, hamBaseDeriv_ι, hamBaseDeriv_ι,
        Derivation.map_smul, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R A (SymmetricAlgebra A L), ← Algebra.smul_def,
        smul_neg]⟩
  map_one_eq_zero' := (symmAlg_derivation_ext _ _).mpr
    ⟨fun c ↦ by simp, fun X ↦ by simp⟩
  leibniz' a b := (symmAlg_derivation_ext _ _).mpr
    ⟨fun c ↦ by simp, fun X ↦ by
      change hamBaseDeriv S (a * b) (SymmetricAlgebra.ι A L X) =
        (a • hamBaseDeriv S b + b • hamBaseDeriv S a) (SymmetricAlgebra.ι A L X)
      rw [add_apply, smul_apply, smul_apply, hamBaseDeriv_ι, hamBaseDeriv_ι, hamBaseDeriv_ι,
        Derivation.leibniz, smul_eq_mul, smul_neg, smul_neg, Algebra.smul_def, Algebra.smul_def,
        Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply, map_add, map_mul, map_mul]
      ring⟩

private noncomputable def linearPoissonModuleMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    L →ₗ[R] Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) where
  toFun := hamModuleDeriv S
  map_add' X Y := (symmAlg_derivation_ext _ _).mpr
    ⟨fun a ↦ by simp, fun Z ↦ by simp⟩
  map_smul' r X := (symmAlg_derivation_ext _ _).mpr
    ⟨fun a ↦ by
      rw [RingHom.id_apply, smul_apply, hamModuleDeriv_algebraMap, hamModuleDeriv_algebraMap,
        LinearMap.map_smul_of_tower S.anchor r X, smul_apply, Algebra.smul_def, map_mul,
        ← IsScalarTower.algebraMap_apply R A (SymmetricAlgebra A L), ← Algebra.smul_def],
     fun Z ↦ by
      rw [RingHom.id_apply, smul_apply, hamModuleDeriv_ι, hamModuleDeriv_ι,
        map_smul, LinearMap.smul_apply, LinearMap.map_smul_of_tower]⟩

/-- The canonical `R`-derivation from `SymmetricAlgebra A L` into derivations of
`SymmetricAlgebra A L` defining the linear Poisson bracket of `S`. -/
noncomputable def linearPoissonDerivation
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    Derivation R (SymmetricAlgebra A L)
      (Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L)) :=
  mkDerivationOverBase (linearPoissonBaseMap S) (linearPoissonModuleMap S) fun a X ↦
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun b ↦ by
        change hamModuleDeriv S (a • X) (algebraMap A _ b) =
          (a • hamModuleDeriv S X + SymmetricAlgebra.ι A L X • hamBaseDeriv S a)
            (algebraMap A _ b)
        rw [add_apply, smul_apply, smul_apply, hamModuleDeriv_algebraMap,
          hamModuleDeriv_algebraMap, hamBaseDeriv_algebraMap, smul_zero, add_zero,
          map_smul, smul_apply, smul_eq_mul, map_mul, Algebra.smul_def],
       fun Y ↦ by
        change hamModuleDeriv S (a • X) (SymmetricAlgebra.ι A L Y) =
          (a • hamModuleDeriv S X + SymmetricAlgebra.ι A L X • hamBaseDeriv S a)
            (SymmetricAlgebra.ι A L Y)
        rw [add_apply, smul_apply, smul_apply, hamModuleDeriv_ι, hamModuleDeriv_ι,
          hamBaseDeriv_ι, S.bracket_smul_left, map_sub, map_smul, map_smul,
          Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.algebraMap_self,
          RingHom.id_apply]
        ring⟩

@[simp]
private lemma linearPoissonDerivation_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) :
    linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) a) = hamBaseDeriv S a :=
  mkDerivationOverBase_algebraMap _ _ _ a

@[simp]
private lemma linearPoissonDerivation_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X : L) :
    linearPoissonDerivation S (SymmetricAlgebra.ι A L X) = hamModuleDeriv S X :=
  mkDerivationOverBase_ι _ _ _ X

/-- The canonical linear Poisson bracket on `SymmetricAlgebra A L` associated to a bundled
Lie–Rinehart structure `S : LieRinehartStructure R A L`. -/
@[expose] noncomputable def linearPoissonBracket
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L where
  toFun f := (linearPoissonDerivation S f).toLinearMap
  map_add' f g := by ext h; simp
  map_smul' r f := by ext h; simp

/-- Definitional unfolding of `linearPoissonBracket` via `linearPoissonDerivation`. -/
theorem linearPoissonBracket_def
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f g : SymmetricAlgebra A L) :
    linearPoissonBracket S f g = linearPoissonDerivation S f g :=
  rfl

/-- The linear Poisson bracket of two base algebra elements vanishes. -/
@[simp, grind =]
theorem linearPoissonBracket_algebraMap_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a b : A) :
    linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
      (algebraMap A (SymmetricAlgebra A L) b) = 0 := by
  rw [linearPoissonBracket_def, linearPoissonDerivation_algebraMap, hamBaseDeriv_algebraMap]

/-- The linear Poisson bracket of a module generator `ι A L X` and a base element `algebraMap A _ a`
is `algebraMap A _ (S.anchor X a)`. -/
@[simp, grind =]
theorem linearPoissonBracket_ι_algebraMap
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X : L) (a : A) :
    linearPoissonBracket S (SymmetricAlgebra.ι A L X)
      (algebraMap A (SymmetricAlgebra A L) a) =
      algebraMap A (SymmetricAlgebra A L) (S.anchor X a) := by
  rw [linearPoissonBracket_def, linearPoissonDerivation_ι, hamModuleDeriv_algebraMap]

/-- The linear Poisson bracket of a base element `algebraMap A _ a` and a module generator `ι A L X`
is `-algebraMap A _ (S.anchor X a)`. -/
@[simp, grind =]
theorem linearPoissonBracket_algebraMap_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X : L) :
    linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
      (SymmetricAlgebra.ι A L X) =
      -algebraMap A (SymmetricAlgebra A L) (S.anchor X a) := by
  rw [linearPoissonBracket_def, linearPoissonDerivation_algebraMap, hamBaseDeriv_ι]

/-- The linear Poisson bracket of two module generators `ι A L X` and `ι A L Y` is
`ι A L (S.bracket X Y)`. -/
@[simp, grind =]
theorem linearPoissonBracket_ι_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X Y : L) :
    linearPoissonBracket S (SymmetricAlgebra.ι A L X) (SymmetricAlgebra.ι A L Y) =
      SymmetricAlgebra.ι A L (S.bracket X Y) := by
  rw [linearPoissonBracket_def, linearPoissonDerivation_ι, hamModuleDeriv_ι]

private def evalSymmDerivation
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (f : SymmetricAlgebra A L) :
    Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) →ₗ[SymmetricAlgebra A L]
      SymmetricAlgebra A L where
  toFun D := D f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def linearPoissonRightDerivation
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f : SymmetricAlgebra A L) :
    Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) :=
  (evalSymmDerivation f).compDer (linearPoissonDerivation S)

private lemma linearPoissonRightDerivation_apply
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f g : SymmetricAlgebra A L) :
    linearPoissonRightDerivation S f g = linearPoissonBracket S g f :=
  rfl

private lemma linearPoissonBracket_skew
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f g : SymmetricAlgebra A L) :
    linearPoissonBracket S f g = -linearPoissonBracket S g f := by
  have hA : ∀ a : A, linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) a) =
      -linearPoissonRightDerivation S (algebraMap A (SymmetricAlgebra A L) a) := fun a ↦
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun b ↦ by
        rw [neg_apply, linearPoissonRightDerivation_apply, ← linearPoissonBracket_def,
          linearPoissonBracket_algebraMap_algebraMap, linearPoissonBracket_algebraMap_algebraMap,
          neg_zero],
       fun Y ↦ by
        rw [neg_apply, linearPoissonRightDerivation_apply, ← linearPoissonBracket_def,
          linearPoissonBracket_algebraMap_ι, linearPoissonBracket_ι_algebraMap]⟩
  have hL : ∀ X : L, linearPoissonDerivation S (SymmetricAlgebra.ι A L X) =
      -linearPoissonRightDerivation S (SymmetricAlgebra.ι A L X) := fun X ↦
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun b ↦ by
        rw [neg_apply, linearPoissonRightDerivation_apply, ← linearPoissonBracket_def,
          linearPoissonBracket_ι_algebraMap, linearPoissonBracket_algebraMap_ι, neg_neg],
       fun Y ↦ by
        rw [neg_apply, linearPoissonRightDerivation_apply, ← linearPoissonBracket_def,
          linearPoissonBracket_ι_ι, linearPoissonBracket_ι_ι, S.bracket_skew Y X, map_neg]⟩
  have hall : linearPoissonRightDerivation S g = -linearPoissonDerivation S g :=
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun a ↦ by
        have ha := Derivation.congr_fun (hA a) g
        rw [neg_apply, linearPoissonRightDerivation_apply] at ha
        rw [neg_apply, linearPoissonRightDerivation_apply]
        exact ha,
       fun X ↦ by
        have hX := Derivation.congr_fun (hL X) g
        rw [neg_apply, linearPoissonRightDerivation_apply] at hX
        rw [neg_apply, linearPoissonRightDerivation_apply]
        exact hX⟩
  have heval := Derivation.congr_fun hall f
  rw [linearPoissonRightDerivation_apply, neg_apply, ← linearPoissonBracket_def] at heval
  exact heval

private lemma commutator_symm_derivation_smul
    {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D E : Derivation R P P) (u : P) :
    ⁅D, u • E⁆ = (D u) • E + u • ⁅D, E⁆ := by
  ext v
  simp only [Derivation.commutator_apply, add_apply, smul_apply, Derivation.leibniz, smul_eq_mul]
  ring

private lemma commutator_symm_derivation_add_right
    {R P : Type*} [CommRing R] [CommRing P] [Algebra R P]
    (D E₁ E₂ : Derivation R P P) :
    ⁅D, E₁ + E₂⁆ = ⁅D, E₁⁆ + ⁅D, E₂⁆ := by
  ext v
  simp

private lemma commutator_linearPoissonDerivation_of_generators
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f : SymmetricAlgebra A L)
    (hA : ∀ b : A,
      ⁅linearPoissonDerivation S f,
        linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) b)⁆ =
        linearPoissonDerivation S
          (linearPoissonBracket S f (algebraMap A (SymmetricAlgebra A L) b)))
    (hL : ∀ Y : L,
      ⁅linearPoissonDerivation S f, linearPoissonDerivation S (SymmetricAlgebra.ι A L Y)⁆ =
        linearPoissonDerivation S (linearPoissonBracket S f (SymmetricAlgebra.ι A L Y)))
    (g : SymmetricAlgebra A L) :
    ⁅linearPoissonDerivation S f, linearPoissonDerivation S g⁆ =
      linearPoissonDerivation S (linearPoissonBracket S f g) := by
  induction g using SymmetricAlgebra.induction with
  | algebraMap b => exact hA b
  | ι Y => exact hL Y
  | add g₁ g₂ ih₁ ih₂ =>
    rw [map_add, map_add, map_add, commutator_symm_derivation_add_right, ih₁, ih₂]
  | mul g₁ g₂ ih₁ ih₂ =>
    have hfg : linearPoissonBracket S f (g₁ * g₂) =
        g₁ * linearPoissonBracket S f g₂ + g₂ * linearPoissonBracket S f g₁ := by
      rw [linearPoissonBracket_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        ← linearPoissonBracket_def, ← linearPoissonBracket_def]
    rw [hfg, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
      commutator_symm_derivation_add_right, commutator_symm_derivation_smul,
      commutator_symm_derivation_smul, ih₁, ih₂, ← linearPoissonBracket_def S f g₁,
      ← linearPoissonBracket_def S f g₂]
    abel

private lemma commutator_linearPoissonDerivation
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (f g : SymmetricAlgebra A L) :
    ⁅linearPoissonDerivation S f, linearPoissonDerivation S g⁆ =
      linearPoissonDerivation S (linearPoissonBracket S f g) := by
  have hAA : ∀ a b : A,
      ⁅linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) a),
        linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) b)⁆ =
        linearPoissonDerivation S
          (linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
            (algebraMap A (SymmetricAlgebra A L) b)) := by
    intro a b
    rw [linearPoissonBracket_algebraMap_algebraMap, map_zero]
    refine (symmAlg_derivation_ext _ _).mpr ⟨fun c ↦ ?_, fun Z ↦ ?_⟩
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_algebraMap,
        hamBaseDeriv_algebraMap, map_zero, sub_self, zero_apply]
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_algebraMap,
        hamBaseDeriv_ι, map_neg, hamBaseDeriv_algebraMap, neg_zero, sub_self, zero_apply]
  have hLA : ∀ (X : L) (b : A),
      ⁅linearPoissonDerivation S (SymmetricAlgebra.ι A L X),
        linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) b)⁆ =
        linearPoissonDerivation S
          (linearPoissonBracket S (SymmetricAlgebra.ι A L X)
            (algebraMap A (SymmetricAlgebra A L) b)) := by
    intro X b
    rw [linearPoissonBracket_ι_algebraMap]
    refine (symmAlg_derivation_ext _ _).mpr ⟨fun c ↦ ?_, fun Z ↦ ?_⟩
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_algebraMap,
        linearPoissonDerivation_ι, hamBaseDeriv_algebraMap, hamModuleDeriv_algebraMap,
        map_zero, sub_zero]
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_algebraMap,
        linearPoissonDerivation_ι, hamBaseDeriv_ι, hamModuleDeriv_algebraMap, hamModuleDeriv_ι,
        map_neg, S.anchor_bracket X Z, map_sub]
      ring
  have hAL : ∀ (a : A) (Y : L),
      ⁅linearPoissonDerivation S (algebraMap A (SymmetricAlgebra A L) a),
        linearPoissonDerivation S (SymmetricAlgebra.ι A L Y)⁆ =
        linearPoissonDerivation S
          (linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a)
            (SymmetricAlgebra.ι A L Y)) := by
    intro a Y
    rw [← lie_skew, hLA Y a, linearPoissonBracket_skew S (algebraMap A _ a), map_neg]
  have hLL : ∀ X Y : L,
      ⁅linearPoissonDerivation S (SymmetricAlgebra.ι A L X),
        linearPoissonDerivation S (SymmetricAlgebra.ι A L Y)⁆ =
        linearPoissonDerivation S
          (linearPoissonBracket S (SymmetricAlgebra.ι A L X) (SymmetricAlgebra.ι A L Y)) := by
    intro X Y
    rw [linearPoissonBracket_ι_ι]
    refine (symmAlg_derivation_ext _ _).mpr ⟨fun c ↦ ?_, fun Z ↦ ?_⟩
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_ι, hamModuleDeriv_algebraMap,
        S.anchor_bracket X Y, map_sub]
    · simp only [Derivation.commutator_apply, linearPoissonDerivation_ι, hamModuleDeriv_ι,
        S.bracket_jacobi X Y Z, map_add]
      ring
  refine commutator_linearPoissonDerivation_of_generators S f (fun b ↦ ?_) (fun Y ↦ ?_) g
  · rw [← lie_skew,
      commutator_linearPoissonDerivation_of_generators S (algebraMap A _ b) (hAA b) (hAL b) f,
      linearPoissonBracket_skew S f (algebraMap A _ b), map_neg]
  · rw [← lie_skew,
      commutator_linearPoissonDerivation_of_generators S (SymmetricAlgebra.ι A L Y)
        (hLA Y) (hLL Y) f,
      linearPoissonBracket_skew S f (SymmetricAlgebra.ι A L Y), map_neg]

/-- The linear Poisson bracket `linearPoissonBracket S` is an algebraic Poisson bracket on
`SymmetricAlgebra A L` in arbitrary characteristic. -/
theorem isPoissonBracket_linearPoissonBracket
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    (linearPoissonBracket S).IsPoissonBracket := by
  have h_right : ∀ p q r : SymmetricAlgebra A L,
      linearPoissonBracket S p (q * r) =
        linearPoissonBracket S p q * r + q * linearPoissonBracket S p r := fun p q r ↦ by
    rw [linearPoissonBracket_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      ← linearPoissonBracket_def, ← linearPoissonBracket_def]
    ring
  have h_left : ∀ p q r : SymmetricAlgebra A L,
      linearPoissonBracket S (p * q) r =
        p * linearPoissonBracket S q r + linearPoissonBracket S p r * q := fun p q r ↦ by
    rw [linearPoissonBracket_skew S (p * q) r, h_right r p q,
      linearPoissonBracket_skew S r p, linearPoissonBracket_skew S r q]
    ring
  rw [LinearMap.isPoissonBracket_iff]
  refine ⟨fun f ↦ ?_, fun f g h ↦ ?_, h_right⟩
  · induction f using SymmetricAlgebra.induction with
    | algebraMap a => exact linearPoissonBracket_algebraMap_algebraMap S a a
    | ι X => rw [linearPoissonBracket_ι_ι, S.bracket_self, map_zero]
    | add a b ha hb =>
      simp only [map_add, LinearMap.add_apply, ha, hb, zero_add, add_zero,
        linearPoissonBracket_skew S a b, add_neg_cancel]
    | mul a b ha hb =>
      rw [h_left a b (a * b), h_right b a b, h_right a a b, ha, hb,
        linearPoissonBracket_skew S b a]
      ring
  · have hc := Derivation.congr_fun (commutator_linearPoissonDerivation S f g) h
    rw [Derivation.commutator_apply, ← linearPoissonBracket_def, ← linearPoissonBracket_def,
      ← linearPoissonBracket_def, ← linearPoissonBracket_def] at hc
    rw [linearPoissonBracket_skew S h f, map_neg,
      linearPoissonBracket_skew S h (linearPoissonBracket S f g)]
    calc
      linearPoissonBracket S f (linearPoissonBracket S g h) +
          -linearPoissonBracket S g (linearPoissonBracket S f h) +
          -linearPoissonBracket S (linearPoissonBracket S f g) h =
        (linearPoissonBracket S f (linearPoissonBracket S g h) -
          linearPoissonBracket S g (linearPoissonBracket S f h)) -
          linearPoissonBracket S (linearPoissonBracket S f g) h := by abel
      _ = 0 := sub_eq_zero.mpr hc

/-- Typeclass `[LieRinehartAlgebra R A L]` version of `isPoissonBracket_linearPoissonBracket`. -/
theorem isPoissonBracket_linearPoissonBracket'
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [LieRing L] [Module A L] [LieRingModule L A] [LieRinehartRing A L]
    [LieAlgebra R L] [LieRinehartAlgebra R A L] :
    (linearPoissonBracket (LieRinehartStructure.ofLieRinehartAlgebra R A L)).IsPoissonBracket :=
  isPoissonBracket_linearPoissonBracket (LieRinehartStructure.ofLieRinehartAlgebra R A L)

/-- Uniqueness of the linear Poisson bracket: any Poisson bracket `B` on `SymmetricAlgebra A L`
agreeing with `linearPoissonBracket S` on `(algebraMap A _ a, algebraMap A _ b)`,
`(ι A L X, algebraMap A _ a)`, and `(ι A L X, ι A L Y)` coincides with `linearPoissonBracket S`. -/
theorem eq_linearPoissonBracket_of_generators
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L)
    {B : SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L}
    (hB : B.IsPoissonBracket)
    (hAA : ∀ a b : A,
      B (algebraMap A (SymmetricAlgebra A L) a) (algebraMap A (SymmetricAlgebra A L) b) = 0)
    (hLA : ∀ (X : L) (a : A),
      B (SymmetricAlgebra.ι A L X) (algebraMap A (SymmetricAlgebra A L) a) =
        algebraMap A (SymmetricAlgebra A L) (S.anchor X a))
    (hLL : ∀ X Y : L,
      B (SymmetricAlgebra.ι A L X) (SymmetricAlgebra.ι A L Y) =
        SymmetricAlgebra.ι A L (S.bracket X Y)) :
    B = linearPoissonBracket S := by
  have hP := isPoissonBracket_linearPoissonBracket S
  have hA : ∀ a : A, hB.hamiltonianDerivation (algebraMap A (SymmetricAlgebra A L) a) =
      hP.hamiltonianDerivation (algebraMap A (SymmetricAlgebra A L) a) := fun a ↦
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun b ↦ by simp [hAA a b],
       fun X ↦ by
        simp only [LinearMap.IsPoissonBracket.hamiltonianDerivation_apply,
          linearPoissonBracket_algebraMap_ι]
        rw [hB.skew, hLA X a]⟩
  have hL : ∀ X : L, hB.hamiltonianDerivation (SymmetricAlgebra.ι A L X) =
      hP.hamiltonianDerivation (SymmetricAlgebra.ι A L X) := fun X ↦
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun b ↦ by simp [hLA X b], fun Y ↦ by simp [hLL X Y]⟩
  ext f g
  let leftDer (B' : SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L →ₗ[R] SymmetricAlgebra A L)
      (hB' : B'.IsPoissonBracket) :
      Derivation R (SymmetricAlgebra A L) (SymmetricAlgebra A L) :=
    { toFun := fun p ↦ B' p g
      map_add' := fun p₁ p₂ ↦ by simp
      map_smul' := fun r p ↦ by simp
      map_one_eq_zero' := hB'.apply_one_left g
      leibniz' := fun p₁ p₂ ↦ by
        change B' (p₁ * p₂) g = p₁ • B' p₂ g + p₂ • B' p₁ g
        simp only [smul_eq_mul]
        rw [hB'.leibniz_left]
        ring }
  have hleft : leftDer B hB = leftDer (linearPoissonBracket S) hP :=
    (symmAlg_derivation_ext _ _).mpr
      ⟨fun a ↦ by
        change B (algebraMap A (SymmetricAlgebra A L) a) g =
          linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) g
        rw [← LinearMap.IsPoissonBracket.hamiltonianDerivation_apply hB,
          ← LinearMap.IsPoissonBracket.hamiltonianDerivation_apply hP]
        exact Derivation.congr_fun (hA a) g,
       fun X ↦ by
        change B (SymmetricAlgebra.ι A L X) g =
          linearPoissonBracket S (SymmetricAlgebra.ι A L X) g
        rw [← LinearMap.IsPoissonBracket.hamiltonianDerivation_apply hB,
          ← LinearMap.IsPoissonBracket.hamiltonianDerivation_apply hP]
        exact Derivation.congr_fun (hL X) g⟩
  exact Derivation.congr_fun hleft f

end LinearPoisson

/-! ### 3. Degree-`-1` grading of the linear Poisson bracket -/

section Grading

/-- Integer-indexed homogeneous submodules of `SymmetricAlgebra A L`, matching
`TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n` for `n ≥ 0` and `⊥` for `n < 0`. -/
@[expose] noncomputable def symmHomogeneousInt (A L : Type*) [CommRing A] [AddCommGroup L]
    [Module A L] :
    ℤ → Submodule A (SymmetricAlgebra A L)
  | (n : ℕ) => TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n
  | Int.negSucc _ => ⊥

@[simp]
theorem symmHomogeneousInt_natCast (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (n : ℕ) :
    symmHomogeneousInt A L (n : ℤ) = TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n :=
  rfl

@[simp]
theorem symmHomogeneousInt_negSucc (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (k : ℕ) :
    symmHomogeneousInt A L (Int.negSucc k) = ⊥ :=
  rfl

theorem symmHomogeneousInt_of_neg (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    {n : ℤ} (hn : n < 0) :
    symmHomogeneousInt A L n = ⊥ := by
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  rfl

private lemma linearPoissonBracket_ι_mem_homogeneousSubmodule
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (X : L) {q : ℕ} {g : SymmetricAlgebra A L}
    (hg : g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L q) :
    linearPoissonBracket S (SymmetricAlgebra.ι A L X) g ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A L q := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hg
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun a u hu ih ↦ ?_) hg
  · rintro _ ⟨l, rfl, rfl⟩
    clear hg
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      rw [← map_one (algebraMap A (SymmetricAlgebra A L)), linearPoissonBracket_ι_algebraMap,
        Derivation.map_one_eq_zero, map_zero]
      exact zero_mem _
    | cons Y ys ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [(isPoissonBracket_linearPoissonBracket S).leibniz_right]
      refine add_mem ?_ ?_
      · rw [linearPoissonBracket_ι_ι, Nat.add_comm ys.length 1]
        exact SetLike.mul_mem_graded
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L (S.bracket X Y))
          (TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule A L ys)
      · rw [Nat.add_comm ys.length 1]
        exact SetLike.mul_mem_graded
          (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L Y) ih
  · rw [map_add]
    exact add_mem hu hv
  · rw [Algebra.smul_def, (isPoissonBracket_linearPoissonBracket S).leibniz_right,
      linearPoissonBracket_ι_algebraMap, ← Algebra.smul_def (S.anchor X a) u,
      ← Algebra.smul_def a (linearPoissonBracket S (SymmetricAlgebra.ι A L X) u)]
    rw [← TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hu
    exact add_mem (Submodule.smul_mem _ _ hu) (Submodule.smul_mem _ _ ih)

private lemma linearPoissonBracket_algebraMap_mem_symmHomogeneousInt
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) {q : ℕ} {g : SymmetricAlgebra A L}
    (hg : g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L q) :
    linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) g ∈
      symmHomogeneousInt A L ((0 : ℤ) + q - 1) := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hg
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun b u _ ih ↦ ?_) hg
  · rintro _ ⟨l, rfl, rfl⟩
    clear hg
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      rw [← map_one (algebraMap A (SymmetricAlgebra A L)),
        linearPoissonBracket_algebraMap_algebraMap]
      exact zero_mem _
    | cons Y ys ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [(isPoissonBracket_linearPoissonBracket S).leibniz_right,
        linearPoissonBracket_algebraMap_ι]
      have hcast : ((0 : ℤ) + ((ys.length + 1 : ℕ) : ℤ) - 1) = (ys.length : ℤ) := by omega
      rw [hcast, symmHomogeneousInt_natCast]
      refine add_mem ?_ ?_
      · rw [neg_mul, ← Algebra.smul_def]
        exact neg_mem (Submodule.smul_mem _ _
          (TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule A L ys))
      · rcases ys with _ | ⟨Z, zs⟩
        · simp only [List.map_nil, List.prod_nil, List.length_nil]
          rw [← map_one (algebraMap A (SymmetricAlgebra A L)),
            linearPoissonBracket_algebraMap_algebraMap, mul_zero]
          exact zero_mem _
        · have hcast' : ((0 : ℤ) + (((Z :: zs).length : ℕ) : ℤ) - 1) = (zs.length : ℤ) := by
            simp only [List.length_cons]; omega
          rw [hcast', symmHomogeneousInt_natCast] at ih
          rw [List.length_cons, Nat.add_comm zs.length 1]
          exact SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L Y) ih
  · rw [map_add]
    exact add_mem hu hv
  · simp only [Algebra.smul_def, (isPoissonBracket_linearPoissonBracket S).leibniz_right,
      linearPoissonBracket_algebraMap_algebraMap, zero_mul, zero_add]
    rw [← Algebra.smul_def]
    rw [zero_add] at ih
    exact Submodule.smul_mem _ _ ih

/-- The linear Poisson bracket has homogeneous degree `-1` with respect to `symmHomogeneousInt`:
for `f` of degree `p` and `g` of degree `q`, `linearPoissonBracket S f g` has degree `p + q - 1`. -/
theorem linearPoissonBracket_mem_symmHomogeneousInt
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) {p q : ℕ} {f g : SymmetricAlgebra A L}
    (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L p)
    (hg : g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L q) :
    linearPoissonBracket S f g ∈ symmHomogeneousInt A L ((p : ℤ) + q - 1) := by
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hf
  refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ ?_)
    (fun a u hu ih ↦ ?_) hf
  · rintro _ ⟨l, rfl, rfl⟩
    clear hf
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      rw [← map_one (algebraMap A (SymmetricAlgebra A L))]
      exact linearPoissonBracket_algebraMap_mem_symmHomogeneousInt S 1 hg
    | cons X xs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have h_left : linearPoissonBracket S
          (SymmetricAlgebra.ι A L X * (xs.map (SymmetricAlgebra.ι A L)).prod) g =
          SymmetricAlgebra.ι A L X *
            linearPoissonBracket S (xs.map (SymmetricAlgebra.ι A L)).prod g +
          linearPoissonBracket S (SymmetricAlgebra.ι A L X) g *
            (xs.map (SymmetricAlgebra.ι A L)).prod := by
        rw [linearPoissonBracket_skew S (_ * _) g,
          (isPoissonBracket_linearPoissonBracket S).leibniz_right,
          linearPoissonBracket_skew S g (SymmetricAlgebra.ι A L X),
          linearPoissonBracket_skew S g (xs.map (SymmetricAlgebra.ι A L)).prod]
        ring
      rw [h_left]
      have hcast1 : (((xs.length + 1 : ℕ) : ℤ) + (q : ℤ) - 1) =
          ((xs.length + q : ℕ) : ℤ) := by omega
      rw [hcast1, symmHomogeneousInt_natCast]
      refine add_mem ?_ ?_
      · rcases Nat.eq_zero_or_pos (xs.length + q) with h0 | hpos
        · have hxs : xs.length = 0 := by omega
          have hq0 : q = 0 := by omega
          have hzn : ((xs.length : ℤ) + (q : ℤ) - 1) = Int.negSucc 0 := by omega
          rw [hzn, symmHomogeneousInt_negSucc, Submodule.mem_bot] at ih
          rw [ih, mul_zero]
          exact zero_mem _
        · have hpos_cast : ((xs.length : ℤ) + (q : ℤ) - 1) =
              ((xs.length + q - 1 : ℕ) : ℤ) := by omega
          rw [hpos_cast, symmHomogeneousInt_natCast] at ih
          have hdeg : xs.length + q = 1 + (xs.length + q - 1) := by omega
          rw [hdeg]
          exact SetLike.mul_mem_graded
            (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X) ih
      · rw [Nat.add_comm xs.length q]
        exact SetLike.mul_mem_graded
          (linearPoissonBracket_ι_mem_homogeneousSubmodule S X hg)
          (TauCeti.SymmetricAlgebra.prod_map_ι_mem_homogeneousSubmodule A L xs)
  · rw [map_add, LinearMap.add_apply]
    exact add_mem hu hv
  · have h_smul : linearPoissonBracket S (a • u) g =
        a • linearPoissonBracket S u g +
          linearPoissonBracket S (algebraMap A (SymmetricAlgebra A L) a) g * u := by
      rw [Algebra.smul_def, linearPoissonBracket_skew S (_ * _) g,
        (isPoissonBracket_linearPoissonBracket S).leibniz_right,
        linearPoissonBracket_skew S g (algebraMap A _ a),
        linearPoissonBracket_skew S g u, Algebra.smul_def]
      ring
    rw [h_smul]
    refine add_mem (Submodule.smul_mem _ _ ih) ?_
    have ha := linearPoissonBracket_algebraMap_mem_symmHomogeneousInt S a hg
    rcases q with _ | q'
    · have hzn : ((0 : ℤ) + ((0 : ℕ) : ℤ) - 1) = Int.negSucc 0 := rfl
      rw [hzn, symmHomogeneousInt_negSucc, Submodule.mem_bot] at ha
      rw [ha, zero_mul]
      exact zero_mem _
    · have hcast_a : ((0 : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) = (q' : ℤ) := by omega
      have hcast_tot : ((p : ℤ) + ((q' + 1 : ℕ) : ℤ) - 1) = ((q' + p : ℕ) : ℤ) := by omega
      rw [hcast_a, symmHomogeneousInt_natCast] at ha
      rw [hcast_tot, symmHomogeneousInt_natCast]
      rw [← TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hu
      exact SetLike.mul_mem_graded ha hu

/-- Natural-number degree-`-1` homogeneity of `linearPoissonBracket S` on
`TauCeti.SymmetricAlgebra.homogeneousSubmodule A L`. -/
theorem linearPoissonBracket_mem_homogeneousSubmodule
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) {p q : ℕ} {f g : SymmetricAlgebra A L}
    (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L p)
    (hg : g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L q) :
    linearPoissonBracket S f g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (p + q - 1) := by
  have h := linearPoissonBracket_mem_symmHomogeneousInt S hf hg
  rcases Nat.eq_zero_or_pos (p + q) with h0 | hpos
  · have hneg : ((p : ℤ) + q - 1) = Int.negSucc 0 := by omega
    rw [hneg, symmHomogeneousInt_negSucc, Submodule.mem_bot] at h
    rw [h]
    exact zero_mem _
  · have hcast : ((p : ℤ) + q - 1) = ((p + q - 1 : ℕ) : ℤ) := by omega
    rwa [hcast, symmHomogeneousInt_natCast] at h

/-- The linear Poisson bracket of two degree-`0` elements of `SymmetricAlgebra A L` vanishes. -/
theorem linearPoissonBracket_zero_zero
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) {f g : SymmetricAlgebra A L}
    (hf : f ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 0)
    (hg : g ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 0) :
    linearPoissonBracket S f g = 0 := by
  have h := linearPoissonBracket_mem_symmHomogeneousInt S hf hg
  have hzn : (((0 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) - 1) = Int.negSucc 0 := rfl
  rw [hzn, symmHomogeneousInt_negSucc, Submodule.mem_bot] at h
  exact h

end Grading

/-! ### 4. Positive-degree ideal `I`, its powers `I^n`, and coisotropicity -/

section PositiveDegreeIdeal

/-- The positive-degree (irrelevant) ideal `I = ⨁_{n ≥ 1} Sym_A^n(L)` of `SymmetricAlgebra A L`. -/
@[expose] noncomputable def posDegIdeal (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    Ideal (SymmetricAlgebra A L) :=
  (HomogeneousIdeal.irrelevant (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L)).toIdeal

/-- The positive-degree ideal `posDegIdeal A L` equals the ideal generated by the canonical
module generators `Set.range (SymmetricAlgebra.ι A L)`. -/
theorem posDegIdeal_eq_span_ι (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    posDegIdeal A L = Ideal.span (Set.range (SymmetricAlgebra.ι A L)) := by
  apply le_antisymm
  · rw [posDegIdeal, HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi x hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    have hle : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (k + 1) ≤
        (Ideal.span (Set.range (SymmetricAlgebra.ι A L))).restrictScalars A := by
      rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule, pow_succ]
      refine Submodule.mul_le.mpr fun r _ y hy ↦ ?_
      obtain ⟨X, rfl⟩ := hy
      exact Ideal.mul_mem_left _ r (Ideal.subset_span ⟨X, rfl⟩)
    exact hle hx
  · rw [Ideal.span_le]
    rintro _ ⟨X, rfl⟩
    exact HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X)

private lemma list_prod_ι_mem_posDegIdeal_pow
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (l : List L) :
    (l.map (SymmetricAlgebra.ι A L)).prod ∈ posDegIdeal A L ^ l.length := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    rw [Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons X xs ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    exact Ideal.mul_mem_mul
      (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one
        (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X))
      ih

/-- Every homogeneous component of degree `m ≥ n` is contained in `posDegIdeal A L ^ n`. -/
theorem homogeneousSubmodule_le_posDegIdeal_pow
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    {n m : ℕ} (hnm : n ≤ m) :
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L m : Set (SymmetricAlgebra A L)) ⊆
      ((posDegIdeal A L ^ n : Ideal (SymmetricAlgebra A L)) : Set (SymmetricAlgebra A L)) := by
  intro x hx
  rw [TauCeti.SymmetricAlgebra.homogeneousSubmodule_eq_span] at hx
  refine Submodule.span_induction ?_ (posDegIdeal A L ^ n : Ideal (SymmetricAlgebra A L)).zero_mem
    (fun _ _ _ _ hu hv ↦ (posDegIdeal A L ^ n : Ideal (SymmetricAlgebra A L)).add_mem hu hv)
    (fun a _ _ ih ↦ ?_) hx
  · rintro _ ⟨l, rfl, rfl⟩
    rw [← List.take_append_drop n l, List.map_append, List.prod_append]
    have htake : ((l.take n).map (SymmetricAlgebra.ι A L)).prod ∈ posDegIdeal A L ^ n := by
      have htake0 := list_prod_ι_mem_posDegIdeal_pow (A := A) (l.take n)
      rwa [List.length_take_of_le hnm] at htake0
    exact (posDegIdeal A L ^ n : Ideal (SymmetricAlgebra A L)).mul_mem_right _ htake
  · have hmul := Ideal.mul_mem_left (posDegIdeal A L ^ n)
      (algebraMap A (SymmetricAlgebra A L) a) ih
    rwa [← Algebra.smul_def] at hmul

private lemma decompose_eq_zero_of_mem_posDegIdeal_pow
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L] :
    ∀ (n : ℕ) (f : SymmetricAlgebra A L), f ∈ posDegIdeal A L ^ n →
      ∀ m < n,
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) f m :
          SymmetricAlgebra A L) = 0
  | 0, _, _, _, hm => absurd hm (Nat.not_lt_zero _)
  | k + 1, f, hf, m, hm => by
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun x hx y hy ↦ ?_) (fun u v hu hv ↦ ?_)
    · have hy0_sub :
          GradedRing.proj (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) 0 y = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) y).mp hy
      have hy0 : (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) y 0 :
          SymmetricAlgebra A L) = 0 := by
        rw [← GradedRing.proj_apply, hy0_sub]
      classical
      rw [← DirectSum.sum_support_decompose
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) x,
        ← DirectSum.sum_support_decompose
          (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) y,
        Finset.sum_mul, ← GradedRing.proj_apply]
      simp only [Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      rw [GradedRing.proj_apply]
      by_cases hik : i < k
      · rw [decompose_eq_zero_of_mem_posDegIdeal_pow k x hx i hik, zero_mul,
          DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
      · by_cases hj0 : j = 0
        · subst hj0
          rw [hy0, mul_zero, DirectSum.decompose_zero, DirectSum.zero_apply,
            ZeroMemClass.coe_zero]
        · have hmem : (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L)
              x i : SymmetricAlgebra A L) *
              (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) y j :
                SymmetricAlgebra A L) ∈
              TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (i + j) :=
            SetLike.mul_mem_graded (SetLike.coe_mem _) (SetLike.coe_mem _)
          have hijm : i + j ≠ m := by omega
          rw [DirectSum.decompose_of_mem_ne _ hmem hijm]
    · rw [DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add, hu, hv, add_zero]

/-- An element `f : SymmetricAlgebra A L` lies in `posDegIdeal A L ^ n` if and only if all of its
homogeneous components of degree `m < n` vanish. -/
theorem mem_posDegIdeal_pow_iff_decompose
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (n : ℕ) (f : SymmetricAlgebra A L) :
    f ∈ posDegIdeal A L ^ n ↔
      ∀ m < n,
        (DirectSum.decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) f m :
          SymmetricAlgebra A L) = 0 := by
  refine ⟨decompose_eq_zero_of_mem_posDegIdeal_pow n f, fun hf ↦ ?_⟩
  classical
  rw [← DirectSum.sum_support_decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) f]
  refine Ideal.sum_mem _ fun m _ ↦ ?_
  rcases lt_or_ge m n with hlt | hle
  · rw [hf m hlt]
    exact Ideal.zero_mem _
  · exact homogeneousSubmodule_le_posDegIdeal_pow hle (SetLike.coe_mem _)

/-- The `n`-th power of the positive-degree ideal coincides with the direct sum (supremum) of all
homogeneous components of degree `m ≥ n`. -/
theorem posDegIdeal_pow_eq_iSup
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] (n : ℕ) :
    (posDegIdeal A L ^ n).restrictScalars A =
      ⨆ m ≥ n, TauCeti.SymmetricAlgebra.homogeneousSubmodule A L m := by
  apply le_antisymm
  · intro f hf
    classical
    rw [← DirectSum.sum_support_decompose (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L) f]
    refine Submodule.sum_mem _ fun m _ ↦ ?_
    rcases lt_or_ge m n with hlt | hle
    · rw [(mem_posDegIdeal_pow_iff_decompose n f).mp hf m hlt]
      exact zero_mem _
    · exact Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hle (SetLike.coe_mem _))
  · exact iSup₂_le fun m hm x hx ↦ homogeneousSubmodule_le_posDegIdeal_pow hm hx

/-- The positive-degree ideal `posDegIdeal A L` is a coisotropic ideal for `linearPoissonBracket S`
over any commutative base ring `R` and Lie–Rinehart structure `S`. -/
theorem isCoisotropicIdeal_posDegIdeal
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    (linearPoissonBracket S).IsCoisotropicIdeal (posDegIdeal A L) := by
  rw [posDegIdeal_eq_span_ι,
    (isPoissonBracket_linearPoissonBracket S).isCoisotropicIdeal_span_iff]
  rintro _ ⟨X, rfl⟩ _ ⟨Y, rfl⟩
  rw [linearPoissonBracket_ι_ι]
  exact Ideal.subset_span ⟨S.bracket X Y, rfl⟩

end PositiveDegreeIdeal

/-! ### 5. Lie–Rinehart differential `d_L` and contraction maps `j_n` -/

section DifferentialAndContraction

/-- The Lie–Rinehart differential `d_L : A →ₗ[R] Module.Dual A L` on the base algebra `A`,
sending `a` to `X ↦ S.anchor X a`. -/
@[expose] def lieRinehartDiff
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) : A →ₗ[R] Module.Dual A L where
  toFun a :=
    { toFun := fun X ↦ S.anchor X a
      map_add' := fun X Y ↦ by simp
      map_smul' := fun b X ↦ by simp }
  map_add' a b := by ext X; simp
  map_smul' r a := by ext X; simp

/-- Evaluation of `lieRinehartDiff S a` on `X : L` equals `S.anchor X a`. -/
@[simp, grind =]
theorem lieRinehartDiff_apply
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) (a : A) (X : L) :
    lieRinehartDiff S a X = S.anchor X a :=
  rfl

/-- Leibniz rule for the Lie–Rinehart differential `d_L (a * b) = a • d_L b + b • d_L a`. -/
theorem lieRinehartDiff_mul
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) (a b : A) :
    lieRinehartDiff S (a * b) = a • lieRinehartDiff S b + b • lieRinehartDiff S a := by
  ext X
  simp [Derivation.leibniz, smul_eq_mul]

/-- The degree-`-1` contraction map
`j_n : Module.Dual A L →ₗ[A] (Sym_A^n(L) →ₗ[A] Sym_A^{n - 1}(L))` induced by
`SymmetricAlgebra.pderiv`. -/
@[expose] noncomputable def contractionMap
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] (n : ℕ) :
    Module.Dual A L →ₗ[A]
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n →ₗ[A]
        TauCeti.SymmetricAlgebra.homogeneousSubmodule A L (n - 1)) where
  toFun α :=
    (SymmetricAlgebra.pderiv α).toLinearMap.restrict
      (fun _ hp ↦ SymmetricAlgebra.pderiv_mem_homogeneousSubmodule α hp)
  map_add' α β := by ext p; simp
  map_smul' a α := by ext p; simp

/-- Coercion of `contractionMap A L n α p` to `SymmetricAlgebra A L` equals
`SymmetricAlgebra.pderiv α p.1`. -/
@[simp, grind =]
theorem coe_contractionMap_apply
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L] {n : ℕ}
    (α : Module.Dual A L) (p : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n) :
    (contractionMap A L n α p : SymmetricAlgebra A L) = SymmetricAlgebra.pderiv α p.1 :=
  rfl

/-- A product of `n` generators `∏ i : Fin n, SymmetricAlgebra.ι A L (X i)` lies in the
degree-`n` homogeneous submodule `TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n`. -/
theorem prod_ι_mem_homogeneousSubmodule
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (n : ℕ) (X : Fin n → L) :
    (∏ i : Fin n, SymmetricAlgebra.ι A L (X i)) ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A L n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact SetLike.one_mem_graded _
  | succ n ih =>
    rw [Fin.prod_univ_succ]
    have h := SetLike.mul_mem_graded
      (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L (X 0)) (ih (fun i ↦ X i.succ))
    rwa [Nat.add_comm 1 n] at h

private lemma pderiv_finset_prod_ι
    {A L ι : Type*} [CommRing A] [AddCommGroup L] [Module A L] [DecidableEq ι]
    (α : Module.Dual A L) (s : Finset ι) (X : ι → L) :
    SymmetricAlgebra.pderiv α (∏ i ∈ s, SymmetricAlgebra.ι A L (X i)) =
      ∑ i ∈ s, α (X i) • ∏ j ∈ s.erase i, SymmetricAlgebra.ι A L (X j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      SymmetricAlgebra.pderiv_ι, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      mul_comm _ (algebraMap A _ (α (X a))), ← Algebra.smul_def, Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hai : a ≠ i := (ne_of_mem_of_not_mem hi ha).symm
    have herase : ((insert a s).erase i).erase a = s.erase i := by
      ext x
      by_cases hxa : x = a <;> simp [hxa, ha]
    rw [mul_smul_comm, ← Finset.mul_prod_erase ((insert a s).erase i)
        (fun j ↦ SymmetricAlgebra.ι A L (X j))
        (Finset.mem_erase.mpr ⟨hai, Finset.mem_insert_self a s⟩),
      herase]

/-- Formula for the contraction map `contractionMap A L n α` on a monomial product of `n`
generators `∏ i : Fin n, SymmetricAlgebra.ι A L (X i)`. -/
theorem contractionMap_prod
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (n : ℕ) (α : Module.Dual A L) (X : Fin n → L) :
    (contractionMap A L n α
        ⟨∏ i : Fin n, SymmetricAlgebra.ι A L (X i),
          prod_ι_mem_homogeneousSubmodule n X⟩ : SymmetricAlgebra A L) =
      ∑ i : Fin n, α (X i) • ∏ j ∈ Finset.univ.erase i, SymmetricAlgebra.ι A L (X j) := by
  rw [coe_contractionMap_apply]
  exact pderiv_finset_prod_ι α Finset.univ X

end DifferentialAndContraction

end Papers.arxiv_2608_12802
