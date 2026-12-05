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

public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Papers.arxiv_2608_12802.Construction
public import Papers.arxiv_2608_12802.SymmetricPoisson
public import TauCeti.LinearAlgebra.Trace.Projective

import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.LocalProperties.Basic

/-!
# Leibnizator Differential Formula, Trace Recovery, Rigidity, and Canonical Poisson Subalgebras

This module formalizes the Leibnizator differential representation, trace recovery of the anchor
for finite projective modules of constant rank, faithful anchor rigidity, and the two canonical
Poisson subalgebras of the $F$-manifold algebra `A ⊕ L` associated to a Lie--Rinehart algebra
`(A, L)`.

## Main declarations

- **Degree-2 contraction map and Leibnizator differential formula**:
  `Papers.arxiv_2608_12802.ιMulMemHomogeneousTwo`,
  `Papers.arxiv_2608_12802.leibnizatorContraction`,
  `Papers.arxiv_2608_12802.leibnizatorContraction_mul`,
  `Papers.arxiv_2608_12802.leibnizatorSymm`,
  `Papers.arxiv_2608_12802.leibnizatorSymm_def`,
  `Papers.arxiv_2608_12802.leibnizatorSymm_mul_ι`,
  `Papers.arxiv_2608_12802.hertlingManinDefect_eq_leibnizatorSymm`,
  `Papers.arxiv_2608_12802.leibnizatorSymm_mul`,
  `Papers.arxiv_2608_12802.hertlingManinDefect_mul_of_leibnizatorSymm`.
- **Trace map and anchor recovery**:
  `Papers.arxiv_2608_12802.symmHomEnd`,
  `Papers.arxiv_2608_12802.symmHomTrace`,
  `Papers.arxiv_2608_12802.projectiveTrace_id_eq_of_rankAtStalk`,
  `Papers.arxiv_2608_12802.symmHomTrace_leibnizatorContraction`,
  `Papers.arxiv_2608_12802.symmHomTrace_leibnizatorSymm`,
  `Papers.arxiv_2608_12802.leibnizatorEnd`,
  `Papers.arxiv_2608_12802.anchor_eq_trace_leibnizator`,
  `Papers.arxiv_2608_12802.anchor_eq_trace_leibnizatorSymm`.
- **Faithful anchor rigidity**:
  `Papers.arxiv_2608_12802.anchor_eq_of_leibnizator_eq`,
  `Papers.arxiv_2608_12802.anchor_eq_of_leibnizatorSymm_eq`,
  `Papers.arxiv_2608_12802.eq_of_leibnizator_eq_of_injective`,
  `Papers.arxiv_2608_12802.eq_of_leibnizatorSymm_eq_of_injective`.
- **Canonical Poisson subalgebras of `A ⊕ L`**:
  `Papers.arxiv_2608_12802.IsPoissonSubalgebra`,
  `Papers.arxiv_2608_12802.invariantBaseSubalgebra`,
  `Papers.arxiv_2608_12802.anchorKerSubmodule`,
  `Papers.arxiv_2608_12802.invariantSubalgebraSum`,
  `Papers.arxiv_2608_12802.anchorKerSum`,
  `Papers.arxiv_2608_12802.invariantAndKerSum`,
  `Papers.arxiv_2608_12802.isPoissonSubalgebra_invariantSubalgebraSum`,
  `Papers.arxiv_2608_12802.isPoissonSubalgebra_anchorKerSum`,
  `Papers.arxiv_2608_12802.invariantSubalgebraSum_inf_anchorKerSum`.

## Source correspondence

From `From_Lie-Rinehart_Algebras_to_F-Manifold_Algebras_final.tex`
(arXiv:2608.12802v1, Section 3.2):
- `\label{eq:j-map}`: `ιMulMemHomogeneousTwo`, `leibnizatorContraction`,
  `leibnizatorContraction_mul`.
- `\label{prop:leibnizator-differential}`: `leibnizatorSymm`, `leibnizatorSymm_def`,
  `leibnizatorSymm_mul_ι`, `hertlingManinDefect_eq_leibnizatorSymm`, `leibnizatorSymm_mul`,
  `hertlingManinDefect_mul_of_leibnizatorSymm`.
- `\label{prop:trace-formula}`: `symmHomEnd`, `symmHomTrace`,
  `projectiveTrace_id_eq_of_rankAtStalk`, `symmHomTrace_leibnizatorContraction`,
  `symmHomTrace_leibnizatorSymm`, `leibnizatorEnd`, `anchor_eq_trace_leibnizator`,
  `anchor_eq_trace_leibnizatorSymm`.
- `\label{cor:faithful-rigidity}`: `anchor_eq_of_leibnizator_eq`,
  `anchor_eq_of_leibnizatorSymm_eq`, `eq_of_leibnizator_eq_of_injective`,
  `eq_of_leibnizatorSymm_eq_of_injective`.
- `\label{prop:Poisson-subalgebras}`: `IsPoissonSubalgebra`, `invariantBaseSubalgebra`,
  `anchorKerSubmodule`, `invariantSubalgebraSum`, `anchorKerSum`, `invariantAndKerSum`,
  `isPoissonSubalgebra_invariantSubalgebraSum`, `isPoissonSubalgebra_anchorKerSum`,
  `invariantSubalgebraSum_inf_anchorKerSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_12802

/-! ### 1. Degree-2 Contraction Map and Leibnizator Differential Formula -/

section LeibnizatorDifferential

/-- The product of two symmetric-algebra generators `ι A L X * ι A L Y` lies in the degree-`2`
homogeneous submodule `TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2`. -/
theorem ιMulMemHomogeneousTwo
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L] (X Y : L) :
    SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y ∈
      TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 :=
  SetLike.mul_mem_graded
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L X)
    (TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule A L Y)

/-- The `A`-linear contraction map `j : Module.Dual A L →ₗ[A] (Sym_A^2(L) →ₗ[A] L)` sending
`α` to `X · Y ↦ α X • Y + α Y • X`. -/
noncomputable def leibnizatorContraction
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L] :
    Module.Dual A L →ₗ[A] (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) where
  toFun α :=
    (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv A L).toLinearMap ∘ₗ
      contractionMap A L 2 α
  map_add' α β := by ext p; simp
  map_smul' a α := by ext p; simp

/-- Evaluation of `leibnizatorContraction A L α` on a product of two generators `ι A L X * ι A L Y`
equals `α X • Y + α Y • X`. -/
@[simp, grind =]
theorem leibnizatorContraction_mul
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (α : Module.Dual A L) (X Y : L) :
    leibnizatorContraction A L α
        ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩ =
      α X • Y + α Y • X := by
  apply SymmetricAlgebra.ι_injective A L
  change SymmetricAlgebra.ι A L
      (TauCeti.SymmetricAlgebra.homogeneousSubmoduleOneEquiv A L
        (contractionMap A L 2 α
          ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩)) =
    SymmetricAlgebra.ι A L (α X • Y + α Y • X)
  rw [TauCeti.SymmetricAlgebra.ι_homogeneousSubmoduleOneEquiv_apply, coe_contractionMap_apply,
    Derivation.leibniz, SymmetricAlgebra.pderiv_ι, SymmetricAlgebra.pderiv_ι,
    smul_eq_mul, smul_eq_mul, mul_comm (SymmetricAlgebra.ι A L X),
    mul_comm (SymmetricAlgebra.ι A L Y), ← Algebra.smul_def, ← Algebra.smul_def,
    map_add, map_smul, map_smul, add_comm]

/-- The symmetric-algebra component `P_a : Sym_A^2(L) →ₗ[A] L` of the Leibnizator of
`semidirectBracket S`, given by `leibnizatorContraction A L (lieRinehartDiff S a)`. -/
noncomputable def leibnizatorSymm
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    A →ₗ[R] (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) where
  toFun a := leibnizatorContraction A L (lieRinehartDiff S a)
  map_add' a b := by rw [map_add, map_add]
  map_smul' r a := by
    rw [RingHom.id_apply, map_smul, ← algebraMap_smul A r (lieRinehartDiff S a), map_smul,
      algebraMap_smul]

/-- Definitional unfolding of `leibnizatorSymm S a` as
`leibnizatorContraction A L (lieRinehartDiff S a)`. -/
theorem leibnizatorSymm_def
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) :
    leibnizatorSymm S a = leibnizatorContraction A L (lieRinehartDiff S a) :=
  rfl

/-- Evaluation of `leibnizatorSymm S a` on a product of two generators `ι A L X * ι A L Y`
equals `S.anchor X a • Y + S.anchor Y a • X`. -/
@[simp, grind =]
theorem leibnizatorSymm_mul_ι
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X Y : L) :
    leibnizatorSymm S a
        ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩ =
      S.anchor X a • Y + S.anchor Y a • X := by
  rw [leibnizatorSymm_def, leibnizatorContraction_mul, lieRinehartDiff_apply, lieRinehartDiff_apply]

/-- The Leibnizator of `semidirectBracket S` factors through `leibnizatorSymm S a` via the
canonical inclusion `FManifoldCarrier.inrLinearMap A L`. -/
theorem hertlingManinDefect_eq_leibnizatorSymm
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a b c : A) (X Y Z : L) :
    LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a, X⟩ ⟨b, Y⟩ ⟨c, Z⟩ =
      FManifoldCarrier.inrLinearMap A L
        (leibnizatorSymm S a
          ⟨SymmetricAlgebra.ι A L Y * SymmetricAlgebra.ι A L Z, ιMulMemHomogeneousTwo Y Z⟩) := by
  rw [leibnizator_formula, leibnizatorSymm_mul_ι]
  rfl

/-- Leibniz rule for `leibnizatorSymm S`: `P_{a * b} = a • P_b + b • P_a`. -/
theorem leibnizatorSymm_mul
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a b : A) :
    leibnizatorSymm S (a * b) = a • leibnizatorSymm S b + b • leibnizatorSymm S a := by
  rw [leibnizatorSymm_def, lieRinehartDiff_mul, map_add, map_smul, map_smul]
  rfl

/-- The Hertling--Manin identity for `semidirectBracket S` deduced directly from
`leibnizatorSymm_mul`. -/
theorem hertlingManinDefect_mul_of_leibnizatorSymm
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (x y z w : FManifoldCarrier A L) :
    LinearMap.hertlingManinDefect (semidirectBracket S) (x * y) z w =
      x * LinearMap.hertlingManinDefect (semidirectBracket S) y z w +
        y * LinearMap.hertlingManinDefect (semidirectBracket S) x z w := by
  rcases x with ⟨a, X⟩
  rcases y with ⟨b, Y⟩
  rcases z with ⟨c, Z⟩
  rcases w with ⟨d, W⟩
  change LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a * b, a • Y + b • X⟩
      ⟨c, Z⟩ ⟨d, W⟩ =
    ⟨a, X⟩ * LinearMap.hertlingManinDefect (semidirectBracket S) ⟨b, Y⟩ ⟨c, Z⟩ ⟨d, W⟩ +
      ⟨b, Y⟩ * LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a, X⟩ ⟨c, Z⟩ ⟨d, W⟩
  rw [hertlingManinDefect_eq_leibnizatorSymm, hertlingManinDefect_eq_leibnizatorSymm,
    hertlingManinDefect_eq_leibnizatorSymm, leibnizatorSymm_mul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, map_add]
  ext <;> simp

end LeibnizatorDifferential

/-! ### 2. Trace Map and Anchor Recovery -/

section TraceFormula

/-- For `T : Sym_A^2(L) →ₗ[A] L` and `X : L`, the `A`-linear endomorphism `Y ↦ T(X · Y)` of
`L`. -/
noncomputable def symmHomEnd
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    (T : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) (X : L) :
    L →ₗ[A] L where
  toFun Y := T ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩
  map_add' Y₁ Y₂ := by
    have hmem :
        (⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L (Y₁ + Y₂),
            ιMulMemHomogeneousTwo X (Y₁ + Y₂)⟩ :
          TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
        ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y₁, ιMulMemHomogeneousTwo X Y₁⟩ +
          ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y₂,
            ιMulMemHomogeneousTwo X Y₂⟩ := by
      ext
      simp [mul_add]
    exact (congrArg T hmem).trans (map_add T _ _)
  map_smul' a Y := by
    have hmem :
        (⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L (a • Y),
            ιMulMemHomogeneousTwo X (a • Y)⟩ :
          TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
        a • ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩ := by
      ext
      simp
    exact (congrArg T hmem).trans (map_smul T a _)

/-- Evaluation of `symmHomEnd A L T X` on `Y : L`. -/
@[simp, grind =]
theorem symmHomEnd_apply
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    (T : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) (X Y : L) :
    symmHomEnd A L T X Y =
      T ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y, ιMulMemHomogeneousTwo X Y⟩ :=
  rfl

/-- The `A`-linear trace map `(Sym_A^2(L) →ₗ[A] L) →ₗ[A] Module.Dual A L` sending `T` to
`X ↦ LinearMap.projectiveTrace A L (symmHomEnd A L T X)`. -/
noncomputable def symmHomTrace
    (A L : Type*) [CommRing A] [AddCommGroup L] [Module A L]
    [Module.Finite A L] [Module.Projective A L] :
    (TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) →ₗ[A] Module.Dual A L where
  toFun T :=
    { toFun := fun X ↦ LinearMap.projectiveTrace A L (symmHomEnd A L T X)
      map_add' := fun X₁ X₂ ↦ by
        have hend : symmHomEnd A L T (X₁ + X₂) = symmHomEnd A L T X₁ + symmHomEnd A L T X₂ := by
          ext Y
          have hmem :
              (⟨SymmetricAlgebra.ι A L (X₁ + X₂) * SymmetricAlgebra.ι A L Y,
                  ιMulMemHomogeneousTwo (X₁ + X₂) Y⟩ :
                TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
              ⟨SymmetricAlgebra.ι A L X₁ * SymmetricAlgebra.ι A L Y,
                  ιMulMemHomogeneousTwo X₁ Y⟩ +
                ⟨SymmetricAlgebra.ι A L X₂ * SymmetricAlgebra.ι A L Y,
                  ιMulMemHomogeneousTwo X₂ Y⟩ := by
            ext
            simp [add_mul]
          exact (congrArg T hmem).trans (map_add T _ _)
        rw [hend, map_add]
      map_smul' := fun a X ↦ by
        have hend : symmHomEnd A L T (a • X) = a • symmHomEnd A L T X := by
          ext Y
          have hmem :
              (⟨SymmetricAlgebra.ι A L (a • X) * SymmetricAlgebra.ι A L Y,
                  ιMulMemHomogeneousTwo (a • X) Y⟩ :
                TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2) =
              a • ⟨SymmetricAlgebra.ι A L X * SymmetricAlgebra.ι A L Y,
                  ιMulMemHomogeneousTwo X Y⟩ := by
            ext
            simp
          exact (congrArg T hmem).trans (map_smul T a _)
        rw [hend, map_smul, RingHom.id_apply] }
  map_add' T₁ T₂ := by
    ext X
    have hend : symmHomEnd A L (T₁ + T₂) X = symmHomEnd A L T₁ X + symmHomEnd A L T₂ X := by
      ext Y
      rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, hend, map_add]
  map_smul' a T := by
    ext X
    have hend : symmHomEnd A L (a • T) X = a • symmHomEnd A L T X := by
      ext Y
      rfl
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply, hend,
      map_smul]

/-- Evaluation of `symmHomTrace A L T` on `X : L`. -/
@[simp, grind =]
theorem symmHomTrace_apply
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    [Module.Finite A L] [Module.Projective A L]
    (T : TauCeti.SymmetricAlgebra.homogeneousSubmodule A L 2 →ₗ[A] L) (X : L) :
    symmHomTrace A L T X = LinearMap.projectiveTrace A L (symmHomEnd A L T X) :=
  rfl

/-- For a finite projective `A`-module `L` of constant stalk rank `r`, the projective trace of
the identity endomorphism equals `(r : A)`. -/
theorem projectiveTrace_id_eq_of_rankAtStalk
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r) :
    LinearMap.projectiveTrace A L LinearMap.id = (r : A) := by
  refine sub_eq_zero.1 <| eq_zero_of_localization _ fun p hp ↦ ?_
  rw [map_sub, LinearMap.algebraMap_projectiveTrace_id ⟨p, hp.isPrime⟩,
    hrank ⟨p, hp.isPrime⟩, map_natCast, sub_self]

/-- For a finite projective `A`-module `L` of constant stalk rank `r`, the trace of the
contraction map `leibnizatorContraction A L α` equals `(r + 1 : ℕ) • α`. -/
theorem symmHomTrace_leibnizatorContraction
    {A L : Type*} [CommRing A] [AddCommGroup L] [Module A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (α : Module.Dual A L) :
    symmHomTrace A L (leibnizatorContraction A L α) = (r + 1 : ℕ) • α := by
  ext X
  have hend : symmHomEnd A L (leibnizatorContraction A L α) X =
      α X • LinearMap.id + α.smulRight X := by
    ext Y
    simp [leibnizatorContraction_mul]
  rw [symmHomTrace_apply, hend, map_add, map_smul,
    projectiveTrace_id_eq_of_rankAtStalk hrank, LinearMap.projectiveTrace_smulRight]
  simp only [LinearMap.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

/-- For a finite projective `A`-module `L` of constant stalk rank `r`, the trace of
`leibnizatorSymm S a` equals `(r + 1 : ℕ) • lieRinehartDiff S a`. -/
theorem symmHomTrace_leibnizatorSymm
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure R A L) (a : A) :
    symmHomTrace A L (leibnizatorSymm S a) = (r + 1 : ℕ) • lieRinehartDiff S a := by
  rw [leibnizatorSymm_def, symmHomTrace_leibnizatorContraction hrank]

/-- The `A`-linear endomorphism `Y ↦ (P_a(X, Y)).snd` of `L` induced by the Leibnizator of
`semidirectBracket S`. -/
def leibnizatorEnd
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X : L) : L →ₗ[A] L where
  toFun Y := (LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a, 0⟩ ⟨0, X⟩ ⟨0, Y⟩).snd
  map_add' Y₁ Y₂ := by
    simp only [leibnizator_formula, map_add, add_apply, add_smul, smul_add]
    abel
  map_smul' b Y := by
    simp only [leibnizator_formula, map_smul, smul_apply, smul_eq_mul, RingHom.id_apply, smul_add,
      mul_smul, smul_comm b (S.anchor X a) Y]

/-- Evaluation of `leibnizatorEnd S a X` on `Y : L`. -/
@[simp, grind =]
theorem leibnizatorEnd_apply
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X Y : L) :
    leibnizatorEnd S a X Y =
      (LinearMap.hertlingManinDefect (semidirectBracket S) ⟨a, 0⟩ ⟨0, X⟩ ⟨0, Y⟩).snd :=
  rfl

/-- Identification of `leibnizatorEnd S a X` with `symmHomEnd A L (leibnizatorSymm S a) X`. -/
theorem leibnizatorEnd_eq_symmHomEnd
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (a : A) (X : L) :
    leibnizatorEnd S a X = symmHomEnd A L (leibnizatorSymm S a) X := by
  ext Y
  simp

/-- Trace formula recovering the anchor `S.anchor X a` from `symmHomEnd A L (leibnizatorSymm S a) X`
when `L` is finite projective of constant stalk rank `r` over a characteristic-zero field `𝕜`. -/
theorem anchor_eq_trace_leibnizatorSymm
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure 𝕜 A L) (X : L) (a : A) :
    S.anchor X a =
      ((r + 1 : 𝕜)⁻¹) •
        LinearMap.projectiveTrace A L (symmHomEnd A L (leibnizatorSymm S a) X) := by
  have hne : (r + 1 : 𝕜) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
  have htr : LinearMap.projectiveTrace A L (symmHomEnd A L (leibnizatorSymm S a) X) =
      (r + 1 : 𝕜) • S.anchor X a := by
    rw [← symmHomTrace_apply, symmHomTrace_leibnizatorSymm hrank, LinearMap.smul_apply,
      lieRinehartDiff_apply, ← Nat.cast_smul_eq_nsmul 𝕜 (r + 1), Nat.cast_add, Nat.cast_one]
  rw [htr, smul_smul, inv_mul_cancel₀ hne, one_smul]

/-- Trace formula recovering the anchor `S.anchor X a` from the Leibnizator of
`semidirectBracket S` when `L` is finite projective of constant stalk rank `r` over a
characteristic-zero field `𝕜`. -/
theorem anchor_eq_trace_leibnizator
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    (S : LieRinehartStructure 𝕜 A L) (X : L) (a : A) :
    S.anchor X a =
      ((r + 1 : 𝕜)⁻¹) • LinearMap.projectiveTrace A L (leibnizatorEnd S a X) := by
  rw [leibnizatorEnd_eq_symmHomEnd]
  exact anchor_eq_trace_leibnizatorSymm hrank S X a

end TraceFormula

/-! ### 3. Faithful Anchor Rigidity -/

section FaithfulRigidity

/-- If two Lie--Rinehart structures `S₁, S₂` on `(A, L)` induce the same `leibnizatorSymm` map
and `L` is finite projective of constant stalk rank `r` over a characteristic-zero field `𝕜`,
then their anchors coincide. -/
theorem anchor_eq_of_leibnizatorSymm_eq
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    {S₁ S₂ : LieRinehartStructure 𝕜 A L}
    (hP : leibnizatorSymm S₁ = leibnizatorSymm S₂) :
    S₁.anchor = S₂.anchor := by
  ext X a
  rw [anchor_eq_trace_leibnizatorSymm hrank S₁ X a,
    anchor_eq_trace_leibnizatorSymm hrank S₂ X a, hP]

/-- If two Lie--Rinehart structures `S₁, S₂` on `(A, L)` induce the same Leibnizator on
`FManifoldCarrier A L` and `L` is finite projective of constant stalk rank `r` over a
characteristic-zero field `𝕜`, then their anchors coincide. -/
theorem anchor_eq_of_leibnizator_eq
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    {S₁ S₂ : LieRinehartStructure 𝕜 A L}
    (hP : LinearMap.hertlingManinDefect (semidirectBracket S₁) =
      LinearMap.hertlingManinDefect (semidirectBracket S₂)) :
    S₁.anchor = S₂.anchor := by
  ext X a
  have hend : leibnizatorEnd S₁ a X = leibnizatorEnd S₂ a X := by
    ext Y
    simp only [leibnizatorEnd_apply, hP]
  rw [anchor_eq_trace_leibnizator hrank S₁ X a, anchor_eq_trace_leibnizator hrank S₂ X a, hend]

/-- If two Lie--Rinehart structures `S₁, S₂` on `(A, L)` induce the same `leibnizatorSymm` map,
`L` is finite projective of constant stalk rank `r` over a characteristic-zero field `𝕜`, and the
common anchor is injective, then `S₁ = S₂`. -/
theorem eq_of_leibnizatorSymm_eq_of_injective
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    {S₁ S₂ : LieRinehartStructure 𝕜 A L}
    (hP : leibnizatorSymm S₁ = leibnizatorSymm S₂)
    (hinj : Function.Injective S₁.anchor) :
    S₁ = S₂ := by
  have hanc : S₁.anchor = S₂.anchor := anchor_eq_of_leibnizatorSymm_eq hrank hP
  refine LieRinehartStructure.ext hanc ?_
  ext X Y
  apply hinj
  rw [S₁.anchor_bracket, hanc, ← S₂.anchor_bracket]

/-- If two Lie--Rinehart structures `S₁, S₂` on `(A, L)` induce the same Leibnizator on
`FManifoldCarrier A L`, `L` is finite projective of constant stalk rank `r` over a
characteristic-zero field `𝕜`, and the common anchor is injective, then `S₁ = S₂`. -/
theorem eq_of_leibnizator_eq_of_injective
    {𝕜 A L : Type*} [Field 𝕜] [CharZero 𝕜] [CommRing A] [Algebra 𝕜 A]
    [AddCommGroup L] [Module 𝕜 L] [Module A L] [IsScalarTower 𝕜 A L]
    [Module.Finite A L] [Module.Projective A L]
    {r : ℕ} (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk L p = r)
    {S₁ S₂ : LieRinehartStructure 𝕜 A L}
    (hP : LinearMap.hertlingManinDefect (semidirectBracket S₁) =
      LinearMap.hertlingManinDefect (semidirectBracket S₂))
    (hinj : Function.Injective S₁.anchor) :
    S₁ = S₂ := by
  have hanc : S₁.anchor = S₂.anchor := anchor_eq_of_leibnizator_eq hrank hP
  refine LieRinehartStructure.ext hanc ?_
  ext X Y
  apply hinj
  rw [S₁.anchor_bracket, hanc, ← S₂.anchor_bracket]

end FaithfulRigidity

/-! ### 4. Canonical Poisson Subalgebras of `A ⊕ L` -/

section PoissonSubalgebras

/-- A subalgebra `P` of an `R`-algebra `B` equipped with a bilinear bracket `bracket` is a
*Poisson subalgebra* if `P` is closed under `bracket` and the Hertling--Manin defect tensor
vanishes identically on `P`. -/
def IsPoissonSubalgebra
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (bracket : B →ₗ[R] B →ₗ[R] B) (P : Subalgebra R B) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, bracket x y ∈ P) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, LinearMap.hertlingManinDefect bracket x y z = 0)

/-- Definitional unfolding of `IsPoissonSubalgebra`. -/
theorem isPoissonSubalgebra_def
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    (bracket : B →ₗ[R] B →ₗ[R] B) (P : Subalgebra R B) :
    IsPoissonSubalgebra bracket P =
      ((∀ x ∈ P, ∀ y ∈ P, bracket x y ∈ P) ∧
        (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, LinearMap.hertlingManinDefect bracket x y z = 0)) :=
  rfl

/-- Characterization of `IsPoissonSubalgebra`. -/
@[simp, grind =]
theorem isPoissonSubalgebra_iff
    {R B : Type*} [CommRing R] [CommRing B] [Algebra R B]
    {bracket : B →ₗ[R] B →ₗ[R] B} {P : Subalgebra R B} :
    IsPoissonSubalgebra bracket P ↔
      (∀ x ∈ P, ∀ y ∈ P, bracket x y ∈ P) ∧
        (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, LinearMap.hertlingManinDefect bracket x y z = 0) :=
  Iff.rfl

/-- The invariant subalgebra `A^L = {a : A | ∀ X : L, S.anchor X a = 0}` of a Lie--Rinehart
structure `S`. -/
def invariantBaseSubalgebra
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) : Subalgebra R A where
  carrier := {a : A | ∀ X : L, S.anchor X a = 0}
  zero_mem' X := map_zero (S.anchor X)
  one_mem' X := (S.anchor X).map_one_eq_zero
  add_mem' ha hb X := by rw [map_add, ha X, hb X, add_zero]
  mul_mem' ha hb X := by rw [(S.anchor X).leibniz, ha X, hb X, smul_zero, smul_zero, add_zero]
  algebraMap_mem' r X := (S.anchor X).map_algebraMap r

/-- Membership in `invariantBaseSubalgebra S`. -/
@[simp, grind =]
theorem mem_invariantBaseSubalgebra
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) (a : A) :
    a ∈ invariantBaseSubalgebra S ↔ ∀ X : L, S.anchor X a = 0 :=
  Iff.rfl

/-- The anchor kernel submodule `K = LinearMap.ker S.anchor` of `L`. -/
def anchorKerSubmodule
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) : Submodule A L :=
  LinearMap.ker S.anchor

/-- Membership in `anchorKerSubmodule S`. -/
@[simp, grind =]
theorem mem_anchorKerSubmodule
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L]
    (S : LieRinehartStructure R A L) (X : L) :
    X ∈ anchorKerSubmodule S ↔ S.anchor X = 0 :=
  Iff.rfl

/-- The subalgebra `A^L ⊕ L` of `FManifoldCarrier A L` consisting of pairs `⟨a, X⟩` with
`a ∈ invariantBaseSubalgebra S`. -/
def invariantSubalgebraSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) : Subalgebra R (FManifoldCarrier A L) where
  carrier := {x : FManifoldCarrier A L | x.fst ∈ invariantBaseSubalgebra S}
  zero_mem' := (invariantBaseSubalgebra S).zero_mem
  one_mem' := (invariantBaseSubalgebra S).one_mem
  add_mem' hx hy := (invariantBaseSubalgebra S).add_mem hx hy
  mul_mem' hx hy := (invariantBaseSubalgebra S).mul_mem hx hy
  algebraMap_mem' r := (invariantBaseSubalgebra S).algebraMap_mem r

/-- Membership in `invariantSubalgebraSum S`. -/
@[simp, grind =]
theorem mem_invariantSubalgebraSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (x : FManifoldCarrier A L) :
    x ∈ invariantSubalgebraSum S ↔ x.fst ∈ invariantBaseSubalgebra S :=
  Iff.rfl

/-- The subalgebra `A ⊕ K` of `FManifoldCarrier A L` consisting of pairs `⟨a, X⟩` with
`X ∈ anchorKerSubmodule S`. -/
def anchorKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) : Subalgebra R (FManifoldCarrier A L) where
  carrier := {x : FManifoldCarrier A L | x.snd ∈ anchorKerSubmodule S}
  zero_mem' := (anchorKerSubmodule S).zero_mem
  one_mem' := (anchorKerSubmodule S).zero_mem
  add_mem' hx hy := (anchorKerSubmodule S).add_mem hx hy
  mul_mem' {x y} hx hy :=
    (anchorKerSubmodule S).add_mem
      ((anchorKerSubmodule S).smul_mem x.fst hy)
      ((anchorKerSubmodule S).smul_mem y.fst hx)
  algebraMap_mem' _ := (anchorKerSubmodule S).zero_mem

/-- Membership in `anchorKerSum S`. -/
@[simp, grind =]
theorem mem_anchorKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (x : FManifoldCarrier A L) :
    x ∈ anchorKerSum S ↔ x.snd ∈ anchorKerSubmodule S :=
  Iff.rfl

/-- The subalgebra `A^L ⊕ K` of `FManifoldCarrier A L` consisting of pairs `⟨a, X⟩` with
`a ∈ invariantBaseSubalgebra S` and `X ∈ anchorKerSubmodule S`. -/
def invariantAndKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) : Subalgebra R (FManifoldCarrier A L) where
  carrier :=
    {x : FManifoldCarrier A L |
      x.fst ∈ invariantBaseSubalgebra S ∧ x.snd ∈ anchorKerSubmodule S}
  zero_mem' := ⟨(invariantBaseSubalgebra S).zero_mem, (anchorKerSubmodule S).zero_mem⟩
  one_mem' := ⟨(invariantBaseSubalgebra S).one_mem, (anchorKerSubmodule S).zero_mem⟩
  add_mem' hx hy :=
    ⟨(invariantBaseSubalgebra S).add_mem hx.1 hy.1, (anchorKerSubmodule S).add_mem hx.2 hy.2⟩
  mul_mem' {x y} hx hy :=
    ⟨(invariantBaseSubalgebra S).mul_mem hx.1 hy.1,
      (anchorKerSubmodule S).add_mem
        ((anchorKerSubmodule S).smul_mem x.fst hy.2)
        ((anchorKerSubmodule S).smul_mem y.fst hx.2)⟩
  algebraMap_mem' r :=
    ⟨(invariantBaseSubalgebra S).algebraMap_mem r, (anchorKerSubmodule S).zero_mem⟩

/-- Membership in `invariantAndKerSum S`. -/
@[simp, grind =]
theorem mem_invariantAndKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) (x : FManifoldCarrier A L) :
    x ∈ invariantAndKerSum S ↔
      x.fst ∈ invariantBaseSubalgebra S ∧ x.snd ∈ anchorKerSubmodule S :=
  Iff.rfl

/-- `invariantSubalgebraSum S` (`A^L ⊕ L`) is a Poisson subalgebra of
`(FManifoldCarrier A L, *, semidirectBracket S)`. -/
theorem isPoissonSubalgebra_invariantSubalgebraSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    IsPoissonSubalgebra (semidirectBracket S) (invariantSubalgebraSum S) := by
  refine ⟨fun x hx y hy Z ↦ ?_, fun x hx y hy z hz ↦ ?_⟩
  · simp only [mem_invariantSubalgebraSum, mem_invariantBaseSubalgebra] at hx hy
    simp [hx y.snd, hy x.snd]
  · simp only [mem_invariantSubalgebraSum, mem_invariantBaseSubalgebra] at hx
    rcases x with ⟨a, X⟩
    rcases y with ⟨b, Y⟩
    rcases z with ⟨c, Z⟩
    rw [hertlingManinDefect_eq_leibnizatorSymm, leibnizatorSymm_mul_ι]
    simp [hx Y, hx Z]

/-- `anchorKerSum S` (`A ⊕ K`) is a Poisson subalgebra of
`(FManifoldCarrier A L, *, semidirectBracket S)`. -/
theorem isPoissonSubalgebra_anchorKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    IsPoissonSubalgebra (semidirectBracket S) (anchorKerSum S) := by
  refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy z hz ↦ ?_⟩
  · simp only [mem_anchorKerSum, mem_anchorKerSubmodule] at hx hy ⊢
    simp [S.anchor_bracket, hx, hy]
  · simp only [mem_anchorKerSum, mem_anchorKerSubmodule] at hy hz
    rcases x with ⟨a, X⟩
    rcases y with ⟨b, Y⟩
    rcases z with ⟨c, Z⟩
    rw [hertlingManinDefect_eq_leibnizatorSymm, leibnizatorSymm_mul_ι]
    simp [hy, hz]

/-- The intersection of `invariantSubalgebraSum S` and `anchorKerSum S` is
`invariantAndKerSum S` (`A^L ⊕ K`). -/
theorem invariantSubalgebraSum_inf_anchorKerSum
    {R A L : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup L] [Module R L] [Module A L] [IsScalarTower R A L]
    (S : LieRinehartStructure R A L) :
    invariantSubalgebraSum S ⊓ anchorKerSum S = invariantAndKerSum S := by
  ext x
  rfl

end PoissonSubalgebras

end Papers.arxiv_2608_12802
