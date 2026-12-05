module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiarou Jin, Yanyong Hong, "Solvability and
   nilpotency of transposed Novikov-Poisson algebras", arXiv:2607.00323,
   https://arxiv.org/abs/2607.00323. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2607_00323/README.md.
-/

public import PaperLib.Algebra.NonAssoc.Series

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Dialgebras, Quotients, Chief Series, and Nilpotency / Solvability Series

Foundational theory of dialgebras `(P, ·, ∘)` over arbitrary commutative rings and fields for
*Solvability and nilpotency of transposed Novikov-Poisson algebras* (`arXiv:2607.00323`,
`Jin-Hong-3-7-1-Final.tex`):

1. **Dialgebra typeclass, underlying parts, and multiplication operators** (`Dialgebra`):
   - `Dialgebra R P` equipping an `R`-module `P` with `R`-bilinear `dot'` (`x ⋆ y`) and `circ'`
     (`x ⋄ y`), together with `dotLeft`, `dotRight`, `circLeft`, `circRight` endomorphisms
     (`P_x`, `P'_x`, `Q_x`, `Q'_x`).
   - `AssocPart R P` and `NovikovPart R P` equipping `P` with its first and second binary
     operations respectively.
2. **Subalgebras, ideals, quotients, morphisms, and abelian dialgebras**:
   - `IsSubalgebra R A`, `IsIdeal R I`, quotient dialgebra `P ⧸ I` (`quotientDialgebra`),
     `Hom`, `Equiv`, `subtypeHom`, `mkQHom`, `IsAbelian`, minimal ideals (`IsMinimalIdeal`),
     chief factors (`IsChiefFactor`), chief series (`ChiefSeries`), and existence of chief series
     in finite dimension (`exists_chiefSeries`).
3. **Series and inclusions**:
   - Product submodule `mulSubmodule`, `dotSubmodule`, `circSubmodule`, derived series
     `derivedSeries`, lower central series `lowerPower`, right powers `rightPower`, and left powers
     `leftPower`, together with antitonicity and basic inclusions.

## Main declarations

- `Papers.arxiv_2607_00323.Dialgebra`, `Papers.arxiv_2607_00323.Dialgebra.dotLeft`,
  `Papers.arxiv_2607_00323.Dialgebra.dotRight`, `Papers.arxiv_2607_00323.Dialgebra.circLeft`,
  `Papers.arxiv_2607_00323.Dialgebra.circRight`, `Papers.arxiv_2607_00323.Dialgebra.AssocPart`,
  `Papers.arxiv_2607_00323.Dialgebra.NovikovPart`
- `Papers.arxiv_2607_00323.Dialgebra.IsSubalgebra`, `Papers.arxiv_2607_00323.Dialgebra.IsIdeal`,
  `Papers.arxiv_2607_00323.Dialgebra.quotientDialgebra`,
  `Papers.arxiv_2607_00323.Dialgebra.Hom`, `Papers.arxiv_2607_00323.Dialgebra.Equiv`,
  `Papers.arxiv_2607_00323.Dialgebra.IsAbelian`,
  `Papers.arxiv_2607_00323.Dialgebra.IsMinimalIdeal`,
  `Papers.arxiv_2607_00323.Dialgebra.IsChiefFactor`,
  `Papers.arxiv_2607_00323.Dialgebra.ChiefSeries`,
  `Papers.arxiv_2607_00323.Dialgebra.exists_chiefSeries`
- `Papers.arxiv_2607_00323.Dialgebra.mulSubmodule`,
  `Papers.arxiv_2607_00323.Dialgebra.derivedSeries`,
  `Papers.arxiv_2607_00323.Dialgebra.lowerPower`,
  `Papers.arxiv_2607_00323.Dialgebra.rightPower`, `Papers.arxiv_2607_00323.Dialgebra.leftPower`,
  `Papers.arxiv_2607_00323.Dialgebra.IsSolvable`,
  `Papers.arxiv_2607_00323.Dialgebra.IsNilpotent`,
  `Papers.arxiv_2607_00323.Dialgebra.IsRightNilpotent`,
  `Papers.arxiv_2607_00323.Dialgebra.IsLeftNilpotent`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Section 2 & Def. 3.8):
  - Subalgebras, ideals, operators `P_x, P'_x, Q_x, Q'_x`, underlying structures `P_A, P_N`.
  - Definition 2.1 (`\cite{dialgebra nilsol}`): `derivedSeries`, `IsSolvable`, `lowerPower`,
    `IsNilpotent`.
  - Definition 2.3: `rightPower`, `IsRightNilpotent`, `IsRightNilpotentOfIndex`, `leftPower`,
    `IsLeftNilpotent`, `IsLeftNilpotentOfIndex`.
  - Definition 3.8 (`\cite{Frattini of dialgebras}`): `IsMinimalIdeal`, `IsChiefFactor`,
    `ChiefSeries`, `exists_chiefSeries`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

/-- A *dialgebra* over a commutative ring `R` is an `R`-module `P` equipped with two `R`-bilinear
binary operations `dot' : P →ₗ[R] P →ₗ[R] P` and `circ' : P →ₗ[R] P →ₗ[R] P`. -/
@[ext]
class Dialgebra (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P] where
  /-- First `R`-bilinear product `x ⋆ y`. -/
  dot' : P →ₗ[R] P →ₗ[R] P
  /-- Second `R`-bilinear product `x ⋄ y`. -/
  circ' : P →ₗ[R] P →ₗ[R] P

namespace Dialgebra

section Ops
variable {R P : Type*}

/-- First dialgebra product `x ⋆ y = Dialgebra.dot' R x y`. -/
def dotMul (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]
    (x y : P) : P :=
  Dialgebra.dot' (R := R) x y

/-- Second dialgebra product `x ⋄ y = Dialgebra.circ' R x y`. -/
def circMul (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]
    (x y : P) : P :=
  Dialgebra.circ' (R := R) x y

/-- Scoped infix notation `x ⋆[R] y` for the first dialgebra product `dotMul R x y`. -/
scoped notation:70 x:70 " ⋆[" R "] " y:71 => dotMul R x y

/-- Scoped infix notation `x ⋄[R] y` for the second dialgebra product `circMul R x y`. -/
scoped notation:70 x:70 " ⋄[" R "] " y:71 => circMul R x y

section OpsLemmas
variable [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

theorem dotMul_def (x y : P) :
    x ⋆[R] y = Dialgebra.dot' (R := R) x y := rfl
theorem circMul_def (x y : P) :
    x ⋄[R] y = Dialgebra.circ' (R := R) x y := rfl

@[simp] theorem zero_dotMul (y : P) : (0 : P) ⋆[R] y = 0 := by simp [dotMul_def]
@[simp] theorem dotMul_zero (x : P) : x ⋆[R] (0 : P) = 0 := by simp [dotMul_def]
theorem add_dotMul (x₁ x₂ y : P) : (x₁ + x₂) ⋆[R] y = x₁ ⋆[R] y + x₂ ⋆[R] y := by
  simp [dotMul_def]
theorem dotMul_add (x y₁ y₂ : P) : x ⋆[R] (y₁ + y₂) = x ⋆[R] y₁ + x ⋆[R] y₂ := by
  simp [dotMul_def]
theorem smul_dotMul (r : R) (x y : P) : (r • x) ⋆[R] y = r • (x ⋆[R] y) := by
  simp [dotMul_def]
theorem dotMul_smul (r : R) (x y : P) : x ⋆[R] (r • y) = r • (x ⋆[R] y) := by
  simp [dotMul_def]

@[simp] theorem zero_circMul (y : P) : (0 : P) ⋄[R] y = 0 := by simp [circMul_def]
@[simp] theorem circMul_zero (x : P) : x ⋄[R] (0 : P) = 0 := by simp [circMul_def]
theorem add_circMul (x₁ x₂ y : P) : (x₁ + x₂) ⋄[R] y = x₁ ⋄[R] y + x₂ ⋄[R] y := by
  simp [circMul_def]
theorem circMul_add (x y₁ y₂ : P) : x ⋄[R] (y₁ + y₂) = x ⋄[R] y₁ + x ⋄[R] y₂ := by
  simp [circMul_def]
theorem smul_circMul (r : R) (x y : P) : (r • x) ⋄[R] y = r • (x ⋄[R] y) := by
  simp [circMul_def]
theorem circMul_smul (r : R) (x y : P) : x ⋄[R] (r • y) = r • (x ⋄[R] y) := by
  simp [circMul_def]

variable (R) in
/-- Left multiplication operator `P_x(y) = x ⋆ y` for the first product. -/
def dotLeft (x : P) : Module.End R P := Dialgebra.dot' (R := R) x

variable (R) in
/-- Right multiplication operator `P'_x(y) = y ⋆ x` for the first product. -/
def dotRight (x : P) : Module.End R P := (Dialgebra.dot' (R := R)).flip x

variable (R) in
/-- Left multiplication operator `Q_x(y) = x ⋄ y` for the second product. -/
def circLeft (x : P) : Module.End R P := Dialgebra.circ' (R := R) x

variable (R) in
/-- Right multiplication operator `Q'_x(y) = y ⋄ x` for the second product. -/
def circRight (x : P) : Module.End R P := (Dialgebra.circ' (R := R)).flip x

@[simp, grind =] theorem dotLeft_apply (x y : P) : dotLeft R x y = x ⋆[R] y := rfl
@[simp, grind =] theorem dotRight_apply (x y : P) : dotRight R x y = y ⋆[R] x := rfl
@[simp, grind =] theorem circLeft_apply (x y : P) : circLeft R x y = x ⋄[R] y := rfl
@[simp, grind =] theorem circRight_apply (x y : P) : circRight R x y = y ⋄[R] x := rfl

/-- Underlying first-operation `R`-algebra wrapper `P_A = (P, ·)` of a dialgebra. -/
@[ext]
structure AssocPart (R P : Type*) where
  /-- Underlying vector in `P`. -/
  val : P

/-- Underlying second-operation `R`-algebra wrapper `P_N = (P, ∘)` of a dialgebra. -/
@[ext]
structure NovikovPart (R P : Type*) where
  /-- Underlying vector in `P`. -/
  val : P

section Parts
variable (R P)

instance : Zero (AssocPart R P) := ⟨⟨0⟩⟩
instance : Add (AssocPart R P) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (AssocPart R P) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (AssocPart R P) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance {S : Type*} [SMul S P] : SMul S (AssocPart R P) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

instance : AddCommGroup (AssocPart R P) :=
  Function.Injective.addCommGroup AssocPart.val (fun _ _ ↦ AssocPart.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (AssocPart R P) :=
  Function.Injective.module R ⟨⟨AssocPart.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ AssocPart.ext) (fun _ _ ↦ rfl)

instance : NonUnitalNonAssocRing (AssocPart R P) where
  mul x y := ⟨x.val ⋆[R] y.val⟩
  left_distrib x y z := AssocPart.ext (dotMul_add x.val y.val z.val)
  right_distrib x y z := AssocPart.ext (add_dotMul x.val y.val z.val)
  zero_mul x := AssocPart.ext (zero_dotMul x.val)
  mul_zero x := AssocPart.ext (dotMul_zero x.val)

instance : IsScalarTower R (AssocPart R P) (AssocPart R P) :=
  ⟨fun r x y ↦ AssocPart.ext (smul_dotMul r x.val y.val)⟩

instance : SMulCommClass R (AssocPart R P) (AssocPart R P) :=
  ⟨fun r x y ↦ AssocPart.ext (dotMul_smul r x.val y.val).symm⟩

/-- Canonical `R`-linear equivalence identifying `P` with `AssocPart R P`. -/
def toAssocPart : P ≃ₗ[R] AssocPart R P where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite R P] : Module.Finite R (AssocPart R P) :=
  Module.Finite.equiv (toAssocPart R P)

instance : Zero (NovikovPart R P) := ⟨⟨0⟩⟩
instance : Add (NovikovPart R P) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance : Neg (NovikovPart R P) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance : Sub (NovikovPart R P) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance {S : Type*} [SMul S P] : SMul S (NovikovPart R P) := ⟨fun s x ↦ ⟨s • x.val⟩⟩

instance : AddCommGroup (NovikovPart R P) :=
  Function.Injective.addCommGroup NovikovPart.val (fun _ _ ↦ NovikovPart.ext)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance : Module R (NovikovPart R P) :=
  Function.Injective.module R ⟨⟨NovikovPart.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ ↦ NovikovPart.ext) (fun _ _ ↦ rfl)

instance : NonUnitalNonAssocRing (NovikovPart R P) where
  mul x y := ⟨x.val ⋄[R] y.val⟩
  left_distrib x y z := NovikovPart.ext (circMul_add x.val y.val z.val)
  right_distrib x y z := NovikovPart.ext (add_circMul x.val y.val z.val)
  zero_mul x := NovikovPart.ext (zero_circMul x.val)
  mul_zero x := NovikovPart.ext (circMul_zero x.val)

instance : IsScalarTower R (NovikovPart R P) (NovikovPart R P) :=
  ⟨fun r x y ↦ NovikovPart.ext (smul_circMul r x.val y.val)⟩

instance : SMulCommClass R (NovikovPart R P) (NovikovPart R P) :=
  ⟨fun r x y ↦ NovikovPart.ext (circMul_smul r x.val y.val).symm⟩

/-- Canonical `R`-linear equivalence identifying `P` with `NovikovPart R P`. -/
def toNovikovPart : P ≃ₗ[R] NovikovPart R P where
  toFun x := ⟨x⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance [Module.Finite R P] : Module.Finite R (NovikovPart R P) :=
  Module.Finite.equiv (toNovikovPart R P)

end Parts

@[simp, grind =] theorem toAssocPart_apply (x : P) : (toAssocPart R P x).val = x := rfl
@[simp, grind =] theorem toAssocPart_symm_apply (x : AssocPart R P) :
    (toAssocPart R P).symm x = x.val := rfl
@[simp, grind =] theorem assocPart_mul_val (x y : AssocPart R P) :
    (x * y).val = x.val ⋆[R] y.val := rfl
@[simp, grind =] theorem toNovikovPart_apply (x : P) : (toNovikovPart R P x).val = x := rfl
@[simp, grind =] theorem toNovikovPart_symm_apply (x : NovikovPart R P) :
    (toNovikovPart R P).symm x = x.val := rfl
@[simp, grind =] theorem novikovPart_mul_val (x y : NovikovPart R P) :
    (x * y).val = x.val ⋄[R] y.val := rfl

end OpsLemmas
end Ops

/-! ### 1. Product submodules, subalgebras, ideals, and morphisms -/

section Substructures
variable (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

/-- The product `R`-submodule `I · J + I ∘ J` generated by all `x ⋆ y` and `x ⋄ y`
with `x ∈ I`, `y ∈ J`. -/
def mulSubmodule (I J : Submodule R P) : Submodule R P :=
  (NonAssocAlgebra.mulSubmodule R (I.map (toAssocPart R P).toLinearMap)
      (J.map (toAssocPart R P).toLinearMap)).map (toAssocPart R P).symm.toLinearMap ⊔
    (NonAssocAlgebra.mulSubmodule R (I.map (toNovikovPart R P).toLinearMap)
      (J.map (toNovikovPart R P).toLinearMap)).map (toNovikovPart R P).symm.toLinearMap

/-- First-product `R`-submodule `I ⋆ J`. -/
def dotSubmodule (I J : Submodule R P) : Submodule R P :=
  Submodule.span R {z : P | ∃ x ∈ I, ∃ y ∈ J, z = x ⋆[R] y}

/-- Second-product `R`-submodule `I ⋄ J`. -/
def circSubmodule (I J : Submodule R P) : Submodule R P :=
  Submodule.span R {z : P | ∃ x ∈ I, ∃ y ∈ J, z = x ⋄[R] y}

theorem dotSubmodule_def (I J : Submodule R P) :
    dotSubmodule R I J = Submodule.span R {z : P | ∃ x ∈ I, ∃ y ∈ J, z = x ⋆[R] y} := rfl

theorem circSubmodule_def (I J : Submodule R P) :
    circSubmodule R I J = Submodule.span R {z : P | ∃ x ∈ I, ∃ y ∈ J, z = x ⋄[R] y} := rfl

variable {R} in
theorem dotSubmodule_le_iff {I J K : Submodule R P} :
    dotSubmodule R I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x ⋆[R] y ∈ K := by
  rw [dotSubmodule, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

variable {R} in
theorem circSubmodule_le_iff {I J K : Submodule R P} :
    circSubmodule R I J ≤ K ↔ ∀ x ∈ I, ∀ y ∈ J, x ⋄[R] y ∈ K := by
  rw [circSubmodule, Submodule.span_le]
  exact ⟨fun h x hx y hy ↦ h ⟨x, hx, y, hy, rfl⟩, fun h _ ⟨x, hx, y, hy, hz⟩ ↦ hz ▸ h x hx y hy⟩

variable {R} in
theorem dotMul_mem_dotSubmodule {I J : Submodule R P} {x y : P} (hx : x ∈ I) (hy : y ∈ J) :
    x ⋆[R] y ∈ dotSubmodule R I J :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

variable {R} in
theorem circMul_mem_circSubmodule {I J : Submodule R P} {x y : P} (hx : x ∈ I) (hy : y ∈ J) :
    x ⋄[R] y ∈ circSubmodule R I J :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem mulSubmodule_eq_dotSubmodule_sup_circSubmodule (I J : Submodule R P) :
    mulSubmodule R I J = dotSubmodule R I J ⊔ circSubmodule R I J := by
  have h1 :
      (NonAssocAlgebra.mulSubmodule R (I.map (toAssocPart R P).toLinearMap)
        (J.map (toAssocPart R P).toLinearMap)).map (toAssocPart R P).symm.toLinearMap =
      dotSubmodule R I J := by
    rw [NonAssocAlgebra.mulSubmodule_def, Submodule.map_span, dotSubmodule]; congr 1; ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map,
      LinearEquiv.toLinearMap_eq_ofClass]
    refine ⟨fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, hz⟩ ↦
        ⟨x, hx, y, hy, hz.symm⟩,
      fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨toAssocPart R P x * toAssocPart R P y,
        ⟨toAssocPart R P x, ⟨x, hx, rfl⟩, toAssocPart R P y, ⟨y, hy, rfl⟩, rfl⟩,
        hz.symm⟩⟩
  have h2 :
      (NonAssocAlgebra.mulSubmodule R (I.map (toNovikovPart R P).toLinearMap)
        (J.map (toNovikovPart R P).toLinearMap)).map (toNovikovPart R P).symm.toLinearMap =
      circSubmodule R I J := by
    rw [NonAssocAlgebra.mulSubmodule_def, Submodule.map_span, circSubmodule]; congr 1; ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Submodule.mem_map,
      LinearEquiv.toLinearMap_eq_ofClass]
    refine ⟨fun ⟨_, ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩, hz⟩ ↦
        ⟨x, hx, y, hy, hz.symm⟩,
      fun ⟨x, hx, y, hy, hz⟩ ↦ ⟨toNovikovPart R P x * toNovikovPart R P y,
        ⟨toNovikovPart R P x, ⟨x, hx, rfl⟩, toNovikovPart R P y, ⟨y, hy, rfl⟩, rfl⟩,
        hz.symm⟩⟩
  rw [mulSubmodule, h1, h2]

variable {R} in
theorem mulSubmodule_le_iff {I J K : Submodule R P} :
    mulSubmodule R I J ≤ K ↔
      (∀ x ∈ I, ∀ y ∈ J, x ⋆[R] y ∈ K ∧ x ⋄[R] y ∈ K) := by
  rw [mulSubmodule_eq_dotSubmodule_sup_circSubmodule, sup_le_iff,
    dotSubmodule_le_iff, circSubmodule_le_iff]
  exact ⟨fun ⟨h1, h2⟩ x hx y hy ↦ ⟨h1 x hx y hy, h2 x hx y hy⟩,
    fun h ↦ ⟨fun x hx y hy ↦ (h x hx y hy).1, fun x hx y hy ↦ (h x hx y hy).2⟩⟩

variable {R} in
theorem dotMul_mem_mulSubmodule {I J : Submodule R P} {x y : P} (hx : x ∈ I) (hy : y ∈ J) :
    x ⋆[R] y ∈ mulSubmodule R I J := by
  rw [mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
  exact Submodule.mem_sup_left (dotMul_mem_dotSubmodule hx hy)

variable {R} in
theorem circMul_mem_mulSubmodule {I J : Submodule R P} {x y : P} (hx : x ∈ I) (hy : y ∈ J) :
    x ⋄[R] y ∈ mulSubmodule R I J := by
  rw [mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
  exact Submodule.mem_sup_right (circMul_mem_circSubmodule hx hy)

variable {R} in
@[gcongr, mono] theorem dotSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R P} (hI : I₁ ≤ I₂)
    (hJ : J₁ ≤ J₂) : dotSubmodule R I₁ J₁ ≤ dotSubmodule R I₂ J₂ :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hI hx, y, hJ hy, hz⟩

variable {R} in
@[gcongr, mono] theorem circSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R P} (hI : I₁ ≤ I₂)
    (hJ : J₁ ≤ J₂) : circSubmodule R I₁ J₁ ≤ circSubmodule R I₂ J₂ :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, hz⟩ ↦ ⟨x, hI hx, y, hJ hy, hz⟩

variable {R} in
@[gcongr, mono] theorem mulSubmodule_mono {I₁ I₂ J₁ J₂ : Submodule R P} (hI : I₁ ≤ I₂)
    (hJ : J₁ ≤ J₂) : mulSubmodule R I₁ J₁ ≤ mulSubmodule R I₂ J₂ := by
  rw [mulSubmodule_eq_dotSubmodule_sup_circSubmodule,
    mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
  exact sup_le_sup (dotSubmodule_mono hI hJ) (circSubmodule_mono hI hJ)

/-- Predicate stating that an `R`-submodule `A` of a dialgebra `P` is a dialgebra subalgebra:
`A · A + A ∘ A ⊆ A`. -/
def IsSubalgebra (A : Submodule R P) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ⋆[R] y ∈ A ∧ x ⋄[R] y ∈ A

theorem isSubalgebra_def (A : Submodule R P) :
    IsSubalgebra R A = (∀ x ∈ A, ∀ y ∈ A, x ⋆[R] y ∈ A ∧ x ⋄[R] y ∈ A) := rfl

@[simp, grind =] theorem isSubalgebra_iff (A : Submodule R P) :
    IsSubalgebra R A ↔ mulSubmodule R A A ≤ A :=
  mulSubmodule_le_iff.symm

/-- Predicate stating that an `R`-submodule `I` of a dialgebra `P` is a two-sided ideal:
`I · P + P · I + I ∘ P + P ∘ I ⊆ I`. -/
def IsIdeal (I : Submodule R P) : Prop :=
  (∀ x ∈ I, ∀ y : P, x ⋆[R] y ∈ I ∧ y ⋆[R] x ∈ I ∧ x ⋄[R] y ∈ I ∧ y ⋄[R] x ∈ I)

theorem isIdeal_def (I : Submodule R P) :
    IsIdeal R I =
      (∀ x ∈ I, ∀ y : P, x ⋆[R] y ∈ I ∧ y ⋆[R] x ∈ I ∧ x ⋄[R] y ∈ I ∧ y ⋄[R] x ∈ I) := rfl

variable {R} in
theorem IsIdeal.isSubalgebra {I : Submodule R P} (hI : IsIdeal R I) : IsSubalgebra R I :=
  fun x hx y _ ↦ ⟨(hI x hx y).1, (hI x hx y).2.2.1⟩

theorem isIdeal_top_isSubalgebra : IsSubalgebra R (⊤ : Submodule R P) :=
  fun _ _ _ _ ↦ ⟨Submodule.mem_top, Submodule.mem_top⟩

variable {R} in
theorem IsIdeal.toAssocPart {I : Submodule R P} (hI : IsIdeal R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (I.map (toAssocPart R P).toLinearMap) := by
  refine ⟨fun a _ hx ↦ ?_, fun _ hx a ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨x, hxI, rfl⟩
    exact Submodule.mem_map.mpr ⟨a.val ⋆[R] x, (hI x hxI a.val).2.1, rfl⟩
  · rcases Submodule.mem_map.mp hx with ⟨x, hxI, rfl⟩
    exact Submodule.mem_map.mpr ⟨x ⋆[R] a.val, (hI x hxI a.val).1, rfl⟩

variable {R} in
theorem IsIdeal.toNovikovPart {I : Submodule R P} (hI : IsIdeal R I) :
    NonAssocAlgebra.IsTwoSidedIdealSubmodule R (I.map (toNovikovPart R P).toLinearMap) := by
  refine ⟨fun a _ hx ↦ ?_, fun _ hx a ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨x, hxI, rfl⟩
    exact Submodule.mem_map.mpr ⟨a.val ⋄[R] x, (hI x hxI a.val).2.2.2, rfl⟩
  · rcases Submodule.mem_map.mp hx with ⟨x, hxI, rfl⟩
    exact Submodule.mem_map.mpr ⟨x ⋄[R] a.val, (hI x hxI a.val).2.2.1, rfl⟩

theorem isIdeal_bot : IsIdeal R (⊥ : Submodule R P) := fun x hx y ↦ by
  simp only [Submodule.mem_bot] at hx; subst hx; simp

theorem isIdeal_top : IsIdeal R (⊤ : Submodule R P) := fun _ _ _ ↦
  ⟨Submodule.mem_top, Submodule.mem_top, Submodule.mem_top, Submodule.mem_top⟩

theorem IsIdeal.sup {I J : Submodule R P} (hI : IsIdeal R I) (hJ : IsIdeal R J) :
    IsIdeal R (I ⊔ J) := by
  intro z hz y
  rcases Submodule.mem_sup.mp hz with ⟨u, hu, v, hv, rfl⟩
  rw [add_dotMul, dotMul_add, add_circMul, circMul_add]
  exact ⟨Submodule.add_mem_sup (hI u hu y).1 (hJ v hv y).1,
    Submodule.add_mem_sup (hI u hu y).2.1 (hJ v hv y).2.1,
    Submodule.add_mem_sup (hI u hu y).2.2.1 (hJ v hv y).2.2.1,
    Submodule.add_mem_sup (hI u hu y).2.2.2 (hJ v hv y).2.2.2⟩

theorem IsIdeal.inf {I J : Submodule R P} (hI : IsIdeal R I) (hJ : IsIdeal R J) :
    IsIdeal R (I ⊓ J) := fun x ⟨hxI, hxJ⟩ y ↦
  ⟨⟨(hI x hxI y).1, (hJ x hxJ y).1⟩, ⟨(hI x hxI y).2.1, (hJ x hxJ y).2.1⟩,
   ⟨(hI x hxI y).2.2.1, (hJ x hxJ y).2.2.1⟩, ⟨(hI x hxI y).2.2.2, (hJ x hxJ y).2.2.2⟩⟩

theorem IsIdeal.biSup {ι : Type*} (p : ι → Prop) (f : ι → Submodule R P)
    (hf : ∀ i : ι, p i → IsIdeal R (f i)) :
    IsIdeal R (⨆ (i : ι) (_ : p i), f i) := by
  intro x hx y
  have h1 : ⨆ (i : ι) (_ : p i), f i ≤
      (⨆ (i : ι) (_ : p i), f i).comap (dotRight R y) :=
    iSup₂_le fun i hi z hz ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi (hf i hi z hz y).1
  have h2 : ⨆ (i : ι) (_ : p i), f i ≤
      (⨆ (i : ι) (_ : p i), f i).comap (dotLeft R y) :=
    iSup₂_le fun i hi z hz ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi (hf i hi z hz y).2.1
  have h3 : ⨆ (i : ι) (_ : p i), f i ≤
      (⨆ (i : ι) (_ : p i), f i).comap (circRight R y) :=
    iSup₂_le fun i hi z hz ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi (hf i hi z hz y).2.2.1
  have h4 : ⨆ (i : ι) (_ : p i), f i ≤
      (⨆ (i : ι) (_ : p i), f i).comap (circLeft R y) :=
    iSup₂_le fun i hi z hz ↦ Submodule.mem_iSup_of_mem i <|
      Submodule.mem_iSup_of_mem hi (hf i hi z hz y).2.2.2
  exact ⟨h1 hx, h2 hx, h3 hx, h4 hx⟩

/-- A dialgebra subalgebra `A` inherits a `Dialgebra R A` structure. -/
@[instance_reducible]
def subalgebraDialgebra {A : Submodule R P} (hA : IsSubalgebra R A) :
    Dialgebra R A where
  dot' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.1 ⋆[R] y.1, (hA x.1 x.2 y.1 y.2).1⟩
          map_add' := fun _ _ ↦ Subtype.ext (dotMul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (dotMul_smul _ _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_dotMul _ _ _)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (smul_dotMul _ _ _) }
  circ' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ ⟨x.1 ⋄[R] y.1, (hA x.1 x.2 y.1 y.2).2⟩
          map_add' := fun _ _ ↦ Subtype.ext (circMul_add _ _ _)
          map_smul' := fun _ _ ↦ Subtype.ext (circMul_smul _ _ _) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (add_circMul _ _ _)
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ Subtype.ext (smul_circMul _ _ _) }

theorem subalgebra_dotMul_val {A : Submodule R P} (hA : IsSubalgebra R A)
    (x y : A) :
    let _ := subalgebraDialgebra R hA
    (x ⋆[R] y : A).1 = x.1 ⋆[R] y.1 := rfl

theorem subalgebra_circMul_val {A : Submodule R P} (hA : IsSubalgebra R A)
    (x y : A) :
    let _ := subalgebraDialgebra R hA
    (x ⋄[R] y : A).1 = x.1 ⋄[R] y.1 := rfl

end Substructures

section HomAndEquiv
/-- A dialgebra morphism between two `R`-dialgebras preserving addition, scalar multiplication,
`⋆`, and `⋄`. -/
structure Hom (R P Q : Type*) [CommRing R] [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] [Dialgebra R P] [Dialgebra R Q] extends P →ₗ[R] Q where
  /-- Preservation of the first dialgebra product `x ⋆ y`. -/
  map_dot' (x y : P) : toFun (x ⋆[R] y) = toFun x ⋆[R] toFun y
  /-- Preservation of the second dialgebra product `x ⋄ y`. -/
  map_circ' (x y : P) : toFun (x ⋄[R] y) = toFun x ⋄[R] toFun y

/-- A dialgebra isomorphism between two `R`-dialgebras. -/
structure Equiv (R P Q : Type*) [CommRing R] [AddCommGroup P] [AddCommGroup Q]
    [Module R P] [Module R Q] [Dialgebra R P] [Dialgebra R Q] extends P ≃ₗ[R] Q where
  /-- Preservation of the first dialgebra product `x ⋆ y`. -/
  map_dot' (x y : P) : toFun (x ⋆[R] y) = toFun x ⋆[R] toFun y
  /-- Preservation of the second dialgebra product `x ⋄ y`. -/
  map_circ' (x y : P) : toFun (x ⋄[R] y) = toFun x ⋄[R] toFun y

section HomEquivAPI
variable {R P Q : Type*} [CommRing R] [AddCommGroup P] [AddCommGroup Q]
  [Module R P] [Module R Q] [Dialgebra R P] [Dialgebra R Q]

instance : FunLike (Hom R P Q) P Q where
  coe f := f.toFun
  coe_injective f g h := by
    rcases f with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
    rcases g with ⟨⟨⟨_, _⟩, _⟩, _, _⟩
    congr

@[ext] theorem Hom.ext {f g : Hom R P Q} (h : ∀ x : P, f x = g x) : f = g :=
  DFunLike.ext f g h
@[simp, grind =] theorem Hom.map_add (f : Hom R P Q) (x y : P) : f (x + y) = f x + f y :=
  f.map_add' x y
@[simp, grind =] theorem Hom.map_smul (f : Hom R P Q) (r : R) (x : P) :
    f (r • x) = r • f x := f.map_smul' r x
@[simp, grind =] theorem Hom.map_zero (f : Hom R P Q) : f 0 = 0 := f.toLinearMap.map_zero
@[simp, grind =] theorem Hom.map_dot (f : Hom R P Q) (x y : P) :
    f (x ⋆[R] y) = f x ⋆[R] f y := f.map_dot' x y
@[simp, grind =] theorem Hom.map_circ (f : Hom R P Q) (x y : P) :
    f (x ⋄[R] y) = f x ⋄[R] f y := f.map_circ' x y

/-- Kernel of a dialgebra morphism as an `R`-submodule of the domain. -/
def Hom.ker (f : Hom R P Q) : Submodule R P := LinearMap.ker f.toLinearMap

@[simp, grind =] theorem Hom.mem_ker (f : Hom R P Q) {x : P} : x ∈ f.ker ↔ f x = 0 :=
  LinearMap.mem_ker

/-- Image of a dialgebra morphism as an `R`-submodule of the codomain. -/
def Hom.range (f : Hom R P Q) : Submodule R Q := LinearMap.range f.toLinearMap

@[simp, grind =] theorem Hom.mem_range (f : Hom R P Q) {y : Q} :
    y ∈ f.range ↔ ∃ x : P, f x = y :=
  LinearMap.mem_range

variable (R) in
/-- Inclusion dialgebra morphism from a subalgebra `A` into `P`. -/
def subtypeHom {A : Submodule R P} (hA : IsSubalgebra R A) :
    @Hom R A P _ _ _ _ _ (subalgebraDialgebra R hA) _ :=
  let _ := subalgebraDialgebra R hA
  { toLinearMap := A.subtype
    map_dot' := fun _ _ ↦ rfl
    map_circ' := fun _ _ ↦ rfl }

@[simp, grind =] theorem subtypeHom_apply {A : Submodule R P} (hA : IsSubalgebra R A) (x : A) :
    subtypeHom R hA x = x.1 := rfl

end HomEquivAPI
end HomAndEquiv

section QuotientAndChief
variable (R : Type*) {P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

/-- Quotient dialgebra structure on `P ⧸ I` when `I` is an ideal of `P`. -/
@[instance_reducible]
def quotientDialgebra {I : Submodule R P} (hI : IsIdeal R I) : Dialgebra R (P ⧸ I) where
  dot' := I.liftQ
    { toFun := fun x ↦ I.liftQ (I.mkQ.comp (dotLeft R x)) fun _ hy ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, dotLeft_apply]
        exact (hI _ hy x).2.1
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦
        congrArg Submodule.Quotient.mk (add_dotMul _ _ _)
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦
        congrArg Submodule.Quotient.mk (smul_dotMul _ _ _) }
    fun _ hx ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, dotLeft_apply, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hI _ hx y).1
  circ' := I.liftQ
    { toFun := fun x ↦ I.liftQ (I.mkQ.comp (circLeft R x)) fun _ hy ↦ by
        simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero, circLeft_apply]
        exact (hI _ hy x).2.2.2
      map_add' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦
        congrArg Submodule.Quotient.mk (add_circMul _ _ _)
      map_smul' := fun _ _ ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun _ ↦
        congrArg Submodule.Quotient.mk (smul_circMul _ _ _) }
    fun _ hx ↦ LinearMap.ext fun y ↦ Submodule.Quotient.induction_on _ y fun y ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Submodule.liftQ_apply, LinearMap.comp_apply,
        Submodule.mkQ_apply, circLeft_apply, LinearMap.zero_apply]
      exact (Submodule.Quotient.mk_eq_zero I).mpr (hI _ hx y).2.2.1

theorem mk_dotMul {I : Submodule R P} (hI : IsIdeal R I) (x y : P) :
    let _ := quotientDialgebra R hI
    (Submodule.Quotient.mk x : P ⧸ I) ⋆[R] Submodule.Quotient.mk y =
      Submodule.Quotient.mk (x ⋆[R] y) := rfl

theorem mk_circMul {I : Submodule R P} (hI : IsIdeal R I) (x y : P) :
    let _ := quotientDialgebra R hI
    (Submodule.Quotient.mk x : P ⧸ I) ⋄[R] Submodule.Quotient.mk y =
      Submodule.Quotient.mk (x ⋄[R] y) := rfl

/-- Canonical quotient dialgebra morphism `P → P ⧸ I`. -/
def mkQHom {I : Submodule R P} (hI : IsIdeal R I) :
    @Hom R P (P ⧸ I) _ _ _ _ _ _ (quotientDialgebra R hI) :=
  let _ := quotientDialgebra R hI
  { toLinearMap := I.mkQ
    map_dot' := fun _ _ ↦ rfl
    map_circ' := fun _ _ ↦ rfl }

@[simp, grind =] theorem mkQHom_apply {I : Submodule R P} (hI : IsIdeal R I) (x : P) :
    mkQHom R hI x = Submodule.Quotient.mk x := rfl

variable (P) in
/-- A dialgebra `P` is *abelian* if both operations vanish identically: `x ⋆ y = 0` and
`x ⋄ y = 0` for all `x, y ∈ P`. -/
def IsAbelian : Prop := ∀ x y : P, x ⋆[R] y = 0 ∧ x ⋄[R] y = 0

theorem isAbelian_def : IsAbelian R P = (∀ x y : P, x ⋆[R] y = 0 ∧ x ⋄[R] y = 0) := rfl

/-- A nonzero ideal `B` of a dialgebra `P` is a *minimal ideal* if the only ideals of `P`
contained in `B` are `⊥` and `B`. -/
def IsMinimalIdeal (B : Submodule R P) : Prop :=
  IsIdeal R B ∧ B ≠ ⊥ ∧ ∀ I : Submodule R P, IsIdeal R I → I ≤ B → I = ⊥ ∨ I = B

theorem isMinimalIdeal_def (B : Submodule R P) :
    IsMinimalIdeal R B =
      (IsIdeal R B ∧ B ≠ ⊥ ∧ ∀ I : Submodule R P, IsIdeal R I → I ≤ B → I = ⊥ ∨ I = B) := rfl

/-- For ideals `C < B`, `B ⧸ C` is a *chief factor* of `P` if the image of `B` in `P ⧸ C` is a
minimal ideal of `P ⧸ C`. -/
def IsChiefFactor (C B : Submodule R P) : Prop :=
  IsIdeal R C ∧ IsIdeal R B ∧ C < B ∧
    ∀ I : Submodule R P, IsIdeal R I → C ≤ I → I ≤ B → I = C ∨ I = B

theorem isChiefFactor_def (C B : Submodule R P) :
    IsChiefFactor R C B =
      (IsIdeal R C ∧ IsIdeal R B ∧ C < B ∧
        ∀ I : Submodule R P, IsIdeal R I → C ≤ I → I ≤ B → I = C ∨ I = B) := rfl

theorem IsChiefFactor.minimal_quotient {C B : Submodule R P} (h : IsChiefFactor R C B) :
    let _ := quotientDialgebra R h.1
    IsMinimalIdeal R (B.map C.mkQ) := by
  let _ : Dialgebra R (P ⧸ C) := quotientDialgebra R h.1
  refine ⟨fun z hz w ↦ ?_, fun hbot ↦ ?_, fun I' hI' hIB ↦ ?_⟩
  · rcases Submodule.mem_map.mp hz with ⟨x, hxB, rfl⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective C w
    exact ⟨Submodule.mem_map.mpr ⟨x ⋆[R] y, (h.2.1 x hxB y).1, rfl⟩,
      Submodule.mem_map.mpr ⟨y ⋆[R] x, (h.2.1 x hxB y).2.1, rfl⟩,
      Submodule.mem_map.mpr ⟨x ⋄[R] y, (h.2.1 x hxB y).2.2.1, rfl⟩,
      Submodule.mem_map.mpr ⟨y ⋄[R] x, (h.2.1 x hxB y).2.2.2, rfl⟩⟩
  · have hBC : B ≤ C := by
      intro x hxB
      have hm : C.mkQ x ∈ (⊥ : Submodule R (P ⧸ C)) := hbot ▸ Submodule.mem_map_of_mem hxB
      rwa [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hm
    exact h.2.2.1.not_ge hBC
  · let I := I'.comap C.mkQ
    have hCI : C ≤ I := fun c hc ↦ by
      change C.mkQ c ∈ I'
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hc]
      exact I'.zero_mem
    have hIB' : I ≤ B := fun x hx ↦ by
      have hx' : C.mkQ x ∈ B.map C.mkQ := hIB hx
      rcases Submodule.mem_map.mp hx' with ⟨b, hbB, hcb⟩
      have hsub : x - b ∈ C := (Submodule.Quotient.mk_eq_zero C).mp (by
        change C.mkQ (x - b) = 0; rw [map_sub, hcb, sub_self])
      have : x = (x - b) + b := by abel
      rw [this]; exact B.add_mem (h.2.2.1.le hsub) hbB
    have hIideal : IsIdeal R I := fun x hx y ↦ by
      change C.mkQ (x ⋆[R] y) ∈ I' ∧ C.mkQ (y ⋆[R] x) ∈ I' ∧
        C.mkQ (x ⋄[R] y) ∈ I' ∧ C.mkQ (y ⋄[R] x) ∈ I'
      exact hI' (C.mkQ x) hx (C.mkQ y)
    rcases h.2.2.2 I hIideal hCI hIB' with heq | heq
    · left; rw [eq_bot_iff]; intro z hz
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective C z
      have hxI : x ∈ I := hz
      rw [heq] at hxI
      exact (Submodule.Quotient.mk_eq_zero C).mpr hxI
    · right; refine le_antisymm hIB fun z hz ↦ ?_
      rcases Submodule.mem_map.mp hz with ⟨x, hxB, rfl⟩
      rw [← heq] at hxB; exact hxB

end QuotientAndChief

section FiniteDimChief
theorem IsIdeal.exists_isMinimalIdeal_le {K P : Type*} [Field K] [AddCommGroup P]
    [Module K P] [Dialgebra K P] [FiniteDimensional K P] {I : Submodule K P}
    (hI : IsIdeal K I) (hIne : I ≠ ⊥) :
    ∃ B : Submodule K P, B ≤ I ∧ IsMinimalIdeal K B := by
  let S : Set (Submodule K P) := {J | IsIdeal K J ∧ J ≤ I ∧ J ≠ ⊥}
  let F : Set ℕ := (fun J : Submodule K P ↦ Module.finrank K J) '' S
  have hFne : F.Nonempty := ⟨_, I, ⟨hI, le_rfl, hIne⟩, rfl⟩
  rcases Nat.sInf_mem hFne with ⟨B, ⟨hBideal, hBI, hBne⟩, hBrank⟩
  refine ⟨B, hBI, hBideal, hBne, fun J hJ hJB ↦ ?_⟩
  by_cases hJne : J = ⊥
  · exact Or.inl hJne
  · right
    have hmem : J ∈ S := ⟨hJ, hJB.trans hBI, hJne⟩
    have hle : Module.finrank K B ≤ Module.finrank K J := by
      have hBr' : Module.finrank K B = sInf F := hBrank
      rw [hBr']; exact Nat.sInf_le ⟨J, hmem, rfl⟩
    exact Submodule.eq_of_le_of_finrank_eq hJB
      (le_antisymm (Submodule.finrank_mono hJB) hle)

/-- A chief series of a finite-dimensional dialgebra `P` from ideal `C` to ideal `B`. -/
structure ChiefSeries (K P : Type*) [Field K] [AddCommGroup P] [Module K P] [Dialgebra K P]
    (C B : Submodule K P) where
  /-- Number of steps `r` in `C = C₀ < C₁ < ... < C_r = B`. -/
  length : ℕ
  /-- The chain of ideals `C_i` (`0 ≤ i ≤ r`). -/
  term : Fin (length + 1) → Submodule K P
  /-- Start at `C`. -/
  term_zero : term 0 = C
  /-- End at `B`. -/
  term_last : term (Fin.last length) = B
  /-- Each term is an ideal of `P`. -/
  isIdeal : ∀ i : Fin (length + 1), IsIdeal K (term i)
  /-- Each consecutive quotient is a chief factor. -/
  step_chief : ∀ i : Fin length, IsChiefFactor K (term i.castSucc) (term i.succ)

theorem exists_chiefSeries {K P : Type*} [Field K] [AddCommGroup P] [Module K P] [Dialgebra K P]
    [FiniteDimensional K P] {C B : Submodule K P} (hC : IsIdeal K C) (hB : IsIdeal K B)
    (hCB : C ≤ B) : Nonempty (ChiefSeries K P C B) := by
  have haux : ∀ d : ℕ, ∀ C' : Submodule K P, IsIdeal K C' → C' ≤ B →
      Module.finrank K B - Module.finrank K C' ≤ d → Nonempty (ChiefSeries K P C' B) := by
    intro d
    induction d with
    | zero =>
      intro C' hC' hC'B hdiff
      have hle : Module.finrank K C' ≤ Module.finrank K B := Submodule.finrank_mono hC'B
      have hfin : Module.finrank K C' = Module.finrank K B := by omega
      have heq : C' = B := Submodule.eq_of_le_of_finrank_eq hC'B hfin
      subst heq
      exact ⟨{
        length := 0
        term := fun _ ↦ C'
        term_zero := rfl
        term_last := rfl
        isIdeal := fun _ ↦ hC'
        step_chief := fun i ↦ Fin.elim0 i }⟩
    | succ d ih =>
      intro C' hC' hC'B hdiff
      by_cases hEq : C' = B
      · subst hEq
        exact ⟨{
          length := 0
          term := fun _ ↦ C'
          term_zero := rfl
          term_last := rfl
          isIdeal := fun _ ↦ hC'
          step_chief := fun i ↦ Fin.elim0 i }⟩
      · have hlt : C' < B := lt_of_le_of_ne hC'B hEq
        let S : Set (Submodule K P) := {J | IsIdeal K J ∧ C' < J ∧ J ≤ B}
        let F : Set ℕ := (fun J : Submodule K P ↦ Module.finrank K J) '' S
        have hFne : F.Nonempty := ⟨_, B, ⟨hB, hlt, le_rfl⟩, rfl⟩
        rcases Nat.sInf_mem hFne with ⟨C₁, ⟨hC₁ideal, hC'ltC₁, hC₁B⟩, hC₁rank⟩
        have hchief : IsChiefFactor K C' C₁ := by
          refine ⟨hC', hC₁ideal, hC'ltC₁, fun J hJ hC'J hJC₁ ↦ ?_⟩
          by_cases hJeq : J = C'
          · exact Or.inl hJeq
          · right
            have hJmem : J ∈ S := ⟨hJ, lt_of_le_of_ne hC'J (Ne.symm hJeq), hJC₁.trans hC₁B⟩
            have hle : Module.finrank K C₁ ≤ Module.finrank K J := by
              have hC₁r' : Module.finrank K C₁ = sInf F := hC₁rank
              rw [hC₁r']; exact Nat.sInf_le ⟨J, hJmem, rfl⟩
            exact Submodule.eq_of_le_of_finrank_eq hJC₁
              (le_antisymm (Submodule.finrank_mono hJC₁) hle)
        have hltRank : Module.finrank K C' < Module.finrank K C₁ :=
          Submodule.finrank_lt_finrank_of_lt hC'ltC₁
        have hdiff' : Module.finrank K B - Module.finrank K C₁ ≤ d := by
          have : Module.finrank K C₁ ≤ Module.finrank K B := Submodule.finrank_mono hC₁B
          omega
        rcases ih C₁ hC₁ideal hC₁B hdiff' with ⟨cs⟩
        refine ⟨{
          length := cs.length + 1
          term := Fin.cons C' cs.term
          term_zero := rfl
          term_last := by
            rw [Fin.cons_last]; exact cs.term_last
          isIdeal := Fin.cases hC' cs.isIdeal
          step_chief := fun i ↦ by
            refine Fin.cases ?_ (fun j ↦ ?_) i
            · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one,
                Fin.cons_one, cs.term_zero]
              exact hchief
            · simp only [Fin.castSucc_succ, Fin.cons_succ]
              exact cs.step_chief j }⟩
  exact haux (Module.finrank K B) C hC hCB (Nat.sub_le _ _)

end FiniteDimChief

/-! ### 2. Dialgebra series and Proposition 2.2 -/

section Series
variable (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]

/-- Derived series of a submodule `A` of a dialgebra:
`A^{(0)} = A`, `A^{(n+1)} = A^{(n)} · A^{(n)} + A^{(n)} ∘ A^{(n)}`. -/
def derivedSeries (A : Submodule R P) : ℕ → Submodule R P
  | 0 => A
  | n + 1 => mulSubmodule R (derivedSeries A n) (derivedSeries A n)

@[simp, grind =] theorem derivedSeries_zero (A : Submodule R P) : derivedSeries R P A 0 = A := rfl
@[simp, grind =] theorem derivedSeries_succ (A : Submodule R P) (n : ℕ) :
    derivedSeries R P A (n + 1) =
      mulSubmodule R (derivedSeries R P A n) (derivedSeries R P A n) := rfl

/-- A submodule (subalgebra) `A` of a dialgebra is *solvable* if `A^{(m)} = ⊥` for some `m`. -/
def IsSolvable (A : Submodule R P) : Prop := ∃ m : ℕ, derivedSeries R P A m = ⊥
theorem isSolvable_def (A : Submodule R P) :
    IsSolvable R P A = (∃ m : ℕ, derivedSeries R P A m = ⊥) := rfl
@[simp, grind =] theorem isSolvable_iff (A : Submodule R P) :
    IsSolvable R P A ↔ ∃ m : ℕ, derivedSeries R P A m = ⊥ := Iff.rfl

/-- Lower central series of a submodule `A` of a dialgebra:
`A^1 = A`, `A^n = ∑_{i=1}^{n-1} (A^i · A^{n-i} + A^i ∘ A^{n-i})` for `n ≥ 2`
(with `lowerPower R P A 0 = A`). -/
def lowerPower (A : Submodule R P) : ℕ → Submodule R P
  | 0 => A
  | 1 => A
  | k + 2 =>
      ⨆ (i : Fin (k + 1)),
        mulSubmodule R (lowerPower A (i.val + 1)) (lowerPower A (k + 1 - i.val))
termination_by n => n
decreasing_by all_goals omega

@[simp, grind =] theorem lowerPower_zero (A : Submodule R P) :
    lowerPower R P A 0 = A := by rw [lowerPower]
@[simp, grind =] theorem lowerPower_one (A : Submodule R P) :
    lowerPower R P A 1 = A := by rw [lowerPower]
@[simp, grind =] theorem lowerPower_two (A : Submodule R P) :
    lowerPower R P A 2 = mulSubmodule R A A := by
  rw [lowerPower]
  simp only [Nat.reduceAdd, iSup_unique, Fin.val_eq_zero, zero_add, Nat.sub_zero, lowerPower_one]

theorem lowerPower_eq_iSup (A : Submodule R P) {k : ℕ} (hk : 2 ≤ k) :
    lowerPower R P A k =
      ⨆ i ∈ Finset.Ico 1 k,
        mulSubmodule R (lowerPower R P A i) (lowerPower R P A (k - i)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [lowerPower]
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun j hj ↦ ?_)
  · have hi : i.val + 1 ∈ Finset.Ico 1 (m + 2) := by simp only [Finset.mem_Ico]; omega
    rw [show m + 1 - i.val = m + 2 - (i.val + 1) by omega]
    exact le_iSup₂ (f := fun j _ ↦
      mulSubmodule R (lowerPower R P A j) (lowerPower R P A (m + 2 - j))) (i.val + 1) hi
  · simp only [Finset.mem_Ico] at hj
    let idx : Fin (m + 1) := ⟨j - 1, by omega⟩
    rw [show m + 2 - j = m + 1 - idx.val by simp [idx]; omega,
      show j = idx.val + 1 by simp [idx]; omega]
    exact le_iSup (fun i : Fin (m + 1) ↦
      mulSubmodule R (lowerPower R P A (i.val + 1)) (lowerPower R P A (m + 1 - i.val))) idx

variable {R P} in
theorem dotMul_mem_lowerPower {A : Submodule R P} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : P} (hx : x ∈ lowerPower R P A i) (hy : y ∈ lowerPower R P A j) :
    x ⋆[R] y ∈ lowerPower R P A (i + j) := by
  rw [lowerPower_eq_iSup R P A (by omega)]
  have hiMem : i ∈ Finset.Ico 1 (i + j) := by simp only [Finset.mem_Ico]; omega
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiMem ?_)
  rw [Nat.add_sub_cancel_left]; exact dotMul_mem_mulSubmodule hx hy

variable {R P} in
theorem circMul_mem_lowerPower {A : Submodule R P} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    {x y : P} (hx : x ∈ lowerPower R P A i) (hy : y ∈ lowerPower R P A j) :
    x ⋄[R] y ∈ lowerPower R P A (i + j) := by
  rw [lowerPower_eq_iSup R P A (by omega)]
  have hiMem : i ∈ Finset.Ico 1 (i + j) := by simp only [Finset.mem_Ico]; omega
  refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hiMem ?_)
  rw [Nat.add_sub_cancel_left]; exact circMul_mem_mulSubmodule hx hy

variable {R P} in
theorem mulSubmodule_lowerPower_le {A : Submodule R P} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mulSubmodule R (lowerPower R P A i) (lowerPower R P A j) ≤ lowerPower R P A (i + j) :=
  mulSubmodule_le_iff.mpr fun _ hx _ hy ↦
    ⟨dotMul_mem_lowerPower hi hj hx hy, circMul_mem_lowerPower hi hj hx hy⟩

/-- A submodule (subalgebra) `A` of a dialgebra is *nilpotent* if `A^m = ⊥` for some `m ≥ 1`. -/
def IsNilpotent (A : Submodule R P) : Prop := ∃ m ≥ 1, lowerPower R P A m = ⊥
theorem isNilpotent_def (A : Submodule R P) :
    IsNilpotent R P A = (∃ m ≥ 1, lowerPower R P A m = ⊥) := rfl
@[simp, grind =] theorem isNilpotent_iff (A : Submodule R P) :
    IsNilpotent R P A ↔ ∃ m ≥ 1, lowerPower R P A m = ⊥ := Iff.rfl

/-- Right-power series of `A`: `A_L^1 = A`, `A_L^n = A_L^{n-1} · A + A_L^{n-1} ∘ A` for `n ≥ 2`. -/
def rightPower (A : Submodule R P) : ℕ → Submodule R P
  | 0 => A
  | 1 => A
  | n + 2 => mulSubmodule R (rightPower A (n + 1)) A

@[simp, grind =] theorem rightPower_zero (A : Submodule R P) : rightPower R P A 0 = A := rfl
@[simp, grind =] theorem rightPower_one (A : Submodule R P) : rightPower R P A 1 = A := rfl
@[simp, grind =] theorem rightPower_succ (A : Submodule R P) {n : ℕ} (hn : 1 ≤ n) :
    rightPower R P A (n + 1) = mulSubmodule R (rightPower R P A n) A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- A submodule (subalgebra) `A` of a dialgebra is *right nilpotent* if `A_L^n = ⊥`
for some `n ≥ 1`. -/
def IsRightNilpotent (A : Submodule R P) : Prop := ∃ n ≥ 1, rightPower R P A n = ⊥
theorem isRightNilpotent_def (A : Submodule R P) :
    IsRightNilpotent R P A = (∃ n ≥ 1, rightPower R P A n = ⊥) := rfl
@[simp, grind =] theorem isRightNilpotent_iff (A : Submodule R P) :
    IsRightNilpotent R P A ↔ ∃ n ≥ 1, rightPower R P A n = ⊥ := Iff.rfl

/-- `A` is *right nilpotent of index `n`* if `n` is the minimal positive integer with
`A_L^n = ⊥`. -/
def IsRightNilpotentOfIndex (A : Submodule R P) (n : ℕ) : Prop :=
  1 ≤ n ∧ rightPower R P A n = ⊥ ∧ ∀ m, 1 ≤ m → m < n → rightPower R P A m ≠ ⊥

/-- Left-power series of `A`: `A_R^1 = A`, `A_R^n = A · A_R^{n-1} + A ∘ A_R^{n-1}` for `n ≥ 2`. -/
def leftPower (A : Submodule R P) : ℕ → Submodule R P
  | 0 => A
  | 1 => A
  | n + 2 => mulSubmodule R A (leftPower A (n + 1))

@[simp, grind =] theorem leftPower_zero (A : Submodule R P) : leftPower R P A 0 = A := rfl
@[simp, grind =] theorem leftPower_one (A : Submodule R P) : leftPower R P A 1 = A := rfl
@[simp, grind =] theorem leftPower_succ (A : Submodule R P) {n : ℕ} (hn : 1 ≤ n) :
    leftPower R P A (n + 1) = mulSubmodule R A (leftPower R P A n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- A submodule (subalgebra) `A` of a dialgebra is *left nilpotent* if `A_R^m = ⊥`
for some `m ≥ 1`. -/
def IsLeftNilpotent (A : Submodule R P) : Prop := ∃ m ≥ 1, leftPower R P A m = ⊥
theorem isLeftNilpotent_def (A : Submodule R P) :
    IsLeftNilpotent R P A = (∃ m ≥ 1, leftPower R P A m = ⊥) := rfl
@[simp, grind =] theorem isLeftNilpotent_iff (A : Submodule R P) :
    IsLeftNilpotent R P A ↔ ∃ m ≥ 1, leftPower R P A m = ⊥ := Iff.rfl

/-- `A` is *left nilpotent of index `m`* if `m` is the minimal positive integer with
`A_R^m = ⊥`. -/
def IsLeftNilpotentOfIndex (A : Submodule R P) (m : ℕ) : Prop :=
  1 ≤ m ∧ leftPower R P A m = ⊥ ∧ ∀ n, 1 ≤ n → n < m → leftPower R P A n ≠ ⊥

theorem lowerPower_antitone {A : Submodule R P} (hA : IsSubalgebra R A) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : lowerPower R P A n ≤ lowerPower R P A m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → lowerPower R P A (k + 1) ≤ lowerPower R P A k := by
    intro k hk
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | _ | k
      · omega
      · simpa using (isSubalgebra_iff R A).mp hA
      · rw [lowerPower_eq_iSup R P A (by omega), lowerPower_eq_iSup R P A (by omega)]
        refine iSup₂_le fun i hi ↦ ?_; simp only [Finset.mem_Ico] at hi
        by_cases hi1 : i = 1
        · subst hi1; rw [show k + 2 + 1 - 1 = k + 2 by omega]
          have hmem : 1 ∈ Finset.Ico 1 (k + 2) := by simp only [Finset.mem_Ico]; omega
          refine le_trans (mulSubmodule_mono le_rfl (ih (k + 1) (by omega) (by omega))) ?_
          rw [show k + 1 = k + 2 - 1 by omega]
          exact le_iSup₂ (f := fun j _ ↦
            mulSubmodule R (lowerPower R P A j) (lowerPower R P A (k + 2 - j))) 1 hmem
        · have hpre : lowerPower R P A i ≤ lowerPower R P A (i - 1) := by
            have := ih (i - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel (by omega)] at this
          have hmem : i - 1 ∈ Finset.Ico 1 (k + 2) := by simp only [Finset.mem_Ico]; omega
          refine le_trans (mulSubmodule_mono hpre le_rfl) ?_
          rw [show k + 2 + 1 - i = k + 2 - (i - 1) by omega]
          exact le_iSup₂ (f := fun j _ ↦
            mulSubmodule R (lowerPower R P A j) (lowerPower R P A (k + 2 - j))) (i - 1) hmem
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

theorem rightPower_antitone {A : Submodule R P} (hA : IsSubalgebra R A) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : rightPower R P A n ≤ rightPower R P A m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → rightPower R P A (k + 1) ≤ rightPower R P A k := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction d with
    | zero => simpa using (isSubalgebra_iff R A).mp hA
    | succ d ih =>
      rw [rightPower_succ R P A (by omega), rightPower_succ R P A (by omega)]
      exact mulSubmodule_mono ih le_rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

theorem leftPower_antitone {A : Submodule R P} (hA : IsSubalgebra R A) {m n : ℕ} (hm : 1 ≤ m)
    (hmn : m ≤ n) : leftPower R P A n ≤ leftPower R P A m := by
  have hstep : ∀ k : ℕ, 1 ≤ k → leftPower R P A (k + 1) ≤ leftPower R P A k := by
    intro k hk; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction d with
    | zero => simpa using (isSubalgebra_iff R A).mp hA
    | succ d ih =>
      rw [leftPower_succ R P A (by omega), leftPower_succ R P A (by omega)]
      exact mulSubmodule_mono le_rfl ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d) (by omega)) ih

theorem derivedSeries_antitone {A : Submodule R P} (hA : IsSubalgebra R A) {m n : ℕ}
    (hmn : m ≤ n) : derivedSeries R P A n ≤ derivedSeries R P A m := by
  have hstep : ∀ k : ℕ, derivedSeries R P A (k + 1) ≤ derivedSeries R P A k := fun k ↦ by
    induction k with
    | zero => simpa using (isSubalgebra_iff R A).mp hA
    | succ k ih => exact mulSubmodule_mono ih ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn; clear hmn
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (m + d)) ih

theorem rightPower_le_lowerPower (A : Submodule R P) {k : ℕ} (hk : 1 ≤ k) :
    rightPower R P A k ≤ lowerPower R P A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [rightPower_succ R P A (by omega)]
    exact mulSubmodule_le_iff.mpr fun _ hx _ hy ↦
      ⟨dotMul_mem_lowerPower (i := m + 1) (j := 1) (by omega) (by omega) (ih hx)
          (by simpa using hy),
        circMul_mem_lowerPower (i := m + 1) (j := 1) (by omega) (by omega) (ih hx)
          (by simpa using hy)⟩

theorem leftPower_le_lowerPower (A : Submodule R P) {k : ℕ} (hk : 1 ≤ k) :
    leftPower R P A k ≤ lowerPower R P A k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
  induction m with
  | zero => simp
  | succ m ih =>
    rw [leftPower_succ R P A (by omega), mulSubmodule_le_iff]
    intro _ hx _ hy; rw [Nat.add_comm]
    exact ⟨dotMul_mem_lowerPower (i := 1) (j := m + 1) (by omega) (by omega)
        (by simpa using hx) (ih hy),
      circMul_mem_lowerPower (i := 1) (j := m + 1) (by omega) (by omega)
        (by simpa using hx) (ih hy)⟩

theorem derivedSeries_le_lowerPower (A : Submodule R P) (m : ℕ) :
    derivedSeries R P A m ≤ lowerPower R P A (2 ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [derivedSeries_succ, Nat.pow_succ, Nat.mul_two]
    exact mulSubmodule_le_iff.mpr fun _ hx _ hy ↦
      ⟨dotMul_mem_lowerPower (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
          (ih hx) (ih hy),
        circMul_mem_lowerPower (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
          (ih hx) (ih hy)⟩

theorem derivedSeries_le_leftPower {A : Submodule R P} (hA : IsSubalgebra R A) (m : ℕ) :
    derivedSeries R P A m ≤ leftPower R P A (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [derivedSeries_succ, leftPower_succ R P A (by omega)]
    exact mulSubmodule_mono (derivedSeries_antitone R P hA (Nat.zero_le m)) ih

theorem IsNilpotent.isRightNilpotent {A : Submodule R P} (h : IsNilpotent R P A) :
    IsRightNilpotent R P A := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, le_bot_iff.mp (hbot ▸ rightPower_le_lowerPower R P A hk)⟩

theorem IsNilpotent.isLeftNilpotent {A : Submodule R P} (h : IsNilpotent R P A) :
    IsLeftNilpotent R P A := by
  rcases h with ⟨k, hk, hbot⟩
  exact ⟨k, hk, le_bot_iff.mp (hbot ▸ leftPower_le_lowerPower R P A hk)⟩

theorem IsNilpotent.isSolvable {A : Submodule R P} (hA : IsSubalgebra R A)
    (h : IsNilpotent R P A) : IsSolvable R P A := by
  rcases h with ⟨k, hk, hbot⟩
  refine ⟨k, le_bot_iff.mp ?_⟩
  exact le_trans (derivedSeries_le_lowerPower R P A k)
    (hbot ▸ lowerPower_antitone R P hA hk (Nat.le_of_lt Nat.lt_two_pow_self))

theorem IsLeftNilpotent.isSolvable {A : Submodule R P} (hA : IsSubalgebra R A)
    (h : IsLeftNilpotent R P A) : IsSolvable R P A := by
  rcases h with ⟨k, hk, hbot⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact ⟨m, le_bot_iff.mp (hbot ▸ derivedSeries_le_leftPower R P hA m)⟩

@[simp] theorem dotSubmodule_bot_left (J : Submodule R P) : dotSubmodule R ⊥ J = ⊥ :=
  le_bot_iff.mp (dotSubmodule_le_iff.mpr fun _ hx _ _ ↦ by
    rw [Submodule.mem_bot] at hx; subst hx; simp)

@[simp] theorem dotSubmodule_bot_right (I : Submodule R P) : dotSubmodule R I ⊥ = ⊥ :=
  le_bot_iff.mp (dotSubmodule_le_iff.mpr fun _ _ _ hy ↦ by
    rw [Submodule.mem_bot] at hy; subst hy; simp)

@[simp] theorem circSubmodule_bot_left (J : Submodule R P) : circSubmodule R ⊥ J = ⊥ :=
  le_bot_iff.mp (circSubmodule_le_iff.mpr fun _ hx _ _ ↦ by
    rw [Submodule.mem_bot] at hx; subst hx; simp)

@[simp] theorem circSubmodule_bot_right (I : Submodule R P) : circSubmodule R I ⊥ = ⊥ :=
  le_bot_iff.mp (circSubmodule_le_iff.mpr fun _ _ _ hy ↦ by
    rw [Submodule.mem_bot] at hy; subst hy; simp)

theorem dotSubmodule_sup_left (I₁ I₂ J : Submodule R P) :
    dotSubmodule R (I₁ ⊔ I₂) J = dotSubmodule R I₁ J ⊔ dotSubmodule R I₂ J := by
  refine le_antisymm (dotSubmodule_le_iff.mpr fun z hz y hy ↦ ?_)
    (sup_le (dotSubmodule_mono le_sup_left le_rfl) (dotSubmodule_mono le_sup_right le_rfl))
  rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [add_dotMul]
  exact Submodule.add_mem_sup (dotMul_mem_dotSubmodule hx₁ hy) (dotMul_mem_dotSubmodule hx₂ hy)

theorem dotSubmodule_sup_right (I J₁ J₂ : Submodule R P) :
    dotSubmodule R I (J₁ ⊔ J₂) = dotSubmodule R I J₁ ⊔ dotSubmodule R I J₂ := by
  refine le_antisymm (dotSubmodule_le_iff.mpr fun x hx z hz ↦ ?_)
    (sup_le (dotSubmodule_mono le_rfl le_sup_left) (dotSubmodule_mono le_rfl le_sup_right))
  rcases Submodule.mem_sup.mp hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [dotMul_add]
  exact Submodule.add_mem_sup (dotMul_mem_dotSubmodule hx hy₁) (dotMul_mem_dotSubmodule hx hy₂)

theorem circSubmodule_sup_left (I₁ I₂ J : Submodule R P) :
    circSubmodule R (I₁ ⊔ I₂) J = circSubmodule R I₁ J ⊔ circSubmodule R I₂ J := by
  refine le_antisymm (circSubmodule_le_iff.mpr fun z hz y hy ↦ ?_)
    (sup_le (circSubmodule_mono le_sup_left le_rfl) (circSubmodule_mono le_sup_right le_rfl))
  rcases Submodule.mem_sup.mp hz with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [add_circMul]
  exact Submodule.add_mem_sup (circMul_mem_circSubmodule hx₁ hy) (circMul_mem_circSubmodule hx₂ hy)

theorem circSubmodule_sup_right (I J₁ J₂ : Submodule R P) :
    circSubmodule R I (J₁ ⊔ J₂) = circSubmodule R I J₁ ⊔ circSubmodule R I J₂ := by
  refine le_antisymm (circSubmodule_le_iff.mpr fun x hx z hz ↦ ?_)
    (sup_le (circSubmodule_mono le_rfl le_sup_left) (circSubmodule_mono le_rfl le_sup_right))
  rcases Submodule.mem_sup.mp hz with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
  rw [circMul_add]
  exact Submodule.add_mem_sup (circMul_mem_circSubmodule hx hy₁) (circMul_mem_circSubmodule hx hy₂)

theorem mulSubmodule_sup_left (I₁ I₂ J : Submodule R P) :
    mulSubmodule R (I₁ ⊔ I₂) J = mulSubmodule R I₁ J ⊔ mulSubmodule R I₂ J := by
  simp only [mulSubmodule_eq_dotSubmodule_sup_circSubmodule, dotSubmodule_sup_left,
    circSubmodule_sup_left]
  exact sup_sup_sup_comm _ _ _ _

theorem mulSubmodule_sup_right (I J₁ J₂ : Submodule R P) :
    mulSubmodule R I (J₁ ⊔ J₂) = mulSubmodule R I J₁ ⊔ mulSubmodule R I J₂ := by
  simp only [mulSubmodule_eq_dotSubmodule_sup_circSubmodule, dotSubmodule_sup_right,
    circSubmodule_sup_right]
  exact sup_sup_sup_comm _ _ _ _

/-- Concrete 2-dimensional `ℚ`-dialgebra instance on `ℚ × ℚ` with trivial first product and
`e₁ ⋄ e₂ = e₂` second product. -/
instance instDialgebraRatProd : Dialgebra ℚ (ℚ × ℚ) where
  dot' := 0
  circ' :=
    { toFun := fun x ↦
        { toFun := fun y ↦ (0, x.1 * y.2)
          map_add' := fun _ _ ↦ by ext <;> simp [mul_add]
          map_smul' := fun _ _ ↦ by ext <;> simp [mul_left_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [add_mul]
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by ext <;> simp [mul_assoc] }

end Series

end Dialgebra

end Papers.arxiv_2607_00323
