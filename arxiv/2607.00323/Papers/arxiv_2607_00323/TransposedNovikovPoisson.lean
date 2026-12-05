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

public import Papers.arxiv_2607_00323.Dialgebra
public import PaperLib.Algebra.NonAssoc.NovikovSeries
public import PaperLib.Algebra.TransposedPoisson.Basic

/-!
# Transposed Novikov–Poisson Algebras and Section 2 Structural Identities

Foundational theory of transposed Novikov–Poisson algebras `(P, ·, ∘)` over commutative rings and
their Section 2 ideal/series identities for *Solvability and nilpotency of transposed
Novikov-Poisson algebras* (`arXiv:2607.00323`,
`Jin-Hong-3-7-1-Final.tex`), formalized under standard Lean axioms:

1. **Typeclass and canonical bridges** (`TransposedNovikovPoisson`):
   - `TransposedNovikovPoisson R P`: commutative associative first product `⋆`, left Novikov
     second product `⋄`, and the two transposed compatibility axioms `(x ⋆ y) ⋄ z = (x ⋆ z) ⋄ y`
     and `2 • (z ⋆ (x ⋄ y)) = (z ⋆ x) ⋄ y + x ⋄ (z ⋆ y)`.
   - Underlying algebra instances `NonUnitalCommRing (Dialgebra.AssocPart R P)`,
     `LeftNovikovRing (Dialgebra.NovikovPart R P)`, and
     `LeftNovikovAlgebra R (Dialgebra.NovikovPart R P)`.
   - Closure under subalgebras (`subalgebra_transposedNovikovPoisson`), quotients by ideals
     (`quotient_transposedNovikovPoisson`), dialgebra isomorphisms
     (`Dialgebra.Equiv.transposedNovikovPoisson`), the non-degenerate 2-dimensional `ℚ`-witness
     `instTransposedNovikovPoissonRatProd`, and the commutator transposed Poisson bracket bridge
     (`commutatorBracket`, `isTransposedPoissonBracket_commutatorBracket`).
2. **Section 2 ideal closure and lower central series simplification**:
   - Proposition 2.4 (`Dialgebra.IsIdeal.circSubmodule`) and Proposition 2.5
     (`Dialgebra.IsIdeal.mulSubmodule`, `isIdeal_lowerPower`, `isIdeal_derivedSeries`,
     `isIdeal_rightPower`, `isIdeal_leftPower`).
   - Proposition 2.6 (`circ_dot_comm`): `(x ⋄ y) ⋆ z = (x ⋄ z) ⋆ y` when `2` is invertible.
   - Proposition 2.7 (`lowerPower_succ_eq`): concise recursion
     `A^{k + 1} = A ⋆ A^k ⊔ A ⋄ A^k ⊔ A^k ⋄ A` for `k ≥ 1`.

## Main declarations

- `Papers.arxiv_2607_00323.TransposedNovikovPoisson`
- `Papers.arxiv_2607_00323.TransposedNovikovPoisson.instNonUnitalCommRingAssocPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.instLeftNovikovRingNovikovPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.instLeftNovikovAlgebraNovikovPart`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.subalgebra_transposedNovikovPoisson`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.quotient_transposedNovikovPoisson`,
  `Papers.arxiv_2607_00323.Dialgebra.Equiv.transposedNovikovPoisson`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.instTransposedNovikovPoissonRatProd`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.commutatorBracket`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isTransposedPoissonBracket_commutatorBracket`
- `Papers.arxiv_2607_00323.Dialgebra.IsIdeal.circSubmodule`,
  `Papers.arxiv_2607_00323.Dialgebra.IsIdeal.mulSubmodule`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isIdeal_lowerPower`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isIdeal_derivedSeries`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isIdeal_rightPower`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.isIdeal_leftPower`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.circ_dot_comm`,
  `Papers.arxiv_2607_00323.TransposedNovikovPoisson.lowerPower_succ_eq`

## Source correspondence

- `Jin-Hong-3-7-1-Final.tex` (compiled body, Sections 1–2):
  - Section 1, Eqs. (1)–(4): `TransposedNovikovPoisson` (`dot_comm`, `dot_assoc`,
    `circ_right_comm`, `circ_left_symm`, `dot_circ_comm`, `two_dot_circ`).
  - Proposition 2.4: `Dialgebra.IsIdeal.circSubmodule`.
  - Proposition 2.5: `Dialgebra.IsIdeal.mulSubmodule`,
    `isIdeal_lowerPower`, `isIdeal_derivedSeries`, `isIdeal_rightPower`, `isIdeal_leftPower`.
  - Proposition 2.6 (`\label{Tid1}`, `\cite[Proposition 2.20]{transposed N-P}`): `circ_dot_comm`.
  - Proposition 2.7: `lowerPower_succ_eq`.

## Formalization Notes

None for the declarations in this module.
-/

@[expose] public section

namespace Papers.arxiv_2607_00323

open scoped Dialgebra

/-- A *transposed Novikov–Poisson algebra* over a commutative ring `R` is an `R`-dialgebra
`(P, ⋆, ⋄)` whose first product `⋆` is commutative and associative, whose second product `⋄` is
left Novikov, and which satisfies `(x ⋆ y) ⋄ z = (x ⋆ z) ⋄ y` and
`2 • (z ⋆ (x ⋄ y)) = (z ⋆ x) ⋄ y + x ⋄ (z ⋆ y)`. -/
class TransposedNovikovPoisson (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] : Prop where
  /-- Commutativity of the associative product `⋆`. -/
  dot_comm (x y : P) : x ⋆[R] y = y ⋆[R] x
  /-- Associativity of the product `⋆`. -/
  dot_assoc (x y z : P) : (x ⋆[R] y) ⋆[R] z = x ⋆[R] (y ⋆[R] z)
  /-- Right-commutativity `(x ⋄ y) ⋄ z = (x ⋄ z) ⋄ y` of the Novikov product `⋄`. -/
  circ_right_comm (x y z : P) : (x ⋄[R] y) ⋄[R] z = (x ⋄[R] z) ⋄[R] y
  /-- Left-symmetry of the associator for the Novikov product `⋄`. -/
  circ_left_symm (x y z : P) :
    (x ⋄[R] y) ⋄[R] z - x ⋄[R] (y ⋄[R] z) = (y ⋄[R] x) ⋄[R] z - y ⋄[R] (x ⋄[R] z)
  /-- First transposed compatibility identity `(x ⋆ y) ⋄ z = (x ⋆ z) ⋄ y`. -/
  dot_circ_comm (x y z : P) : (x ⋆[R] y) ⋄[R] z = (x ⋆[R] z) ⋄[R] y
  /-- Second transposed compatibility identity
  `2 • (z ⋆ (x ⋄ y)) = (z ⋆ x) ⋄ y + x ⋄ (z ⋆ y)`. -/
  two_dot_circ (x y z : P) :
    (2 : ℕ) • (z ⋆[R] (x ⋄[R] y)) = (z ⋆[R] x) ⋄[R] y + x ⋄[R] (z ⋆[R] y)

namespace TransposedNovikovPoisson

/-! ### 1. Basic identities and Proposition 2.6 -/

section Identities

private lemma eq_zero_of_two_nsmul_eq_zero (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Invertible (2 : R)] {x : M} (hx : (2 : ℕ) • x = 0) : x = 0 := by
  have h2 : (2 : R) • x = 0 := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]; exact hx
  calc x = ⅟(2 : R) • ((2 : R) • x) := (invOf_smul_smul (2 : R) x).symm
    _ = 0 := by rw [h2, smul_zero]

private lemma eq_of_two_nsmul_eq (R : Type*) {M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Invertible (2 : R)] {x y : M} (h : (2 : ℕ) • x = (2 : ℕ) • y) : x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_two_nsmul_eq_zero R
  rw [smul_sub, h, sub_self]

variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]
  [TransposedNovikovPoisson R P]

/-- Left-commutativity `x ⋆ (y ⋆ z) = y ⋆ (x ⋆ z)` of the associative product `⋆`. -/
theorem dot_left_comm (x y z : P) : x ⋆[R] (y ⋆[R] z) = y ⋆[R] (x ⋆[R] z) := by
  rw [← dot_assoc (R := R), dot_comm (R := R) x y, dot_assoc (R := R)]

/-- Right-commutativity `(x ⋆ y) ⋆ z = (x ⋆ z) ⋆ y` of the associative product `⋆`. -/
theorem dot_right_comm (x y z : P) : (x ⋆[R] y) ⋆[R] z = (x ⋆[R] z) ⋆[R] y := by
  rw [dot_assoc (R := R), dot_comm (R := R) y z, ← dot_assoc (R := R)]

/-- `R`-scalar form `(2 : R) • (z ⋆ (x ⋄ y)) = (z ⋆ x) ⋄ y + x ⋄ (z ⋆ y)` of the second
transposed compatibility identity. -/
theorem two_smul_dot_circ (x y z : P) :
    (2 : R) • (z ⋆[R] (x ⋄[R] y)) = (z ⋆[R] x) ⋄[R] y + x ⋄[R] (z ⋆[R] y) := by
  rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul]
  exact two_dot_circ x y z

/-- Explicit inversion of the second transposed compatibility identity when `2` is invertible in
`R`. -/
theorem dot_circ_eq_invOf_two [Invertible (2 : R)] (x y z : P) :
    z ⋆[R] (x ⋄[R] y) = ⅟(2 : R) • ((z ⋆[R] x) ⋄[R] y + x ⋄[R] (z ⋆[R] y)) := by
  rw [← two_smul_dot_circ x y z, invOf_smul_smul]

/-- Characteristic-free `2`-scaled version of `(x ⋄ y) ⋆ z = (x ⋄ z) ⋆ y`. -/
theorem two_nsmul_circ_dot_comm (x y z : P) :
    (2 : ℕ) • ((x ⋄[R] y) ⋆[R] z) = (2 : ℕ) • ((x ⋄[R] z) ⋆[R] y) := by
  rw [dot_comm (R := R) (x ⋄[R] y) z, two_dot_circ x y z, dot_comm (R := R) z x,
    dot_circ_comm x z y, dot_comm (R := R) x y, dot_comm (R := R) z y,
    ← two_dot_circ x z y, dot_comm (R := R) y (x ⋄[R] z)]

/-- When `2` is invertible in `R`, the right-commutativity identity `(x ⋄ y) ⋆ z = (x ⋄ z) ⋆ y`
holds unconditionally from the transposed Novikov–Poisson axioms. -/
theorem circ_dot_comm [Invertible (2 : R)] (x y z : P) :
    (x ⋄[R] y) ⋆[R] z = (x ⋄[R] z) ⋆[R] y :=
  eq_of_two_nsmul_eq R (two_nsmul_circ_dot_comm x y z)

/-- Commutativity of `Dialgebra.dotSubmodule` in a transposed Novikov–Poisson algebra. -/
theorem dotSubmodule_comm (I J : Submodule R P) :
    Dialgebra.dotSubmodule R I J = Dialgebra.dotSubmodule R J I := by
  refine le_antisymm ?_ ?_ <;>
  · rw [Dialgebra.dotSubmodule_le_iff]; intro x hx y hy
    rw [dot_comm (R := R)]; exact Dialgebra.dotMul_mem_dotSubmodule hy hx

end Identities

/-! ### 2. Canonical instances, subalgebras, quotients, equivalences, and witnesses -/

section Bridges

/-- The first-operation wrapper `Dialgebra.AssocPart R P` of a transposed Novikov–Poisson algebra
is a non-unital commutative associative ring. -/
instance instNonUnitalCommRingAssocPart (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] :
    NonUnitalCommRing (Dialgebra.AssocPart R P) where
  __ := (inferInstance : NonUnitalNonAssocRing (Dialgebra.AssocPart R P))
  mul_assoc x y z := Dialgebra.AssocPart.ext (dot_assoc (R := R) x.val y.val z.val)
  mul_comm x y := Dialgebra.AssocPart.ext (dot_comm (R := R) x.val y.val)

/-- The second-operation wrapper `Dialgebra.NovikovPart R P` of a transposed Novikov–Poisson
algebra is a left Novikov ring. -/
instance instLeftNovikovRingNovikovPart (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] :
    LeftNovikovRing (Dialgebra.NovikovPart R P) where
  __ := (inferInstance : NonUnitalNonAssocRing (Dialgebra.NovikovPart R P))
  assoc_symm' x y z := Dialgebra.NovikovPart.ext <| by
    change (x.val ⋄[R] y.val) ⋄[R] z.val - x.val ⋄[R] (y.val ⋄[R] z.val) =
      (y.val ⋄[R] x.val) ⋄[R] z.val - y.val ⋄[R] (x.val ⋄[R] z.val)
    exact circ_left_symm (R := R) x.val y.val z.val
  mul_right_comm' x y z := Dialgebra.NovikovPart.ext (circ_right_comm (R := R) x.val y.val z.val)

/-- The second-operation wrapper `Dialgebra.NovikovPart R P` of a transposed Novikov–Poisson
algebra is a left Novikov `R`-algebra. -/
instance instLeftNovikovAlgebraNovikovPart (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] :
    LeftNovikovAlgebra R (Dialgebra.NovikovPart R P) where
  smul_assoc r x y := Dialgebra.NovikovPart.ext (Dialgebra.smul_circMul r x.val y.val)
  smul_comm r x y := Dialgebra.NovikovPart.ext (Dialgebra.circMul_smul r x.val y.val).symm

/-- Every dialgebra subalgebra of a transposed Novikov–Poisson algebra inherits a transposed
Novikov–Poisson algebra structure. -/
theorem subalgebra_transposedNovikovPoisson {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] {A : Submodule R P}
    (hA : Dialgebra.IsSubalgebra R A) :
    @TransposedNovikovPoisson R A _ _ _ (Dialgebra.subalgebraDialgebra R hA) :=
  let _ := Dialgebra.subalgebraDialgebra R hA
  { dot_comm := fun x y ↦ Subtype.ext (dot_comm (R := R) x.1 y.1)
    dot_assoc := fun x y z ↦ Subtype.ext (dot_assoc (R := R) x.1 y.1 z.1)
    circ_right_comm := fun x y z ↦ Subtype.ext (circ_right_comm (R := R) x.1 y.1 z.1)
    circ_left_symm := fun x y z ↦ Subtype.ext (circ_left_symm (R := R) x.1 y.1 z.1)
    dot_circ_comm := fun x y z ↦ Subtype.ext (dot_circ_comm (R := R) x.1 y.1 z.1)
    two_dot_circ := fun x y z ↦ Subtype.ext <| by
      simpa only [AddSubmonoidClass.coe_nsmul, Submodule.coe_add,
        Dialgebra.subalgebra_dotMul_val, Dialgebra.subalgebra_circMul_val] using
        two_dot_circ (R := R) x.1 y.1 z.1 }

/-- Every quotient of a transposed Novikov–Poisson algebra by a dialgebra ideal inherits a
transposed Novikov–Poisson algebra structure. -/
theorem quotient_transposedNovikovPoisson {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] {I : Submodule R P}
    (hI : Dialgebra.IsIdeal R I) :
    @TransposedNovikovPoisson R (P ⧸ I) _ _ _ (Dialgebra.quotientDialgebra R hI) :=
  let _ := Dialgebra.quotientDialgebra R hI
  { dot_comm := fun x y ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          congrArg Submodule.Quotient.mk (dot_comm (R := R) x y)
    dot_assoc := fun x y z ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          Submodule.Quotient.induction_on _ z fun z ↦
            congrArg Submodule.Quotient.mk (dot_assoc (R := R) x y z)
    circ_right_comm := fun x y z ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          Submodule.Quotient.induction_on _ z fun z ↦
            congrArg Submodule.Quotient.mk (circ_right_comm (R := R) x y z)
    circ_left_symm := fun x y z ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          Submodule.Quotient.induction_on _ z fun z ↦
            congrArg Submodule.Quotient.mk (circ_left_symm (R := R) x y z)
    dot_circ_comm := fun x y z ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          Submodule.Quotient.induction_on _ z fun z ↦
            congrArg Submodule.Quotient.mk (dot_circ_comm (R := R) x y z)
    two_dot_circ := fun x y z ↦
      Submodule.Quotient.induction_on _ x fun x ↦
        Submodule.Quotient.induction_on _ y fun y ↦
          Submodule.Quotient.induction_on _ z fun z ↦ by
            change Submodule.Quotient.mk ((2 : ℕ) • (z ⋆[R] (x ⋄[R] y))) =
              Submodule.Quotient.mk ((z ⋆[R] x) ⋄[R] y + x ⋄[R] (z ⋆[R] y))
            exact congrArg Submodule.Quotient.mk (two_dot_circ (R := R) x y z) }

/-- Commutator bracket `[x, y] = x ⋄ y - y ⋄ x` viewed as an `R`-bilinear map on the commutative
associative algebra `Dialgebra.AssocPart R P`. -/
def commutatorBracket (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P] :
    Dialgebra.AssocPart R P →ₗ[R] Dialgebra.AssocPart R P →ₗ[R] Dialgebra.AssocPart R P :=
  LinearMap.mk₂ R (fun x y ↦ Dialgebra.toAssocPart R P (x.val ⋄[R] y.val - y.val ⋄[R] x.val))
    (fun x₁ x₂ y ↦ by
      have hx : (x₁ + x₂).val = x₁.val + x₂.val :=
        map_add (Dialgebra.toAssocPart R P).symm x₁ x₂
      rw [hx, Dialgebra.add_circMul, Dialgebra.circMul_add, ← map_add (Dialgebra.toAssocPart R P)]
      exact congrArg (Dialgebra.toAssocPart R P) (by simp only [sub_eq_add_neg, neg_add]; abel))
    (fun r x y ↦ by
      have hx : (r • x).val = r • x.val := map_smul (Dialgebra.toAssocPart R P).symm r x
      rw [hx, Dialgebra.smul_circMul, Dialgebra.circMul_smul, ← smul_sub,
        ← map_smul (Dialgebra.toAssocPart R P)])
    (fun x y₁ y₂ ↦ by
      have hy : (y₁ + y₂).val = y₁.val + y₂.val :=
        map_add (Dialgebra.toAssocPart R P).symm y₁ y₂
      rw [hy, Dialgebra.circMul_add, Dialgebra.add_circMul, ← map_add (Dialgebra.toAssocPart R P)]
      exact congrArg (Dialgebra.toAssocPart R P) (by simp only [sub_eq_add_neg, neg_add]; abel))
    (fun r x y ↦ by
      have hy : (r • y).val = r • y.val := map_smul (Dialgebra.toAssocPart R P).symm r y
      rw [hy, Dialgebra.circMul_smul, Dialgebra.smul_circMul, ← smul_sub,
        ← map_smul (Dialgebra.toAssocPart R P)])

/-- Definitional characterization of `commutatorBracket`. -/
theorem commutatorBracket_def (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] (x y : Dialgebra.AssocPart R P) :
    commutatorBracket R P x y = ⟨x.val ⋄[R] y.val - y.val ⋄[R] x.val⟩ := rfl

/-- Coordinate evaluation of `commutatorBracket`. -/
@[simp, grind =] theorem commutatorBracket_apply (R P : Type*) [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] (x y : Dialgebra.AssocPart R P) :
    (commutatorBracket R P x y).val = x.val ⋄[R] y.val - y.val ⋄[R] x.val := rfl

/-- The commutator bracket `[x, y] = x ⋄ y - y ⋄ x` equips `Dialgebra.AssocPart R P` with a
transposed Poisson algebra structure in arbitrary characteristic. -/
theorem isTransposedPoissonBracket_commutatorBracket (R P : Type*) [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P] :
    (commutatorBracket R P).IsTransposedPoissonBracket := by
  refine ⟨⟨fun x ↦ Dialgebra.AssocPart.ext (sub_self _), fun x y z ↦ ?_⟩, fun x y z ↦ ?_⟩
  · apply Dialgebra.AssocPart.ext
    let nx : Dialgebra.NovikovPart R P := ⟨x.val⟩
    let ny : Dialgebra.NovikovPart R P := ⟨y.val⟩
    let nz : Dialgebra.NovikovPart R P := ⟨z.val⟩
    have hjac : ⁅nx, ⁅ny, nz⁆⁆ + ⁅ny, ⁅nz, nx⁆⁆ + ⁅nz, ⁅nx, ny⁆⁆ = 0 := by
      rw [leibniz_lie nx ny nz, ← lie_skew nx nz, ← lie_skew ⁅nx, ny⁆ nz, lie_neg]; abel
    have haddA : ∀ u v : Dialgebra.AssocPart R P, (u + v).val = u.val + v.val :=
      fun u v ↦ map_add (Dialgebra.toAssocPart R P).symm u v
    have haddN : ∀ u v : Dialgebra.NovikovPart R P, (u + v).val = u.val + v.val :=
      fun u v ↦ map_add (Dialgebra.toNovikovPart R P).symm u v
    have hsubN : ∀ u v : Dialgebra.NovikovPart R P, (u - v).val = u.val - v.val :=
      fun u v ↦ map_sub (Dialgebra.toNovikovPart R P).symm u v
    have hlieN : ∀ a b : Dialgebra.NovikovPart R P,
        ⁅a, b⁆.val = a.val ⋄[R] b.val - b.val ⋄[R] a.val := fun a b ↦ by
      rw [Ring.lie_def, hsubN]; rfl
    have hzeroN : (0 : Dialgebra.NovikovPart R P).val = 0 :=
      map_zero (Dialgebra.toNovikovPart R P).symm
    have hval := congrArg Dialgebra.NovikovPart.val hjac
    rw [haddN, haddN, hlieN, hlieN, hlieN, hlieN, hlieN, hlieN, hzeroN] at hval
    change (LinearMap.cyclicSum
      (fun u v w ↦ commutatorBracket R P u (commutatorBracket R P v w)) x y z).val = 0
    rw [LinearMap.cyclicSum_apply, haddA, haddA, commutatorBracket_apply,
      commutatorBracket_apply, commutatorBracket_apply, commutatorBracket_apply,
      commutatorBracket_apply, commutatorBracket_apply]
    exact hval
  · apply Dialgebra.AssocPart.ext
    have h1 := two_dot_circ (R := R) x.val y.val z.val
    have h2 := two_dot_circ (R := R) y.val x.val z.val
    have hns : ((2 : ℕ) • (z * commutatorBracket R P x y)).val =
        (2 : ℕ) • (z * commutatorBracket R P x y).val :=
      map_nsmul (Dialgebra.toAssocPart R P).symm 2 _
    have hadd : (commutatorBracket R P (z * x) y + commutatorBracket R P x (z * y)).val =
        (commutatorBracket R P (z * x) y).val + (commutatorBracket R P x (z * y)).val :=
      map_add (Dialgebra.toAssocPart R P).symm _ _
    have hsub : z.val ⋆[R] (x.val ⋄[R] y.val - y.val ⋄[R] x.val) =
        z.val ⋆[R] (x.val ⋄[R] y.val) - z.val ⋆[R] (y.val ⋄[R] x.val) :=
      map_sub (Dialgebra.dotLeft R z.val) _ _
    rw [hns, hadd, Dialgebra.assocPart_mul_val, commutatorBracket_apply,
      commutatorBracket_apply, commutatorBracket_apply, Dialgebra.assocPart_mul_val,
      Dialgebra.assocPart_mul_val, hsub, smul_sub, h1, h2]
    abel

/-- Concrete non-degenerate 2-dimensional transposed Novikov–Poisson algebra over `ℚ` on
`Dialgebra.instDialgebraRatProd`. -/
instance instTransposedNovikovPoissonRatProd : TransposedNovikovPoisson ℚ (ℚ × ℚ) where
  dot_comm _ _ := rfl
  dot_assoc _ _ _ := rfl
  circ_right_comm x y z := Prod.ext rfl (by change (0 : ℚ) * z.2 = 0 * y.2; ring)
  circ_left_symm x y z := Prod.ext (by change (0 : ℚ) - 0 = 0 - 0; ring) (by
    change (0 : ℚ) * z.2 - x.1 * (y.1 * z.2) = 0 * z.2 - y.1 * (x.1 * z.2); ring)
  dot_circ_comm x y z := Prod.ext rfl (by change (0 : ℚ) * z.2 = 0 * y.2; ring)
  two_dot_circ x y z := Prod.ext (by change (2 : ℕ) • (0 : ℚ) = 0 + 0; simp) (by
    change (2 : ℕ) • (0 : ℚ) = (0 : ℚ) * y.2 + x.1 * 0; simp)

/-- Non-degeneracy witness: the second product on `ℚ × ℚ` is non-commutative. -/
theorem ratProd_circ_noncomm :
    ((1, 0) : ℚ × ℚ) ⋄[ℚ] (0, 1) ≠ ((0, 1) : ℚ × ℚ) ⋄[ℚ] (1, 0) := by
  intro h
  have h2 := congrArg Prod.snd h
  change (1 : ℚ) * 1 = 0 * 0 at h2
  norm_num at h2

end Bridges

end TransposedNovikovPoisson

/-! ### 3. Isomorphism transport and Propositions 2.4–2.5 for ideals -/

namespace Dialgebra

/-- Transport of a transposed Novikov–Poisson algebra structure along a dialgebra isomorphism. -/
theorem Equiv.transposedNovikovPoisson {R P Q : Type*} [CommRing R] [AddCommGroup P]
    [AddCommGroup Q] [Module R P] [Module R Q] [Dialgebra R P] [Dialgebra R Q]
    (e : Equiv R P Q) [TransposedNovikovPoisson R P] :
    TransposedNovikovPoisson R Q where
  dot_comm x y := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    change e.toFun a ⋆[R] e.toFun b = e.toFun b ⋆[R] e.toFun a
    rw [← e.map_dot', ← e.map_dot', TransposedNovikovPoisson.dot_comm (R := R) a b]
  dot_assoc x y z := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective z
    change (e.toFun a ⋆[R] e.toFun b) ⋆[R] e.toFun c =
      e.toFun a ⋆[R] (e.toFun b ⋆[R] e.toFun c)
    rw [← e.map_dot', ← e.map_dot', ← e.map_dot', ← e.map_dot',
      TransposedNovikovPoisson.dot_assoc (R := R) a b c]
  circ_right_comm x y z := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective z
    change (e.toFun a ⋄[R] e.toFun b) ⋄[R] e.toFun c =
      (e.toFun a ⋄[R] e.toFun c) ⋄[R] e.toFun b
    rw [← e.map_circ', ← e.map_circ', ← e.map_circ', ← e.map_circ',
      TransposedNovikovPoisson.circ_right_comm (R := R) a b c]
  circ_left_symm x y z := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective z
    change (e.toFun a ⋄[R] e.toFun b) ⋄[R] e.toFun c -
        e.toFun a ⋄[R] (e.toFun b ⋄[R] e.toFun c) =
      (e.toFun b ⋄[R] e.toFun a) ⋄[R] e.toFun c -
        e.toFun b ⋄[R] (e.toFun a ⋄[R] e.toFun c)
    simp only [← e.map_circ']
    change e.toLinearEquiv ((a ⋄[R] b) ⋄[R] c) - e.toLinearEquiv (a ⋄[R] (b ⋄[R] c)) =
      e.toLinearEquiv ((b ⋄[R] a) ⋄[R] c) - e.toLinearEquiv (b ⋄[R] (a ⋄[R] c))
    rw [← map_sub, ← map_sub, TransposedNovikovPoisson.circ_left_symm (R := R) a b c]
  dot_circ_comm x y z := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective z
    change (e.toFun a ⋆[R] e.toFun b) ⋄[R] e.toFun c =
      (e.toFun a ⋆[R] e.toFun c) ⋄[R] e.toFun b
    rw [← e.map_dot', ← e.map_circ', ← e.map_dot', ← e.map_circ',
      TransposedNovikovPoisson.dot_circ_comm (R := R) a b c]
  two_dot_circ x y z := by
    obtain ⟨a, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨b, rfl⟩ := e.toLinearEquiv.surjective y
    obtain ⟨c, rfl⟩ := e.toLinearEquiv.surjective z
    change (2 : ℕ) • (e.toFun c ⋆[R] (e.toFun a ⋄[R] e.toFun b)) =
      (e.toFun c ⋆[R] e.toFun a) ⋄[R] e.toFun b +
      e.toFun a ⋄[R] (e.toFun c ⋆[R] e.toFun b)
    simp only [← e.map_circ', ← e.map_dot']
    change (2 : ℕ) • e.toLinearEquiv (c ⋆[R] (a ⋄[R] b)) =
      e.toLinearEquiv ((c ⋆[R] a) ⋄[R] b) + e.toLinearEquiv (a ⋄[R] (c ⋆[R] b))
    rw [← map_nsmul, ← map_add, TransposedNovikovPoisson.two_dot_circ (R := R) a b c]

private theorem circSubmodule_map_toNovikovPart {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] (B C : Submodule R P) :
    (circSubmodule R B C).map (toNovikovPart R P).toLinearMap =
      NonAssocAlgebra.mulSubmodule R (B.map (toNovikovPart R P).toLinearMap)
        (C.map (toNovikovPart R P).toLinearMap) := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap, circSubmodule_le_iff]
    intro b hb c hc
    exact NonAssocAlgebra.mul_mem_mulSubmodule (Submodule.mem_map_of_mem hb)
      (Submodule.mem_map_of_mem hc)
  · rw [NonAssocAlgebra.mulSubmodule_le_iff]
    intro u hu v hv
    rcases Submodule.mem_map.mp hu with ⟨b, hb, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨c, hc, rfl⟩
    exact Submodule.mem_map_of_mem (circMul_mem_circSubmodule hb hc)

/-- If `B` and `C` are two-sided ideals of a transposed Novikov–Poisson algebra `P` with `2`
invertible in `R`, then `B ⋄ C` is a two-sided ideal of `P`. -/
theorem IsIdeal.circSubmodule {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {B C : Submodule R P} (hB : IsIdeal R B) (hC : IsIdeal R C) :
    IsIdeal R (arxiv_2607_00323.Dialgebra.circSubmodule R B C) := by
  let S := arxiv_2607_00323.Dialgebra.circSubmodule R B C
  have hNov :
      NonAssocAlgebra.IsTwoSidedIdealSubmodule R
        (S.map (arxiv_2607_00323.Dialgebra.toNovikovPart R P).toLinearMap) := by
    rw [show S = arxiv_2607_00323.Dialgebra.circSubmodule R B C from rfl,
      circSubmodule_map_toNovikovPart]
    exact LeftNovikovAlgebra.isTwoSidedIdealSubmodule_mulSubmodule hB.toNovikovPart hC.toNovikovPart
  have hdotLeft : ∀ y : P, S ≤ S.comap (dotLeft R y) := by
    intro y
    rw [circSubmodule_le_iff]
    intro b hb c hc
    simp only [Submodule.mem_comap, dotLeft_apply]
    rw [TransposedNovikovPoisson.dot_circ_eq_invOf_two]
    exact S.smul_mem _ <| S.add_mem
      (circMul_mem_circSubmodule (hB b hb y).2.1 hc)
      (circMul_mem_circSubmodule hb (hC c hc y).2.1)
  intro z hz y
  have hyz : y ⋆[R] z ∈ S := hdotLeft y hz
  have hzy : z ⋆[R] y ∈ S := by
    rw [TransposedNovikovPoisson.dot_comm]; exact hyz
  have hcirc_r : z ⋄[R] y ∈ S := by
    rcases Submodule.mem_map.mp
      (hNov.2 _ (Submodule.mem_map_of_mem hz) (arxiv_2607_00323.Dialgebra.toNovikovPart R P y))
      with ⟨w, hw, hw_eq⟩
    have hweq : w = z ⋄[R] y := (arxiv_2607_00323.Dialgebra.toNovikovPart R P).injective hw_eq
    exact hweq ▸ hw
  have hcirc_l : y ⋄[R] z ∈ S := by
    rcases Submodule.mem_map.mp
      (hNov.1 (arxiv_2607_00323.Dialgebra.toNovikovPart R P y) _ (Submodule.mem_map_of_mem hz))
      with ⟨w, hw, hw_eq⟩
    have hweq : w = y ⋄[R] z := (arxiv_2607_00323.Dialgebra.toNovikovPart R P).injective hw_eq
    exact hweq ▸ hw
  exact ⟨hzy, hyz, hcirc_r, hcirc_l⟩

/-- If `B` and `C` are two-sided ideals of a transposed Novikov–Poisson algebra `P` with `2`
invertible in `R`, then `B ⋆ C ⊔ B ⋄ C` (`Dialgebra.mulSubmodule R B C`) is a two-sided ideal
of `P`. -/
theorem IsIdeal.mulSubmodule {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {B C : Submodule R P} (hB : IsIdeal R B) (hC : IsIdeal R C) :
    IsIdeal R (arxiv_2607_00323.Dialgebra.mulSubmodule R B C) := by
  let M := arxiv_2607_00323.Dialgebra.mulSubmodule R B C
  have hcirc := hB.circSubmodule hC
  have hdot_le : ∀ y : P,
      dotSubmodule R B C ≤ M.comap (dotRight R y) ∧
      dotSubmodule R B C ≤ M.comap (dotLeft R y) ∧
      dotSubmodule R B C ≤ M.comap (circRight R y) ∧
      dotSubmodule R B C ≤ M.comap (circLeft R y) := fun y ↦ by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [dotSubmodule_le_iff] <;> intro b hb c hc
    · simp only [Submodule.mem_comap, dotRight_apply]
      rw [TransposedNovikovPoisson.dot_assoc (R := R)]
      exact dotMul_mem_mulSubmodule hb (hC c hc y).1
    · simp only [Submodule.mem_comap, dotLeft_apply]
      rw [← TransposedNovikovPoisson.dot_assoc (R := R)]
      exact dotMul_mem_mulSubmodule (hB b hb y).2.1 hc
    · simp only [Submodule.mem_comap, circRight_apply]
      rw [TransposedNovikovPoisson.dot_circ_comm (R := R)]
      exact circMul_mem_mulSubmodule (hB b hb y).1 hc
    · simp only [Submodule.mem_comap, circLeft_apply]
      have h2 := TransposedNovikovPoisson.two_dot_circ (R := R) y c b
      have heq : y ⋄[R] (b ⋆[R] c) =
          (2 : ℕ) • (b ⋆[R] (y ⋄[R] c)) - (b ⋆[R] y) ⋄[R] c := by
        rw [h2]; abel
      rw [heq]
      exact M.sub_mem (M.nsmul_mem (dotMul_mem_mulSubmodule hb (hC c hc y).2.2.2) 2)
        (circMul_mem_mulSubmodule (hB b hb y).1 hc)
  intro z hz y
  have hz' : z ∈ dotSubmodule R B C ⊔ arxiv_2607_00323.Dialgebra.circSubmodule R B C := by
    rwa [← mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
  rcases Submodule.mem_sup.mp hz' with ⟨u, hu, v, hv, rfl⟩
  have hcy : v ⋆[R] y ∈ M ∧ y ⋆[R] v ∈ M ∧ v ⋄[R] y ∈ M ∧ y ⋄[R] v ∈ M := by
    have hv' := hcirc v hv y
    rw [show M = dotSubmodule R B C ⊔ arxiv_2607_00323.Dialgebra.circSubmodule R B C from
      mulSubmodule_eq_dotSubmodule_sup_circSubmodule R B C]
    exact ⟨Submodule.mem_sup_right hv'.1, Submodule.mem_sup_right hv'.2.1,
      Submodule.mem_sup_right hv'.2.2.1, Submodule.mem_sup_right hv'.2.2.2⟩
  have hdu := hdot_le y
  rw [add_dotMul, dotMul_add, add_circMul, circMul_add]
  exact ⟨M.add_mem (hdu.1 hu) hcy.1, M.add_mem (hdu.2.1 hu) hcy.2.1,
    M.add_mem (hdu.2.2.1 hu) hcy.2.2.1, M.add_mem (hdu.2.2.2 hu) hcy.2.2.2⟩

/-- Every term `I^m` of the lower central series of a two-sided ideal `I` in a transposed
Novikov–Poisson algebra (with `2` invertible) is a two-sided ideal of `P`. -/
theorem IsIdeal.lowerPower {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {I : Submodule R P} (hI : IsIdeal R I) (m : ℕ) :
    IsIdeal R (lowerPower R P I m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | m
    · simpa [lowerPower_zero] using hI
    · simpa [lowerPower_one] using hI
    · rw [lowerPower_eq_iSup R P I (by omega)]
      refine IsIdeal.biSup R (fun i ↦ i ∈ Finset.Ico 1 (m + 2)) _ fun i hi ↦ ?_
      simp only [Finset.mem_Ico] at hi
      exact (ih i (by omega)).mulSubmodule (ih (m + 2 - i) (by omega))

/-- Every term `I^{(n)}` of the derived series of a two-sided ideal `I` in a transposed
Novikov–Poisson algebra (with `2` invertible) is a two-sided ideal of `P`. -/
theorem IsIdeal.derivedSeries {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {I : Submodule R P} (hI : IsIdeal R I) (n : ℕ) :
    IsIdeal R (derivedSeries R P I n) := by
  induction n with
  | zero => simpa [derivedSeries_zero] using hI
  | succ n ih => rw [derivedSeries_succ]; exact ih.mulSubmodule ih

/-- Every right power `I_L^m` of a two-sided ideal `I` in a transposed Novikov–Poisson algebra
(with `2` invertible) is a two-sided ideal of `P`. -/
theorem IsIdeal.rightPower {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {I : Submodule R P} (hI : IsIdeal R I) (m : ℕ) :
    IsIdeal R (rightPower R P I m) := by
  rcases m with _ | _ | m
  · simpa [rightPower_zero] using hI
  · simpa [rightPower_one] using hI
  · induction m with
    | zero => exact hI.mulSubmodule hI
    | succ m ih => rw [rightPower_succ R P I (by omega)]; exact ih.mulSubmodule hI

/-- Every left power `I_R^m` of a two-sided ideal `I` in a transposed Novikov–Poisson algebra
(with `2` invertible) is a two-sided ideal of `P`. -/
theorem IsIdeal.leftPower {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {I : Submodule R P} (hI : IsIdeal R I) (m : ℕ) :
    IsIdeal R (leftPower R P I m) := by
  rcases m with _ | _ | m
  · simpa [leftPower_zero] using hI
  · simpa [leftPower_one] using hI
  · induction m with
    | zero => exact hI.mulSubmodule hI
    | succ m ih => rw [leftPower_succ R P I (by omega)]; exact hI.mulSubmodule ih

end Dialgebra

namespace TransposedNovikovPoisson

section SeriesIdeals
variable {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P] [Dialgebra R P]
  [TransposedNovikovPoisson R P] [Invertible (2 : R)]

/-- Every term `P^m` of the lower central series of a transposed Novikov–Poisson algebra is an
ideal of `P`. -/
theorem isIdeal_lowerPower (m : ℕ) : Dialgebra.IsIdeal R (Dialgebra.lowerPower R P ⊤ m) :=
  (Dialgebra.isIdeal_top R).lowerPower m

/-- Every term `P^{(n)}` of the derived series of a transposed Novikov–Poisson algebra is an
ideal of `P`. -/
theorem isIdeal_derivedSeries (n : ℕ) : Dialgebra.IsIdeal R (Dialgebra.derivedSeries R P ⊤ n) :=
  (Dialgebra.isIdeal_top R).derivedSeries n

/-- Every right power `P_L^m` of a transposed Novikov–Poisson algebra is an ideal of `P`. -/
theorem isIdeal_rightPower (m : ℕ) : Dialgebra.IsIdeal R (Dialgebra.rightPower R P ⊤ m) :=
  (Dialgebra.isIdeal_top R).rightPower m

/-- Every left power `P_R^m` of a transposed Novikov–Poisson algebra is an ideal of `P`. -/
theorem isIdeal_leftPower (m : ℕ) : Dialgebra.IsIdeal R (Dialgebra.leftPower R P ⊤ m) :=
  (Dialgebra.isIdeal_top R).leftPower m

end SeriesIdeals

/-! ### 4. Proposition 2.7: Concise lower central series recursion -/

section LowerPowerSucc

private noncomputable def lowerSuccTarget (R P : Type*) [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] (A : Submodule R P) (k : ℕ) : Submodule R P :=
  Dialgebra.dotSubmodule R A (Dialgebra.lowerPower R P A k) ⊔
    Dialgebra.circSubmodule R A (Dialgebra.lowerPower R P A k) ⊔
    Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A k) A

private theorem lowerPower_succ_step_dot {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {A : Submodule R P} {k i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = k)
    (hrec : Dialgebra.lowerPower R P A (i + 1) = lowerSuccTarget R P A i)
    (hprev : Dialgebra.dotSubmodule R (Dialgebra.lowerPower R P A i)
      (Dialgebra.lowerPower R P A (j + 1)) ≤ lowerSuccTarget R P A k) :
    Dialgebra.dotSubmodule R (Dialgebra.lowerPower R P A (i + 1))
      (Dialgebra.lowerPower R P A j) ≤ lowerSuccTarget R P A k := by
  let T := lowerSuccTarget R P A k
  rw [hrec, lowerSuccTarget, Dialgebra.dotSubmodule_sup_left, Dialgebra.dotSubmodule_sup_left]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Dialgebra.dotSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.dotSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.dotRight R c) := Dialgebra.dotSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.dotRight_apply]
      rw [dot_assoc (R := R)]
      exact Submodule.mem_sup_left <| Submodule.mem_sup_left <|
        Dialgebra.dotMul_mem_dotSubmodule ha
          (by rw [← hij]; exact Dialgebra.dotMul_mem_lowerPower hi hj hb hc)
    exact hle hu
  · rw [Dialgebra.dotSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.circSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.dotRight R c) := Dialgebra.circSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.dotRight_apply]
      rw [circ_dot_comm (R := R), dot_comm (R := R)]
      have hac : a ⋄[R] c ∈ Dialgebra.lowerPower R P A (j + 1) := by
        rw [Nat.add_comm]
        exact Dialgebra.circMul_mem_lowerPower (i := 1) (j := j) le_rfl hj
          (by simpa using ha) hc
      exact hprev (Dialgebra.dotMul_mem_dotSubmodule hb hac)
    exact hle hu
  · rw [Dialgebra.dotSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A i) A ≤
        T.comap (Dialgebra.dotRight R c) := Dialgebra.circSubmodule_le_iff.mpr fun b hb a ha ↦ by
      simp only [Submodule.mem_comap, Dialgebra.dotRight_apply]
      rw [circ_dot_comm (R := R), dot_comm (R := R)]
      have hbc : b ⋄[R] c ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij]; exact Dialgebra.circMul_mem_lowerPower hi hj hb hc
      exact Submodule.mem_sup_left <| Submodule.mem_sup_left <|
        Dialgebra.dotMul_mem_dotSubmodule ha hbc
    exact hle hu

private theorem lowerPower_succ_step_circLeft {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A : Submodule R P} {k i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = k)
    (hrec : Dialgebra.lowerPower R P A (i + 1) = lowerSuccTarget R P A i)
    (hprev : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A (j + 1))
      (Dialgebra.lowerPower R P A i) ≤ lowerSuccTarget R P A k) :
    Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A (i + 1))
      (Dialgebra.lowerPower R P A j) ≤ lowerSuccTarget R P A k := by
  let T := lowerSuccTarget R P A k
  rw [hrec, lowerSuccTarget, Dialgebra.circSubmodule_sup_left, Dialgebra.circSubmodule_sup_left]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Dialgebra.circSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.dotSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.circRight R c) := Dialgebra.dotSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
      rw [dot_circ_comm (R := R)]
      have hac : a ⋆[R] c ∈ Dialgebra.lowerPower R P A (j + 1) := by
        rw [Nat.add_comm]
        exact Dialgebra.dotMul_mem_lowerPower (i := 1) (j := j) le_rfl hj
          (by simpa using ha) hc
      exact hprev (Dialgebra.circMul_mem_circSubmodule hac hb)
    exact hle hu
  · rw [Dialgebra.circSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.circSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.circRight R c) := Dialgebra.circSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
      rw [circ_right_comm (R := R)]
      have hac : a ⋄[R] c ∈ Dialgebra.lowerPower R P A (j + 1) := by
        rw [Nat.add_comm]
        exact Dialgebra.circMul_mem_lowerPower (i := 1) (j := j) le_rfl hj
          (by simpa using ha) hc
      exact hprev (Dialgebra.circMul_mem_circSubmodule hac hb)
    exact hle hu
  · rw [Dialgebra.circSubmodule_le_iff]; intro u hu c hc
    have hle : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A i) A ≤
        T.comap (Dialgebra.circRight R c) := Dialgebra.circSubmodule_le_iff.mpr fun b hb a ha ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circRight_apply]
      rw [circ_right_comm (R := R)]
      have hbc : b ⋄[R] c ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij]; exact Dialgebra.circMul_mem_lowerPower hi hj hb hc
      exact Submodule.mem_sup_right (Dialgebra.circMul_mem_circSubmodule hbc ha)
    exact hle hu

private theorem lowerPower_succ_step_circRight {R P : Type*} [CommRing R] [AddCommGroup P]
    [Module R P] [Dialgebra R P] [TransposedNovikovPoisson R P]
    {A : Submodule R P} {k i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i + j = k)
    (hrec : Dialgebra.lowerPower R P A (i + 1) = lowerSuccTarget R P A i)
    (hprev2 : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A i)
      (Dialgebra.lowerPower R P A (j + 1)) ≤ lowerSuccTarget R P A k)
    (hprev3 : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A (j + 1))
      (Dialgebra.lowerPower R P A i) ≤ lowerSuccTarget R P A k) :
    Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A j)
      (Dialgebra.lowerPower R P A (i + 1)) ≤ lowerSuccTarget R P A k := by
  let T := lowerSuccTarget R P A k
  rw [hrec, lowerSuccTarget, Dialgebra.circSubmodule_sup_right,
    Dialgebra.circSubmodule_sup_right]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [Dialgebra.circSubmodule_le_iff]; intro c hc u hu
    have hle : Dialgebra.dotSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.circLeft R c) := Dialgebra.dotSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circLeft_apply]
      have h2 := two_dot_circ (R := R) c b a
      have heq : c ⋄[R] (a ⋆[R] b) =
          (2 : ℕ) • (a ⋆[R] (c ⋄[R] b)) - (a ⋆[R] c) ⋄[R] b := by
        rw [h2]; abel
      rw [heq]
      have hcb : c ⋄[R] b ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij, Nat.add_comm]; exact Dialgebra.circMul_mem_lowerPower hj hi hc hb
      have hac : a ⋆[R] c ∈ Dialgebra.lowerPower R P A (j + 1) := by
        rw [Nat.add_comm]
        exact Dialgebra.dotMul_mem_lowerPower (i := 1) (j := j) le_rfl hj
          (by simpa using ha) hc
      exact T.sub_mem
        (T.nsmul_mem
          (Submodule.mem_sup_left <| Submodule.mem_sup_left <|
            Dialgebra.dotMul_mem_dotSubmodule ha hcb) 2)
        (hprev3 (Dialgebra.circMul_mem_circSubmodule hac hb))
    exact hle hu
  · rw [Dialgebra.circSubmodule_le_iff]; intro c hc u hu
    have hle : Dialgebra.circSubmodule R A (Dialgebra.lowerPower R P A i) ≤
        T.comap (Dialgebra.circLeft R c) := Dialgebra.circSubmodule_le_iff.mpr fun a ha b hb ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circLeft_apply]
      have hls := circ_left_symm (R := R) c a b
      have heq : c ⋄[R] (a ⋄[R] b) =
          (c ⋄[R] a) ⋄[R] b - (a ⋄[R] c) ⋄[R] b + a ⋄[R] (c ⋄[R] b) := by
        calc c ⋄[R] (a ⋄[R] b)
            = (c ⋄[R] a) ⋄[R] b - ((c ⋄[R] a) ⋄[R] b - c ⋄[R] (a ⋄[R] b)) := by abel
          _ = (c ⋄[R] a) ⋄[R] b - ((a ⋄[R] c) ⋄[R] b - a ⋄[R] (c ⋄[R] b)) := by rw [hls]
          _ = (c ⋄[R] a) ⋄[R] b - (a ⋄[R] c) ⋄[R] b + a ⋄[R] (c ⋄[R] b) := by abel
      rw [heq]
      have hca : c ⋄[R] a ∈ Dialgebra.lowerPower R P A (j + 1) :=
        Dialgebra.circMul_mem_lowerPower (i := j) (j := 1) hj le_rfl hc (by simpa using ha)
      have hac : a ⋄[R] c ∈ Dialgebra.lowerPower R P A (j + 1) := by
        rw [Nat.add_comm]
        exact Dialgebra.circMul_mem_lowerPower (i := 1) (j := j) le_rfl hj
          (by simpa using ha) hc
      have hcb : c ⋄[R] b ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij, Nat.add_comm]; exact Dialgebra.circMul_mem_lowerPower hj hi hc hb
      exact T.add_mem
        (T.sub_mem (hprev3 (Dialgebra.circMul_mem_circSubmodule hca hb))
          (hprev3 (Dialgebra.circMul_mem_circSubmodule hac hb)))
        (Submodule.mem_sup_left <| Submodule.mem_sup_right <|
          Dialgebra.circMul_mem_circSubmodule ha hcb)
    exact hle hu
  · rw [Dialgebra.circSubmodule_le_iff]; intro c hc u hu
    have hle : Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A i) A ≤
        T.comap (Dialgebra.circLeft R c) := Dialgebra.circSubmodule_le_iff.mpr fun b hb a ha ↦ by
      simp only [Submodule.mem_comap, Dialgebra.circLeft_apply]
      have hls := circ_left_symm (R := R) c b a
      have heq : c ⋄[R] (b ⋄[R] a) =
          (c ⋄[R] b) ⋄[R] a - (b ⋄[R] c) ⋄[R] a + b ⋄[R] (c ⋄[R] a) := by
        calc c ⋄[R] (b ⋄[R] a)
            = (c ⋄[R] b) ⋄[R] a - ((c ⋄[R] b) ⋄[R] a - c ⋄[R] (b ⋄[R] a)) := by abel
          _ = (c ⋄[R] b) ⋄[R] a - ((b ⋄[R] c) ⋄[R] a - b ⋄[R] (c ⋄[R] a)) := by rw [hls]
          _ = (c ⋄[R] b) ⋄[R] a - (b ⋄[R] c) ⋄[R] a + b ⋄[R] (c ⋄[R] a) := by abel
      rw [heq]
      have hcb : c ⋄[R] b ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij, Nat.add_comm]; exact Dialgebra.circMul_mem_lowerPower hj hi hc hb
      have hbc : b ⋄[R] c ∈ Dialgebra.lowerPower R P A k := by
        rw [← hij]; exact Dialgebra.circMul_mem_lowerPower hi hj hb hc
      have hca : c ⋄[R] a ∈ Dialgebra.lowerPower R P A (j + 1) :=
        Dialgebra.circMul_mem_lowerPower (i := j) (j := 1) hj le_rfl hc (by simpa using ha)
      exact T.add_mem
        (T.sub_mem (Submodule.mem_sup_right <| Dialgebra.circMul_mem_circSubmodule hcb ha)
          (Submodule.mem_sup_right <| Dialgebra.circMul_mem_circSubmodule hbc ha))
        (hprev2 (Dialgebra.circMul_mem_circSubmodule hb hca))
    exact hle hu

private theorem lowerPower_succ_inner {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {A : Submodule R P} {k : ℕ}
    (hih : ∀ n, 1 ≤ n → n < k → Dialgebra.lowerPower R P A (n + 1) = lowerSuccTarget R P A n) :
    ∀ d j : ℕ, 1 ≤ j → (d + 1) + j = k + 1 →
      Dialgebra.dotSubmodule R (Dialgebra.lowerPower R P A (d + 1))
        (Dialgebra.lowerPower R P A j) ≤ lowerSuccTarget R P A k ∧
      Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A (d + 1))
        (Dialgebra.lowerPower R P A j) ≤ lowerSuccTarget R P A k ∧
      Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A j)
        (Dialgebra.lowerPower R P A (d + 1)) ≤ lowerSuccTarget R P A k := by
  intro d
  induction d with
  | zero =>
    intro j hj hsum
    have hjk : j = k := by omega
    subst hjk
    rw [Dialgebra.lowerPower_one]
    exact ⟨le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, le_sup_right⟩
  | succ m ih =>
    intro j hj hsum
    have hprev := ih (j + 1) (by omega) (by omega)
    have hrec := hih (m + 1) (by omega) (by omega)
    exact ⟨lowerPower_succ_step_dot (by omega) hj (by omega) hrec hprev.1,
      lowerPower_succ_step_circLeft (by omega) hj (by omega) hrec hprev.2.2,
      lowerPower_succ_step_circRight (by omega) hj (by omega) hrec hprev.2.1 hprev.2.2⟩

/-- For any `R`-submodule `A` of a transposed Novikov–Poisson algebra over a commutative ring
with invertible `2` (generalizing Proposition 2.7 from subalgebras to arbitrary `R`-submodules),
the lower central series satisfies `A^{k + 1} = A ⋆ A^k ⊔ A ⋄ A^k ⊔ A^k ⋄ A` for all `k ≥ 1`. -/
theorem lowerPower_succ_eq {R P : Type*} [CommRing R] [AddCommGroup P] [Module R P]
    [Dialgebra R P] [TransposedNovikovPoisson R P] [Invertible (2 : R)]
    {A : Submodule R P} {k : ℕ} (hk : 1 ≤ k) :
    Dialgebra.lowerPower R P A (k + 1) =
      Dialgebra.dotSubmodule R A (Dialgebra.lowerPower R P A k) ⊔
      Dialgebra.circSubmodule R A (Dialgebra.lowerPower R P A k) ⊔
      Dialgebra.circSubmodule R (Dialgebra.lowerPower R P A k) A := by
  have hmain : ∀ m : ℕ, 1 ≤ m → Dialgebra.lowerPower R P A (m + 1) = lowerSuccTarget R P A m := by
    intro m hm
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      have hrhs : lowerSuccTarget R P A m ≤ Dialgebra.lowerPower R P A (m + 1) := by
        refine sup_le (sup_le ?_ ?_) ?_
        · rw [Dialgebra.dotSubmodule_le_iff]; intro a ha b hb
          rw [Nat.add_comm m 1]
          exact Dialgebra.dotMul_mem_lowerPower (i := 1) (j := m) le_rfl hm
            (by simpa using ha) hb
        · rw [Dialgebra.circSubmodule_le_iff]; intro a ha b hb
          rw [Nat.add_comm m 1]
          exact Dialgebra.circMul_mem_lowerPower (i := 1) (j := m) le_rfl hm
            (by simpa using ha) hb
        · rw [Dialgebra.circSubmodule_le_iff]; intro b hb a ha
          exact Dialgebra.circMul_mem_lowerPower hm le_rfl hb (by simpa using ha)
      refine le_antisymm ?_ hrhs
      rcases m with _ | _ | m
      · omega
      · rw [Dialgebra.lowerPower_two, lowerSuccTarget, Dialgebra.lowerPower_one,
          Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
        exact le_sup_left
      · rw [Dialgebra.lowerPower_eq_iSup R P A (by omega)]
        refine iSup₂_le fun i hi ↦ ?_
        simp only [Finset.mem_Ico] at hi
        have hinner := lowerPower_succ_inner (fun n hn hlt ↦ ih n hlt hn)
          (i - 1) (m + 2 + 1 - i) (by omega) (by omega)
        rw [Nat.sub_add_cancel hi.1] at hinner
        rw [Dialgebra.mulSubmodule_eq_dotSubmodule_sup_circSubmodule]
        exact sup_le hinner.1 hinner.2.1
  exact hmain k hk

end LowerPowerSucc

end TransposedNovikovPoisson

end Papers.arxiv_2607_00323
