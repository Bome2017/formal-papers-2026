module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahesh Ramani, Shlok Kumar, "An Optimal
   14-Symbol Hybrid Basis for BCH-Algebras", arXiv:2603.29137, https://arxiv.org/abs/2603.29137v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.BCHAlgebra

import Mathlib.Tactic.FinCases

/-!
# Axiomatic Equivalence of the 14-Symbol Hybrid Basis for BCH-Algebras

This module formalizes Sections 2 and 3 of Mahesh Ramani and Shlok Kumar, *An Optimal 14-Symbol
Hybrid Basis for BCH-Algebras* (`arXiv:2603.29137v1`). We define the two-axiom hybrid presentation
`{G, A3}` of type `(2, 0)`, consisting of the single 14-symbol equation
`((x * y) * z) * ((x * (z * 0)) * y) = 0` (`G`) together with the standard antisymmetry
quasi-identity `x * y = 0 ∧ y * x = 0 → x = y` (`A3`), and establish its equivalence with the
standard three-axiom presentation `{B1, B2, B3}` of Hu–Li BCH-algebras both as algebraic structures
on an arbitrary carrier `X` and as first-order quasivarieties over `FirstOrder.Language.bch`.

## Main declarations

- `Papers.arxiv_2603_29137.HybridBCH`: typeclass of algebras `(X, *, 0)` satisfying `(G)` and
  `(A3)`, with extensionality `HybridBCH.ext`.
- `Papers.arxiv_2603_29137.lemma_one`, `Papers.arxiv_2603_29137.lemma_two`,
  `Papers.arxiv_2603_29137.lemma_three`, `Papers.arxiv_2603_29137.lemma_four`,
  `Papers.arxiv_2603_29137.axiom_G_of_bch`: Section 3.1 derivation of `(G)` from `{B1, B2, B3}`.
- `Papers.arxiv_2603_29137.lemma_five_left`, `Papers.arxiv_2603_29137.lemma_five_right`,
  `Papers.arxiv_2603_29137.lemma_five`, `Papers.arxiv_2603_29137.lemma_six`,
  `Papers.arxiv_2603_29137.axiom_B1_of_hybrid`, `Papers.arxiv_2603_29137.lemma_seven`,
  `Papers.arxiv_2603_29137.lemma_eight`, `Papers.arxiv_2603_29137.axiom_B3_of_hybrid`:
  Section 3.2 derivation of `(B1)` and `(B3)` from `{G, A3}`.
- `Papers.arxiv_2603_29137.equivHybridBCH`: canonical equivalence `BCHAlgebra X ≃ HybridBCH X`.
- `Papers.arxiv_2603_29137.axiomGEq`, `Papers.arxiv_2603_29137.hybridBCHQuasivariety`,
  `Papers.arxiv_2603_29137.candidateHybridQuasivariety`,
  `Papers.arxiv_2603_29137.bchQuasivariety_models_iff_hybridBCHQuasivariety`: first-order
  quasivariety formulation of axiomatic equivalence over `FirstOrder.Language.bch`.

## Source correspondence

Corresponds to `14-BCH-Axiom.tex` (`arXiv:2603.29137v1`):

- Section 2 (`14-BCH-Axiom.tex:45-62`): `HybridBCH`, `axiomGEq`, `hybridBCHQuasivariety`,
  `candidateHybridQuasivariety`.
- Section 3, Theorem 1 (`14-BCH-Axiom.tex:65-67`): `equivHybridBCH`,
  `bchQuasivariety_models_iff_hybridBCHQuasivariety`,
  `candidateHybridQuasivariety_axiomGEq_models_iff`.
- Section 3.1, Lemmas 1–4 and Proof of Axiom `(G)` (`14-BCH-Axiom.tex:71-136`): `lemma_one`,
  `lemma_two`, `lemma_three`, `lemma_four`, `axiom_G_of_bch`, `toHybridBCH`.
- Section 3.2, Lemmas 5–8 and Proofs of `(B1)` and `(B3)` (`14-BCH-Axiom.tex:138-187`):
  `lemma_five_left`, `lemma_five_right`, `lemma_five`, `lemma_six`, `axiom_B1_of_hybrid`,
  `lemma_seven`, `lemma_eight`, `axiom_B3_of_hybrid`, `HybridBCH.toBCHAlgebra`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29137

open FirstOrder FirstOrder.Language

universe u w

/-! ### Section 2: Two-Axiom Hybrid Basis `{G, A3}` -/

/-- An algebra `(X, *, 0)` of type `(2, 0)` satisfying the two-axiom hybrid BCH basis `{G, A3}`:
the 14-symbol equation `((x * y) * z) * ((x * (z * 0)) * y) = 0` (`G`) and the antisymmetry
quasi-identity `x * y = 0 → y * x = 0 → x = y` (`A3`). -/
class HybridBCH (X : Type*) extends Zero X where
  /-- Binary operation `x * y`. -/
  mul : X → X → X
  /-- Single 14-symbol equational axiom `(G)`: `((x * y) * z) * ((x * (z * 0)) * y) = 0`. -/
  axiom_G (x y z : X) : mul (mul (mul x y) z) (mul (mul x (mul z 0)) y) = 0
  /-- Antisymmetry quasi-identity `(A3)`: if `x * y = 0` and `y * x = 0`, then `x = y`. -/
  axiom_A3 {x y : X} : mul x y = 0 → mul y x = 0 → x = y

namespace HybridBCH

/-- Extensionality for `HybridBCH` structures on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : HybridBCH X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hmul : ∀ x y : X, @mul X A x y = @mul X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h0 hmul
  rename_i zA mulA _ _ zB mulB _ _
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  have hf : mulA = mulB := funext₂ hmul
  subst hf
  rfl

end HybridBCH

/-! ### Section 3.1: Direction 1 — Standard Basis `{B1, B2, B3}` Implies Axiom `(G)` -/

section Direction1

variable {X : Type u} [BCHAlgebra X]

/-- In any BCH-algebra `(X, *, 0)`, `(x * y) * x = 0 * y` for all `x, y : X`. -/
theorem lemma_one (x y : X) :
    BCHAlgebra.bchMul (BCHAlgebra.bchMul x y) x = BCHAlgebra.bchMul 0 y := by
  rw [BCHAlgebra.bchMul_left_comm, BCHAlgebra.bchMul_self]

/-- In any BCH-algebra `(X, *, 0)`, `((x * y) * z) * (x * z) = 0 * y` for all `x, y, z : X`. -/
theorem lemma_two (x y z : X) :
    BCHAlgebra.bchMul (BCHAlgebra.bchMul (BCHAlgebra.bchMul x y) z) (BCHAlgebra.bchMul x z) =
      BCHAlgebra.bchMul 0 y := by
  rw [BCHAlgebra.bchMul_left_comm x y z, lemma_one]

/-- In any BCH-algebra `(X, *, 0)`, `0 * (x * (x * y)) = 0 * y` for all `x, y : X`. -/
theorem lemma_three (x y : X) :
    BCHAlgebra.bchMul 0 (BCHAlgebra.bchMul x (BCHAlgebra.bchMul x y)) =
      BCHAlgebra.bchMul 0 y := by
  have h := lemma_two x y (BCHAlgebra.bchMul x y)
  rwa [BCHAlgebra.bchMul_self] at h

/-- In any BCH-algebra `(X, *, 0)`, `x * 0 = x` for all `x : X`. -/
theorem lemma_four (x : X) : BCHAlgebra.bchMul x 0 = x := by
  have h1 : BCHAlgebra.bchMul (BCHAlgebra.bchMul x 0) x = 0 := by
    rw [BCHAlgebra.bchMul_left_comm, BCHAlgebra.bchMul_self, BCHAlgebra.bchMul_self]
  have hab : ∀ y : X, BCHAlgebra.bchMul (BCHAlgebra.bchMul x (BCHAlgebra.bchMul x y)) y = 0 := by
    intro y
    rw [BCHAlgebra.bchMul_left_comm, BCHAlgebra.bchMul_self]
  have himp : ∀ y : X,
      BCHAlgebra.bchMul y (BCHAlgebra.bchMul x (BCHAlgebra.bchMul x y)) = 0 →
        BCHAlgebra.bchMul x (BCHAlgebra.bchMul x y) = y :=
    fun _ hba ↦ BCHAlgebra.bchMul_antisymm (hab _) hba
  have h0 : BCHAlgebra.bchMul 0 (BCHAlgebra.bchMul x (BCHAlgebra.bchMul x 0)) = 0 := by
    rw [lemma_three x 0, BCHAlgebra.bchMul_self]
  exact BCHAlgebra.bchMul_antisymm h1 (himp 0 h0)

/-- Every BCH-algebra `(X, *, 0)` satisfies the 14-symbol equation `(G)`:
`((x * y) * z) * ((x * (z * 0)) * y) = 0`. -/
theorem axiom_G_of_bch (x y z : X) :
    BCHAlgebra.bchMul
      (BCHAlgebra.bchMul (BCHAlgebra.bchMul x y) z)
      (BCHAlgebra.bchMul (BCHAlgebra.bchMul x (BCHAlgebra.bchMul z 0)) y) = 0 := by
  rw [lemma_four z, BCHAlgebra.bchMul_left_comm x y z, BCHAlgebra.bchMul_self]

end Direction1

/-- Canonical `HybridBCH` structure induced by any `BCHAlgebra`. -/
@[instance_reducible]
def toHybridBCH (X : Type u) [A : BCHAlgebra X] : HybridBCH X where
  toZero := A.toZero
  mul := BCHAlgebra.bchMul
  axiom_G := axiom_G_of_bch
  axiom_A3 := BCHAlgebra.bchMul_antisymm

/-- Zero in `toHybridBCH X` agrees definitionally with `0 : X`. -/
theorem toHybridBCH_zero (X : Type u) [BCHAlgebra X] :
    @Zero.zero X (toHybridBCH X).toZero = 0 := by rfl

@[simp]
theorem toHybridBCH_mul (X : Type u) [BCHAlgebra X] (x y : X) :
    @HybridBCH.mul X (toHybridBCH X) x y = BCHAlgebra.bchMul x y := by rfl

/-! ### Section 3.2: Direction 2 — Hybrid Basis `{G, A3}` Implies `(B1)` and `(B3)` -/

section Direction2

variable {X : Type u} [HybridBCH X]

open HybridBCH

private theorem step_h2 (x y z : X) :
    mul (mul (mul (mul (mul x 0) y) z) (mul x (mul y 0))) (mul 0 z) = 0 := by
  have h := axiom_G (mul (mul x 0) y) z (mul x (mul y 0))
  rwa [axiom_G x 0 y] at h

private theorem step_h3 (x y : X) :
    mul (mul 0 (mul x (mul y 0))) (mul 0 (mul (mul x (mul y 0)) 0)) = 0 := by
  have h := step_h2 x y (mul (mul x (mul y 0)) 0)
  rwa [axiom_G x 0 y] at h

private theorem step_h4 (x y z : X) :
    mul (mul (mul (mul x y) (mul (mul x (mul (mul z 0) 0)) y)) z) 0 = 0 := by
  have h := axiom_G (mul x y) (mul (mul x (mul (mul z 0) 0)) y) z
  rwa [axiom_G x y (mul z 0)] at h

private theorem step_h5 (x : X) :
    mul (mul 0 (mul x 0)) (mul 0 (mul (mul x 0) 0)) = 0 := by
  let c : X := mul (mul (mul (0 : X) 0) (mul (mul 0 (mul (mul 0 0) 0)) 0)) 0
  have hc : mul c 0 = 0 := step_h4 0 0 0
  have h := step_h3 x c
  rwa [hc] at h

private theorem step_zero_mul_zero_right :
    mul (mul (0 : X) 0) (mul 0 (mul 0 0)) = 0 := by
  let c : X := mul (mul (mul (0 : X) 0) (mul (mul 0 (mul (mul 0 0) 0)) 0)) 0
  have hc : mul c 0 = 0 := step_h4 0 0 0
  have h := step_h5 c
  rwa [hc] at h

private theorem step_h6 (x : X) :
    mul (mul (mul 0 (mul 0 (mul (mul x 0) 0))) x) 0 = 0 := by
  have h := axiom_G 0 (mul 0 (mul (mul x 0) 0)) x
  rwa [step_h5 x] at h

private theorem step_h7 (x y z : X) :
    mul 0 (mul (mul (mul x y) (mul (mul (mul x (mul z 0)) y) 0)) z) = 0 := by
  have h := axiom_G (mul x y) z (mul (mul x (mul z 0)) y)
  rwa [axiom_G x y z] at h

private theorem step_h8 (x y : X) :
    mul 0 (mul (mul (mul (mul x 0) y) 0) (mul x (mul (mul y 0) 0))) = 0 := by
  have h := step_h7 (mul x 0) y (mul x (mul (mul y 0) 0))
  rwa [step_h4 x 0 y] at h

private theorem zero_mul_zero : mul (0 : X) 0 = 0 := by
  let d : X := mul (0 : X) (mul 0 (mul (mul 0 0) 0))
  have hd0 : mul (mul d 0) 0 = 0 := step_h6 0
  have h9 : mul (mul (mul 0 (mul 0 0)) d) 0 = 0 := by
    have h := step_h6 d
    rwa [hd0] at h
  have h10 : mul 0 (mul (mul (mul 0 d) 0) 0) = 0 := by
    have h := step_h7 0 d 0
    rwa [h9] at h
  have h11 : mul (mul (mul 0 0) (mul 0 d)) 0 = 0 := by
    have h := step_h6 (mul 0 d)
    rwa [h10] at h
  have h12 : mul (0 : X) (mul 0 0) = 0 := by
    have h := step_h8 (0 : X) (mul 0 d)
    rwa [h11, h10] at h
  have h13 : mul (mul (0 : X) 0) 0 = 0 := by
    have h := step_zero_mul_zero_right (X := X)
    rwa [h12] at h
  exact axiom_A3 h13 h12

private theorem eq_zero_of_mul_zero {u : X} (hu : mul u 0 = 0) : u = 0 := by
  have hu0 : mul (mul u 0) 0 = 0 := by rw [hu, zero_mul_zero]
  have hL : mul (mul 0 u) 0 = 0 := by
    have h := step_h6 u
    rwa [hu0, zero_mul_zero, zero_mul_zero] at h
  have hR : mul 0 (mul 0 u) = 0 := by
    have h := step_h7 0 (mul 0 (mul (mul u 0) 0)) u
    rwa [step_h5 u, hu0, zero_mul_zero, zero_mul_zero, zero_mul_zero] at h
  exact axiom_A3 hu (axiom_A3 hL hR)

private theorem mul_mul_zero_cancel (x y : X) :
    mul (mul x y) (mul (mul x 0) y) = 0 := by
  have h := step_h4 x y 0
  rw [zero_mul_zero, zero_mul_zero] at h
  exact eq_zero_of_mul_zero (eq_zero_of_mul_zero h)

/-- First milestone identity under `{G, A3}`: `x * ((x * 0) * 0) = 0` for all `x : X`. -/
theorem lemma_five_left (x : X) : mul x (mul (mul x 0) 0) = 0 := by
  have h1 := mul_mul_zero_cancel x 0
  have h2 := mul_mul_zero_cancel x (mul (mul x 0) 0)
  rw [h1] at h2
  exact eq_zero_of_mul_zero h2

/-- Second milestone identity under `{G, A3}`: `((x * 0) * 0) * x = 0` for all `x : X`. -/
theorem lemma_five_right (x : X) : mul (mul (mul x 0) 0) x = 0 := by
  have h1 := axiom_G x 0 (mul x 0)
  rw [lemma_five_left x, zero_mul_zero] at h1
  have h2 : mul (mul x 0) (mul x 0) = 0 := eq_zero_of_mul_zero h1
  have h3 := axiom_G (mul x 0) 0 x
  rw [h2, zero_mul_zero] at h3
  exact eq_zero_of_mul_zero h3

/-- Combined milestone identities under `{G, A3}`:
`x * ((x * 0) * 0) = 0` and `((x * 0) * 0) * x = 0` for all `x : X`. -/
theorem lemma_five (x : X) :
    mul x (mul (mul x 0) 0) = 0 ∧ mul (mul (mul x 0) 0) x = 0 :=
  ⟨lemma_five_left x, lemma_five_right x⟩

/-- Double-zero involution under `{G, A3}`: `(x * 0) * 0 = x` for all `x : X`. -/
theorem lemma_six (x : X) : mul (mul x 0) 0 = x :=
  axiom_A3 (lemma_five_right x) (lemma_five_left x)

/-- Derivation of self-annihilation `(B1)` from `{G, A3}`: `x * x = 0` for all `x : X`. -/
theorem axiom_B1_of_hybrid (x : X) : mul x x = 0 := by
  have h := lemma_five_right x
  rwa [lemma_six x] at h

/-- Right-zero identity under `{G, A3}`: `x * 0 = x` for all `x : X`. -/
theorem lemma_seven (x : X) : mul x 0 = x := by
  have h_right : ∀ a : X, mul a (mul a 0) = 0 := by
    intro a
    have h := mul_mul_zero_cancel a (mul a 0)
    rw [axiom_B1_of_hybrid (mul a 0)] at h
    exact eq_zero_of_mul_zero h
  have h_left : mul (mul x 0) x = 0 := by
    have h := h_right (mul x 0)
    rwa [lemma_six x] at h
  exact axiom_A3 h_left (h_right x)

/-- Right-exchange annihilation identity under `{G, A3}`:
`((x * y) * z) * ((x * z) * y) = 0` for all `x, y, z : X`. -/
theorem lemma_eight (x y z : X) :
    mul (mul (mul x y) z) (mul (mul x z) y) = 0 := by
  have h := axiom_G x y z
  rwa [lemma_seven z] at h

/-- Derivation of right commutativity `(B3)` from `{G, A3}`:
`(x * y) * z = (x * z) * y` for all `x, y, z : X`. -/
theorem axiom_B3_of_hybrid (x y z : X) :
    mul (mul x y) z = mul (mul x z) y :=
  axiom_A3 (lemma_eight x y z) (lemma_eight x z y)

end Direction2

/-- Canonical `BCHAlgebra` structure induced by any `HybridBCH`. -/
@[instance_reducible]
def HybridBCH.toBCHAlgebra (X : Type u) [A : HybridBCH X] : BCHAlgebra X where
  toZero := A.toZero
  bchMul := HybridBCH.mul
  bchMul_self := axiom_B1_of_hybrid
  bchMul_antisymm := HybridBCH.axiom_A3
  bchMul_left_comm := axiom_B3_of_hybrid

/-- Zero in `HybridBCH.toBCHAlgebra X` agrees definitionally with `0 : X`. -/
theorem HybridBCH.toBCHAlgebra_zero (X : Type u) [HybridBCH X] :
    @Zero.zero X (HybridBCH.toBCHAlgebra X).toZero = 0 := by rfl

@[simp]
theorem HybridBCH.toBCHAlgebra_bchMul (X : Type u) [HybridBCH X] (x y : X) :
    @BCHAlgebra.bchMul X (HybridBCH.toBCHAlgebra X) x y = HybridBCH.mul x y := by rfl

/-! ### Section 3, Theorem 1: Algebraic and First-Order Quasivariety Equivalence -/

/-- Canonical bijection between standard `{B1, B2, B3}` `BCHAlgebra` structures on `X` and
two-axiom `{G, A3}` `HybridBCH` structures on `X`, preserving `0` and the binary operation. -/
def equivHybridBCH (X : Type u) : BCHAlgebra X ≃ HybridBCH X where
  toFun A := @toHybridBCH X A
  invFun A := @HybridBCH.toBCHAlgebra X A
  left_inv _ := BCHAlgebra.ext rfl (fun _ _ ↦ rfl)
  right_inv _ := HybridBCH.ext rfl (fun _ _ ↦ rfl)

@[simp]
theorem equivHybridBCH_apply (X : Type u) (A : BCHAlgebra X) :
    equivHybridBCH X A = @toHybridBCH X A := by rfl

@[simp]
theorem equivHybridBCH_symm_apply (X : Type u) (A : HybridBCH X) :
    (equivHybridBCH X).symm A = @HybridBCH.toBCHAlgebra X A := by rfl

/-- Left-hand side term `((x₀ * x₁) * x₂) * ((x₀ * (x₂ * 0)) * x₁)` of the 14-symbol axiom `(G)`
over `FirstOrder.Language.bch`. -/
def axiomGLHS : Language.bch.Term (Fin 3) :=
  bchTermMul
    (bchTermMul (bchTermMul (Term.var 0) (Term.var 1)) (Term.var 2))
    (bchTermMul (bchTermMul (Term.var 0) (bchTermMul (Term.var 2) bchTermZero)) (Term.var 1))

/-- Definitional equality for `axiomGLHS`. -/
theorem axiomGLHS_def :
    axiomGLHS =
      bchTermMul
        (bchTermMul (bchTermMul (Term.var 0) (Term.var 1)) (Term.var 2))
        (bchTermMul (bchTermMul (Term.var 0) (bchTermMul (Term.var 2) bchTermZero))
          (Term.var 1)) := by rfl

/-- Right-hand side term `0` of the 14-symbol axiom `(G)` over `FirstOrder.Language.bch`. -/
def axiomGRHS : Language.bch.Term (Fin 3) :=
  bchTermZero

/-- Definitional equality for `axiomGRHS`. -/
theorem axiomGRHS_def : axiomGRHS = bchTermZero := by rfl

/-- Finitary equation `(G)` over `FirstOrder.Language.bch`:
`((x₀ * x₁) * x₂) * ((x₀ * (x₂ * 0)) * x₁) ≈ 0`. -/
def axiomGEq : Language.bch.FinEquation :=
  ⟨3, axiomGLHS, axiomGRHS⟩

/-- Definitional equality for `axiomGEq`. -/
theorem axiomGEq_def : axiomGEq = ⟨3, axiomGLHS, axiomGRHS⟩ := by rfl

/-- The hybrid quasivariety over `FirstOrder.Language.bch` obtained by pairing an arbitrary
candidate finitary equation `e` with the standard antisymmetry quasi-identity `(A3)` (`B2`). -/
def candidateHybridQuasivariety (e : Language.bch.FinEquation) :
    Language.bch.Quasivariety :=
  ⟨{QuasiIdentity.ofEquation e.1 e.2.1 e.2.2, bchB2Quasi}⟩

/-- Definitional equality for `candidateHybridQuasivariety`. -/
theorem candidateHybridQuasivariety_def (e : Language.bch.FinEquation) :
    candidateHybridQuasivariety e =
      ⟨{QuasiIdentity.ofEquation e.1 e.2.1 e.2.2, bchB2Quasi}⟩ := by rfl

/-- Characterization of models of `candidateHybridQuasivariety e`: a `Language.bch.Structure M`
models `candidateHybridQuasivariety e` iff `M` satisfies the equation `e` and the antisymmetry
quasi-identity `bchB2Quasi`. -/
@[simp]
theorem candidateHybridQuasivariety_models_iff (e : Language.bch.FinEquation)
    (M : Type w) [Language.bch.Structure M] :
    (candidateHybridQuasivariety e).Models M ↔
      SatisfiesEquation M e.2.1 e.2.2 ∧ bchB2Quasi.Holds M := by
  constructor
  · intro h
    refine ⟨?_, h bchB2Quasi (Or.inr rfl)⟩
    have he := h (QuasiIdentity.ofEquation e.1 e.2.1 e.2.2) (Or.inl rfl)
    rwa [QuasiIdentity.ofEquation_holds_iff] at he
  · rintro ⟨he, hb2⟩ q hq
    rcases hq with rfl | rfl
    · rwa [QuasiIdentity.ofEquation_holds_iff]
    · exact hb2

/-- The two-axiom hybrid quasivariety `{G, A3}` over `FirstOrder.Language.bch`. -/
def hybridBCHQuasivariety : Language.bch.Quasivariety :=
  candidateHybridQuasivariety axiomGEq

/-- Definitional equality for `hybridBCHQuasivariety`. -/
theorem hybridBCHQuasivariety_def :
    hybridBCHQuasivariety = candidateHybridQuasivariety axiomGEq := by rfl

/-- First-order quasivariety equivalence of `{B1, B2, B3}` and `{G, A3}`: a type-`(2, 0)`
structure `M` models the standard BCH quasivariety `bchQuasivariety` if and only if it models
`hybridBCHQuasivariety`. -/
theorem bchQuasivariety_models_iff_hybridBCHQuasivariety (M : Type w)
    [S : Language.bch.Structure M] :
    bchQuasivariety.Models M ↔ hybridBCHQuasivariety.Models M := by
  rw [hybridBCHQuasivariety, candidateHybridQuasivariety_models_iff]
  dsimp only [axiomGEq]
  constructor
  · intro hM
    let A : BCHAlgebra M := BCHAlgebra.ofBchQuasivariety M hM
    have hz : @OfNat.ofNat M 0 (@Zero.toOfNat0 M A.toZero) =
        Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 :=
      BCHAlgebra.ofBchQuasivariety_zero M hM
    refine ⟨?_, hM BchStandardAxiom.b2.toQuasiIdentity ⟨.b2, rfl⟩⟩
    rw [satisfiesEquation_iff]
    intro v
    have hG := @axiom_G_of_bch M A (v 0) (v 1) (v 2)
    simpa [axiomGLHS, axiomGRHS, A, hz] using hG
  · rintro ⟨hG, hA3⟩
    rw [bchB2Quasi_holds_iff] at hA3
    rw [satisfiesEquation_iff] at hG
    let mOp : M → M → M := fun a b ↦ Structure.funMap (L := Language.bch) bchMulFunc ![a, b]
    let z0 : M := Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0
    let H : HybridBCH M :=
      { toZero := ⟨z0⟩
        mul := mOp
        axiom_G := fun x y z ↦ by
          change mOp (mOp (mOp x y) z) (mOp (mOp x (mOp z z0)) y) = z0
          simpa [axiomGLHS, axiomGRHS, mOp, z0] using hG ![x, y, z]
        axiom_A3 := fun {x y} hxy hyx ↦ hA3 x y hxy hyx }
    let A : BCHAlgebra M := @HybridBCH.toBCHAlgebra M H
    have hEq : @BCHAlgebra.toBchStructure M A = S := by
      apply Language.Structure.ext
      · funext _ f x
        cases f with
        | mul =>
          change Structure.funMap (L := Language.bch) bchMulFunc ![x 0, x 1] =
            Structure.funMap (L := Language.bch) bchMulFunc x
          congr 1
          funext i
          fin_cases i <;> rfl
        | zero =>
          change Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0 =
            Structure.funMap (L := Language.bch) bchZeroFunc x
          congr 1
          exact Subsingleton.elim _ _
      · funext _ r
        exact Empty.elim r
    exact hEq ▸ @BCHAlgebra.models_bchQuasivariety M A

/-- Specialization of `bchQuasivariety_models_iff_hybridBCHQuasivariety` to
`candidateHybridQuasivariety axiomGEq`. -/
theorem candidateHybridQuasivariety_axiomGEq_models_iff (M : Type w)
    [Language.bch.Structure M] :
    (candidateHybridQuasivariety axiomGEq).Models M ↔ bchQuasivariety.Models M :=
  (bchQuasivariety_models_iff_hybridBCHQuasivariety M).symm

/-! ### Non-Degenerate Proper BCH-Algebra Instantiation -/

/-- Canonical `HybridBCH` instance on the four-element proper (non-BCI) BCH-algebra
`BCHAlgebra.FourElemProperBCH`, witnessing joint non-vacuity of `{G, A3}` outside BCI- and
BCK-algebras. -/
instance instHybridBCHFourElemProper : HybridBCH BCHAlgebra.FourElemProperBCH :=
  toHybridBCH BCHAlgebra.FourElemProperBCH

/-- Explicit check on `BCHAlgebra.FourElemProperBCH` that the hybrid structure recovers the
non-BCI BCH-algebra under `equivHybridBCH.symm`. -/
theorem fourElemProperBCH_not_isBCI_via_hybrid :
    ¬ @BCHAlgebra.IsBCI BCHAlgebra.FourElemProperBCH
        ((equivHybridBCH BCHAlgebra.FourElemProperBCH).symm instHybridBCHFourElemProper) := by
  have h : (equivHybridBCH BCHAlgebra.FourElemProperBCH).symm instHybridBCHFourElemProper =
      BCHAlgebra.FourElemProperBCH.instBCHAlgebra :=
    (equivHybridBCH BCHAlgebra.FourElemProperBCH).left_inv
      BCHAlgebra.FourElemProperBCH.instBCHAlgebra
  rw [h]
  exact BCHAlgebra.FourElemProperBCH.not_isBCI

end Papers.arxiv_2603_29137

end
