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

public import Papers.arxiv_2603_29137.SymbolCount

import Mathlib.Tactic.FinCases

/-!
# Finite Soundness and Completeness Countermodels for Hybrid BCH Minimality

This module constructs the finite BCH-algebra soundness countermodels and the finite `(A3)`-algebra
completeness countermodels used in Section 4 of Mahesh Ramani and Shlok Kumar, *An Optimal
14-Symbol Hybrid Basis for BCH-Algebras* (`arXiv:2603.29137v1`), to prove that no equation of `12`
or fewer symbols can replace `(B1)` and `(B3)` when paired with `(A3)`.

1. **Finite BCH-algebra soundness countermodels** (violating candidate equations that are not
   theorems of BCH-algebras):
   - `ZMod 8` (`BCHAlgebra.ofAddCommGroup (ZMod 8)`, defined in `SymbolCount.lean`),
   - `TwoElemBoolBCH` (`2` elements, Boolean difference `x \ y`),
   - `FourElemBCHA` (`4` elements),
   - `FourElemBCHB` (`4` elements).
2. **Finite `(A3)` completeness countermodels** (satisfying `(A3)` and the candidate equation while
   violating either `(B1)` or `(B3)`):
   - `ConstOneAlg` (`2` elements, `x * y = 1`, refuting all `mul = mul` equations),
   - `LeftProjAlg` (`2` elements, `x * y = x`, refuting all equations with matching leftmost leaf),
   - `ThreeElemM1` (`3` elements, satisfying `(B1)` and `(A3)` while failing `(B3)`),
   - `ThreeElemM2` (`3` elements, strict order indicator `y < x`, failing `(B3)`),
   - `ThreeElemM5` (`3` elements, satisfying `(A3)` while failing `(B1)` at `2 * 2 = 1`).

## Main declarations

- `Papers.arxiv_2603_29137.TwoElemBoolBCH`, `Papers.arxiv_2603_29137.FourElemBCHA`,
  `Papers.arxiv_2603_29137.FourElemBCHB`: finite `BCHAlgebra` soundness countermodels.
- `Papers.arxiv_2603_29137.ConstOneAlg`, `Papers.arxiv_2603_29137.LeftProjAlg`,
  `Papers.arxiv_2603_29137.ThreeElemM1`, `Papers.arxiv_2603_29137.ThreeElemM2`,
  `Papers.arxiv_2603_29137.ThreeElemM5`: finite non-BCH `(A3)` completeness countermodels.
- `Papers.arxiv_2603_29137.BinTerm.leftmostLeaf`,
  `Papers.arxiv_2603_29137.constOneAlg_satisfies_mul_mul`,
  `Papers.arxiv_2603_29137.leftProjAlg_satisfies_of_leftmostLeaf_eq`,
  `Papers.arxiv_2603_29137.twoElemBoolBCH_not_satisfies_var_of_leftmostLeaf_ne`: structural
  countermodel elimination lemmas.
- `Papers.arxiv_2603_29137.HasFiniteCountermodel`,
  `Papers.arxiv_2603_29137.killedBySixModels`,
  `Papers.arxiv_2603_29137.hasFiniteCountermodel_zero_of_killedBySixModels`: Boolean model-check
  certificate and soundness theorem.

## Source correspondence

Corresponds to `14-BCH-Axiom.tex` (`arXiv:2603.29137v1`):

- Section 4, Soundness & Completeness criteria (`14-BCH-Axiom.tex:198-205`):
  `HasFiniteCountermodel`, `TwoElemBoolBCH`, `FourElemBCHA`, `FourElemBCHB`, `ConstOneAlg`,
  `LeftProjAlg`, `ThreeElemM1`, `ThreeElemM2`, `ThreeElemM5`,
  `hasFiniteCountermodel_zero_of_killedBySixModels`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29137

open FirstOrder FirstOrder.Language

universe u

/-! ### Leftmost-Leaf Invariant on `BinTerm` -/

namespace BinTerm

/-- Leftmost leaf of a `BinTerm α`: `none` if the leftmost leaf is `0`, and `some a` if the
leftmost leaf is `var a`. -/
@[expose]
def leftmostLeaf {α : Type*} : BinTerm α → Option α
  | .zero => none
  | .var a => some a
  | .mul l _ => leftmostLeaf l

@[simp]
theorem leftmostLeaf_zero {α : Type*} :
    (BinTerm.zero : BinTerm α).leftmostLeaf = none := rfl

@[simp]
theorem leftmostLeaf_var {α : Type*} (a : α) :
    (BinTerm.var a).leftmostLeaf = some a := rfl

@[simp]
theorem leftmostLeaf_mul {α : Type*} (l r : BinTerm α) :
    (BinTerm.mul l r).leftmostLeaf = l.leftmostLeaf := rfl

@[simp]
theorem leftmostLeaf_map {α β : Type*} (f : α → β) (t : BinTerm α) :
    (t.map f).leftmostLeaf = t.leftmostLeaf.map f := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul l _ ihl _ => exact ihl

end BinTerm

/-! ### Finite Countermodel Dichotomy Predicate -/

/-- Soundness/completeness finite-countermodel dichotomy for a finitary equation `e` in universe
`u`: either `e` fails in some finite `BCHAlgebra` `M : Type u` (unsoundness), or some finite
type-`(2, 0)` structure `M : Type u` models `candidateHybridQuasivariety e` (`{e, A3}`) while
failing `bchQuasivariety` (incompleteness). -/
def HasFiniteCountermodel (e : Language.bch.FinEquation) : Prop :=
  (∃ (M : Type u) (_ : Fintype M) (_ : BCHAlgebra M),
      ¬ @SatisfiesEquation Language.bch M (BCHAlgebra.toBchStructure M) (Fin e.1) e.2.1 e.2.2) ∨
    (∃ (M : Type u) (_ : Fintype M) (_ : Language.bch.Structure M),
      (candidateHybridQuasivariety e).Models M ∧ ¬ bchQuasivariety.Models M)

/-- Definitional equality for `HasFiniteCountermodel`. -/
theorem hasFiniteCountermodel_def (e : Language.bch.FinEquation) :
    HasFiniteCountermodel.{u} e =
      ((∃ (M : Type u) (_ : Fintype M) (_ : BCHAlgebra M),
          ¬ @SatisfiesEquation Language.bch M (BCHAlgebra.toBchStructure M)
              (Fin e.1) e.2.1 e.2.2) ∨
        (∃ (M : Type u) (_ : Fintype M) (_ : Language.bch.Structure M),
          (candidateHybridQuasivariety e).Models M ∧ ¬ bchQuasivariety.Models M)) := by rfl

@[simp]
theorem hasFiniteCountermodel_iff (e : Language.bch.FinEquation) :
    HasFiniteCountermodel.{u} e ↔
      (∃ (M : Type u) (_ : Fintype M) (_ : BCHAlgebra M),
          ¬ @SatisfiesEquation Language.bch M (BCHAlgebra.toBchStructure M)
              (Fin e.1) e.2.1 e.2.2) ∨
        (∃ (M : Type u) (_ : Fintype M) (_ : Language.bch.Structure M),
          (candidateHybridQuasivariety e).Models M ∧ ¬ bchQuasivariety.Models M) := by rfl

@[instance_reducible]
private def uliftBchStructure (M : Type) [Language.bch.Structure M] :
    Language.bch.Structure (ULift.{u} M) where
  funMap f x := ULift.up (Structure.funMap (L := Language.bch) f (fun i ↦ (x i).down))
  RelMap r _ := Empty.elim r

@[instance_reducible]
private def uliftBCHAlgebra (M : Type) [BCHAlgebra M] : BCHAlgebra (ULift.{u} M) where
  toZero := ⟨ULift.up 0⟩
  bchMul a b := ULift.up (BCHAlgebra.bchMul a.down b.down)
  bchMul_self a := congrArg ULift.up (BCHAlgebra.bchMul_self a.down)
  bchMul_antisymm hab hba := ULift.down_injective <|
    BCHAlgebra.bchMul_antisymm (congrArg ULift.down hab) (congrArg ULift.down hba)
  bchMul_left_comm a b c := congrArg ULift.up (BCHAlgebra.bchMul_left_comm a.down b.down c.down)

private theorem uliftBCHAlgebra_toBchStructure (M : Type) [BCHAlgebra M] :
    @BCHAlgebra.toBchStructure (ULift.{u} M) (uliftBCHAlgebra.{u} M) =
      @uliftBchStructure.{u} M (BCHAlgebra.toBchStructure M) := by
  apply Language.Structure.ext
  · funext n f x
    cases f <;> rfl
  · funext n r
    exact Empty.elim r

private theorem ulift_realize_eq {α : Type*} (M : Type) [Language.bch.Structure M]
    (v : α → M) (t : Language.bch.Term α) :
    @Term.realize Language.bch (ULift.{u} M) (uliftBchStructure.{u} M) α
        (fun a ↦ ULift.up (v a)) t =
      ULift.up (Term.realize v t) := by
  let _ : Language.bch.Structure (ULift.{u} M) := uliftBchStructure.{u} M
  induction t with
  | var a => rfl
  | func f ts ih =>
    simp only [Term.realize]
    change ULift.up _ = ULift.up _
    congr 2
    funext i
    exact congrArg ULift.down (ih i)

private theorem ulift_satisfiesEquation_iff {α : Type*} (M : Type) [Language.bch.Structure M]
    (lhs rhs : Language.bch.Term α) :
    @SatisfiesEquation Language.bch (ULift.{u} M) (uliftBchStructure.{u} M) α lhs rhs ↔
      SatisfiesEquation M lhs rhs := by
  let _ : Language.bch.Structure (ULift.{u} M) := uliftBchStructure.{u} M
  rw [satisfiesEquation_iff, satisfiesEquation_iff]
  constructor
  · intro h v
    have hv := h (fun a ↦ ULift.up (v a))
    rw [ulift_realize_eq, ulift_realize_eq] at hv
    exact congrArg ULift.down hv
  · intro h w
    have hw_eq : w = fun a ↦ ULift.up (w a).down := rfl
    rw [hw_eq, ulift_realize_eq, ulift_realize_eq, h (fun a ↦ (w a).down)]

private theorem ulift_quasiIdentity_holds_iff (M : Type) [Language.bch.Structure M]
    (q : Language.bch.QuasiIdentity) :
    @QuasiIdentity.Holds Language.bch q (ULift.{u} M) (uliftBchStructure.{u} M) ↔ q.Holds M := by
  let _ : Language.bch.Structure (ULift.{u} M) := uliftBchStructure.{u} M
  rw [QuasiIdentity.holds_iff, QuasiIdentity.holds_iff]
  constructor
  · intro h v hv
    have hu := h (fun a ↦ ULift.up (v a)) fun p hp ↦ by
      rw [ulift_realize_eq, ulift_realize_eq, hv p hp]
    rw [ulift_realize_eq, ulift_realize_eq] at hu
    exact congrArg ULift.down hu
  · intro h w hw
    have hw_eq : w = fun a ↦ ULift.up (w a).down := rfl
    have hd := h (fun a ↦ (w a).down) fun p hp ↦ by
      have hp' := hw p hp
      rw [hw_eq, ulift_realize_eq, ulift_realize_eq] at hp'
      exact congrArg ULift.down hp'
    rw [hw_eq, ulift_realize_eq, ulift_realize_eq, hd]

private theorem ulift_quasivariety_models_iff (M : Type) [Language.bch.Structure M]
    (Q : Language.bch.Quasivariety) :
    @Quasivariety.Models Language.bch Q (ULift.{u} M) (uliftBchStructure.{u} M) ↔ Q.Models M :=
  ⟨fun h q hq ↦ (ulift_quasiIdentity_holds_iff.{u} M q).mp (h q hq),
   fun h q hq ↦ (ulift_quasiIdentity_holds_iff.{u} M q).mpr (h q hq)⟩

/-- Universe-lifting transfer for `HasFiniteCountermodel`: a finite countermodel in `Type` lifts
via `ULift.{u}` to a finite countermodel in any universe `Type u`. -/
theorem HasFiniteCountermodel.of_zero {e : Language.bch.FinEquation}
    (h : HasFiniteCountermodel.{0} e) : HasFiniteCountermodel.{u} e := by
  rw [hasFiniteCountermodel_iff] at h ⊢
  rcases h with ⟨M, _, A, hNotSat⟩ | ⟨M, _, S, hCand, hNotBch⟩
  · let _ : BCHAlgebra M := A
    let _ : Language.bch.Structure M := BCHAlgebra.toBchStructure M
    refine Or.inl ⟨ULift.{u} M, Fintype.ofEquiv M Equiv.ulift.symm, uliftBCHAlgebra.{u} M, ?_⟩
    rw [uliftBCHAlgebra_toBchStructure.{u} M, ulift_satisfiesEquation_iff.{u} M]
    exact hNotSat
  · let _ : Language.bch.Structure M := S
    refine Or.inr ⟨ULift.{u} M, Fintype.ofEquiv M Equiv.ulift.symm, uliftBchStructure.{u} M, ?_, ?_⟩
    · exact (ulift_quasivariety_models_iff.{u} M _).mpr hCand
    · exact fun hm ↦ hNotBch ((ulift_quasivariety_models_iff.{u} M _).mp hm)

/-! ### Finite BCH-Algebra Soundness Countermodels -/

/-- Two-element Boolean difference BCH-algebra `{e0, e1}` (`e1 * e0 = e1`, otherwise `e0`). -/
inductive TwoElemBoolBCH : Type
  /-- Zero element `0`. -/ | e0 : TwoElemBoolBCH
  /-- Nonzero element `1`. -/ | e1 : TwoElemBoolBCH
  deriving DecidableEq, Repr

namespace TwoElemBoolBCH

/-- Finite enumeration of `TwoElemBoolBCH`. -/
instance instFintype : Fintype TwoElemBoolBCH where
  elems := {.e0, .e1}
  complete x := by cases x <;> simp

/-- Canonical zero element `.e0` of `TwoElemBoolBCH`. -/
instance instZero : Zero TwoElemBoolBCH := ⟨.e0⟩

/-- Binary operation `x \ y` on `TwoElemBoolBCH`. -/
@[expose]
def mulOp : TwoElemBoolBCH → TwoElemBoolBCH → TwoElemBoolBCH
  | .e1, .e0 => .e1
  | _, _ => .e0

/-- Canonical `BCHAlgebra` structure on `TwoElemBoolBCH`. -/
instance instBCHAlgebra : BCHAlgebra TwoElemBoolBCH where
  bchMul := mulOp
  bchMul_self x := by cases x <;> rfl
  bchMul_antisymm {x y} := by cases x <;> cases y <;> decide
  bchMul_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl

/-- Any term whose leftmost leaf evaluates to `.e0` in `TwoElemBoolBCH` evaluates to `.e0`. -/
theorem eval_eq_e0_of_leftmost {α : Type*} (v : α → TwoElemBoolBCH) (t : BinTerm α)
    (h : (match t.leftmostLeaf with | none => TwoElemBoolBCH.e0 | some a => v a) = .e0) :
    BinTerm.eval .e0 mulOp v t = .e0 := by
  induction t with
  | zero => rfl
  | var a => exact h
  | mul l r ihl _ =>
    have hl : BinTerm.eval .e0 mulOp v l = .e0 := ihl h
    rw [BinTerm.eval_mul, hl]
    cases BinTerm.eval .e0 mulOp v r <;> rfl

end TwoElemBoolBCH

/-- First four-element BCH-algebra soundness countermodel `FourElemBCHA`. -/
inductive FourElemBCHA : Type
  /-- Element `0`. -/ | e0 : FourElemBCHA
  /-- Element `1`. -/ | e1 : FourElemBCHA
  /-- Element `2`. -/ | e2 : FourElemBCHA
  /-- Element `3`. -/ | e3 : FourElemBCHA
  deriving DecidableEq, Repr

namespace FourElemBCHA

/-- Finite enumeration of `FourElemBCHA`. -/
instance instFintype : Fintype FourElemBCHA where
  elems := {.e0, .e1, .e2, .e3}
  complete x := by cases x <;> simp

/-- Canonical zero element `.e0` of `FourElemBCHA`. -/
instance instZero : Zero FourElemBCHA := ⟨.e0⟩

/-- Cayley table `[[0,0,0,0],[1,0,0,1],[2,1,0,2],[3,0,3,0]]` of `FourElemBCHA`. -/
@[expose]
def mulOp : FourElemBCHA → FourElemBCHA → FourElemBCHA
  | .e0, _ => .e0
  | .e1, .e0 => .e1 | .e1, .e1 => .e0 | .e1, .e2 => .e0 | .e1, .e3 => .e1
  | .e2, .e0 => .e2 | .e2, .e1 => .e1 | .e2, .e2 => .e0 | .e2, .e3 => .e2
  | .e3, .e0 => .e3 | .e3, .e1 => .e0 | .e3, .e2 => .e3 | .e3, .e3 => .e0

/-- Canonical `BCHAlgebra` structure on `FourElemBCHA`. -/
instance instBCHAlgebra : BCHAlgebra FourElemBCHA where
  bchMul := mulOp
  bchMul_self x := by cases x <;> rfl
  bchMul_antisymm {x y} := by cases x <;> cases y <;> decide
  bchMul_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl

end FourElemBCHA

/-- Second four-element BCH-algebra soundness countermodel `FourElemBCHB` (with `0 * e2 = e2`). -/
inductive FourElemBCHB : Type
  /-- Element `0`. -/ | e0 : FourElemBCHB
  /-- Element `1`. -/ | e1 : FourElemBCHB
  /-- Element `2`. -/ | e2 : FourElemBCHB
  /-- Element `3`. -/ | e3 : FourElemBCHB
  deriving DecidableEq, Repr

namespace FourElemBCHB

/-- Finite enumeration of `FourElemBCHB`. -/
instance instFintype : Fintype FourElemBCHB where
  elems := {.e0, .e1, .e2, .e3}
  complete x := by cases x <;> simp

/-- Canonical zero element `.e0` of `FourElemBCHB`. -/
instance instZero : Zero FourElemBCHB := ⟨.e0⟩

/-- Cayley table `[[0,0,2,2],[1,0,2,2],[2,2,0,0],[3,2,1,0]]` of `FourElemBCHB`. -/
@[expose]
def mulOp : FourElemBCHB → FourElemBCHB → FourElemBCHB
  | .e0, .e0 => .e0 | .e0, .e1 => .e0 | .e0, .e2 => .e2 | .e0, .e3 => .e2
  | .e1, .e0 => .e1 | .e1, .e1 => .e0 | .e1, .e2 => .e2 | .e1, .e3 => .e2
  | .e2, .e0 => .e2 | .e2, .e1 => .e2 | .e2, .e2 => .e0 | .e2, .e3 => .e0
  | .e3, .e0 => .e3 | .e3, .e1 => .e2 | .e3, .e2 => .e1 | .e3, .e3 => .e0

/-- Canonical `BCHAlgebra` structure on `FourElemBCHB`. -/
instance instBCHAlgebra : BCHAlgebra FourElemBCHB where
  bchMul := mulOp
  bchMul_self x := by cases x <;> rfl
  bchMul_antisymm {x y} := by cases x <;> cases y <;> decide
  bchMul_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl

end FourElemBCHB

/-! ### Finite Non-BCH `(A3)` Completeness Countermodels -/

/-- Build a `Language.bch.Structure` from an explicit zero element `z` and binary operation `op`. -/
@[instance_reducible, expose]
def mkBchStructure {M : Type*} (z : M) (op : M → M → M) : Language.bch.Structure M where
  funMap
    | .mul, args => op (args 0) (args 1)
    | .zero, _ => z
  RelMap r _ := Empty.elim r

/-- Two-element constant-one algebra `ConstOneAlg` (`0 := e0`, `x * y := e1`), satisfying `(A3)`
vacuously while violating `(B1)` (`e0 * e0 = e1 ≠ e0`). -/
inductive ConstOneAlg : Type
  /-- Distinguished constant `0`. -/ | e0 : ConstOneAlg
  /-- Constant product value `1`. -/ | e1 : ConstOneAlg
  deriving DecidableEq, Repr

namespace ConstOneAlg

/-- Finite enumeration of `ConstOneAlg`. -/
instance instFintype : Fintype ConstOneAlg where
  elems := {.e0, .e1}
  complete x := by cases x <;> simp

/-- Constant-`e1` binary operation on `ConstOneAlg`. -/
@[expose]
def mulOp : ConstOneAlg → ConstOneAlg → ConstOneAlg := fun _ _ ↦ .e1

/-- First-order `Language.bch.Structure` on `ConstOneAlg`. -/
instance instStructure : Language.bch.Structure ConstOneAlg :=
  mkBchStructure .e0 mulOp

/-- `ConstOneAlg` satisfies the antisymmetry quasi-identity `(A3)` (`bchB2Quasi`). -/
theorem b2_holds : bchB2Quasi.Holds ConstOneAlg := by
  rw [bchB2Quasi_holds_iff]
  intro _ _ hxy _
  cases hxy

/-- `ConstOneAlg` does not model `bchQuasivariety` (violates `e0 * e0 = e0`). -/
theorem not_models_bch : ¬ bchQuasivariety.Models ConstOneAlg := by
  intro hM
  let A := BCHAlgebra.ofBchQuasivariety ConstOneAlg hM
  have hb1 := @BCHAlgebra.bchMul_self ConstOneAlg A .e0
  have hm := BCHAlgebra.ofBchQuasivariety_bchMul ConstOneAlg hM .e0 .e0
  have hz : @OfNat.ofNat ConstOneAlg 0 (@Zero.toOfNat0 ConstOneAlg A.toZero) = .e0 :=
    BCHAlgebra.ofBchQuasivariety_zero ConstOneAlg hM
  rw [hm, hz] at hb1
  cases hb1

end ConstOneAlg

/-- Every compound-equals-compound equation `(l₁ * r₁) ≈ (l₂ * r₂)` holds identically in
`ConstOneAlg`. -/
theorem constOneAlg_satisfies_mul_mul {α : Type*} (l₁ r₁ l₂ r₂ : BinTerm α) :
    SatisfiesEquation ConstOneAlg (BinTerm.mul l₁ r₁).toTerm (BinTerm.mul l₂ r₂).toTerm := by
  rw [satisfiesEquation_iff]
  intro v
  rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm]
  rfl

/-- Two-element left-projection algebra `LeftProjAlg` (`0 := e0`, `x * y := x`), satisfying `(A3)`
while violating `(B1)` (`e1 * e1 = e1 ≠ e0`). -/
inductive LeftProjAlg : Type
  /-- Zero element `0`. -/ | e0 : LeftProjAlg
  /-- Nonzero element `1`. -/ | e1 : LeftProjAlg
  deriving DecidableEq, Repr

namespace LeftProjAlg

/-- Finite enumeration of `LeftProjAlg`. -/
instance instFintype : Fintype LeftProjAlg where
  elems := {.e0, .e1}
  complete x := by cases x <;> simp

/-- Left-projection operation `x * y = x`. -/
@[expose]
def mulOp : LeftProjAlg → LeftProjAlg → LeftProjAlg := fun x _ ↦ x

/-- First-order `Language.bch.Structure` on `LeftProjAlg`. -/
instance instStructure : Language.bch.Structure LeftProjAlg :=
  mkBchStructure .e0 mulOp

/-- `LeftProjAlg` satisfies the antisymmetry quasi-identity `(A3)` (`bchB2Quasi`). -/
theorem b2_holds : bchB2Quasi.Holds LeftProjAlg := by
  rw [bchB2Quasi_holds_iff]
  intro x y hxy hyx
  change x = .e0 at hxy
  change y = .e0 at hyx
  rw [hxy, hyx]

/-- `LeftProjAlg` does not model `bchQuasivariety` (violates `e1 * e1 = e0`). -/
theorem not_models_bch : ¬ bchQuasivariety.Models LeftProjAlg := by
  intro hM
  let A := BCHAlgebra.ofBchQuasivariety LeftProjAlg hM
  have hb1 := @BCHAlgebra.bchMul_self LeftProjAlg A .e1
  have hm := BCHAlgebra.ofBchQuasivariety_bchMul LeftProjAlg hM .e1 .e1
  have hz : @OfNat.ofNat LeftProjAlg 0 (@Zero.toOfNat0 LeftProjAlg A.toZero) = .e0 :=
    BCHAlgebra.ofBchQuasivariety_zero LeftProjAlg hM
  rw [hm, hz] at hb1
  cases hb1

/-- Evaluation of any `BinTerm` in `LeftProjAlg` equals the value of its `leftmostLeaf`. -/
theorem eval_eq_leftmost {α : Type*} (v : α → LeftProjAlg) (t : BinTerm α) :
    BinTerm.eval .e0 mulOp v t =
      match t.leftmostLeaf with | none => .e0 | some a => v a := by
  induction t with
  | zero => rfl
  | var _ => rfl
  | mul l _ ihl _ => exact ihl

end LeftProjAlg

/-- Any two terms sharing the same `leftmostLeaf` satisfy `t₁ ≈ t₂` in `LeftProjAlg`. -/
theorem leftProjAlg_satisfies_of_leftmostLeaf_eq {α : Type*} {t₁ t₂ : BinTerm α}
    (h : t₁.leftmostLeaf = t₂.leftmostLeaf) :
    SatisfiesEquation LeftProjAlg t₁.toTerm t₂.toTerm := by
  rw [satisfiesEquation_iff]
  intro v
  rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm]
  change BinTerm.eval .e0 LeftProjAlg.mulOp v t₁ = BinTerm.eval .e0 LeftProjAlg.mulOp v t₂
  rw [LeftProjAlg.eval_eq_leftmost, LeftProjAlg.eval_eq_leftmost, h]

/-- If `t.leftmostLeaf ≠ some r`, then `t ≈ var r` fails in the 2-element BCH-algebra
`TwoElemBoolBCH`. -/
theorem twoElemBoolBCH_not_satisfies_var_of_leftmostLeaf_ne {α : Type*}
    {t : BinTerm α} {r : α} (hne : t.leftmostLeaf ≠ some r) :
    ¬ @SatisfiesEquation Language.bch TwoElemBoolBCH
        (BCHAlgebra.toBchStructure TwoElemBoolBCH) α t.toTerm (BinTerm.var r).toTerm := by
  classical
  let _ : Language.bch.Structure TwoElemBoolBCH := BCHAlgebra.toBchStructure TwoElemBoolBCH
  rw [satisfiesEquation_iff]
  intro hall
  let v : α → TwoElemBoolBCH := fun a ↦ if a = r then .e1 else .e0
  have hv := hall v
  rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm] at hv
  change BinTerm.eval .e0 TwoElemBoolBCH.mulOp v t = v r at hv
  have hleft : (match t.leftmostLeaf with | none => TwoElemBoolBCH.e0 | some a => v a) = .e0 := by
    cases hl : t.leftmostLeaf with
    | none => rfl
    | some a =>
      have har : a ≠ r := fun heq ↦ hne (heq ▸ hl)
      simp [v, har]
  rw [TwoElemBoolBCH.eval_eq_e0_of_leftmost v t hleft] at hv
  simp only [v, ↓reduceIte] at hv
  cases hv

/-- Three-element `(A3)`-algebra `ThreeElemM1` (`[[0,0,0],[1,0,2],[2,1,0]]`), satisfying `(B1)` and
`(A3)` while violating `(B3)` at `(e1, e2, e1)`. -/
inductive ThreeElemM1 : Type
  /-- Element `0`. -/ | e0 : ThreeElemM1
  /-- Element `1`. -/ | e1 : ThreeElemM1
  /-- Element `2`. -/ | e2 : ThreeElemM1
  deriving DecidableEq, Repr

namespace ThreeElemM1

/-- Finite enumeration of `ThreeElemM1`. -/
instance instFintype : Fintype ThreeElemM1 where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> simp

/-- Cayley table `[[0,0,0],[1,0,2],[2,1,0]]` of `ThreeElemM1`. -/
@[expose]
def mulOp : ThreeElemM1 → ThreeElemM1 → ThreeElemM1
  | .e0, _ => .e0
  | .e1, .e0 => .e1 | .e1, .e1 => .e0 | .e1, .e2 => .e2
  | .e2, .e0 => .e2 | .e2, .e1 => .e1 | .e2, .e2 => .e0

/-- First-order `Language.bch.Structure` on `ThreeElemM1`. -/
instance instStructure : Language.bch.Structure ThreeElemM1 :=
  mkBchStructure .e0 mulOp

/-- `ThreeElemM1` satisfies the antisymmetry quasi-identity `(A3)` (`bchB2Quasi`). -/
theorem b2_holds : bchB2Quasi.Holds ThreeElemM1 := by
  rw [bchB2Quasi_holds_iff]
  intro x y
  change mulOp x y = .e0 → mulOp y x = .e0 → x = y
  cases x <;> cases y <;> decide

/-- `ThreeElemM1` does not model `bchQuasivariety` (violates right commutativity `(B3)`). -/
theorem not_models_bch : ¬ bchQuasivariety.Models ThreeElemM1 := by
  intro hM
  let A := BCHAlgebra.ofBchQuasivariety ThreeElemM1 hM
  have hb3 := @BCHAlgebra.bchMul_left_comm ThreeElemM1 A .e1 .e2 .e1
  simp only [BCHAlgebra.ofBchQuasivariety_bchMul] at hb3
  cases hb3

end ThreeElemM1

/-- Three-element strict-order `(A3)`-algebra `ThreeElemM2` (`[[0,0,0],[1,0,0],[1,1,0]]`),
satisfying `(B1)` and `(A3)` while violating `(B3)` at `(e2, e0, e1)`. -/
inductive ThreeElemM2 : Type
  /-- Element `0`. -/ | e0 : ThreeElemM2
  /-- Element `1`. -/ | e1 : ThreeElemM2
  /-- Element `2`. -/ | e2 : ThreeElemM2
  deriving DecidableEq, Repr

namespace ThreeElemM2

/-- Finite enumeration of `ThreeElemM2`. -/
instance instFintype : Fintype ThreeElemM2 where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> simp

/-- Cayley table `[[0,0,0],[1,0,0],[1,1,0]]` of `ThreeElemM2`. -/
@[expose]
def mulOp : ThreeElemM2 → ThreeElemM2 → ThreeElemM2
  | .e0, _ => .e0
  | .e1, .e0 => .e1 | .e1, _ => .e0
  | .e2, .e0 => .e1 | .e2, .e1 => .e1 | .e2, .e2 => .e0

/-- First-order `Language.bch.Structure` on `ThreeElemM2`. -/
instance instStructure : Language.bch.Structure ThreeElemM2 :=
  mkBchStructure .e0 mulOp

/-- `ThreeElemM2` satisfies the antisymmetry quasi-identity `(A3)` (`bchB2Quasi`). -/
theorem b2_holds : bchB2Quasi.Holds ThreeElemM2 := by
  rw [bchB2Quasi_holds_iff]
  intro x y
  change mulOp x y = .e0 → mulOp y x = .e0 → x = y
  cases x <;> cases y <;> decide

/-- `ThreeElemM2` does not model `bchQuasivariety` (violates right commutativity `(B3)`). -/
theorem not_models_bch : ¬ bchQuasivariety.Models ThreeElemM2 := by
  intro hM
  let A := BCHAlgebra.ofBchQuasivariety ThreeElemM2 hM
  have hb3 := @BCHAlgebra.bchMul_left_comm ThreeElemM2 A .e2 .e0 .e1
  simp only [BCHAlgebra.ofBchQuasivariety_bchMul] at hb3
  cases hb3

end ThreeElemM2

/-- Three-element `(A3)`-algebra `ThreeElemM5` (`[[0,0,0],[1,0,1],[1,0,1]]`), satisfying `(A3)`
while violating `(B1)` at `e2 * e2 = e1 ≠ e0`. -/
inductive ThreeElemM5 : Type
  /-- Element `0`. -/ | e0 : ThreeElemM5
  /-- Element `1`. -/ | e1 : ThreeElemM5
  /-- Element `2`. -/ | e2 : ThreeElemM5
  deriving DecidableEq, Repr

namespace ThreeElemM5

/-- Finite enumeration of `ThreeElemM5`. -/
instance instFintype : Fintype ThreeElemM5 where
  elems := {.e0, .e1, .e2}
  complete x := by cases x <;> simp

/-- Cayley table `[[0,0,0],[1,0,1],[1,0,1]]` of `ThreeElemM5`. -/
@[expose]
def mulOp : ThreeElemM5 → ThreeElemM5 → ThreeElemM5
  | .e0, _ => .e0
  | _, .e1 => .e0
  | _, _ => .e1

/-- First-order `Language.bch.Structure` on `ThreeElemM5`. -/
instance instStructure : Language.bch.Structure ThreeElemM5 :=
  mkBchStructure .e0 mulOp

/-- `ThreeElemM5` satisfies the antisymmetry quasi-identity `(A3)` (`bchB2Quasi`). -/
theorem b2_holds : bchB2Quasi.Holds ThreeElemM5 := by
  rw [bchB2Quasi_holds_iff]
  intro x y
  change mulOp x y = .e0 → mulOp y x = .e0 → x = y
  cases x <;> cases y <;> decide

/-- `ThreeElemM5` does not model `bchQuasivariety` (violates `e2 * e2 = e0`). -/
theorem not_models_bch : ¬ bchQuasivariety.Models ThreeElemM5 := by
  intro hM
  let A := BCHAlgebra.ofBchQuasivariety ThreeElemM5 hM
  have hb1 := @BCHAlgebra.bchMul_self ThreeElemM5 A .e2
  have hm := BCHAlgebra.ofBchQuasivariety_bchMul ThreeElemM5 hM .e2 .e2
  have hz : @OfNat.ofNat ThreeElemM5 0 (@Zero.toOfNat0 ThreeElemM5 A.toZero) = .e0 :=
    BCHAlgebra.ofBchQuasivariety_zero ThreeElemM5 hM
  rw [hm, hz] at hb1
  cases hb1

end ThreeElemM5

/-! ### Boolean Model-Checking Certificate over `{M1, M5, M2, BoolBCH, BCH4A, BCH4B}` -/

/-- Fast 3-variable lookup `Fin 3 → M` without `Matrix.vecCons` overhead. -/
@[expose]
def fin3Val {M : Type*} (x y z : M) (i : Fin 3) : M :=
  match i.1 with
  | 0 => x
  | 1 => y
  | _ => z

private theorem eq_fin3Val {M : Type*} (v : Fin 3 → M) :
    v = fin3Val (v 0) (v 1) (v 2) := by
  funext i
  fin_cases i <;> rfl

/-- Check whether `t` evaluates to `z` across all `3`-tuples from `elems`. -/
@[expose]
def allTriplesZero {M : Type*} [DecidableEq M] (elems : List M) (z : M)
    (op : M → M → M) (t : BinTerm (Fin 3)) : Bool :=
  elems.all fun x ↦ elems.all fun y ↦ elems.all fun w ↦
    BinTerm.eval z op (fin3Val x y w) t == z

/-- Check whether `t` evaluates to a non-`z` element on some `3`-tuple from `elems`. -/
@[expose]
def anyTripleNonzero {M : Type*} [DecidableEq M] (elems : List M) (z : M)
    (op : M → M → M) (t : BinTerm (Fin 3)) : Bool :=
  elems.any fun x ↦ elems.any fun y ↦ elems.any fun w ↦
    BinTerm.eval z op (fin3Val x y w) t != z

/-- Boolean certificate checking whether `t ≈ 0` either holds in one of the non-BCH `(A3)` models
`{ThreeElemM1, ThreeElemM5, ThreeElemM2}` (completeness failure) or fails in one of the finite
BCH-algebras `{TwoElemBoolBCH, FourElemBCHA, FourElemBCHB}` (soundness failure). -/
@[expose]
def killedBySixModels (t : BinTerm (Fin 3)) : Bool :=
  allTriplesZero [.e0, .e1, .e2] .e0 ThreeElemM1.mulOp t ||
  allTriplesZero [.e0, .e1, .e2] .e0 ThreeElemM5.mulOp t ||
  allTriplesZero [.e0, .e1, .e2] .e0 ThreeElemM2.mulOp t ||
  anyTripleNonzero [.e0, .e1] .e0 TwoElemBoolBCH.mulOp t ||
  anyTripleNonzero [.e0, .e1, .e2, .e3] .e0 FourElemBCHA.mulOp t ||
  anyTripleNonzero [.e0, .e1, .e2, .e3] .e0 FourElemBCHB.mulOp t

private theorem satisfies_zero_of_allTriplesZero {M : Type*} [DecidableEq M]
    {elems : List M} (hmem : ∀ x : M, x ∈ elems) (z : M) (op : M → M → M)
    {t : BinTerm (Fin 3)} (hall : allTriplesZero elems z op t = true) :
    @SatisfiesEquation Language.bch M (mkBchStructure z op) (Fin 3) t.toTerm bchTermZero := by
  let _ : Language.bch.Structure M := mkBchStructure z op
  rw [satisfiesEquation_iff]
  intro v
  rw [BinTerm.realize_toTerm, realize_bchTermZero, eq_fin3Val v]
  simp only [allTriplesZero, List.all_eq_true, beq_iff_eq] at hall
  exact hall (v 0) (hmem _) (v 1) (hmem _) (v 2) (hmem _)

private theorem not_satisfies_zero_of_anyTripleNonzero {M : Type*} [DecidableEq M] [BCHAlgebra M]
    {elems : List M} {t : BinTerm (Fin 3)}
    (hany : anyTripleNonzero elems (0 : M) BCHAlgebra.bchMul t = true) :
    ¬ @SatisfiesEquation Language.bch M (BCHAlgebra.toBchStructure M)
        (Fin 3) t.toTerm bchTermZero := by
  let _ : Language.bch.Structure M := BCHAlgebra.toBchStructure M
  rw [satisfiesEquation_iff]
  intro hall
  simp only [anyTripleNonzero, List.any_eq_true, bne_iff_ne] at hany
  rcases hany with ⟨x, _, y, _, w, _, hne⟩
  have hv := hall (fin3Val x y w)
  rw [BinTerm.realize_toTerm, realize_bchTermZero] at hv
  exact hne hv

/-- Soundness of `killedBySixModels`: if `killedBySixModels t = true`, then any equation `e`
semantically equivalent across all `Language.bch.Structure`s to `t.toTerm ≈ 0` admits a concrete
finite countermodel (`HasFiniteCountermodel.{u} e`). -/
theorem hasFiniteCountermodel_zero_of_killedBySixModels {e : Language.bch.FinEquation}
    {t : BinTerm (Fin 3)}
    (heq : ∀ (M : Type) [Language.bch.Structure M],
      SatisfiesEquation M e.2.1 e.2.2 ↔ SatisfiesEquation M t.toTerm bchTermZero)
    (hk : killedBySixModels t = true) :
    HasFiniteCountermodel.{u} e := by
  refine HasFiniteCountermodel.of_zero.{u} ?_
  rw [hasFiniteCountermodel_iff]
  simp only [killedBySixModels, Bool.or_eq_true] at hk
  rcases hk with ((((h1 | h5) | h2) | hb) | ha) | hbb
  · refine Or.inr ⟨ThreeElemM1, inferInstance, ThreeElemM1.instStructure, ?_,
      ThreeElemM1.not_models_bch⟩
    rw [candidateHybridQuasivariety_models_iff]
    refine ⟨(heq ThreeElemM1).mpr ?_, ThreeElemM1.b2_holds⟩
    refine satisfies_zero_of_allTriplesZero (fun x ↦ ?_) .e0 ThreeElemM1.mulOp h1
    cases x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · refine Or.inr ⟨ThreeElemM5, inferInstance, ThreeElemM5.instStructure, ?_,
      ThreeElemM5.not_models_bch⟩
    rw [candidateHybridQuasivariety_models_iff]
    refine ⟨(heq ThreeElemM5).mpr ?_, ThreeElemM5.b2_holds⟩
    refine satisfies_zero_of_allTriplesZero (fun x ↦ ?_) .e0 ThreeElemM5.mulOp h5
    cases x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · refine Or.inr ⟨ThreeElemM2, inferInstance, ThreeElemM2.instStructure, ?_,
      ThreeElemM2.not_models_bch⟩
    rw [candidateHybridQuasivariety_models_iff]
    refine ⟨(heq ThreeElemM2).mpr ?_, ThreeElemM2.b2_holds⟩
    refine satisfies_zero_of_allTriplesZero (fun x ↦ ?_) .e0 ThreeElemM2.mulOp h2
    cases x
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · refine Or.inl ⟨TwoElemBoolBCH, inferInstance, TwoElemBoolBCH.instBCHAlgebra, ?_⟩
    let _ : Language.bch.Structure TwoElemBoolBCH := BCHAlgebra.toBchStructure TwoElemBoolBCH
    rw [heq TwoElemBoolBCH]
    exact not_satisfies_zero_of_anyTripleNonzero hb
  · refine Or.inl ⟨FourElemBCHA, inferInstance, FourElemBCHA.instBCHAlgebra, ?_⟩
    let _ : Language.bch.Structure FourElemBCHA := BCHAlgebra.toBchStructure FourElemBCHA
    rw [heq FourElemBCHA]
    exact not_satisfies_zero_of_anyTripleNonzero ha
  · refine Or.inl ⟨FourElemBCHB, inferInstance, FourElemBCHB.instBCHAlgebra, ?_⟩
    let _ : Language.bch.Structure FourElemBCHB := BCHAlgebra.toBchStructure FourElemBCHB
    rw [heq FourElemBCHB]
    exact not_satisfies_zero_of_anyTripleNonzero hbb

end Papers.arxiv_2603_29137

end
