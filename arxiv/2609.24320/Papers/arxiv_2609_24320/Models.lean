module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.Types
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Sixteen Three-Dimensional Non-Lie Left Leibniz Algebras

This module instantiates all sixteen isomorphism types `L1` through `L16(β, γ)` from Table 1 of
`arXiv:2609.24320` as genuine `LeftLeibnizAlgebra F` instances over
an arbitrary field `F`, proves that each model is non-Lie, establishes the parameter equivalence
isomorphisms of Table 1, and proves the basis-change isomorphisms of Remark 2.3.

## Main declarations

- `L1`, `L2`, `L3`, `L4`, `L5`, `L6`, `L7`, `L8`, `L9`, `L10`, `L11`, `L12`, `L13`, `L14`,
  `L15`, `L16`: the sixteen canonical three-dimensional non-Lie left Leibniz algebras over `F`.
- `equivL3Inv`, `equivL5Sq`, `equivL8Param`, `equivL14Inv`, `equivL16Scale`: parameter
  equivalence isomorphisms from Table 1.
- `L2Alt`, `equivL2Alt`, `L13Alt`, `equivL13Alt`, `L14Alt`, `equivL14Alt`, `L15Alt`,
  `equivL15Alt`: alternative presentations and basis-change isomorphisms from Remark 2.3.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, :
  `L1`–`L16` and parameter equivalences `equivL3Inv`, `equivL5Sq`, `equivL8Param`,
  `equivL14Inv`, `equivL16Scale`.
- `automorphism_groups_3d_leibniz.tex`, :
  `L2Alt`, `equivL2Alt`, `L13Alt`, `equivL13Alt`, `L14Alt`, `equivL14Alt`, `L15Alt`,
  `equivL15Alt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_24320

universe u

section SixteenTypes

/-! ### Structure constants, left Leibniz instances, and non-Lie witnesses -/

private theorem hjac_of_reduced {R : Type u} [CommRing R]
    {c : Fin 3 → Fin 3 → Fin 3 → R}
    (hc2 : ∀ a b : Fin 3, c 2 a b = 0)
    (hc0 : ∀ a b : Fin 3, c a b 0 = 0)
    (hred : ∀ i j k m : Fin 3, i ≠ 2 → m ≠ 0 →
      c j k 1 * c i 1 m + c j k 2 * c i 2 m =
        c i j 1 * c 1 k m + (c i k 1 * c j 1 m + c i k 2 * c j 2 m)) :
    ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m := by
  intro i j k m
  simp only [Fin.sum_univ_three, Fin.isValue, hc0, hc2, zero_mul, mul_zero, zero_add, add_zero]
  by_cases hi : i = 2
  · subst hi; simp [hc2]
  · by_cases hm : m = 0
    · subst hm; simp [hc0]
    · exact hred i j k m hi hm

/-- Structure constants for `L₁`: `[a₁, a₁] = a₃`. -/
def cL1 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | _, _, _ => 0

theorem cL1_apply {F : Type u} [Zero F] [One F] (i j k : Fin 3) :
    cL1 F i j k = if i = 0 ∧ j = 0 ∧ k = 2 then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL1 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL1 F j k p * cL1 F i p m =
      ∑ p : Fin 3, cL1 F i j p * cL1 F p k m + ∑ p : Fin 3, cL1 F i k p * cL1 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL1] <;> ring) i j k m

/-- Canonical model `L₁` (`[a₁, a₁] = a₃`). -/
abbrev L1 (F : Type u) [Field F] := Leibniz3 F (cL1 F)

instance instRingL1 {F : Type u} [Field F] : LeftLeibnizRing (L1 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL1 F)

instance instAlgL1 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L1 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL1 F)

theorem nonLie_L1 {F : Type u} [Field F] : ∃ x : L1 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL1])

/-- Structure constants for `L₂`: `[a₁, a₁] = [a₁, a₂] = a₃`. -/
def cL2 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 2 => 1
  | _, _, _ => 0

theorem cL2_apply {F : Type u} [Zero F] [One F] (i j k : Fin 3) :
    cL2 F i j k = if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 2) then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL2 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL2 F j k p * cL2 F i p m =
      ∑ p : Fin 3, cL2 F i j p * cL2 F p k m + ∑ p : Fin 3, cL2 F i k p * cL2 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL2] <;> ring) i j k m

/-- Canonical model `L₂` (`[a₁, a₁] = [a₁, a₂] = a₃`). -/
abbrev L2 (F : Type u) [Field F] := Leibniz3 F (cL2 F)

instance instRingL2 {F : Type u} [Field F] : LeftLeibnizRing (L2 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL2 F)

instance instAlgL2 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L2 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL2 F)

theorem nonLie_L2 {F : Type u} [Field F] : ∃ x : L2 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL2])

/-- Structure constants for `L₃(α)`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = α a₃`. -/
def cL3 {F : Type u} [Field F] (α : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 1, 0, 2 => 1
  | 0, 1, 2 => α
  | _, _, _ => 0

theorem cL3_apply {F : Type u} [Field F] (α : F) (i j k : Fin 3) :
    cL3 α i j k = if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then α else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL3 {F : Type u} [Field F] (α : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL3 α j k p * cL3 α i p m =
      ∑ p : Fin 3, cL3 α i j p * cL3 α p k m + ∑ p : Fin 3, cL3 α i k p * cL3 α j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL3] <;> ring) i j k m

/-- Canonical model `L₃(α)` (`α ≠ 0, -1`). -/
abbrev L3 (F : Type u) [Field F] (α : F) := Leibniz3 F (cL3 α)

instance instRingL3 {F : Type u} [Field F] (α : F) : LeftLeibnizRing (L3 F α) :=
  Leibniz3.mkLeftLeibnizRing (hjacL3 α)

instance instAlgL3 {F : Type u} [Field F] (α : F) : LeftLeibnizAlgebra F (L3 F α) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL3 α)

theorem nonLie_L3 {F : Type u} [Field F] (α : F) : ∃ x : L3 F α, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL3])

/-- Structure constants for `L₄`: `[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = -a₃`. -/
def cL4 (F : Type u) [Ring F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 1, 0, 2 => 1
  | 0, 1, 2 => -1
  | _, _, _ => 0

theorem cL4_apply {F : Type u} [Ring F] (i j k : Fin 3) :
    cL4 F i j k = if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 1 ∧ j = 0 ∧ k = 2) then 1
      else if i = 0 ∧ j = 1 ∧ k = 2 then -1 else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL4 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL4 F j k p * cL4 F i p m =
      ∑ p : Fin 3, cL4 F i j p * cL4 F p k m + ∑ p : Fin 3, cL4 F i k p * cL4 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL4] <;> ring) i j k m

/-- Canonical model `L₄` (`[a₁, a₁] = [a₂, a₁] = a₃`, `[a₁, a₂] = -a₃`). -/
abbrev L4 (F : Type u) [Field F] := Leibniz3 F (cL4 F)

instance instRingL4 {F : Type u} [Field F] : LeftLeibnizRing (L4 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL4 F)

instance instAlgL4 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L4 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL4 F)

theorem nonLie_L4 {F : Type u} [Field F] : ∃ x : L4 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL4])

/-- Structure constants for `L₅(β)`: `[a₁, a₁] = a₃`, `[a₂, a₂] = β a₃`. -/
def cL5 {F : Type u} [Field F] (β : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 1, 1, 2 => β
  | _, _, _ => 0

theorem cL5_apply {F : Type u} [Field F] (β : F) (i j k : Fin 3) :
    cL5 β i j k = if i = 0 ∧ j = 0 ∧ k = 2 then 1
      else if i = 1 ∧ j = 1 ∧ k = 2 then β else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL5 {F : Type u} [Field F] (β : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL5 β j k p * cL5 β i p m =
      ∑ p : Fin 3, cL5 β i j p * cL5 β p k m + ∑ p : Fin 3, cL5 β i k p * cL5 β j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL5] <;> ring) i j k m

/-- Canonical model `L₅(β)` (`X² + β` has no root in `F`). -/
abbrev L5 (F : Type u) [Field F] (β : F) := Leibniz3 F (cL5 β)

instance instRingL5 {F : Type u} [Field F] (β : F) : LeftLeibnizRing (L5 F β) :=
  Leibniz3.mkLeftLeibnizRing (hjacL5 β)

instance instAlgL5 {F : Type u} [Field F] (β : F) : LeftLeibnizAlgebra F (L5 F β) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL5 β)

theorem nonLie_L5 {F : Type u} [Field F] (β : F) : ∃ x : L5 F β, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL5])

/-- Structure constants for `L₆(δ)`: `[a₁, a₁] = [a₁, a₂] = a₃`, `[a₂, a₂] = δ a₃`. -/
def cL6 {F : Type u} [Field F] (δ : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 2 => 1
  | 1, 1, 2 => δ
  | _, _, _ => 0

theorem cL6_apply {F : Type u} [Field F] (δ : F) (i j k : Fin 3) :
    cL6 δ i j k = if (i = 0 ∧ j = 0 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 2) then 1
      else if i = 1 ∧ j = 1 ∧ k = 2 then δ else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl

theorem hjacL6 {F : Type u} [Field F] (δ : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL6 δ j k p * cL6 δ i p m =
      ∑ p : Fin 3, cL6 δ i j p * cL6 δ p k m + ∑ p : Fin 3, cL6 δ i k p * cL6 δ j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL6] <;> ring) i j k m

/-- Canonical model `L₆(δ)` (`X² + X + δ` has no root in `F`). -/
abbrev L6 (F : Type u) [Field F] (δ : F) := Leibniz3 F (cL6 δ)

instance instRingL6 {F : Type u} [Field F] (δ : F) : LeftLeibnizRing (L6 F δ) :=
  Leibniz3.mkLeftLeibnizRing (hjacL6 δ)

instance instAlgL6 {F : Type u} [Field F] (δ : F) : LeftLeibnizAlgebra F (L6 F δ) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL6 δ)

theorem nonLie_L6 {F : Type u} [Field F] (δ : F) : ∃ x : L6 F δ, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL6])

/-- Structure constants for `L₇`: `[a₁, a₁] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`. -/
def cL7 (F : Type u) [Ring F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => -1
  | _, _, _ => 0

theorem hjacL7 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL7 F j k p * cL7 F i p m =
      ∑ p : Fin 3, cL7 F i j p * cL7 F p k m + ∑ p : Fin 3, cL7 F i k p * cL7 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL7] <;> ring) i j k m

/-- Canonical model `L₇`. -/
abbrev L7 (F : Type u) [Field F] := Leibniz3 F (cL7 F)

instance instRingL7 {F : Type u} [Field F] : LeftLeibnizRing (L7 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL7 F)

instance instAlgL7 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L7 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL7 F)

theorem nonLie_L7 {F : Type u} [Field F] : ∃ x : L7 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL7])

/-- Structure constants for `L₈(λ)`: `[a₁, a₁] = λ a₃`, `[a₁, a₂] = [a₂, a₁] = a₂`,
`[a₂, a₂] = a₃` (used in `char F = 2`). -/
def cL8 {F : Type u} [Field F] (lam : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => lam
  | 0, 1, 1 => 1
  | 1, 0, 1 => 1
  | 1, 1, 2 => 1
  | _, _, _ => 0

theorem hjacL8 {F : Type u} [Field F] [CharP F 2] (lam : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL8 lam j k p * cL8 lam i p m =
      ∑ p : Fin 3, cL8 lam i j p * cL8 lam p k m + ∑ p : Fin 3, cL8 lam i k p * cL8 lam j p m := by
  have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
  refine hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ ?_) i j k m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL8,
      mul_zero, mul_one, add_zero, zero_add, one_add_one_eq_two, h2]

/-- Canonical model `L₈(λ)` (`char F = 2`). -/
abbrev L8 (F : Type u) [Field F] (lam : F) := Leibniz3 F (cL8 lam)

instance instRingL8 {F : Type u} [Field F] [CharP F 2] (lam : F) : LeftLeibnizRing (L8 F lam) :=
  Leibniz3.mkLeftLeibnizRing (hjacL8 lam)

instance instAlgL8 {F : Type u} [Field F] [CharP F 2] (lam : F) :
    LeftLeibnizAlgebra F (L8 F lam) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL8 lam)

theorem nonLie_L8 {F : Type u} [Field F] (lam : F) : ∃ x : L8 F lam, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 1) (k := 2) (by simp [cL8])

/-- Structure constants for `L₉`: `[a₁, a₁] = [a₁, a₃] = a₃`. -/
def cL9 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 2, 2 => 1
  | _, _, _ => 0

theorem hjacL9 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL9 F j k p * cL9 F i p m =
      ∑ p : Fin 3, cL9 F i j p * cL9 F p k m + ∑ p : Fin 3, cL9 F i k p * cL9 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL9] <;> ring) i j k m

/-- Canonical model `L₉` (`[a₁, a₁] = [a₁, a₃] = a₃`). -/
abbrev L9 (F : Type u) [Field F] := Leibniz3 F (cL9 F)

instance instRingL9 {F : Type u} [Field F] : LeftLeibnizRing (L9 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL9 F)

instance instAlgL9 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L9 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL9 F)

theorem nonLie_L9 {F : Type u} [Field F] : ∃ x : L9 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL9])

/-- Structure constants for `L₁₀(r)`: `[a₁, a₁] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`,
`[a₁, a₃] = r a₃`. -/
def cL10 {F : Type u} [Field F] (r : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => -1
  | 0, 2, 2 => r
  | _, _, _ => 0

theorem hjacL10 {F : Type u} [Field F] (r : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL10 r j k p * cL10 r i p m =
      ∑ p : Fin 3, cL10 r i j p * cL10 r p k m + ∑ p : Fin 3, cL10 r i k p * cL10 r j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL10] <;> ring) i j k m

/-- Canonical model `L₁₀(r)` (`r ∈ Fˣ`). -/
abbrev L10 (F : Type u) [Field F] (r : F) := Leibniz3 F (cL10 r)

instance instRingL10 {F : Type u} [Field F] (r : F) : LeftLeibnizRing (L10 F r) :=
  Leibniz3.mkLeftLeibnizRing (hjacL10 r)

instance instAlgL10 {F : Type u} [Field F] (r : F) : LeftLeibnizAlgebra F (L10 F r) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL10 r)

theorem nonLie_L10 {F : Type u} [Field F] (r : F) : ∃ x : L10 F r, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 2) (by simp [cL10])

/-- Structure constants for `L₁₁`: `[a₂, a₂] = a₃`, `[a₁, a₂] = a₂`, `[a₂, a₁] = -a₂`,
`[a₁, a₃] = 2 a₃`. -/
def cL11 (F : Type u) [Ring F] : Fin 3 → Fin 3 → Fin 3 → F
  | 1, 1, 2 => 1
  | 0, 1, 1 => 1
  | 1, 0, 1 => -1
  | 0, 2, 2 => 2
  | _, _, _ => 0

theorem hjacL11 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL11 F j k p * cL11 F i p m =
      ∑ p : Fin 3, cL11 F i j p * cL11 F p k m + ∑ p : Fin 3, cL11 F i k p * cL11 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL11] <;> ring) i j k m

/-- Canonical model `L₁₁` (`char F ≠ 2`). -/
abbrev L11 (F : Type u) [Field F] := Leibniz3 F (cL11 F)

instance instRingL11 {F : Type u} [Field F] : LeftLeibnizRing (L11 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL11 F)

instance instAlgL11 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L11 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL11 F)

theorem nonLie_L11 {F : Type u} [Field F] : ∃ x : L11 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 1) (k := 2) (by simp [cL11])

/-- Structure constants for `L₁₂`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₃`. -/
def cL12 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1
  | _, _, _ => 0

theorem hjacL12 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL12 F j k p * cL12 F i p m =
      ∑ p : Fin 3, cL12 F i j p * cL12 F p k m + ∑ p : Fin 3, cL12 F i k p * cL12 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL12] <;> ring) i j k m

/-- Canonical model `L₁₂`. -/
abbrev L12 (F : Type u) [Field F] := Leibniz3 F (cL12 F)

instance instRingL12 {F : Type u} [Field F] : LeftLeibnizRing (L12 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL12 F)

instance instAlgL12 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L12 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL12 F)

theorem nonLie_L12 {F : Type u} [Field F] : ∃ x : L12 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 1) (by simp [cL12])

/-- Structure constants for `L₁₃`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₂ + a₃`. -/
def cL13 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 1 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => 1
  | _, _, _ => 0

theorem hjacL13 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL13 F j k p * cL13 F i p m =
      ∑ p : Fin 3, cL13 F i j p * cL13 F p k m + ∑ p : Fin 3, cL13 F i k p * cL13 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL13] <;> ring) i j k m

/-- Canonical model `L₁₃`. -/
abbrev L13 (F : Type u) [Field F] := Leibniz3 F (cL13 F)

instance instRingL13 {F : Type u} [Field F] : LeftLeibnizRing (L13 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL13 F)

instance instAlgL13 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L13 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL13 F)

theorem nonLie_L13 {F : Type u} [Field F] : ∃ x : L13 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 1) (by simp [cL13])

/-- Structure constants for `L₁₄(ρ)`: `[a₁, a₁] = [a₁, a₂] = a₂`, `[a₁, a₃] = ρ a₃`. -/
def cL14 {F : Type u} [Field F] (ρ : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 1 => 1
  | 0, 1, 1 => 1
  | 0, 2, 2 => ρ
  | _, _, _ => 0

theorem hjacL14 {F : Type u} [Field F] (ρ : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL14 ρ j k p * cL14 ρ i p m =
      ∑ p : Fin 3, cL14 ρ i j p * cL14 ρ p k m + ∑ p : Fin 3, cL14 ρ i k p * cL14 ρ j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL14] <;> ring) i j k m

/-- Canonical model `L₁₄(ρ)` (`ρ ∈ Fˣ`). -/
abbrev L14 (F : Type u) [Field F] (ρ : F) := Leibniz3 F (cL14 ρ)

instance instRingL14 {F : Type u} [Field F] (ρ : F) : LeftLeibnizRing (L14 F ρ) :=
  Leibniz3.mkLeftLeibnizRing (hjacL14 ρ)

instance instAlgL14 {F : Type u} [Field F] (ρ : F) : LeftLeibnizAlgebra F (L14 F ρ) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL14 ρ)

theorem nonLie_L14 {F : Type u} [Field F] (ρ : F) : ∃ x : L14 F ρ, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 1) (by simp [cL14])

/-- Structure constants for `L₁₅`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₂ + a₃`, `[a₁, a₃] = a₃`. -/
def cL15 (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 1 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => 1
  | 0, 2, 2 => 1
  | _, _, _ => 0

theorem hjacL15 (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL15 F j k p * cL15 F i p m =
      ∑ p : Fin 3, cL15 F i j p * cL15 F p k m + ∑ p : Fin 3, cL15 F i k p * cL15 F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL15] <;> ring) i j k m

/-- Canonical model `L₁₅`. -/
abbrev L15 (F : Type u) [Field F] := Leibniz3 F (cL15 F)

instance instRingL15 {F : Type u} [Field F] : LeftLeibnizRing (L15 F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL15 F)

instance instAlgL15 {F : Type u} [Field F] : LeftLeibnizAlgebra F (L15 F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL15 F)

theorem nonLie_L15 {F : Type u} [Field F] : ∃ x : L15 F, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 1) (by simp [cL15])

/-- Structure constants for `L₁₆(β, γ)`: `[a₁, a₁] = a₂`, `[a₁, a₂] = a₃`,
`[a₁, a₃] = β a₂ + γ a₃`. -/
def cL16 {F : Type u} [Field F] (β γ : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 1 => 1
  | 0, 1, 2 => 1
  | 0, 2, 1 => β
  | 0, 2, 2 => γ
  | _, _, _ => 0

theorem hjacL16 {F : Type u} [Field F] (β γ : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL16 β γ j k p * cL16 β γ i p m =
      ∑ p : Fin 3, cL16 β γ i j p * cL16 β γ p k m +
        ∑ p : Fin 3, cL16 β γ i k p * cL16 β γ j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL16] <;> ring) i j k m

/-- Canonical model `L₁₆(β, γ)` (`X² - γ X - β` irreducible over `F`). -/
abbrev L16 (F : Type u) [Field F] (β γ : F) := Leibniz3 F (cL16 β γ)

instance instRingL16 {F : Type u} [Field F] (β γ : F) : LeftLeibnizRing (L16 F β γ) :=
  Leibniz3.mkLeftLeibnizRing (hjacL16 β γ)

instance instAlgL16 {F : Type u} [Field F] (β γ : F) : LeftLeibnizAlgebra F (L16 F β γ) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL16 β γ)

theorem nonLie_L16 {F : Type u} [Field F] (β γ : F) : ∃ x : L16 F β γ, ⁅x, x⁆ ≠ 0 :=
  Leibniz3.nonLie_of_diag_ne_zero (i := 0) (k := 1) (by simp [cL16])

end SixteenTypes

/-! ### Table 1 parameter equivalences and Remark 2.3 basis-change isomorphisms -/

section ParameterEquivalences

variable {F : Type u} [Field F]

/-- Table 1 parameter equivalence `L₃(α) ≃ L₃(α⁻¹)` for `α ≠ 0`. -/
noncomputable def equivL3Inv {α : F} (hα : α ≠ 0) :
    LeibnizEquiv F (L3 F α) (L3 F α⁻¹) :=
  Leibniz3.equivOfMatrix (hjacL3 α) (hjacL3 α⁻¹)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => -α
      | 0, 1 => -α * (1 + α)
      | 1, 1 => α ^ 2
      | 2, 2 => α ^ 2
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (-α) * α ^ 2 * α ^ 2 ≠ 0 := by simp [hα]
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL3, zero_mul, mul_zero, add_zero, zero_add, mul_one] <;>
        field_simp <;> ring)

/-- Table 1 parameter equivalence `L₅(β) ≃ L₅(c² * β)` for `c ≠ 0`. -/
noncomputable def equivL5Sq (β : F) {c : F} (hc : c ≠ 0) :
    LeibnizEquiv F (L5 F β) (L5 F (c ^ 2 * β)) :=
  Leibniz3.equivOfMatrix (hjacL5 β) (hjacL5 (c ^ 2 * β))
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 1 => c⁻¹
      | 2, 2 => 1
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (1 : F) * c⁻¹ * 1 ≠ 0 := by simp [hc]
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL5, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one];
        field_simp)

/-- Table 1 parameter equivalence `L₈(λ) ≃ L₈((λ + t²) / s²)` in characteristic `2` for `s ≠ 0`. -/
noncomputable def equivL8Param [CharP F 2] (lam t : F) {s : F} (hs : s ≠ 0) :
    LeibnizEquiv F (L8 F lam) (L8 F ((lam + t ^ 2) / s ^ 2)) :=
  (Leibniz3.equivOfMatrix (hjacL8 ((lam + t ^ 2) / s ^ 2)) (hjacL8 lam)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => t
      | 1, 1 => s
      | 2, 1 => s * t
      | 2, 2 => s ^ 2
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (1 : F) * s * s ^ 2 ≠ 0 := by simp [hs]
      convert h using 1
      ring)
    (fun i j ↦ by
      have h2 : (2 : F) = 0 := CharP.cast_eq_zero F 2
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL8, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] <;>
        field_simp;
        linear_combination (norm := ring) t * h2)).symm

/-- Table 1 parameter equivalence `L₁₄(ρ) ≃ L₁₄(ρ⁻¹)` for `ρ ≠ 0`. -/
noncomputable def equivL14Inv {ρ : F} (hρ : ρ ≠ 0) :
    LeibnizEquiv F (L14 F ρ) (L14 F ρ⁻¹) :=
  Leibniz3.equivOfMatrix (hjacL14 ρ) (hjacL14 ρ⁻¹)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => ρ
      | 1, 0 => -ρ
      | 2, 0 => 1
      | 2, 1 => 1
      | 1, 2 => 1
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : -ρ ≠ 0 := neg_ne_zero.mpr hρ
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL14, zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one] <;>
        field_simp; ring)

/-- Table 1 parameter equivalence `L₁₆(β, γ) ≃ L₁₆(c² * β, c * γ)` for `c ≠ 0`. -/
noncomputable def equivL16Scale (β γ : F) {c : F} (hc : c ≠ 0) :
    LeibnizEquiv F (L16 F β γ) (L16 F (c ^ 2 * β) (c * γ)) :=
  Leibniz3.equivOfMatrix (hjacL16 β γ) (hjacL16 (c ^ 2 * β) (c * γ))
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => c⁻¹
      | 1, 1 => c⁻¹ ^ 2
      | 2, 2 => c⁻¹ ^ 3
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : c⁻¹ * c⁻¹ ^ 2 * c⁻¹ ^ 3 ≠ 0 := by simp [hc]
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL16, zero_mul, mul_zero, add_zero, zero_add, mul_one] <;>
        field_simp)

end ParameterEquivalences

section AltPresentations

/-- Alternative literature presentation of `L₂`: `[e₁, e₁] = [e₂, e₁] = e₃`
(Remark 2.3). -/
def cL2Alt (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 1, 0, 2 => 1
  | _, _, _ => 0

theorem hjacL2Alt (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL2Alt F j k p * cL2Alt F i p m =
      ∑ p : Fin 3, cL2Alt F i j p * cL2Alt F p k m +
        ∑ p : Fin 3, cL2Alt F i k p * cL2Alt F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL2Alt] <;> ring) i j k m

/-- Alternative presentation `L₂^{alt}` of Remark 2.3. -/
abbrev L2Alt (F : Type u) [Field F] := Leibniz3 F (cL2Alt F)

instance instRingL2Alt {F : Type u} [Field F] : LeftLeibnizRing (L2Alt F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL2Alt F)

instance instAlgL2Alt {F : Type u} [Field F] : LeftLeibnizAlgebra F (L2Alt F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL2Alt F)

/-- Remark 2.3 basis-change equivalence `L₂ ≃ L₂^{alt}` (`a₁ = e₁`, `a₂ = e₁ - e₂`,
`a₃ = e₃`). -/
noncomputable def equivL2Alt {F : Type u} [Field F] : LeibnizEquiv F (L2 F) (L2Alt F) :=
  Leibniz3.equivOfMatrix (hjacL2 F) (hjacL2Alt F)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 0, 1 => 1
      | 1, 1 => -1
      | 2, 2 => 1
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL2, cL2Alt, zero_mul, mul_zero, add_zero, zero_add, mul_one] <;>
        ring)

/-- Alternative literature presentation of `L₁₃`: `[e₁, e₁] = e₃`, `[e₁, e₂] = e₂ + λ e₃`
(Remark 2.3). -/
def cL13Alt {F : Type u} [Field F] (lam : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => lam
  | _, _, _ => 0

theorem hjacL13Alt {F : Type u} [Field F] (lam : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL13Alt lam j k p * cL13Alt lam i p m =
      ∑ p : Fin 3, cL13Alt lam i j p * cL13Alt lam p k m +
        ∑ p : Fin 3, cL13Alt lam i k p * cL13Alt lam j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL13Alt] <;> ring)
    i j k m

/-- Alternative presentation `L₁₃^{alt}(λ)` of Remark 2.3. -/
abbrev L13Alt (F : Type u) [Field F] (lam : F) := Leibniz3 F (cL13Alt lam)

instance instRingL13Alt {F : Type u} [Field F] (lam : F) : LeftLeibnizRing (L13Alt F lam) :=
  Leibniz3.mkLeftLeibnizRing (hjacL13Alt lam)

instance instAlgL13Alt {F : Type u} [Field F] (lam : F) : LeftLeibnizAlgebra F (L13Alt F lam) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL13Alt lam)

/-- Remark 2.3 basis-change equivalence `L₁₃ ≃ L₁₃^{alt}(λ)` (`a₁ = e₁ + e₂`,
`a₂ = e₂ + (λ + 1) e₃`, `a₃ = -e₃`). -/
noncomputable def equivL13Alt {F : Type u} [Field F] (lam : F) :
    LeibnizEquiv F (L13 F) (L13Alt F lam) :=
  Leibniz3.equivOfMatrix (hjacL13 F) (hjacL13Alt lam)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => 1
      | 1, 1 => 1
      | 2, 1 => lam + 1
      | 2, 2 => -1
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL13, cL13Alt, zero_mul, mul_zero, add_zero, zero_add, one_mul,
          mul_one] <;> ring)

/-- Alternative literature presentation of `L₁₄(1)`: `[e₁, e₁] = [e₁, e₃] = e₃`,
`[e₁, e₂] = e₂` (Remark 2.3). -/
def cL14Alt (F : Type u) [Zero F] [One F] : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 1 => 1
  | 0, 2, 2 => 1
  | _, _, _ => 0

theorem hjacL14Alt (F : Type u) [CommRing F] (i j k m : Fin 3) :
    ∑ p : Fin 3, cL14Alt F j k p * cL14Alt F i p m =
      ∑ p : Fin 3, cL14Alt F i j p * cL14Alt F p k m +
        ∑ p : Fin 3, cL14Alt F i k p * cL14Alt F j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL14Alt] <;> ring)
    i j k m

/-- Alternative presentation `L₁₄^{alt}` of Remark 2.3. -/
abbrev L14Alt (F : Type u) [Field F] := Leibniz3 F (cL14Alt F)

instance instRingL14Alt {F : Type u} [Field F] : LeftLeibnizRing (L14Alt F) :=
  Leibniz3.mkLeftLeibnizRing (hjacL14Alt F)

instance instAlgL14Alt {F : Type u} [Field F] : LeftLeibnizAlgebra F (L14Alt F) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL14Alt F)

/-- Remark 2.3 basis-change equivalence `L₁₄(1) ≃ L₁₄^{alt}` (`a₁ = e₁`, `a₂ = e₃`,
`a₃ = e₂`). -/
noncomputable def equivL14Alt {F : Type u} [Field F] : LeibnizEquiv F (L14 F 1) (L14Alt F) :=
  Leibniz3.equivOfMatrix (hjacL14 1) (hjacL14Alt F)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 2, 1 => 1
      | 1, 2 => 1
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      have h : (-1 : F) ≠ 0 := neg_ne_zero.mpr one_ne_zero
      convert h using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL14, cL14Alt, zero_mul, mul_zero, add_zero, zero_add, mul_one])

/-- Alternative literature presentation of `L₁₅`: `[e₁, e₁] = [e₁, e₃] = e₃`,
`[e₁, e₂] = e₂ + λ e₃` (`λ ≠ 0`, Remark 2.3). -/
def cL15Alt {F : Type u} [Field F] (lam : F) : Fin 3 → Fin 3 → Fin 3 → F
  | 0, 0, 2 => 1
  | 0, 1, 1 => 1
  | 0, 1, 2 => lam
  | 0, 2, 2 => 1
  | _, _, _ => 0

theorem hjacL15Alt {F : Type u} [Field F] (lam : F) (i j k m : Fin 3) :
    ∑ p : Fin 3, cL15Alt lam j k p * cL15Alt lam i p m =
      ∑ p : Fin 3, cL15Alt lam i j p * cL15Alt lam p k m +
        ∑ p : Fin 3, cL15Alt lam i k p * cL15Alt lam j p m :=
  hjac_of_reduced (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> rfl)
    (fun i j k m _ _ ↦ by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
        simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cL15Alt] <;> ring)
    i j k m

/-- Alternative presentation `L₁₅^{alt}(λ)` of Remark 2.3. -/
abbrev L15Alt (F : Type u) [Field F] (lam : F) := Leibniz3 F (cL15Alt lam)

instance instRingL15Alt {F : Type u} [Field F] (lam : F) : LeftLeibnizRing (L15Alt F lam) :=
  Leibniz3.mkLeftLeibnizRing (hjacL15Alt lam)

instance instAlgL15Alt {F : Type u} [Field F] (lam : F) : LeftLeibnizAlgebra F (L15Alt F lam) :=
  Leibniz3.mkLeftLeibnizAlgebra (hjacL15Alt lam)

/-- Remark 2.3 basis-change equivalence `L₁₅ ≃ L₁₅^{alt}(λ)` for `λ ≠ 0`
(`a₁ = e₁ + e₂ - (1 + λ) e₃`, `a₂ = e₂`, `a₃ = λ e₃`). -/
noncomputable def equivL15Alt {F : Type u} [Field F] {lam : F} (hlam : lam ≠ 0) :
    LeibnizEquiv F (L15 F) (L15Alt F lam) :=
  Leibniz3.equivOfMatrix (hjacL15 F) (hjacL15Alt lam)
    (Matrix.of fun i j : Fin 3 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 0 => 1
      | 2, 0 => -(1 + lam)
      | 1, 1 => 1
      | 2, 2 => lam
      | _, _ => 0)
    (by
      simp only [Matrix.det_fin_three, Matrix.of_apply]
      convert hlam using 1
      ring)
    (fun i j ↦ by
      fin_cases i <;> fin_cases j <;> ext m <;> fin_cases m <;>
        simp only [Leibniz3.bracket_vec, Matrix.mulVec, dotProduct, Matrix.col_apply,
          Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, cL15, cL15Alt, zero_mul, mul_zero, add_zero, zero_add, one_mul,
          mul_one]; ring)

end AltPresentations

section DefEquations

theorem cL1_def (F : Type u) [Zero F] [One F] :
    cL1 F = fun i j k ↦ match i, j, k with | 0, 0, 2 => 1 | _, _, _ => 0 := rfl

theorem cL2_def (F : Type u) [Zero F] [One F] :
    cL2 F = fun i j k ↦ match i, j, k with | 0, 0, 2 => 1 | 0, 1, 2 => 1 | _, _, _ => 0 := rfl

theorem cL3_def {F : Type u} [Field F] (α : F) :
    cL3 α = fun i j k ↦ match i, j, k with
      | 0, 0, 2 => 1 | 1, 0, 2 => 1 | 0, 1, 2 => α | _, _, _ => 0 := rfl

theorem cL4_def (F : Type u) [Ring F] :
    cL4 F = fun i j k ↦ match i, j, k with
      | 0, 0, 2 => 1 | 1, 0, 2 => 1 | 0, 1, 2 => -1 | _, _, _ => 0 := rfl

theorem cL5_def {F : Type u} [Field F] (β : F) :
    cL5 β = fun i j k ↦ match i, j, k with | 0, 0, 2 => 1 | 1, 1, 2 => β | _, _, _ => 0 := rfl

theorem cL6_def {F : Type u} [Field F] (δ : F) :
    cL6 δ = fun i j k ↦ match i, j, k with
      | 0, 0, 2 => 1 | 0, 1, 2 => 1 | 1, 1, 2 => δ | _, _, _ => 0 := rfl

end DefEquations

end Papers.arxiv_2609_24320
