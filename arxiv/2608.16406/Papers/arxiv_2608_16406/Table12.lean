module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agon Hajdari, Johannes Niederhauser,
   "SATisfying the High School Identities but not Wilkie's Identity", arXiv:2608.16406,
   https://arxiv.org/abs/2608.16406. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16406.Defs
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# The 12-Element Countermodels (Table 1 Audit, Unique Repair, and Non-Isomorphism)

Formal verification of Table 1 (`tab:operations-12`, `main.tex:160–219`) from arXiv:2608.16406
(*SATisfying the High School Identities but not Wilkie's Identity*), together with a compiling
disproof of the literal printed exponentiation table, its unique HSI repair, a proof of
non-derivability of Wilkie's identity from HSI (`main.tex:136–138`), and a second non-isomorphic
12-element Gurevič–Burris algebra.

## Main definitions

* `table1Raw`: the exact literal 12-element tables printed in `main.tex:165–216` (1-indexed
  `1..12` mapped to `Fin 12` via `k ↦ k - 1`).
* `table1Repaired`: the uniquely forced HSI repair correcting row `7` (`exp 7 y = 11` for
  `y ≥ 2`) and two entries in row `8` (`exp 8 4 = exp 8 8 = 12`).
* `table1Variant`: a second 12-element GBA differing from `table1Repaired` at `exp 9 5 = 12`.

## Main results

* `table1Raw_not_isHSIAlgebra`: the literal printed Table 1 violates `x^(y + z) = x^y · x^z` at
  `(7, 1, 1)` and `(x^y)^z = x^(y · z)` at `(2, 4, 2)`, `(3, 5, 4)`, and `(3, 5, 8)`.
* `table1Repaired_isHSIAlgebra`, `table1Repaired_wilkie_fails_4_5`, `table1Repaired_isGBA`,
  `exists_gba_card_12`: the repaired Table 1 is a valid 12-element GBA refuting Wilkie's identity
  at `(a, b) = (4, 5)` (`LHS = 11 ≠ 12 = RHS`).
* `table1Repaired_unique`: any HSI-algebra agreeing with printed Table 1 on `(+, ·, 1)` and on
  rows `≠ 7, 8` of `exp` must equal `table1Repaired`.
* `wilkie_not_hsiDerivable`: Wilkie's identity is not derivable from the eleven High School
  Identities (`main.tex:136–138`).
* `exists_two_nonisomorphic_gba_card_12`: `table1Repaired` and `table1Variant` are non-isomorphic
  12-element GBAs.
-/

public section

namespace Papers.arxiv_2608_16406

/-! ### 1-Indexed Element Aliases and Fast Row Lookup -/

/-- Twelve-entry row lookup on `Fin 12` for Table 1 operation tables. -/
@[expose] public def row12 (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : Fin 12) (j : Fin 12) :
    Fin 12 :=
  match j.val with
  | 0 => a1
  | 1 => a2
  | 2 => a3
  | 3 => a4
  | 4 => a5
  | 5 => a6
  | 6 => a7
  | 7 => a8
  | 8 => a9
  | 9 => a10
  | 10 => a11
  | _ => a12

/-- Addition table of Table 1 (`main.tex:165–180`; 1-indexed `1..12` mapped to `0..11`). -/
@[expose] public def table1Add (i j : Fin 12) : Fin 12 :=
  match i.val with
  | 0 => row12 1 2 10 1 2 8 10 10 2 2 10 10 j
  | 1 => row12 2 10 10 2 10 2 10 10 10 10 10 10 j
  | 2 => row12 10 10 10 10 10 10 10 10 10 10 10 10 j
  | 3 => row12 1 2 10 9 11 9 10 10 2 10 10 10 j
  | 4 => row12 2 10 10 11 10 10 2 11 10 10 10 10 j
  | 5 => row12 8 2 10 9 10 9 10 10 2 10 10 10 j
  | 6 => row12 10 10 10 10 2 10 10 2 10 10 10 10 j
  | 7 => row12 10 10 10 10 11 10 2 10 10 10 10 10 j
  | 8 => row12 2 10 10 2 10 2 10 10 10 10 10 10 j
  | 9 => row12 2 10 10 10 10 10 10 10 10 10 10 10 j
  | 10 => row12 10 10 10 10 10 10 10 10 10 10 10 10 j
  | _ => row12 10 10 10 10 10 10 10 10 10 10 10 10 j

/-- Multiplication table of Table 1 (`main.tex:183–198`; 1-indexed `1..12` mapped to `0..11`). -/
@[expose] public def table1Mul (i j : Fin 12) : Fin 12 :=
  match i.val with
  | 0 => row12 0 1 2 3 4 5 6 7 8 9 10 11 j
  | 1 => row12 1 10 10 9 10 9 10 10 10 10 10 10 j
  | 2 => row12 2 10 10 10 10 10 10 10 10 10 10 10 j
  | 3 => row12 3 9 10 5 11 5 10 10 9 9 10 10 j
  | 4 => row12 4 10 10 11 10 10 10 11 10 10 10 10 j
  | 5 => row12 5 9 10 5 10 5 10 10 9 9 10 10 j
  | 6 => row12 6 10 10 10 10 10 10 10 10 10 10 10 j
  | 7 => row12 7 10 10 10 11 10 10 10 10 10 10 10 j
  | 8 => row12 8 10 10 9 10 9 10 10 10 10 10 10 j
  | 9 => row12 9 10 10 9 10 9 10 10 10 10 10 10 j
  | 10 => row12 10 10 10 10 10 10 10 10 10 10 10 10 j
  | _ => row12 11 10 10 10 10 10 10 10 10 10 10 10 j

/-- Literal exponentiation table printed in Table 1 (`main.tex:201–216`; 1-indexed `1..12` mapped
to `0..11`). -/
@[expose] public def table1ExpRaw (i j : Fin 12) : Fin 12 :=
  match i.val with
  | 0 => row12 0 0 0 0 0 0 0 0 0 0 0 0 j
  | 1 => row12 1 10 10 6 6 10 10 10 10 10 10 10 j
  | 2 => row12 2 10 10 4 7 10 10 4 10 10 10 11 j
  | 3 => row12 3 5 5 5 5 5 5 5 5 5 5 5 j
  | 4 => row12 4 10 10 10 11 10 10 10 10 10 10 10 j
  | 5 => row12 5 5 5 5 5 5 5 5 5 5 5 5 j
  | 6 => row12 6 6 6 6 6 6 6 6 6 6 6 6 j
  | 7 => row12 7 10 10 10 10 10 10 10 10 10 10 10 j
  | 8 => row12 8 10 10 6 10 10 10 10 10 10 10 10 j
  | 9 => row12 9 10 10 10 10 10 10 10 10 10 10 10 j
  | 10 => row12 10 10 10 10 10 10 10 10 10 10 10 10 j
  | _ => row12 11 10 10 10 10 10 10 10 10 10 10 10 j

/-- Repaired exponentiation table for Table 1: corrects row `7` (index `6`) to
`[7, 11, …, 11]` and sets `(8, 4) ↦ 12`, `(8, 8) ↦ 12` (indices `(7, 3)`, `(7, 7)`). -/
@[expose] public def table1ExpRepaired (i j : Fin 12) : Fin 12 :=
  match i.val with
  | 0 => row12 0 0 0 0 0 0 0 0 0 0 0 0 j
  | 1 => row12 1 10 10 6 6 10 10 10 10 10 10 10 j
  | 2 => row12 2 10 10 4 7 10 10 4 10 10 10 11 j
  | 3 => row12 3 5 5 5 5 5 5 5 5 5 5 5 j
  | 4 => row12 4 10 10 10 11 10 10 10 10 10 10 10 j
  | 5 => row12 5 5 5 5 5 5 5 5 5 5 5 5 j
  | 6 => row12 6 10 10 10 10 10 10 10 10 10 10 10 j
  | 7 => row12 7 10 10 11 10 10 10 11 10 10 10 10 j
  | 8 => row12 8 10 10 6 10 10 10 10 10 10 10 10 j
  | 9 => row12 9 10 10 10 10 10 10 10 10 10 10 10 j
  | 10 => row12 10 10 10 10 10 10 10 10 10 10 10 10 j
  | _ => row12 11 10 10 10 10 10 10 10 10 10 10 10 j

/-- Variant exponentiation table differing from `table1ExpRepaired` at entry `(9, 5) ↦ 12`
(index `(8, 4)`), yielding a non-isomorphic 12-element GBA. -/
@[expose] public def table1ExpVariant (i j : Fin 12) : Fin 12 :=
  if i = 8 ∧ j = 4 then 11 else table1ExpRepaired i j

/-- The literal 12-element operation structure printed in Table 1 (`main.tex:165–216`). -/
@[expose] public def table1Raw : HSIOps (Fin 12) where
  add := table1Add
  mul := table1Mul
  exp := table1ExpRaw
  one := 0

/-- The repaired 12-element operation structure derived from Table 1. -/
@[expose] public def table1Repaired : HSIOps (Fin 12) where
  add := table1Add
  mul := table1Mul
  exp := table1ExpRepaired
  one := 0

/-- A second 12-element operation structure, not isomorphic to `table1Repaired`. -/
@[expose] public def table1Variant : HSIOps (Fin 12) where
  add := table1Add
  mul := table1Mul
  exp := table1ExpVariant
  one := 0

private abbrev e1 : Fin 12 := 0
private abbrev e2 : Fin 12 := 1
private abbrev e3 : Fin 12 := 2
private abbrev e4 : Fin 12 := 3
private abbrev e5 : Fin 12 := 4
private abbrev e7 : Fin 12 := 6
private abbrev e8 : Fin 12 := 7
private abbrev e11 : Fin 12 := 10

/-! ### Disproof of Literal Printed Table 1 (`main.tex:201–216`) -/

/-- In literal printed Table 1, `7^(1 + 1) = 7^2 = 7 ≠ 11 = 7 · 7 = 7^1 · 7^1`. -/
public theorem table1Raw_fails_exp_add :
    table1Raw.exp 6 (table1Raw.add 0 0) ≠
      table1Raw.mul (table1Raw.exp 6 0) (table1Raw.exp 6 0) := by
  decide

/-- In literal printed Table 1, `(2^4)^2 = 7^2 = 7 ≠ 11 = 2^10 = 2^(4 · 2)`. -/
public theorem table1Raw_fails_exp_exp_2_4_2 :
    table1Raw.exp (table1Raw.exp 1 3) 1 ≠ table1Raw.exp 1 (table1Raw.mul 3 1) := by
  decide

/-- In literal printed Table 1, `(3^5)^4 = 8^4 = 11 ≠ 12 = 3^12 = 3^(5 · 4)`. -/
public theorem table1Raw_fails_exp_exp_3_5_4 :
    table1Raw.exp (table1Raw.exp 2 4) 3 ≠ table1Raw.exp 2 (table1Raw.mul 4 3) := by
  decide

/-- In literal printed Table 1, `(3^5)^8 = 8^8 = 11 ≠ 12 = 3^12 = 3^(5 · 8)`. -/
public theorem table1Raw_fails_exp_exp_3_5_8 :
    table1Raw.exp (table1Raw.exp 2 4) 7 ≠ table1Raw.exp 2 (table1Raw.mul 4 7) := by
  decide

/-- The literal 12-element operation table printed in `main.tex:160–219` does not satisfy the
High School Identities (formalization note in `README.md`). -/
public theorem table1Raw_not_isHSIAlgebra : ¬ IsHSIAlgebra table1Raw := by
  intro h
  exact table1Raw_fails_exp_add (h.exp_add 6 0 0)

/-! ### Verification and Uniqueness of the Repaired Table 1 -/

private theorem table1Add_comm : ∀ x y : Fin 12, table1Add x y = table1Add y x := by decide
private theorem table1Add_assoc :
    ∀ x y z : Fin 12, table1Add (table1Add x y) z = table1Add x (table1Add y z) := by
  intro x; fin_cases x <;> decide
private theorem table1Mul_add :
    ∀ x y z : Fin 12, table1Mul x (table1Add y z) = table1Add (table1Mul x y) (table1Mul x z) := by
  intro x; fin_cases x <;> decide
private theorem table1Mul_comm : ∀ x y : Fin 12, table1Mul x y = table1Mul y x := by decide
private theorem table1Mul_assoc :
    ∀ x y z : Fin 12, table1Mul (table1Mul x y) z = table1Mul x (table1Mul y z) := by
  intro x; fin_cases x <;> decide
private theorem table1Mul_one : ∀ x : Fin 12, table1Mul x e1 = x := by decide

/-- `table1Repaired` satisfies all eleven High School Identities. -/
public theorem table1Repaired_isHSIAlgebra : IsHSIAlgebra table1Repaired where
  add_comm := table1Add_comm
  add_assoc := table1Add_assoc
  mul_add := table1Mul_add
  mul_comm := table1Mul_comm
  mul_assoc := table1Mul_assoc
  mul_one := table1Mul_one
  exp_add := by intro x; fin_cases x <;> decide
  mul_exp := by intro x; fin_cases x <;> decide
  exp_exp := by intro x; fin_cases x <;> decide
  one_exp := by decide
  exp_one := by decide

/-- In `table1Repaired`, Wilkie's identity fails at `(a, b) = (4, 5)` (indices `(3, 4)`), where
`LHS = 11` (index `10`) and `RHS = 12` (index `11`). -/
public theorem table1Repaired_wilkie_eval_4_5 :
    wilkieLHS table1Repaired 3 4 = 10 ∧ wilkieRHS table1Repaired 3 4 = 11 := by
  decide

/-- `(4, 5)` (indices `(3, 4)`) is a Wilkie witness in `table1Repaired`. -/
public theorem table1Repaired_wilkie_fails_4_5 : IsWilkieWitness table1Repaired 3 4 := by
  rw [isWilkieWitness_iff]; decide

/-- `table1Repaired` is a 12-element Gurevič–Burris algebra. -/
public theorem table1Repaired_isGBA : IsGBA table1Repaired :=
  isGBA_iff.2 ⟨inferInstance, table1Repaired_isHSIAlgebra,
    not_satisfiesWilkie_iff.2 ⟨3, 4, table1Repaired_wilkie_fails_4_5⟩⟩

/-- There exists a 12-element HSI countermodel to Wilkie's identity (`main.tex:151, 550–556`). -/
public theorem exists_gba_card_12 : ExistsGBAOfCard 12 :=
  (existsGBAOfCard_iff 12).2 ⟨table1Repaired, table1Repaired_isHSIAlgebra,
    not_satisfiesWilkie_iff.2 ⟨3, 4, table1Repaired_wilkie_fails_4_5⟩⟩

/-- Uniqueness of the repair: any HSI-algebra on `Fin 12` having the same `(+, ·, 1)` as Table 1
and agreeing with printed Table 1 on rows `≠ 7, 8` (indices `≠ 6, 7`) of `exp` must equal
`table1Repaired`. -/
public theorem table1Repaired_unique (ops : HSIOps (Fin 12)) (h : IsHSIAlgebra ops)
    (hadd : ops.add = table1Add) (hmul : ops.mul = table1Mul) (hone : ops.one = 0)
    (hrows : ∀ i j : Fin 12, i ≠ 6 → i ≠ 7 → ops.exp i j = table1ExpRaw i j) :
    ops = table1Repaired := by
  apply HSIOps.ext
  · exact hadd
  · exact hmul
  · funext i j
    by_cases hi7 : i = e7
    · subst hi7
      have h24 : ops.exp e2 e4 = e7 := by
        simpa [table1ExpRaw, row12] using hrows e2 e4 (by decide) (by decide)
      calc
        ops.exp e7 j = ops.exp (ops.exp e2 e4) j := by rw [h24]
        _ = ops.exp e2 (ops.mul e4 j) := h.exp_exp e2 e4 j
        _ = table1ExpRaw e2 (table1Mul e4 j) := by
            rw [hmul]; exact hrows e2 (table1Mul e4 j) (by decide) (by decide)
        _ = table1ExpRepaired e7 j := by fin_cases j <;> decide
    · by_cases hi8 : i = e8
      · subst hi8
        have h35 : ops.exp e3 e5 = e8 := by
          simpa [table1ExpRaw, row12] using hrows e3 e5 (by decide) (by decide)
        calc
          ops.exp e8 j = ops.exp (ops.exp e3 e5) j := by rw [h35]
          _ = ops.exp e3 (ops.mul e5 j) := h.exp_exp e3 e5 j
          _ = table1ExpRaw e3 (table1Mul e5 j) := by
              rw [hmul]; exact hrows e3 (table1Mul e5 j) (by decide) (by decide)
          _ = table1ExpRepaired e8 j := by fin_cases j <;> decide
      · rw [hrows i j hi7 hi8]
        fin_cases i <;>
          first | exact absurd rfl hi7 | exact absurd rfl hi8 | (fin_cases j <;> decide)
  · exact hone

/-- Wilkie's identity is not derivable from the eleven High School Identities
(`main.tex:50–53, 136–138`). -/
public theorem wilkie_not_hsiDerivable :
    ¬ HSIDerives hsiAxioms wilkieEquation.1 wilkieEquation.2 :=
  not_hsiDerives_wilkie_of_countermodel table1Repaired table1Repaired_isHSIAlgebra
    (not_satisfiesWilkie_iff.2 ⟨3, 4, table1Repaired_wilkie_fails_4_5⟩)

/-! ### Second Non-Isomorphic 12-Element Countermodel -/

/-- `table1Variant` satisfies all eleven High School Identities. -/
public theorem table1Variant_isHSIAlgebra : IsHSIAlgebra table1Variant where
  add_comm := table1Add_comm
  add_assoc := table1Add_assoc
  mul_add := table1Mul_add
  mul_comm := table1Mul_comm
  mul_assoc := table1Mul_assoc
  mul_one := table1Mul_one
  exp_add := by intro x; fin_cases x <;> decide
  mul_exp := by intro x; fin_cases x <;> decide
  exp_exp := by intro x; fin_cases x <;> decide
  one_exp := by decide
  exp_one := by decide

/-- `(4, 5)` (indices `(3, 4)`) is a Wilkie witness in `table1Variant`. -/
public theorem table1Variant_wilkie_fails_4_5 : IsWilkieWitness table1Variant 3 4 := by
  rw [isWilkieWitness_iff]; decide

/-- `table1Variant` is a 12-element Gurevič–Burris algebra. -/
public theorem table1Variant_isGBA : IsGBA table1Variant :=
  isGBA_iff.2 ⟨inferInstance, table1Variant_isHSIAlgebra,
    not_satisfiesWilkie_iff.2 ⟨3, 4, table1Variant_wilkie_fails_4_5⟩⟩

/-- Element `11` (index `10`) is the unique additive absorbing element of `table1Add`. -/
private theorem table1Add_absorbing_unique (u : Fin 12) :
    (∀ z : Fin 12, table1Add u z = u) ↔ u = e11 := by
  fin_cases u <;> decide

/-- Any algebra isomorphism between `table1Repaired` and `table1Variant` fixes element `11`
(index `10`), the unique additive absorbing element. -/
private theorem hsiequiv_fixes_absorbing (φ : HSIEquiv table1Repaired table1Variant) :
    φ.toEquiv e11 = e11 := by
  rw [← table1Add_absorbing_unique]
  intro z
  calc
    table1Add (φ.toEquiv e11) z
      = table1Variant.add (φ.toEquiv e11) (φ.toEquiv (φ.toEquiv.symm z)) := by
        rw [Equiv.apply_symm_apply]; rfl
    _ = φ.toEquiv (table1Repaired.add e11 (φ.toEquiv.symm z)) := (φ.map_add _ _).symm
    _ = φ.toEquiv e11 := by
        rw [show table1Repaired.add e11 (φ.toEquiv.symm z) = e11 from
          (table1Add_absorbing_unique e11).2 rfl _]

/-- `table1Repaired` and `table1Variant` are not isomorphic: the fiber of `exp` over the unique
additive absorbing element has different cardinality in the two algebras. -/
public theorem not_nonempty_hsiequiv_table1Repaired_table1Variant :
    IsEmpty (HSIEquiv table1Repaired table1Variant) := by
  refine ⟨fun φ ↦ ?_⟩
  let S₁ : Finset (Fin 12 × Fin 12) :=
    Finset.univ.filter (fun p ↦ table1Repaired.exp p.1 p.2 = e11)
  let S₂ : Finset (Fin 12 × Fin 12) :=
    Finset.univ.filter (fun p ↦ table1Variant.exp p.1 p.2 = e11)
  have hcard : S₁.card = S₂.card := by
    refine Finset.card_bij (fun p _ ↦ (φ.toEquiv p.1, φ.toEquiv p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← φ.map_exp, hp, hsiequiv_fixes_absorbing φ]
    · intro p₁ _ p₂ _ heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      exact Prod.ext (φ.toEquiv.injective h1) (φ.toEquiv.injective h2)
    · intro q hq
      refine ⟨(φ.toEquiv.symm q.1, φ.toEquiv.symm q.2), ?_, ?_⟩
      · simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        apply φ.toEquiv.injective
        rw [φ.map_exp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hq,
          hsiequiv_fixes_absorbing φ]
      · exact Prod.ext (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)
  have hne : S₁.card ≠ S₂.card := by decide
  exact hne hcard

/-- There exist at least two non-isomorphic 12-element Gurevič–Burris algebras
(`main.tex:42–43, 550–566`). -/
public theorem exists_two_nonisomorphic_gba_card_12 :
    ∃ ops₁ ops₂ : HSIOps (Fin 12),
      IsGBA ops₁ ∧ IsGBA ops₂ ∧ IsEmpty (HSIEquiv ops₁ ops₂) :=
  ⟨table1Repaired, table1Variant, table1Repaired_isGBA, table1Variant_isGBA,
    not_nonempty_hsiequiv_table1Repaired_table1Variant⟩

end Papers.arxiv_2608_16406
