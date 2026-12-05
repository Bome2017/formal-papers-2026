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

public import Mathlib.Order.Bounds.Basic
public import Papers.arxiv_2603_29137.Countermodels

import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

/-!
# Strict Minimality and Optimality of the 14-Symbol Hybrid Basis for BCH-Algebras

This module completes the proof of Section 4 of Mahesh Ramani and Shlok Kumar, *An Optimal
14-Symbol Hybrid Basis for BCH-Algebras* (`arXiv:2603.29137v1`). Combining:

1. the `2L - 2` parity formula (`< 14` symbols `↔` `≤ 12` symbols `↔` `≤ 7` leaves) and arbitrary
   arity `ZMod 8` signed-weight reduction to `Fin 3` (`SymbolCount.lean`),
2. structural countermodel elimination of `mul = mul` equations via `ConstOneAlg`, matching
   leftmost-leaf equations via `LeftProjAlg`, and `t ≈ var r` equations via `TwoElemBoolBCH`
   (`Countermodels.lean`), and
3. exhaustive weight-pruned generation and finite-countermodel elimination of all remaining
   `t ≈ 0` candidates with `2 ≤ leafCount t ≤ 6`, `leftmostLeaf t = some 0`, and zero signed
   weights over `{ThreeElemM1, ThreeElemM5, ThreeElemM2, TwoElemBoolBCH, FourElemBCHA,
   FourElemBCHB}`,

we prove that **every** finitary equation `e : FirstOrder.Language.bch.FinEquation` of strictly
fewer than `14` symbols admits a concrete finite countermodel
(`exists_finite_countermodel_of_lt_fourteen`), so no equation of `12` or fewer symbols can
axiomatize BCH-algebras when paired with `(A3)` (`not_axiomatizes_bch_of_symbolCount_lt_fourteen`),
establishing `14` as the strict minimum symbol length of any equational companion to `(A3)`
(`isLeast_hybrid_basis_symbolCount`).

## Main declarations

- `Papers.arxiv_2603_29137.exists_finite_countermodel_of_lt_fourteen`: every finitary equation
  over `FirstOrder.Language.bch` of `< 14` symbols (`≤ 12` symbols) either fails in a finite
  `BCHAlgebra` or holds alongside `(A3)` in a finite non-BCH structure.
- `Papers.arxiv_2603_29137.not_axiomatizes_bch_of_symbolCount_lt_fourteen`,
  `Papers.arxiv_2603_29137.not_axiomatizes_bch_of_eqSymbolCount_lt_fourteen`: no equation of
  `< 14` symbols defines the quasivariety of BCH-algebras when paired with `(A3)`.
- `Papers.arxiv_2603_29137.isLeast_hybrid_basis_symbolCount`: `14` is the least (`IsLeast`)
  symbol count of an equational companion to `(A3)` defining the class of BCH-algebras, achieved
  by `axiomGEq`.

## Source correspondence

Corresponds to `14-BCH-Axiom.tex` (`arXiv:2603.29137v1`):

- Section 4, Exhaustive Minimality Theorem (`14-BCH-Axiom.tex:189-205`):
  `exists_finite_countermodel_of_lt_fourteen`,
  `not_axiomatizes_bch_of_symbolCount_lt_fourteen`,
  `not_axiomatizes_bch_of_eqSymbolCount_lt_fourteen`,
  `isLeast_hybrid_basis_symbolCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2603_29137

open FirstOrder FirstOrder.Language

/-! ### Weight-Pruned Candidate Term Generation up to 6 Leaves -/

@[ext]
private structure Wt3 where
  w0 : ℤ
  w1 : ℤ
  w2 : ℤ
  deriving DecidableEq

private def addWt (a b : Wt3) : Wt3 :=
  ⟨a.w0 + b.w0, a.w1 + b.w1, a.w2 + b.w2⟩

private def subWt (a b : Wt3) : Wt3 :=
  ⟨a.w0 - b.w0, a.w1 - b.w1, a.w2 - b.w2⟩

private def wtVec : BinTerm (Fin 3) → Wt3
  | .zero => ⟨0, 0, 0⟩
  | .var i =>
    match i.1 with
    | 0 => ⟨1, 0, 0⟩
    | 1 => ⟨0, 1, 0⟩
    | _ => ⟨0, 0, 1⟩
  | .mul l r => subWt (wtVec l) (wtVec r)

private theorem wtVec_eq (t : BinTerm (Fin 3)) :
    wtVec t = ⟨t.signedWeight 0, t.signedWeight 1, t.signedWeight 2⟩ := by
  induction t with
  | zero => rfl
  | var a => fin_cases a <;> rfl
  | mul l r ihl ihr =>
    simp only [wtVec, subWt, BinTerm.signedWeight_mul, ihl, ihr]

private def boundOk (L : ℕ) (w : Wt3) : Bool :=
  decide (w.w0.natAbs + w.w1.natAbs + w.w2.natAbs ≤ L)

private theorem boundOk_wtVec (t : BinTerm (Fin 3)) :
    boundOk t.leafCount (wtVec t) = true := by
  rw [boundOk, decide_eq_true_iff]
  induction t with
  | zero => decide
  | var a => fin_cases a <;> decide
  | mul l r ihl ihr =>
    simp only [wtVec, subWt, BinTerm.leafCount_mul]
    omega

private def leavesLo : List (BinTerm (Fin 3)) := [.zero, .var 0]
private def leavesHi : List (BinTerm (Fin 3)) := [.var 1, .var 2]

private def genAll1 (left0 : Bool) : List (BinTerm (Fin 3)) :=
  if left0 then [.var 0] else [.zero, .var 0, .var 1, .var 2]

private def genAll2Lo (left0 : Bool) : List (BinTerm (Fin 3)) :=
  (genAll1 left0).flatMap fun a ↦ leavesLo.map (.mul a)

private def genAll2Hi (left0 : Bool) : List (BinTerm (Fin 3)) :=
  (genAll1 left0).flatMap fun a ↦ leavesHi.map (.mul a)

private def genAll2 (left0 : Bool) : List (BinTerm (Fin 3)) :=
  genAll2Lo left0 ++ genAll2Hi left0

private def genAll3 (left0 : Bool) : List (BinTerm (Fin 3)) :=
  ((genAll1 left0).flatMap fun a ↦ (genAll2 false).map (.mul a)) ++
  ((genAll2 left0).flatMap fun a ↦ (genAll1 false).map (.mul a))

private theorem mem_leavesLo_or_Hi {t : BinTerm (Fin 3)} (hL : t.leafCount = 1) :
    t ∈ leavesLo ∨ t ∈ leavesHi := by
  cases t with
  | zero => exact Or.inl (by simp [leavesLo])
  | var a =>
    fin_cases a
    · exact Or.inl (by simp [leavesLo])
    · exact Or.inr (by simp [leavesHi])
    · exact Or.inr (by simp [leavesHi])
  | mul l r =>
    have := l.one_le_leafCount
    have := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    omega

private theorem mem_genAll1 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 1) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genAll1 left0 := by
  cases t with
  | zero =>
    rcases hl with rfl | h0
    · simp [genAll1]
    · simp at h0
  | var a =>
    cases left0
    · fin_cases a <;> simp [genAll1]
    · rcases hl with h0 | h0
      · cases h0
      · simp only [BinTerm.leftmostLeaf_var, Option.some.injEq] at h0
        subst h0
        simp [genAll1]
  | mul l r =>
    have := l.one_le_leafCount
    have := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    omega

private theorem mem_genAll2_splits {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 2) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genAll2Lo left0 ∨ t ∈ genAll2Hi left0 := by
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    have hll : l.leafCount = 1 := by omega
    have hrl : r.leafCount = 1 := by omega
    rcases mem_leavesLo_or_Hi hrl with hlo | hhi
    · exact Or.inl (List.mem_flatMap.mpr ⟨l, mem_genAll1 hll hl, List.mem_map.mpr ⟨r, hlo, rfl⟩⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨l, mem_genAll1 hll hl, List.mem_map.mpr ⟨r, hhi, rfl⟩⟩)

private theorem mem_genAll2 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 2) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genAll2 left0 :=
  List.mem_append.mpr (mem_genAll2_splits hL hl)

private theorem mem_genAll3 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 3) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genAll3 left0 := by
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    rw [genAll3, List.mem_append]
    by_cases hcase : l.leafCount = 1
    · left
      have hrl : r.leafCount = 2 := by omega
      rw [List.mem_flatMap]
      exact ⟨l, mem_genAll1 hcase hl, List.mem_map.mpr ⟨r, mem_genAll2 hrl (Or.inl rfl), rfl⟩⟩
    · right
      have hll : l.leafCount = 2 := by omega
      have hrl : r.leafCount = 1 := by omega
      rw [List.mem_flatMap]
      exact ⟨l, mem_genAll2 hll hl, List.mem_map.mpr ⟨r, mem_genAll1 hrl (Or.inl rfl), rfl⟩⟩

private def genWt1 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  (genAll1 left0).filter (fun t ↦ wtVec t == w)

private def genWt2 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 2 w then
    (genAll1 left0).flatMap fun a ↦
      (genWt1 false (subWt (wtVec a) w)).map (.mul a)
  else []

private def genWt3 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 3 w then
    ((genAll1 left0).flatMap fun a ↦
      (genWt2 false (subWt (wtVec a) w)).map (.mul a)) ++
    ((genAll1 false).flatMap fun b ↦
      (genWt2 left0 (addWt w (wtVec b))).map (·.mul b))
  else []

private def genWt4 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 4 w then
    ((genAll1 left0).flatMap fun a ↦
      (genWt3 false (subWt (wtVec a) w)).map (.mul a)) ++
    ((genAll2 left0).flatMap fun a ↦
      (genWt2 false (subWt (wtVec a) w)).map (.mul a)) ++
    ((genAll1 false).flatMap fun b ↦
      (genWt3 left0 (addWt w (wtVec b))).map (·.mul b))
  else []

private def genWt5Split1Lo (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 5 w then
    (if left0 then [.var 0] else leavesLo).flatMap fun a ↦
      (genWt4 false (subWt (wtVec a) w)).map (.mul a)
  else []

private def genWt5Split1Hi (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 5 w then
    (if left0 then [] else leavesHi).flatMap fun a ↦
      (genWt4 false (subWt (wtVec a) w)).map (.mul a)
  else []

private def genWt5Split2 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 5 w then
    (genAll2 left0).flatMap fun a ↦ (genWt3 false (subWt (wtVec a) w)).map (.mul a)
  else []

private def genWt5Split3 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 5 w then
    (genAll2 false).flatMap fun b ↦ (genWt3 left0 (addWt w (wtVec b))).map (·.mul b)
  else []

private def genWt5Split4 (left0 : Bool) (w : Wt3) : List (BinTerm (Fin 3)) :=
  if boundOk 5 w then
    (genAll1 false).flatMap fun b ↦ (genWt4 left0 (addWt w (wtVec b))).map (·.mul b)
  else []

private theorem subWt_wtVec_mul (l r : BinTerm (Fin 3)) :
    subWt (wtVec l) (wtVec (.mul l r)) = wtVec r := by
  ext <;> simp only [wtVec, subWt] <;> omega

private theorem addWt_wtVec_mul (l r : BinTerm (Fin 3)) :
    addWt (wtVec (.mul l r)) (wtVec r) = wtVec l := by
  ext <;> simp only [wtVec, subWt, addWt] <;> omega

private theorem mem_genWt1 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 1) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genWt1 left0 (wtVec t) := by
  rw [genWt1, List.mem_filter]
  exact ⟨mem_genAll1 hL hl, beq_self_eq_true _⟩

private theorem mem_genWt2 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 2) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genWt2 left0 (wtVec t) := by
  have hb : boundOk 2 (wtVec t) = true := hL ▸ boundOk_wtVec t
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    have hll : l.leafCount = 1 := by omega
    have hrl : r.leafCount = 1 := by omega
    simp only [genWt2, hb, ↓reduceIte, List.mem_flatMap]
    refine ⟨l, mem_genAll1 hll hl, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
    rw [subWt_wtVec_mul]
    exact mem_genWt1 hrl (Or.inl rfl)

private theorem mem_genWt3 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 3) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genWt3 left0 (wtVec t) := by
  have hb : boundOk 3 (wtVec t) = true := hL ▸ boundOk_wtVec t
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    simp only [genWt3, hb, ↓reduceIte, List.mem_append]
    by_cases hc : l.leafCount = 1
    · left
      have hrl : r.leafCount = 2 := by omega
      rw [List.mem_flatMap]
      refine ⟨l, mem_genAll1 hc hl, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
      rw [subWt_wtVec_mul]
      exact mem_genWt2 hrl (Or.inl rfl)
    · right
      have hll : l.leafCount = 2 := by omega
      have hrl : r.leafCount = 1 := by omega
      rw [List.mem_flatMap]
      refine ⟨r, mem_genAll1 hrl (Or.inl rfl), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
      rw [addWt_wtVec_mul]
      exact mem_genWt2 hll hl

private theorem mem_genWt4 {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 4) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genWt4 left0 (wtVec t) := by
  have hb : boundOk 4 (wtVec t) = true := hL ▸ boundOk_wtVec t
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    simp only [genWt4, hb, ↓reduceIte, List.mem_append]
    by_cases hc1 : l.leafCount = 1
    · left; left
      have hrl : r.leafCount = 3 := by omega
      rw [List.mem_flatMap]
      refine ⟨l, mem_genAll1 hc1 hl, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
      rw [subWt_wtVec_mul]
      exact mem_genWt3 hrl (Or.inl rfl)
    · by_cases hc2 : l.leafCount = 2
      · left; right
        have hrl : r.leafCount = 2 := by omega
        rw [List.mem_flatMap]
        refine ⟨l, mem_genAll2 hc2 hl, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
        rw [subWt_wtVec_mul]
        exact mem_genWt2 hrl (Or.inl rfl)
      · right
        have hll : l.leafCount = 3 := by omega
        have hrl : r.leafCount = 1 := by omega
        rw [List.mem_flatMap]
        refine ⟨r, mem_genAll1 hrl (Or.inl rfl), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
        rw [addWt_wtVec_mul]
        exact mem_genWt3 hll hl

private theorem mem_genWt5Splits {left0 : Bool} {t : BinTerm (Fin 3)}
    (hL : t.leafCount = 5) (hl : left0 = false ∨ t.leftmostLeaf = some 0) :
    t ∈ genWt5Split1Lo left0 (wtVec t) ∨ t ∈ genWt5Split1Hi left0 (wtVec t) ∨
      t ∈ genWt5Split2 left0 (wtVec t) ∨ t ∈ genWt5Split3 left0 (wtVec t) ∨
      t ∈ genWt5Split4 left0 (wtVec t) := by
  have hb : boundOk 5 (wtVec t) = true := hL ▸ boundOk_wtVec t
  cases t with
  | zero => cases hL
  | var _ => cases hL
  | mul l r =>
    have hl1 := l.one_le_leafCount
    have hr1 := r.one_le_leafCount
    simp only [BinTerm.leafCount_mul] at hL
    by_cases hc1 : l.leafCount = 1
    · have hrl : r.leafCount = 4 := by omega
      have hr_mem : r ∈ genWt4 false (subWt (wtVec l) (wtVec (.mul l r))) := by
        rw [subWt_wtVec_mul]
        exact mem_genWt4 hrl (Or.inl rfl)
      cases left0
      · rcases mem_leavesLo_or_Hi hc1 with hlo | hhi
        · refine Or.inl ?_
          simp only [genWt5Split1Lo, hb, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          exact ⟨l, hlo, List.mem_map.mpr ⟨r, hr_mem, rfl⟩⟩
        · refine Or.inr (Or.inl ?_)
          simp only [genWt5Split1Hi, hb, Bool.false_eq_true, ↓reduceIte, List.mem_flatMap]
          exact ⟨l, hhi, List.mem_map.mpr ⟨r, hr_mem, rfl⟩⟩
      · refine Or.inl ?_
        have hl_mem : l ∈ ([.var 0] : List (BinTerm (Fin 3))) := by
          simpa [genAll1] using mem_genAll1 hc1 hl
        simp only [genWt5Split1Lo, hb, ↓reduceIte, List.mem_flatMap]
        exact ⟨l, hl_mem, List.mem_map.mpr ⟨r, hr_mem, rfl⟩⟩
    · by_cases hc2 : l.leafCount = 2
      · refine Or.inr (Or.inr (Or.inl ?_))
        have hrl : r.leafCount = 3 := by omega
        simp only [genWt5Split2, hb, ↓reduceIte, List.mem_flatMap]
        refine ⟨l, mem_genAll2 hc2 hl, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
        rw [subWt_wtVec_mul]
        exact mem_genWt3 hrl (Or.inl rfl)
      · by_cases hc3 : l.leafCount = 3
        · refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
          have hrl : r.leafCount = 2 := by omega
          simp only [genWt5Split3, hb, ↓reduceIte, List.mem_flatMap]
          refine ⟨r, mem_genAll2 hrl (Or.inl rfl), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
          rw [addWt_wtVec_mul]
          exact mem_genWt3 hc3 hl
        · refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
          have hll : l.leafCount = 4 := by omega
          have hrl : r.leafCount = 1 := by omega
          simp only [genWt5Split4, hb, ↓reduceIte, List.mem_flatMap]
          refine ⟨r, mem_genAll1 hrl (Or.inl rfl), List.mem_map.mpr ⟨l, ?_, rfl⟩⟩
          rw [addWt_wtVec_mul]
          exact mem_genWt4 hll hl

/-! ### Bounded-Domain (`≤ 185`) Exhaustive Countermodel Checks -/

private def allKilled (ts : List (BinTerm (Fin 3))) : Bool :=
  ts.all killedBySixModels

private theorem allKilled_L2 : allKilled (genWt2 true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L3 : allKilled (genWt3 true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L4 : allKilled (genWt4 true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L5_1a : allKilled (genWt5Split1Lo true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L5_1b : allKilled (genWt5Split1Hi true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L5_2 : allKilled (genWt5Split2 true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L5_3 : allKilled (genWt5Split3 true ⟨0, 0, 0⟩) = true := by decide
private theorem allKilled_L5_4 : allKilled (genWt5Split4 true ⟨0, 0, 0⟩) = true := by decide

private def chunk6_15_1a : List (BinTerm (Fin 3)) :=
  (genWt5Split1Lo false ⟨1, 0, 0⟩).map (.mul (.var 0))
private def chunk6_15_1b : List (BinTerm (Fin 3)) :=
  (genWt5Split1Hi false ⟨1, 0, 0⟩).map (.mul (.var 0))
private def chunk6_15_2 : List (BinTerm (Fin 3)) :=
  (genWt5Split2 false ⟨1, 0, 0⟩).map (.mul (.var 0))
private def chunk6_15_3 : List (BinTerm (Fin 3)) :=
  (genWt5Split3 false ⟨1, 0, 0⟩).map (.mul (.var 0))
private def chunk6_15_4 : List (BinTerm (Fin 3)) :=
  (genWt5Split4 false ⟨1, 0, 0⟩).map (.mul (.var 0))

private def chunk6_24a : List (BinTerm (Fin 3)) :=
  (genAll2Lo true).flatMap fun a ↦ (genWt4 false (wtVec a)).map (.mul a)
private def chunk6_24b : List (BinTerm (Fin 3)) :=
  (genAll2Hi true).flatMap fun a ↦ (genWt4 false (wtVec a)).map (.mul a)

private def chunk6_33 : List (BinTerm (Fin 3)) :=
  (genAll3 true).flatMap fun a ↦ (genWt3 false (wtVec a)).map (.mul a)

private def chunk6_42a : List (BinTerm (Fin 3)) :=
  (genAll2Lo false).flatMap fun b ↦ (genWt4 true (wtVec b)).map (·.mul b)
private def chunk6_42b : List (BinTerm (Fin 3)) :=
  (genAll2Hi false).flatMap fun b ↦ (genWt4 true (wtVec b)).map (·.mul b)

private def chunk6_51_1a : List (BinTerm (Fin 3)) :=
  leavesLo.flatMap fun b ↦ (genWt5Split1Lo true (wtVec b)).map (·.mul b)
private def chunk6_51_1b : List (BinTerm (Fin 3)) :=
  leavesHi.flatMap fun b ↦ (genWt5Split1Lo true (wtVec b)).map (·.mul b)
private def chunk6_51_1c : List (BinTerm (Fin 3)) :=
  (genAll1 false).flatMap fun b ↦ (genWt5Split1Hi true (wtVec b)).map (·.mul b)
private def chunk6_51_2 : List (BinTerm (Fin 3)) :=
  (genAll1 false).flatMap fun b ↦ (genWt5Split2 true (wtVec b)).map (·.mul b)
private def chunk6_51_3 : List (BinTerm (Fin 3)) :=
  (genAll1 false).flatMap fun b ↦ (genWt5Split3 true (wtVec b)).map (·.mul b)
private def chunk6_51_4 : List (BinTerm (Fin 3)) :=
  (genAll1 false).flatMap fun b ↦ (genWt5Split4 true (wtVec b)).map (·.mul b)

private theorem allKilled_6_15_1a : allKilled chunk6_15_1a = true := by decide
private theorem allKilled_6_15_1b : allKilled chunk6_15_1b = true := by decide
private theorem allKilled_6_15_2 : allKilled chunk6_15_2 = true := by decide
private theorem allKilled_6_15_3 : allKilled chunk6_15_3 = true := by decide
private theorem allKilled_6_15_4 : allKilled chunk6_15_4 = true := by decide
private theorem allKilled_6_24a : allKilled chunk6_24a = true := by decide
private theorem allKilled_6_24b : allKilled chunk6_24b = true := by decide
private theorem allKilled_6_33 : allKilled chunk6_33 = true := by decide
private theorem allKilled_6_42a : allKilled chunk6_42a = true := by decide
private theorem allKilled_6_42b : allKilled chunk6_42b = true := by decide
private theorem allKilled_6_51_1a : allKilled chunk6_51_1a = true := by decide
private theorem allKilled_6_51_1b : allKilled chunk6_51_1b = true := by decide
private theorem allKilled_6_51_1c : allKilled chunk6_51_1c = true := by decide
private theorem allKilled_6_51_2 : allKilled chunk6_51_2 = true := by decide
private theorem allKilled_6_51_3 : allKilled chunk6_51_3 = true := by decide
private theorem allKilled_6_51_4 : allKilled chunk6_51_4 = true := by decide

private theorem killed_of_mem_allKilled {ts : List (BinTerm (Fin 3))} {t : BinTerm (Fin 3)}
    (hall : allKilled ts = true) (hmem : t ∈ ts) : killedBySixModels t = true := by
  rw [allKilled, List.all_eq_true] at hall
  exact hall t hmem

private theorem killedBySixModels_of_balanced {t : BinTerm (Fin 3)}
    (hL : t.leafCount ≤ 6) (hleft : t.leftmostLeaf = some 0)
    (hwt : wtVec t = ⟨0, 0, 0⟩) :
    killedBySixModels t = true := by
  have h1 : 1 ≤ t.leafCount := t.one_le_leafCount
  have hne1 : t.leafCount ≠ 1 := by
    intro hc1
    cases t with
    | zero => simp at hleft
    | var a =>
      simp only [BinTerm.leftmostLeaf_var, Option.some.injEq] at hleft
      subst hleft
      simp [wtVec] at hwt
    | mul l r =>
      have := l.one_le_leafCount
      have := r.one_le_leafCount
      simp only [BinTerm.leafCount_mul] at hc1
      omega
  have hcases : t.leafCount = 2 ∨ t.leafCount = 3 ∨ t.leafCount = 4 ∨
      t.leafCount = 5 ∨ t.leafCount = 6 := by omega
  rcases hcases with hc2 | hc3 | hc4 | hc5 | hc6
  · exact killed_of_mem_allKilled allKilled_L2 (hwt ▸ mem_genWt2 hc2 (Or.inr hleft))
  · exact killed_of_mem_allKilled allKilled_L3 (hwt ▸ mem_genWt3 hc3 (Or.inr hleft))
  · exact killed_of_mem_allKilled allKilled_L4 (hwt ▸ mem_genWt4 hc4 (Or.inr hleft))
  · rcases mem_genWt5Splits hc5 (Or.inr hleft) with m1a | m1b | m2 | m3 | m4
    · exact killed_of_mem_allKilled allKilled_L5_1a (hwt ▸ m1a)
    · exact killed_of_mem_allKilled allKilled_L5_1b (hwt ▸ m1b)
    · exact killed_of_mem_allKilled allKilled_L5_2 (hwt ▸ m2)
    · exact killed_of_mem_allKilled allKilled_L5_3 (hwt ▸ m3)
    · exact killed_of_mem_allKilled allKilled_L5_4 (hwt ▸ m4)
  · cases t with
    | zero => cases hc6
    | var _ => cases hc6
    | mul l r =>
      have hl1 := l.one_le_leafCount
      have hr1 := r.one_le_leafCount
      simp only [BinTerm.leafCount_mul] at hc6
      have hlr_wt : wtVec l = wtVec r := by
        simp only [wtVec, subWt, Wt3.mk.injEq] at hwt
        ext <;> omega
      by_cases hk1 : l.leafCount = 1
      · have hr5 : r.leafCount = 5 := by omega
        have hl_eq : l = .var 0 := by
          cases l with
          | zero => simp at hleft
          | var a =>
            simp only [BinTerm.leftmostLeaf_mul, BinTerm.leftmostLeaf_var,
              Option.some.injEq] at hleft
            exact congrArg BinTerm.var hleft
          | mul a b =>
            have := a.one_le_leafCount
            have := b.one_le_leafCount
            simp only [BinTerm.leafCount_mul] at hk1
            omega
        subst hl_eq
        have hr_wt : wtVec r = ⟨1, 0, 0⟩ := by simpa [wtVec] using hlr_wt.symm
        rcases mem_genWt5Splits hr5 (Or.inl rfl) with m1a | m1b | m2 | m3 | m4
        · exact killed_of_mem_allKilled allKilled_6_15_1a (List.mem_map.mpr ⟨r, hr_wt ▸ m1a, rfl⟩)
        · exact killed_of_mem_allKilled allKilled_6_15_1b (List.mem_map.mpr ⟨r, hr_wt ▸ m1b, rfl⟩)
        · exact killed_of_mem_allKilled allKilled_6_15_2 (List.mem_map.mpr ⟨r, hr_wt ▸ m2, rfl⟩)
        · exact killed_of_mem_allKilled allKilled_6_15_3 (List.mem_map.mpr ⟨r, hr_wt ▸ m3, rfl⟩)
        · exact killed_of_mem_allKilled allKilled_6_15_4 (List.mem_map.mpr ⟨r, hr_wt ▸ m4, rfl⟩)
      · by_cases hk2 : l.leafCount = 2
        · have hr4 : r.leafCount = 4 := by omega
          rcases mem_genAll2_splits hk2 (Or.inr hleft) with hlo | hhi
          · refine killed_of_mem_allKilled allKilled_6_24a
              (List.mem_flatMap.mpr ⟨l, hlo, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩)
            exact hlr_wt ▸ mem_genWt4 hr4 (Or.inl rfl)
          · refine killed_of_mem_allKilled allKilled_6_24b
              (List.mem_flatMap.mpr ⟨l, hhi, List.mem_map.mpr ⟨r, ?_, rfl⟩⟩)
            exact hlr_wt ▸ mem_genWt4 hr4 (Or.inl rfl)
        · by_cases hk3 : l.leafCount = 3
          · have hr3 : r.leafCount = 3 := by omega
            refine killed_of_mem_allKilled allKilled_6_33 (List.mem_flatMap.mpr ⟨l,
              mem_genAll3 hk3 (Or.inr hleft), List.mem_map.mpr ⟨r, ?_, rfl⟩⟩)
            exact hlr_wt ▸ mem_genWt3 hr3 (Or.inl rfl)
          · by_cases hk4 : l.leafCount = 4
            · have hr2 : r.leafCount = 2 := by omega
              rcases mem_genAll2_splits hr2 (Or.inl rfl) with hlo | hhi
              · refine killed_of_mem_allKilled allKilled_6_42a
                  (List.mem_flatMap.mpr ⟨r, hlo, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩)
                exact hlr_wt.symm ▸ mem_genWt4 hk4 (Or.inr hleft)
              · refine killed_of_mem_allKilled allKilled_6_42b
                  (List.mem_flatMap.mpr ⟨r, hhi, List.mem_map.mpr ⟨l, ?_, rfl⟩⟩)
                exact hlr_wt.symm ▸ mem_genWt4 hk4 (Or.inr hleft)
            · have hl5 : l.leafCount = 5 := by omega
              have hr1' : r.leafCount = 1 := by omega
              have hr_mem : r ∈ genAll1 false := mem_genAll1 hr1' (Or.inl rfl)
              rcases mem_genWt5Splits hl5 (Or.inr hleft) with m1a | m1b | m2 | m3 | m4
              · rcases mem_leavesLo_or_Hi hr1' with hlo | hhi
                · exact killed_of_mem_allKilled allKilled_6_51_1a
                    (List.mem_flatMap.mpr ⟨r, hlo, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m1a, rfl⟩⟩)
                · exact killed_of_mem_allKilled allKilled_6_51_1b
                    (List.mem_flatMap.mpr ⟨r, hhi, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m1a, rfl⟩⟩)
              · exact killed_of_mem_allKilled allKilled_6_51_1c
                  (List.mem_flatMap.mpr ⟨r, hr_mem, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m1b, rfl⟩⟩)
              · exact killed_of_mem_allKilled allKilled_6_51_2
                  (List.mem_flatMap.mpr ⟨r, hr_mem, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m2, rfl⟩⟩)
              · exact killed_of_mem_allKilled allKilled_6_51_3
                  (List.mem_flatMap.mpr ⟨r, hr_mem, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m3, rfl⟩⟩)
              · exact killed_of_mem_allKilled allKilled_6_51_4
                  (List.mem_flatMap.mpr ⟨r, hr_mem, List.mem_map.mpr ⟨l, hlr_wt.symm ▸ m4, rfl⟩⟩)

/-! ### Exhaustive Minimality and 14-Symbol Optimality -/

universe u v

private theorem hasFiniteCountermodel_of_fin3_leaf {e : Language.bch.FinEquation}
    {lhs rhs : BinTerm (Fin 3)}
    (hLeaf : lhs.leafCount + rhs.leafCount ≤ 7)
    (hWt : ∀ j : Fin 3, lhs.signedWeight j = rhs.signedWeight j)
    (hEquiv : ∀ (M : Type) [Language.bch.Structure M],
      SatisfiesEquation M e.2.1 e.2.2 ↔ SatisfiesEquation M lhs.toTerm rhs.toTerm)
    (hrhs : rhs = .zero ∨ ∃ r : Fin 3, rhs = .var r) :
    HasFiniteCountermodel.{0} e := by
  have hL6 : lhs.leafCount ≤ 6 := by
    rcases hrhs with rfl | ⟨r, rfl⟩
    · simp only [BinTerm.leafCount_zero] at hLeaf; omega
    · simp only [BinTerm.leafCount_var] at hLeaf; omega
  by_cases hlm : lhs.leftmostLeaf = rhs.leftmostLeaf
  · rw [hasFiniteCountermodel_iff]
    refine Or.inr ⟨LeftProjAlg, inferInstance, LeftProjAlg.instStructure, ?_,
      LeftProjAlg.not_models_bch⟩
    rw [candidateHybridQuasivariety_models_iff]
    exact ⟨(hEquiv LeftProjAlg).mpr (leftProjAlg_satisfies_of_leftmostLeaf_eq hlm),
      LeftProjAlg.b2_holds⟩
  · rcases hrhs with rfl | ⟨r, rfl⟩
    · cases hm : lhs.leftmostLeaf with
      | none => exact False.elim (hlm hm)
      | some a₀ =>
        let σ : Fin 3 ≃ Fin 3 := Equiv.swap a₀ 0
        let t' : BinTerm (Fin 3) := lhs.map σ
        have ht'_L : t'.leafCount ≤ 6 := by simpa [t'] using hL6
        have ht'_left : t'.leftmostLeaf = some 0 := by
          simp [t', hm, σ]
        have ht'_wt : wtVec t' = ⟨0, 0, 0⟩ := by
          rw [wtVec_eq]
          have hw0 : ∀ j : Fin 3, t'.signedWeight j = 0 := by
            intro j
            have hj : σ (σ j) = j := Equiv.swap_apply_self a₀ 0 j
            rw [← hj]
            have hinj : ∀ x ∈ lhs.varsFinset, σ x = σ (σ j) → x = σ j :=
              fun _ _ h ↦ σ.injective h
            rw [BinTerm.signedWeight_map_of_injOn hinj, hWt (σ j), BinTerm.signedWeight_zero]
          simp [hw0]
        have hEquiv' : ∀ (M : Type) [Language.bch.Structure M],
            SatisfiesEquation M e.2.1 e.2.2 ↔
              SatisfiesEquation M t'.toTerm bchTermZero := by
          intro M _
          rw [hEquiv M, satisfiesEquation_iff, satisfiesEquation_iff]
          constructor
          · intro h v
            have hv := h (v ∘ σ)
            simpa [t'] using hv
          · intro h v
            have hv := h (v ∘ σ)
            have hcomp : (v ∘ σ) ∘ σ = v := by
              funext x
              simp [Function.comp, σ]
            simpa [t', hcomp] using hv
        exact hasFiniteCountermodel_zero_of_killedBySixModels.{0} hEquiv'
          (killedBySixModels_of_balanced ht'_L ht'_left ht'_wt)
    · rw [hasFiniteCountermodel_iff]
      refine Or.inl ⟨TwoElemBoolBCH, inferInstance, TwoElemBoolBCH.instBCHAlgebra, ?_⟩
      let _ : Language.bch.Structure TwoElemBoolBCH := BCHAlgebra.toBchStructure TwoElemBoolBCH
      rw [hEquiv TwoElemBoolBCH]
      exact twoElemBoolBCH_not_satisfies_var_of_leftmostLeaf_ne hlm

/-- Every finitary equation `e : FirstOrder.Language.bch.FinEquation` of strictly fewer than `14`
symbols (`≤ 12` symbols) either fails in a finite `BCHAlgebra` `M : Type u` (unsoundness) or holds
alongside `(A3)` in a finite non-BCH structure `M : Type u` of type `(2, 0)` (incompleteness). -/
theorem exists_finite_countermodel_of_lt_fourteen (e : Language.bch.FinEquation)
    (hSym : finEqSymbolCount e < 14) :
    HasFiniteCountermodel.{u} e := by
  refine HasFiniteCountermodel.of_zero.{u} ?_
  have hL : finEqLeafCount e ≤ 7 := by
    rw [finEqLeafCount_def, ← eqSymbolCount_le_twelve_iff_leafCount_le_seven,
      ← eqSymbolCount_lt_fourteen_iff, ← finEqSymbolCount_def]
    exact hSym
  by_cases hZ : @SatisfiesEquation Language.bch (ZMod 8) zmod8BchStructure (Fin e.1) e.2.1 e.2.2
  · rcases threeVar_reduction_of_zmod8_sound e hL hZ with ⟨lhs, rhs, hLL, hLR, hWt, hEq⟩
    have hSum : lhs.leafCount + rhs.leafCount ≤ 7 := by
      rw [hLL, hLR, ← eqLeafCount_def, ← finEqLeafCount_def]
      exact hL
    cases rhs with
    | zero =>
      exact hasFiniteCountermodel_of_fin3_leaf hSum hWt (fun M _ ↦ hEq M) (Or.inl rfl)
    | var r =>
      exact hasFiniteCountermodel_of_fin3_leaf hSum hWt (fun M _ ↦ hEq M) (Or.inr ⟨r, rfl⟩)
    | mul r₁ r₂ =>
      cases lhs with
      | zero =>
        have hSymEq : ∀ (M : Type) [Language.bch.Structure M],
            SatisfiesEquation M e.2.1 e.2.2 ↔
              SatisfiesEquation M (BinTerm.mul r₁ r₂).toTerm BinTerm.zero.toTerm := by
          intro M _
          rw [hEq M, satisfiesEquation_iff, satisfiesEquation_iff]
          exact ⟨fun h v ↦ (h v).symm, fun h v ↦ (h v).symm⟩
        exact hasFiniteCountermodel_of_fin3_leaf (by omega) (fun j ↦ (hWt j).symm)
          hSymEq (Or.inl rfl)
      | var r =>
        have hSymEq : ∀ (M : Type) [Language.bch.Structure M],
            SatisfiesEquation M e.2.1 e.2.2 ↔
              SatisfiesEquation M (BinTerm.mul r₁ r₂).toTerm (BinTerm.var r).toTerm := by
          intro M _
          rw [hEq M, satisfiesEquation_iff, satisfiesEquation_iff]
          exact ⟨fun h v ↦ (h v).symm, fun h v ↦ (h v).symm⟩
        exact hasFiniteCountermodel_of_fin3_leaf (by omega) (fun j ↦ (hWt j).symm)
          hSymEq (Or.inr ⟨r, rfl⟩)
      | mul l₁ l₂ =>
        rw [hasFiniteCountermodel_iff]
        refine Or.inr ⟨ConstOneAlg, inferInstance, ConstOneAlg.instStructure, ?_,
          ConstOneAlg.not_models_bch⟩
        rw [candidateHybridQuasivariety_models_iff]
        exact ⟨(hEq ConstOneAlg).mpr (constOneAlg_satisfies_mul_mul l₁ l₂ r₁ r₂),
          ConstOneAlg.b2_holds⟩
  · rw [hasFiniteCountermodel_iff]
    refine Or.inl ⟨ZMod 8, inferInstance, BCHAlgebra.ofAddCommGroup (ZMod 8), ?_⟩
    rwa [← zmod8BchStructure_def]

/-- No finitary equation `e` over `FirstOrder.Language.bch` with strictly fewer than `14` symbols
(`finEqSymbolCount e < 14`, equivalently `≤ 12` symbols) defines the class of BCH-algebras when
paired with the standard antisymmetry quasi-identity `(A3)`. -/
theorem not_axiomatizes_bch_of_symbolCount_lt_fourteen (e : Language.bch.FinEquation)
    (hSym : finEqSymbolCount e < 14) :
    ¬ (∀ (M : Type u) [Language.bch.Structure M],
        (candidateHybridQuasivariety e).Models M ↔ bchQuasivariety.Models M) := by
  intro hAx
  have hcm := exists_finite_countermodel_of_lt_fourteen.{u} e hSym
  rw [hasFiniteCountermodel_iff] at hcm
  rcases hcm with ⟨M, _, A, hNotSat⟩ | ⟨M, _, S, hCand, hNotBch⟩
  · let _ : Language.bch.Structure M := @BCHAlgebra.toBchStructure M A
    have hBch : bchQuasivariety.Models M := @BCHAlgebra.models_bchQuasivariety M A
    have hModelsCand : (candidateHybridQuasivariety e).Models M := (hAx M).mpr hBch
    rw [candidateHybridQuasivariety_models_iff] at hModelsCand
    exact hNotSat hModelsCand.1
  · let _ : Language.bch.Structure M := S
    exact hNotBch ((hAx M).mp hCand)

private theorem exists_finEquation_equiv {α : Type v} (lhs rhs : Language.bch.Term α) :
    ∃ e : Language.bch.FinEquation,
      finEqSymbolCount e = eqSymbolCount lhs rhs ∧
      ∀ (M : Type u) [Language.bch.Structure M],
        SatisfiesEquation M e.2.1 e.2.2 ↔ SatisfiesEquation M lhs rhs := by
  classical
  let l0 := BinTerm.ofTerm lhs
  let r0 := BinTerm.ofTerm rhs
  let S : Finset α := l0.varsFinset ∪ r0.varsFinset
  let l : List α := S.toList
  let f : α → Fin (l.length + 1) := fun a ↦
    if ha : a ∈ l then ⟨l.idxOf a, Nat.lt_succ_of_lt (List.idxOf_lt_length_of_mem ha)⟩
    else Fin.last l.length
  refine ⟨⟨l.length + 1, (l0.map f).toTerm, (r0.map f).toTerm⟩, ?_, ?_⟩
  · simp [finEqSymbolCount_def, eqSymbolCount_def, termSymbolCount_def,
      termLeafCount_def, termOpCount_def, l0, r0]
  · intro M _
    rw [satisfiesEquation_iff, satisfiesEquation_iff]
    let z0 : M := Structure.funMap (L := Language.bch) bchZeroFunc Fin.elim0
    let mOp : M → M → M := fun x y ↦ Structure.funMap (L := Language.bch) bchMulFunc ![x, y]
    constructor
    · intro h v
      let w : Fin (l.length + 1) → M := fun j ↦
        match l[j.1]? with
        | some a => v a
        | none => z0
      have hwf : ∀ a ∈ S, w (f a) = v a := by
        intro a ha
        have hal : a ∈ l := Finset.mem_toList.mpr ha
        have hlt : l.idxOf a < l.length := List.idxOf_lt_length_of_mem hal
        have hget : l[l.idxOf a]? = some a := by
          rw [List.getElem?_eq_getElem hlt]
          exact congrArg some (List.getElem_idxOf hlt)
        simp [w, f, hal, hget]
      have hw := h w
      rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm, BinTerm.eval_map, BinTerm.eval_map] at hw
      rw [BinTerm.realize_eq_eval_ofTerm, BinTerm.realize_eq_eval_ofTerm]
      change BinTerm.eval z0 mOp v l0 = BinTerm.eval z0 mOp v r0
      rw [BinTerm.eval_congr_vars z0 mOp (fun a ha ↦ (hwf a (Finset.mem_union_left _ ha)).symm),
        BinTerm.eval_congr_vars z0 mOp (fun a ha ↦ (hwf a (Finset.mem_union_right _ ha)).symm)]
      exact hw
    · intro h w
      have hw := h (w ∘ f)
      rw [BinTerm.realize_eq_eval_ofTerm, BinTerm.realize_eq_eval_ofTerm] at hw
      rw [BinTerm.realize_toTerm, BinTerm.realize_toTerm, BinTerm.eval_map, BinTerm.eval_map]
      exact hw

/-- Arbitrary-alphabet strict minimality: for any variable type `α` and any equation `lhs ≈ rhs`
over `FirstOrder.Language.bch` with `eqSymbolCount lhs rhs < 14` (`≤ 12` symbols), pairing
`lhs ≈ rhs` with the antisymmetry quasi-identity `(A3)` does not axiomatize BCH-algebras. -/
theorem not_axiomatizes_bch_of_eqSymbolCount_lt_fourteen {α : Type v}
    (lhs rhs : Language.bch.Term α) (hSym : eqSymbolCount lhs rhs < 14) :
    ¬ (∀ (M : Type u) [Language.bch.Structure M],
        (SatisfiesEquation M lhs rhs ∧ bchB2Quasi.Holds M) ↔ bchQuasivariety.Models M) := by
  intro hAx
  rcases exists_finEquation_equiv.{u, v} lhs rhs with ⟨e, heSym, heEq⟩
  refine not_axiomatizes_bch_of_symbolCount_lt_fourteen.{u} e (heSym.symm ▸ hSym) fun M _ ↦ ?_
  rw [candidateHybridQuasivariety_models_iff, heEq M]
  exact hAx M

/-- `14` is the least (`IsLeast`) symbol count among all finitary equations
`e : FirstOrder.Language.bch.FinEquation` whose hybrid quasivariety `candidateHybridQuasivariety e`
(`{e, A3}`) defines the class of BCH-algebras. -/
theorem isLeast_hybrid_basis_symbolCount :
    IsLeast
      {k : ℕ | ∃ e : Language.bch.FinEquation,
        finEqSymbolCount e = k ∧
        ∀ (M : Type u) [Language.bch.Structure M],
          (candidateHybridQuasivariety e).Models M ↔ bchQuasivariety.Models M}
      14 := by
  refine ⟨⟨axiomGEq, finEqSymbolCount_axiomGEq.2.2,
    fun M _ ↦ candidateHybridQuasivariety_axiomGEq_models_iff M⟩, ?_⟩
  rintro k ⟨e, rfl, hAx⟩
  by_contra hlt
  exact not_axiomatizes_bch_of_symbolCount_lt_fourteen.{u} e (Nat.lt_of_not_ge hlt) hAx

end Papers.arxiv_2603_29137

end
