module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Volkan Yildiz, "Translation Monoids and
   Recursive Evaluation in Finite Binary Algebras", arXiv:2604.01486,
   https://arxiv.org/abs/2604.01486v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_01486.Defs

import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases

/-!
# Concrete Examples: Two-Element NAND Algebra and Non-Determination by Rank

This module formalizes the two worked examples of Volkan Yildiz's *Translation Monoids and
Recursive Evaluation in Finite Binary Algebras* (`arXiv:2604.01486v1`):

1. **Two-element NAND algebra (`NandAlg`)**:
   - The `2`-element binary algebra `{0, 1}` ordered by `0 < 1` with NAND multiplication.
   - Explicit evaluation words `evalWord` and bracketing-evaluation arrays `bracketingEvalArray`
     for the two ternary bracketings `nandT1` (`x₁ ★ (x₂ ★ x₃)`) and `nandT2`
     (`(x₁ ★ x₂) ★ x₃`), showing `w_{t₁} = [1, 1, 1, 1, 0, 0, 0, 1]` and
     `w_{t₂} = [1, 0, 1, 0, 1, 0, 1, 1]`.
   - Subterm occurrences `nandP1`, `nandP2` for `u = x₂` with external assignment
     `x₁ = 0, x₃ = 1`, verifying `contextMap nandP1 nandExt1 = L_0 * R_1` (constant `1`),
     `contextMap nandP2 nandExt2 = R_1 * L_0` (constant `0`), `subtermEvalWord = [0, 1]`,
     and the recursive blocks `evalBlock` (`[1, 1]` and `[0, 0]`).
2. **Three-element counterexample (`ThreeAlg`)**:
   - A `3`-element binary algebra whose translation monoid `translationMonoid ThreeAlg` has
     cardinality `7`.
   - Exact characterization of the `7` elements of `translationMonoid ThreeAlg` and its `4`
     Green's $\mathcal{J}$-classes (`Semigroup.greenJClass`): `{1}` (rank `3`),
     `{(1,1,1), (0,0,0)}` (rank `1`), `{(1,0,0), (0,1,1)}` (rank `2`), and
     `{(1,1,0), (0,0,1)}` (rank `2`).
   - Headline counterexample `exists_same_rank_not_greenJ` showing that equal rank does not
     determine the $\mathcal{J}$-class in `translationMonoid A` in general.

## Main declarations

- `NandAlg`, `nandT1`, `nandT2`, `eq_nandT1_or_nandT2`, `nand_evalWord_t1`, `nand_evalWord_t2`,
  `nand_bracketingEvalArray_t1`, `nand_bracketingEvalArray_t2`, `nandP1`, `nandP2`,
  `nand_contextMap_p1`, `nand_contextMap_p2`, `nand_evalBlock_p1`, `nand_evalBlock_p2`.
- `ThreeAlg`, `threeMap`, `mem_translationMonoid_threeAlg_iff`,
  `card_translationMonoid_threeAlg`, `threeAlg_greenJClass_one`, `threeAlg_greenJClass_111`,
  `threeAlg_greenJClass_100`, `threeAlg_greenJClass_110`, `threeAlg_same_rank_not_greenJ`,
  `exists_same_rank_not_greenJ`.

## Source correspondence

- `MonoidCatalan.tex` (`arXiv:2604.01486v1`):
  - Example 1 (lines 279–412): `NandAlg`, `nandT1`, `nandT2`, `eq_nandT1_or_nandT2`,
    `nand_evalWord_t1`, `nand_evalWord_t2`, `nand_contextMap_p1`, `nand_contextMap_p2`,
    `nand_evalBlock_p1`, `nand_evalBlock_p2`.
  - Example `\label{ex:rank-not-J}` (lines 816–858): `ThreeAlg`,
    `mem_translationMonoid_threeAlg_iff`, `card_translationMonoid_threeAlg`,
    `threeAlg_greenJClass_one`, `threeAlg_greenJClass_111`, `threeAlg_greenJClass_100`,
    `threeAlg_greenJClass_110`, `exists_same_rank_not_greenJ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2604_01486

open scoped BinaryTree

/-! ### 1. Example 1: Two-Element NAND Algebra -/

/-- Underlying `2`-element carrier `{0, 1}` for the NAND algebra example. -/
@[ext]
structure NandAlg where
  /-- Element value in `Fin 2`. -/
  val : Fin 2
  deriving DecidableEq

/-- Equivalence from `Fin 2` to `NandAlg`. -/
@[expose] def fin2EquivNandAlg : Fin 2 ≃ NandAlg where
  toFun := NandAlg.mk
  invFun := NandAlg.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `NandAlg` transferred from `Fin 2`. -/
instance instFintypeNandAlg : Fintype NandAlg :=
  Fintype.ofEquiv (Fin 2) fin2EquivNandAlg

/-- `LinearOrder` instance on `NandAlg` lifted from `Fin 2` (`0 < 1`). -/
instance instLinearOrderNandAlg : LinearOrder NandAlg :=
  LinearOrder.lift' NandAlg.val fun _ _ h ↦ NandAlg.ext h

/-- Natural number numerals on `NandAlg` modulo `2`. -/
instance instOfNatNandAlg (n : ℕ) : OfNat NandAlg n :=
  ⟨⟨Fin.ofNat 2 n⟩⟩

/-- NAND binary operation on `NandAlg`: `1 ★ 1 = 0` and all other products equal `1`. -/
instance instMulNandAlg : Mul NandAlg where
  mul a b := if a.val = 1 ∧ b.val = 1 then 0 else 1

private lemma nand_cases (x : NandAlg) : x = 0 ∨ x = 1 := by
  rcases x with ⟨v⟩
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Cardinality of `NandAlg` is `2`. -/
theorem card_nandAlg : Fintype.card NandAlg = 2 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

/-- Strict order `0 < 1` in `NandAlg`. -/
theorem nand_zero_lt_one : (0 : NandAlg) < 1 := by
  change (0 : Fin 2) < 1
  decide

/-- Distinctness `0 ≠ 1` in `NandAlg`. -/
theorem nand_zero_ne_one : (0 : NandAlg) ≠ 1 := by
  intro h
  exact absurd (congrArg NandAlg.val h) (by decide)

@[simp]
theorem nand_zero_mul_zero : (0 : NandAlg) * 0 = 1 := rfl

@[simp]
theorem nand_zero_mul_one : (0 : NandAlg) * 1 = 1 := rfl

@[simp]
theorem nand_one_mul_zero : (1 : NandAlg) * 0 = 1 := rfl

@[simp]
theorem nand_one_mul_one : (1 : NandAlg) * 1 = 0 := rfl

/-- Left translation `L_0` on `NandAlg` is constantly `1`. -/
theorem nand_leftTranslation_zero (x : NandAlg) :
    (leftTranslation (0 : NandAlg) : NandAlg → NandAlg) x = 1 := by
  rw [leftTranslation_apply]
  rcases nand_cases x with rfl | rfl <;> rfl

/-- Right translation `R_1` on `NandAlg` maps `0 ↦ 1`. -/
theorem nand_rightTranslation_one_zero :
    (rightTranslation (1 : NandAlg) : NandAlg → NandAlg) 0 = 1 := by
  rw [rightTranslation_apply]
  rfl

/-- Right translation `R_1` on `NandAlg` maps `1 ↦ 0`. -/
theorem nand_rightTranslation_one_one :
    (rightTranslation (1 : NandAlg) : NandAlg → NandAlg) 1 = 0 := by
  rw [rightTranslation_apply]
  rfl

/-- First ternary bracketing `t₁ = x₁ ★ (x₂ ★ x₃)` in `Bracketing 3`. -/
@[expose] def nandT1 : Bracketing 3 :=
  ⟨.nil △ (.nil △ .nil), rfl⟩

/-- Second ternary bracketing `t₂ = (x₁ ★ x₂) ★ x₃` in `Bracketing 3`. -/
@[expose] def nandT2 : Bracketing 3 :=
  ⟨(.nil △ .nil) △ .nil, rfl⟩

/-- The two ternary bracketings `nandT1` and `nandT2` are distinct. -/
theorem nandT1_ne_nandT2 : nandT1 ≠ nandT2 := by
  intro h
  have ht : nandT1.1 = nandT2.1 := congrArg Subtype.val h
  cases ht

/-- Every ternary bracketing in `Bracketing 3` is either `nandT1` or `nandT2`. -/
theorem eq_nandT1_or_nandT2 (t : Bracketing 3) : t = nandT1 ∨ t = nandT2 := by
  rcases t with ⟨tr, htr⟩
  cases tr with
  | nil => simp at htr
  | node _ l r =>
    cases l with
    | nil =>
      cases r with
      | nil =>
        change 1 + 1 = 3 at htr
        omega
      | node _ rl rr =>
        cases rl with
        | node _ rll rlr =>
          have h1 := BinaryTree.numLeaves_pos rll
          have h2 := BinaryTree.numLeaves_pos rlr
          have h3 := BinaryTree.numLeaves_pos rr
          change 1 + ((rll.numLeaves + rlr.numLeaves) + rr.numLeaves) = 3 at htr
          omega
        | nil =>
          cases rr with
          | nil => exact Or.inl rfl
          | node _ rrl rrr =>
            have h1 := BinaryTree.numLeaves_pos rrl
            have h2 := BinaryTree.numLeaves_pos rrr
            change 1 + (1 + (rrl.numLeaves + rrr.numLeaves)) = 3 at htr
            omega
    | node _ ll lr =>
      cases r with
      | node _ rl rr =>
        have h1 := BinaryTree.numLeaves_pos ll
        have h2 := BinaryTree.numLeaves_pos lr
        have h3 := BinaryTree.numLeaves_pos rl
        have h4 := BinaryTree.numLeaves_pos rr
        change (ll.numLeaves + lr.numLeaves) + (rl.numLeaves + rr.numLeaves) = 3 at htr
        omega
      | nil =>
        cases ll with
        | node _ lll llr =>
          have h1 := BinaryTree.numLeaves_pos lll
          have h2 := BinaryTree.numLeaves_pos llr
          have h3 := BinaryTree.numLeaves_pos lr
          change ((lll.numLeaves + llr.numLeaves) + lr.numLeaves) + 1 = 3 at htr
          omega
        | nil =>
          cases lr with
          | nil => exact Or.inr rfl
          | node _ lrl lrr =>
            have h1 := BinaryTree.numLeaves_pos lrl
            have h2 := BinaryTree.numLeaves_pos lrr
            change (1 + (lrl.numLeaves + lrr.numLeaves)) + 1 = 3 at htr
            omega

private def nandTriple (a b c : NandAlg) : Lex (Fin 3 → NandAlg) :=
  toLex fun i ↦ match i.1 with
    | 0 => a
    | 1 => b
    | _ => c

private lemma nandTriple_eq_iff (a b c a' b' c' : NandAlg) :
    nandTriple a b c = nandTriple a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    have hf : ofLex (nandTriple a b c) = ofLex (nandTriple a' b' c') := congrArg ofLex h
    exact ⟨congrFun hf 0, congrFun hf 1, congrFun hf 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

private lemma nandTriple_le_of_lt {a₁ b₁ c₁ a₂ b₂ c₂ : NandAlg}
    (h : a₁.val < a₂.val ∨ (a₁ = a₂ ∧ b₁.val < b₂.val) ∨
      (a₁ = a₂ ∧ b₁ = b₂ ∧ c₁.val < c₂.val)) :
    nandTriple a₁ b₁ c₁ ≤ nandTriple a₂ b₂ c₂ := by
  apply le_of_lt
  rcases h with ha | ⟨rfl, hb⟩ | ⟨rfl, rfl, hc⟩
  · refine ⟨0, fun j hj ↦ False.elim (Fin.not_lt_zero j hj), ha⟩
  · refine ⟨1, fun j hj ↦ ?_, hb⟩
    have hj0 : j = 0 := Fin.ext (Nat.lt_one_iff.mp hj)
    subst hj0
    rfl
  · refine ⟨2, fun j hj ↦ ?_, hc⟩
    fin_cases j
    · rfl
    · rfl
    · exact False.elim (lt_irrefl (2 : Fin 3) hj)

private def nandTriplesList : List (Lex (Fin 3 → NandAlg)) :=
  [nandTriple 0 0 0, nandTriple 0 0 1, nandTriple 0 1 0, nandTriple 0 1 1,
   nandTriple 1 0 0, nandTriple 1 0 1, nandTriple 1 1 0, nandTriple 1 1 1]

private lemma lexTuples_three_nandAlg :
    lexTuples 3 NandAlg = nandTriplesList := by
  have hnodup1 : (lexTuples 3 NandAlg).Nodup := by
    rw [lexTuples_def]
    exact Finset.sort_nodup _ _
  have hnodup2 : nandTriplesList.Nodup := by
    simp only [nandTriplesList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      nandTriple_eq_iff, nand_zero_ne_one, nand_zero_ne_one.symm, and_false, false_and,
      not_false_eq_true, List.nodup_nil, and_self]
  have hmem : ∀ x : Lex (Fin 3 → NandAlg), x ∈ lexTuples 3 NandAlg ↔ x ∈ nandTriplesList := by
    intro x
    simp only [mem_lexTuples, true_iff]
    have hx : x = nandTriple (ofLex x 0) (ofLex x 1) (ofLex x 2) := by
      apply ofLex.injective
      funext i
      fin_cases i <;> rfl
    rw [hx]
    rcases nand_cases (ofLex x 0) with h0 | h0 <;>
      rcases nand_cases (ofLex x 1) with h1 | h1 <;>
      rcases nand_cases (ofLex x 2) with h2 | h2 <;>
      simp [nandTriplesList, h0, h1, h2]
  have hperm : List.Perm (lexTuples 3 NandAlg) nandTriplesList :=
    (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr hmem
  have hp1 : List.Pairwise (· ≤ ·) (lexTuples 3 NandAlg) := by
    rw [lexTuples_def]
    exact Finset.pairwise_sort _ _
  have hp2 : List.Pairwise (· ≤ ·) nandTriplesList := by
    simp only [nandTriplesList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq_or_imp, forall_eq, false_implies, implies_true]
    refine ⟨⟨nandTriple_le_of_lt (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide))⟩,
      ⟨nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide))⟩,
      ⟨nandTriple_le_of_lt (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide))⟩,
      ⟨nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide)),
        nandTriple_le_of_lt (Or.inl (by decide))⟩,
      ⟨nandTriple_le_of_lt (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩))⟩,
      ⟨nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩)),
        nandTriple_le_of_lt (Or.inr (Or.inl ⟨rfl, by decide⟩))⟩,
      nandTriple_le_of_lt (Or.inr (Or.inr ⟨rfl, rfl, by decide⟩))⟩
  exact hperm.eq_of_pairwise' hp1 hp2

private lemma evalBracketing_nandT1 (a b c : NandAlg) :
    evalBracketing nandT1 (ofLex (nandTriple a b c)) = a * (b * c) := by
  rw [evalBracketing_def]
  dsimp only [nandT1]
  simp only [evalTree_node, evalTree_nil]
  rfl

private lemma evalBracketing_nandT2 (a b c : NandAlg) :
    evalBracketing nandT2 (ofLex (nandTriple a b c)) = (a * b) * c := by
  rw [evalBracketing_def]
  dsimp only [nandT2]
  simp only [evalTree_node, evalTree_nil]
  rfl

/-- Bracketing-evaluation entry `bracketingEvalArray NandAlg nandT1` equals
`[1, 1, 1, 1, 0, 0, 0, 1]`. -/
theorem nand_bracketingEvalArray_t1 :
    bracketingEvalArray NandAlg nandT1 = [1, 1, 1, 1, 0, 0, 0, 1] := by
  rw [bracketingEvalArray_def, lexTuples_three_nandAlg]
  dsimp only [nandTriplesList]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_nil]
  simp only [evalBracketing_nandT1, nand_zero_mul_zero, nand_zero_mul_one, nand_one_mul_zero,
    nand_one_mul_one]

/-- Evaluation word `w_{t₁} = [1, 1, 1, 1, 0, 0, 0, 1]` for `t₁ = x₁ ★ (x₂ ★ x₃)` over
`NandAlg`. -/
theorem nand_evalWord_t1 :
    evalWord NandAlg nandT1.1 = [1, 1, 1, 1, 0, 0, 0, 1] := by
  rw [← bracketingEvalArray_eq_evalWord]
  exact nand_bracketingEvalArray_t1

/-- Bracketing-evaluation entry `bracketingEvalArray NandAlg nandT2` equals
`[1, 0, 1, 0, 1, 0, 1, 1]`. -/
theorem nand_bracketingEvalArray_t2 :
    bracketingEvalArray NandAlg nandT2 = [1, 0, 1, 0, 1, 0, 1, 1] := by
  rw [bracketingEvalArray_def, lexTuples_three_nandAlg]
  dsimp only [nandTriplesList]
  rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
    List.map_cons, List.map_cons, List.map_nil]
  simp only [evalBracketing_nandT2, nand_zero_mul_zero, nand_zero_mul_one, nand_one_mul_zero,
    nand_one_mul_one]

/-- Evaluation word `w_{t₂} = [1, 0, 1, 0, 1, 0, 1, 1]` for `t₂ = (x₁ ★ x₂) ★ x₃` over
`NandAlg`. -/
theorem nand_evalWord_t2 :
    evalWord NandAlg nandT2.1 = [1, 0, 1, 0, 1, 0, 1, 1] := by
  rw [← bracketingEvalArray_eq_evalWord]
  exact nand_bracketingEvalArray_t2

/-- The two ternary bracketings induce distinct evaluation words and term operations on
`NandAlg`. -/
theorem nand_evalBracketing_t1_ne_t2 :
    evalBracketing (A := NandAlg) nandT1 ≠ evalBracketing nandT2 := by
  intro h
  have hw : bracketingEvalArray NandAlg nandT1 = bracketingEvalArray NandAlg nandT2 := by
    rw [bracketingEvalArray_def, bracketingEvalArray_def, h]
  rw [nand_bracketingEvalArray_t1, nand_bracketingEvalArray_t2] at hw
  simp only [List.cons.injEq] at hw
  exact nand_zero_ne_one hw.2.1.symm

/-- Subterm occurrence of `u = x₂` inside `nandT1`. -/
@[expose] def nandP1 : SubtermPos nandT1.1 :=
  .right (.left (.here .nil))

/-- Subterm occurrence of `u = x₂` inside `nandT2`. -/
@[expose] def nandP2 : SubtermPos nandT2.1 :=
  .left (.right (.here .nil))

/-- External variable assignment `x₁ = 0, x₃ = 1` for `nandP1`. -/
@[expose] def nandExt1 : SubtermPos.ExtVar nandP1 → NandAlg :=
  fun i ↦ if i.1.1 = 0 then 0 else 1

/-- External variable assignment `x₁ = 0, x₃ = 1` for `nandP2`. -/
@[expose] def nandExt2 : SubtermPos.ExtVar nandP2 → NandAlg :=
  fun i ↦ if i.1.1 = 0 then 0 else 1

private lemma contextMap_t1_u2_apply
    (a : SubtermPos.ExtVar
      (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (.here .nil))) → NandAlg)
    (x : NandAlg) :
    contextMap
        (SubtermPos.right (l := .nil) (SubtermPos.left (r := .nil) (.here .nil))) a x =
      a (SubtermPos.leftSiblingExt (SubtermPos.left (r := .nil) (.here .nil)) ⟨0, by decide⟩) *
        (x * a (SubtermPos.rightExt (l := .nil) (SubtermPos.left (r := .nil) (.here .nil))
          (SubtermPos.rightSiblingExt (SubtermPos.here .nil) ⟨0, by decide⟩))) := by
  rw [contextMap_right, contextMap_left, contextMap_here, evalTree_nil, evalTree_nil]

/-- Context map of `u = x₂` in `t₁ = x₁ ★ (x₂ ★ x₃)` with `x₁ = 0, x₃ = 1` equals
`L_0 * R_1`. -/
theorem nand_contextMap_p1 :
    contextMap nandP1 nandExt1 =
      leftTranslation (0 : NandAlg) * rightTranslation (1 : NandAlg) := by
  funext x
  have h1 := contextMap_t1_u2_apply nandExt1 x
  change contextMap nandP1 nandExt1 x =
    (leftTranslation (0 : NandAlg) : NandAlg → NandAlg)
      ((rightTranslation (1 : NandAlg) : NandAlg → NandAlg) x)
  rw [leftTranslation_apply, rightTranslation_apply]
  exact h1

/-- Context map of `u = x₂` in `t₁` with `x₁ = 0, x₃ = 1` is constantly `1`. -/
theorem nand_contextMap_p1_apply (x : NandAlg) :
    contextMap nandP1 nandExt1 x = 1 := by
  rw [nand_contextMap_p1]
  change (leftTranslation (0 : NandAlg) : NandAlg → NandAlg)
    ((rightTranslation (1 : NandAlg) : NandAlg → NandAlg) x) = 1
  exact nand_leftTranslation_zero _

private lemma contextMap_t2_u2_apply
    (a : SubtermPos.ExtVar
      (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (.here .nil))) → NandAlg)
    (x : NandAlg) :
    contextMap
        (SubtermPos.left (r := .nil) (SubtermPos.right (l := .nil) (.here .nil))) a x =
      (a (SubtermPos.leftExt (r := .nil) (SubtermPos.right (l := .nil) (.here .nil))
        (SubtermPos.leftSiblingExt (SubtermPos.here .nil) ⟨0, by decide⟩)) * x) *
          a (SubtermPos.rightSiblingExt (SubtermPos.right (l := .nil) (.here .nil))
            ⟨0, by decide⟩) := by
  rw [contextMap_left, contextMap_right, contextMap_here, evalTree_nil, evalTree_nil]

/-- Context map of `u = x₂` in `t₂ = (x₁ ★ x₂) ★ x₃` with `x₁ = 0, x₃ = 1` equals
`R_1 * L_0`. -/
theorem nand_contextMap_p2 :
    contextMap nandP2 nandExt2 =
      rightTranslation (1 : NandAlg) * leftTranslation (0 : NandAlg) := by
  funext x
  have h2 := contextMap_t2_u2_apply nandExt2 x
  change contextMap nandP2 nandExt2 x =
    (rightTranslation (1 : NandAlg) : NandAlg → NandAlg)
      ((leftTranslation (0 : NandAlg) : NandAlg → NandAlg) x)
  rw [rightTranslation_apply, leftTranslation_apply]
  exact h2

/-- Context map of `u = x₂` in `t₂` with `x₁ = 0, x₃ = 1` is constantly `0`. -/
theorem nand_contextMap_p2_apply (x : NandAlg) :
    contextMap nandP2 nandExt2 x = 0 := by
  rw [nand_contextMap_p2]
  change (rightTranslation (1 : NandAlg) : NandAlg → NandAlg)
    ((leftTranslation (0 : NandAlg) : NandAlg → NandAlg) x) = 0
  rw [nand_leftTranslation_zero, nand_rightTranslation_one_one]

private def nandSingle (a : NandAlg) : Lex (Fin 1 → NandAlg) :=
  toLex fun _ ↦ a

private lemma nandSingle_eq_iff (a b : NandAlg) :
    nandSingle a = nandSingle b ↔ a = b := by
  constructor
  · intro h
    exact congrFun (congrArg ofLex h) 0
  · rintro rfl
    rfl

private def nandSinglesList : List (Lex (Fin 1 → NandAlg)) :=
  [nandSingle 0, nandSingle 1]

private lemma lexTuples_one_nandAlg :
    lexTuples 1 NandAlg = nandSinglesList := by
  have hnodup1 : (lexTuples 1 NandAlg).Nodup := by
    rw [lexTuples_def]
    exact Finset.sort_nodup _ _
  have hnodup2 : nandSinglesList.Nodup := by
    simp [nandSinglesList, nandSingle_eq_iff, nand_zero_ne_one]
  have hmem : ∀ x : Lex (Fin 1 → NandAlg), x ∈ lexTuples 1 NandAlg ↔ x ∈ nandSinglesList := by
    intro x
    simp only [mem_lexTuples, true_iff]
    have hx : x = nandSingle (ofLex x 0) := by
      apply ofLex.injective
      funext i
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      subst hi
      rfl
    rw [hx]
    rcases nand_cases (ofLex x 0) with h0 | h0 <;> simp [nandSinglesList, h0]
  have hperm : List.Perm (lexTuples 1 NandAlg) nandSinglesList :=
    (List.perm_ext_iff_of_nodup hnodup1 hnodup2).mpr hmem
  have hp1 : List.Pairwise (· ≤ ·) (lexTuples 1 NandAlg) := by
    rw [lexTuples_def]
    exact Finset.pairwise_sort _ _
  have hp2 : List.Pairwise (· ≤ ·) nandSinglesList := by
    simp only [nandSinglesList, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, and_true, forall_eq, false_implies, implies_true]
    apply le_of_lt
    refine ⟨0, fun j hj ↦ False.elim (Fin.not_lt_zero j hj), nand_zero_lt_one⟩
  exact hperm.eq_of_pairwise' hp1 hp2

private lemma evalBracketing_nandNil (a : NandAlg) :
    evalBracketing (⟨.nil, rfl⟩ : Bracketing 1) (ofLex (nandSingle a)) = a := by
  rw [evalBracketing_def, evalTree_nil]
  rfl

private lemma evalWord_nandNil : evalWord NandAlg .nil = [0, 1] := by
  rw [← bracketingEvalArray_eq_evalWord NandAlg (⟨.nil, rfl⟩ : Bracketing 1),
    bracketingEvalArray_def, lexTuples_one_nandAlg]
  dsimp only [nandSinglesList]
  rw [List.map_cons, List.map_cons, List.map_nil, evalBracketing_nandNil,
    evalBracketing_nandNil]

/-- Evaluation word of the subterm occurrence `u = x₂` in `nandT1` is `[0, 1]`. -/
theorem nand_subtermEvalWord_p1 : subtermEvalWord NandAlg nandP1 = [0, 1] := by
  rw [subtermEvalWord_def]
  exact evalWord_nandNil

/-- Evaluation word of the subterm occurrence `u = x₂` in `nandT2` is `[0, 1]`. -/
theorem nand_subtermEvalWord_p2 : subtermEvalWord NandAlg nandP2 = [0, 1] := by
  rw [subtermEvalWord_def]
  exact evalWord_nandNil

/-- Recursive block of `w_{t₁}` at `u = x₂` under `x₁ = 0, x₃ = 1` is `[1, 1]`. -/
theorem nand_evalBlock_p1 : evalBlock NandAlg nandP1 nandExt1 = [1, 1] := by
  rw [evalBlock_eq_map_subtermEvalWord, nand_subtermEvalWord_p1]
  simp [nand_contextMap_p1_apply]

/-- Recursive block of `w_{t₂}` at `u = x₂` under `x₁ = 0, x₃ = 1` is `[0, 0]`. -/
theorem nand_evalBlock_p2 : evalBlock NandAlg nandP2 nandExt2 = [0, 0] := by
  rw [evalBlock_eq_map_subtermEvalWord, nand_subtermEvalWord_p2]
  simp [nand_contextMap_p2_apply]

/-! ### 2. Example 2: Three-Element Algebra Where Rank ≠ `GreenJ` -/

/-- Underlying `3`-element carrier `{0, 1, 2}` for the rank-vs-`GreenJ` counterexample. -/
@[ext]
structure ThreeAlg where
  /-- Element value in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Equivalence from `Fin 3` to `ThreeAlg`. -/
@[expose] def fin3EquivThreeAlg : Fin 3 ≃ ThreeAlg where
  toFun := ThreeAlg.mk
  invFun := ThreeAlg.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Fintype` instance on `ThreeAlg` transferred from `Fin 3`. -/
instance instFintypeThreeAlg : Fintype ThreeAlg :=
  Fintype.ofEquiv (Fin 3) fin3EquivThreeAlg

/-- `LinearOrder` instance on `ThreeAlg` lifted from `Fin 3` (`0 < 1 < 2`). -/
instance instLinearOrderThreeAlg : LinearOrder ThreeAlg :=
  LinearOrder.lift' ThreeAlg.val fun _ _ h ↦ ThreeAlg.ext h

/-- Natural number numerals on `ThreeAlg` modulo `3`. -/
instance instOfNatThreeAlg (n : ℕ) : OfNat ThreeAlg n :=
  ⟨⟨Fin.ofNat 3 n⟩⟩

/-- Binary operation on `ThreeAlg` matching the `3 × 3` Cayley table for the rank-vs-`J`-class
counterexample. -/
instance instMulThreeAlg : Mul ThreeAlg where
  mul a b :=
    match a.val.1, b.val.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | 1, _ => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | _, _ => 2

/-- Cardinality of `ThreeAlg` is `3`. -/
theorem card_threeAlg : Fintype.card ThreeAlg = 3 := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

private lemma three_cases (x : ThreeAlg) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v⟩
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma three_zero_ne_one : (0 : ThreeAlg) ≠ 1 := by
  intro h; exact absurd (congrArg ThreeAlg.val h) (by decide)

private lemma three_zero_ne_two : (0 : ThreeAlg) ≠ 2 := by
  intro h; exact absurd (congrArg ThreeAlg.val h) (by decide)

private lemma three_one_ne_two : (1 : ThreeAlg) ≠ 2 := by
  intro h; exact absurd (congrArg ThreeAlg.val h) (by decide)

/-- Construct an endomorphism of `ThreeAlg` from its tuple of values `(f 0, f 1, f 2)`. -/
@[expose] def threeMap (a b c : ThreeAlg) : Function.End ThreeAlg :=
  fun x ↦ match x.val.1 with
    | 0 => a
    | 1 => b
    | _ => c

@[simp]
theorem threeMap_zero (a b c : ThreeAlg) : threeMap a b c 0 = a := rfl

@[simp]
theorem threeMap_one (a b c : ThreeAlg) : threeMap a b c 1 = b := rfl

@[simp]
theorem threeMap_two (a b c : ThreeAlg) : threeMap a b c 2 = c := rfl

/-- Equality criterion for maps constructed via `threeMap`. -/
theorem threeMap_eq_iff (a b c a' b' c' : ThreeAlg) :
    threeMap a b c = threeMap a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-- The identity map `(0, 1, 2)` in `Function.End ThreeAlg`. -/
theorem threeMap_012_eq_one : threeMap 0 1 2 = (1 : Function.End ThreeAlg) := by
  funext x
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Left translation `L_0 = (1, 0, 0)` on `ThreeAlg`. -/
theorem three_leftTranslation_zero :
    leftTranslation (0 : ThreeAlg) = threeMap 1 0 0 := by
  funext x
  rw [leftTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Left translation `L_1 = (1, 1, 1)` on `ThreeAlg`. -/
theorem three_leftTranslation_one :
    leftTranslation (1 : ThreeAlg) = threeMap 1 1 1 := by
  funext x
  rw [leftTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Left translation `L_2 = (0, 1, 2) = 1` on `ThreeAlg`. -/
theorem three_leftTranslation_two :
    leftTranslation (2 : ThreeAlg) = threeMap 0 1 2 := by
  funext x
  rw [leftTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Right translation `R_0 = (1, 1, 0)` on `ThreeAlg`. -/
theorem three_rightTranslation_zero :
    rightTranslation (0 : ThreeAlg) = threeMap 1 1 0 := by
  funext x
  rw [rightTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Right translation `R_1 = (0, 1, 1)` on `ThreeAlg`. -/
theorem three_rightTranslation_one :
    rightTranslation (1 : ThreeAlg) = threeMap 0 1 1 := by
  funext x
  rw [rightTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

/-- Right translation `R_2 = (0, 1, 2) = 1` on `ThreeAlg`. -/
theorem three_rightTranslation_two :
    rightTranslation (2 : ThreeAlg) = threeMap 0 1 2 := by
  funext x
  rw [rightTranslation_apply]
  rcases three_cases x with rfl | rfl | rfl <;> rfl

private lemma threeMap_mul (a₁ b₁ c₁ a₂ b₂ c₂ : ThreeAlg) :
    threeMap a₁ b₁ c₁ * threeMap a₂ b₂ c₂ =
      threeMap (threeMap a₁ b₁ c₁ a₂) (threeMap a₁ b₁ c₁ b₂) (threeMap a₁ b₁ c₁ c₂) := by
  funext x
  rcases three_cases x with rfl | rfl | rfl <;> rfl

private def threeElements : Set (Function.End ThreeAlg) :=
  {threeMap 0 1 2, threeMap 1 1 1, threeMap 0 0 0, threeMap 1 0 0,
   threeMap 1 1 0, threeMap 0 1 1, threeMap 0 0 1}

private lemma threeElements_mul_closed {f g : Function.End ThreeAlg}
    (hf : f ∈ threeElements) (hg : g ∈ threeElements) :
    f * g ∈ threeElements := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [threeElements, Set.mem_insert_iff, Set.mem_singleton_iff, threeMap_mul,
      threeMap_zero, threeMap_one, threeMap_two, threeMap_eq_iff] <;>
    decide

/-- Exact characterization of the `7` elements of `translationMonoid ThreeAlg`. -/
theorem mem_translationMonoid_threeAlg_iff (f : Function.End ThreeAlg) :
    f ∈ translationMonoid ThreeAlg ↔
      f ∈ ({threeMap 0 1 2, threeMap 1 1 1, threeMap 0 0 0, threeMap 1 0 0,
        threeMap 1 1 0, threeMap 0 1 1, threeMap 0 0 1} : Set (Function.End ThreeAlg)) := by
  constructor
  · intro hf
    rw [translationMonoid_def] at hf
    induction hf using Submonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · rcases three_cases a with rfl | rfl | rfl
        · rw [three_leftTranslation_zero]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · rw [three_leftTranslation_one]; exact Or.inr (Or.inl rfl)
        · rw [three_leftTranslation_two]; exact Or.inl rfl
      · rcases three_cases a with rfl | rfl | rfl
        · rw [three_rightTranslation_zero]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · rw [three_rightTranslation_one]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · rw [three_rightTranslation_two]; exact Or.inl rfl
    | one =>
      rw [← threeMap_012_eq_one]
      exact Or.inl rfl
    | mul x y _ _ hx hy =>
      exact threeElements_mul_closed hx hy
  · intro hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [threeMap_012_eq_one]
      exact (translationMonoid ThreeAlg).one_mem
    · rw [← three_leftTranslation_one]
      exact leftTranslation_mem_translationMonoid 1
    · have h000 : threeMap 0 0 0 =
          leftTranslation (0 : ThreeAlg) * leftTranslation (1 : ThreeAlg) := by
        rw [three_leftTranslation_zero, three_leftTranslation_one, threeMap_mul]
        rfl
      rw [h000]
      exact (translationMonoid ThreeAlg).mul_mem
        (leftTranslation_mem_translationMonoid 0) (leftTranslation_mem_translationMonoid 1)
    · rw [← three_leftTranslation_zero]
      exact leftTranslation_mem_translationMonoid 0
    · rw [← three_rightTranslation_zero]
      exact rightTranslation_mem_translationMonoid 0
    · rw [← three_rightTranslation_one]
      exact rightTranslation_mem_translationMonoid 1
    · have h001 : threeMap 0 0 1 =
          leftTranslation (0 : ThreeAlg) * rightTranslation (0 : ThreeAlg) := by
        rw [three_leftTranslation_zero, three_rightTranslation_zero, threeMap_mul]
        rfl
      rw [h001]
      exact (translationMonoid ThreeAlg).mul_mem
        (leftTranslation_mem_translationMonoid 0) (rightTranslation_mem_translationMonoid 0)

/-- The identity element `(0, 1, 2)` in `translationMonoid ThreeAlg`. -/
@[expose] def threeElem012 : translationMonoid ThreeAlg :=
  ⟨1, (translationMonoid ThreeAlg).one_mem⟩

/-- The constant map `(1, 1, 1)` (`L_1`) in `translationMonoid ThreeAlg`. -/
def threeElem111 : translationMonoid ThreeAlg :=
  ⟨threeMap 1 1 1, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

/-- The constant map `(0, 0, 0)` (`L_0 * L_1`) in `translationMonoid ThreeAlg`. -/
def threeElem000 : translationMonoid ThreeAlg :=
  ⟨threeMap 0 0 0, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

/-- The map `(1, 0, 0)` (`L_0`) in `translationMonoid ThreeAlg`. -/
def threeElem100 : translationMonoid ThreeAlg :=
  ⟨threeMap 1 0 0, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

/-- The map `(1, 1, 0)` (`R_0`) in `translationMonoid ThreeAlg`. -/
def threeElem110 : translationMonoid ThreeAlg :=
  ⟨threeMap 1 1 0, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

/-- The map `(0, 1, 1)` (`R_1`) in `translationMonoid ThreeAlg`. -/
def threeElem011 : translationMonoid ThreeAlg :=
  ⟨threeMap 0 1 1, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

/-- The map `(0, 0, 1)` (`L_0 * R_0`) in `translationMonoid ThreeAlg`. -/
def threeElem001 : translationMonoid ThreeAlg :=
  ⟨threeMap 0 0 1, (mem_translationMonoid_threeAlg_iff _).mpr (by simp)⟩

private lemma three_univ_eq [DecidableEq (translationMonoid ThreeAlg)] :
    (Finset.univ : Finset (translationMonoid ThreeAlg)) =
      {threeElem012, threeElem111, threeElem000, threeElem100,
       threeElem110, threeElem011, threeElem001} := by
  ext f
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  have hf := (mem_translationMonoid_threeAlg_iff f.1).mp f.2
  rcases hf with h | h | h | h | h | h | h
  · left; apply Subtype.ext; rw [h, threeMap_012_eq_one]; rfl
  · right; left; exact Subtype.ext h
  · right; right; left; exact Subtype.ext h
  · right; right; right; left; exact Subtype.ext h
  · right; right; right; right; left; exact Subtype.ext h
  · right; right; right; right; right; left; exact Subtype.ext h
  · right; right; right; right; right; right; exact Subtype.ext h

/-- The translation monoid `T(ThreeAlg)` has cardinality `7`. -/
theorem card_translationMonoid_threeAlg :
    Fintype.card (translationMonoid ThreeAlg) = 7 := by
  classical
  change (Finset.univ : Finset (translationMonoid ThreeAlg)).card = 7
  rw [three_univ_eq]
  have h1 : threeElem012 ∉ ({threeElem111, threeElem000, threeElem100, threeElem110,
      threeElem011, threeElem001} : Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, threeElem012,
      threeElem111, threeElem000, threeElem100, threeElem110, threeElem011, threeElem001,
      ← threeMap_012_eq_one, threeMap_eq_iff]
    decide
  have h2 : threeElem111 ∉ ({threeElem000, threeElem100, threeElem110, threeElem011,
      threeElem001} : Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, threeElem111,
      threeElem000, threeElem100, threeElem110, threeElem011, threeElem001, threeMap_eq_iff]
    decide
  have h3 : threeElem000 ∉ ({threeElem100, threeElem110, threeElem011, threeElem001} :
      Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, threeElem000,
      threeElem100, threeElem110, threeElem011, threeElem001, threeMap_eq_iff]
    decide
  have h4 : threeElem100 ∉ ({threeElem110, threeElem011, threeElem001} :
      Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, threeElem100,
      threeElem110, threeElem011, threeElem001, threeMap_eq_iff]
    decide
  have h5 : threeElem110 ∉ ({threeElem011, threeElem001} :
      Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, threeElem110,
      threeElem011, threeElem001, threeMap_eq_iff]
    decide
  have h6 : threeElem011 ∉ ({threeElem001} : Finset (translationMonoid ThreeAlg)) := by
    simp only [Finset.mem_singleton, Subtype.ext_iff, threeElem011, threeElem001, threeMap_eq_iff]
    decide
  rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
    Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h4,
    Finset.card_insert_of_notMem h5, Finset.card_insert_of_notMem h6, Finset.card_singleton]

private lemma rank_mul_le_left {A : Type*} [Fintype A] (f g : Function.End A) :
    rank (f * g) ≤ rank f := by
  classical
  rw [rank_eq_card_image, rank_eq_card_image, endToFun_mul, ← Finset.image_image]
  exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))

private lemma rank_mul_le_right {A : Type*} [Fintype A] (f g : Function.End A) :
    rank (f * g) ≤ rank g := by
  classical
  rw [rank_eq_card_image, rank_eq_card_image, endToFun_mul, ← Finset.image_image]
  exact Finset.card_image_le

private lemma rank_le_of_greenJLE {A : Type*} [Fintype A] [Mul A] {a b : translationMonoid A}
    (h : Semigroup.GreenJLE a b) : rank a.1 ≤ rank b.1 := by
  obtain ⟨u, v, huv⟩ := Semigroup.greenJLE_monoid_iff.mp h
  rw [← huv]
  change rank (u.1 * b.1 * v.1) ≤ rank b.1
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

private lemma rank_eq_of_greenJ {A : Type*} [Fintype A] [Mul A] {a b : translationMonoid A}
    (h : Semigroup.GreenJ a b) : rank a.1 = rank b.1 :=
  le_antisymm (rank_le_of_greenJLE h.1) (rank_le_of_greenJLE h.2)

/-- The identity map `(0, 1, 2)` in `translationMonoid ThreeAlg` has rank `3`. -/
theorem rank_threeElem012 : rank threeElem012.1 = 3 := by
  rw [rank_eq_card_image]
  have himg : Finset.univ.image (endToFun threeElem012.1) = ({0, 1, 2} : Finset ThreeAlg) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, endToFun_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact three_cases y
    · intro hx
      exact ⟨x, hx.elim (fun h ↦ h ▸ rfl) (fun h ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ rfl))⟩
  rw [himg]
  rw [Finset.card_insert_of_notMem (by simp [three_zero_ne_one, three_zero_ne_two]),
    Finset.card_insert_of_notMem (by simp [three_one_ne_two]), Finset.card_singleton]

/-- The identity element `1` in `translationMonoid ThreeAlg` has rank `3`. -/
theorem rank_threeAlg_one : rank (1 : translationMonoid ThreeAlg).1 = 3 :=
  rank_threeElem012

private lemma rank_const_threeAlg (c : ThreeAlg) : rank (threeMap c c c) = 1 := by
  rw [rank_eq_card_image]
  have himg : Finset.univ.image (endToFun (threeMap c c c)) = ({c} : Finset ThreeAlg) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, endToFun_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rcases three_cases y with rfl | rfl | rfl <;> rfl
    · rintro rfl
      exact ⟨0, rfl⟩
  rw [himg, Finset.card_singleton]

private lemma rank_two_of_image_01 (f : Function.End ThreeAlg)
    (hf0 : f 0 = 0 ∨ f 0 = 1) (hf1 : f 1 = 0 ∨ f 1 = 1) (hf2 : f 2 = 0 ∨ f 2 = 1)
    (h0 : ∃ x, f x = 0) (h1 : ∃ x, f x = 1) : rank f = 2 := by
  rw [rank_eq_card_image]
  have himg : Finset.univ.image (endToFun f) = ({0, 1} : Finset ThreeAlg) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, endToFun_apply]
    constructor
    · rintro ⟨y, rfl⟩
      rcases three_cases y with rfl | rfl | rfl
      · exact hf0
      · exact hf1
      · exact hf2
    · rintro (rfl | rfl)
      · exact h0
      · exact h1
  rw [himg, Finset.card_insert_of_notMem (by simp [three_zero_ne_one]), Finset.card_singleton]

/-- The map `(1, 1, 1)` in `translationMonoid ThreeAlg` has rank `1`. -/
theorem rank_threeElem111 : rank threeElem111.1 = 1 := rank_const_threeAlg 1

/-- The map `(0, 0, 0)` in `translationMonoid ThreeAlg` has rank `1`. -/
theorem rank_threeElem000 : rank threeElem000.1 = 1 := rank_const_threeAlg 0

/-- The map `(1, 0, 0)` in `translationMonoid ThreeAlg` has rank `2`. -/
theorem rank_threeElem100 : rank threeElem100.1 = 2 :=
  rank_two_of_image_01 threeElem100.1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) ⟨1, rfl⟩ ⟨0, rfl⟩

/-- The map `(1, 1, 0)` in `translationMonoid ThreeAlg` has rank `2`. -/
theorem rank_threeElem110 : rank threeElem110.1 = 2 :=
  rank_two_of_image_01 threeElem110.1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) ⟨2, rfl⟩ ⟨0, rfl⟩

/-- The map `(0, 1, 1)` in `translationMonoid ThreeAlg` has rank `2`. -/
theorem rank_threeElem011 : rank threeElem011.1 = 2 :=
  rank_two_of_image_01 threeElem011.1 (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) ⟨0, rfl⟩ ⟨1, rfl⟩

/-- The map `(0, 0, 1)` in `translationMonoid ThreeAlg` has rank `2`. -/
theorem rank_threeElem001 : rank threeElem001.1 = 2 :=
  rank_two_of_image_01 threeElem001.1 (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) ⟨0, rfl⟩ ⟨2, rfl⟩

private lemma three_eq_zero_or_one_of_zero_one (v : translationMonoid ThreeAlg) :
    v.1 0 = v.1 1 ∨ ((v.1 0 = 0 ∨ v.1 0 = 1) ∧ (v.1 1 = 0 ∨ v.1 1 = 1)) := by
  have hv := (mem_translationMonoid_threeAlg_iff v.1).mp v.2
  rcases hv with h | h | h | h | h | h | h <;> rw [h] <;> simp

private lemma three_zero_eq_one_invariant {g u v : translationMonoid ThreeAlg}
    (hg : g.1 0 = g.1 1) : (u * g * v).1 0 = (u * g * v).1 1 := by
  change u.1 (g.1 (v.1 0)) = u.1 (g.1 (v.1 1))
  rcases three_eq_zero_or_one_of_zero_one v with hv | ⟨hv0, hv1⟩
  · rw [hv]
  · rcases hv0 with h0 | h0 <;> rcases hv1 with h1 | h1
    · rw [h0, h1]
    · rw [h0, h1, hg]
    · rw [h0, h1, hg]
    · rw [h0, h1]

private lemma greenJ_111_000 : Semigroup.GreenJ threeElem111 threeElem000 := by
  rw [Semigroup.greenJ_monoid_iff]
  refine ⟨⟨threeElem100, 1, Subtype.ext ?_⟩, ⟨threeElem100, 1, Subtype.ext ?_⟩⟩
  · change (threeElem100.1 * threeElem000.1 * (1 : Function.End ThreeAlg)) = threeElem111.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 0 0 0).trans rfl
  · change (threeElem100.1 * threeElem111.1 * (1 : Function.End ThreeAlg)) = threeElem000.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 1 1 1).trans rfl

private lemma greenJ_100_011 : Semigroup.GreenJ threeElem100 threeElem011 := by
  rw [Semigroup.greenJ_monoid_iff]
  refine ⟨⟨threeElem100, 1, Subtype.ext ?_⟩, ⟨threeElem100, 1, Subtype.ext ?_⟩⟩
  · change (threeElem100.1 * threeElem011.1 * (1 : Function.End ThreeAlg)) = threeElem100.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 0 1 1).trans rfl
  · change (threeElem100.1 * threeElem100.1 * (1 : Function.End ThreeAlg)) = threeElem011.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 1 0 0).trans rfl

private lemma greenJ_110_001 : Semigroup.GreenJ threeElem110 threeElem001 := by
  rw [Semigroup.greenJ_monoid_iff]
  refine ⟨⟨threeElem100, 1, Subtype.ext ?_⟩, ⟨threeElem100, 1, Subtype.ext ?_⟩⟩
  · change (threeElem100.1 * threeElem001.1 * (1 : Function.End ThreeAlg)) = threeElem110.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 0 0 1).trans rfl
  · change (threeElem100.1 * threeElem110.1 * (1 : Function.End ThreeAlg)) = threeElem001.1
    rw [mul_one]
    exact (threeMap_mul 1 0 0 1 1 0).trans rfl

private lemma not_greenJ_100_110 : ¬ Semigroup.GreenJ threeElem100 threeElem110 := by
  intro h
  obtain ⟨u, v, huv⟩ := (Semigroup.greenJ_monoid_iff.mp h).1
  have hm110 : threeElem110.1 0 = threeElem110.1 1 := rfl
  have hinv := three_zero_eq_one_invariant (u := u) (v := v) hm110
  rw [huv] at hinv
  exact three_zero_ne_one hinv.symm

private lemma greenJ_classification_aux (x : translationMonoid ThreeAlg) :
    x = threeElem012 ∨ x = threeElem111 ∨ x = threeElem000 ∨ x = threeElem100 ∨
      x = threeElem110 ∨ x = threeElem011 ∨ x = threeElem001 := by
  classical
  have hx : x ∈ (Finset.univ : Finset (translationMonoid ThreeAlg)) := Finset.mem_univ x
  rw [three_univ_eq] at hx
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hx

/-- The `J`-class of `1 = (0, 1, 2)` in `translationMonoid ThreeAlg` is `{1}`. -/
theorem threeAlg_greenJClass_one :
    Semigroup.greenJClass (1 : translationMonoid ThreeAlg) = {1} := by
  ext x
  rw [Semigroup.mem_greenJClass_iff, Set.mem_singleton_iff]
  constructor
  · intro hJ
    have hr := rank_eq_of_greenJ hJ
    change rank x.1 = rank threeElem012.1 at hr
    rw [rank_threeElem012] at hr
    rcases greenJ_classification_aux x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · rw [rank_threeElem111] at hr; omega
    · rw [rank_threeElem000] at hr; omega
    · rw [rank_threeElem100] at hr; omega
    · rw [rank_threeElem110] at hr; omega
    · rw [rank_threeElem011] at hr; omega
    · rw [rank_threeElem001] at hr; omega
  · rintro rfl
    exact Semigroup.GreenJ.refl _

/-- The `J`-class of `(1, 1, 1)` (`L_1`) in `translationMonoid ThreeAlg` is
`{(1, 1, 1), (0, 0, 0)}`. -/
theorem threeAlg_greenJClass_111 :
    Semigroup.greenJClass threeElem111 = {threeElem111, threeElem000} := by
  ext x
  rw [Semigroup.mem_greenJClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hJ
    have hr := rank_eq_of_greenJ hJ
    rw [rank_threeElem111] at hr
    rcases greenJ_classification_aux x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rank_threeElem012] at hr; omega
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [rank_threeElem100] at hr; omega
    · rw [rank_threeElem110] at hr; omega
    · rw [rank_threeElem011] at hr; omega
    · rw [rank_threeElem001] at hr; omega
  · rintro (rfl | rfl)
    · exact Semigroup.GreenJ.refl _
    · exact greenJ_111_000.symm

/-- The `J`-class of `(1, 0, 0)` (`L_0`) in `translationMonoid ThreeAlg` is
`{(1, 0, 0), (0, 1, 1)}`. -/
theorem threeAlg_greenJClass_100 :
    Semigroup.greenJClass threeElem100 = {threeElem100, threeElem011} := by
  ext x
  rw [Semigroup.mem_greenJClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hJ
    have hr := rank_eq_of_greenJ hJ
    rw [rank_threeElem100] at hr
    rcases greenJ_classification_aux x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rank_threeElem012] at hr; omega
    · rw [rank_threeElem111] at hr; omega
    · rw [rank_threeElem000] at hr; omega
    · exact Or.inl rfl
    · exact absurd hJ.symm not_greenJ_100_110
    · exact Or.inr rfl
    · exact absurd (greenJ_110_001.trans hJ).symm not_greenJ_100_110
  · rintro (rfl | rfl)
    · exact Semigroup.GreenJ.refl _
    · exact greenJ_100_011.symm

/-- The `J`-class of `(1, 1, 0)` (`R_0`) in `translationMonoid ThreeAlg` is
`{(1, 1, 0), (0, 0, 1)}`. -/
theorem threeAlg_greenJClass_110 :
    Semigroup.greenJClass threeElem110 = {threeElem110, threeElem001} := by
  ext x
  rw [Semigroup.mem_greenJClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hJ
    have hr := rank_eq_of_greenJ hJ
    rw [rank_threeElem110] at hr
    rcases greenJ_classification_aux x with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [rank_threeElem012] at hr; omega
    · rw [rank_threeElem111] at hr; omega
    · rw [rank_threeElem000] at hr; omega
    · exact absurd hJ not_greenJ_100_110
    · exact Or.inl rfl
    · exact absurd (greenJ_100_011.trans hJ) not_greenJ_100_110
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Semigroup.GreenJ.refl _
    · exact greenJ_110_001.symm

/-- In `translationMonoid ThreeAlg`, `L_0 = (1, 0, 0)` and `R_0 = (1, 1, 0)` both have rank `2`
yet lie in distinct `J`-classes. -/
theorem threeAlg_same_rank_not_greenJ :
    let f : translationMonoid ThreeAlg :=
      ⟨leftTranslation (0 : ThreeAlg), leftTranslation_mem_translationMonoid 0⟩
    let g : translationMonoid ThreeAlg :=
      ⟨rightTranslation (0 : ThreeAlg), rightTranslation_mem_translationMonoid 0⟩
    rank f.1 = rank g.1 ∧ ¬ Semigroup.GreenJ f g := by
  let f : translationMonoid ThreeAlg :=
    ⟨leftTranslation (0 : ThreeAlg), leftTranslation_mem_translationMonoid 0⟩
  let g : translationMonoid ThreeAlg :=
    ⟨rightTranslation (0 : ThreeAlg), rightTranslation_mem_translationMonoid 0⟩
  change rank f.1 = rank g.1 ∧ ¬ Semigroup.GreenJ f g
  have hf : f = threeElem100 := Subtype.ext three_leftTranslation_zero
  have hg : g = threeElem110 := Subtype.ext three_rightTranslation_zero
  rw [hf, hg, rank_threeElem100, rank_threeElem110]
  exact ⟨rfl, not_greenJ_100_110⟩

/-- There exists a finite binary algebra `A` and elements `f, g ∈ T(A)` with equal rank
`ρ(f) = ρ(g)` that are not `J`-related in `T(A)`. -/
theorem exists_same_rank_not_greenJ :
    ∃ (A : Type) (_ : Fintype A) (_ : Mul A) (f g : translationMonoid A),
      rank f.1 = rank g.1 ∧ ¬ Semigroup.GreenJ f g :=
  ⟨ThreeAlg, inferInstance, inferInstance,
    ⟨leftTranslation (0 : ThreeAlg), leftTranslation_mem_translationMonoid 0⟩,
    ⟨rightTranslation (0 : ThreeAlg), rightTranslation_mem_translationMonoid 0⟩,
    threeAlg_same_rank_not_greenJ⟩

end Papers.arxiv_2604_01486
