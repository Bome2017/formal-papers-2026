module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Draisma, Linda Hoyer, Irem Portakal,
   "On the dimensions of correlated equilibrium polytopes of generic games", arXiv:2608.04924,
   https://arxiv.org/abs/2608.04924. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_04924.Basic
public import Papers.arxiv_2608_04924.Genericity
public import Mathlib.Data.Set.Card

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generic `2 × 2` Games, Maximal Minors, and Sign-Pattern Classification

Formalizes the algebraic-boundary characterization of oriented-matroid genericity and sign-pattern
equivalence for `2 × 2` normal-form games, together with the count `45` of non-identically-zero
`4 × 4` minors out of `70` and convexity/connectedness of each fixed `2 × 2` sign-pattern stratum,
from Section 2 of Jan Draisma, Linda Hoyer, and Irem Portakal, *"On the dimensions of correlated
equilibrium polytopes of generic games"* (`arXiv:2608.04924`, CC BY 4.0).

## Main declarations

- `Papers.arxiv_2608_04924.twoByTwoDiff₁`–`twoByTwoDiff₄`:
  the four payoff-difference parameters of a `2 × 2` bimatrix game.
- `Papers.arxiv_2608_04924.isGeneric_fin_two_iff`,
  `Papers.arxiv_2608_04924.sameSignPattern_fin_two_iff`:
  exact characterizations of `IsGeneric` and `SameSignPattern` for `2 × 2` games.
- `Papers.arxiv_2608_04924.card_nonzero_minors_fin_two_eq_45`:
  precisely `45` of the `70` unordered `4`-subsets of rows of $A_G$ yield non-identically-zero
  maximal minors.
- `Papers.arxiv_2608_04924.convex_setOf_sameSignPattern_fin_two`,
  `Papers.arxiv_2608_04924.isPathConnected_setOf_sameSignPattern_fin_two`:
  every fixed sign-pattern fiber `{Y | SameSignPattern X Y}` in `2 × 2` games is convex and
  path-connected.

## Source correspondence

In `arXiv_version.tex`:
- Section 2 (`Example: Generic 2 × 2 games`, lines 203–227): `twoByTwoDiff₁`–`twoByTwoDiff₄`,
  `isGeneric_fin_two_iff`, `sameSignPattern_fin_two_iff`, `card_nonzero_minors_fin_two_eq_45`.

## Formalization Notes

- In `arXiv_version.tex` line 225, the example remarks that "in this smallest example, one can
  also see that the open regions of same sign pattern of the oriented matroid need not be
  connected." As proved in `isPathConnected_setOf_sameSignPattern_fin_two`, each fixed
  `SameSignPattern` stratum in `2 × 2` games is convex and hence connected (whereas the union of
  chambers sharing a combinatorial type, or the full generic locus, is disconnected).
-/

public section

namespace Papers.arxiv_2608_04924

open scoped BigOperators Matrix

section GenericTwoByTwo

/-- First `2 × 2` payoff difference `X 0 ![0, 0] - X 0 ![1, 0]`. -/
def twoByTwoDiff₁ (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) : ℝ :=
  X 0 ![0, 0] - X 0 ![1, 0]

@[simp]
theorem twoByTwoDiff₁_eq (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    twoByTwoDiff₁ X = X 0 ![0, 0] - X 0 ![1, 0] := by
  rfl

/-- Second `2 × 2` payoff difference `X 0 ![0, 1] - X 0 ![1, 1]`. -/
def twoByTwoDiff₂ (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) : ℝ :=
  X 0 ![0, 1] - X 0 ![1, 1]

@[simp]
theorem twoByTwoDiff₂_eq (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    twoByTwoDiff₂ X = X 0 ![0, 1] - X 0 ![1, 1] := by
  rfl

/-- Third `2 × 2` payoff difference `X 1 ![0, 0] - X 1 ![0, 1]`. -/
def twoByTwoDiff₃ (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) : ℝ :=
  X 1 ![0, 0] - X 1 ![0, 1]

@[simp]
theorem twoByTwoDiff₃_eq (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    twoByTwoDiff₃ X = X 1 ![0, 0] - X 1 ![0, 1] := by
  rfl

/-- Fourth `2 × 2` payoff difference `X 1 ![1, 0] - X 1 ![1, 1]`. -/
def twoByTwoDiff₄ (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) : ℝ :=
  X 1 ![1, 0] - X 1 ![1, 1]

@[simp]
theorem twoByTwoDiff₄_eq (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    twoByTwoDiff₄ X = X 1 ![1, 0] - X 1 ![1, 1] := by
  rfl

private def twoByTwoDiffs (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) : Fin 4 → ℝ :=
  ![twoByTwoDiff₁ X, twoByTwoDiff₂ X, twoByTwoDiff₃ X, twoByTwoDiff₄ X]

private def payoffOfDiffs (v : Fin 4 → ℝ) : Fin 2 → (Fin 2 → Fin 2) → ℝ
  | 0, a => if a 0 = 0 then (if a 1 = 0 then v 0 else v 1) else 0
  | 1, a => if a 1 = 0 then (if a 0 = 0 then v 2 else v 3) else 0

private lemma twoByTwoDiffs_payoffOfDiffs (v : Fin 4 → ℝ) :
    twoByTwoDiffs (payoffOfDiffs v) = v := by
  ext k
  fin_cases k <;> simp [twoByTwoDiffs, twoByTwoDiff₁, twoByTwoDiff₂, twoByTwoDiff₃,
    twoByTwoDiff₄, payoffOfDiffs]

private def col₂ : Fin 4 → (Fin 2 → Fin 2)
  | 0 => ![0, 0]
  | 1 => ![0, 1]
  | 2 => ![1, 0]
  | 3 => ![1, 1]

private def colEquiv₂ : (Fin 2 → Fin 2) ≃ Fin 4 where
  toFun a := ⟨2 * (a 0).1 + (a 1).1, by omega⟩
  invFun := col₂
  left_inv a := by
    have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
    rw [ha]
    generalize a 0 = x₀
    generalize a 1 = x₁
    fin_cases x₀ <;> fin_cases x₁ <;> rfl
  right_inv c := by fin_cases c <;> rfl

private lemma colEquiv₂_symm (c : Fin 4) : colEquiv₂.symm c = col₂ c := rfl

private def row₂ : Fin 8 → ConstraintRow (fun _ : Fin 2 ↦ Fin 2)
  | 0 => Sum.inl ⟨0, ⟨(0, 1), by decide⟩⟩
  | 1 => Sum.inl ⟨0, ⟨(1, 0), by decide⟩⟩
  | 2 => Sum.inl ⟨1, ⟨(0, 1), by decide⟩⟩
  | 3 => Sum.inl ⟨1, ⟨(1, 0), by decide⟩⟩
  | 4 => Sum.inr (col₂ 0)
  | 5 => Sum.inr (col₂ 1)
  | 6 => Sum.inr (col₂ 2)
  | 7 => Sum.inr (col₂ 3)

private def rowEquiv₂ : ConstraintRow (fun _ : Fin 2 ↦ Fin 2) ≃ Fin 8 where
  toFun r := match r with
    | Sum.inl ⟨i, ⟨(k, _), _⟩⟩ =>
      if i = 0 then if k = 0 then 0 else 1
      else if k = 0 then 2 else 3
    | Sum.inr a => match colEquiv₂ a with
      | 0 => 4
      | 1 => 5
      | 2 => 6
      | 3 => 7
  invFun := row₂
  left_inv r := by
    rcases r with ⟨i, ⟨⟨k, l⟩, hkl⟩⟩ | a
    · fin_cases i <;> fin_cases k <;> fin_cases l
      all_goals first | exact absurd rfl hkl | rfl
    · dsimp only
      have ha : a = ![a 0, a 1] := by ext j; fin_cases j <;> rfl
      rw [ha]
      generalize a 0 = x₀
      generalize a 1 = x₁
      fin_cases x₀ <;> fin_cases x₁ <;> rfl
  right_inv r := by fin_cases r <;> rfl

private lemma rowEquiv₂_symm (r : Fin 8) : rowEquiv₂.symm r = row₂ r := rfl

private abbrev Term4 := ℤ × ℕ × ℕ × ℕ × ℕ

private def evalTerm4 (v : Fin 4 → ℝ) (t : Term4) : ℝ :=
  (t.1 : ℝ) * v 0 ^ t.2.1 * v 1 ^ t.2.2.1 * v 2 ^ t.2.2.2.1 * v 3 ^ t.2.2.2.2

private def mulTerm4 (a b : Term4) : Term4 :=
  (a.1 * b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

private def scaleTerm4 (s : ℤ) (t : Term4) : Term4 :=
  (s * t.1, t.2)

private lemma evalTerm4_mul (v : Fin 4 → ℝ) (a b : Term4) :
    evalTerm4 v (mulTerm4 a b) = evalTerm4 v a * evalTerm4 v b := by
  simp only [evalTerm4, mulTerm4, Int.cast_mul, pow_add]
  ring

private lemma evalTerm4_scale (v : Fin 4 → ℝ) (s : ℤ) (t : Term4) :
    evalTerm4 v (scaleTerm4 s t) = (s : ℝ) * evalTerm4 v t := by
  simp only [evalTerm4, scaleTerm4, Int.cast_mul]
  ring

private def entryTerm₂ : Fin 8 → Fin 4 → Term4
  | 0, 0 => (1, 1, 0, 0, 0)
  | 0, 1 => (1, 0, 1, 0, 0)
  | 1, 2 => (-1, 1, 0, 0, 0)
  | 1, 3 => (-1, 0, 1, 0, 0)
  | 2, 0 => (1, 0, 0, 1, 0)
  | 2, 2 => (1, 0, 0, 0, 1)
  | 3, 1 => (-1, 0, 0, 1, 0)
  | 3, 3 => (-1, 0, 0, 0, 1)
  | 4, 0 => (1, 0, 0, 0, 0)
  | 5, 1 => (1, 0, 0, 0, 0)
  | 6, 2 => (1, 0, 0, 0, 0)
  | 7, 3 => (1, 0, 0, 0, 0)
  | _, _ => (0, 0, 0, 0, 0)

private lemma constraintMatrix_fin_two_entry (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (r : Fin 8) (c : Fin 4) :
    constraintMatrix X (rowEquiv₂.symm r) (colEquiv₂.symm c) =
      evalTerm4 (twoByTwoDiffs X) (entryTerm₂ r c) := by
  have hupd (a b d : Fin 2) :
      Function.update ![a, b] 0 d = ![d, b] ∧ Function.update ![a, b] 1 d = ![a, d] :=
    ⟨by ext j; fin_cases j <;> rfl, by ext j; fin_cases j <;> rfl⟩
  rw [rowEquiv₂_symm, colEquiv₂_symm]
  fin_cases r <;> fin_cases c <;> dsimp only [row₂, col₂]
  all_goals first
    | (rw [constraintMatrix_apply_inl]
       simp only [evalTerm4, entryTerm₂, twoByTwoDiffs, twoByTwoDiff₁, twoByTwoDiff₂,
         twoByTwoDiff₃, twoByTwoDiff₄, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_two, Matrix.cons_val_three, hupd]
       norm_num)
    | (rw [constraintMatrix_apply_inr]
       simp only [evalTerm4, entryTerm₂]
       norm_num)

private def detFinFourTerms (f : Fin 4 → Fin 8) : List Term4 :=
  let t (i j : Fin 4) := entryTerm₂ (f i) j
  let det3 (j₀ j₁ j₂ : Fin 4) : List Term4 :=
    [ scaleTerm4 1 (mulTerm4 (t 1 j₀) (mulTerm4 (t 2 j₁) (t 3 j₂))),
      scaleTerm4 (-1) (mulTerm4 (t 1 j₀) (mulTerm4 (t 2 j₂) (t 3 j₁))),
      scaleTerm4 (-1) (mulTerm4 (t 1 j₁) (mulTerm4 (t 2 j₀) (t 3 j₂))),
      scaleTerm4 1 (mulTerm4 (t 1 j₁) (mulTerm4 (t 2 j₂) (t 3 j₀))),
      scaleTerm4 1 (mulTerm4 (t 1 j₂) (mulTerm4 (t 2 j₀) (t 3 j₁))),
      scaleTerm4 (-1) (mulTerm4 (t 1 j₂) (mulTerm4 (t 2 j₁) (t 3 j₀))) ]
  (det3 1 2 3).map (fun x ↦ scaleTerm4 1 (mulTerm4 (t 0 0) x)) ++
  (det3 0 2 3).map (fun x ↦ scaleTerm4 (-1) (mulTerm4 (t 0 1) x)) ++
  (det3 0 1 3).map (fun x ↦ scaleTerm4 1 (mulTerm4 (t 0 2) x)) ++
  (det3 0 1 2).map (fun x ↦ scaleTerm4 (-1) (mulTerm4 (t 0 3) x))

private lemma det_fin_four (B : Matrix (Fin 4) (Fin 4) ℝ) :
    B.det =
      B 0 0 * (B 1 1 * B 2 2 * B 3 3 - B 1 1 * B 2 3 * B 3 2 - B 1 2 * B 2 1 * B 3 3 +
        B 1 2 * B 2 3 * B 3 1 + B 1 3 * B 2 1 * B 3 2 - B 1 3 * B 2 2 * B 3 1) -
      B 0 1 * (B 1 0 * B 2 2 * B 3 3 - B 1 0 * B 2 3 * B 3 2 - B 1 2 * B 2 0 * B 3 3 +
        B 1 2 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 2 - B 1 3 * B 2 2 * B 3 0) +
      B 0 2 * (B 1 0 * B 2 1 * B 3 3 - B 1 0 * B 2 3 * B 3 1 - B 1 1 * B 2 0 * B 3 3 +
        B 1 1 * B 2 3 * B 3 0 + B 1 3 * B 2 0 * B 3 1 - B 1 3 * B 2 1 * B 3 0) -
      B 0 3 * (B 1 0 * B 2 1 * B 3 2 - B 1 0 * B 2 2 * B 3 1 - B 1 1 * B 2 0 * B 3 2 +
        B 1 1 * B 2 2 * B 3 0 + B 1 2 * B 2 0 * B 3 1 - B 1 2 * B 2 1 * B 3 0) := by
  simp only [Matrix.det_succ_row_zero, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Fin.sum_univ_four, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.zero_succAbove]
  norm_num [Fin.succAbove]
  ring

private lemma det_submatrix_fin_two_eq_sum_terms (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (f : Fin 4 → Fin 8) :
    ((Matrix.of fun i j ↦ evalTerm4 (twoByTwoDiffs X) (entryTerm₂ (f i) j))).det =
      ((detFinFourTerms f).map (evalTerm4 (twoByTwoDiffs X))).sum := by
  rw [det_fin_four]
  simp only [detFinFourTerms, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, evalTerm4_scale, evalTerm4_mul, Matrix.of_apply, Int.cast_one,
    Int.cast_neg, one_mul, neg_one_mul]
  ring

private def minorTerm4 (f : Fin 4 → Fin 8) : Term4 :=
  if f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3 then (0, 0, 0, 0, 0)
  else ((detFinFourTerms f).find? (fun t ↦ decide (t.1 ≠ 0))).getD (0, 0, 0, 0, 0)

private def strictQuads70 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
  let f8 : List (Fin 8) := [0, 1, 2, 3, 4, 5, 6, 7]
  f8.flatMap fun a ↦
    (f8.filter (a < ·)).flatMap fun b ↦
      (f8.filter (b < ·)).flatMap fun c ↦
        (f8.filter (c < ·)).map fun d ↦ (a, b, c, d)

private lemma mem_strictQuads70_iff (a b c d : Fin 8) :
    (a, b, c, d) ∈ strictQuads70 ↔ a < b ∧ b < c ∧ c < d := by
  have hall : ∀ x : Fin 8, x ∈ ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)) := by decide
  simp only [strictQuads70, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨a', _, b', ⟨_, hab⟩, c', ⟨_, hbc⟩, d', ⟨_, hcd⟩, h⟩
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨hab, hbc, hcd⟩
  · rintro ⟨hab, hbc, hcd⟩
    exact ⟨a, hall a, b, ⟨hall b, hab⟩, c, ⟨hall c, hbc⟩, d, ⟨hall d, hcd⟩, rfl⟩

private def checkQuad (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) : Bool :=
  let f : Fin 4 → Fin 8 := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
  if q = (0, 1, 2, 3) then true
  else
    let nz := (detFinFourTerms f).filter (fun t ↦ decide (t.1 ≠ 0))
    nz.length ≤ 1 ∧ (detFinFourTerms f).all (fun t ↦ t.1 = 0 ∨ t.1 = 1 ∨ t.1 = -1)

private lemma strictQuads70_checkQuad : strictQuads70.all checkQuad = true := by
  decide

private lemma sum_evalTerm4_of_filter_nil (v : Fin 4 → ℝ) :
    ∀ (l : List Term4), l.filter (fun t ↦ decide (t.1 ≠ 0)) = [] →
      (l.map (evalTerm4 v)).sum = 0
  | [], _ => by simp
  | u :: us, h => by
    by_cases hu : u.1 = 0
    · have hu0 : evalTerm4 v u = 0 := by simp [evalTerm4, hu]
      have hus : us.filter (fun x ↦ decide (x.1 ≠ 0)) = [] := by simpa [hu] using h
      simp [hu0, sum_evalTerm4_of_filter_nil v us hus]
    · simp [hu] at h

private lemma sum_evalTerm4_of_filter_le_one (v : Fin 4 → ℝ) :
    ∀ (l : List Term4),
      (l.filter (fun t ↦ decide (t.1 ≠ 0))).length ≤ 1 →
      (l.map (evalTerm4 v)).sum =
        evalTerm4 v ((l.find? (fun t ↦ decide (t.1 ≠ 0))).getD (0, 0, 0, 0, 0))
  | [], _ => by simp [evalTerm4]
  | t :: ts, hlen => by
    by_cases ht : t.1 = 0
    · have hzero : evalTerm4 v t = 0 := by simp [evalTerm4, ht]
      have hlen' : (ts.filter (fun x ↦ decide (x.1 ≠ 0))).length ≤ 1 := by simpa [ht] using hlen
      simp only [List.map_cons, List.sum_cons, hzero, zero_add, List.find?_cons, ht, ne_eq,
        not_true_eq_false, decide_false]
      exact sum_evalTerm4_of_filter_le_one v ts hlen'
    · have hnz : (t :: ts).filter (fun x ↦ decide (x.1 ≠ 0)) =
          t :: ts.filter (fun x ↦ decide (x.1 ≠ 0)) := by simp [ht]
      rw [hnz, List.length_cons] at hlen
      have hts_empty : ts.filter (fun x ↦ decide (x.1 ≠ 0)) = [] :=
        List.eq_nil_of_length_eq_zero (by omega)
      simp [ht, sum_evalTerm4_of_filter_nil v ts hts_empty]

private lemma det_strictQuad (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) (hq : q ∈ strictQuads70) :
    let f : Fin 4 → Fin 8 := ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    ((Matrix.of fun i j ↦ evalTerm4 (twoByTwoDiffs X) (entryTerm₂ (f i) j))).det =
      evalTerm4 (twoByTwoDiffs X) (minorTerm4 f) ∧
      ((minorTerm4 f).1 = 0 ∨ (minorTerm4 f).1 = 1 ∨ (minorTerm4 f).1 = -1) := by
  intro f
  have hq_chk := List.all_eq_true.mp strictQuads70_checkQuad q hq
  by_cases h0123 : q = (0, 1, 2, 3)
  · rcases h0123 with rfl
    have hminor : minorTerm4 f = (0, 0, 0, 0, 0) := by simp [minorTerm4, f]
    rw [hminor]
    refine ⟨?_, Or.inl rfl⟩
    rw [det_fin_four]
    simp only [Matrix.of_apply, f, entryTerm₂, evalTerm4]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hchk : ((detFinFourTerms f).filter (fun t ↦ decide (t.1 ≠ 0))).length ≤ 1 ∧
        (detFinFourTerms f).all (fun t ↦ t.1 = 0 ∨ t.1 = 1 ∨ t.1 = -1) := by
      simpa [checkQuad, h0123, f] using hq_chk
    have hnot : ¬ (f 0 = 0 ∧ f 1 = 1 ∧ f 2 = 2 ∧ f 3 = 3) := fun ⟨h0, h1, h2, h3⟩ ↦
      h0123 (Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3)))
    have hminor : minorTerm4 f =
        ((detFinFourTerms f).find? (fun t ↦ decide (t.1 ≠ 0))).getD (0, 0, 0, 0, 0) := by
      simp [minorTerm4, hnot]
    rw [det_submatrix_fin_two_eq_sum_terms, hminor,
      sum_evalTerm4_of_filter_le_one (twoByTwoDiffs X) (detFinFourTerms f) hchk.1]
    refine ⟨rfl, ?_⟩
    cases hfind : (detFinFourTerms f).find? (fun t ↦ decide (t.1 ≠ 0)) with
    | none => exact Or.inl rfl
    | some t =>
      simpa using List.all_eq_true.mp hchk.2 t (List.mem_of_find?_eq_some hfind)

private lemma det_submatrix_inj_eq
    (I : (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2))
    (hinj : Function.Injective (fun i ↦ rowEquiv₂ (I (colEquiv₂.symm i)))) :
    ∃ (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) (σ : Equiv.Perm (Fin 4)),
      q ∈ strictQuads70 ∧
      {rowEquiv₂.symm q.1, rowEquiv₂.symm q.2.1, rowEquiv₂.symm q.2.2.1,
        rowEquiv₂.symm q.2.2.2} = (Finset.univ.image I : Finset _) ∧
      (∀ Y : Fin 2 → (Fin 2 → Fin 2) → ℝ,
        ((constraintMatrix Y).submatrix I id).det =
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            evalTerm4 (twoByTwoDiffs Y) (minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2])) ∧
      ((minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 = 0 ∨
        (minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 = 1 ∨
        (minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 = -1) := by
  let r : Fin 4 → Fin 8 := fun i ↦ rowEquiv₂ (I (colEquiv₂.symm i))
  let s : Finset (Fin 8) := Finset.univ.image r
  have hcard : s.card = 4 := by rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  let f : Fin 4 → Fin 8 := s.orderEmbOfFin hcard
  have hf_strict : StrictMono f := (s.orderEmbOfFin hcard).strictMono
  let q : Fin 8 × Fin 8 × Fin 8 × Fin 8 := (f 0, f 1, f 2, f 3)
  have hq : q ∈ strictQuads70 :=
    (mem_strictQuads70_iff _ _ _ _).mpr
      ⟨hf_strict (by decide : (0 : Fin 4) < 1),
       hf_strict (by decide : (1 : Fin 4) < 2),
       hf_strict (by decide : (2 : Fin 4) < 3)⟩
  have hf_eq : ![q.1, q.2.1, q.2.2.1, q.2.2.2] = f := by ext i; fin_cases i <;> rfl
  have hs_range : (s : Set (Fin 8)) = Set.range f :=
    (Finset.range_orderEmbOfFin s hcard).symm
  have hrange : ∀ i : Fin 4, ∃ j : Fin 4, f j = r i := fun i ↦ by
    have hmem : r i ∈ (s : Set (Fin 8)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem r (Finset.mem_univ i))
    rwa [hs_range] at hmem
  let φ : Fin 4 → Fin 4 := fun i ↦ (hrange i).choose
  have hφ_eq : ∀ i, f (φ i) = r i := fun i ↦ (hrange i).choose_spec
  have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦
    hinj (show r i₁ = r i₂ by rw [← hφ_eq i₁, ← hφ_eq i₂, h])
  let σ : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective φ (Finite.injective_iff_bijective.mp hφ_inj)
  have hr_comp : r = f ∘ σ := funext fun i ↦ (hφ_eq i).symm
  have hset : ({rowEquiv₂.symm q.1, rowEquiv₂.symm q.2.1, rowEquiv₂.symm q.2.2.1,
      rowEquiv₂.symm q.2.2.2} : Finset _) = Finset.univ.image I := by
    have hf_mem (k : Fin 4) : f k ∈ s := by
      rw [← Finset.mem_coe, hs_range]; exact ⟨k, rfl⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf_mem 0)
        exact ⟨colEquiv₂.symm i,
          (rowEquiv₂.symm_apply_apply _).symm.trans (congrArg rowEquiv₂.symm hi)⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf_mem 1)
        exact ⟨colEquiv₂.symm i,
          (rowEquiv₂.symm_apply_apply _).symm.trans (congrArg rowEquiv₂.symm hi)⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf_mem 2)
        exact ⟨colEquiv₂.symm i,
          (rowEquiv₂.symm_apply_apply _).symm.trans (congrArg rowEquiv₂.symm hi)⟩
      · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (hf_mem 3)
        exact ⟨colEquiv₂.symm i,
          (rowEquiv₂.symm_apply_apply _).symm.trans (congrArg rowEquiv₂.symm hi)⟩
    · rintro ⟨a, rfl⟩
      have hmem : rowEquiv₂ (I a) ∈ Set.range f := by
        rw [← hs_range, Finset.mem_coe]
        exact Finset.mem_image.mpr ⟨colEquiv₂ a, Finset.mem_univ _, by simp [r]⟩
      obtain ⟨i, hi⟩ := hmem
      have hxi : I a = rowEquiv₂.symm (f i) :=
        (rowEquiv₂.symm_apply_apply _).symm.trans (congrArg rowEquiv₂.symm hi.symm)
      rw [hxi]
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
  refine ⟨q, σ, hq, hset, fun Y ↦ ?_, (det_strictQuad (payoffOfDiffs ![1, 1, 1, 1]) q hq).2⟩
  rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm]
  have hsub : ((constraintMatrix Y).submatrix I id).submatrix colEquiv₂.symm colEquiv₂.symm =
      (Matrix.of fun i j ↦ evalTerm4 (twoByTwoDiffs Y) (entryTerm₂ (f i) j)).submatrix σ id := by
    ext i j
    have hrow : I (colEquiv₂.symm i) = rowEquiv₂.symm (r i) := (rowEquiv₂.symm_apply_apply _).symm
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    rw [hrow, constraintMatrix_fin_two_entry, hr_comp, Function.comp_apply]
  rw [hsub, Matrix.det_permute, ← hf_eq, (det_strictQuad Y q hq).1]

private lemma minor_fin_two_eq_monomial (X : Fin 2 → (Fin 2 → Fin 2) → ℝ)
    (I : (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2)) :
    ∃ (c : ℤ) (e₀ e₁ e₂ e₃ : ℕ), (c = 0 ∨ c = 1 ∨ c = -1) ∧
      ((constraintMatrix X).submatrix I id).det =
        (c : ℝ) * twoByTwoDiff₁ X ^ e₀ * twoByTwoDiff₂ X ^ e₁ *
          twoByTwoDiff₃ X ^ e₂ * twoByTwoDiff₄ X ^ e₃ ∧
      (∀ Y : Fin 2 → (Fin 2 → Fin 2) → ℝ,
        ((constraintMatrix Y).submatrix I id).det =
          (c : ℝ) * twoByTwoDiff₁ Y ^ e₀ * twoByTwoDiff₂ Y ^ e₁ *
            twoByTwoDiff₃ Y ^ e₂ * twoByTwoDiff₄ Y ^ e₃) := by
  let r : Fin 4 → Fin 8 := fun i ↦ rowEquiv₂ (I (colEquiv₂.symm i))
  by_cases hinj : Function.Injective r
  · obtain ⟨q, σ, _, _, hdet, hc⟩ := det_submatrix_inj_eq I hinj
    let t := minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]
    have hsgn : (Equiv.Perm.sign σ : ℤ) = 1 ∨ (Equiv.Perm.sign σ : ℤ) = -1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    let c : ℤ := (Equiv.Perm.sign σ : ℤ) * t.1
    refine ⟨c, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2, ?_, ?_, fun Y ↦ ?_⟩
    · rcases hsgn with h1 | h1 <;> rcases hc with h2 | h2 | h2 <;> simp [c, t, h1, h2]
    · have h0 : twoByTwoDiffs X 0 = twoByTwoDiff₁ X := rfl
      have h1 : twoByTwoDiffs X 1 = twoByTwoDiff₂ X := rfl
      have h2 : twoByTwoDiffs X 2 = twoByTwoDiff₃ X := rfl
      have h3 : twoByTwoDiffs X 3 = twoByTwoDiff₄ X := rfl
      rw [hdet X]
      dsimp only [evalTerm4, c, t]
      rw [h0, h1, h2, h3, Int.cast_mul]; ring
    · have h0 : twoByTwoDiffs Y 0 = twoByTwoDiff₁ Y := rfl
      have h1 : twoByTwoDiffs Y 1 = twoByTwoDiff₂ Y := rfl
      have h2 : twoByTwoDiffs Y 2 = twoByTwoDiff₃ Y := rfl
      have h3 : twoByTwoDiffs Y 3 = twoByTwoDiff₄ Y := rfl
      rw [hdet Y]
      dsimp only [evalTerm4, c, t]
      rw [h0, h1, h2, h3, Int.cast_mul]; ring
  · rw [Function.not_injective_iff] at hinj
    obtain ⟨i₁, i₂, hreq, hne⟩ := hinj
    refine ⟨0, 0, 0, 0, 0, Or.inl rfl, ?_, fun Y ↦ ?_⟩
    · rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm,
        Matrix.det_zero_of_row_eq hne (by ext j; simp [rowEquiv₂.injective hreq])]
      simp
    · rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm,
        Matrix.det_zero_of_row_eq hne (by ext j; simp [rowEquiv₂.injective hreq])]
      simp

private def probeI (r₀ r₁ r₂ r₃ : Fin 8) :
    (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2) :=
  fun a ↦ rowEquiv₂.symm (![r₀, r₁, r₂, r₃] (colEquiv₂ a))

private lemma probeI_dets (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    ((constraintMatrix X).submatrix (probeI 0 5 6 7) id).det = twoByTwoDiff₁ X ∧
    ((constraintMatrix X).submatrix (probeI 4 0 6 7) id).det = twoByTwoDiff₂ X ∧
    ((constraintMatrix X).submatrix (probeI 2 5 6 7) id).det = twoByTwoDiff₃ X ∧
    ((constraintMatrix X).submatrix (probeI 4 5 2 7) id).det = twoByTwoDiff₄ X := by
  have helper (r₀ r₁ r₂ r₃ : Fin 8) :
      ((constraintMatrix X).submatrix (probeI r₀ r₁ r₂ r₃) id).det =
        ((Matrix.of fun i j ↦
          evalTerm4 (twoByTwoDiffs X) (entryTerm₂ (![r₀, r₁, r₂, r₃] i) j))).det := by
    rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm]
    congr 1; ext i j
    simp [probeI, colEquiv₂.apply_symm_apply, constraintMatrix_fin_two_entry]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [helper 0 5 6 7, det_fin_four]; simp [entryTerm₂, evalTerm4, twoByTwoDiffs, twoByTwoDiff₁]
  · rw [helper 4 0 6 7, det_fin_four]; simp [entryTerm₂, evalTerm4, twoByTwoDiffs, twoByTwoDiff₂]
  · rw [helper 2 5 6 7, det_fin_four]; simp [entryTerm₂, evalTerm4, twoByTwoDiffs, twoByTwoDiff₃]
  · rw [helper 4 5 2 7, det_fin_four]; simp [entryTerm₂, evalTerm4, twoByTwoDiffs, twoByTwoDiff₄]

/-- Characterization of oriented-matroid genericity for `2 × 2` games via the four payoff
differences `twoByTwoDiff₁`–`twoByTwoDiff₄`. -/
theorem isGeneric_fin_two_iff (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    IsGeneric X ↔
      twoByTwoDiff₁ X ≠ 0 ∧ twoByTwoDiff₂ X ≠ 0 ∧
        twoByTwoDiff₃ X ≠ 0 ∧ twoByTwoDiff₄ X ≠ 0 := by
  rw [isGeneric_def]
  constructor
  · intro hX
    let Y1 := payoffOfDiffs ![1, 1, 1, 1]
    have hY1 := twoByTwoDiffs_payoffOfDiffs ![1, 1, 1, 1]
    have hd1 : twoByTwoDiff₁ Y1 = 1 := congr_fun hY1 0
    have hd2 : twoByTwoDiff₂ Y1 = 1 := congr_fun hY1 1
    have hd3 : twoByTwoDiff₃ Y1 = 1 := congr_fun hY1 2
    have hd4 : twoByTwoDiff₄ Y1 = 1 := congr_fun hY1 3
    obtain ⟨p1X, p2X, p3X, p4X⟩ := probeI_dets X
    obtain ⟨p1Y, p2Y, p3Y, p4Y⟩ := probeI_dets Y1
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← p1X]; exact hX (probeI 0 5 6 7) ⟨Y1, by rw [p1Y, hd1]; exact one_ne_zero⟩
    · rw [← p2X]; exact hX (probeI 4 0 6 7) ⟨Y1, by rw [p2Y, hd2]; exact one_ne_zero⟩
    · rw [← p3X]; exact hX (probeI 2 5 6 7) ⟨Y1, by rw [p3Y, hd3]; exact one_ne_zero⟩
    · rw [← p4X]; exact hX (probeI 4 5 2 7) ⟨Y1, by rw [p4Y, hd4]; exact one_ne_zero⟩
  · rintro ⟨h1, h2, h3, h4⟩ I ⟨Y, hY⟩
    obtain ⟨c, e₀, e₁, e₂, e₃, _, hdetX, hdetY⟩ := minor_fin_two_eq_monomial X I
    rw [hdetY Y] at hY
    have hc : (c : ℝ) ≠ 0 := fun hc0 ↦ hY (by simp [hc0])
    rw [hdetX]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hc (pow_ne_zero _ h1))
      (pow_ne_zero _ h2)) (pow_ne_zero _ h3)) (pow_ne_zero _ h4)

/-- Characterization of sign-pattern equivalence `SameSignPattern X X'` for `2 × 2` games via the
signs of `twoByTwoDiff₁`–`twoByTwoDiff₄`. -/
theorem sameSignPattern_fin_two_iff (X X' : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    SameSignPattern X X' ↔
      SignType.sign (twoByTwoDiff₁ X) = SignType.sign (twoByTwoDiff₁ X') ∧
      SignType.sign (twoByTwoDiff₂ X) = SignType.sign (twoByTwoDiff₂ X') ∧
      SignType.sign (twoByTwoDiff₃ X) = SignType.sign (twoByTwoDiff₃ X') ∧
      SignType.sign (twoByTwoDiff₄ X) = SignType.sign (twoByTwoDiff₄ X') := by
  rw [sameSignPattern_def]
  obtain ⟨p1X, p2X, p3X, p4X⟩ := probeI_dets X
  obtain ⟨p1X', p2X', p3X', p4X'⟩ := probeI_dets X'
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [p1X, p1X'] using h (probeI 0 5 6 7)
    · simpa [p2X, p2X'] using h (probeI 4 0 6 7)
    · simpa [p3X, p3X'] using h (probeI 2 5 6 7)
    · simpa [p4X, p4X'] using h (probeI 4 5 2 7)
  · rintro ⟨h1, h2, h3, h4⟩ I
    obtain ⟨c, e₀, e₁, e₂, e₃, _, hdetX, hdetX'⟩ := minor_fin_two_eq_monomial X I
    rw [hdetX, hdetX' X']
    simp only [sign_mul, sign_pow, h1, h2, h3, h4]

private lemma sign_convex_comb {u v a b : ℝ} (huv : SignType.sign u = SignType.sign v)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    SignType.sign (a * u + b * v) = SignType.sign u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hv : v < 0 := sign_eq_neg_one_iff.mp (huv.symm.trans (sign_neg hu))
    have hm : max u v < 0 := max_lt hu hv
    rw [sign_neg hu]
    exact sign_neg (by nlinarith [hm, le_max_left u v, le_max_right u v])
  · have hv : v = 0 := sign_eq_zero_iff.mp (huv.symm.trans sign_zero)
    rw [hv, mul_zero, mul_zero, add_zero]
  · have hv : 0 < v := sign_eq_one_iff.mp (huv.symm.trans (sign_pos hu))
    have hm : 0 < min u v := lt_min hu hv
    rw [sign_pos hu]
    exact sign_pos (by nlinarith [hm, min_le_left u v, min_le_right u v])

/-- Every fixed `SameSignPattern X` stratum in the space of `2 × 2` games is convex. -/
theorem convex_setOf_sameSignPattern_fin_two (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    Convex ℝ {Y : Fin 2 → (Fin 2 → Fin 2) → ℝ | SameSignPattern X Y} := by
  intro Y₁ hY₁ Y₂ hY₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, sameSignPattern_fin_two_iff] at hY₁ hY₂ ⊢
  have hcomb (f : (Fin 2 → (Fin 2 → Fin 2) → ℝ) → ℝ)
      (hf : f (a • Y₁ + b • Y₂) = a * f Y₁ + b * f Y₂)
      (h₁ : SignType.sign (f X) = SignType.sign (f Y₁))
      (h₂ : SignType.sign (f X) = SignType.sign (f Y₂)) :
      SignType.sign (f X) = SignType.sign (f (a • Y₁ + b • Y₂)) := by
    rw [hf, sign_convex_comb (h₁.symm.trans h₂) ha hb hab, ← h₁]
  refine ⟨hcomb twoByTwoDiff₁ (by simp [twoByTwoDiff₁]; ring) hY₁.1 hY₂.1,
    hcomb twoByTwoDiff₂ (by simp [twoByTwoDiff₂]; ring) hY₁.2.1 hY₂.2.1,
    hcomb twoByTwoDiff₃ (by simp [twoByTwoDiff₃]; ring) hY₁.2.2.1 hY₂.2.2.1,
    hcomb twoByTwoDiff₄ (by simp [twoByTwoDiff₄]; ring) hY₁.2.2.2 hY₂.2.2.2⟩

/-- Every fixed `SameSignPattern X` stratum in the space of `2 × 2` games is path-connected
(and in particular connected). -/
theorem isPathConnected_setOf_sameSignPattern_fin_two (X : Fin 2 → (Fin 2 → Fin 2) → ℝ) :
    IsPathConnected {Y : Fin 2 → (Fin 2 → Fin 2) → ℝ | SameSignPattern X Y} :=
  (convex_setOf_sameSignPattern_fin_two X).isPathConnected ⟨X, SameSignPattern.refl X⟩

private lemma orderEmb_strictQuad {a b c d : Fin 8} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    let s : Finset (Fin 8) := {a, b, c, d}
    have hc : s.card = 4 := by
      simp [s, hab.ne, (hab.trans hbc).ne, (hab.trans (hbc.trans hcd)).ne, hbc.ne,
        (hbc.trans hcd).ne, hcd.ne]
    ⇑(s.orderEmbOfFin hc) = ![a, b, c, d] := by
  intro s hc
  symm
  apply Finset.orderEmbOfFin_unique hc
  · intro i; fin_cases i <;> simp [s]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
        | exact absurd hij (by decide)
        | exact hab
        | exact hbc
        | exact hcd
        | exact hab.trans hbc
        | exact hab.trans (hbc.trans hcd)
        | exact hbc.trans hcd

/-- Out of the `70` unordered 4-subsets of rows of the `8 × 4` constraint matrix for `2 × 2` games,
precisely `45` define non-identically-zero maximal minors. -/
theorem card_nonzero_minors_fin_two_eq_45 :
    Set.ncard {s : Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2)) |
      s.card = 4 ∧
        ∃ I : (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2),
          Set.range I = (s : Set (ConstraintRow (fun _ : Fin 2 ↦ Fin 2))) ∧
            ∃ Y : Fin 2 → (Fin 2 → Fin 2) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0} =
      45 := by
  classical
  let goodFinset : Finset (Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2))) :=
    (Finset.powersetCard 4
        (Finset.univ : Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2)))).filter
      fun (s : Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2))) ↦
        ∃ I : (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2),
          Set.range I = (s : Set (ConstraintRow (fun _ : Fin 2 ↦ Fin 2))) ∧
            ∃ Y : Fin 2 → (Fin 2 → Fin 2) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0
  have hset : {s : Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2)) |
      s.card = 4 ∧
        ∃ I : (Fin 2 → Fin 2) → ConstraintRow (fun _ : Fin 2 ↦ Fin 2),
          Set.range I = (s : Set (ConstraintRow (fun _ : Fin 2 ↦ Fin 2))) ∧
            ∃ Y : Fin 2 → (Fin 2 → Fin 2) → ℝ, ((constraintMatrix Y).submatrix I id).det ≠ 0} =
      (goodFinset : Set _) := by
    ext s
    simp [goodFinset, Finset.mem_powersetCard]
  rw [hset, Set.ncard_coe_finset]
  let nzQuads := strictQuads70.filter fun q ↦
    decide ((minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 ≠ 0)
  have hlen : nzQuads.length = 45 := by decide
  have hnodup : nzQuads.Nodup := by decide
  let toFinset (q : Fin 8 × Fin 8 × Fin 8 × Fin 8) :
      Finset (ConstraintRow (fun _ : Fin 2 ↦ Fin 2)) :=
    {rowEquiv₂.symm q.1, rowEquiv₂.symm q.2.1, rowEquiv₂.symm q.2.2.1, rowEquiv₂.symm q.2.2.2}
  rw [← hlen, ← List.toFinset_card_of_nodup hnodup]
  refine (Finset.card_bij (fun q _ ↦ toFinset q) ?_ ?_ ?_).symm
  · intro q hq
    rw [List.mem_toFinset, List.mem_filter] at hq
    have hq70 := hq.1
    have hnz : (minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 ≠ 0 := of_decide_eq_true hq.2
    obtain ⟨h12, h23, h34⟩ := (mem_strictQuads70_iff _ _ _ _).mp hq70
    have hcard : (toFinset q).card = 4 := by
      simp [toFinset, h12.ne, (h12.trans h23).ne, (h12.trans (h23.trans h34)).ne, h23.ne,
        (h23.trans h34).ne, h34.ne]
    simp only [goodFinset, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, hcard⟩, probeI q.1 q.2.1 q.2.2.1 q.2.2.2, ?_,
      payoffOfDiffs ![1, 1, 1, 1], ?_⟩
    · ext x
      simp only [Set.mem_range, Finset.mem_coe, toFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨a, rfl⟩
        rcases hc : colEquiv₂ a with ⟨n, hn⟩
        interval_cases n <;> simp [probeI, hc]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨colEquiv₂.symm 0, by simp [probeI]⟩
        · exact ⟨colEquiv₂.symm 1, by simp [probeI]⟩
        · exact ⟨colEquiv₂.symm 2, by simp [probeI]⟩
        · exact ⟨colEquiv₂.symm 3, by simp [probeI]⟩
    · let Y1 := payoffOfDiffs ![1, 1, 1, 1]
      have hY1 := twoByTwoDiffs_payoffOfDiffs ![1, 1, 1, 1]
      have hsub : ((constraintMatrix Y1).submatrix (probeI q.1 q.2.1 q.2.2.1 q.2.2.2) id).det =
          ((Matrix.of fun i j ↦ evalTerm4 (twoByTwoDiffs Y1)
            (entryTerm₂ (![q.1, q.2.1, q.2.2.1, q.2.2.2] i) j))).det := by
        rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm]
        congr 1; ext i j
        simp [probeI, colEquiv₂.apply_symm_apply, constraintMatrix_fin_two_entry]
      rw [hsub, (det_strictQuad Y1 q hq70).1, evalTerm4, hY1]
      simp [hnz]
  · intro q₁ hq₁ q₂ hq₂ heq
    rw [List.mem_toFinset, List.mem_filter] at hq₁ hq₂
    obtain ⟨h1a, h1b, h1c⟩ := (mem_strictQuads70_iff _ _ _ _).mp hq₁.1
    obtain ⟨h2a, h2b, h2c⟩ := (mem_strictQuads70_iff _ _ _ _).mp hq₂.1
    let s₁ : Finset (Fin 8) := {q₁.1, q₁.2.1, q₁.2.2.1, q₁.2.2.2}
    let s₂ : Finset (Fin 8) := {q₂.1, q₂.2.1, q₂.2.2.1, q₂.2.2.2}
    have hs_eq : s₁ = s₂ := by
      simpa [toFinset, s₁, s₂, Finset.image_insert, Finset.image_singleton] using
        congrArg (Finset.image rowEquiv₂) heq
    have hc₁ : s₁.card = 4 := by
      simp [s₁, h1a.ne, (h1a.trans h1b).ne, (h1a.trans (h1b.trans h1c)).ne, h1b.ne,
        (h1b.trans h1c).ne, h1c.ne]
    have hc₂ : s₂.card = 4 := by
      simp [s₂, h2a.ne, (h2a.trans h2b).ne, (h2a.trans (h2b.trans h2c)).ne, h2b.ne,
        (h2b.trans h2c).ne, h2c.ne]
    have ho₁ := orderEmb_strictQuad h1a h1b h1c
    have ho₂ := orderEmb_strictQuad h2a h2b h2c
    have h_emb : ∀ (u v : Finset (Fin 8)) (huv : u = v) (hu : u.card = 4) (hv : v.card = 4)
        (i : Fin 4), (u.orderEmbOfFin hu) i = (v.orderEmbOfFin hv) i := by
      rintro u _ rfl _ _ _; rfl
    have ho' : ![q₁.1, q₁.2.1, q₁.2.2.1, q₁.2.2.2] = ![q₂.1, q₂.2.1, q₂.2.2.1, q₂.2.2.2] := by
      rw [← ho₁, ← ho₂]
      exact funext (h_emb s₁ s₂ hs_eq hc₁ hc₂)
    exact Prod.ext (congrFun ho' 0) (Prod.ext (congrFun ho' 1)
      (Prod.ext (congrFun ho' 2) (congrFun ho' 3)))
  · intro s hs
    simp only [goodFinset, Finset.mem_filter, Finset.mem_powersetCard] at hs
    obtain ⟨_, I, hrange, Y, hdetY⟩ := hs
    have hinj : Function.Injective (fun i ↦ rowEquiv₂ (I (colEquiv₂.symm i))) := by
      intro i₁ i₂ hreq
      by_contra hne
      apply hdetY
      rw [← Matrix.det_submatrix_equiv_self colEquiv₂.symm]
      exact Matrix.det_zero_of_row_eq hne (by ext j; simp [rowEquiv₂.injective hreq])
    obtain ⟨q, _, hq70, hset, hdet, _⟩ := det_submatrix_inj_eq I hinj
    have hnz : (minorTerm4 ![q.1, q.2.1, q.2.2.1, q.2.2.2]).1 ≠ 0 := by
      intro h0
      apply hdetY
      rw [hdet Y, evalTerm4, h0]
      simp
    refine ⟨q, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hq70, decide_eq_true hnz⟩), ?_⟩
    rw [show toFinset q = Finset.univ.image I from hset]
    ext x
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact Finset.mem_coe.mp (hrange ▸ Set.mem_range_self a)
    · intro hx
      obtain ⟨a, ha⟩ := hrange.symm ▸ (Finset.mem_coe.mpr hx)
      exact ⟨a, Finset.mem_univ a, ha⟩

end GenericTwoByTwo

end Papers.arxiv_2608_04924

end
