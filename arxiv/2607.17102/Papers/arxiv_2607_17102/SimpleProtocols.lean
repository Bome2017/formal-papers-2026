module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Steven E. Landsburg, "Some Integer Sequences Arising From Game Theory", arXiv:2607.17102v1 (2026),
https://arxiv.org/abs/2607.17102. Original paper copyright (c) 2026 Steven E. Landsburg, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2607_17102/README.md. -/

public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Papers.arxiv_2607_17102.Defs

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Simple Protocols, Recurrences, and Generating Functions (`arXiv:2607.17102v1`, Sections 1–2)

Formalization of Proposition 1.3 (Section 1) and Section 2 of Steven E. Landsburg,
*Some Integer Sequences Arising From Game Theory* (`arXiv:2607.17102v1`). See
`Papers.«arxiv-2607.17102».ProtocolFormula` for Construction 1.4 and Theorem 1.5.

## Main declarations

- `Papers.«arxiv-2607.17102».tNum_comm`, `Papers.«arxiv-2607.17102».tNum_eq_zero_of_gt`: symmetry
  and degree-bound vanishing of $t(i, j)$.
- `Papers.«arxiv-2607.17102».fNum`, `Papers.«arxiv-2607.17102».gNum`,
  `Papers.«arxiv-2607.17102».hNum`: ending-symbol protocol counts and their mutual recurrences.
- `Papers.«arxiv-2607.17102».tNumInt_rec`, `Papers.«arxiv-2607.17102».tNum_rec_of_ge_two`: explicit
  two-step recurrences for $t(i, j)$.
- `Papers.«arxiv-2607.17102».fSeries`, `Papers.«arxiv-2607.17102».gSeries`,
  `Papers.«arxiv-2607.17102».hSeries`, `Papers.«arxiv-2607.17102».tSeries`,
  `Papers.«arxiv-2607.17102».uSeries`, `Papers.«arxiv-2607.17102».denomSeries`: bivariate
  generating functions in `PowerSeries (Polynomial ℤ)` and their rational identities.
- `Papers.«arxiv-2607.17102».tNum_le_choose`: upper bound $t(i, j) \le \binom{2j + 1}{i}$.

## Source correspondence

All references point to `vercounts-arxiv.tex`:
- Section 1, Proposition 1.3 (`lines 104–111`): `tNum_comm`, `tNum_eq_zero_of_gt` (Construction 1.4
  and Theorem 1.5 are formalized in `Papers/arxiv-2607.17102/ProtocolFormula.lean`).
- Section 2, Ending-symbol recurrences (`lines 154–165`): `fNum`, `gNum`, `hNum`,
  `tNum_eq_fNum_add_gNum_add_hNum`, `fNum_rec`, `gNum_rec`, `hNum_rec`.
- Section 2, Generating functions (`lines 167–178`, eq. `(2.1)`): `denomSeries`, `fSeries`,
  `gSeries`, `hSeries`, `tSeries`, `fSeries_mul_denomSeries`, `gSeries_mul_denomSeries`,
  `hSeries_mul_denomSeries`, `tSeries_eq_one_add`, `tSeries_mul_denomSeries`.
- Section 2, Explicit $t$-number recursion & table (`lines 179–205`): `tNum_zero_zero`,
  `tNum_zero_one`, `tNum_one_zero`, `tNum_eq_zero_of_ge_two_zero`,
  `tNum_eq_zero_of_zero_ge_two`, `tNum_one_one`, `tNum_one_two`, `tNum_two_one`, `tNumInt_rec`,
  `tNum_rec_of_ge_two`, `tNum_add_two_add_two`, and table values `tNum_two_two` through
  `tNum_five_five`.
- Section 2, Theorem 2.1 (`lines 212–228`, eq. `(2.2)`): `uSeries`,
  `uSeries_mul_one_sub`, `uSeries_sub_tSeries_mul`, `tNum_le_choose`.
-/

@[expose] public section

namespace Papers.arxiv_2607_17102

/-! ### Symmetry, vanishing, and Proposition 1.3 -/

private lemma not_solo_pair_swap (x y : ProtocolSymbol) :
    (¬(x.swap = .A ∧ y.swap = .A) ∧ ¬(x.swap = .B ∧ y.swap = .B)) ↔
      (¬(x = .A ∧ y = .A) ∧ ¬(x = .B ∧ y = .B)) := by cases x <;> cases y <;> decide

private lemma isNoAdjacentSolo_map_swap :
    ∀ w : List ProtocolSymbol, IsNoAdjacentSolo (w.map ProtocolSymbol.swap) ↔ IsNoAdjacentSolo w
  | [] | [_] => by simp
  | x :: y :: rest => by
    have ih : IsNoAdjacentSolo (y.swap :: rest.map ProtocolSymbol.swap) ↔
        IsNoAdjacentSolo (y :: rest) := isNoAdjacentSolo_map_swap (y :: rest)
    simp only [List.map_cons, isNoAdjacentSolo_cons_cons]
    rw [ih, ← and_assoc, ← and_assoc, not_solo_pair_swap]

private lemma countA_map_swap (w : List ProtocolSymbol) :
    countA (w.map ProtocolSymbol.swap) = countB w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

private lemma countB_map_swap (w : List ProtocolSymbol) :
    countB (w.map ProtocolSymbol.swap) = countA w := by
  induction w with | nil => rfl | cons _ _ ih => simp [ih]

private lemma isSimpleProtocol_map_swap {i j : ℕ} {w : List ProtocolSymbol}
    (hw : IsSimpleProtocol i j w) : IsSimpleProtocol j i (w.map ProtocolSymbol.swap) :=
  ⟨(isNoAdjacentSolo_map_swap w).mpr hw.1, (countA_map_swap w).trans hw.2.2,
    (countB_map_swap w).trans hw.2.1⟩

/-- Equivalence between `SimpleProtocol i j` and `SimpleProtocol j i` induced by swapping Alice's
and Bob's roles at every stage. -/
def SimpleProtocol.swapEquiv (i j : ℕ) : SimpleProtocol i j ≃ SimpleProtocol j i where
  toFun p := ⟨p.1.map ProtocolSymbol.swap, by exact isSimpleProtocol_map_swap p.2⟩
  invFun p := ⟨p.1.map ProtocolSymbol.swap, by exact isSimpleProtocol_map_swap p.2⟩
  left_inv p := Subtype.ext <| by simp [List.map_map, Function.comp_def]
  right_inv p := Subtype.ext <| by simp [List.map_map, Function.comp_def]
@[simp] theorem SimpleProtocol.swapEquiv_apply_val {i j : ℕ} (p : SimpleProtocol i j) :
    (SimpleProtocol.swapEquiv i j p).1 = p.1.map ProtocolSymbol.swap := rfl
@[simp] theorem SimpleProtocol.swapEquiv_symm (i j : ℕ) :
    (SimpleProtocol.swapEquiv i j).symm = SimpleProtocol.swapEquiv j i := rfl

/-- Symmetry of the $t$-numbers: $t(i, j) = t(j, i)$. -/
theorem tNum_comm (i j : ℕ) : tNum i j = tNum j i :=
  Fintype.card_congr (SimpleProtocol.swapEquiv i j)

/-- Symmetry of the integer-indexed $t$-numbers: $t(i, j) = t(j, i)$. -/
theorem tNumInt_comm (i j : ℤ) : tNumInt i j = tNumInt j i := by
  simp only [tNumInt_def, and_comm (a := 0 ≤ i)]
  split_ifs
  · exact tNum_comm _ _
  · rfl

private def startsWithABonus : List ProtocolSymbol → ℕ | .A :: _ => 1 | _ => 0

private lemma startsWithABonus_le_one (w : List ProtocolSymbol) : startsWithABonus w ≤ 1 := by
  cases w with | nil => simp [startsWithABonus] | cons s _ => cases s <;> simp [startsWithABonus]

private lemma countA_le_two_mul_countB_aux :
    ∀ w : List ProtocolSymbol, IsNoAdjacentSolo w → countA w ≤ 2 * countB w + startsWithABonus w
  | [], _ => by simp [startsWithABonus]
  | [s], _ => by cases s <;> simp [startsWithABonus]
  | s :: t :: rest, h => by
    obtain ⟨hAA, _, hrest⟩ := h
    have ih := countA_le_two_mul_countB_aux (t :: rest) hrest
    cases s <;> cases t <;> simp_all [startsWithABonus] <;> omega

/-- In any stage word with no adjacent solo moves, Alice's move count is at most `2 * countB w + 1`.
-/
theorem countA_le_two_mul_countB_add_one {w : List ProtocolSymbol} (hw : IsNoAdjacentSolo w) :
    countA w ≤ 2 * countB w + 1 :=
  (countA_le_two_mul_countB_aux w hw).trans (Nat.add_le_add_left (startsWithABonus_le_one w) _)

/-- Vanishing of $t(i, j)$ when $i > 2j + 1$: if Bob makes $j$ moves, Alice can make at most
$2j + 1$ moves in any simple protocol. -/
theorem tNum_eq_zero_of_gt {i j : ℕ} (h : 2 * j + 1 < i) : tNum i j = 0 := by
  rw [tNum_def, Fintype.card_eq_zero_iff]
  exact ⟨fun ⟨w, hw, _, _⟩ ↦ by have hbound := countA_le_two_mul_countB_add_one hw; omega⟩

/-- Symmetric vanishing of $t(i, j)$ when $j > 2i + 1$. -/
theorem tNum_eq_zero_of_gt' {i j : ℕ} (h : 2 * i + 1 < j) : tNum i j = 0 := by
  rw [tNum_comm]; exact tNum_eq_zero_of_gt h

/-! ### 3. Section 2: Ending-symbol counts and explicit recurrences -/

/-- Number of simple `(i, j)`-protocols ending with solo Alice move `.A`. -/
def fNum (i j : ℕ) : ℕ := Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .A }
/-- Unfolding equation for `fNum`. -/
theorem fNum_def (i j : ℕ) :
    fNum i j = Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .A } := rfl
/-- Number of simple `(i, j)`-protocols ending with solo Bob move `.B`. -/
def gNum (i j : ℕ) : ℕ := Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .B }
/-- Unfolding equation for `gNum`. -/
theorem gNum_def (i j : ℕ) :
    gNum i j = Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .B } := rfl
/-- Number of simple `(i, j)`-protocols ending with simultaneous move `.AB`. -/
def hNum (i j : ℕ) : ℕ := Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .AB }
/-- Unfolding equation for `hNum`. -/
theorem hNum_def (i j : ℕ) :
    hNum i j = Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .AB } := rfl

private lemma isSimpleProtocol_nil_iff (i j : ℕ) : IsSimpleProtocol i j [] ↔ i = 0 ∧ j = 0 := by
  simp [isSimpleProtocol_iff, eq_comm]

private lemma simpleProtocol_eq_nil {p : SimpleProtocol 0 0} : p.1 = [] :=
  List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero p.length_le)

/-- Unique empty simple `(0, 0)`-protocol: $t(0, 0) = 1$. -/
@[simp] theorem tNum_zero_zero : tNum 0 0 = 1 := by
  rw [tNum_def, Fintype.card_eq_one_iff]
  exact ⟨⟨[], by simp⟩, fun _ ↦ Subtype.ext simpleProtocol_eq_nil⟩

private lemma simpleProtocol_ne_nil {i j : ℕ} (h : (i, j) ≠ (0, 0)) (p : SimpleProtocol i j) :
    p.1 ≠ [] := fun hnil ↦ by
  have hp := p.2; rw [hnil, isSimpleProtocol_nil_iff] at hp; exact h (Prod.ext hp.1 hp.2)

/-- For every `(i, j) ≠ (0, 0)`, every simple `(i, j)`-protocol is nonempty and ends in `.A`,
`.B`, or `.AB`, giving $t(i, j) = f(i, j) + g(i, j) + h(i, j)$. -/
theorem tNum_eq_fNum_add_gNum_add_hNum {i j : ℕ} (h : (i, j) ≠ (0, 0)) :
    tNum i j = fNum i j + gNum i j + hNum i j := by
  rw [tNum_def, fNum, gNum, hNum]
  let S (s : ProtocolSymbol) : Finset (SimpleProtocol i j) :=
    Finset.univ.filter fun p : SimpleProtocol i j ↦ p.1.getLast? = some s
  have hcard (s : ProtocolSymbol) :
      Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some s } = (S s).card :=
    Fintype.card_of_subtype (S s) fun p ↦ by simp [S]
  rw [hcard .A, hcard .B, hcard .AB]
  have hd (s₁ s₂ : ProtocolSymbol) (hne : s₁ ≠ s₂) : Disjoint (S s₁) (S s₂) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (Option.some.inj (h1.symm.trans h2))
  rw [← Finset.card_union_of_disjoint (hd .A .B (by decide)),
    ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
      ⟨hd .A .AB (by decide), hd .B .AB (by decide)⟩)]
  have huniv : S .A ∪ S .B ∪ S .AB = Finset.univ := by
    ext p; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hne := simpleProtocol_ne_nil h p
    rw [List.getLast?_eq_getLast_of_ne_nil hne]; cases p.1.getLast hne <;> simp
  rw [huniv, Finset.card_univ]

private def swapLastEquiv (i j : ℕ) (s : ProtocolSymbol) :
    { p : SimpleProtocol i j // p.1.getLast? = some s } ≃
      { p : SimpleProtocol j i // p.1.getLast? = some s.swap } where
  toFun x := ⟨SimpleProtocol.swapEquiv i j x.1, by simp [List.getLast?_map, x.2]⟩
  invFun x := ⟨SimpleProtocol.swapEquiv j i x.1, by simp [List.getLast?_map, x.2]⟩
  left_inv x := Subtype.ext ((SimpleProtocol.swapEquiv i j).left_inv x.1)
  right_inv x := Subtype.ext ((SimpleProtocol.swapEquiv i j).right_inv x.1)

/-- Symmetry between `fNum` and `gNum` under player swap: $g(i, j) = f(j, i)$. -/
theorem gNum_eq_fNum_swap (i j : ℕ) : gNum i j = fNum j i :=
  Fintype.card_congr (swapLastEquiv i j .B)
/-- Symmetry of `hNum` under player swap: $h(i, j) = h(j, i)$. -/
theorem hNum_comm (i j : ℕ) : hNum i j = hNum j i := Fintype.card_congr (swapLastEquiv i j .AB)

private lemma card_last_zero_of_hasA {s : ProtocolSymbol} (hs : s.hasA = true) (j : ℕ) :
    Fintype.card { p : SimpleProtocol 0 j // p.1.getLast? = some s } = 0 := by
  rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨⟨w, _, hA, _⟩, hlast⟩ ↦ ?_⟩
  cases w using List.reverseRecOn with
  | nil => simp at hlast
  | append_singleton u t =>
    simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast; simp [hs] at hA

/-- Vanishing of `fNum 0 j`: a word ending in `.A` has `countA ≥ 1`. -/
@[simp] theorem fNum_zero_left (j : ℕ) : fNum 0 j = 0 := card_last_zero_of_hasA rfl j
/-- Vanishing of `gNum i 0`: a word ending in `.B` has `countB ≥ 1`. -/
@[simp] theorem gNum_zero_right (i : ℕ) : gNum i 0 = 0 := by rw [gNum_eq_fNum_swap, fNum_zero_left]
/-- Vanishing of `hNum 0 j`: a word ending in `.AB` has `countA ≥ 1`. -/
@[simp] theorem hNum_zero_left (j : ℕ) : hNum 0 j = 0 := card_last_zero_of_hasA rfl j
/-- Vanishing of `hNum i 0`: a word ending in `.AB` has `countB ≥ 1`. -/
@[simp] theorem hNum_zero_right (i : ℕ) : hNum i 0 = 0 := by rw [hNum_comm, hNum_zero_left]

private lemma isNoAdjacentSolo_append_singleton :
    ∀ (u : List ProtocolSymbol) (s : ProtocolSymbol),
      IsNoAdjacentSolo (u ++ [s]) ↔ IsNoAdjacentSolo u ∧
        (∀ t, u.getLast? = some t → ¬(t = .A ∧ s = .A) ∧ ¬(t = .B ∧ s = .B))
  | [], _ | [_], _ => by simp
  | x :: y :: rest, s => by
    have ih : IsNoAdjacentSolo (y :: (rest ++ [s])) ↔ IsNoAdjacentSolo (y :: rest) ∧
        (∀ t, (y :: rest).getLast? = some t → ¬(t = .A ∧ s = .A) ∧ ¬(t = .B ∧ s = .B)) :=
      isNoAdjacentSolo_append_singleton (y :: rest) s
    have hlast : (x :: y :: rest).getLast? = (y :: rest).getLast? := List.getLast?_cons_cons
    simp only [List.cons_append, isNoAdjacentSolo_cons_cons, hlast, ih]; tauto

private lemma simpleProtocol_singleton_A {p : SimpleProtocol 1 0} : p.1 = [.A] := by
  rcases p with ⟨w, _, hA, hB⟩
  have hlen : w.length ≤ 1 := by have h := length_le_countA_add_countB w; omega
  cases w with
  | nil => simp at hA
  | cons s rest =>
    obtain rfl : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    cases s
    · rfl
    · simp at hA
    · simp at hB

/-- Initial condition $f(1, 0) = 1$, witnessed by the unique protocol `[.A]`. -/
@[simp] theorem fNum_one_zero : fNum 1 0 = 1 := by
  rw [fNum, Fintype.card_eq_one_iff]
  exact ⟨⟨⟨[.A], by simp⟩, rfl⟩,
    fun _ ↦ Subtype.ext (Subtype.ext simpleProtocol_singleton_A)⟩
/-- Initial condition $g(0, 1) = 1$, witnessed by the unique protocol `[.B]`. -/
@[simp] theorem gNum_zero_one : gNum 0 1 = 1 := by rw [gNum_eq_fNum_swap, fNum_one_zero]
/-- Initial condition $g(1, 0) = 0$. -/
theorem gNum_one_zero : gNum 1 0 = 0 := gNum_zero_right 1
/-- Initial condition $f(0, 1) = 0$. -/
theorem fNum_zero_one : fNum 0 1 = 0 := fNum_zero_left 1

private lemma fgh_zero_of_tNum_zero {i j : ℕ} (hne : (i, j) ≠ (0, 0)) (ht : tNum i j = 0) :
    fNum i j = 0 ∧ gNum i j = 0 ∧ hNum i j = 0 := by
  rw [tNum_eq_fNum_add_gNum_add_hNum hne] at ht; omega

/-- For $i \ge 2$, there is no simple `(i, 0)`-protocol ending in `.A`, so $f(i, 0) = 0$. -/
theorem fNum_eq_zero_of_ge_two_zero {i : ℕ} (hi : 2 ≤ i) : fNum i 0 = 0 :=
  (fgh_zero_of_tNum_zero (fun h ↦ by have := (Prod.mk.inj h).1; omega)
    (tNum_eq_zero_of_gt (by omega))).1
/-- For $j \ge 2$, there is no simple `(0, j)`-protocol ending in `.B`, so $g(0, j) = 0$. -/
theorem gNum_eq_zero_of_zero_ge_two {j : ℕ} (hj : 2 ≤ j) : gNum 0 j = 0 := by
  rw [gNum_eq_fNum_swap]; exact fNum_eq_zero_of_ge_two_zero hj

private lemma dropLast_simple_of_last_A {i j : ℕ} {w : List ProtocolSymbol}
    (hw : IsSimpleProtocol (i + 1) j w) (hlast : w.getLast? = some .A) :
    IsSimpleProtocol i j w.dropLast := by
  rcases hw with ⟨hadj, hA, hB⟩; cases w using List.reverseRecOn with
  | nil => simp at hlast
  | append_singleton u s =>
    simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast
    have hu := (isNoAdjacentSolo_append_singleton u .A).mp hadj; simp only [List.dropLast_concat]
    simp only [countA_append, countA_singleton, ProtocolSymbol.hasA_A, ↓reduceIte, countB_append,
      countB_singleton, ProtocolSymbol.hasB_A, Bool.false_eq_true, add_zero] at hA hB
    exact ⟨hu.1, by omega, hB⟩

private lemma dropLast_last_B_or_AB_of_last_A {i j : ℕ} (h : (i, j) ≠ (0, 0))
    {w : List ProtocolSymbol} (hw : IsSimpleProtocol (i + 1) j w) (hlast : w.getLast? = some .A) :
    w.dropLast.getLast? = some .B ∨ w.dropLast.getLast? = some .AB := by
  rcases hw with ⟨hadj, hA, hB⟩; cases w using List.reverseRecOn with
  | nil => simp at hlast
  | append_singleton u s =>
    simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast
    simp only [List.dropLast_concat]
    have hu := (isNoAdjacentSolo_append_singleton u .A).mp hadj
    match hs : u.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff] at hs; subst hs
      simp only [List.nil_append, countA_singleton, ProtocolSymbol.hasA_A, ↓reduceIte,
        countB_singleton, ProtocolSymbol.hasB_A, Bool.false_eq_true] at hA hB
      exact False.elim (h (Prod.ext (by omega) hB.symm))
    | some .A => exact False.elim ((hu.2 .A hs).1 ⟨rfl, rfl⟩)
    | some .B => exact Or.inl rfl
    | some .AB => exact Or.inr rfl

private lemma append_A_simple {i j : ℕ} {u : List ProtocolSymbol} (hu : IsSimpleProtocol i j u)
    (hlast : u.getLast? = some .B ∨ u.getLast? = some .AB) :
    IsSimpleProtocol (i + 1) j (u ++ [.A]) := by
  rcases hu with ⟨hadj, hA, hB⟩
  refine ⟨(isNoAdjacentSolo_append_singleton u .A).mpr ⟨hadj, ?_⟩, by simp [hA], by simp [hB]⟩
  intro t ht; rcases hlast with hB' | hAB'
  · rw [hB'] at ht; injection ht with ht'; subst ht'; decide
  · rw [hAB'] at ht; injection ht with ht'; subst ht'; decide

/-- Recurrence for `fNum`: for `(i, j) ≠ (0, 0)`, $f(i + 1, j) = g(i, j) + h(i, j)$. -/
theorem fNum_succ_of_ne {i j : ℕ} (h : (i, j) ≠ (0, 0)) : fNum (i + 1) j = gNum i j + hNum i j := by
  have hmid : fNum (i + 1) j =
      Fintype.card { p : SimpleProtocol i j // p.1.getLast? = some .B ∨ p.1.getLast? = some .AB } :=
    Fintype.card_congr
      { toFun := fun ⟨p, hp⟩ ↦ ⟨⟨p.1.dropLast, dropLast_simple_of_last_A p.2 hp⟩,
          dropLast_last_B_or_AB_of_last_A h p.2 hp⟩
        invFun := fun ⟨q, hq⟩ ↦ ⟨⟨q.1 ++ [.A], append_A_simple q.2 hq⟩, by simp⟩
        left_inv := fun ⟨⟨w, _⟩, hp⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext; cases w using List.reverseRecOn with
          | nil => simp at hp
          | append_singleton u s =>
            simp only [List.getLast?_concat, Option.some.injEq] at hp; subst hp; simp
        right_inv := fun _ ↦ Subtype.ext (Subtype.ext (by simp)) }
  rw [hmid, gNum, hNum]
  let S (s : ProtocolSymbol) : Finset (SimpleProtocol i j) :=
    Finset.univ.filter fun p : SimpleProtocol i j ↦ p.1.getLast? = some s
  rw [Fintype.card_of_subtype (S .B ∪ S .AB) fun p ↦ by simp [S],
    Fintype.card_of_subtype (S .B) fun p ↦ by simp [S],
    Fintype.card_of_subtype (S .AB) fun p ↦ by simp [S],
    Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by
      rw [h1] at h2; injection h2 with h'; cases h')]

/-- Recurrence for `fNum`: for `1 ≤ i` and `(i, j) ≠ (1, 0)`,
$f(i, j) = g(i - 1, j) + h(i - 1, j)$. -/
theorem fNum_rec {i j : ℕ} (hi : 1 ≤ i) (hne : (i, j) ≠ (1, 0)) :
    fNum i j = gNum (i - 1) j + hNum (i - 1) j := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  simpa using fNum_succ_of_ne fun h ↦
    hne (Prod.ext (by have := (Prod.mk.inj h).1; omega) (Prod.mk.inj h).2)

/-- Recurrence for `gNum`: for `(i, j) ≠ (0, 0)`, $g(i, j + 1) = f(i, j) + h(i, j)$. -/
theorem gNum_succ_of_ne {i j : ℕ} (h : (i, j) ≠ (0, 0)) : gNum i (j + 1) = fNum i j + hNum i j := by
  rw [gNum_eq_fNum_swap,
    fNum_succ_of_ne (fun h' ↦ h (Prod.ext (Prod.mk.inj h').2 (Prod.mk.inj h').1)),
    ← gNum_eq_fNum_swap, hNum_comm j i]

/-- Recurrence for `gNum`: for `1 ≤ j` and `(i, j) ≠ (0, 1)`,
$g(i, j) = f(i, j - 1) + h(i, j - 1)$. -/
theorem gNum_rec {i j : ℕ} (hj : 1 ≤ j) (hne : (i, j) ≠ (0, 1)) :
    gNum i j = fNum i (j - 1) + hNum i (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  simpa using gNum_succ_of_ne fun h ↦
    hne (Prod.ext (Prod.mk.inj h).1 (by have := (Prod.mk.inj h).2; omega))

/-- Appending `.AB` gives a bijection between all simple `(i, j)`-protocols and simple
`(i + 1, j + 1)`-protocols ending in `.AB`: $h(i + 1, j + 1) = t(i, j)$. -/
theorem hNum_succ_succ_eq_tNum (i j : ℕ) : hNum (i + 1) (j + 1) = tNum i j := by
  rw [hNum, tNum_def]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨w, hw, hA, hB⟩, hlast⟩ ↦ ⟨w.dropLast, ?_⟩
      invFun := fun ⟨u, hu, hA, hB⟩ ↦ ⟨⟨u ++ [.AB], ?_⟩, by simp⟩
      left_inv := fun ⟨⟨w, _⟩, hlast⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; cases w using List.reverseRecOn with
        | nil => simp at hlast
        | append_singleton u s =>
          simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast; simp
      right_inv := fun ⟨u, _⟩ ↦ Subtype.ext (by simp) }
  · cases w using List.reverseRecOn with
    | nil => simp at hlast
    | append_singleton u s =>
      simp only [List.getLast?_concat, Option.some.injEq] at hlast; subst hlast
      have hadj := (isNoAdjacentSolo_append_singleton u .AB).mp hw; simp only [List.dropLast_concat]
      simp only [countA_append, countA_singleton, ProtocolSymbol.hasA_AB, ↓reduceIte,
        countB_append, countB_singleton, ProtocolSymbol.hasB_AB] at hA hB
      exact ⟨hadj.1, by omega, by omega⟩
  · refine ⟨(isNoAdjacentSolo_append_singleton u .AB).mpr ⟨hu, ?_⟩, by simp [hA], by simp [hB]⟩
    intro t _; cases t <;> decide

/-- Initial condition $h(1, 1) = 1$, witnessed by the unique protocol `[.AB]`. -/
@[simp] theorem hNum_one_one : hNum 1 1 = 1 := by rw [hNum_succ_succ_eq_tNum, tNum_zero_zero]
/-- Recurrence for `hNum`: for `(i, j) ≠ (0, 0)`,
$h(i + 1, j + 1) = f(i, j) + g(i, j) + h(i, j)$. -/
theorem hNum_succ_succ_of_ne {i j : ℕ} (h : (i, j) ≠ (0, 0)) :
    hNum (i + 1) (j + 1) = fNum i j + gNum i j + hNum i j := by
  rw [hNum_succ_succ_eq_tNum, tNum_eq_fNum_add_gNum_add_hNum h]
/-- Recurrence for `hNum`: for `1 ≤ i`, `1 ≤ j`, and `(i, j) ≠ (1, 1)`,
$h(i, j) = f(i - 1, j - 1) + g(i - 1, j - 1) + h(i - 1, j - 1)$. -/
theorem hNum_rec {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : (i, j) ≠ (1, 1)) :
    hNum i j = fNum (i - 1) (j - 1) + gNum (i - 1) (j - 1) + hNum (i - 1) (j - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 1 := ⟨j - 1, by omega⟩
  simpa using hNum_succ_succ_of_ne fun h ↦ hne (Prod.ext (by have := (Prod.mk.inj h).1; omega)
    (by have := (Prod.mk.inj h).2; omega))

/-- Base value $t(1, 0) = 1$. -/
@[simp] theorem tNum_one_zero : tNum 1 0 = 1 := by
  rw [tNum_eq_fNum_add_gNum_add_hNum (by decide)]; simp
/-- Base value $t(0, 1) = 1$. -/
@[simp] theorem tNum_zero_one : tNum 0 1 = 1 := by rw [tNum_comm, tNum_one_zero]
/-- Boundary vanishing $t(i, 0) = 0$ for all $i \ge 2$. -/
theorem tNum_eq_zero_of_ge_two_zero {i : ℕ} (hi : 2 ≤ i) : tNum i 0 = 0 :=
  tNum_eq_zero_of_gt (by omega)
/-- Boundary vanishing $t(0, j) = 0$ for all $j \ge 2$. -/
theorem tNum_eq_zero_of_zero_ge_two {j : ℕ} (hj : 2 ≤ j) : tNum 0 j = 0 :=
  tNum_eq_zero_of_gt' (by omega)

private lemma fNum_one_one : fNum 1 1 = 1 := by rw [fNum_succ_of_ne (by decide)]; simp
private lemma gNum_one_one : gNum 1 1 = 1 := by rw [gNum_succ_of_ne (by decide)]; simp

/-- Base value $t(1, 1) = 3$. -/
@[simp] theorem tNum_one_one : tNum 1 1 = 3 := by
  rw [tNum_eq_fNum_add_gNum_add_hNum (by decide), fNum_one_one, gNum_one_one, hNum_one_one]
/-- Base value $t(2, 1) = 3$. -/
@[simp] theorem tNum_two_one : tNum 2 1 = 3 := by
  have hf21 : fNum 2 1 = 2 := by rw [fNum_succ_of_ne (by decide), gNum_one_one, hNum_one_one]
  have hg21 : gNum 2 1 = 0 := by
    rw [gNum_succ_of_ne (by decide), fNum_eq_zero_of_ge_two_zero (by decide : 2 ≤ 2),
      hNum_zero_right]
  have hh21 : hNum 2 1 = 1 := by rw [hNum_succ_succ_eq_tNum, tNum_one_zero]
  rw [tNum_eq_fNum_add_gNum_add_hNum (by decide), hf21, hg21, hh21]
/-- Base value $t(1, 2) = 3$. -/
@[simp] theorem tNum_one_two : tNum 1 2 = 3 := by rw [tNum_comm, tNum_two_one]

/-! ### 4. Bivariate generating functions in `PowerSeries (Polynomial ℤ)` -/

private noncomputable def rowPoly (c : ℕ → ℕ → ℕ) (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (c i j : ℤ)

private lemma coeff_rowPoly {c : ℕ → ℕ → ℕ} (hc : ∀ i j : ℕ, 2 * j + 1 < i → c i j = 0) (j i : ℕ) :
    (rowPoly c j).coeff i = (c i j : ℤ) := by
  rw [rowPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
  by_cases hi : i < 2 * j + 2
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki; simp [hki]
    · intro hmem; exact absurd (Finset.mem_range.mpr hi) hmem
  · rw [Finset.sum_eq_zero, hc i j (by omega), Nat.cast_zero]
    intro k hk; rw [Finset.mem_range] at hk; simp [show k ≠ i by omega]

/-- The `y^j` coefficient polynomial of $F(x, y) = \sum_{i, j \ge 0} f(i, j) x^i y^j$. -/
noncomputable def fRowPoly (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (fNum i j : ℤ)
/-- Unfolding equation for `fRowPoly`. -/
theorem fRowPoly_def (j : ℕ) :
    fRowPoly j = ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (fNum i j : ℤ) := rfl
/-- The `y^j` coefficient polynomial of $G(x, y) = \sum_{i, j \ge 0} g(i, j) x^i y^j$. -/
noncomputable def gRowPoly (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (gNum i j : ℤ)
/-- Unfolding equation for `gRowPoly`. -/
theorem gRowPoly_def (j : ℕ) :
    gRowPoly j = ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (gNum i j : ℤ) := rfl
/-- The `y^j` coefficient polynomial of $H(x, y) = \sum_{i, j \ge 0} h(i, j) x^i y^j$. -/
noncomputable def hRowPoly (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (hNum i j : ℤ)
/-- Unfolding equation for `hRowPoly`. -/
theorem hRowPoly_def (j : ℕ) :
    hRowPoly j = ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (hNum i j : ℤ) := rfl
/-- The `y^j` coefficient polynomial of $T(x, y) = \sum_{i, j \ge 0} t(i, j) x^i y^j$. -/
noncomputable def tRowPoly (j : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (tNum i j : ℤ)
/-- Unfolding equation for `tRowPoly`. -/
theorem tRowPoly_def (j : ℕ) :
    tRowPoly j = ∑ i ∈ Finset.range (2 * j + 2), Polynomial.monomial i (tNum i j : ℤ) := rfl

@[simp] theorem coeff_fRowPoly (j i : ℕ) : (fRowPoly j).coeff i = (fNum i j : ℤ) :=
  coeff_rowPoly (fun _ _ h ↦ (fgh_zero_of_tNum_zero
    (fun hp ↦ by have := (Prod.mk.inj hp).1; omega) (tNum_eq_zero_of_gt h)).1) j i
@[simp] theorem coeff_gRowPoly (j i : ℕ) : (gRowPoly j).coeff i = (gNum i j : ℤ) :=
  coeff_rowPoly (fun _ _ h ↦ (fgh_zero_of_tNum_zero
    (fun hp ↦ by have := (Prod.mk.inj hp).1; omega) (tNum_eq_zero_of_gt h)).2.1) j i
@[simp] theorem coeff_hRowPoly (j i : ℕ) : (hRowPoly j).coeff i = (hNum i j : ℤ) :=
  coeff_rowPoly (fun _ _ h ↦ (fgh_zero_of_tNum_zero
    (fun hp ↦ by have := (Prod.mk.inj hp).1; omega) (tNum_eq_zero_of_gt h)).2.2) j i
@[simp] theorem coeff_tRowPoly (j i : ℕ) : (tRowPoly j).coeff i = (tNum i j : ℤ) :=
  coeff_rowPoly (fun _ _ ↦ tNum_eq_zero_of_gt) j i

/-- Bivariate generating function $F(x, y) = \sum_{i, j \ge 0} f(i, j) x^i y^j$ in
`PowerSeries (Polynomial ℤ)`, where `Polynomial.X` is $x$ and `PowerSeries.X` is $y$. -/
noncomputable def fSeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk fRowPoly
/-- Unfolding equation for `fSeries`. -/
theorem fSeries_def : fSeries = PowerSeries.mk fRowPoly := rfl
/-- Bivariate generating function $G(x, y) = \sum_{i, j \ge 0} g(i, j) x^i y^j$. -/
noncomputable def gSeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk gRowPoly
/-- Unfolding equation for `gSeries`. -/
theorem gSeries_def : gSeries = PowerSeries.mk gRowPoly := rfl
/-- Bivariate generating function $H(x, y) = \sum_{i, j \ge 0} h(i, j) x^i y^j$. -/
noncomputable def hSeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk hRowPoly
/-- Unfolding equation for `hSeries`. -/
theorem hSeries_def : hSeries = PowerSeries.mk hRowPoly := rfl
/-- Bivariate generating function $T(x, y) = \sum_{i, j \ge 0} t(i, j) x^i y^j$. -/
noncomputable def tSeries : PowerSeries (Polynomial ℤ) := PowerSeries.mk tRowPoly
/-- Unfolding equation for `tSeries`. -/
theorem tSeries_def : tSeries = PowerSeries.mk tRowPoly := rfl
/-- Common denominator series $1 - 2xy - x^2 y - x y^2 - x^2 y^2$
in `PowerSeries (Polynomial ℤ)`. -/
noncomputable def denomSeries : PowerSeries (Polynomial ℤ) :=
  1 - PowerSeries.C (2 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X -
    PowerSeries.C (Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X ^ 2
/-- Unfolding equation for `denomSeries`. -/
theorem denomSeries_def :
    denomSeries = 1 - PowerSeries.C (2 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X -
      PowerSeries.C (Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X ^ 2 := rfl

@[simp] theorem coeff_fSeries (j i : ℕ) :
    (PowerSeries.coeff j fSeries).coeff i = (fNum i j : ℤ) := by simp [fSeries]
@[simp] theorem coeff_gSeries (j i : ℕ) :
    (PowerSeries.coeff j gSeries).coeff i = (gNum i j : ℤ) := by simp [gSeries]
@[simp] theorem coeff_hSeries (j i : ℕ) :
    (PowerSeries.coeff j hSeries).coeff i = (hNum i j : ℤ) := by simp [hSeries]
@[simp] theorem coeff_tSeries (j i : ℕ) :
    (PowerSeries.coeff j tSeries).coeff i = (tNum i j : ℤ) := by simp [tSeries]

/-- Expanded polynomial form of `denomSeries`: $1 - 2xy - x^2 y - x y^2 - x^2 y^2$. -/
theorem denomSeries_eq_expanded :
    denomSeries = 1 - 2 * PowerSeries.C Polynomial.X * PowerSeries.X -
      PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X -
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 -
      PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2 := by
  rw [denomSeries]; simp only [map_add, map_mul, map_ofNat]; ring

private lemma coeff_one_add_pair (s₁ s₂ : PowerSeries (Polynomial ℤ)) (j i : ℕ) :
    (PowerSeries.coeff j (1 + s₁ + s₂)).coeff i = (if i = 0 ∧ j = 0 then 1 else 0) +
      (PowerSeries.coeff j s₁).coeff i + (PowerSeries.coeff j s₂).coeff i := by
  simp only [map_add, PowerSeries.coeff_one, Polynomial.coeff_add]
  by_cases hj : j = 0
  · subst hj; simp [Polynomial.coeff_one]
  · simp [hj]

private lemma fSeries_eq_step : fSeries = PowerSeries.C Polynomial.X * (1 + gSeries + hSeries) := by
  ext j i; rw [PowerSeries.coeff_C_mul]; cases i with
  | zero => simp
  | succ i =>
    rw [Polynomial.coeff_X_mul, coeff_fSeries, coeff_one_add_pair, coeff_gSeries, coeff_hSeries]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right h0, fNum_succ_of_ne fun hp ↦ h0 ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩]
      push_cast; ring

private lemma gSeries_eq_step : gSeries = PowerSeries.X * (1 + fSeries + hSeries) := by
  ext j i; cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, coeff_gSeries, gNum_zero_right, Nat.cast_zero,
      Polynomial.coeff_zero]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_gSeries, coeff_one_add_pair, coeff_fSeries,
      coeff_hSeries]
    by_cases h0 : i = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · rw [ite_eq_right h0, gNum_succ_of_ne fun hp ↦ h0 ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩]
      push_cast; ring

/-- Decomposition of the generating function $T(x, y)$ by final stage symbol:
$T(x, y) = 1 + F(x, y) + G(x, y) + H(x, y)$. -/
theorem tSeries_eq_one_add : tSeries = 1 + fSeries + gSeries + hSeries := by
  ext j i; rw [coeff_tSeries, add_assoc (1 + fSeries), coeff_one_add_pair, map_add,
    Polynomial.coeff_add, coeff_fSeries, coeff_gSeries, coeff_hSeries]
  by_cases h0 : i = 0 ∧ j = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · rw [ite_eq_right h0,
      tNum_eq_fNum_add_gNum_add_hNum fun hp ↦ h0 ⟨(Prod.mk.inj hp).1, (Prod.mk.inj hp).2⟩]
    push_cast; ring

private lemma hSeries_eq_mul_tSeries :
    hSeries = PowerSeries.C Polynomial.X * PowerSeries.X * tSeries := by
  ext j i; rw [mul_assoc, PowerSeries.coeff_C_mul]; cases j with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, mul_zero, coeff_hSeries, hNum_zero_right, Nat.cast_zero,
      Polynomial.coeff_zero]
  | succ j =>
    rw [PowerSeries.coeff_succ_X_mul]; cases i with
    | zero => simp
    | succ i => rw [Polynomial.coeff_X_mul, coeff_hSeries, coeff_tSeries, hNum_succ_succ_eq_tNum]

private lemma hSeries_eq_step :
    hSeries = PowerSeries.C Polynomial.X * PowerSeries.X * (1 + fSeries + gSeries + hSeries) := by
  rw [← tSeries_eq_one_add, hSeries_eq_mul_tSeries]

private lemma denomSeries_eq_poly :
    denomSeries = 1 - (2 * PowerSeries.C Polynomial.X + PowerSeries.C Polynomial.X ^ 2) *
      PowerSeries.X - (PowerSeries.C Polynomial.X + PowerSeries.C Polynomial.X ^ 2) *
      PowerSeries.X ^ 2 := by
  rw [denomSeries]; simp only [map_add, map_mul, map_pow, map_ofNat]

/-- Generating function identity for `fSeries`:
$F(x, y) \cdot (1 - 2xy - x^2 y - xy^2 - x^2 y^2) = x(1 + y)$. -/
theorem fSeries_mul_denomSeries :
    fSeries * denomSeries = PowerSeries.C Polynomial.X * (1 + PowerSeries.X) := by
  rw [denomSeries_eq_poly]; linear_combination
    (1 - PowerSeries.C Polynomial.X * PowerSeries.X - PowerSeries.C Polynomial.X *
      PowerSeries.X ^ 2) * fSeries_eq_step + PowerSeries.C Polynomial.X * gSeries_eq_step +
      (PowerSeries.C Polynomial.X + PowerSeries.C Polynomial.X * PowerSeries.X) * hSeries_eq_step

/-- Generating function identity for `gSeries`:
$G(x, y) \cdot (1 - 2xy - x^2 y - xy^2 - x^2 y^2) = (1 + x) y$. -/
theorem gSeries_mul_denomSeries :
    gSeries * denomSeries = (1 + PowerSeries.C Polynomial.X) * PowerSeries.X := by
  rw [denomSeries_eq_poly]; linear_combination
    PowerSeries.X * fSeries_eq_step + (1 - PowerSeries.C Polynomial.X * PowerSeries.X -
      PowerSeries.C Polynomial.X ^ 2 * PowerSeries.X) * gSeries_eq_step +
      (PowerSeries.X + PowerSeries.C Polynomial.X * PowerSeries.X) * hSeries_eq_step

/-- Generating function identity for `hSeries`:
$H(x, y) \cdot (1 - 2xy - x^2 y - xy^2 - x^2 y^2) = x(1 + x) y (1 + y)$. -/
theorem hSeries_mul_denomSeries :
    hSeries * denomSeries = PowerSeries.C Polynomial.X * (1 + PowerSeries.C Polynomial.X) *
      PowerSeries.X * (1 + PowerSeries.X) := by
  rw [denomSeries_eq_poly]; linear_combination
    (PowerSeries.C Polynomial.X * PowerSeries.X + PowerSeries.C Polynomial.X *
      PowerSeries.X ^ 2) * fSeries_eq_step + (PowerSeries.C Polynomial.X * PowerSeries.X +
      PowerSeries.C Polynomial.X ^ 2 * PowerSeries.X) * gSeries_eq_step +
      (1 - PowerSeries.C Polynomial.X * PowerSeries.X) * hSeries_eq_step

/-- Rational generating function identity for `tSeries`:
$T(x, y) \cdot (1 - 2xy - x^2 y - xy^2 - x^2 y^2) = (1 + x)(1 + y)$. -/
theorem tSeries_mul_denomSeries :
    tSeries * denomSeries = (1 + PowerSeries.C Polynomial.X) * (1 + PowerSeries.X) := by
  have hD : denomSeries = 1 - 2 * PowerSeries.C Polynomial.X * PowerSeries.X -
      PowerSeries.C Polynomial.X ^ 2 * PowerSeries.X - PowerSeries.C Polynomial.X *
      PowerSeries.X ^ 2 - PowerSeries.C Polynomial.X ^ 2 * PowerSeries.X ^ 2 := by
    simpa only [map_pow] using denomSeries_eq_expanded
  rw [tSeries_eq_one_add]
  linear_combination fSeries_mul_denomSeries + gSeries_mul_denomSeries + hSeries_mul_denomSeries +
    hD

/-! #### Explicit two-step recursion for `tNum` and `tNumInt` -/

private lemma coeff_C_mul_X_pow_series (p : Polynomial ℤ) (s : PowerSeries (Polynomial ℤ))
    (j m : ℕ) :
    PowerSeries.coeff (j + m) (s * (PowerSeries.C p * PowerSeries.X ^ m)) =
      p * PowerSeries.coeff j s := by
  have hcomm : s * (PowerSeries.C p * PowerSeries.X ^ m) =
      PowerSeries.C p * (s * PowerSeries.X ^ m) := by ring
  rw [hcomm, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow]

private lemma coeff_X_sq_mul (p : Polynomial ℤ) (i : ℕ) :
    (Polynomial.X ^ 2 * p).coeff (i + 2) = p.coeff i := by
  rw [sq, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul]

/-- Explicit two-step recursion for `tNum` on shifted indices:
$t(i + 2, j + 2) = t(i, j) + t(i, j + 1) + t(i + 1, j) + 2 t(i + 1, j + 1)$. -/
theorem tNum_add_two_add_two (i j : ℕ) :
    tNum (i + 2) (j + 2) =
      tNum i j + tNum i (j + 1) + tNum (i + 1) j + 2 * tNum (i + 1) (j + 1) := by
  have hgen := congr_arg (fun s ↦ (PowerSeries.coeff (j + 2) s).coeff (i + 2))
    tSeries_mul_denomSeries
  have hrhs : (PowerSeries.coeff (j + 2)
      ((1 + PowerSeries.C (Polynomial.X : Polynomial ℤ)) * (1 + PowerSeries.X))).coeff (i + 2) =
      0 := by
    have hexp : (1 + PowerSeries.C (Polynomial.X : Polynomial ℤ)) * (1 + PowerSeries.X) =
        PowerSeries.C (1 + Polynomial.X) + PowerSeries.C (1 + Polynomial.X) * PowerSeries.X := by
      simp only [map_add, map_one]; ring
    have hpz : PowerSeries.coeff (j + 2)
        ((1 + PowerSeries.C (Polynomial.X : Polynomial ℤ)) * (1 + PowerSeries.X)) = 0 := by
      rw [hexp, map_add, PowerSeries.coeff_succ_C, zero_add,
        show j + 2 = (j + 1) + 1 from rfl, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_succ_C]
    rw [hpz, Polynomial.coeff_zero]
  have hlhs : (PowerSeries.coeff (j + 2) (tSeries * denomSeries)).coeff (i + 2) =
      (tNum (i + 2) (j + 2) : ℤ) - 2 * tNum (i + 1) (j + 1) - tNum i (j + 1) -
        tNum (i + 1) j - tNum i j := by
    have hmul_exp : tSeries * denomSeries =
        tSeries - tSeries * (PowerSeries.C (2 * Polynomial.X) * PowerSeries.X ^ 1) -
          tSeries * (PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 1) -
          tSeries * (PowerSeries.C Polynomial.X * PowerSeries.X ^ 2) -
          tSeries * (PowerSeries.C (Polynomial.X ^ 2) * PowerSeries.X ^ 2) := by
      rw [denomSeries_eq_expanded]; simp only [map_mul, map_ofNat, pow_one]; ring
    have hc1 := coeff_C_mul_X_pow_series (2 * Polynomial.X) tSeries (j + 1) 1
    have hc2 := coeff_C_mul_X_pow_series (Polynomial.X ^ 2) tSeries (j + 1) 1
    have hc3 := coeff_C_mul_X_pow_series Polynomial.X tSeries j 2
    have hc4 := coeff_C_mul_X_pow_series (Polynomial.X ^ 2) tSeries j 2
    rw [hmul_exp]; simp only [map_sub, hc1, hc2, hc3, hc4, Polynomial.coeff_sub]
    rw [mul_assoc 2, Polynomial.coeff_ofNat_mul, show i + 2 = (i + 1) + 1 from rfl,
      Polynomial.coeff_X_mul, show (i + 1) + 1 = i + 2 from rfl, coeff_X_sq_mul,
      show i + 2 = (i + 1) + 1 from rfl, Polynomial.coeff_X_mul,
      show (i + 1) + 1 = i + 2 from rfl, coeff_X_sq_mul]
    simp only [coeff_tSeries]
  have hzero := hlhs.symm.trans (hgen.trans hrhs); omega

/-- Explicit two-step recursion for `tNum` when $i \ge 2$ and $j \ge 2$:
$t(i, j) = t(i - 2, j - 2) + t(i - 2, j - 1) + t(i - 1, j - 2) + 2 t(i - 1, j - 1)$. -/
theorem tNum_rec_of_ge_two {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    tNum i j = tNum (i - 2) (j - 2) + tNum (i - 2) (j - 1) +
      tNum (i - 1) (j - 2) + 2 * tNum (i - 1) (j - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 2 := ⟨i - 2, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, j = b + 2 := ⟨j - 2, by omega⟩
  simpa using tNum_add_two_add_two a b

private lemma tNum_three_one : tNum 3 1 = 1 := by
  have hf31 : fNum 3 1 = 1 := by
    rw [fNum_succ_of_ne (by decide), gNum_succ_of_ne (by decide), hNum_succ_succ_eq_tNum,
      fNum_eq_zero_of_ge_two_zero (by decide : 2 ≤ 2), hNum_zero_right, tNum_one_zero]
  have hg31 : gNum 3 1 = 0 := by
    rw [gNum_succ_of_ne (by decide), fNum_eq_zero_of_ge_two_zero (by decide : 2 ≤ 3),
      hNum_zero_right]
  have hh31 : hNum 3 1 = 0 := by
    rw [hNum_succ_succ_eq_tNum, tNum_eq_zero_of_ge_two_zero (by decide : 2 ≤ 2)]
  rw [tNum_eq_fNum_add_gNum_add_hNum (by decide), hf31, hg31, hh31]

private lemma tNum_one_three : tNum 1 3 = 1 := by rw [tNum_comm, tNum_three_one]

private lemma tNumInt_rec_one_left {j : ℕ} (hj : 2 ≤ j) :
    tNumInt 1 (j : ℤ) = tNumInt (1 - 2) ((j : ℤ) - 2) + tNumInt (1 - 2) ((j : ℤ) - 1) +
      tNumInt (1 - 1) ((j : ℤ) - 2) + 2 * tNumInt (1 - 1) ((j : ℤ) - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 2 := ⟨j - 2, by omega⟩
  have hneg1 : (1 : ℤ) - 2 < 0 := by omega
  rw [tNumInt_of_lt_zero_left hneg1, tNumInt_of_lt_zero_left hneg1]
  have h1 : tNumInt 1 ((k + 2 : ℕ) : ℤ) = tNum 1 (k + 2) := tNumInt_natCast 1 (k + 2)
  rw [h1, show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) from rfl,
    show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by omega,
    show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega, tNumInt_natCast, tNumInt_natCast]
  rcases k with _ | _ | k
  · simp
  · simp [tNum_one_three, tNum_eq_zero_of_zero_ge_two (by decide : 2 ≤ 2)]
  · rw [tNum_eq_zero_of_gt' (by omega), tNum_eq_zero_of_zero_ge_two (by omega),
      tNum_eq_zero_of_zero_ge_two (by omega)]

/-- Explicit integer-indexed recursion for `tNumInt` for all $i, j \ge 0$ outside the four
initial seed pairs $(0, 0), (1, 0), (0, 1), (1, 1)$:
$t(i, j) = t(i - 2, j - 2) + t(i - 2, j - 1) + t(i - 1, j - 2) + 2 t(i - 1, j - 1)$. -/
theorem tNumInt_rec {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j)
    (h00 : (i, j) ≠ (0, 0)) (h10 : (i, j) ≠ (1, 0))
    (h01 : (i, j) ≠ (0, 1)) (h11 : (i, j) ≠ (1, 1)) :
    tNumInt i j = tNumInt (i - 2) (j - 2) + tNumInt (i - 2) (j - 1) +
      tNumInt (i - 1) (j - 2) + 2 * tNumInt (i - 1) (j - 1) := by
  lift i to ℕ using hi; lift j to ℕ using hj
  by_cases hij : 2 ≤ i ∧ 2 ≤ j
  · rcases hij with ⟨hi2, hj2⟩
    rw [tNumInt_natCast, show (i : ℤ) - 2 = ((i - 2 : ℕ) : ℤ) by omega,
      show (j : ℤ) - 2 = ((j - 2 : ℕ) : ℤ) by omega,
      show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega,
      show (j : ℤ) - 1 = ((j - 1 : ℕ) : ℤ) by omega]
    simp only [tNumInt_natCast]; exact tNum_rec_of_ge_two hi2 hj2
  · by_cases hi0 : i = 0
    · subst hi0
      have hj2 : 2 ≤ j := by
        rcases j with _ | _ | _
        · exact False.elim (h00 rfl)
        · exact False.elim (h01 rfl)
        · omega
      rw [tNumInt_natCast, tNum_eq_zero_of_zero_ge_two hj2, tNumInt_of_lt_zero_left (by omega),
        tNumInt_of_lt_zero_left (by omega), tNumInt_of_lt_zero_left (by omega),
        tNumInt_of_lt_zero_left (by omega)]
    · by_cases hi1 : i = 1
      · subst hi1
        have hj2 : 2 ≤ j := by
          rcases j with _ | _ | _
          · exact False.elim (h10 rfl)
          · exact False.elim (h11 rfl)
          · omega
        exact tNumInt_rec_one_left hj2
      · have hi2 : 2 ≤ i := by omega
        by_cases hj0 : j = 0
        · subst hj0
          rw [tNumInt_natCast, tNum_eq_zero_of_ge_two_zero hi2,
            tNumInt_of_lt_zero_right (by omega), tNumInt_of_lt_zero_right (by omega),
            tNumInt_of_lt_zero_right (by omega), tNumInt_of_lt_zero_right (by omega)]
        · obtain rfl : j = 1 := by omega
          simp only [Nat.cast_one]; have hstep := tNumInt_rec_one_left hi2
          rw [tNumInt_comm, tNumInt_comm ((i : ℤ) - 2), tNumInt_comm ((i : ℤ) - 2),
            tNumInt_comm ((i : ℤ) - 1), tNumInt_comm ((i : ℤ) - 1)]; omega

/-! ### 5. Theorem 2.1: Binomial upper bound via generating functions -/

/-- Auxiliary generating series $U(x, y) = \sum_{j \ge 0} (1 + x)^{2j + 1} y^j$ in
`PowerSeries (Polynomial ℤ)`. -/
noncomputable def uSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun j ↦ (1 + Polynomial.X) ^ (2 * j + 1)
/-- Unfolding equation for `uSeries`. -/
theorem uSeries_def : uSeries = PowerSeries.mk fun j ↦ (1 + Polynomial.X) ^ (2 * j + 1) := rfl
@[simp] theorem coeff_uSeries_poly (j : ℕ) :
    PowerSeries.coeff j uSeries = (1 + Polynomial.X) ^ (2 * j + 1) := by simp [uSeries]
/-- Coefficient of $x^i y^j$ in `uSeries`, equal to $\binom{2j + 1}{i}$. -/
theorem coeff_uSeries (j i : ℕ) :
    (PowerSeries.coeff j uSeries).coeff i = ((2 * j + 1).choose i : ℤ) := by
  rw [coeff_uSeries_poly, Polynomial.coeff_one_add_X_pow]

/-- Rational generating function identity for `uSeries`:
$U(x, y) \cdot (1 - y(1 + x)^2) = 1 + x$. -/
theorem uSeries_mul_one_sub :
    uSeries * (1 - PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X) =
      PowerSeries.C (1 + Polynomial.X) := by
  ext j; rw [mul_sub, mul_one, map_sub]
  have hmul : uSeries * (PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X) =
      PowerSeries.C ((1 + Polynomial.X) ^ 2) * (uSeries * PowerSeries.X) := by ring
  rw [hmul, PowerSeries.coeff_C_mul]; cases j with
  | zero => simp [pow_one]
  | succ j =>
    rw [PowerSeries.coeff_succ_mul_X, coeff_uSeries_poly, coeff_uSeries_poly,
      PowerSeries.coeff_succ_C, show 2 * (j + 1) + 1 = 2 + (2 * j + 1) by omega, pow_add, sub_self]

/-- Factored difference identity for $U(x, y) - T(x, y)$:
$(1 - y(1 + x)^2) \cdot \mathrm{denomSeries} \cdot (U - T) = y^2 (1 + x)^2$. -/
theorem uSeries_sub_tSeries_mul :
    (1 - PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X) * denomSeries *
        (uSeries - tSeries) = PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2 := by
  have hU := uSeries_mul_one_sub; have hT := tSeries_mul_denomSeries; rw [denomSeries_def] at hT ⊢
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at hU hT ⊢
  linear_combination
    (1 - (2 * PowerSeries.C Polynomial.X + PowerSeries.C Polynomial.X ^ 2) * PowerSeries.X -
        (PowerSeries.C Polynomial.X + PowerSeries.C Polynomial.X ^ 2) * PowerSeries.X ^ 2) * hU -
      (1 - (1 + PowerSeries.C Polynomial.X) ^ 2 * PowerSeries.X) * hT

private def polyNonneg (p : Polynomial ℤ) : Prop := ∀ i : ℕ, 0 ≤ p.coeff i
private def seriesNonneg (s : PowerSeries (Polynomial ℤ)) : Prop :=
  ∀ j : ℕ, polyNonneg (PowerSeries.coeff j s)

private lemma polyNonneg_mul {p q : Polynomial ℤ} (hp : polyNonneg p) (hq : polyNonneg q) :
    polyNonneg (p * q) := fun i ↦ by
  rw [Polynomial.coeff_mul]; exact Finset.sum_nonneg fun x _ ↦ mul_nonneg (hp x.1) (hq x.2)

private lemma polyNonneg_sum {ι : Type*} (s : Finset ι) {f : ι → Polynomial ℤ}
    (hf : ∀ x ∈ s, polyNonneg (f x)) : polyNonneg (∑ x ∈ s, f x) := fun i ↦ by
  rw [Polynomial.finsetSum_coeff]; exact Finset.sum_nonneg fun x hx ↦ hf x hx i

private lemma seriesNonneg_mul {a b : PowerSeries (Polynomial ℤ)}
    (ha : seriesNonneg a) (hb : seriesNonneg b) : seriesNonneg (a * b) := fun j ↦ by
  rw [PowerSeries.coeff_mul]; exact polyNonneg_sum _ fun x _ ↦ polyNonneg_mul (ha x.1) (hb x.2)

private lemma exists_seriesNonneg_inv_one_sub {A : PowerSeries (Polynomial ℤ)}
    (h0 : PowerSeries.coeff 0 A = 0) (hA : seriesNonneg A) :
    ∃ B : PowerSeries (Polynomial ℤ), (1 - A) * B = 1 ∧ seriesNonneg B := by
  let B : PowerSeries (Polynomial ℤ) :=
    PowerSeries.mk fun j ↦ ∑ k ∈ Finset.range (j + 1), PowerSeries.coeff j (A ^ k)
  have hvanish : ∀ k j : ℕ, j < k → PowerSeries.coeff j (A ^ k) = 0 := by
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_; rw [Finset.mem_antidiagonal] at hx
      by_cases hx2 : x.2 = 0
      · rw [hx2, h0, mul_zero]
      · rw [ih x.1 (by omega), zero_mul]
  have hB_nonneg : seriesNonneg B := by
    have hpow : ∀ k : ℕ, seriesNonneg (A ^ k) := fun k ↦ by
      induction k with
      | zero =>
        intro j i; rw [pow_zero, PowerSeries.coeff_one]; split_ifs
        · rw [Polynomial.coeff_one]; split_ifs <;> omega
        · simp
      | succ k ih => rw [pow_succ]; exact seriesNonneg_mul ih hA
    exact fun j ↦ by simp only [B, PowerSeries.coeff_mk]; exact polyNonneg_sum _ fun k _ ↦ hpow k j
  refine ⟨B, ?_, hB_nonneg⟩; ext j i; rw [sub_mul, one_mul, map_sub]
  have hAB : PowerSeries.coeff j (A * B) =
      ∑ k ∈ Finset.range j, PowerSeries.coeff j (A ^ (k + 1)) := by
    rw [PowerSeries.coeff_mul]
    calc
      ∑ p ∈ Finset.antidiagonal j, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 B
        = ∑ p ∈ Finset.antidiagonal j,
            ∑ k ∈ Finset.range j, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (A ^ k) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
          by_cases hp1 : p.1 = 0
          · rw [hp1, h0, zero_mul, Finset.sum_eq_zero fun _ _ ↦ by rw [zero_mul]]
          · simp only [B, PowerSeries.coeff_mk]
            have hextra : ∑ k ∈ Finset.range (p.2 + 1), PowerSeries.coeff p.2 (A ^ k) =
                ∑ k ∈ Finset.range j, PowerSeries.coeff p.2 (A ^ k) := by
              refine Finset.sum_subset (Finset.range_mono (by omega)) fun k _ hnot ↦ ?_
              rw [Finset.mem_range] at hnot; exact hvanish k p.2 (by omega)
            rw [hextra, Finset.mul_sum]
      _ = ∑ k ∈ Finset.range j,
            ∑ p ∈ Finset.antidiagonal j, PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (A ^ k) :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.range j, PowerSeries.coeff j (A ^ (k + 1)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ', PowerSeries.coeff_mul]
  have hB_eq : PowerSeries.coeff j B =
      PowerSeries.coeff j 1 + ∑ k ∈ Finset.range j, PowerSeries.coeff j (A ^ (k + 1)) := by
    simp only [B, PowerSeries.coeff_mk]; rw [Finset.sum_range_succ', pow_zero, add_comm]
  rw [hB_eq, hAB, add_sub_cancel_right]

private lemma seriesNonneg_C_mul_X_pow {p : Polynomial ℤ} (hp : polyNonneg p) (n : ℕ) :
    seriesNonneg (PowerSeries.C p * PowerSeries.X ^ n) := fun j i ↦ by
  rw [PowerSeries.coeff_C_mul_X_pow]; split_ifs
  · exact hp i
  · simp

private lemma polyNonneg_one_add_X_sq : polyNonneg ((1 + Polynomial.X) ^ 2) := fun i ↦ by
  rw [Polynomial.coeff_one_add_X_pow]; exact Nat.cast_nonneg _

/-- Upper bound on the $t$-numbers: for all $i, j \in \mathbb{N}$,
$t(i, j) \le \binom{2j + 1}{i}$. -/
theorem tNum_le_choose (i j : ℕ) : tNum i j ≤ (2 * j + 1).choose i := by
  let A₁ : PowerSeries (Polynomial ℤ) := PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X
  let A₂ : PowerSeries (Polynomial ℤ) :=
    PowerSeries.C (2 * Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X +
      PowerSeries.C (Polynomial.X + Polynomial.X ^ 2) * PowerSeries.X ^ 2
  have hA₁_zero : PowerSeries.coeff 0 A₁ = 0 := by simp [A₁]
  have hA₂_zero : PowerSeries.coeff 0 A₂ = 0 := by simp [A₂, sq]
  have hA₁_nn : seriesNonneg A₁ := by
    simpa only [A₁, pow_one] using seriesNonneg_C_mul_X_pow polyNonneg_one_add_X_sq 1
  have hA₂_nn : seriesNonneg A₂ := by
    have hp1 : polyNonneg (2 * Polynomial.X + Polynomial.X ^ 2) := fun k ↦ by
      rw [Polynomial.coeff_add, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X,
        Polynomial.coeff_X_pow]; split_ifs <;> omega
    have hp2 : polyNonneg (Polynomial.X + Polynomial.X ^ 2) := fun k ↦ by
      rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_X_pow]; split_ifs <;> omega
    intro m k; rw [map_add, Polynomial.coeff_add]
    exact add_nonneg ((by simpa only [pow_one] using seriesNonneg_C_mul_X_pow hp1 1 m k))
      (seriesNonneg_C_mul_X_pow hp2 2 m k)
  obtain ⟨B₁, hB₁_inv, hB₁_nn⟩ := exists_seriesNonneg_inv_one_sub hA₁_zero hA₁_nn
  obtain ⟨B₂, hB₂_inv, hB₂_nn⟩ := exists_seriesNonneg_inv_one_sub hA₂_zero hA₂_nn
  have hdenom : denomSeries = 1 - A₂ := by rw [denomSeries_def]; simp only [A₂]; ring
  have hident := uSeries_sub_tSeries_mul
  rw [show PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X = A₁ from rfl, hdenom] at hident
  have hdiff : uSeries - tSeries =
      B₁ * B₂ * (PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2) := by
    have hcancel : (1 - A₁) * (1 - A₂) * (uSeries - tSeries) = (1 - A₁) * (1 - A₂) *
        (B₁ * B₂ * (PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2)) := by
      rw [hident]
      calc
        PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2
          = ((1 - A₁) * B₁) * ((1 - A₂) * B₂) *
              (PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2) := by
              rw [hB₁_inv, hB₂_inv]; ring
        _ = (1 - A₁) * (1 - A₂) *
              (B₁ * B₂ * (PowerSeries.C ((1 + Polynomial.X) ^ 2) * PowerSeries.X ^ 2)) := by ring
    have h1_ne : (1 - A₁) * (1 - A₂) ≠ 0 := fun hzero ↦ by
      have hc0 := congr_arg (fun s ↦ (PowerSeries.coeff 0 s).coeff 0) hzero
      simp [PowerSeries.coeff_mul, hA₁_zero, hA₂_zero] at hc0
    exact mul_left_cancel₀ h1_ne hcancel
  have hrhs_nn := seriesNonneg_mul (seriesNonneg_mul hB₁_nn hB₂_nn)
    (seriesNonneg_C_mul_X_pow polyNonneg_one_add_X_sq 2) j i
  rw [← hdiff, map_sub, Polynomial.coeff_sub, coeff_uSeries, coeff_tSeries] at hrhs_nn; omega

/-! ### 6. Benchmark values from the Introduction and Section 2 table -/

/-- Benchmark value $t(2, 2) = 9$. -/
theorem tNum_two_two : tNum 2 2 = 9 := by
  have h := tNum_add_two_add_two 0 0
  rw [tNum_zero_zero, tNum_zero_one, tNum_one_zero, tNum_one_one] at h; exact h
/-- Benchmark value $t(3, 2) = 10$. -/
theorem tNum_three_two : tNum 3 2 = 10 := by
  have h := tNum_add_two_add_two 1 0
  rw [tNum_one_zero, tNum_one_one, tNum_eq_zero_of_ge_two_zero (by decide : 2 ≤ 2),
    tNum_two_one] at h; exact h
/-- Benchmark value $t(2, 3) = 10$. -/
theorem tNum_two_three : tNum 2 3 = 10 := by rw [tNum_comm, tNum_three_two]
/-- Benchmark value $t(3, 3) = 27$. -/
theorem tNum_three_three : tNum 3 3 = 27 := by
  have h := tNum_add_two_add_two 1 1
  rw [tNum_one_one, tNum_one_two, tNum_two_one, tNum_two_two] at h; exact h
/-- Benchmark value $t(4, 3) = 33$. -/
theorem tNum_four_three : tNum 4 3 = 33 := by
  have h := tNum_add_two_add_two 2 1
  rw [tNum_two_one, tNum_two_two, tNum_three_one, tNum_three_two] at h; exact h
/-- Benchmark value $t(4, 4) = 83$. -/
theorem tNum_four_four : tNum 4 4 = 83 := by
  have h := tNum_add_two_add_two 2 2
  rw [tNum_two_two, tNum_two_three, tNum_three_two, tNum_three_three] at h; exact h
/-- Benchmark value $t(5, 5) = 259$. -/
theorem tNum_five_five : tNum 5 5 = 259 := by
  have h := tNum_add_two_add_two 3 3
  rw [show 3 + 2 = 5 from rfl, show 3 + 1 = 4 from rfl] at h
  rw [tNum_three_three, tNum_comm 3 4, tNum_four_three, tNum_four_four] at h; exact h

end Papers.arxiv_2607_17102
