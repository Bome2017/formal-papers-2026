module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sittinon Jirattikansakul, Teeradej
   Kittipassorn, Kraiwich Kongsiri, Nitipon Moonwichit, Kirati Sriamorn, "Congruences via
   Partitions with Exactly Two Part Sizes", arXiv:2604.25394, https://arxiv.org/abs/2604.25394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Sym.Sym2
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Divisors
public import Papers.arxiv_2604_25394.Partitions

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sym
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Double-Counting Rectangle Gluings and Congruence Modulo 4

Formalization of the multiset double-counting congruence from Section 3 of
`partsat_2.tex` (`arXiv:2604.25394`), together with the
MacMahon–Andrews reformulation and Hooley's representation-sum identity from Section 1, under
standard Lean axioms.

## Main declarations

- `IsSumTwoSquares`, `not_isSquare_of_not_isSumTwoSquares`, `Rectangle.IsCanonical`,
  `Rectangle.canonicalize`, `canonicalPairs`, `glueMultiset`, `glueSym2Multiset`,
  `glueSym2Multiset_eq_or_disjoint`, `multisetA`, `count_multisetA_of_not_isSumTwoSquares`.
- `setB`, `setC`, `setD`, `setE`, concrete witness at $N = 6$ (`not_isSumTwoSquares_six`,
  `card_multisetA_six`, `card_setB_six`, `card_setC_six`, `card_setD_six`, `card_setE_six`).
- `card_multisetA_eq_add_sets`, `sizeBCDE` (`card_setB`, `card_setC`, `card_setD`, `card_setE`,
  `two_dvd_sigma_zero_half_of_not_isSumTwoSquares`).
- `two_dvd_sigma_one_of_not_isSumTwoSquares_two_mul`, `card_setD_two_mul_odd`,
  `card_setE_two_mul_odd`, `doublecount`, `doublecount_macMahon`, `hooley_sum_eq`.

## Source correspondence

- `partsat_2.tex`, Section 1 (Introduction): `hooley_sum_eq`, `doublecount` (Theorem 2), and
  `doublecount_macMahon` (MacMahon–Andrews equivalent form).
- `partsat_2.tex`, Section 3 (Proof of Theorem 1): `canonicalPairs`, `glueMultiset`, `multisetA`,
  `setB`, `setC`, `setD`, `setE`, `count_multisetA_of_not_isSumTwoSquares`, Figure 2 at $N = 6$,
  `card_multisetA_eq_add_sets` (Lemma 5), `sizeBCDE` (Lemma 6), and the $N = 2m$ ($m$ odd)
  simplifications.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ArithmeticFunction.sigma
open ArithmeticFunction Finset

namespace Papers.arxiv_2604_25394

/-! ### Sums of two squares -/

/-- Predicate expressing that a natural number `N` is a sum of two squares `a ^ 2 + b ^ 2`. -/
def IsSumTwoSquares (N : ℕ) : Prop := ∃ a b : ℕ, a ^ 2 + b ^ 2 = N

/-- Definitional unfolding of `IsSumTwoSquares`. -/
theorem isSumTwoSquares_def (N : ℕ) : IsSumTwoSquares N ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N := Iff.rfl

/-- `N` is a sum of two squares if and only if `a ^ 2 + b ^ 2 = N` for some `a, b : ℕ`. -/
@[simp, grind =]
theorem isSumTwoSquares_iff (N : ℕ) : IsSumTwoSquares N ↔ ∃ a b : ℕ, a ^ 2 + b ^ 2 = N := Iff.rfl

/-- If `N` cannot be written as a sum of two squares, then `N` is not a perfect square. -/
theorem not_isSquare_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N) : ¬ IsSquare N := by
  rintro ⟨a, rfl⟩; exact hN ⟨a, 0, by ring⟩

private lemma pos_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N) : 0 < N := by
  by_contra h0; have : N = 0 := by omega
  subst this; exact hN ⟨0, 0, by norm_num⟩

private lemma not_isSquare_both_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N)
    {X Y : Rectangle} (harea : X.area + Y.area = N) : ¬ (X.isSquare ∧ Y.isSquare) := by
  rintro ⟨hX, hY⟩; refine hN ⟨X.rows, Y.rows, ?_⟩
  rw [← Rectangle.area_eq_sq_of_isSquare hX, ← Rectangle.area_eq_sq_of_isSquare hY, harea]

private lemma not_isSquare_of_transpose_eq_of_not_isSumTwoSquares {N : ℕ}
    (hN : ¬ IsSumTwoSquares N) {X Y : Rectangle} (harea : X.area + Y.area = N)
    (hXY : X = Y.transpose) : ¬ X.isSquare ∧ ¬ Y.isSquare := by
  have hsq : X.isSquare ↔ Y.isSquare := by rw [hXY, Rectangle.isSquare_transpose_iff]
  exact ⟨fun hX ↦ not_isSquare_both_of_not_isSumTwoSquares hN harea ⟨hX, hsq.mp hX⟩,
    fun hY ↦ not_isSquare_both_of_not_isSumTwoSquares hN harea ⟨hsq.mpr hY, hY⟩⟩

private lemma cols_ne_of_transpose_eq_of_not_isSumTwoSquares {N : ℕ}
    (hN : ¬ IsSumTwoSquares N) {X Y : Rectangle} (harea : X.area + Y.area = N)
    (hXY : X = Y.transpose) : X.cols ≠ Y.cols := by
  intro hcols
  have hX : X.isSquare := by rw [Rectangle.isSquare_iff, hcols, hXY, Rectangle.transpose_rows]
  exact (not_isSquare_of_transpose_eq_of_not_isSumTwoSquares hN harea hXY).1 hX

/-! ### Canonical rectangles and canonical pairs -/

namespace Rectangle

/-- Predicate expressing that a rectangle is canonical (`rows ≤ cols`). -/
def IsCanonical (X : Rectangle) : Prop := X.rows ≤ X.cols

/-- Definitional unfolding of `Rectangle.IsCanonical`. -/
theorem isCanonical_def (X : Rectangle) : X.IsCanonical ↔ X.rows ≤ X.cols := Iff.rfl

/-- A rectangle is canonical if and only if its row count is at most its column count. -/
@[simp, grind =]
theorem isCanonical_iff (X : Rectangle) : X.IsCanonical ↔ X.rows ≤ X.cols := Iff.rfl

/-- Decidability of `Rectangle.IsCanonical`. -/
instance instDecidablePredIsCanonical : DecidablePred Rectangle.IsCanonical :=
  fun X ↦ inferInstanceAs (Decidable (X.rows ≤ X.cols))

/-- The canonical representative of `{X, X^T}`, having `rows ≤ cols`. -/
def canonicalize (X : Rectangle) : Rectangle := if X.rows ≤ X.cols then X else X.transpose

/-- Definitional unfolding of `Rectangle.canonicalize`. -/
theorem canonicalize_def (X : Rectangle) :
    X.canonicalize = if X.rows ≤ X.cols then X else X.transpose := rfl

/-- `X.canonicalize` is always canonical. -/
theorem isCanonical_canonicalize (X : Rectangle) : X.canonicalize.IsCanonical := by
  rw [canonicalize_def, isCanonical_iff]
  split_ifs with h
  · exact h
  · rw [transpose_rows, transpose_cols]; omega

/-- `canonicalize` preserves the area of a rectangle. -/
@[simp, grind =]
theorem area_canonicalize (X : Rectangle) : X.canonicalize.area = X.area := by
  rw [canonicalize_def]; split_ifs <;> simp [area_transpose]

/-- `canonicalize` fixes canonical rectangles. -/
theorem canonicalize_of_isCanonical {X : Rectangle} (hX : X.IsCanonical) : X.canonicalize = X := by
  rw [canonicalize_def, ite_eq_left ((isCanonical_iff X).mp hX)]

/-- `canonicalize` is idempotent. -/
@[simp]
theorem canonicalize_canonicalize (X : Rectangle) : X.canonicalize.canonicalize = X.canonicalize :=
  canonicalize_of_isCanonical (isCanonical_canonicalize X)

/-- `X.canonicalize` equals either `X` or `X.transpose`. -/
theorem canonicalize_eq_or_eq_transpose (X : Rectangle) :
    X.canonicalize = X ∨ X.canonicalize = X.transpose := by
  rw [canonicalize_def]; split_ifs <;> simp

/-- `X.transpose` and `X` have the same canonical representative. -/
@[simp]
theorem canonicalize_transpose (X : Rectangle) : X.transpose.canonicalize = X.canonicalize := by
  rw [canonicalize_def, canonicalize_def, transpose_rows, transpose_cols, transpose_transpose]
  by_cases h1 : X.rows ≤ X.cols
  · rw [ite_eq_left h1]
    by_cases h2 : X.cols ≤ X.rows
    · rw [ite_eq_left h2]
      exact (isSquare_iff_transpose_eq X).mp ((isSquare_iff X).mpr (le_antisymm h1 h2))
    · rw [ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_left (by omega : X.cols ≤ X.rows)]

/-- `X` equals either `X.canonicalize` or `X.canonicalize.transpose`. -/
theorem eq_canonicalize_or_eq_canonicalize_transpose (X : Rectangle) :
    X = X.canonicalize ∨ X = X.canonicalize.transpose := by
  rcases canonicalize_eq_or_eq_transpose X with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, transpose_transpose])

end Rectangle

/-- The finite set of canonical pairs `{X, Y}` whose areas sum to `N`. -/
def canonicalPairs (N : ℕ) : Finset (Sym2 Rectangle) :=
  (((Finset.range N ×ˢ Finset.range N).filter
      fun p ↦ p.1 ≤ p.2 ∧ (p.1 + 1) * (p.2 + 1) < N).map
    ⟨fun p ↦ Rectangle.mk (p.1 + 1) (p.2 + 1) (Nat.succ_pos p.1) (Nat.succ_pos p.2),
      fun _ _ h ↦ Prod.ext (Nat.succ.inj (congrArg Rectangle.rows h))
        (Nat.succ.inj (congrArg Rectangle.cols h))⟩).sym2.filter
    fun s ↦ Sym2.lift ⟨fun X Y ↦ decide (X.area + Y.area = N),
      fun _ _ ↦ by simp [add_comm]⟩ s = true

private lemma mem_canonical_map_iff {N : ℕ} {X : Rectangle} :
    X ∈ ((Finset.range N ×ˢ Finset.range N).filter
        fun p ↦ p.1 ≤ p.2 ∧ (p.1 + 1) * (p.2 + 1) < N).map
      ⟨fun p ↦ Rectangle.mk (p.1 + 1) (p.2 + 1) (Nat.succ_pos p.1) (Nat.succ_pos p.2),
        fun _ _ h ↦ Prod.ext (Nat.succ.inj (congrArg Rectangle.rows h))
          (Nat.succ.inj (congrArg Rectangle.cols h))⟩ ↔
      X.IsCanonical ∧ X.area < N := by
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
    refine ⟨(Rectangle.isCanonical_iff _).mpr (Nat.succ_le_succ hab.2.1), ?_⟩
    rw [Rectangle.area_def]; exact hab.2.2
  · rintro ⟨hcan, hlt⟩
    have hrc : X.rows ≤ X.cols := (Rectangle.isCanonical_iff X).mp hcan
    have ha_lt : X.rows - 1 < N := by
      have : X.rows ≤ X.area := by
        rw [Rectangle.area_def]; exact Nat.le_mul_of_pos_right _ X.cols_pos
      have := X.rows_pos; omega
    have hb_lt : X.cols - 1 < N := by
      have : X.cols ≤ X.area := by
        rw [Rectangle.area_def]; exact Nat.le_mul_of_pos_left _ X.rows_pos
      have := X.cols_pos; omega
    refine ⟨(X.rows - 1, X.cols - 1), ?_,
      Rectangle.ext (Nat.sub_add_cancel X.rows_pos) (Nat.sub_add_cancel X.cols_pos)⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    have hr := Nat.sub_add_cancel X.rows_pos; have hc := Nat.sub_add_cancel X.cols_pos
    refine ⟨⟨ha_lt, hb_lt⟩, by omega, ?_⟩
    rwa [hr, hc, ← Rectangle.area_def]

/-- Membership characterization for `canonicalPairs N`. -/
theorem mem_canonicalPairs {N : ℕ} {s : Sym2 Rectangle} :
    s ∈ canonicalPairs N ↔
      Sym2.lift ⟨fun X Y ↦ X.IsCanonical ∧ Y.IsCanonical ∧ X.area + Y.area = N,
        fun a b ↦ propext ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, (add_comm b.area a.area).trans h3⟩,
          fun ⟨h1, h2, h3⟩ ↦ ⟨h2, h1, (add_comm a.area b.area).trans h3⟩⟩⟩ s := by
  induction s using Sym2.ind with
  | _ X Y =>
    simp only [canonicalPairs, Finset.mem_filter, Finset.mk_mem_sym2_iff, mem_canonical_map_iff,
      Sym2.lift_mk, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨⟨hX, _⟩, ⟨hY, _⟩⟩, hsum⟩; exact ⟨hX, hY, hsum⟩
    · rintro ⟨hX, hY, hsum⟩
      have := X.area_pos; have := Y.area_pos
      exact ⟨⟨⟨hX, by omega⟩, ⟨hY, by omega⟩⟩, hsum⟩

/-- Membership characterization of `s(X, Y) ∈ canonicalPairs N`. -/
theorem mem_canonicalPairs_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ canonicalPairs N ↔ X.IsCanonical ∧ Y.IsCanonical ∧ X.area + Y.area = N :=
  mem_canonicalPairs

/-! ### Gluing multisets and the multiset `multisetA` -/

/-- The multiset `{s(X, Y), s(X, Y^T), s(X^T, Y), s(X^T, Y^T)}` of four gluings. -/
def glueMultiset (X Y : Rectangle) : Multiset (Sym2 Rectangle) :=
  {s(X, Y), s(X, Y.transpose), s(X.transpose, Y), s(X.transpose, Y.transpose)}

/-- Definitional unfolding of `glueMultiset`. -/
theorem glueMultiset_def (X Y : Rectangle) :
    glueMultiset X Y =
      {s(X, Y), s(X, Y.transpose), s(X.transpose, Y), s(X.transpose, Y.transpose)} := rfl

/-- `glueMultiset` is symmetric in its two rectangle arguments. -/
theorem glueMultiset_comm (X Y : Rectangle) : glueMultiset X Y = glueMultiset Y X := by
  rw [glueMultiset_def, glueMultiset_def, Sym2.eq_swap (a := X) (b := Y),
    Sym2.eq_swap (a := X) (b := Y.transpose), Sym2.eq_swap (a := X.transpose) (b := Y),
    Sym2.eq_swap (a := X.transpose) (b := Y.transpose)]
  ext a; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega

/-- Cardinality of `glueMultiset X Y` is always `4`. -/
@[simp] theorem card_glueMultiset (X Y : Rectangle) : (glueMultiset X Y).card = 4 := by
  rw [glueMultiset_def]; simp

/-- Symmetric gluing multiset map `Sym2 Rectangle → Multiset (Sym2 Rectangle)`. -/
def glueSym2Multiset : Sym2 Rectangle → Multiset (Sym2 Rectangle) :=
  Sym2.lift ⟨glueMultiset, glueMultiset_comm⟩

@[simp] theorem glueSym2Multiset_mk (X Y : Rectangle) :
    glueSym2Multiset s(X, Y) = glueMultiset X Y := rfl

/-- Cardinality of `glueSym2Multiset p` is always `4`. -/
@[simp] theorem card_glueSym2Multiset (p : Sym2 Rectangle) : (glueSym2Multiset p).card = 4 := by
  induction p using Sym2.ind with | _ X Y => exact card_glueMultiset X Y

private lemma glueMultiset_transpose_left (X Y : Rectangle) :
    glueMultiset X.transpose Y = glueMultiset X Y := by
  rw [glueMultiset_def, glueMultiset_def, Rectangle.transpose_transpose]
  ext a; simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]; omega

private lemma glueMultiset_transpose_right (X Y : Rectangle) :
    glueMultiset X Y.transpose = glueMultiset X Y := by
  rw [glueMultiset_comm, glueMultiset_transpose_left, glueMultiset_comm]

private def canonicalizeSym2 : Sym2 Rectangle → Sym2 Rectangle := Sym2.map Rectangle.canonicalize

@[simp] private lemma canonicalizeSym2_mk (X Y : Rectangle) :
    canonicalizeSym2 s(X, Y) = s(X.canonicalize, Y.canonicalize) := rfl

private lemma glueSym2Multiset_canonicalizeSym2 (p : Sym2 Rectangle) :
    glueSym2Multiset (canonicalizeSym2 p) = glueSym2Multiset p := by
  induction p using Sym2.ind with
  | _ X Y =>
    rw [canonicalizeSym2_mk, glueSym2Multiset_mk, glueSym2Multiset_mk]
    rcases Rectangle.canonicalize_eq_or_eq_transpose X with hX | hX <;>
      rcases Rectangle.canonicalize_eq_or_eq_transpose Y with hY | hY <;>
      simp [hX, hY, glueMultiset_transpose_left, glueMultiset_transpose_right]

private lemma canonicalizeSym2_eq_of_mem_glueSym2Multiset {p s : Sym2 Rectangle}
    (hs : s ∈ glueSym2Multiset p) : canonicalizeSym2 s = canonicalizeSym2 p := by
  induction p using Sym2.ind with
  | _ A B =>
    rw [glueSym2Multiset_mk, glueMultiset_def] at hs
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [canonicalizeSym2_mk]

private lemma canonicalizeSym2_eq_self_of_mem_canonicalPairs {N : ℕ} {p : Sym2 Rectangle}
    (hp : p ∈ canonicalPairs N) : canonicalizeSym2 p = p := by
  induction p using Sym2.ind with
  | _ A B =>
    obtain ⟨hA, hB, _⟩ := mem_canonicalPairs_mk.mp hp
    rw [canonicalizeSym2_mk, Rectangle.canonicalize_of_isCanonical hA,
      Rectangle.canonicalize_of_isCanonical hB]

/-- Any two gluing multisets `glueSym2Multiset p` and `glueSym2Multiset q` are either identical
or disjoint. -/
theorem glueSym2Multiset_eq_or_disjoint (p q : Sym2 Rectangle) :
    glueSym2Multiset p = glueSym2Multiset q ∨
      Disjoint (glueSym2Multiset p) (glueSym2Multiset q) := by
  by_cases h : Disjoint (glueSym2Multiset p) (glueSym2Multiset q)
  · exact Or.inr h
  · left; rw [Multiset.disjoint_left] at h; push Not at h
    obtain ⟨s, hsp, hsq⟩ := h
    rw [← glueSym2Multiset_canonicalizeSym2 p, ← canonicalizeSym2_eq_of_mem_glueSym2Multiset hsp,
      canonicalizeSym2_eq_of_mem_glueSym2Multiset hsq, glueSym2Multiset_canonicalizeSym2 q]

/-- The multiset $\mathcal{A}$ obtained by binding `glueSym2Multiset` over `canonicalPairs N`. -/
def multisetA (N : ℕ) : Multiset (Sym2 Rectangle) :=
  (canonicalPairs N).val.bind glueSym2Multiset

/-- Definitional unfolding of `multisetA`. -/
theorem multisetA_def (N : ℕ) :
    multisetA N = (canonicalPairs N).val.bind glueSym2Multiset := rfl

/-- `|(multisetA N)| = 4 * (canonicalPairs N).card`. -/
theorem card_multisetA_eq_four_mul (N : ℕ) :
    (multisetA N).card = 4 * (canonicalPairs N).card := by
  rw [multisetA_def, Multiset.card_bind]
  have hmap : ((canonicalPairs N).val.map (Multiset.card ∘ glueSym2Multiset)) =
      Multiset.replicate (canonicalPairs N).card 4 :=
    Multiset.eq_replicate.mpr ⟨by rw [Multiset.card_map]; rfl, fun n hn ↦ by
      rcases Multiset.mem_map.mp hn with ⟨p, _, rfl⟩; exact card_glueSym2Multiset p⟩
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]

/-- `4` always divides `(multisetA N).card`. -/
theorem four_dvd_card_multisetA (N : ℕ) : 4 ∣ (multisetA N).card :=
  ⟨(canonicalPairs N).card, card_multisetA_eq_four_mul N⟩

/-- Membership characterization for `multisetA N`. -/
theorem mem_multisetA_iff (N : ℕ) (s : Sym2 Rectangle) :
    s ∈ multisetA N ↔
      Sym2.lift ⟨fun X Y ↦ X.area + Y.area = N,
        fun a b ↦ propext (by dsimp; rw [add_comm])⟩ s := by
  induction s using Sym2.ind with
  | _ X Y =>
    rw [multisetA_def, Multiset.mem_bind]; simp only [Finset.mem_val, Sym2.lift_mk]
    constructor
    · rintro ⟨p, hp, hmem⟩
      induction p using Sym2.ind with
      | _ A B =>
        obtain ⟨_, _, harea⟩ := mem_canonicalPairs_mk.mp hp
        rw [glueSym2Multiset_mk, glueMultiset_def] at hmem
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hmem
        rcases hmem with heq | heq | heq | heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          ((try simp only [Rectangle.area_transpose]); omega)
    · intro harea
      refine ⟨s(X.canonicalize, Y.canonicalize), mem_canonicalPairs_mk.mpr
        ⟨Rectangle.isCanonical_canonicalize X, Rectangle.isCanonical_canonicalize Y,
          by simp [harea]⟩, ?_⟩
      rw [glueSym2Multiset_mk, glueMultiset_def]
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton]
      rcases Rectangle.eq_canonicalize_or_eq_canonicalize_transpose X with hX | hX <;>
        rcases Rectangle.eq_canonicalize_or_eq_canonicalize_transpose Y with hY | hY
      · exact Or.inl (by rw [← hX, ← hY])
      · exact Or.inr (Or.inl (by rw [← hX, ← hY]))
      · exact Or.inr (Or.inr (Or.inl (by rw [← hX, ← hY])))
      · exact Or.inr (Or.inr (Or.inr (by rw [← hX, ← hY])))

/-- Membership characterization of `s(X, Y) ∈ multisetA N`. -/
theorem mem_multisetA_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ multisetA N ↔ X.area + Y.area = N :=
  mem_multisetA_iff N s(X, Y)

private lemma count_bind {α β : Type*} [DecidableEq β] (s : Multiset α)
    (f : α → Multiset β) (b : β) :
    (s.bind f).count b = (s.map (fun a ↦ (f a).count b)).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [Multiset.cons_bind, Multiset.count_add, ih]

private lemma count_glueMultiset_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N)
    {X Y : Rectangle} (harea : X.area + Y.area = N) :
    (glueMultiset X Y).count s(X, Y) =
      if X.isSquare ∨ Y.isSquare ∨ X = Y.transpose then 2 else 1 := by
  rw [glueMultiset_def]
  simp only [Multiset.insert_eq_cons, Multiset.count_cons, Multiset.count_singleton]
  have h1 : (s(X, Y) = s(X.transpose, Y.transpose)) ↔ (X = Y.transpose) := by
    rw [Sym2.eq_iff]
    constructor
    · rintro (⟨hXX, hYY⟩ | ⟨hXY, _⟩)
      · exact not_isSquare_both_of_not_isSumTwoSquares hN harea
          ⟨(Rectangle.isSquare_iff_transpose_eq X).mpr hXX.symm,
            (Rectangle.isSquare_iff_transpose_eq Y).mpr hYY.symm⟩ |>.elim
      · exact hXY
    · exact fun hXY ↦ Or.inr ⟨hXY, by rw [hXY, Rectangle.transpose_transpose]⟩
  have h2 : (s(X, Y) = s(X.transpose, Y)) ↔ X.isSquare := by
    rw [Sym2.eq_iff, Rectangle.isSquare_iff_transpose_eq]
    constructor
    · rintro (⟨hXX, _⟩ | ⟨hXY, hYX⟩)
      · exact hXX.symm
      · exact not_isSquare_both_of_not_isSumTwoSquares hN harea
          ⟨(Rectangle.isSquare_iff_transpose_eq X).mpr (hYX.symm.trans hXY.symm),
            (Rectangle.isSquare_iff_transpose_eq Y).mpr
              ((congrArg Rectangle.transpose hXY.symm).trans hYX.symm)⟩ |>.elim
    · exact fun hX ↦ Or.inl ⟨hX.symm, rfl⟩
  have h3 : (s(X, Y) = s(X, Y.transpose)) ↔ Y.isSquare := by
    rw [Sym2.congr_right, Rectangle.isSquare_iff_transpose_eq, eq_comm]
  rw [ite_congr (propext h1) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext h2) (fun _ ↦ rfl) (fun _ ↦ rfl),
    ite_congr (propext h3) (fun _ ↦ rfl) (fun _ ↦ rfl)]
  by_cases hXY : X = Y.transpose
  · have ⟨hnX, hnY⟩ := not_isSquare_of_transpose_eq_of_not_isSumTwoSquares hN harea hXY
    rw [Rectangle.isSquare_iff] at hnX hnY; simp [hXY, hnY, eq_comm]
  · by_cases hX : X.isSquare
    · have hnY : ¬ Y.isSquare := fun hY ↦
        not_isSquare_both_of_not_isSumTwoSquares hN harea ⟨hX, hY⟩
      rw [Rectangle.isSquare_iff] at hX hnY; simp [hXY, hX, hnY]
    · by_cases hY : Y.isSquare <;> (rw [Rectangle.isSquare_iff] at hX hY; simp [hXY, hX, hY])

/-- Multiplicity formula for elements of `multisetA N` when `N` is not a sum of two squares. -/
theorem count_multisetA_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N)
    {X Y : Rectangle} (hs : s(X, Y) ∈ multisetA N) :
    (multisetA N).count s(X, Y) =
      if X.isSquare ∨ Y.isSquare ∨ X = Y.transpose then 2 else 1 := by
  have harea : X.area + Y.area = N := mem_multisetA_mk.mp hs
  let p₀ : Sym2 Rectangle := canonicalizeSym2 s(X, Y)
  have hp₀ : p₀ ∈ canonicalPairs N := by
    dsimp only [p₀]; rw [canonicalizeSym2_mk]
    exact mem_canonicalPairs_mk.mpr
      ⟨Rectangle.isCanonical_canonicalize X, Rectangle.isCanonical_canonicalize Y, by simp [harea]⟩
  rw [multisetA_def, count_bind]
  have hsum : ((canonicalPairs N).val.map
      (fun p ↦ (glueSym2Multiset p).count s(X, Y))).sum =
      ∑ p ∈ canonicalPairs N, (glueSym2Multiset p).count s(X, Y) := rfl
  rw [hsum, Finset.sum_eq_single p₀]
  · dsimp only [p₀]; rw [glueSym2Multiset_canonicalizeSym2, glueSym2Multiset_mk]
    exact count_glueMultiset_of_not_isSumTwoSquares hN harea
  · intro p hp hne
    rw [Multiset.count_eq_zero]
    exact fun hmem ↦ hne (by
      rw [← canonicalizeSym2_eq_self_of_mem_canonicalPairs hp,
        ← canonicalizeSym2_eq_of_mem_glueSym2Multiset hmem])
  · exact fun hnot ↦ absurd hp₀ hnot

/-! ### Subsets `setB`, `setC`, `setD`, `setE` of `(multisetA N).toFinset` -/

/-- The set $\mathcal{B}$ of pairs `{X, Y} ∈ multisetA N` with `X.cols ≠ Y.cols`. -/
def setB (N : ℕ) : Finset (Sym2 Rectangle) :=
  (multisetA N).toFinset.filter fun s ↦
    Sym2.lift ⟨fun X Y ↦ decide (X.cols ≠ Y.cols), fun _ _ ↦ by simp [ne_comm]⟩ s = true

/-- The set $\mathcal{C}$ of pairs `{X, Y} ∈ multisetA N` where `X` or `Y` is a square. -/
def setC (N : ℕ) : Finset (Sym2 Rectangle) :=
  (multisetA N).toFinset.filter fun s ↦
    Sym2.lift ⟨fun X Y ↦ decide (X.isSquare ∨ Y.isSquare), fun _ _ ↦ by simp [or_comm]⟩ s = true

/-- The set $\mathcal{D}$ of pairs `{X, Y} ∈ multisetA N` with `X.cols = Y.cols`. -/
def setD (N : ℕ) : Finset (Sym2 Rectangle) :=
  (multisetA N).toFinset.filter fun s ↦
    Sym2.lift ⟨fun X Y ↦ decide (X.cols = Y.cols), fun _ _ ↦ by simp [eq_comm]⟩ s = true

/-- The set $\mathcal{E}$ of pairs `{X, Y} ∈ multisetA N` with `X = Y.transpose`. -/
def setE (N : ℕ) : Finset (Sym2 Rectangle) :=
  (multisetA N).toFinset.filter fun s ↦
    Sym2.lift ⟨fun X Y ↦ decide (X = Y.transpose), fun a b ↦ by
      simp only [decide_eq_decide]
      exact ⟨fun h ↦ by subst h; exact (Rectangle.transpose_transpose b).symm,
        fun h ↦ by subst h; exact (Rectangle.transpose_transpose a).symm⟩⟩ s = true

/-- Membership characterization for `setB N`. -/
theorem mem_setB_iff {N : ℕ} {s : Sym2 Rectangle} :
    s ∈ setB N ↔ s ∈ multisetA N ∧
      Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols, fun _ _ ↦ propext ne_comm⟩ s := by
  induction s using Sym2.ind with | _ X Y => simp [setB]

/-- Membership characterization of `s(X, Y) ∈ setB N`. -/
theorem mem_setB_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ setB N ↔ X.area + Y.area = N ∧ X.cols ≠ Y.cols := by
  rw [mem_setB_iff, mem_multisetA_mk, Sym2.lift_mk]

/-- Membership characterization for `setC N`. -/
theorem mem_setC_iff {N : ℕ} {s : Sym2 Rectangle} :
    s ∈ setC N ↔ s ∈ multisetA N ∧
      Sym2.lift ⟨fun X Y ↦ X.isSquare ∨ Y.isSquare, fun _ _ ↦ propext or_comm⟩ s := by
  induction s using Sym2.ind with | _ X Y => simp [setC]

/-- Membership characterization of `s(X, Y) ∈ setC N`. -/
theorem mem_setC_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ setC N ↔ X.area + Y.area = N ∧ (X.isSquare ∨ Y.isSquare) := by
  rw [mem_setC_iff, mem_multisetA_mk, Sym2.lift_mk]

/-- Membership characterization for `setD N`. -/
theorem mem_setD_iff {N : ℕ} {s : Sym2 Rectangle} :
    s ∈ setD N ↔ s ∈ multisetA N ∧
      Sym2.lift ⟨fun X Y ↦ X.cols = Y.cols, fun _ _ ↦ propext eq_comm⟩ s := by
  induction s using Sym2.ind with | _ X Y => simp [setD]

/-- Membership characterization of `s(X, Y) ∈ setD N`. -/
theorem mem_setD_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ setD N ↔ X.area + Y.area = N ∧ X.cols = Y.cols := by
  rw [mem_setD_iff, mem_multisetA_mk, Sym2.lift_mk]

/-- Membership characterization for `setE N`. -/
theorem mem_setE_iff {N : ℕ} {s : Sym2 Rectangle} :
    s ∈ setE N ↔ s ∈ multisetA N ∧
      Sym2.lift ⟨fun X Y ↦ X = Y.transpose, fun a b ↦ propext
        ⟨fun h ↦ by subst h; exact (Rectangle.transpose_transpose b).symm,
          fun h ↦ by subst h; exact (Rectangle.transpose_transpose a).symm⟩⟩ s := by
  induction s using Sym2.ind with | _ X Y => simp [setE]

/-- Membership characterization of `s(X, Y) ∈ setE N`. -/
theorem mem_setE_mk {N : ℕ} {X Y : Rectangle} :
    s(X, Y) ∈ setE N ↔ X.area + Y.area = N ∧ X = Y.transpose := by
  rw [mem_setE_iff, mem_multisetA_mk, Sym2.lift_mk]

/-! ### Counting multisets: double-counting identity -/

private lemma sum_toFinset_count {α : Type*} [DecidableEq α] (m : Multiset α) :
    ∑ a ∈ m.toFinset, m.count a = m.card := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a m ih =>
    by_cases ha : a ∈ m
    · have hto : (a ::ₘ m).toFinset = m.toFinset := by ext x; simp [ha]
      rw [hto, Multiset.card_cons]
      have hsum : ∑ x ∈ m.toFinset, (a ::ₘ m).count x =
          ∑ x ∈ m.toFinset, (m.count x + if x = a then 1 else 0) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [Multiset.count_cons, eq_comm]
      rw [hsum, Finset.sum_add_distrib, ih, Finset.sum_ite_eq',
        ite_eq_left (Multiset.mem_toFinset.mpr ha)]
    · have hmem : a ∉ m.toFinset := by simpa using ha
      rw [Multiset.toFinset_cons, Finset.sum_insert hmem, Multiset.count_cons_self,
        Multiset.count_eq_zero_of_notMem ha, Nat.zero_add, Multiset.card_cons]
      have hcongr : ∑ x ∈ m.toFinset, (a ::ₘ m).count x = ∑ x ∈ m.toFinset, m.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ a := fun h ↦ hmem (h ▸ hx)
        exact Multiset.count_cons_of_ne hne m
      rw [hcongr, ih]; omega

/-- Double-counting decomposition of `multisetA N` into `setB N`, `setC N`, `setD N`, and
`setE N` when `N` is not a sum of two squares. -/
theorem card_multisetA_eq_add_sets {N : ℕ} (hN : ¬ IsSumTwoSquares N) :
    (multisetA N).card = (setB N).card + (setC N).card + (setD N).card + (setE N).card := by
  rw [← sum_toFinset_count (multisetA N), setB, setC, setD, setE, Finset.card_filter,
    Finset.card_filter, Finset.card_filter, Finset.card_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hsA : s ∈ multisetA N := Multiset.mem_toFinset.mp hs
  induction s using Sym2.ind with
  | _ X Y =>
    have harea : X.area + Y.area = N := mem_multisetA_mk.mp hsA
    rw [count_multisetA_of_not_isSumTwoSquares hN hsA]
    simp only [Sym2.lift_mk, decide_eq_true_eq, Rectangle.isSquare_iff]
    by_cases hXY : X = Y.transpose
    · have ⟨_, hnY⟩ := not_isSquare_of_transpose_eq_of_not_isSumTwoSquares hN harea hXY
      rw [Rectangle.isSquare_iff] at hnY
      simp [hXY, hnY, eq_comm]
    · by_cases hcols : X.cols = Y.cols
      · by_cases hsq : X.rows = Y.cols ∨ Y.rows = Y.cols <;> simp [hXY, hcols, hsq]
      · by_cases hsq : X.rows = X.cols ∨ Y.rows = Y.cols <;> simp [hXY, hcols, hsq]

/-! ### Exact cardinalities of `setB`, `setC`, `setD`, `setE` -/

/-- `(setB N).card` equals $\nu_2(N)$, the number of partitions of `N` with two part sizes. -/
theorem card_setB (N : ℕ) : (setB N).card = nu 2 N := by
  have hmemB : ∀ {s : Sym2 Rectangle}, s ∈ setB N →
      Sym2.lift ⟨fun X Y ↦ X.cols ≠ Y.cols ∧ X.area + Y.area = N,
        fun _ _ ↦ by simp [ne_comm, add_comm]⟩ s := fun {s} hs ↦ by
    induction s using Sym2.ind with
    | _ X Y => obtain ⟨ha, hc⟩ := mem_setB_mk.mp hs; exact ⟨hc, ha⟩
  rw [nu_def]
  refine (Finset.card_bij
    (fun s hs ↦ ((twoPartPartitions_equiv_distinctCols_sym2 N).symm ⟨s, hmemB hs⟩).1)
    (fun s hs ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ((twoPartPartitions_equiv_distinctCols_sym2 N).symm ⟨s, hmemB hs⟩).2)
    (fun s₁ hs₁ s₂ hs₂ hEq ↦ congrArg Subtype.val
      ((twoPartPartitions_equiv_distinctCols_sym2 N).symm.injective (Subtype.ext hEq)))
    ?_).symm.symm
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  let q := twoPartPartitions_equiv_distinctCols_sym2 N ⟨p, hp⟩
  refine ⟨q.1, ?_, by simp only [q, Subtype.coe_eta, Equiv.symm_apply_apply]⟩
  induction hq : q.1 using Sym2.ind with
  | _ X Y =>
    have hmem := q.2; rw [hq, Sym2.lift_mk] at hmem
    exact mem_setB_mk.mpr ⟨hmem.2, hmem.1⟩

private def setCMap (N : ℕ) (kd : Σ _ : ℕ, ℕ)
    (hkd : kd ∈ ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).sigma
      (fun k ↦ (N - k ^ 2).divisors)) : Sym2 Rectangle :=
  let hmem := Finset.mem_sigma.mp hkd
  let hk := (Finset.mem_filter.mp hmem.1).2
  let h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hmem.1).1).1
  let hd := (Nat.mem_divisors.mp hmem.2).1
  let hd_pos := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hk)
  let hq_pos := Nat.div_pos (Nat.le_of_dvd (Nat.sub_pos_of_lt hk) hd) hd_pos
  s(⟨kd.1, kd.1, h1, h1⟩, ⟨kd.2, (N - kd.1 ^ 2) / kd.2, hd_pos, hq_pos⟩)

private lemma setCMap_mem {N : ℕ} {kd : Σ _ : ℕ, ℕ}
    (hkd : kd ∈ ((Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)).sigma
      (fun k ↦ (N - k ^ 2).divisors)) :
    setCMap N kd hkd ∈ setC N := by
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors] at hkd
  rw [setCMap, mem_setC_mk]
  refine ⟨?_, Or.inl ((Rectangle.isSquare_iff _).mpr rfl)⟩
  rw [Rectangle.area_def, Rectangle.area_def]; dsimp only
  rw [Nat.mul_div_cancel' hkd.2.1, ← sq]; omega

/-- When `N` is not a sum of two squares,
`|(setC N)| = ∑ 1 ≤ k < √N, σ 0 (N - k ^ 2)`. -/
theorem card_setC {N : ℕ} (hN : ¬ IsSumTwoSquares N) :
    (setC N).card =
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) := by
  let K := (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N)
  have hsigma : (K.sigma (fun k ↦ (N - k ^ 2).divisors)).card = ∑ k ∈ K, σ 0 (N - k ^ 2) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun k _ ↦ (ArithmeticFunction.sigma_zero_apply _).symm
  rw [← hsigma]
  refine (Finset.card_bij (fun kd hkd ↦ setCMap N kd hkd) (fun _ hkd ↦ setCMap_mem hkd)
    ?_ ?_).symm
  · intro ⟨k₁, d₁⟩ _ ⟨k₂, d₂⟩ hkd₂ hEq
    have hmem₂ := mem_setC_mk.mp (setCMap_mem hkd₂)
    dsimp only [setCMap] at hEq hmem₂
    rcases Sym2.eq_iff.mp hEq with ⟨hX, hY⟩ | ⟨hXY, _⟩
    · have hk : k₁ = k₂ := congrArg Rectangle.rows hX
      have hd : d₁ = d₂ := congrArg Rectangle.rows hY
      ext <;> simp [hk, hd]
    · exact absurd ⟨(Rectangle.isSquare_iff _).mpr rfl,
        by rw [← hXY]; exact (Rectangle.isSquare_iff _).mpr rfl⟩
        (not_isSquare_both_of_not_isSumTwoSquares hN hmem₂.1)
  · intro s hs
    induction s using Sym2.ind with
    | _ A B =>
      obtain ⟨harea, hsq⟩ := mem_setC_mk.mp hs
      have hstep : ∀ (X Y : Rectangle), X.area + Y.area = N → X.isSquare →
          ∃ kd, ∃ hkd : kd ∈ K.sigma (fun k ↦ (N - k ^ 2).divisors),
            setCMap N kd hkd = s(X, Y) := by
        intro X Y hXY hXsq
        have hk2 : X.rows ^ 2 < N := by
          rw [← Rectangle.area_eq_sq_of_isSquare hXsq]; have := Y.area_pos; omega
        have hkN : X.rows < N := by
          have : X.rows ≤ X.rows ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ X.rows_pos
          omega
        have hYsub : Y.rows * Y.cols = N - X.rows ^ 2 := by
          rw [← Rectangle.area_def, ← Rectangle.area_eq_sq_of_isSquare hXsq]; omega
        have hmem : ⟨X.rows, Y.rows⟩ ∈ K.sigma (fun k ↦ (N - k ^ 2).divisors) := by
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Ico, Nat.mem_divisors, K]
          exact ⟨⟨⟨X.rows_pos, hkN⟩, hk2⟩, ⟨Y.cols, hYsub.symm⟩, by omega⟩
        refine ⟨⟨X.rows, Y.rows⟩, hmem, ?_⟩
        rw [setCMap, Sym2.eq_iff]
        refine Or.inl ⟨Rectangle.ext rfl ((Rectangle.isSquare_iff X).mp hXsq), Rectangle.ext rfl ?_⟩
        dsimp; rw [← hYsub, Nat.mul_div_cancel_left _ Y.rows_pos]
      rcases hsq with hA | hB
      · exact hstep A B harea hA
      · obtain ⟨kd, hkd, heq⟩ := hstep B A (by omega) hB
        exact ⟨kd, hkd, heq.trans Sym2.eq_swap⟩

private def setDMap (N : ℕ) (di : Σ _ : ℕ, ℕ)
    (hdi : di ∈ N.divisors.sigma (fun d ↦ Finset.Icc 1 (d / 2))) : Sym2 Rectangle :=
  let hmem := Finset.mem_sigma.mp hdi
  let hd := Nat.mem_divisors.mp hmem.1
  let hi := Finset.mem_Icc.mp hmem.2
  let hN_pos := Nat.pos_of_ne_zero hd.2
  let hd_pos := Nat.pos_of_dvd_of_pos hd.1 hN_pos
  let hq_pos := Nat.div_pos (Nat.le_of_dvd hN_pos hd.1) hd_pos
  s(⟨di.1 - di.2, N / di.1, by have := hi.2; omega, hq_pos⟩,
    ⟨di.2, N / di.1, hi.1, hq_pos⟩)

/-- `(setD N).card = ∑ d ∈ N.divisors, d / 2`. -/
theorem card_setD (N : ℕ) : (setD N).card = ∑ d ∈ N.divisors, d / 2 := by
  have hsigma : (N.divisors.sigma (fun d ↦ Finset.Icc 1 (d / 2))).card =
      ∑ d ∈ N.divisors, d / 2 := by
    rw [Finset.card_sigma]; exact Finset.sum_congr rfl fun d _ ↦ by simp
  rw [← hsigma]
  refine (Finset.card_bij (fun di hdi ↦ setDMap N di hdi) ?_ ?_ ?_).symm
  · intro ⟨d, i⟩ hdi
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc] at hdi
    rw [setDMap, mem_setD_mk]
    refine ⟨?_, rfl⟩
    rw [Rectangle.area_def, Rectangle.area_def]; dsimp only
    rw [← Nat.add_mul, Nat.sub_add_cancel (by omega : i ≤ d), Nat.mul_div_cancel' hdi.1.1]
  · intro ⟨d₁, i₁⟩ hdi₁ ⟨d₂, i₂⟩ hdi₂ hEq
    simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc] at hdi₁ hdi₂
    dsimp only [setDMap] at hEq
    rcases Sym2.eq_iff.mp hEq with ⟨hX, hY⟩ | ⟨hXY, hYX⟩
    · have hXr := congrArg Rectangle.rows hX; have hYr := congrArg Rectangle.rows hY
      dsimp at hXr hYr; have hd : d₁ = d₂ := by omega
      ext <;> simp [hd, hYr]
    · have h1 := congrArg Rectangle.rows hXY; have h2 := congrArg Rectangle.rows hYX
      dsimp at h1 h2
      have hd : d₁ = d₂ := by omega
      have hi : i₁ = i₂ := by omega
      ext <;> simp [hd, hi]
  · intro s hs
    induction s using Sym2.ind with
    | _ A B =>
      obtain ⟨harea, hcols⟩ := mem_setD_mk.mp hs
      have hstep : ∀ (X Y : Rectangle), X.area + Y.area = N → X.cols = Y.cols →
          Y.rows ≤ X.rows →
          ∃ di, ∃ hdi : di ∈ N.divisors.sigma (fun d ↦ Finset.Icc 1 (d / 2)),
            setDMap N di hdi = s(X, Y) := by
        intro X Y hXY hXYcols hle
        have hN0 : N ≠ 0 := by have := X.area_pos; omega
        have hmul : (X.rows + Y.rows) * X.cols = N := by
          rw [Nat.add_mul, ← Rectangle.area_def, hXYcols, ← Rectangle.area_def, hXY]
        have hdiv : N / (X.rows + Y.rows) = X.cols := by
          rw [← hmul, Nat.mul_div_cancel_left _ (Nat.add_pos_left X.rows_pos Y.rows)]
        have hmem : ⟨X.rows + Y.rows, Y.rows⟩ ∈
            N.divisors.sigma (fun d ↦ Finset.Icc 1 (d / 2)) := by
          simp only [Finset.mem_sigma, Nat.mem_divisors, Finset.mem_Icc]
          exact ⟨⟨⟨X.cols, hmul.symm⟩, hN0⟩, Y.rows_pos, by omega⟩
        refine ⟨⟨X.rows + Y.rows, Y.rows⟩, hmem, ?_⟩
        rw [setDMap, Sym2.eq_iff]
        exact Or.inl ⟨Rectangle.ext (by dsimp; omega) hdiv,
          Rectangle.ext rfl (hdiv.trans hXYcols)⟩
      by_cases hle : B.rows ≤ A.rows
      · exact hstep A B harea hcols hle
      · obtain ⟨di, hdi, heq⟩ := hstep B A (by omega) hcols.symm (by omega)
        exact ⟨di, hdi, heq.trans Sym2.eq_swap⟩

private lemma sigma_zero_eq_two_mul_card_lt {M : ℕ} (hN : ¬ IsSumTwoSquares (2 * M)) :
    (∀ d ∈ M.divisors, d ≠ M / d) ∧
      M.divisors.card = 2 * (M.divisors.filter (fun d ↦ d < M / d)).card := by
  have hne : ∀ d ∈ M.divisors, d ≠ M / d := fun d hd heq ↦ by
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hsq : d ^ 2 = M := by
      calc d ^ 2 = d * d := sq d
        _ = d * (M / d) := by nth_rw 2 [heq]
        _ = M := Nat.mul_div_cancel' hdvd
    exact hN ⟨d, d, by omega⟩
  let S := M.divisors.filter (fun d ↦ d < M / d)
  let T := M.divisors.filter (fun d ↦ M / d < d)
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun d _ ↦ M / d) ?_ ?_ ?_
    · intro d hd; simp only [S, T, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hd.1.2⟩, ?_⟩
      rw [Nat.div_div_self hd.1.1 hd.1.2]; exact hd.2
    · intro d₁ hd₁ d₂ hd₂ hEq; simp only [S, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      rw [← Nat.div_div_self hd₁.1.1 hd₁.1.2, hEq, Nat.div_div_self hd₂.1.1 hd₂.1.2]
    · intro q hq; simp only [S, T, Finset.mem_filter, Nat.mem_divisors] at hq ⊢
      refine ⟨M / q, ⟨⟨Nat.div_dvd_of_dvd hq.1.1, hq.1.2⟩, ?_⟩, Nat.div_div_self hq.1.1 hq.1.2⟩
      rw [Nat.div_div_self hq.1.1 hq.1.2]; exact hq.2
  have hT_eq : M.divisors.filter (fun d ↦ ¬ d < M / d) = T := by
    ext d; simp only [T, Finset.mem_filter, and_congr_right_iff]
    intro hd; have := hne d hd; omega
  have hsplit : M.divisors.card = S.card + T.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := M.divisors) (p := fun d ↦ d < M / d), hT_eq]
  exact ⟨hne, by rw [hsplit, ← hST, two_mul]⟩

/-- When `N` is even and not a sum of two squares, `σ 0 (N / 2)` is even. -/
theorem two_dvd_sigma_zero_half_of_not_isSumTwoSquares {N : ℕ} (hN : ¬ IsSumTwoSquares N)
    (hEven : Even N) : 2 ∣ σ 0 (N / 2) := by
  obtain ⟨M, rfl⟩ := even_iff_exists_two_mul.mp hEven
  rw [Nat.mul_div_cancel_left M (by omega), ArithmeticFunction.sigma_zero_apply,
    (sigma_zero_eq_two_mul_card_lt hN).2]
  exact dvd_mul_right 2 _

/-- When `N` is not a sum of two squares,
`(setE N).card = if Even N then σ 0 (N / 2) / 2 else 0`. -/
theorem card_setE {N : ℕ} (hN : ¬ IsSumTwoSquares N) :
    (setE N).card = if Even N then σ 0 (N / 2) / 2 else 0 := by
  by_cases hEven : Even N
  · rw [ite_eq_left hEven]
    obtain ⟨M, rfl⟩ := even_iff_exists_two_mul.mp hEven
    have hM0 : M ≠ 0 := by have := pos_of_not_isSumTwoSquares hN; omega
    obtain ⟨hne, hcard2⟩ := sigma_zero_eq_two_mul_card_lt hN
    rw [Nat.mul_div_cancel_left M (by omega), ArithmeticFunction.sigma_zero_apply, hcard2,
      Nat.mul_div_cancel_left _ (by omega)]
    refine (Finset.card_bij
      (fun d hd ↦
        let hdvd := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        let hd_pos := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hM0)
        let hq_pos := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hM0) hdvd) hd_pos
        s(⟨d, M / d, hd_pos, hq_pos⟩, ⟨M / d, d, hq_pos, hd_pos⟩))
      ?_ ?_ ?_).symm
    · intro d hd; simp only [Finset.mem_filter, Nat.mem_divisors] at hd
      rw [mem_setE_mk]; refine ⟨?_, rfl⟩
      rw [Rectangle.area_def, Rectangle.area_def, Nat.mul_div_cancel' hd.1.1,
        mul_comm, Nat.mul_div_cancel' hd.1.1, two_mul]
    · intro d₁ hd₁ d₂ hd₂ hEq; simp only [Finset.mem_filter] at hd₁ hd₂
      rcases Sym2.eq_iff.mp hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact congrArg Rectangle.rows h1
      · have hr1 := congrArg Rectangle.rows h1; have hr2 := congrArg Rectangle.rows h2
        dsimp at hr1 hr2; omega
    · intro s hs; induction s using Sym2.ind with
      | _ A B =>
        obtain ⟨harea, hAB⟩ := mem_setE_mk.mp hs
        have hA_area : A.area = M := by
          have : B.area = A.area := by rw [hAB, Rectangle.area_transpose]
          omega
        have hAmul : A.rows * A.cols = M := by rw [← Rectangle.area_def, hA_area]
        have hdvdA : A.rows ∣ M := ⟨A.cols, hAmul.symm⟩
        have hdivA : M / A.rows = A.cols := by rw [← hAmul, Nat.mul_div_cancel_left _ A.rows_pos]
        have hmemA : A.rows ∈ M.divisors := Nat.mem_divisors.mpr ⟨hdvdA, hM0⟩
        rcases lt_or_gt_of_ne (hne A.rows hmemA) with hlt | hgt
        · refine ⟨A.rows, Finset.mem_filter.mpr ⟨hmemA, hlt⟩, ?_⟩
          rw [Sym2.eq_iff]
          exact Or.inl ⟨Rectangle.ext rfl hdivA,
            Rectangle.ext (by dsimp; rw [hdivA, hAB, Rectangle.transpose_cols])
              (by dsimp; rw [hAB, Rectangle.transpose_rows])⟩
        · have hdvdB : M / A.rows ∣ M := Nat.div_dvd_of_dvd hdvdA
          have hdivB : M / (M / A.rows) = A.rows := Nat.div_div_self hdvdA hM0
          refine ⟨M / A.rows, Finset.mem_filter.mpr
            ⟨Nat.mem_divisors.mpr ⟨hdvdB, hM0⟩, by rwa [hdivB]⟩, ?_⟩
          rw [Sym2.eq_iff]
          exact Or.inr ⟨Rectangle.ext (by dsimp; rw [hdivA, hAB, Rectangle.transpose_cols])
            (by dsimp; rw [hdivB, hAB, Rectangle.transpose_rows]), Rectangle.ext hdivB hdivA⟩
  · rw [ite_eq_right hEven, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro s hs; induction s using Sym2.ind with
    | _ A B =>
      obtain ⟨harea, hAB⟩ := mem_setE_mk.mp hs
      have hB : B.area = A.area := by rw [hAB, Rectangle.area_transpose]
      exact hEven ⟨A.area, by omega⟩

/-- Combined cardinality identities for `setB N`, `setC N`, `setD N`, and `setE N` when `N` is
not a sum of two squares. -/
theorem sizeBCDE {N : ℕ} (hN : ¬ IsSumTwoSquares N) :
    (setB N).card = nu 2 N ∧
    (setC N).card = ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) ∧
    (setD N).card = ∑ d ∈ N.divisors, d / 2 ∧
    (setE N).card = if Even N then σ 0 (N / 2) / 2 else 0 :=
  ⟨card_setB N, card_setC hN, card_setD N, card_setE hN⟩

/-! ### Witness for $N = 6$ -/

/-- `6` cannot be written as a sum of two squares. -/
theorem not_isSumTwoSquares_six : ¬ IsSumTwoSquares 6 := by
  rintro ⟨a, b, hab⟩
  have ha : a ≤ 2 := by nlinarith
  have hb : b ≤ 2 := by nlinarith
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;> omega

/-- At `N = 6`, there are `4` canonical pairs and `|(multisetA 6)| = 16`. -/
theorem card_multisetA_six : (multisetA 6).card = 16 := by
  let p₁ : Sym2 Rectangle := s(⟨1, 5, by omega, by omega⟩, ⟨1, 1, by omega, by omega⟩)
  let p₂ : Sym2 Rectangle := s(⟨1, 4, by omega, by omega⟩, ⟨1, 2, by omega, by omega⟩)
  let p₃ : Sym2 Rectangle := s(⟨2, 2, by omega, by omega⟩, ⟨1, 2, by omega, by omega⟩)
  let p₄ : Sym2 Rectangle := s(⟨1, 3, by omega, by omega⟩, ⟨1, 3, by omega, by omega⟩)
  have hcp : canonicalPairs 6 = {p₁, p₂, p₃, p₄} := by
    ext s
    induction s using Sym2.ind with
    | _ A B =>
      rw [mem_canonicalPairs_mk]
      simp only [Finset.mem_insert, Finset.mem_singleton, p₁, p₂, p₃, p₄, Sym2.eq_iff]
      constructor
      · rintro ⟨hA, hB, hsum⟩
        rw [Rectangle.isCanonical_iff] at hA hB
        rw [Rectangle.area_def, Rectangle.area_def] at hsum
        have hAr_pos := A.rows_pos; have hAc_pos := A.cols_pos
        have hBr_pos := B.rows_pos; have hBc_pos := B.cols_pos
        have hAr_le : A.rows ≤ 2 := by nlinarith
        have hBr_le : B.rows ≤ 2 := by nlinarith
        rcases (by omega : A.rows = 1 ∨ A.rows = 2) with hAr | hAr <;>
          rcases (by omega : B.rows = 1 ∨ B.rows = 2) with hBr | hBr
        · have hc : A.cols + B.cols = 6 := by nlinarith
          rcases (by omega :
              (A.cols = 5 ∧ B.cols = 1) ∨ (A.cols = 1 ∧ B.cols = 5) ∨
              (A.cols = 4 ∧ B.cols = 2) ∨ (A.cols = 2 ∧ B.cols = 4) ∨
              (A.cols = 3 ∧ B.cols = 3)) with
            ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩ | ⟨hAc, hBc⟩
          · exact Or.inl (Or.inl ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩)
          · exact Or.inl (Or.inr ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩)
          · exact Or.inr (Or.inl (Or.inl ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩))
          · exact Or.inr (Or.inl (Or.inr ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩)))
        · have : A.cols + 2 * B.cols = 6 := by rw [hAr, hBr] at hsum; linarith
          have hBc : B.cols = 2 := by omega
          have hAc : A.cols = 2 := by omega
          exact Or.inr (Or.inr (Or.inl (Or.inr ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩)))
        · have : 2 * A.cols + B.cols = 6 := by rw [hAr, hBr] at hsum; linarith
          have hAc : A.cols = 2 := by omega
          have hBc : B.cols = 2 := by omega
          exact Or.inr (Or.inr (Or.inl (Or.inl ⟨Rectangle.ext hAr hAc, Rectangle.ext hBr hBc⟩)))
        · nlinarith
      · intro hmem
        rcases hmem with h | h | h | h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          (rw [h1, h2]; exact ⟨(Rectangle.isCanonical_iff _).mpr (by decide),
            (Rectangle.isCanonical_iff _).mpr (by decide),
            by simp only [Rectangle.area_def]⟩)
  have hcard4 : (canonicalPairs 6).card = 4 := by
    rw [hcp, Finset.card_insert_of_notMem (by simp [p₁, p₂, p₃, p₄, Rectangle.ext_iff]),
      Finset.card_insert_of_notMem (by simp [p₂, p₃, p₄, Rectangle.ext_iff]),
      Finset.card_insert_of_notMem (by simp [p₃, p₄, Rectangle.ext_iff]),
      Finset.card_singleton]
  rw [card_multisetA_eq_four_mul, hcard4]

/-- `(setC 6).card = 4`. -/
theorem card_setC_six : (setC 6).card = 4 := by
  rw [card_setC not_isSumTwoSquares_six, show (Finset.Ico 1 6).filter (fun k ↦ k ^ 2 < 6) =
    {1, 2} by decide]
  norm_num [ArithmeticFunction.sigma_zero_apply]; decide

/-- `(setD 6).card = 5`. -/
theorem card_setD_six : (setD 6).card = 5 := by
  rw [card_setD, show (6 : ℕ).divisors = {1, 2, 3, 6} by decide]; norm_num

/-- `(setE 6).card = 1`. -/
theorem card_setE_six : (setE 6).card = 1 := by
  rw [card_setE not_isSumTwoSquares_six, ite_eq_left (by decide : Even 6),
    show (6 : ℕ) / 2 = 3 by norm_num, ArithmeticFunction.sigma_zero_apply,
    show (3 : ℕ).divisors = {1, 3} by decide]
  norm_num

/-- `(setB 6).card = 6` (equivalently, $\nu_2(6) = 6$). -/
theorem card_setB_six : (setB 6).card = 6 := by
  have hsum := card_multisetA_eq_add_sets not_isSumTwoSquares_six
  rw [card_multisetA_six, card_setC_six, card_setD_six, card_setE_six] at hsum; omega

/-! ### Simplifications for $N = 2m$ ($m$ odd) and main double-counting congruence -/

private lemma two_mul_card_setD_add_sigma_zero_of_odd {m : ℕ} (hm : Odd m) :
    2 * (setD (2 * m)).card + σ 0 m = σ 1 (2 * m) := by
  rw [card_setD]
  have hmul : 2 * (∑ d ∈ (2 * m).divisors, d / 2) =
      ∑ d ∈ (2 * m).divisors, 2 * (d / 2) := Finset.mul_sum _ _ _
  have hsum_eq : ∑ d ∈ (2 * m).divisors, (2 * (d / 2) + if Odd d then 1 else 0) =
      ∑ d ∈ (2 * m).divisors, d := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rcases Nat.even_or_odd d with hd | hd
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hd
      rw [ite_eq_right (Nat.not_odd_iff_even.mpr (even_two_mul k))]; omega
    · obtain ⟨k, rfl⟩ := hd; rw [ite_eq_left ⟨k, rfl⟩]; omega
  have hodd_filter : (2 * m).divisors.filter Odd = m.divisors := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hdvd, hm0⟩, hodd⟩
      exact ⟨(Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdvd, by omega⟩
    · rintro ⟨hdvd, hm0⟩
      refine ⟨⟨dvd_mul_of_dvd_right hdvd 2, by omega⟩, ?_⟩
      obtain ⟨k, rfl⟩ := hdvd; exact (Nat.odd_mul.mp hm).1
  have hodd_sum : ∑ d ∈ (2 * m).divisors, (if Odd d then 1 else 0) = σ 0 m := by
    rw [← Finset.card_filter, hodd_filter, ArithmeticFunction.sigma_zero_apply]
  rw [hmul, ← hodd_sum, ← Finset.sum_add_distrib, hsum_eq, ArithmeticFunction.sigma_one_apply]

/-- When `N = 2 * m` with `m` odd and `N` is not a sum of two squares, `2 ∣ σ 1 N`. -/
theorem two_dvd_sigma_one_of_not_isSumTwoSquares_two_mul {N m : ℕ} (hN : N = 2 * m) (hm : Odd m)
    (hnsq : ¬ IsSumTwoSquares N) : 2 ∣ σ 1 N := by
  subst hN
  have h2m : 2 ∣ σ 0 m := by
    have h := two_dvd_sigma_zero_half_of_not_isSumTwoSquares hnsq (even_two_mul m)
    rwa [Nat.mul_div_cancel_left m (by omega)] at h
  rw [← two_mul_card_setD_add_sigma_zero_of_odd hm]
  exact dvd_add (dvd_mul_right 2 _) h2m

/-- For `N = 2 * m` with `m` odd, `(setD (2 * m)).card = (σ 1 (2 * m) - σ 0 m) / 2`. -/
theorem card_setD_two_mul_odd {m : ℕ} (hm : Odd m) :
    (setD (2 * m)).card = (σ 1 (2 * m) - σ 0 m) / 2 := by
  have hrel := two_mul_card_setD_add_sigma_zero_of_odd hm
  have hsub : σ 1 (2 * m) - σ 0 m = 2 * (setD (2 * m)).card := by omega
  rw [hsub, Nat.mul_div_cancel_left _ (by omega)]

/-- For `N = 2 * m` not a sum of two squares, `(setE (2 * m)).card = σ 0 m / 2`. -/
theorem card_setE_two_mul_odd {m : ℕ} (hnsq : ¬ IsSumTwoSquares (2 * m)) :
    (setE (2 * m)).card = σ 0 m / 2 := by
  rw [card_setE hnsq, ite_eq_left (even_two_mul m), Nat.mul_div_cancel_left m (by omega)]

/-- For `N = 2 * m` with `m` odd and `2 * m` not a sum of two squares,
`(setD (2 * m)).card + (setE (2 * m)).card = σ 1 (2 * m) / 2`. -/
theorem card_setD_add_card_setE_two_mul_odd {m : ℕ} (hm : Odd m)
    (hnsq : ¬ IsSumTwoSquares (2 * m)) :
    (setD (2 * m)).card + (setE (2 * m)).card = σ 1 (2 * m) / 2 := by
  have h2m : 2 ∣ σ 0 m := by
    have h := two_dvd_sigma_zero_half_of_not_isSumTwoSquares hnsq (even_two_mul m)
    rwa [Nat.mul_div_cancel_left m (by omega)] at h
  have h2E : 2 * (setE (2 * m)).card = σ 0 m := by
    rw [card_setE_two_mul_odd hnsq]; exact Nat.mul_div_cancel' h2m
  have hsum : 2 * ((setD (2 * m)).card + (setE (2 * m)).card) = σ 1 (2 * m) := by
    rw [mul_add, h2E, two_mul_card_setD_add_sigma_zero_of_odd hm]
  rw [← hsum, Nat.mul_div_cancel_left _ (by omega)]

/-- If `N = 2 * m` with `m` odd and `N` is not a sum of two squares, then
$\nu_2(N) + \sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2) +
\frac{1}{2}\sigma_1(N) \equiv 0 \pmod 4$. -/
theorem doublecount {N m : ℕ} (hnsq : ¬ IsSumTwoSquares N) (hN : N = 2 * m) (hm : Odd m) :
    nu 2 N + (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2)) +
      σ 1 N / 2 ≡ 0 [MOD 4] := by
  subst hN
  have hdvd : 4 ∣ (multisetA (2 * m)).card := four_dvd_card_multisetA (2 * m)
  rw [card_multisetA_eq_add_sets hnsq, card_setB, card_setC hnsq, add_assoc,
    add_assoc (nu 2 (2 * m)), card_setD_add_card_setE_two_mul_odd hm hnsq, ← add_assoc] at hdvd
  exact Nat.modEq_zero_iff_dvd.mpr hdvd

/-- Under the hypotheses of `doublecount`, `2` divides
$\sigma_0(N) + \sum_{k=1}^{N-1} \sigma_0(k)\sigma_0(N - k)$. -/
theorem two_dvd_sigma_zero_add_sum_mul_sigma_zero {N m : ℕ} (hnsq : ¬ IsSumTwoSquares N)
    (hN : N = 2 * m) (hm : Odd m) :
    2 ∣ σ 0 N + ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k) := by
  have hma := two_mul_nu_two_add_sigma_one N
  have h2 : 2 ∣ σ 1 N := two_dvd_sigma_one_of_not_isSumTwoSquares_two_mul hN hm hnsq
  rw [show σ 0 N + ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k) = 2 * nu 2 N + σ 1 N by omega]
  exact dvd_add (dvd_mul_right 2 _) h2

/-- Equivalent MacMahon–Andrews form of `doublecount`:
$\frac{1}{2}\bigl(\sigma_0(N) + \sum_{k=1}^{N-1} \sigma_0(k)\sigma_0(N-k)\bigr) +
\sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2) \equiv 0 \pmod 4$. -/
theorem doublecount_macMahon {N m : ℕ} (hnsq : ¬ IsSumTwoSquares N) (hN : N = 2 * m) (hm : Odd m) :
    (σ 0 N + ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k)) / 2 +
      (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2)) ≡ 0 [MOD 4] := by
  have hma := two_mul_nu_two_add_sigma_one N
  have h2s := Nat.mul_div_cancel' (two_dvd_sigma_one_of_not_isSumTwoSquares_two_mul hN hm hnsq)
  have hdiv : (σ 0 N + ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k)) / 2 = nu 2 N + σ 1 N / 2 := by
    have hsum : σ 0 N + ∑ k ∈ Finset.Ico 1 N, σ 0 k * σ 0 (N - k) =
        2 * (nu 2 N + σ 1 N / 2) := by omega
    rw [hsum, Nat.mul_div_cancel_left _ (by omega)]
  rw [hdiv]
  have hdc := doublecount hnsq hN hm
  rwa [show nu 2 N + σ 1 N / 2 +
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) =
      nu 2 N + (∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2)) +
        σ 1 N / 2 by ring]

/-! ### Hooley's representation sum identity -/

private lemma hooley_branch_sum {N : ℕ} (S : Finset ℤ)
    (hS : S = (Finset.Icc (-(N : ℤ)) N).filter (fun k : ℤ ↦ k ^ 2 < N))
    (P : ℤ → Prop) [DecidablePred P] (hP_ne : ∀ k ∈ S.filter P, k ≠ 0)
    (hP_inj : ∀ k₁ ∈ S.filter P, ∀ k₂ ∈ S.filter P, k₁.natAbs = k₂.natAbs → k₁ = k₂)
    (hP_surj : ∀ k : ℕ, 1 ≤ k → k < N → k ^ 2 < N → ∃ z ∈ S.filter P, z.natAbs = k) :
    ∑ k ∈ S.filter P, σ 0 (N - k.natAbs ^ 2) =
      ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) := by
  refine Finset.sum_bij (fun k _ ↦ k.natAbs) ?_ hP_inj ?_ (fun _ _ ↦ rfl)
  · intro k hk
    have hne := hP_ne k hk
    rw [Finset.mem_filter, hS, Finset.mem_filter] at hk
    have hk_pos : 1 ≤ k.natAbs := by omega
    have hk2 : k.natAbs ^ 2 < N := by
      have hlt : ((k.natAbs : ℤ) ^ 2) < (N : ℤ) := by rw [Int.natAbs_sq]; exact hk.1.2
      exact_mod_cast hlt
    have hk_lt_N : k.natAbs < N := by
      have : k.natAbs ≤ k.natAbs ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right _ hk_pos
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hk_pos, hk_lt_N⟩, hk2⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    obtain ⟨z, hz, hza⟩ := hP_surj k hk.1.1 hk.1.2 hk.2
    exact ⟨z, hz, hza⟩

/-- Hooley's representation sum identity for $N \ge 1$:
$\sum_{-\sqrt{N} < k < \sqrt{N}} \sigma_0(N - k^2) =
\sigma_0(N) + 2 \sum_{1 \le k < \sqrt{N}} \sigma_0(N - k^2)$. -/
theorem hooley_sum_eq (N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ (Finset.Icc (-(N : ℤ)) N).filter (fun k : ℤ ↦ k ^ 2 < N),
      σ 0 (N - k.natAbs ^ 2)) =
      σ 0 N + 2 * ∑ k ∈ (Finset.Ico 1 N).filter (fun k ↦ k ^ 2 < N), σ 0 (N - k ^ 2) := by
  let S : Finset ℤ := (Finset.Icc (-(N : ℤ)) N).filter (fun k : ℤ ↦ k ^ 2 < N)
  have h0_mem : (0 : ℤ) ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, by omega⟩, by norm_num; omega⟩
  have hsplit1 : ∑ k ∈ S, σ 0 (N - k.natAbs ^ 2) =
      (∑ k ∈ S.filter (fun k : ℤ ↦ k = 0), σ 0 (N - k.natAbs ^ 2)) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ k ≠ 0), σ 0 (N - k.natAbs ^ 2)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hzero_term : (∑ k ∈ S.filter (fun k : ℤ ↦ k = 0), σ 0 (N - k.natAbs ^ 2)) = σ 0 N := by
    have hfilt0 : S.filter (fun k : ℤ ↦ k = 0) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; exact ⟨h0_mem, rfl⟩⟩
    rw [hfilt0, Finset.sum_singleton]; simp
  have hsplit2 : ∑ k ∈ S.filter (fun k : ℤ ↦ k ≠ 0), σ 0 (N - k.natAbs ^ 2) =
      (∑ k ∈ S.filter (fun k : ℤ ↦ 0 < k), σ 0 (N - k.natAbs ^ 2)) +
      (∑ k ∈ S.filter (fun k : ℤ ↦ k < 0), σ 0 (N - k.natAbs ^ 2)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun k : ℤ ↦ k ≠ 0)) (fun k : ℤ ↦ 0 < k)]
    have hf1 : (S.filter (fun k : ℤ ↦ k ≠ 0)).filter (fun k : ℤ ↦ 0 < k) =
        S.filter (fun k : ℤ ↦ 0 < k) := by
      ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hk, _⟩, h⟩ ↦ ⟨hk, h⟩, fun ⟨hk, h⟩ ↦ ⟨⟨hk, by omega⟩, h⟩⟩
    have hf2 : (S.filter (fun k : ℤ ↦ k ≠ 0)).filter (fun k : ℤ ↦ ¬ 0 < k) =
        S.filter (fun k : ℤ ↦ k < 0) := by
      ext k; simp only [Finset.mem_filter]
      exact ⟨fun ⟨⟨hk, _⟩, _⟩ ↦ ⟨hk, by omega⟩, fun ⟨hk, _⟩ ↦ ⟨⟨hk, by omega⟩, by omega⟩⟩
    rw [hf1, hf2]
  have hpos := hooley_branch_sum S rfl (fun k ↦ 0 < k) (fun _ h ↦ by simp at h; omega)
    (fun _ h1 _ h2 h ↦ by simp at h1 h2; omega) fun k h1 hkN hk2 ↦ by
      refine ⟨(k : ℤ), Finset.mem_filter.mpr ⟨?_, by omega⟩, Int.natAbs_natCast k⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hk2⟩
  have hneg := hooley_branch_sum S rfl (fun k ↦ k < 0) (fun _ h ↦ by simp at h; omega)
    (fun _ h1 _ h2 h ↦ by simp at h1 h2; omega) fun k h1 hkN hk2 ↦ by
      refine ⟨-(k : ℤ), Finset.mem_filter.mpr ⟨?_, by omega⟩, by simp⟩
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩, by rw [neg_sq]; exact_mod_cast hk2⟩
  rw [hsplit1, hzero_term, hsplit2, hpos, hneg, two_mul]

end Papers.arxiv_2604_25394
