module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SangHyun Park, "Arc-disjoint Hamiltonian
   paths in Cayley digraphs with a normal difference subgroup", arXiv:2610.03763 (v1),
   https://arxiv.org/abs/2610.03763v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Tactic.Ring

/-!
# Even-Gap Sequences, Sector Filling, and Length Bounds

This module defines even-gap sequences in `{0, ..., N}`, their boundary and internal gap weights
(`leftWeight`, `gapHalfLengths`, `rightWeight`, `orderedWeights`, `interveningWeight`), the
sector-filling conditions (`IsSectorFilled`, `IsExactSectorFilled`), and the exact and relaxed
length inequalities (`HasLengthBound`, `HasRelaxedLengthBound`), together with span identities,
order reversal, and convex-hull restriction invariance.

## Main declarations

- `Papers.arxiv_2610_03763.IsEvenGapSeq`, `Papers.arxiv_2610_03763.leftWeight`,
  `Papers.arxiv_2610_03763.rightWeight`, `Papers.arxiv_2610_03763.gapHalfLengths`,
  `Papers.arxiv_2610_03763.orderedWeights`, `Papers.arxiv_2610_03763.interveningWeight`
- `Papers.arxiv_2610_03763.IsSectorFilled`, `Papers.arxiv_2610_03763.IsExactSectorFilled`,
  `Papers.arxiv_2610_03763.HasRelaxedLengthBound`, `Papers.arxiv_2610_03763.HasLengthBound`
- `Papers.arxiv_2610_03763.isSectorFilled_rev`, `Papers.arxiv_2610_03763.hasLengthBound_rev`,
  `Papers.arxiv_2610_03763.isSectorFilled_sub`, `Papers.arxiv_2610_03763.hasLengthBound_sub`,
  `Papers.arxiv_2610_03763.hasRelaxedLengthBound_sub`

## Source correspondence

`main.tex` (`arXiv:2610.03763v1`):
- `\label{sec:confinement}`,
  `\label{eq:abstract-length}`: `IsEvenGapSeq`, `leftWeight`, `rightWeight`, `gapHalfLengths`,
  `orderedWeights`, `interveningWeight`, `IsSectorFilled`, `IsExactSectorFilled`,
  `HasRelaxedLengthBound`, `HasLengthBound`.
- `\label{eq:hull-restriction}`: `isSectorFilled_sub`, `hasRelaxedLengthBound_sub`,
  `hasLengthBound_sub`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_03763

/-! ### Even-gap sequences, ordered weights, and span identities -/

/-- A finite set `S ⊆ {0, ..., N}` of size at least `2` with all elements of equal parity. -/
def IsEvenGapSeq (N : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ Finset.Iic N ∧ 2 ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, x % 2 = y % 2

/-- Unfolding characterization of `IsEvenGapSeq`. -/
theorem isEvenGapSeq_def {N : ℕ} {S : Finset ℕ} :
    IsEvenGapSeq N S ↔ S ⊆ Finset.Iic N ∧ 2 ≤ S.card ∧ ∀ x ∈ S, ∀ y ∈ S, x % 2 = y % 2 := Iff.rfl

/-- An even-gap sequence is nonempty. -/
theorem IsEvenGapSeq.nonempty {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S) : S.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by omega) hS.2.1)

/-- An even-gap sequence has at least two elements. -/
theorem IsEvenGapSeq.two_le_card {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S) : 2 ≤ S.card :=
  hS.2.1

/-- Every element of an even-gap sequence in `{0, ..., N}` is at most `N`. -/
theorem IsEvenGapSeq.le_bound {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S) {x : ℕ}
    (hx : x ∈ S) : x ≤ N := Finset.mem_Iic.mp (hS.1 hx)

/-- The minimum of an even-gap sequence is strictly less than its maximum. -/
theorem IsEvenGapSeq.min_lt_max {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S) :
    S.min' hS.nonempty < S.max' hS.nonempty :=
  S.min'_lt_max'_of_card (by have := hS.2.1; omega)

private theorem getElem_eq_of_eq {α : Type*} {l : List α} {i j : ℕ}
    (hi : i < l.length) (hj : j < l.length) (h : i = j) : l[i]'hi = l[j]'hj := by subst h; rfl

private theorem getElem_eq_of_list_eq {α : Type*} {l₁ l₂ : List α} (hl : l₁ = l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁[i]'hi = l₂[i]'(hl ▸ hi) := by subst hl; rfl

private theorem sort_getElem_lt {S : Finset ℕ} {i j : ℕ}
    (hi : i < (S.sort (· ≤ ·)).length) (hj : j < (S.sort (· ≤ ·)).length) (hij : i < j) :
    (S.sort (· ≤ ·))[i]'hi < (S.sort (· ≤ ·))[j]'hj :=
  (S.sortedLT_sort).getElem_lt_getElem_of_lt hij

private theorem sort_getElem_le {S : Finset ℕ} {i j : ℕ}
    (hi : i < (S.sort (· ≤ ·)).length) (hj : j < (S.sort (· ≤ ·)).length) (hij : i ≤ j) :
    (S.sort (· ≤ ·))[i]'hi ≤ (S.sort (· ≤ ·))[j]'hj :=
  (eq_or_lt_of_le hij).elim (fun e => (getElem_eq_of_eq hi hj e).le)
    (fun h => (sort_getElem_lt hi hj h).le)

/-- Left boundary weight `L = min S` (defaulting to `0` if `S` is empty). -/
def leftWeight (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0

/-- Right boundary weight `R = N - max S` (defaulting to `0` if `S` is empty). -/
def rightWeight (N : ℕ) (S : Finset ℕ) : ℕ := if h : S.Nonempty then N - S.max' h else 0

/-- Unfolding lemma for `leftWeight` on a nonempty finset. -/
@[simp] theorem leftWeight_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) :
    leftWeight S = S.min' hS := dite_eq_left hS

/-- Unfolding lemma for `rightWeight` on a nonempty finset. -/
@[simp] theorem rightWeight_of_nonempty {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    rightWeight N S = N - S.max' hS := dite_eq_left hS

/-- Internal gap half-lengths `h_i = (s_i - s_{i-1}) / 2` of a finite set of naturals. -/
def gapHalfLengths (S : Finset ℕ) : List ℕ :=
  List.zipWith (fun a b => (b - a) / 2) (S.sort (· ≤ ·)) (S.sort (· ≤ ·)).tail

/-- Unfolding lemma for `gapHalfLengths`. -/
theorem gapHalfLengths_def {S : Finset ℕ} :
    gapHalfLengths S =
      List.zipWith (fun a b => (b - a) / 2) (S.sort (· ≤ ·)) (S.sort (· ≤ ·)).tail := rfl

/-- Length of `gapHalfLengths S`. -/
@[simp] theorem gapHalfLengths_length {S : Finset ℕ} :
    (gapHalfLengths S).length = S.card - 1 := by simp [gapHalfLengths, Finset.length_sort]

/-- The `i`-th gap half-length of `S`. -/
theorem gapHalfLengths_getElem {S : Finset ℕ} {i : ℕ} (hi : i < (gapHalfLengths S).length) :
    (gapHalfLengths S)[i] =
      ((S.sort (· ≤ ·))[i + 1]'(by
        have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
        have := hi; rw [gapHalfLengths_length] at this; omega) -
      (S.sort (· ≤ ·))[i]'(by
        have hlen : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
        have := hi; rw [gapHalfLengths_length] at this; omega)) / 2 := by
  simp [gapHalfLengths, List.getElem_zipWith]

/-- Alternative characterization of `IsEvenGapSeq` via positive even consecutive gaps. -/
theorem isEvenGapSeq_iff_sorted_gaps {N : ℕ} {S : Finset ℕ} :
    IsEvenGapSeq N S ↔ S ⊆ Finset.Iic N ∧ 2 ≤ S.card ∧
      ∀ i (hi : i + 1 < (S.sort (· ≤ ·)).length),
        ∃ h ≥ 1, (S.sort (· ≤ ·))[i + 1]'hi = (S.sort (· ≤ ·))[i]'(by omega) + 2 * h := by
  constructor
  · rintro ⟨hsub, hcard, hpar⟩; refine ⟨hsub, hcard, fun i hi => ?_⟩
    have := sort_getElem_lt (S := S) (by omega) hi (Nat.lt_succ_self i)
    have hmi := (Finset.mem_sort (· ≤ ·)).mp
      (List.getElem_mem (by omega : i < (S.sort (· ≤ ·)).length))
    have hm1 := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
    have := hpar _ hmi _ hm1
    exact ⟨((S.sort (· ≤ ·))[i + 1]'hi - (S.sort (· ≤ ·))[i]'(by omega)) / 2, by omega, by omega⟩
  · rintro ⟨hsub, hcard, hgaps⟩; refine ⟨hsub, hcard, fun x hx y hy => ?_⟩
    have hstep : ∀ k i (hik : i + k < (S.sort (· ≤ ·)).length),
        (S.sort (· ≤ ·))[i]'(by omega) % 2 = (S.sort (· ≤ ·))[i + k]'hik % 2 := by
      intro k; induction k with
      | zero => intro i hik; rfl
      | succ k ih =>
        intro i hik
        obtain ⟨h, -, heq⟩ := hgaps (i + k) hik
        have h1 := ih i (by omega)
        have h2 :
            (S.sort (· ≤ ·))[i + (k + 1)]'hik % 2 =
              (S.sort (· ≤ ·))[i + k]'(by omega) % 2 := by
          rw [getElem_eq_of_eq hik (by omega : i + k + 1 < _) (by omega), heq]; omega
        rw [h1, ← h2]
    rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx) with ⟨i, hi, rfl⟩
    rcases List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy) with ⟨j, hj, rfl⟩
    rcases le_total i j with hij | hji
    · simpa [Nat.add_sub_cancel' hij] using hstep (j - i) i (by omega)
    · simpa [Nat.add_sub_cancel' hji] using (hstep (i - j) j (by omega)).symm

/-- Every internal gap half-length of an even-gap sequence is at least `1`. -/
theorem IsEvenGapSeq.one_le_gapHalfLengths {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S)
    {h : ℕ} (hh : h ∈ gapHalfLengths S) : 1 ≤ h := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hh; rw [gapHalfLengths_getElem hi]
  have hi' : i + 1 < (S.sort (· ≤ ·)).length := by
    rw [Finset.length_sort]; have := hi; rw [gapHalfLengths_length] at this; omega
  obtain ⟨g, hg, heq⟩ := (isEvenGapSeq_iff_sorted_gaps.mp hS).2.2 i hi'; omega

/-- Consecutive elements `x < y` of an even-gap sequence yield an internal gap index and
`y = x + 2 * h`. -/
theorem IsEvenGapSeq.exists_halfLength_of_consecutive {N : ℕ} {S : Finset ℕ}
    (hS : IsEvenGapSeq N S) {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x < y)
    (hconsec : ∀ z ∈ S, z ≤ x ∨ y ≤ z) :
    ∃ i, ∃ hi : i + 1 < (S.sort (· ≤ ·)).length,
      (S.sort (· ≤ ·))[i]'(by omega) = x ∧ (S.sort (· ≤ ·))[i + 1]'hi = y ∧
      y = x + 2 * (gapHalfLengths S)[i]'(by
        rw [gapHalfLengths_length, ← Finset.length_sort (s := S) (r := (· ≤ ·))]; omega) := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hx)
  obtain ⟨j, hj, hjy⟩ := List.mem_iff_getElem.mp ((Finset.mem_sort (· ≤ ·)).mpr hy)
  have hij : i < j := by by_contra! hji; have := sort_getElem_le hj hi hji; omega
  have hj_eq : j = i + 1 := by
    by_contra hne; have h1l : i + 1 < (S.sort (· ≤ ·)).length := by omega
    have hm := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h1l)
    have h1 := hix ▸ sort_getElem_lt hi h1l (by omega)
    have h2 := hjy ▸ sort_getElem_lt h1l hj (by omega); rcases hconsec _ hm with _ | _ <;> omega
  subst hj_eq; refine ⟨i, hj, hix, hjy, ?_⟩
  have hgi : i < (gapHalfLengths S).length := by
    rw [gapHalfLengths_length, ← Finset.length_sort (s := S) (r := (· ≤ ·))]; omega
  rw [gapHalfLengths_getElem hgi, hix, hjy]; have := hS.2.2 x hx y hy; omega

/-- Ordered weight list `[L, h_1, ..., h_k, R]` of `S` inside `{0, ..., N}`. -/
def orderedWeights (N : ℕ) (S : Finset ℕ) : List ℕ :=
  if S.Nonempty then leftWeight S :: (gapHalfLengths S ++ [rightWeight N S]) else []

/-- Unfolding lemma for `orderedWeights` on a nonempty finset. -/
@[simp] theorem orderedWeights_of_nonempty {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    orderedWeights N S = leftWeight S :: (gapHalfLengths S ++ [rightWeight N S]) := ite_eq_left hS

/-- Length of `orderedWeights N S` for nonempty `S`. -/
theorem orderedWeights_length {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (orderedWeights N S).length = S.card + 1 := by
  rw [orderedWeights_of_nonempty hS, List.length_cons, List.length_append,
    gapHalfLengths_length, List.length_singleton]
  have := Finset.card_pos.mpr hS; omega

/-- Entry `0` of `orderedWeights N S` is `leftWeight S`. -/
theorem orderedWeights_getElem_zero {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (orderedWeights N S)[0]'(by rw [orderedWeights_length hS]; omega) = leftWeight S := by
  simp [orderedWeights_of_nonempty hS]

/-- Entry `i + 1` of `orderedWeights N S` (`i < S.card - 1`) is `(gapHalfLengths S)[i]`. -/
theorem orderedWeights_getElem_succ {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) {i : ℕ}
    (hi : i < (gapHalfLengths S).length) :
    (orderedWeights N S)[i + 1]'(by
      rw [orderedWeights_length hS]; rw [gapHalfLengths_length] at hi; omega) =
      (gapHalfLengths S)[i] := by simp [orderedWeights_of_nonempty hS, List.getElem_append_left hi]

/-- Last entry `S.card` of `orderedWeights N S` is `rightWeight N S`. -/
theorem orderedWeights_getElem_last {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (orderedWeights N S)[S.card]'(by rw [orderedWeights_length hS]; omega) = rightWeight N S := by
  have := Finset.card_pos.mpr hS
  have hlen : (gapHalfLengths S).length = S.card - 1 := gapHalfLengths_length
  rw [getElem_eq_of_eq _ (by rw [orderedWeights_length hS]; omega)
    (by omega : S.card = (S.card - 1) + 1)]
  simp only [orderedWeights_of_nonempty hS, List.getElem_cons_succ]
  rw [List.getElem_append_right hlen.le]; simp [hlen]

/-- Sum of weights strictly between indices `a` and `b` in a weight list `w`. -/
def interveningWeight (w : List ℕ) (a b : ℕ) : ℕ :=
  ∑ c ∈ Finset.Ioo a b, if h : c < w.length then w[c] else 0

/-- Unfolding lemma for `interveningWeight`. -/
theorem interveningWeight_def {w : List ℕ} {a b : ℕ} :
    interveningWeight w a b = ∑ c ∈ Finset.Ioo a b, if h : c < w.length then w[c] else 0 := rfl

/-- Master span identity: `2 * interveningWeight (orderedWeights N S) a b` equals
`S.sort[b - 1] - S.sort[a]`. -/
theorem two_mul_interveningWeight_eq {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S)
    {a b : ℕ} (hab : a < b) (hb : b < (orderedWeights N S).length) :
    2 * interveningWeight (orderedWeights N S) a b =
      (S.sort (· ≤ ·))[b - 1]'(by
        rw [Finset.length_sort]; rw [orderedWeights_length hS.nonempty] at hb; omega) -
      (S.sort (· ≤ ·))[a]'(by
        rw [Finset.length_sort]; rw [orderedWeights_length hS.nonempty] at hb; omega) := by
  have hb' : b ≤ S.card := by rw [orderedWeights_length hS.nonempty] at hb; omega
  obtain ⟨n, rfl⟩ : ∃ n, b = a + 1 + n := ⟨b - (a + 1), by omega⟩
  induction n with
  | zero =>
    simp only [Nat.add_zero, interveningWeight, Nat.add_sub_cancel]
    rw [show Finset.Ioo a (a + 1) = ∅ by ext c; simp; omega,
      Finset.sum_empty, Nat.mul_zero, Nat.sub_self]
  | succ n ih =>
    have ih' := ih (by omega) (by omega) (by omega)
    have hlen_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
    have hIoo :
        Finset.Ioo a (a + 1 + (n + 1)) = insert (a + 1 + n) (Finset.Ioo a (a + 1 + n)) := by
      ext c; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
    have hm_lt : a + 1 + n < (orderedWeights N S).length := by omega
    have hm_gap : a + n < (gapHalfLengths S).length := by rw [gapHalfLengths_length]; omega
    have hw_m : (orderedWeights N S)[a + 1 + n]'hm_lt = (gapHalfLengths S)[a + n]'hm_gap :=
      (getElem_eq_of_eq hm_lt _ (by omega : a + 1 + n = (a + n) + 1)).trans
        (orderedWeights_getElem_succ hS.nonempty hm_gap)
    have h2m : 2 * (orderedWeights N S)[a + 1 + n]'hm_lt =
        (S.sort (· ≤ ·))[a + 1 + n]'(by rw [hlen_s]; omega) -
        (S.sort (· ≤ ·))[a + n]'(by rw [hlen_s]; omega) := by
      rw [hw_m, gapHalfLengths_getElem hm_gap]
      have hmi := (Finset.mem_sort (· ≤ ·)).mp
        (List.getElem_mem (by rw [hlen_s]; omega : a + n < _))
      have hmm := (Finset.mem_sort (· ≤ ·)).mp
        (List.getElem_mem (by rw [hlen_s]; omega : a + 1 + n < _))
      have := hS.2.2 _ hmi _ hmm
      rw [getElem_eq_of_eq (l := S.sort (· ≤ ·)) (by rw [hlen_s]; omega) (by rw [hlen_s]; omega)
        (by omega : (a + n) + 1 = a + 1 + n)]; omega
    have := sort_getElem_le (S := S) (by rw [hlen_s]; omega) (by rw [hlen_s]; omega : a + n < _)
      (by omega : a ≤ a + n)
    have := sort_getElem_le (S := S) (by rw [hlen_s]; omega : a + n < _) (by rw [hlen_s]; omega)
      (by omega : a + n ≤ a + 1 + n)
    have hstep : interveningWeight (orderedWeights N S) a (a + 1 + (n + 1)) =
        interveningWeight (orderedWeights N S) a (a + 1 + n) +
          (orderedWeights N S)[a + 1 + n]'hm_lt := by
      rw [interveningWeight_def, hIoo, Finset.sum_insert (by simp), dite_eq_left hm_lt,
        ← interveningWeight_def]; omega
    rw [hstep, Nat.mul_add, ih', h2m,
      getElem_eq_of_eq (l := S.sort (· ≤ ·)) (by rw [hlen_s]; omega) (by rw [hlen_s]; omega)
        (by omega : a + 1 + (n + 1) - 1 = a + 1 + n),
      getElem_eq_of_eq (l := S.sort (· ≤ ·)) (by rw [hlen_s]; omega) (by rw [hlen_s]; omega)
        (by omega : a + 1 + n - 1 = a + n)]
    omega

/-- Left-anchored span identity: `s_i = L + 2 * ∑_{r=1}^i h_r`. -/
theorem sort_getElem_eq_leftWeight_add_two_mul {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S)
    {i : ℕ} (hi : i < (S.sort (· ≤ ·)).length) :
    (S.sort (· ≤ ·))[i]'hi =
      leftWeight S + 2 * interveningWeight (orderedWeights N S) 0 (i + 1) := by
  have hlen_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hspan := two_mul_interveningWeight_eq hS (Nat.zero_lt_succ i)
    (by rw [orderedWeights_length hS.nonempty]; rw [hlen_s] at hi; omega)
  rw [getElem_eq_of_eq (l := S.sort (· ≤ ·)) (by rw [hlen_s]; omega) hi
    (by omega : i + 1 - 1 = i)] at hspan
  rw [hspan, leftWeight_of_nonempty hS.nonempty, Finset.min'_eq_sorted_zero]
  have := sort_getElem_le (S := S) (by rw [hlen_s]; exact Finset.card_pos.mpr hS.nonempty)
    hi (Nat.zero_le i)
  omega

/-- Total boundary-and-internal weight identity: `L + R + 2 * ∑ h_i = N`. -/
theorem leftWeight_add_rightWeight_add_two_mul_intervening {N : ℕ} {S : Finset ℕ}
    (hS : IsEvenGapSeq N S) :
    leftWeight S + rightWeight N S + 2 * interveningWeight (orderedWeights N S) 0 S.card = N := by
  have hc := Finset.card_pos.mpr hS.nonempty
  have hlen_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hspan := two_mul_interveningWeight_eq hS hc
    (by rw [orderedWeights_length hS.nonempty]; omega)
  have := sort_getElem_le (S := S) (by rw [hlen_s]; exact hc)
    (by rw [hlen_s]; omega : S.card - 1 < _) (Nat.zero_le _)
  have hmax_le := hS.le_bound (Finset.max'_mem S hS.nonempty)
  have hmax_eq : S.max' hS.nonempty = (S.sort (· ≤ ·))[S.card - 1]'(by rw [hlen_s]; omega) :=
    (Finset.max'_eq_sorted_last (h := hS.nonempty)).trans (getElem_eq_of_eq _ _ (by simp [hlen_s]))
  rw [hspan, leftWeight_of_nonempty hS.nonempty, rightWeight_of_nonempty hS.nonempty,
    Finset.min'_eq_sorted_zero, hmax_eq]; rw [hmax_eq] at hmax_le; omega

/-- Right-anchored span identity:
`2 * interveningWeight (orderedWeights N S) a S.card = S.max' - S.sort[a]`. -/
theorem two_mul_interveningWeight_last_eq {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S)
    {a : ℕ} (ha : a < S.card) :
    2 * interveningWeight (orderedWeights N S) a S.card =
      S.max' hS.nonempty - (S.sort (· ≤ ·))[a]'(by rw [Finset.length_sort]; exact ha) := by
  have hlen_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hspan := two_mul_interveningWeight_eq hS ha
    (by rw [orderedWeights_length hS.nonempty]; omega)
  have hmax_eq : S.max' hS.nonempty = (S.sort (· ≤ ·))[S.card - 1]'(by rw [hlen_s]; omega) :=
    (Finset.max'_eq_sorted_last (h := hS.nonempty)).trans (getElem_eq_of_eq _ _ (by simp [hlen_s]))
  rw [hspan, hmax_eq]

/-! ### Sector filling, length bounds, order reversal, and hull restriction -/

/-- Weak quadratic sector-filling condition: `(p - 1) * (t - 1) ≤ 2 * M`. -/
def IsSectorFilled (N : ℕ) (S : Finset ℕ) : Prop :=
  IsEvenGapSeq N S ∧ ∀ a b : Fin (orderedWeights N S).length, a < b →
    0 < (orderedWeights N S)[a] → 0 < (orderedWeights N S)[b] →
    ((orderedWeights N S)[a] - 1) * ((orderedWeights N S)[b] - 1) ≤
      2 * interveningWeight (orderedWeights N S) a b

/-- Unfolding lemma for `IsSectorFilled`. -/
theorem isSectorFilled_def {N : ℕ} {S : Finset ℕ} :
    IsSectorFilled N S ↔ IsEvenGapSeq N S ∧ ∀ a b : Fin (orderedWeights N S).length, a < b →
      0 < (orderedWeights N S)[a] → 0 < (orderedWeights N S)[b] →
      ((orderedWeights N S)[a] - 1) * ((orderedWeights N S)[b] - 1) ≤
        2 * interveningWeight (orderedWeights N S) a b := Iff.rfl

/-- Exact sector-filling condition: `(p - 1) * (t - 1) + gcd p t - 1 ≤ 2 * M`. -/
def IsExactSectorFilled (N : ℕ) (S : Finset ℕ) : Prop :=
  IsEvenGapSeq N S ∧ ∀ a b : Fin (orderedWeights N S).length, a < b →
    0 < (orderedWeights N S)[a] → 0 < (orderedWeights N S)[b] →
    ((orderedWeights N S)[a] - 1) * ((orderedWeights N S)[b] - 1) +
        Nat.gcd (orderedWeights N S)[a] (orderedWeights N S)[b] - 1 ≤
      2 * interveningWeight (orderedWeights N S) a b

/-- Unfolding lemma for `IsExactSectorFilled`. -/
theorem isExactSectorFilled_def {N : ℕ} {S : Finset ℕ} :
    IsExactSectorFilled N S ↔ IsEvenGapSeq N S ∧
      ∀ a b : Fin (orderedWeights N S).length, a < b →
        0 < (orderedWeights N S)[a] → 0 < (orderedWeights N S)[b] →
        ((orderedWeights N S)[a] - 1) * ((orderedWeights N S)[b] - 1) +
            Nat.gcd (orderedWeights N S)[a] (orderedWeights N S)[b] - 1 ≤
          2 * interveningWeight (orderedWeights N S) a b := Iff.rfl

/-- Exact sector filling implies weak quadratic sector filling. -/
theorem IsExactSectorFilled.isSectorFilled {N : ℕ} {S : Finset ℕ}
    (hS : IsExactSectorFilled N S) : IsSectorFilled N S := by
  refine ⟨hS.1, fun a b hab ha hb => ?_⟩
  have hgcd : 1 ≤ Nat.gcd (orderedWeights N S)[a] (orderedWeights N S)[b] :=
    Nat.pos_of_ne_zero (mt Nat.gcd_eq_zero_iff.mp (by omega))
  have := hS.2 a b hab ha hb; omega

/-- A sector-filled sequence is nonempty. -/
theorem IsSectorFilled.nonempty {N : ℕ} {S : Finset ℕ} (hS : IsSectorFilled N S) : S.Nonempty :=
  hS.1.nonempty

/-- The `ε`-relaxed length inequality `(L + R + 2) * h ≤ N + ε`. -/
def HasRelaxedLengthBound (N ε : ℕ) (S : Finset ℕ) : Prop :=
  IsEvenGapSeq N S ∧ ∀ h ∈ gapHalfLengths S, (leftWeight S + rightWeight N S + 2) * h ≤ N + ε

/-- Unfolding lemma for `HasRelaxedLengthBound`. -/
theorem hasRelaxedLengthBound_def {N ε : ℕ} {S : Finset ℕ} :
    HasRelaxedLengthBound N ε S ↔
      IsEvenGapSeq N S ∧ ∀ h ∈ gapHalfLengths S, (leftWeight S + rightWeight N S + 2) * h ≤ N + ε :=
  Iff.rfl

/-- The exact length inequality `(L + R + 2) * h ≤ N`. -/
def HasLengthBound (N : ℕ) (S : Finset ℕ) : Prop := HasRelaxedLengthBound N 0 S

/-- `HasLengthBound` coincides with the `ε = 0` specialization of `HasRelaxedLengthBound`. -/
theorem hasLengthBound_iff_relaxed {N : ℕ} {S : Finset ℕ} :
    HasLengthBound N S ↔ HasRelaxedLengthBound N 0 S := Iff.rfl

private theorem min'_image_sub_left {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (N - ·)).min' (hS.image _) = N - S.max' hS :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.max'_mem S hS)))
    (Finset.le_min' _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_left (Finset.le_max' S x hx) N)

private theorem max'_image_sub_left {N : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (N - ·)).max' (hS.image _) = N - S.min' hS :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_left (Finset.min'_le S x hx) N)
    (Finset.le_max' (S.image (N - ·)) (N - S.min' hS)
      (Finset.mem_image_of_mem _ (Finset.min'_mem S hS)))

private theorem min'_image_sub_right {c : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (· - c)).min' (hS.image _) = S.min' hS - c :=
  le_antisymm (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.min'_mem S hS)))
    (Finset.le_min' _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_right (Finset.min'_le S x hx) c)

private theorem max'_image_sub_right {c : ℕ} {S : Finset ℕ} (hS : S.Nonempty) :
    (S.image (· - c)).max' (hS.image _) = S.max' hS - c :=
  le_antisymm (Finset.max'_le _ _ _ fun _ hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      exact Nat.sub_le_sub_right (Finset.le_max' S x hx) c)
    (Finset.le_max' (S.image (· - c)) (S.max' hS - c)
      (Finset.mem_image_of_mem _ (Finset.max'_mem S hS)))

private theorem card_image_sub_left {N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Iic N) :
    (S.image (N - ·)).card = S.card :=
  Finset.card_image_of_injOn fun x hx y hy hxy => by
    have := Finset.mem_Iic.mp (hsub hx); have := Finset.mem_Iic.mp (hsub hy); omega

private theorem card_image_sub_right {c : ℕ} {S : Finset ℕ} (hc : ∀ x ∈ S, c ≤ x) :
    (S.image (· - c)).card = S.card :=
  Finset.card_image_of_injOn fun x hx y hy hxy => by have := hc x hx; have := hc y hy; omega

/-- Sorting after order reversal `x ↦ N - x` reverses the sorted list. -/
theorem sort_image_sub_left {N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Iic N) :
    ((S.image (N - ·)).sort (· ≤ ·)) = ((S.sort (· ≤ ·)).reverse).map (N - ·) := by
  let l := ((S.sort (· ≤ ·)).reverse).map (N - ·)
  have hl_lt : l.Pairwise (· < ·) := List.pairwise_map.mpr
    ((List.pairwise_reverse.mpr (S.sortedLT_sort).pairwise).imp_of_mem fun ha hb _ => by
      have := Finset.mem_Iic.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp ha)))
      have := Finset.mem_Iic.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp (List.mem_reverse.mp hb)))
      omega)
  have hto : l.toFinset = S.image (N - ·) := by ext z; simp [l, Finset.mem_sort]
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) (hl_lt.imp fun h => ne_of_lt h)).mpr (hl_lt.imp le_of_lt)

/-- Order reversal preserves `IsEvenGapSeq`. -/
theorem isEvenGapSeq_rev {N : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S) :
    IsEvenGapSeq N (S.image (N - ·)) := by
  refine ⟨fun z hz => by
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_Iic.mpr (by omega),
    by rw [card_image_sub_left hS.1]; exact hS.2.1, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have := hS.le_bound hx; have := hS.le_bound hy; have := hS.2.2 x hx y hy; omega

/-- Order reversal reverses `gapHalfLengths`. -/
theorem gapHalfLengths_rev {N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Iic N) :
    gapHalfLengths (S.image (N - ·)) = (gapHalfLengths S).reverse := by
  have hcard := card_image_sub_left hsub
  refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 => ?_
  have hi_rev : S.card - 2 - i < (gapHalfLengths S).length := by
    simp only [gapHalfLengths_length] at hi1 hi2 ⊢; omega
  rw [gapHalfLengths_getElem hi1, List.getElem_reverse (h := hi2),
    getElem_eq_of_eq (by rw [gapHalfLengths_length] at hi_rev ⊢; omega) hi_rev
      (by rw [gapHalfLengths_length]; omega), gapHalfLengths_getElem hi_rev]
  have hsort := sort_image_sub_left hsub
  have hl_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hl_r : ((S.image (N - ·)).sort (· ≤ ·)).length = S.card := by rw [Finset.length_sort, hcard]
  have hi_l : i + 1 < ((S.image (N - ·)).sort (· ≤ ·)).length := by
    rw [List.length_reverse, gapHalfLengths_length] at hi2; omega
  have h0 : ((S.image (N - ·)).sort (· ≤ ·))[i]'(by omega) =
      N - (S.sort (· ≤ ·))[S.card - 1 - i]'(by omega) := by
    rw [getElem_eq_of_list_eq hsort]; simp only [List.getElem_map, List.getElem_reverse, hl_s]
  have h1 : ((S.image (N - ·)).sort (· ≤ ·))[i + 1]'hi_l =
      N - (S.sort (· ≤ ·))[S.card - 2 - i]'(by omega) := by
    rw [getElem_eq_of_list_eq hsort]; simp only [List.getElem_map, List.getElem_reverse, hl_s]
    exact congrArg (N - ·) (getElem_eq_of_eq (by omega) (by omega) (by omega))
  rw [h0, h1]
  have := Finset.mem_Iic.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp
    (List.getElem_mem (by omega : S.card - 1 - i < _))))
  have := Finset.mem_Iic.mp (hsub ((Finset.mem_sort (· ≤ ·)).mp
    (List.getElem_mem (by omega : S.card - 2 - i < _))))
  rw [getElem_eq_of_eq (l := S.sort (· ≤ ·)) (by omega) (by omega)
    (by omega : (S.card - 2 - i) + 1 = S.card - 1 - i)]
  omega

/-- Order reversal reverses `orderedWeights`. -/
theorem orderedWeights_rev {N : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.Iic N) :
    orderedWeights N (S.image (N - ·)) = (orderedWeights N S).reverse := by
  by_cases hS : S.Nonempty
  · have hS' := hS.image (N - ·)
    have hL : leftWeight (S.image (N - ·)) = rightWeight N S := by
      rw [leftWeight_of_nonempty hS', rightWeight_of_nonempty hS, min'_image_sub_left hS]
    have hR : rightWeight N (S.image (N - ·)) = leftWeight S := by
      rw [rightWeight_of_nonempty hS', leftWeight_of_nonempty hS, max'_image_sub_left hS]
      have := Finset.mem_Iic.mp (hsub (Finset.min'_mem S hS)); omega
    rw [orderedWeights_of_nonempty hS', orderedWeights_of_nonempty hS, hL, hR,
      gapHalfLengths_rev hsub]
    simp [List.reverse_cons, List.reverse_append]
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS, orderedWeights]

private theorem interveningWeight_reverse {w : List ℕ} {a b : ℕ} (hab : a < b) (hb : b < w.length) :
    interveningWeight w.reverse a b =
      interveningWeight w (w.length - 1 - b) (w.length - 1 - a) := by
  simp only [interveningWeight_def]
  refine Finset.sum_bij (fun c _ => w.length - 1 - c)
    (fun c hc => Finset.mem_Ioo.mpr (by simp only [Finset.mem_Ioo] at hc; omega))
    (fun c₁ hc₁ c₂ hc₂ h => by simp only [Finset.mem_Ioo] at hc₁ hc₂; omega)
    (fun d hd => ⟨w.length - 1 - d,
      Finset.mem_Ioo.mpr (by simp only [Finset.mem_Ioo] at hd; omega),
      by simp only [Finset.mem_Ioo] at hd; omega⟩) (fun c hc => ?_)
  simp only [Finset.mem_Ioo] at hc
  rw [dite_eq_left (by rw [List.length_reverse]; omega), dite_eq_left (by omega),
    List.getElem_reverse]

/-- Order reversal preserves `IsSectorFilled`. -/
theorem isSectorFilled_rev {N : ℕ} {S : Finset ℕ} (hS : IsSectorFilled N S) :
    IsSectorFilled N (S.image (N - ·)) := by
  refine ⟨isEvenGapSeq_rev hS.1, fun a b hab ha hb => ?_⟩
  have hw_rev := orderedWeights_rev hS.1.1
  have hlen_rev : (orderedWeights N (S.image (N - ·))).length = (orderedWeights N S).length := by
    rw [hw_rev, List.length_reverse]
  let a' : Fin (orderedWeights N S).length := ⟨(orderedWeights N S).length - 1 - b.1, by omega⟩
  let b' : Fin (orderedWeights N S).length := ⟨(orderedWeights N S).length - 1 - a.1, by omega⟩
  have ha_eq : (orderedWeights N (S.image (N - ·)))[a] = (orderedWeights N S)[b'] := by
    rw [Fin.getElem_fin, getElem_eq_of_list_eq hw_rev a.2, List.getElem_reverse, Fin.getElem_fin]
  have hb_eq : (orderedWeights N (S.image (N - ·)))[b] = (orderedWeights N S)[a'] := by
    rw [Fin.getElem_fin, getElem_eq_of_list_eq hw_rev b.2, List.getElem_reverse, Fin.getElem_fin]
  have hinter : interveningWeight (orderedWeights N (S.image (N - ·))) a b =
      interveningWeight (orderedWeights N S) a' b' := by
    rw [congrArg (fun l => interveningWeight l a.1 b.1) hw_rev]
    exact interveningWeight_reverse hab (hlen_rev ▸ b.2)
  have hsec := hS.2 a' b' (by change a'.1 < b'.1; dsimp [a', b']; omega)
    (lt_of_lt_of_eq hb hb_eq) (lt_of_lt_of_eq ha ha_eq)
  rw [ha_eq, hb_eq, hinter, Nat.mul_comm]; exact hsec

/-- Order reversal preserves `HasRelaxedLengthBound`. -/
theorem hasRelaxedLengthBound_rev {N ε : ℕ} {S : Finset ℕ}
    (hS : HasRelaxedLengthBound N ε S) : HasRelaxedLengthBound N ε (S.image (N - ·)) := by
  refine ⟨isEvenGapSeq_rev hS.1, fun h hh => ?_⟩
  rw [gapHalfLengths_rev hS.1.1, List.mem_reverse] at hh
  have hS_ne := hS.1.nonempty; have hS' := hS_ne.image (N - ·)
  have hsum : leftWeight (S.image (N - ·)) + rightWeight N (S.image (N - ·)) =
      leftWeight S + rightWeight N S := by
    rw [leftWeight_of_nonempty hS', rightWeight_of_nonempty hS', leftWeight_of_nonempty hS_ne,
      rightWeight_of_nonempty hS_ne, min'_image_sub_left hS_ne, max'_image_sub_left hS_ne]
    have := hS.1.le_bound (Finset.min'_mem S hS_ne); omega
  rw [hsum]; exact hS.2 h hh

/-- Order reversal preserves `HasLengthBound`. -/
theorem hasLengthBound_rev {N : ℕ} {S : Finset ℕ} (hS : HasLengthBound N S) :
    HasLengthBound N (S.image (N - ·)) := hasRelaxedLengthBound_rev hS

/-- Order reversal preserves separation. -/
theorem sep_rev {N δ : ℕ} {S T : Finset ℕ} (hS : S ⊆ Finset.Iic N) (hT : T ⊆ Finset.Iic N)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) :
    ∀ s ∈ S.image (N - ·), ∀ t ∈ T.image (N - ·), δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  intro s' hs' t' ht'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
  have := Finset.mem_Iic.mp (hS hs); have := Finset.mem_Iic.mp (hT ht)
  have := hsep s hs t ht; omega

/-- Shifting left by `c` preserves sorted order when all elements are at least `c`. -/
theorem sort_image_sub_right {c : ℕ} {S : Finset ℕ} (hc : ∀ x ∈ S, c ≤ x) :
    ((S.image (· - c)).sort (· ≤ ·)) = (S.sort (· ≤ ·)).map (· - c) := by
  let l := (S.sort (· ≤ ·)).map (· - c)
  have hl_lt : l.Pairwise (· < ·) := List.pairwise_map.mpr
    ((S.sortedLT_sort).pairwise.imp_of_mem fun ha _ _ => by
      have := hc _ ((Finset.mem_sort (· ≤ ·)).mp ha); omega)
  have hto : l.toFinset = S.image (· - c) := by ext z; simp [l, Finset.mem_sort]
  rw [← hto]
  exact (List.toFinset_sort (· ≤ ·) (hl_lt.imp fun h => ne_of_lt h)).mpr (hl_lt.imp le_of_lt)

/-- Hull restriction preserves `IsEvenGapSeq`. -/
theorem isEvenGapSeq_sub {N c d : ℕ} {S : Finset ℕ} (hS : IsEvenGapSeq N S)
    (hc : c ≤ S.min' hS.nonempty) (hd : S.max' hS.nonempty + d ≤ N) :
    IsEvenGapSeq (N - c - d) (S.image (· - c)) := by
  have hc_all : ∀ x ∈ S, c ≤ x := fun x hx => le_trans hc (Finset.min'_le S x hx)
  refine ⟨fun z hz => by
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      have := Finset.le_max' S x hx; exact Finset.mem_Iic.mpr (by omega),
    by rw [card_image_sub_right hc_all]; exact hS.2.1, fun a ha b hb => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
  have := hc_all x hx; have := hc_all y hy; have := hS.2.2 x hx y hy; omega

/-- Shifting left by `c` preserves `gapHalfLengths`. -/
theorem gapHalfLengths_sub {c : ℕ} {S : Finset ℕ} (hc : ∀ x ∈ S, c ≤ x) :
    gapHalfLengths (S.image (· - c)) = gapHalfLengths S := by
  have hcard := card_image_sub_right hc
  refine List.ext_getElem (by simp [hcard]) fun i hi1 hi2 => ?_
  rw [gapHalfLengths_getElem hi1, gapHalfLengths_getElem hi2]
  have hsort := sort_image_sub_right hc
  have hl_s : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort (· ≤ ·)
  have hl_sub : ((S.image (· - c)).sort (· ≤ ·)).length = S.card := by
    rw [Finset.length_sort, hcard]
  have hi_s : i + 1 < (S.sort (· ≤ ·)).length := by
    rw [hl_s]; rw [gapHalfLengths_length] at hi2; omega
  have h0 :
      ((S.image (· - c)).sort (· ≤ ·))[i]'(by omega) = (S.sort (· ≤ ·))[i]'(by omega) - c := by
    rw [getElem_eq_of_list_eq hsort]; simp [List.getElem_map]
  have h1 :
      ((S.image (· - c)).sort (· ≤ ·))[i + 1]'(by omega) =
        (S.sort (· ≤ ·))[i + 1]'(by omega) - c := by
    rw [getElem_eq_of_list_eq hsort]; simp [List.getElem_map]
  have := hc _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (by omega : i < _)))
  have := hc _ ((Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi_s))
  have := sort_getElem_le (S := S) (by omega) hi_s (Nat.le_succ i); rw [h0, h1]; omega

/-- Hull restriction preserves `IsSectorFilled`. -/
theorem isSectorFilled_sub {N c d : ℕ} {S : Finset ℕ} (hS : IsSectorFilled N S)
    (hc : c ≤ S.min' hS.nonempty) (hd : S.max' hS.nonempty + d ≤ N) :
    IsSectorFilled (N - c - d) (S.image (· - c)) := by
  have hsub := isEvenGapSeq_sub hS.1 hc hd
  have hc_all : ∀ x ∈ S, c ≤ x := fun x hx => le_trans hc (Finset.min'_le S x hx)
  have hcard := card_image_sub_right hc_all; have hgap := gapHalfLengths_sub hc_all
  have hw_len1 : (orderedWeights (N - c - d) (S.image (· - c))).length = S.card + 1 := by
    rw [orderedWeights_length hsub.nonempty, hcard]
  have hw_len2 : (orderedWeights N S).length = S.card + 1 := orderedWeights_length hS.nonempty
  have hlen :
      (orderedWeights (N - c - d) (S.image (· - c))).length = (orderedWeights N S).length :=
    hw_len1.trans hw_len2.symm
  have hw_le : ∀ i (hi : i < (orderedWeights (N - c - d) (S.image (· - c))).length),
      (orderedWeights (N - c - d) (S.image (· - c)))[i]'hi ≤
        (orderedWeights N S)[i]'(hlen ▸ hi) := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | _
    · rw [orderedWeights_getElem_zero hsub.nonempty, orderedWeights_getElem_zero hS.nonempty,
        leftWeight_of_nonempty hsub.nonempty, leftWeight_of_nonempty hS.nonempty,
        min'_image_sub_right hS.nonempty]
      exact Nat.sub_le _ _
    · have hi_le : i ≤ S.card := by omega
      rcases lt_or_eq_of_le hi_le with _ | rfl
      · have hg : i - 1 < (gapHalfLengths S).length := by rw [gapHalfLengths_length]; omega
        have hg' : i - 1 < (gapHalfLengths (S.image (· - c))).length := hgap ▸ hg
        rw [getElem_eq_of_eq hi (by omega) (by omega : i = (i - 1) + 1),
          orderedWeights_getElem_succ hsub.nonempty hg',
          getElem_eq_of_eq (hlen ▸ hi) (by omega) (by omega : i = (i - 1) + 1),
          orderedWeights_getElem_succ hS.nonempty hg, getElem_eq_of_list_eq hgap hg']
      · rw [getElem_eq_of_eq hi (by rw [orderedWeights_length hsub.nonempty, hcard]; omega)
            hcard.symm,
          orderedWeights_getElem_last hsub.nonempty, orderedWeights_getElem_last hS.nonempty,
          rightWeight_of_nonempty hsub.nonempty, rightWeight_of_nonempty hS.nonempty,
          max'_image_sub_right hS.nonempty]
        have := le_trans hc (Finset.min'_le_max' S hS.nonempty); omega
  have hinter : ∀ a b, b < (orderedWeights (N - c - d) (S.image (· - c))).length →
      interveningWeight (orderedWeights (N - c - d) (S.image (· - c))) a b =
        interveningWeight (orderedWeights N S) a b := fun a b hb => by
    refine Finset.sum_congr rfl fun e he => ?_; simp only [Finset.mem_Ioo] at he
    have he1 : e < (orderedWeights (N - c - d) (S.image (· - c))).length := by omega
    have he2 : e < (orderedWeights N S).length := by omega
    rw [dite_eq_left he1, dite_eq_left he2]
    have hg : e - 1 < (gapHalfLengths S).length := by rw [gapHalfLengths_length]; omega
    have hg' : e - 1 < (gapHalfLengths (S.image (· - c))).length := hgap ▸ hg
    rw [getElem_eq_of_eq he1 (by omega) (by omega : e = (e - 1) + 1),
      orderedWeights_getElem_succ hsub.nonempty hg',
      getElem_eq_of_eq he2 (by omega) (by omega : e = (e - 1) + 1),
      orderedWeights_getElem_succ hS.nonempty hg, getElem_eq_of_list_eq hgap hg']
  refine ⟨hsub, fun a b hab ha hb => ?_⟩
  have ha_le := hw_le a.1 a.2; have hb_le := hw_le b.1 b.2; rw [hinter a.1 b.1 b.2]
  exact le_trans (Nat.mul_le_mul (Nat.sub_le_sub_right ha_le 1) (Nat.sub_le_sub_right hb_le 1))
    (hS.2 ⟨a.1, hlen ▸ a.2⟩ ⟨b.1, hlen ▸ b.2⟩ hab
      (lt_of_lt_of_le ha ha_le) (lt_of_lt_of_le hb hb_le))

/-- Hull restriction preserves `HasRelaxedLengthBound`. -/
theorem hasRelaxedLengthBound_sub {N ε c d : ℕ} {S : Finset ℕ}
    (hS : HasRelaxedLengthBound N ε S) (hc : c ≤ S.min' hS.1.nonempty)
    (hd : S.max' hS.1.nonempty + d ≤ N) :
    HasRelaxedLengthBound (N - c - d) ε (S.image (· - c)) := by
  have hsub := isEvenGapSeq_sub hS.1 hc hd
  have hc_all : ∀ x ∈ S, c ≤ x := fun x hx => le_trans hc (Finset.min'_le S x hx)
  refine ⟨hsub, fun h hh => ?_⟩; rw [gapHalfLengths_sub hc_all] at hh
  have hh_ge := hS.1.one_le_gapHalfLengths hh; have hbound := hS.2 h hh
  simp only [leftWeight_of_nonempty hS.1.nonempty, rightWeight_of_nonempty hS.1.nonempty] at hbound
  rw [leftWeight_of_nonempty hsub.nonempty, rightWeight_of_nonempty hsub.nonempty,
    min'_image_sub_right hS.1.nonempty, max'_image_sub_right hS.1.nonempty]
  have := le_trans hc (Finset.min'_le_max' S hS.1.nonempty)
  have h_eq : (S.min' hS.1.nonempty - c + (N - c - d - (S.max' hS.1.nonempty - c)) + 2) * h +
      (c + d) * h = (S.min' hS.1.nonempty + (N - S.max' hS.1.nonempty) + 2) * h := by
    have heq : S.min' hS.1.nonempty - c + (N - c - d - (S.max' hS.1.nonempty - c)) + 2 + (c + d) =
        S.min' hS.1.nonempty + (N - S.max' hS.1.nonempty) + 2 := by omega
    calc _ = (S.min' hS.1.nonempty - c +
          (N - c - d - (S.max' hS.1.nonempty - c)) + 2 + (c + d)) * h := by ring
      _ = _ := by rw [heq]
  have hcd_le : c + d ≤ (c + d) * h := Nat.le_mul_of_pos_right (c + d) hh_ge; omega

/-- Hull restriction preserves `HasLengthBound`. -/
theorem hasLengthBound_sub {N c d : ℕ} {S : Finset ℕ} (hS : HasLengthBound N S)
    (hc : c ≤ S.min' hS.1.nonempty) (hd : S.max' hS.1.nonempty + d ≤ N) :
    HasLengthBound (N - c - d) (S.image (· - c)) := hasRelaxedLengthBound_sub hS hc hd

/-- Shifting left preserves separation. -/
theorem sep_sub {c δ : ℕ} {S T : Finset ℕ} (hcS : ∀ x ∈ S, c ≤ x) (hcT : ∀ y ∈ T, c ≤ y)
    (hsep : ∀ s ∈ S, ∀ t ∈ T, δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ))) :
    ∀ s ∈ S.image (· - c), ∀ t ∈ T.image (· - c), δ ≤ Int.natAbs ((s : ℤ) - (t : ℤ)) := by
  intro s' hs' t' ht'
  obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hs'; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ht'
  have := hcS s hs; have := hcT t ht; have := hsep s hs t ht; omega

end Papers.arxiv_2610_03763
