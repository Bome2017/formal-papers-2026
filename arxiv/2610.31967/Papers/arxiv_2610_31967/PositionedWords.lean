module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2610_31967.Patterns
import Mathlib.Data.List.Infix

/-!
# Positioned Subwords and `{p, q}`-Swaps

This module formalizes positioned subwords (`IsSliceAt`), interval overlap/containment relations
(`SliceOverlap`, `SliceIntersect`, `SliceInside`), slice intersection/gap words (`spanInter`,
`spanBetween`), and the `{p, q}`-swap relation (`IsPqSwap`) from Section 2 of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.IsSliceAt`: 0-based half-open slice occurrence `IsSliceAt Ω w b e`.
- `Papers.arxiv_2610_31967.SliceOverlap`, `Papers.arxiv_2610_31967.SliceIntersect`,
`Papers.arxiv_2610_31967.SliceInside`: overlap, intersection, and containment relations on
  half-open
  intervals `[b, e)`.
- `Papers.arxiv_2610_31967.spanInter`, `Papers.arxiv_2610_31967.spanBetween`: intersection and
  gap subwords.
- `Papers.arxiv_2610_31967.IsPqSwap`: `{p, q}`-swap equivalence on finite words, including
  symmetry,
  pair-symmetry, transitivity, and reversal duality.

## Source correspondence

- Section 2.1 (`sec-basicDefs`), Section 2.2 (`subsec-fullAlgo`): `IsSliceAt`, `SliceOverlap`,
  `SliceIntersect`, `SliceInside`, `spanInter`, `spanBetween`, `IsPqSwap`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section PositionedWords

variable {A : Type*}

private lemma isPrefix_of_isPrefix_append_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at this
  exact ha.trans this.symm

private lemma isSuffix_of_isSuffix_append_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_isPrefix_append_of_le ha hb (by simpa using hlen)

private lemma eq_of_isSuffix_same_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

private lemma eq_of_isPrefix_same_len {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hlen]

/-- `IsSliceAt Ω w b e` holds when `w` occupies the 0-based half-open slice `[b, e)` of `Ω`. -/
def IsSliceAt (Ω w : List A) (b e : ℕ) : Prop :=
  b ≤ e ∧ e ≤ Ω.length ∧ wordSlice Ω b e = w

lemma isSliceAt_def (Ω w : List A) (b e : ℕ) :
    IsSliceAt Ω w b e = (b ≤ e ∧ e ≤ Ω.length ∧ wordSlice Ω b e = w) := rfl

@[simp, grind =] lemma isSliceAt_iff {Ω w : List A} {b e : ℕ} :
    IsSliceAt Ω w b e ↔ b ≤ e ∧ e ≤ Ω.length ∧ wordSlice Ω b e = w := Iff.rfl

lemma IsSliceAt.length_eq {Ω w : List A} {b e : ℕ} (h : IsSliceAt Ω w b e) :
    w.length = e - b := by
  rw [← h.2.2, length_wordSlice_of_le Ω h.2.1]

lemma IsSliceAt.end_eq {Ω w : List A} {b e : ℕ} (h : IsSliceAt Ω w b e) :
    e = b + w.length := by
  have := h.length_eq
  have := h.1
  omega

lemma IsSliceAt.eq_of_eq_pos {Ω w₁ w₂ : List A} {b e : ℕ}
    (h₁ : IsSliceAt Ω w₁ b e) (h₂ : IsSliceAt Ω w₂ b e) : w₁ = w₂ :=
  h₁.2.2.symm.trans h₂.2.2

lemma isSliceAt_of_eq_append {Ω a w c : List A} (h : Ω = a ++ w ++ c) :
    IsSliceAt Ω w a.length (a.length + w.length) := by
  refine ⟨Nat.le_add_right _ _, ?_, ?_⟩
  · rw [h]
    simp only [List.length_append]
    omega
  · rw [h, List.append_assoc]
    simpa using wordSlice_append_left a (w ++ c) 0 w.length

lemma isSliceAt_iff_exists_split {Ω w : List A} {b e : ℕ} :
    IsSliceAt Ω w b e ↔
      ∃ a c : List A, Ω = a ++ w ++ c ∧ a.length = b ∧ e = b + w.length := by
  constructor
  · rintro ⟨hbe, he, hslice⟩
    refine ⟨Ω.take b, Ω.drop e, ?_, ?_, ?_⟩
    · rw [← hslice]
      exact (take_append_wordSlice_append_drop Ω hbe).symm
    · rw [List.length_take]
      exact Nat.min_eq_left (hbe.trans he)
    · rw [← hslice, length_wordSlice_of_le Ω he]
      omega
  · rintro ⟨a, c, hΩ, rfl, rfl⟩
    exact isSliceAt_of_eq_append hΩ

lemma IsSliceAt.of_append_left {Ω₁ : List A} (Ω₂ : List A) {w : List A} {b e : ℕ}
    (h : IsSliceAt Ω₁ w b e) : IsSliceAt (Ω₁ ++ Ω₂) w b e := by
  refine ⟨h.1, by simp only [List.length_append]; have := h.2.1; omega, ?_⟩
  rw [wordSlice_append_right _ _ h.2.1, h.2.2]

lemma IsSliceAt.of_append_right (Ω₁ : List A) {Ω₂ w : List A} {b e : ℕ}
    (h : IsSliceAt Ω₂ w b e) : IsSliceAt (Ω₁ ++ Ω₂) w (Ω₁.length + b) (Ω₁.length + e) := by
  refine ⟨by have := h.1; omega, by simp [h.2.1], ?_⟩
  rw [wordSlice_append_left, h.2.2]

lemma isSliceAt_zero_iff {Ω w : List A} :
    IsSliceAt Ω w 0 w.length ↔ w <+: Ω := by
  constructor
  · intro h
    have htk := h.2.2
    rw [wordSlice_zero_left] at htk
    have hwlen : (Ω.take w.length).length = w.length := by rw [htk]
    refine ⟨Ω.drop w.length, ?_⟩
    conv_lhs => rw [← htk]
    rw [hwlen]
    exact List.take_append_drop _ _
  · intro hw
    rcases hw with ⟨c, rfl⟩
    simp

lemma isSliceAt_end_iff {Ω w : List A} :
    IsSliceAt Ω w (Ω.length - w.length) Ω.length ↔ w <:+ Ω := by
  constructor
  · intro h
    refine ⟨Ω.take (Ω.length - w.length), ?_⟩
    have ht := take_append_wordSlice_append_drop Ω h.1
    rw [h.2.2, List.drop_length, List.append_nil] at ht
    exact ht
  · rintro ⟨a, rfl⟩
    have h0 := isSliceAt_of_eq_append (Ω := a ++ w) (a := a) (w := w) (c := []) (by simp)
    simpa [Nat.add_comm] using h0

lemma IsSliceAt.reverse {Ω w : List A} {b e : ℕ} (h : IsSliceAt Ω w b e) :
    IsSliceAt Ω.reverse w.reverse (Ω.length - e) (Ω.length - b) := by
  refine ⟨by have := h.1; omega, by simp, ?_⟩
  rw [← h.2.2]
  exact (wordSlice_reverse Ω h.1 h.2.1).symm

lemma isSliceAt_reverse_iff {Ω w : List A} {b e : ℕ} (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsSliceAt Ω.reverse w.reverse (Ω.length - e) (Ω.length - b) ↔ IsSliceAt Ω w b e := by
  constructor
  · intro hr
    have h1 := hr.reverse
    rw [List.reverse_reverse, List.reverse_reverse, List.length_reverse] at h1
    rwa [show Ω.length - (Ω.length - b) = b by omega,
      show Ω.length - (Ω.length - e) = e by omega] at h1
  · exact IsSliceAt.reverse

/-- Half-open slice `[b₁, e₁)` overlaps `[b₂, e₂)` nonemptily on the left (`b₁ ≤ b₂ < e₁ ≤ e₂`). -/
def SliceOverlap (b₁ e₁ b₂ e₂ : ℕ) : Prop := b₁ ≤ b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂

lemma sliceOverlap_def (b₁ e₁ b₂ e₂ : ℕ) :
    SliceOverlap b₁ e₁ b₂ e₂ = (b₁ ≤ b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂) := rfl

@[simp, grind =] lemma sliceOverlap_iff {b₁ e₁ b₂ e₂ : ℕ} :
    SliceOverlap b₁ e₁ b₂ e₂ ↔ b₁ ≤ b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂ := Iff.rfl

lemma SliceOverlap.reverse {L b₁ e₁ b₂ e₂ : ℕ} (h : SliceOverlap b₁ e₁ b₂ e₂) (he₂ : e₂ ≤ L) :
    SliceOverlap (L - e₂) (L - b₂) (L - e₁) (L - b₁) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  exact ⟨by omega, by omega, by omega⟩

/-- Half-open slices `[b₁, e₁)` and `[b₂, e₂)` intersect nonemptily. -/
def SliceIntersect (b₁ e₁ b₂ e₂ : ℕ) : Prop := max b₁ b₂ < min e₁ e₂

lemma sliceIntersect_def (b₁ e₁ b₂ e₂ : ℕ) :
    SliceIntersect b₁ e₁ b₂ e₂ = (max b₁ b₂ < min e₁ e₂) := rfl

@[simp, grind =] lemma sliceIntersect_iff {b₁ e₁ b₂ e₂ : ℕ} :
    SliceIntersect b₁ e₁ b₂ e₂ ↔ max b₁ b₂ < min e₁ e₂ := Iff.rfl

lemma SliceIntersect.symm {b₁ e₁ b₂ e₂ : ℕ} (h : SliceIntersect b₁ e₁ b₂ e₂) :
    SliceIntersect b₂ e₂ b₁ e₁ := by
  simpa [SliceIntersect, max_comm, min_comm] using h

/-- Half-open slice `[b₁, e₁)` is contained inside `[b₂, e₂)`. -/
def SliceInside (b₁ e₁ b₂ e₂ : ℕ) : Prop := b₂ ≤ b₁ ∧ e₁ ≤ e₂

lemma sliceInside_def (b₁ e₁ b₂ e₂ : ℕ) :
    SliceInside b₁ e₁ b₂ e₂ = (b₂ ≤ b₁ ∧ e₁ ≤ e₂) := rfl

@[simp, grind =] lemma sliceInside_iff {b₁ e₁ b₂ e₂ : ℕ} :
    SliceInside b₁ e₁ b₂ e₂ ↔ b₂ ≤ b₁ ∧ e₁ ≤ e₂ := Iff.rfl

/-- Intersection subword of two half-open slices `[b₁, e₁)` and `[b₂, e₂)` inside `Ω`. -/
def spanInter (Ω : List A) (b₁ e₁ b₂ e₂ : ℕ) : List A :=
  wordSlice Ω (max b₁ b₂) (min e₁ e₂)

lemma spanInter_def (Ω : List A) (b₁ e₁ b₂ e₂ : ℕ) :
    spanInter Ω b₁ e₁ b₂ e₂ = wordSlice Ω (max b₁ b₂) (min e₁ e₂) := rfl

lemma spanInter_comm (Ω : List A) (b₁ e₁ b₂ e₂ : ℕ) :
    spanInter Ω b₁ e₁ b₂ e₂ = spanInter Ω b₂ e₂ b₁ e₁ := by
  simp only [spanInter_def, max_comm, min_comm]

lemma length_spanInter {Ω : List A} {b₁ e₁ b₂ e₂ : ℕ} (h₁ : e₁ ≤ Ω.length) :
    (spanInter Ω b₁ e₁ b₂ e₂).length = min e₁ e₂ - max b₁ b₂ := by
  rw [spanInter_def, length_wordSlice_of_le Ω (le_trans (min_le_left _ _) h₁)]

/-- Intersection of the prefix `[0, |P|)` with a suffix `x` inside `P ++ S`. -/
lemma spanInter_prefix_suffix (P S x : List A) (hx : x <:+ P ++ S) :
    spanInter (P ++ S) 0 P.length ((P ++ S).length - x.length) (P ++ S).length =
      x.take (x.length - S.length) := by
  rw [spanInter_def]
  have hmax : max 0 ((P ++ S).length - x.length) = P.length + S.length - x.length := by
    simp [List.length_append]
  have hmin : min P.length (P ++ S).length = P.length := by
    simp [List.length_append]
  rw [hmax, hmin]
  by_cases hle : x.length ≤ S.length
  · have hge : P.length ≤ P.length + S.length - x.length := by omega
    rw [wordSlice_eq_take_drop, show P.length - (P.length + S.length - x.length) = 0 by omega,
      List.take_zero, show x.length - S.length = 0 by omega, List.take_zero]
  · have hlt : S.length < x.length := Nat.lt_of_not_ge hle
    have hx_le : x.length ≤ (P ++ S).length := hx.length_le
    rw [List.length_append] at hx_le
    have hslice_x :
        wordSlice (P ++ S) (P.length + S.length - x.length) (P.length + S.length) = x := by
      have hs := isSliceAt_end_iff.mpr hx
      simpa [List.length_append] using hs.2.2
    have hsplit := wordSlice_append_split (P ++ S)
      (i := P.length + S.length - x.length) (k := P.length) (j := P.length + S.length)
      (by omega) (Nat.le_add_right _ _)
    rw [hslice_x] at hsplit
    have hright : wordSlice (P ++ S) P.length (P.length + S.length) = S := by
      simpa using (isSliceAt_of_eq_append (Ω := P ++ S) (a := P) (w := S) (c := [])
        (by simp)).2.2
    rw [hright] at hsplit
    have hlen_left : (wordSlice (P ++ S) (P.length + S.length - x.length) P.length).length =
        x.length - S.length := by
      rw [length_wordSlice_of_le (P ++ S) (by simp)]
      omega
    have hxpre : wordSlice (P ++ S) (P.length + S.length - x.length) P.length <+: x :=
      ⟨S, hsplit⟩
    rw [List.prefix_iff_eq_take.mp hxpre, hlen_left]

/-- Subword strictly between the end `e₁` of the left slice and the start `b₂` of the right
slice. -/
def spanBetween (Ω : List A) (e₁ b₂ : ℕ) : List A := wordSlice Ω e₁ b₂

lemma spanBetween_def (Ω : List A) (e₁ b₂ : ℕ) : spanBetween Ω e₁ b₂ = wordSlice Ω e₁ b₂ := rfl

/-- `Ω₁` and `Ω₂` are `{p, q}`-swaps of each other when they have the same length and for every
position `i` and tag `b : Bool`, `pickPair p q b` occurs at `i` inside `Ω₁` iff `pickPair p q (!b)`
occurs at `i` inside `Ω₂`. -/
def IsPqSwap (p q Ω₁ Ω₂ : List A) : Prop :=
  Ω₁.length = Ω₂.length ∧ ∀ (i : ℕ) (b : Bool),
    IsSliceAt Ω₁ (pickPair p q b) i (i + (pickPair p q b).length) ↔
      IsSliceAt Ω₂ (pickPair p q (!b)) i (i + (pickPair p q (!b)).length)

lemma isPqSwap_def (p q Ω₁ Ω₂ : List A) :
    IsPqSwap p q Ω₁ Ω₂ =
      (Ω₁.length = Ω₂.length ∧ ∀ (i : ℕ) (b : Bool),
        IsSliceAt Ω₁ (pickPair p q b) i (i + (pickPair p q b).length) ↔
          IsSliceAt Ω₂ (pickPair p q (!b)) i (i + (pickPair p q (!b)).length)) := rfl

lemma isPqSwap_iff {p q Ω₁ Ω₂ : List A} :
    IsPqSwap p q Ω₁ Ω₂ ↔
      Ω₁.length = Ω₂.length ∧ ∀ (i : ℕ) (b : Bool),
        IsSliceAt Ω₁ (pickPair p q b) i (i + (pickPair p q b).length) ↔
          IsSliceAt Ω₂ (pickPair p q (!b)) i (i + (pickPair p q (!b)).length) :=
  Iff.rfl

lemma IsPqSwap.length_eq {p q Ω₁ Ω₂ : List A} (h : IsPqSwap p q Ω₁ Ω₂) :
    Ω₁.length = Ω₂.length := h.1

lemma IsPqSwap.symm {p q Ω₁ Ω₂ : List A} (h : IsPqSwap p q Ω₁ Ω₂) : IsPqSwap p q Ω₂ Ω₁ := by
  refine ⟨h.1.symm, fun i b ↦ ?_⟩
  have h1 := h.2 i (!b)
  have hbb : (!(!b)) = b := by cases b <;> rfl
  rw [hbb] at h1
  exact h1.symm

lemma isPqSwap_symm {p q Ω₁ Ω₂ : List A} : IsPqSwap p q Ω₁ Ω₂ ↔ IsPqSwap p q Ω₂ Ω₁ :=
  ⟨IsPqSwap.symm, IsPqSwap.symm⟩

lemma IsPqSwap.swap_pair {p q Ω₁ Ω₂ : List A} (h : IsPqSwap p q Ω₁ Ω₂) :
    IsPqSwap q p Ω₁ Ω₂ := by
  refine ⟨h.1, fun i b ↦ ?_⟩
  cases b
  · simpa [pickPair_true] using h.2 i true
  · simpa [pickPair_false] using h.2 i false

lemma IsPqSwap.trans {p q Ω₁ Ω₂ Ω₃ : List A}
    (h₁₂ : IsPqSwap p q Ω₁ Ω₂) (h₂₃ : IsPqSwap p q Ω₂ Ω₃) :
    Ω₁.length = Ω₃.length ∧ ∀ (i : ℕ) (b : Bool),
      IsSliceAt Ω₁ (pickPair p q b) i (i + (pickPair p q b).length) ↔
        IsSliceAt Ω₃ (pickPair p q b) i (i + (pickPair p q b).length) := by
  refine ⟨h₁₂.1.trans h₂₃.1, fun i b ↦ ?_⟩
  have h1 := h₁₂.2 i b
  have h2 := h₂₃.2 i (!b)
  have hbb : (!(!b)) = b := by cases b <;> rfl
  rw [hbb] at h2
  exact h1.trans h2

private lemma isPqSwap_reverse_mp {p q Ω₁ Ω₂ : List A} (hpq : p.length = q.length)
    (h : IsPqSwap p q Ω₁ Ω₂) (i : ℕ) (b : Bool)
    (hs : IsSliceAt Ω₁.reverse (pickPair p.reverse q.reverse b) i
      (i + (pickPair p.reverse q.reverse b).length)) :
    IsSliceAt Ω₂.reverse (pickPair p.reverse q.reverse (!b)) i
      (i + (pickPair p.reverse q.reverse (!b)).length) := by
  have hL : (pickPair p.reverse q.reverse b).length = (pickPair p q b).length := by
    rw [pickPair_reverse, List.length_reverse]
  have hL' : (pickPair p q (!b)).length = (pickPair p q b).length := by
    rw [length_pickPair hpq (!b), length_pickPair hpq b]
  have hi_le : i + (pickPair p q b).length ≤ Ω₁.length := by
    simpa [hL] using hs.2.1
  have hrev := hs.reverse
  rw [List.reverse_reverse, pickPair_reverse, List.reverse_reverse, List.length_reverse] at hrev
  let j := Ω₁.length - (i + (pickPair p q b).length)
  have hj_end : Ω₁.length - i = j + (pickPair p q b).length := by omega
  have hj_slice : IsSliceAt Ω₁ (pickPair p q b) j (j + (pickPair p q b).length) := by
    simpa [j, ← hj_end, hL] using hrev
  have hj_swap := ((h.2 j b).mp hj_slice).reverse
  rw [← h.1, ← pickPair_reverse] at hj_swap
  have hsub1 : Ω₁.length - (j + (pickPair p q (!b)).length) = i := by omega
  have hsub2 : Ω₁.length - j = i + (pickPair p.reverse q.reverse (!b)).length := by
    have : (pickPair p.reverse q.reverse (!b)).length = (pickPair p q b).length := by
      rw [pickPair_reverse, List.length_reverse, hL']
    omega
  simpa [hsub1, hsub2] using hj_swap

lemma IsPqSwap.reverse {p q Ω₁ Ω₂ : List A} (hpq : p.length = q.length)
    (h : IsPqSwap p q Ω₁ Ω₂) :
    IsPqSwap p.reverse q.reverse Ω₁.reverse Ω₂.reverse := by
  refine ⟨by simp [h.1], fun i b ↦ ?_⟩
  constructor
  · exact isPqSwap_reverse_mp hpq h i b
  · intro hs
    have hbb : (!(!b)) = b := by cases b <;> rfl
    simpa [hbb] using isPqSwap_reverse_mp hpq h.symm i (!b) hs

lemma isPqSwap_reverse_iff {p q Ω₁ Ω₂ : List A} (hpq : p.length = q.length) :
    IsPqSwap p.reverse q.reverse Ω₁.reverse Ω₂.reverse ↔ IsPqSwap p q Ω₁ Ω₂ :=
  ⟨fun h ↦ by simpa using h.reverse (by simpa using hpq), IsPqSwap.reverse hpq⟩

end PositionedWords

end Papers.arxiv_2610_31967
