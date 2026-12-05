module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Papers.arxiv_2610_31967.PositionedWords
import Mathlib.Data.List.Infix

/-!
# `{p, q}`-Suffix Sequences, Complementary Sequences, and Mutation

This module formalizes `{p, q}`-suffix sequences (`IsSufSeq`), suffix-sequence flips
(`flipSufSeq`),
mutations (`IsFlipChoice`, `IsMutation`), complementary sequences (`compWord`, `compSeq`),
tightness (`IsTightSufSeq`), and the core suffix-sequence theorems of Sections 2.2 and 4 of
Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.flipSufSeq`, `Papers.arxiv_2610_31967.IsSufSeq`: `{p, q}`-suffix
  sequences and flips.
- `Papers.arxiv_2610_31967.IsFlipChoice`, `Papers.arxiv_2610_31967.IsMutation`: flip choices
  and mutations.
- `Papers.arxiv_2610_31967.compWord`, `Papers.arxiv_2610_31967.compSeq`: complementary words
  `xⱼ` and sequence.
- `Papers.arxiv_2610_31967.IsTightSufSeq`: repaired tightness condition forbidding strict
  interior overlaps.
- `Papers.arxiv_2610_31967.IsSufSeq.compWord_isAnyBorder`,
  `Papers.arxiv_2610_31967.IsSufSeq.compWord_isSuffix_prev`,
  `Papers.arxiv_2610_31967.IsSufSeq.compOverlap_isUnifix`: the three parts of `lem-xjyj`.
- `Papers.arxiv_2610_31967.IsSufSeq.about_compWord`: `lem-aboutxj`.
- `Papers.arxiv_2610_31967.IsSufSeq.flip`: `lem-flipSufSeqIsSufSeq`.
- `Papers.arxiv_2610_31967.IsSufSeq.mutation`: `lem-mutation`.

## Source correspondence

- Section 2.2 (`subsec-fullAlgo`): `IsSufSeq`, `IsTightSufSeq`, `flipSufSeq`.
- `lem-xjyj` -> `Papers.arxiv_2610_31967.IsSufSeq.compWord_isAnyBorder`,
  `Papers.arxiv_2610_31967.IsSufSeq.compWord_isSuffix_prev`,
  `Papers.arxiv_2610_31967.IsSufSeq.compOverlap_isUnifix`
- `lem-aboutxj` -> `Papers.arxiv_2610_31967.IsSufSeq.about_compWord`
- `lem-flipSufSeqIsSufSeq` -> `Papers.arxiv_2610_31967.IsSufSeq.flip`
- `lem-mutation` -> `Papers.arxiv_2610_31967.IsSufSeq.mutation`

## Formalization Notes

- **Tightness 1-letter boundary (`IsTightSufSeq`)**: In Section 2.2 (`WS-arxiv-2026-10-22.tex`),
  the strict 1-based closed inequality `\bpos(t) < \bpos(y_j) < \epos(t) < \epos(y_j)` misses
  1-letter overlaps `\bpos(y_j) = \epos(t)`, which would classify the non-tight example
  `Y_2 = (111, 22)` (`p = 111, q = 222`) as tight and obstruct `lem-blockedAfterYZFlip` when
  `|y_{j+1}| = 1`. In 0-based half-open intervals `[b, e)`, tightness instead forbids
  `i < prefFlip.length < i + t.length < w.length` (`bpos(t) < bpos(y_j) ≤ epos(t) < epos(y_j)`).
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section SuffixSequences

variable {A : Type*}

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have := congrArg (List.take a.reverse.length) hb
  rw [List.take_take, Nat.min_eq_left (by simpa using hlen)] at this
  exact ha.trans this.symm

private lemma eq_of_isSuffix_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

private lemma eq_of_isPrefix_len {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length = b.length) : a = b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb, hlen]

private lemma take_flatten_succ {L : List (List A)} {k : ℕ} (hk : k < L.length) :
    (L.take (k + 1)).flatten = (L.take k).flatten ++ L[k] := by
  have h := List.take_add_one (i := k) (l := L)
  rw [List.getElem?_eq_getElem hk] at h
  have hf := congrArg List.flatten h
  rwa [List.flatten_append, Option.toList_some, List.flatten_singleton] at hf

private lemma pickPair_flip_nil_mid {p q a b : List A} (hpq : p.length = q.length) {tag : Bool}
    (h : a ++ b = pickPair p q tag) :
    pflp p q a ++ sflp p q b = pickPair p q (!tag) := by
  have h1 := pickPair_eq_pflp_mflp_sflp hpq (α := a) (β := []) (γ := b) (by simpa using h)
  rw [mflp_nil_mid, List.append_nil] at h1
  exact h1.symm

private lemma take_flp_of_isPrefix {p q u x : List A}
    (hu : u <+: x) (hx : x <+: p ∨ x <+: q) : (flp p q x).take u.length = flp p q u := by
  rcases hx with hxp | hxq
  · rw [flp_def, flp_def, pflp_of_isPrefix_left hxp, pflp_of_isPrefix_left (hu.trans hxp),
      List.take_take, Nat.min_eq_left hu.length_le]
  · rw [flp_def, flp_def, pflp_of_isPrefix_right hxq, pflp_of_isPrefix_right (hu.trans hxq),
      List.take_take, Nat.min_eq_left hu.length_le]

/-- Flips every element of a `{p, q}`-suffix sequence as a suffix of `p` or `q`. -/
noncomputable def flipSufSeq (p q : List A) (Y : List (List A)) : List (List A) :=
  Y.map (sflp p q)

lemma flipSufSeq_def (p q : List A) (Y : List (List A)) :
    flipSufSeq p q Y = Y.map (sflp p q) := rfl

@[simp, grind =] lemma flipSufSeq_nil (p q : List A) : flipSufSeq p q [] = [] := rfl

@[simp, grind =] lemma flipSufSeq_cons (p q y : List A) (ys : List (List A)) :
    flipSufSeq p q (y :: ys) = sflp p q y :: flipSufSeq p q ys := rfl

@[simp, grind =] lemma flipSufSeq_append (p q : List A) (Y₁ Y₂ : List (List A)) :
    flipSufSeq p q (Y₁ ++ Y₂) = flipSufSeq p q Y₁ ++ flipSufSeq p q Y₂ :=
  List.map_append

@[simp, grind =] lemma length_flipSufSeq (p q : List A) (Y : List (List A)) :
    (flipSufSeq p q Y).length = Y.length := by
  simp [flipSufSeq_def]

lemma flipSufSeq_take (p q : List A) (Y : List (List A)) (k : ℕ) :
    (flipSufSeq p q Y).take k = flipSufSeq p q (Y.take k) :=
  (List.map_take).symm

lemma flipSufSeq_symm (p q : List A) (Y : List (List A)) :
    flipSufSeq q p Y = flipSufSeq p q Y := by
  simp only [flipSufSeq_def]
  exact List.map_congr_left fun y _ ↦ sflp_symm p q y

lemma length_flatten_flipSufSeq {p q : List A} (hpq : p.length = q.length) (Y : List (List A)) :
    (flipSufSeq p q Y).flatten.length = Y.flatten.length := by
  induction Y with
  | nil => simp
  | cons y ys ih => simp [length_sflp hpq, ih]

/-- `Y` is a `{p, q}`-suffix sequence: `|p| = |q|`, `Y = (y₀, ..., yₙ)` is nonempty of
nonempty words with `y₀ ∈ {p, q}`, and each `yⱼ` (`j ≥ 1`) satisfies `|yⱼ| < |p|`,
`yⱼ <:+ p ∨ yⱼ <:+ q`, and `{p, q} <:+ sflp y₀ ... sflp y_{j-1} yⱼ`. -/
def IsSufSeq (p q : List A) (Y : List (List A)) : Prop :=
  p.length = q.length ∧
  (∃ y₀ ys, Y = y₀ :: ys ∧ InPair p q y₀) ∧
  (∀ y ∈ Y, y ≠ []) ∧
  ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
    Y[j].length < p.length ∧
    (Y[j] <:+ p ∨ Y[j] <:+ q) ∧
    (p <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j] ∨
     q <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j])

lemma isSufSeq_def (p q : List A) (Y : List (List A)) :
    IsSufSeq p q Y =
      (p.length = q.length ∧
      (∃ y₀ ys, Y = y₀ :: ys ∧ InPair p q y₀) ∧
      (∀ y ∈ Y, y ≠ []) ∧
      ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
        Y[j].length < p.length ∧
        (Y[j] <:+ p ∨ Y[j] <:+ q) ∧
        (p <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j] ∨
         q <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j])) := rfl

lemma isSufSeq_iff {p q : List A} {Y : List (List A)} :
    IsSufSeq p q Y ↔
      p.length = q.length ∧
      (∃ y₀ ys, Y = y₀ :: ys ∧ InPair p q y₀) ∧
      (∀ y ∈ Y, y ≠ []) ∧
      ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
        Y[j].length < p.length ∧
        (Y[j] <:+ p ∨ Y[j] <:+ q) ∧
        (p <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j] ∨
         q <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j]) := Iff.rfl

lemma IsSufSeq.length_eq {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) :
    p.length = q.length := h.1

lemma IsSufSeq.ne_nil {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) : Y ≠ [] := by
  rcases h.2.1 with ⟨y₀, ys, rfl, _⟩
  simp

lemma IsSufSeq.pos_length {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) :
    0 < Y.length := List.length_pos_of_ne_nil h.ne_nil

lemma IsSufSeq.mem_ne_nil {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {y : List A} (hy : y ∈ Y) : y ≠ [] := h.2.2.1 y hy

lemma IsSufSeq.get_ne_nil {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj : j < Y.length) : Y[j] ≠ [] :=
  h.mem_ne_nil (List.getElem_mem hj)

lemma IsSufSeq.head_inPair {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    (h0 : 0 < Y.length := h.pos_length) : InPair p q Y[0] := by
  rcases h.2.1 with ⟨y₀, ys, rfl, hy₀⟩
  exact hy₀

lemma IsSufSeq.p_ne_nil {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) : p ≠ [] := by
  intro hp
  have hlen := (h.head_inPair).length_eq h.1
  have hp0 : p.length = 0 := by simp [hp]
  have h0 : (Y[0]'(h.pos_length)).length = 0 := hlen.trans hp0
  exact h.get_ne_nil h.pos_length (List.eq_nil_of_length_eq_zero h0)

lemma IsSufSeq.get_lt_length {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) : Y[j].length < p.length :=
  (h.2.2.2 j hj hj0).1

lemma IsSufSeq.get_isSuffix {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj : j < Y.length) : Y[j] <:+ p ∨ Y[j] <:+ q := by
  cases j with
  | zero =>
    rcases h.head_inPair hj with hp | hq
    · exact Or.inl (hp ▸ List.suffix_rfl)
    · exact Or.inr (hq ▸ List.suffix_rfl)
  | succ k =>
    exact (h.2.2.2 (k + 1) hj (Nat.le_add_left 1 k)).2.1

lemma IsSufSeq.mem_isSuffix {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {y : List A} (hy : y ∈ Y) : y <:+ p ∨ y <:+ q := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
  exact h.get_isSuffix hj

lemma IsSufSeq.get_suffix_inPair {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    p <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j] ∨
    q <:+ (flipSufSeq p q (Y.take j)).flatten ++ Y[j] :=
  (h.2.2.2 j hj hj0).2.2

lemma IsSufSeq.symm {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) :
    IsSufSeq q p Y := by
  refine ⟨h.1.symm, ?_, h.2.2.1, fun j hj hj0 ↦ ?_⟩
  · rcases h.2.1 with ⟨y₀, ys, rfl, hy₀⟩
    exact ⟨y₀, ys, rfl, inPair_symm.mp hy₀⟩
  · obtain ⟨hlt, hsuf, hpre⟩ := h.2.2.2 j hj hj0
    rw [flipSufSeq_symm]
    exact ⟨h.1 ▸ hlt, hsuf.symm, hpre.symm⟩

lemma isSufSeq_symm {p q : List A} {Y : List (List A)} : IsSufSeq p q Y ↔ IsSufSeq q p Y :=
  ⟨IsSufSeq.symm, IsSufSeq.symm⟩

lemma isSufSeq_singleton {p q y₀ : List A} (hpq : p.length = q.length)
    (hy₀ : InPair p q y₀) (hne : y₀ ≠ []) : IsSufSeq p q [y₀] := by
  refine ⟨hpq, ⟨y₀, [], rfl, hy₀⟩, fun y hy ↦ ?_, fun j hj _ ↦ ?_⟩
  · simp only [List.mem_singleton] at hy
    rwa [hy]
  · simp only [List.length_singleton] at hj
    omega

lemma IsSufSeq.take {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {k : ℕ} (hk : 1 ≤ k) : IsSufSeq p q (Y.take k) := by
  rcases h.2.1 with ⟨y₀, ys, hY, hy₀⟩
  have htake : Y.take k = y₀ :: ys.take (k - 1) := by
    cases k with
    | zero => omega
    | succ m => simp [hY]
  refine ⟨h.1, ⟨y₀, ys.take (k - 1), htake, hy₀⟩,
    fun y hy ↦ h.mem_ne_nil (List.mem_of_mem_take hy), fun j hj hj0 ↦ ?_⟩
  have hjY : j < Y.length := by
    rw [List.length_take] at hj
    omega
  have htake_j : (Y.take k).take j = Y.take j := by
    rw [List.take_take, Nat.min_eq_left (by rw [List.length_take] at hj; omega)]
  rw [List.getElem_take, htake_j]
  exact h.2.2.2 j hjY hj0

lemma IsSufSeq.snoc {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y) {w : List A}
    (hw_ne : w ≠ []) (hw_lt : w.length < p.length) (hw_suf : w <:+ p ∨ w <:+ q)
    (hw_ext : p <:+ (flipSufSeq p q Y).flatten ++ w ∨ q <:+ (flipSufSeq p q Y).flatten ++ w) :
    IsSufSeq p q (Y ++ [w]) := by
  rcases h.2.1 with ⟨y₀, ys, rfl, hy₀⟩
  refine ⟨h.1, ⟨y₀, ys ++ [w], rfl, hy₀⟩, ?_, fun j hj hj0 ↦ ?_⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy' | hy'
    · exact h.mem_ne_nil hy'
    · simp only [List.mem_singleton] at hy'
      rwa [hy']
  · simp only [List.length_append, List.length_singleton] at hj
    by_cases hlt : j < (y₀ :: ys).length
    · have htake : (y₀ :: ys ++ [w]).take j = (y₀ :: ys).take j :=
        List.take_append_of_le_length hlt.le
      rw [List.getElem_append_left hlt, htake]
      exact h.2.2.2 j hlt hj0
    · have hjeq : j = (y₀ :: ys).length := by omega
      subst hjeq
      have htake : (y₀ :: ys ++ [w]).take (y₀ :: ys).length = y₀ :: ys := by simp
      have hget : (y₀ :: ys ++ [w])[(y₀ :: ys).length] = w := by simp
      rw [htake, hget]
      exact ⟨hw_lt, hw_suf, hw_ext⟩

/-- `Ystar` is obtained from `Y` by optionally suffix-flipping each entry. -/
def IsFlipChoice (p q : List A) (Y Ystar : List (List A)) : Prop :=
  Ystar.length = Y.length ∧
    ∀ (i : ℕ) (hi : i < Y.length) (hi' : i < Ystar.length),
      Ystar[i] = Y[i] ∨ Ystar[i] = sflp p q Y[i]

lemma isFlipChoice_def (p q : List A) (Y Ystar : List (List A)) :
    IsFlipChoice p q Y Ystar =
      (Ystar.length = Y.length ∧
        ∀ (i : ℕ) (hi : i < Y.length) (hi' : i < Ystar.length),
          Ystar[i] = Y[i] ∨ Ystar[i] = sflp p q Y[i]) := rfl

lemma isFlipChoice_iff {p q : List A} {Y Ystar : List (List A)} :
    IsFlipChoice p q Y Ystar ↔
      Ystar.length = Y.length ∧
        ∀ (i : ℕ) (hi : i < Y.length) (hi' : i < Ystar.length),
          Ystar[i] = Y[i] ∨ Ystar[i] = sflp p q Y[i] := Iff.rfl

lemma isFlipChoice_refl (p q : List A) (Y : List (List A)) : IsFlipChoice p q Y Y :=
  ⟨rfl, fun _ _ _ ↦ Or.inl rfl⟩

lemma isFlipChoice_flipSufSeq (p q : List A) (Y : List (List A)) :
    IsFlipChoice p q Y (flipSufSeq p q Y) := by
  refine ⟨length_flipSufSeq p q Y, fun i hi hi' ↦ ?_⟩
  right
  simp [flipSufSeq_def]

lemma IsFlipChoice.take {p q : List A} {Y Ystar : List (List A)}
    (h : IsFlipChoice p q Y Ystar) (k : ℕ) : IsFlipChoice p q (Y.take k) (Ystar.take k) := by
  refine ⟨by simp [h.1], fun i hi hi' ↦ ?_⟩
  rw [List.length_take] at hi hi'
  simpa [List.getElem_take] using h.2 i (by omega) (by omega)

lemma IsSufSeq.flipChoice_symm {p q : List A} {Y Ystar : List (List A)}
    (hY : IsSufSeq p q Y) (h : IsFlipChoice p q Y Ystar) :
    IsFlipChoice p q (flipSufSeq p q Y) Ystar := by
  refine ⟨by simp [h.1], fun i hi hi' ↦ ?_⟩
  rw [length_flipSufSeq] at hi
  rcases h.2 i hi hi' with heq | heq
  · right
    simp only [flipSufSeq_def, List.getElem_map]
    rw [sflp_sflp hY.1 (hY.get_isSuffix hi), heq]
  · left
    simp only [flipSufSeq_def, List.getElem_map]
    exact heq

lemma IsSufSeq.flipChoice_of_flip {p q : List A} {Y Ystar : List (List A)}
    (hY : IsSufSeq p q Y) (h : IsFlipChoice p q (flipSufSeq p q Y) Ystar) :
    IsFlipChoice p q Y Ystar := by
  refine ⟨by simpa using h.1, fun i hi hi' ↦ ?_⟩
  have hi_f : i < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
  rcases h.2 i hi_f hi' with heq | heq
  · right
    simpa [flipSufSeq_def] using heq
  · left
    simp only [flipSufSeq_def, List.getElem_map] at heq
    rwa [sflp_sflp hY.1 (hY.get_isSuffix hi)] at heq

/-- `Ystar` is a mutation of `Y` when each entry before the last is optionally suffix-flipped and
the last entry matches `Y`. -/
def IsMutation (p q : List A) (Y Ystar : List (List A)) : Prop :=
  IsFlipChoice p q Y Ystar ∧ Ystar.getLast? = Y.getLast?

lemma isMutation_def (p q : List A) (Y Ystar : List (List A)) :
    IsMutation p q Y Ystar = (IsFlipChoice p q Y Ystar ∧ Ystar.getLast? = Y.getLast?) := rfl

lemma isMutation_iff {p q : List A} {Y Ystar : List (List A)} :
    IsMutation p q Y Ystar ↔ IsFlipChoice p q Y Ystar ∧ Ystar.getLast? = Y.getLast? := Iff.rfl

lemma isMutation_refl (p q : List A) (Y : List (List A)) : IsMutation p q Y Y :=
  ⟨isFlipChoice_refl p q Y, rfl⟩

lemma IsMutation.isFlipChoice {p q : List A} {Y Ystar : List (List A)}
    (h : IsMutation p q Y Ystar) : IsFlipChoice p q Y Ystar := h.1

lemma IsMutation.split_last {p q : List A} {Y Ystar : List (List A)}
    (h : IsMutation p q Y Ystar) (hY : Y ≠ []) :
    Ystar.flatten =
      (Ystar.take (Y.length - 1)).flatten ++
        Y[Y.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hY) Nat.zero_lt_one) := by
  have hne : Ystar ≠ [] :=
    List.ne_nil_of_length_pos (by rw [h.1.1]; exact List.length_pos_of_ne_nil hY)
  have hs_pos : 0 < Ystar.length := List.length_pos_of_ne_nil hne
  have hy_pos : 0 < Y.length := List.length_pos_of_ne_nil hY
  have hlast : Ystar[Ystar.length - 1] = Y[Y.length - 1] := by
    have hq := h.2
    rw [List.getLast?_eq_some_getLast hne, List.getLast?_eq_some_getLast hY] at hq
    simpa [List.getLast_eq_getElem] using Option.some.inj hq
  have hdrop : Ystar.drop (Ystar.length - 1) = [Ystar[Ystar.length - 1]] := by
    rw [List.drop_eq_getElem_cons (Nat.sub_lt hs_pos Nat.zero_lt_one),
      List.drop_of_length_le (by omega)]
  have hsplit := List.take_append_drop (Ystar.length - 1) Ystar
  rw [hdrop, hlast, h.1.1] at hsplit
  have hflat := congrArg List.flatten hsplit.symm
  simpa using hflat

/-- Complementary word `xⱼ` of the `j`-th term of a suffix sequence `Y`: `x₀ = []`, and for `j ≥ 1`,
`xⱼ` is the suffix of `(flipSufSeq p q (Y.take j)).flatten` of length `|p| - |yⱼ|`. -/
noncomputable def compWord (p q : List A) (Y : List (List A)) (j : ℕ) : List A :=
  if j = 0 then []
  else
    let pref := (flipSufSeq p q (Y.take j)).flatten
    pref.drop (pref.length - (p.length - (Y[j]?.getD []).length))

lemma compWord_def (p q : List A) (Y : List (List A)) (j : ℕ) :
    compWord p q Y j =
      if j = 0 then []
      else
        let pref := (flipSufSeq p q (Y.take j)).flatten
        pref.drop (pref.length - (p.length - (Y[j]?.getD []).length)) := rfl

@[simp, grind =] lemma compWord_zero (p q : List A) (Y : List (List A)) :
    compWord p q Y 0 = [] := rfl

lemma compWord_of_pos (p q : List A) (Y : List (List A)) {j : ℕ} (hj0 : 1 ≤ j) :
    compWord p q Y j =
      ((flipSufSeq p q (Y.take j)).flatten).drop
        (((flipSufSeq p q (Y.take j)).flatten).length -
          (p.length - (Y[j]?.getD []).length)) := by
  simp [compWord_def, show j ≠ 0 by omega]

/-- Complementary sequence `(x₀, ..., xₙ)` of `Y`. -/
noncomputable def compSeq (p q : List A) (Y : List (List A)) : List (List A) :=
  (List.range Y.length).map (compWord p q Y)

lemma compSeq_def (p q : List A) (Y : List (List A)) :
    compSeq p q Y = (List.range Y.length).map (compWord p q Y) := rfl

@[simp, grind =] lemma length_compSeq (p q : List A) (Y : List (List A)) :
    (compSeq p q Y).length = Y.length := by
  simp [compSeq_def]

lemma IsSufSeq.length_le_prefFlip {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj0 : 1 ≤ j) : p.length ≤ ((flipSufSeq p q (Y.take j)).flatten).length := by
  rcases h.2.1 with ⟨y₀, ys, rfl, hy₀⟩
  have htake : (y₀ :: ys).take j = y₀ :: ys.take (j - 1) := by
    cases j with
    | zero => omega
    | succ m => rfl
  rw [htake, flipSufSeq_cons, List.flatten_cons, List.length_append, length_sflp h.1,
    hy₀.length_eq h.1]
  omega

lemma IsSufSeq.length_compWord {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj : j < Y.length) : (compWord p q Y j).length = p.length - Y[j].length := by
  cases j with
  | zero =>
    rw [compWord_zero, List.length_nil]
    have := (h.head_inPair hj).length_eq h.1
    omega
  | succ k =>
    rw [compWord_of_pos p q Y (Nat.le_add_left 1 k), List.length_drop,
      List.getElem?_eq_getElem hj, Option.getD_some]
    have hle := h.length_le_prefFlip (Nat.le_add_left 1 k)
    omega

lemma IsSufSeq.compWord_ne_nil {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) : compWord p q Y j ≠ [] := by
  rw [← List.length_pos_iff_ne_nil, h.length_compWord hj]
  have := h.get_lt_length hj0 hj
  omega

lemma IsSufSeq.compWord_isSuffix_prefFlip {p q : List A} {Y : List (List A)}
    (_h : IsSufSeq p q Y) {j : ℕ} (_hj : j < Y.length) :
    compWord p q Y j <:+ (flipSufSeq p q (Y.take j)).flatten := by
  cases j with
  | zero => exact List.nil_suffix
  | succ k =>
    rw [compWord_of_pos p q Y (Nat.le_add_left 1 k)]
    exact List.drop_suffix _ _

lemma IsSufSeq.compWord_append_inPair {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj : j < Y.length) : InPair p q (compWord p q Y j ++ Y[j]) := by
  cases j with
  | zero =>
    simpa using h.head_inPair hj
  | succ k =>
    let pref := (flipSufSeq p q (Y.take (k + 1))).flatten
    have hlen_c : (compWord p q Y (k + 1) ++ Y[k + 1]).length = p.length := by
      rw [List.length_append, h.length_compWord hj]
      have := h.get_lt_length (Nat.le_add_left 1 k) hj
      omega
    have hsuf_c : compWord p q Y (k + 1) ++ Y[k + 1] <:+ pref ++ Y[k + 1] := by
      rcases h.compWord_isSuffix_prefFlip hj with ⟨l, hl⟩
      exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ Y[k + 1]) hl⟩
    rcases h.get_suffix_inPair (Nat.le_add_left 1 k) hj with hp | hq
    · exact Or.inl (eq_of_isSuffix_len hsuf_c hp hlen_c)
    · exact Or.inr (eq_of_isSuffix_len hsuf_c hq (by rw [hlen_c, h.1]))

lemma IsSufSeq.compWord_eq_of_take {p q : List A} {Y : List (List A)} (_h : IsSufSeq p q Y)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ Y.length) :
    compWord p q (Y.take k) j = compWord p q Y j := by
  cases j with
  | zero => simp
  | succ m =>
    rw [compWord_of_pos p q (Y.take k) (Nat.le_add_left 1 m),
      compWord_of_pos p q Y (Nat.le_add_left 1 m)]
    have htake : (Y.take k).take (m + 1) = Y.take (m + 1) := by
      rw [List.take_take, Nat.min_eq_left hjk.le]
    have hjkY : m + 1 < (Y.take k).length := by rw [List.length_take]; omega
    have hjY : m + 1 < Y.length := hjk.trans_le hk
    rw [htake, List.getElem?_eq_getElem hjkY, List.getElem?_eq_getElem hjY,
      Option.getD_some, Option.getD_some, List.getElem_take]

lemma IsSufSeq.compWord_isSuffix_prev_raw {p q : List A} {Y : List (List A)} (h : IsSufSeq p q Y)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    compWord p q Y j <:+ compWord p q Y (j - 1) ++ sflp p q Y[j - 1] := by
  have hj1 : j - 1 < Y.length := by omega
  have htake : Y.take j = Y.take (j - 1) ++ [Y[j - 1]] := by
    have ht := List.take_add_one (i := j - 1) (l := Y)
    rw [show j - 1 + 1 = j by omega, List.getElem?_eq_getElem hj1] at ht
    simpa using ht
  have hpref : (flipSufSeq p q (Y.take j)).flatten =
      (flipSufSeq p q (Y.take (j - 1))).flatten ++ sflp p q Y[j - 1] := by
    rw [htake, flipSufSeq_append, List.flatten_append, flipSufSeq_cons, flipSufSeq_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  have hs1 : compWord p q Y j <:+ (flipSufSeq p q (Y.take j)).flatten :=
    h.compWord_isSuffix_prefFlip hj
  have hs2 :
      compWord p q Y (j - 1) ++ sflp p q Y[j - 1] <:+ (flipSufSeq p q (Y.take j)).flatten := by
    rw [hpref]
    rcases h.compWord_isSuffix_prefFlip hj1 with ⟨l, hl⟩
    exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[j - 1]) hl⟩
  have hlen : (compWord p q Y j).length ≤
      (compWord p q Y (j - 1) ++ sflp p q Y[j - 1]).length := by
    rw [List.length_append, h.length_compWord hj, h.length_compWord hj1, length_sflp h.1]
    have hlt := h.get_lt_length hj0 hj
    have hle : Y[j - 1].length ≤ p.length := by
      rcases h.get_isSuffix hj1 with hp | hq
      · exact hp.length_le
      · exact h.1 ▸ hq.length_le
    omega
  exact isSuffix_of_le hs1 hs2 hlen

/-- `Y` is a tight `{p, q}`-suffix sequence if it is a `{p, q}`-suffix sequence and for every
`j ≥ 1`, no `t ∈ {p, q}` inside `sflp y₀ ... sflp y_{j-1} yⱼ` begins strictly before `yⱼ`,
overlaps `yⱼ`, and ends strictly before the end of `yⱼ`. -/
def IsTightSufSeq (p q : List A) (Y : List (List A)) : Prop :=
  IsSufSeq p q Y ∧
    ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
      let prefFlip := (flipSufSeq p q (Y.take j)).flatten
      let w := prefFlip ++ Y[j]
      ∀ (i : ℕ) (t : List A), InPair p q t →
        IsSliceAt w t i (i + t.length) →
        ¬ (i < prefFlip.length ∧ prefFlip.length < i + t.length ∧ i + t.length < w.length)

lemma isTightSufSeq_def (p q : List A) (Y : List (List A)) :
    IsTightSufSeq p q Y =
      (IsSufSeq p q Y ∧
        ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
          let prefFlip := (flipSufSeq p q (Y.take j)).flatten
          let w := prefFlip ++ Y[j]
          ∀ (i : ℕ) (t : List A), InPair p q t →
            IsSliceAt w t i (i + t.length) →
            ¬ (i < prefFlip.length ∧ prefFlip.length < i + t.length ∧ i + t.length < w.length)) :=
  rfl

lemma isTightSufSeq_iff {p q : List A} {Y : List (List A)} :
    IsTightSufSeq p q Y ↔
      IsSufSeq p q Y ∧
        ∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
          let prefFlip := (flipSufSeq p q (Y.take j)).flatten
          let w := prefFlip ++ Y[j]
          ∀ (i : ℕ) (t : List A), InPair p q t →
            IsSliceAt w t i (i + t.length) →
            ¬ (i < prefFlip.length ∧ prefFlip.length < i + t.length ∧ i + t.length < w.length) :=
  Iff.rfl

lemma IsTightSufSeq.isSufSeq {p q : List A} {Y : List (List A)} (h : IsTightSufSeq p q Y) :
    IsSufSeq p q Y := h.1

lemma IsTightSufSeq.symm {p q : List A} {Y : List (List A)} (h : IsTightSufSeq p q Y) :
    IsTightSufSeq q p Y := by
  refine ⟨h.1.symm, fun j hj hj0 i t ht hslice hover ↦ ?_⟩
  rw [flipSufSeq_symm] at hslice hover
  exact h.2 j hj hj0 i t (inPair_symm.mp ht) hslice hover

lemma isTightSufSeq_symm {p q : List A} {Y : List (List A)} :
    IsTightSufSeq p q Y ↔ IsTightSufSeq q p Y :=
  ⟨IsTightSufSeq.symm, IsTightSufSeq.symm⟩

lemma isTightSufSeq_singleton {p q y₀ : List A} (hpq : p.length = q.length)
    (hy₀ : InPair p q y₀) (hne : y₀ ≠ []) : IsTightSufSeq p q [y₀] := by
  refine ⟨isSufSeq_singleton hpq hy₀ hne, fun j hj _ ↦ ?_⟩
  simp only [List.length_singleton] at hj
  omega

lemma IsTightSufSeq.take {p q : List A} {Y : List (List A)} (h : IsTightSufSeq p q Y)
    {k : ℕ} (hk : 1 ≤ k) : IsTightSufSeq p q (Y.take k) := by
  refine ⟨h.1.take hk, fun j hj hj0 i t ht hslice hover ↦ ?_⟩
  have hjY : j < Y.length := by rw [List.length_take] at hj; omega
  have htake_j : (Y.take k).take j = Y.take j := by
    rw [List.take_take, Nat.min_eq_left (by rw [List.length_take] at hj; omega)]
  rw [htake_j, List.getElem_take] at hslice hover
  exact h.2 j hjY hj0 i t ht hslice hover

lemma IsTightSufSeq.no_overlap_suffix {p q : List A} {Y : List (List A)}
    (h : IsTightSufSeq p q Y) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length)
    {i : ℕ} {t : List A} (ht : InPair p q t)
    (hslice : IsSliceAt ((flipSufSeq p q (Y.take j)).flatten ++ Y[j]) t i (i + t.length))
    (hi : i < ((flipSufSeq p q (Y.take j)).flatten).length)
    (ho : ((flipSufSeq p q (Y.take j)).flatten).length < i + t.length) :
    i + t.length = ((flipSufSeq p q (Y.take j)).flatten).length + Y[j].length := by
  have hnot := h.2 j hj hj0 i t ht hslice
  have hle : i + t.length ≤ ((flipSufSeq p q (Y.take j)).flatten ++ Y[j]).length := hslice.2.1
  rw [List.length_append] at hle hnot
  omega

private lemma compWord_xjyj_base {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) (h1 : 1 < Y.length) :
    IsAnyBorder p q (compWord p q Y 1) ∧
    (compWord p q Y 1 <:+ flp p q (compWord p q Y 0) ++ sflp p q Y[0] ∧
      flp p q (compWord p q Y 1) <:+ compWord p q Y 0 ++ Y[0]) ∧
    IsUnifix p q ((compWord p q Y 1).take ((compWord p q Y 1).length - Y[0].length)) := by
  have hpq : p.length = q.length := hY.1
  have hy0_in : InPair p q Y[0] := hY.head_inPair (by omega)
  have hx1_suf_sy0 : compWord p q Y 1 <:+ sflp p q Y[0] := by
    simpa [compWord_zero] using hY.compWord_isSuffix_prev_raw (j := 1) (le_refl 1) h1
  have hsy0_in : InPair p q (sflp p q Y[0]) := by
    rcases hy0_in with hy | hy
    · rw [hy]; right; simp [hpq]
    · rw [hy]; left; simp [hpq]
  have hx1_suf : compWord p q Y 1 <:+ p ∨ compWord p q Y 1 <:+ q := by
    rcases hsy0_in with hs | hs
    · exact Or.inl (by rwa [hs] at hx1_suf_sy0)
    · exact Or.inr (by rwa [hs] at hx1_suf_sy0)
  have hx1_pre : compWord p q Y 1 <+: p ∨ compWord p q Y 1 <+: q := by
    rcases hY.compWord_append_inPair h1 with hp | hq
    · exact Or.inl ⟨Y[1], hp⟩
    · exact Or.inr ⟨Y[1], hq⟩
  have hx1_b : IsAnyBorder p q (compWord p q Y 1) :=
    isAnyBorder_iff_suffix_and_prefix.mpr ⟨hx1_suf, hx1_pre⟩
  have hx1_two : IsTwoWayBorder p q (compWord p q Y 1) := hc.isTwoWayBorder hx1_b
  have hfx1_suf : flp p q (compWord p q Y 1) <:+ Y[0] := by
    rcases hy0_in with h0 | h0
    · have hs0 : sflp p q Y[0] = q := by rw [h0]; simp [hpq]
      rw [hs0] at hx1_suf_sy0
      exact h0 ▸ hx1_two.flp_isSuffix_pickPair (b := true) hx1_suf_sy0
    · have hs0 : sflp p q Y[0] = p := by rw [h0]; simp [hpq]
      rw [hs0] at hx1_suf_sy0
      exact h0 ▸ hx1_two.flp_isSuffix_pickPair (b := false) hx1_suf_sy0
  have hsub0 : (compWord p q Y 1).length - Y[0].length = 0 := by
    have := hx1_suf_sy0.length_le
    rw [length_sflp hpq] at this
    omega
  refine ⟨hx1_b, ⟨by simpa [compWord_zero] using hx1_suf_sy0,
    by simpa [compWord_zero] using hfx1_suf⟩, ?_⟩
  rw [hsub0, List.take_zero]
  exact isUnifix_nil p q

private lemma compWord_xjyj_aux {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) :
    ∀ j, 1 ≤ j → ∀ hj : j < Y.length,
      IsAnyBorder p q (compWord p q Y j) ∧
      (compWord p q Y j <:+ flp p q (compWord p q Y (j - 1)) ++ sflp p q Y[j - 1] ∧
        flp p q (compWord p q Y j) <:+ compWord p q Y (j - 1) ++ Y[j - 1]) ∧
      IsUnifix p q ((compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length)) := by
  have hpq : p.length = q.length := hY.1
  intro j
  induction j with
  | zero => intro hj0; omega
  | succ k ih =>
    intro _ hj
    cases k with
    | zero => exact compWord_xjyj_base hc hY hj
    | succ m =>
      have hm_pos : 1 ≤ m + 1 := Nat.le_add_left 1 m
      have hm_lt : m + 1 < Y.length := by omega
      have hx_prev_b : IsAnyBorder p q (compWord p q Y (m + 1)) := (ih hm_pos hm_lt).1
      have hx_prev_two : IsTwoWayBorder p q (compWord p q Y (m + 1)) :=
        hc.isTwoWayBorder hx_prev_b
      have hs_prev : compWord p q Y (m + 2) <:+
          compWord p q Y (m + 1) ++ sflp p q Y[m + 1] :=
        hY.compWord_isSuffix_prev_raw (j := m + 2) (Nat.le_add_left 1 (m + 1)) hj
      have hx_pre : compWord p q Y (m + 2) <+: p ∨ compWord p q Y (m + 2) <+: q := by
        rcases hY.compWord_append_inPair hj with hp | hq
        · exact Or.inl ⟨Y[m + 2], hp⟩
        · exact Or.inr ⟨Y[m + 2], hq⟩
      by_cases hle : (compWord p q Y (m + 2)).length ≤ Y[m + 1].length
      · have hx_suf_sy : compWord p q Y (m + 2) <:+ sflp p q Y[m + 1] :=
          isSuffix_of_le hs_prev (List.suffix_append _ _) (by rw [length_sflp hpq]; exact hle)
        obtain ⟨bs, hbs⟩ : ∃ bs : Bool, Y[m + 1] <:+ pickPair p q bs := by
          rcases hY.get_isSuffix hm_lt with hp | hq <;> [exact ⟨false, hp⟩; exact ⟨true, hq⟩]
        have hsy_suf := isSuffix_sflp_of_isSuffix_pickPair hbs
        have hx_suf : compWord p q Y (m + 2) <:+ p ∨ compWord p q Y (m + 2) <:+ q := by
          have hs := hx_suf_sy.trans hsy_suf
          cases bs <;> [exact Or.inr hs; exact Or.inl hs]
        have hx_b := isAnyBorder_iff_suffix_and_prefix.mpr ⟨hx_suf, hx_pre⟩
        have hx_two := hc.isTwoWayBorder hx_b
        have hfx_suf : flp p q (compWord p q Y (m + 2)) <:+ Y[m + 1] := by
          have hs_p : flp p q (compWord p q Y (m + 2)) <:+ pickPair p q bs := by
            have := hx_two.flp_isSuffix_pickPair (hx_suf_sy.trans hsy_suf)
            have hbb : (!(!bs)) = bs := by cases bs <;> rfl
            rwa [hbb] at this
          exact isSuffix_of_le hs_p hbs (by rw [length_flp hpq]; exact hle)
        have hsub0 : (compWord p q Y (m + 2)).length - Y[m + 1].length = 0 := by omega
        refine ⟨hx_b, ⟨hx_suf_sy.trans (List.suffix_append _ _),
          hfx_suf.trans (List.suffix_append _ _)⟩, ?_⟩
        change IsUnifix p q ((compWord p q Y (m + 2)).take
          ((compWord p q Y (m + 2)).length - Y[m + 1].length))
        rw [hsub0, List.take_zero]
        exact isUnifix_nil p q
      · have hgt : Y[m + 1].length < (compWord p q Y (m + 2)).length := Nat.lt_of_not_ge hle
        let u := (compWord p q Y (m + 2)).take ((compWord p q Y (m + 2)).length - Y[m + 1].length)
        have hu_len : u.length = (compWord p q Y (m + 2)).length - Y[m + 1].length := by
          rw [List.length_take]; omega
        have hx_split : compWord p q Y (m + 2) = u ++ sflp p q Y[m + 1] := by
          have hsuf_sy : sflp p q Y[m + 1] <:+ compWord p q Y (m + 2) :=
            isSuffix_of_le (List.suffix_append _ _) hs_prev (by rw [length_sflp hpq]; exact hgt.le)
          rcases hsuf_sy with ⟨l, hl⟩
          have hl_len : l.length = u.length := by
            have := congrArg List.length hl
            rw [List.length_append, length_sflp hpq] at this
            omega
          have hlp : l <+: compWord p q Y (m + 2) := ⟨sflp p q Y[m + 1], hl⟩
          have hl_eq : l = u := eq_of_isPrefix_len hlp (List.take_prefix _ _) hl_len
          rw [hl_eq] at hl
          exact hl.symm
        have hu_suf_x : u <:+ compWord p q Y (m + 1) := by
          rcases hs_prev with ⟨l, hl⟩
          rw [hx_split, ← List.append_assoc] at hl
          exact ⟨l, List.append_cancel_right hl⟩
        have hu_b : IsAnyBorder p q u := by
          refine isAnyBorder_iff_suffix_and_prefix.mpr ⟨?_, ?_⟩
          · rcases (isAnyBorder_iff_suffix_and_prefix.mp hx_prev_b).1 with hp | hq
            · exact Or.inl (hu_suf_x.trans hp)
            · exact Or.inr (hu_suf_x.trans hq)
          · have hu_pre : u <+: compWord p q Y (m + 2) := ⟨sflp p q Y[m + 1], hx_split.symm⟩
            rcases hx_pre with hp | hq
            · exact Or.inl (hu_pre.trans hp)
            · exact Or.inr (hu_pre.trans hq)
        rcases hu_suf_x with ⟨a_u, ha_u⟩
        have hau_len : a_u.length + u.length = (compWord p q Y (m + 1)).length := by
          simpa [List.length_append] using congrArg List.length ha_u
        have hu_unifix : IsUnifix p q u := by
          refine isUnifix_of_border_right hc (hY.get_ne_nil hm_lt) hu_b (x := a_u) ?_ ?_ ?_
          · rw [ha_u]; exact hY.compWord_append_inPair hm_lt
          · rw [ha_u]; exact (isAnyBorder_iff_suffix_and_prefix.mp hx_prev_b).1
          · rwa [← hx_split]
        have hu_suf_fx : u <:+ flp p q (compWord p q Y (m + 1)) := by
          rcases (isAnyBorder_iff_suffix_and_prefix.mp hx_prev_b).1 with hp | hq
          · exact isSuffix_of_le hu_unifix.2.2.2 (hx_prev_two.flp_isSuffix_pickPair (b := false) hp)
              (by rw [length_flp hpq]; omega)
          · exact isSuffix_of_le hu_unifix.2.2.1 (hx_prev_two.flp_isSuffix_pickPair (b := true) hq)
              (by rw [length_flp hpq]; omega)
        obtain ⟨b_prev, hb_prev⟩ := inPair_iff_exists_pickPair.mp (hY.compWord_append_inPair hm_lt)
        have hfx_pair : flp p q (compWord p q Y (m + 1)) ++ sflp p q Y[m + 1] =
            pickPair p q (!b_prev) := by
          simpa [flp_def] using pickPair_flip_nil_mid hpq hb_prev
        have hx2_suf_fx : compWord p q Y (m + 2) <:+
            flp p q (compWord p q Y (m + 1)) ++ sflp p q Y[m + 1] := by
          rw [hx_split]
          rcases hu_suf_fx with ⟨l, hl⟩
          exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[m + 1]) hl⟩
        have hx2_suf : compWord p q Y (m + 2) <:+ p ∨ compWord p q Y (m + 2) <:+ q := by
          have hs := hx2_suf_fx.trans (by rw [hfx_pair])
          cases b_prev <;> [exact Or.inr hs; exact Or.inl hs]
        have hx2_b := isAnyBorder_iff_suffix_and_prefix.mpr ⟨hx2_suf, hx_pre⟩
        have hfx2_suf : flp p q (compWord p q Y (m + 2)) <:+
            compWord p q Y (m + 1) ++ Y[m + 1] := by
          have hfx2_in := (hc.isTwoWayBorder hx2_b).flp_isSuffix_pickPair
            (hx2_suf_fx.trans (by rw [hfx_pair]))
          have hbb : (!(!b_prev)) = b_prev := by cases b_prev <;> rfl
          rwa [hbb, ← hb_prev] at hfx2_in
        exact ⟨hx2_b, ⟨hx2_suf_fx, hfx2_suf⟩, hu_unifix⟩

/-- Part (a) of `lem-xjyj`: for compatible `{p, q}` and `Y` a `{p, q}`-suffix sequence, each
complementary word `xⱼ` (`1 ≤ j`) is a `{p, q}`-border. -/
theorem IsSufSeq.compWord_isAnyBorder {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    IsAnyBorder p q (compWord p q Y j) :=
  (compWord_xjyj_aux hc hY j hj0 hj).1

/-- Part (b) of `lem-xjyj`: `xⱼ <:+ flp x_{j-1} ++ sflp y_{j-1}` and
`flp xⱼ <:+ x_{j-1} ++ y_{j-1}` for all `1 ≤ j`. -/
theorem IsSufSeq.compWord_isSuffix_prev {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    compWord p q Y j <:+ flp p q (compWord p q Y (j - 1)) ++ sflp p q Y[j - 1] ∧
      flp p q (compWord p q Y j) <:+ compWord p q Y (j - 1) ++ Y[j - 1] :=
  (compWord_xjyj_aux hc hY j hj0 hj).2.1

/-- Part (c) of `lem-xjyj`: the overlap `x_{j-1} ∩ xⱼ` (`xⱼ.take (|xⱼ| - |y_{j-1}|)`) is a
`{p, q}`-unifix, and coincides with the `spanInter` of `x_{j-1}` and `xⱼ` inside
`(flipSufSeq p q (Y.take j)).flatten`. -/
theorem IsSufSeq.compOverlap_isUnifix {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    let u := (compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length)
    let prefPrev := (flipSufSeq p q (Y.take (j - 1))).flatten
    let pref := (flipSufSeq p q (Y.take j)).flatten
    IsUnifix p q u ∧
      spanInter pref (prefPrev.length - (compWord p q Y (j - 1)).length) prefPrev.length
        (pref.length - (compWord p q Y j).length) pref.length = u := by
  have hunifix := (compWord_xjyj_aux hc hY j hj0 hj).2.2
  have hj1 : j - 1 < Y.length := by omega
  have htake : Y.take j = Y.take (j - 1) ++ [Y[j - 1]] := by
    have := List.take_add_one (i := j - 1) (l := Y)
    rw [show j - 1 + 1 = j by omega, List.getElem?_eq_getElem hj1] at this
    simpa using this
  have hpref : (flipSufSeq p q (Y.take j)).flatten =
      (flipSufSeq p q (Y.take (j - 1))).flatten ++ sflp p q Y[j - 1] := by
    rw [htake, flipSufSeq_append, List.flatten_append, flipSufSeq_cons, flipSufSeq_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  refine ⟨hunifix, ?_⟩
  let prefPrev := (flipSufSeq p q (Y.take (j - 1))).flatten
  let sflpY := sflp p q Y[j - 1]
  have hsuf : compWord p q Y j <:+ prefPrev ++ sflpY := by
    simpa [hpref] using hY.compWord_isSuffix_prefFlip hj
  have hlen_x : (compWord p q Y j).length < p.length := by
    rw [hY.length_compWord hj]
    have := List.length_pos_of_ne_nil (hY.get_ne_nil hj)
    have := hY.get_lt_length hj0 hj
    omega
  have hlen_sum : (compWord p q Y j).length <
      (compWord p q Y (j - 1)).length + Y[j - 1].length := by
    rw [hY.length_compWord hj1]
    have hle : Y[j - 1].length ≤ p.length := by
      rcases hY.get_isSuffix hj1 with hp | hq
      · exact hp.length_le
      · exact hY.1 ▸ hq.length_le
    omega
  have hle_prev : (compWord p q Y (j - 1)).length ≤ prefPrev.length :=
    (hY.compWord_isSuffix_prefFlip hj1).length_le
  have hlen_pref : (prefPrev ++ sflpY).length = prefPrev.length + Y[j - 1].length := by
    simp [sflpY, length_sflp hY.1]
  have hb1_lt_b2 : prefPrev.length - (compWord p q Y (j - 1)).length ≤
      (prefPrev ++ sflpY).length - (compWord p q Y j).length := by
    rw [hlen_pref]; omega
  rw [hpref]
  have hspan_eq :
      spanInter (prefPrev ++ sflpY) (prefPrev.length - (compWord p q Y (j - 1)).length)
          prefPrev.length
          ((prefPrev ++ sflpY).length - (compWord p q Y j).length)
          (prefPrev ++ sflpY).length =
        spanInter (prefPrev ++ sflpY) 0 prefPrev.length
          ((prefPrev ++ sflpY).length - (compWord p q Y j).length)
          (prefPrev ++ sflpY).length := by
    simp only [spanInter_def]
    rw [Nat.max_eq_right hb1_lt_b2, Nat.zero_max]
  rw [hspan_eq, spanInter_prefix_suffix prefPrev sflpY (compWord p q Y j) hsuf, length_sflp hY.1]

private lemma flp_compWord_isSuffix_prev {p q : List A} {Y : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    flp p q (compWord p q Y j) <:+ flp p q (compWord p q Y (j - 1)) ++ Y[j - 1] := by
  have hpq : p.length = q.length := hY.1
  have hfx := (hY.compWord_isSuffix_prev hc hj0 hj).2
  by_cases hle : (compWord p q Y j).length ≤ Y[j - 1].length
  · have hfx_y : flp p q (compWord p q Y j) <:+ Y[j - 1] :=
      isSuffix_of_le hfx (List.suffix_append _ _) (by rw [length_flp hpq]; exact hle)
    exact hfx_y.trans (List.suffix_append _ _)
  · have hgt : Y[j - 1].length < (compWord p q Y j).length := Nat.lt_of_not_ge hle
    let u := (compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length)
    have hu_len : u.length = (compWord p q Y j).length - Y[j - 1].length := by
      rw [List.length_take]; omega
    have hu_uni := (hY.compOverlap_isUnifix hc hj0 hj).1
    have hj1 : j - 1 < Y.length := by omega
    have hu_suf_xprev : u <:+ compWord p q Y (j - 1) := by
      have hsx := hY.compWord_isSuffix_prev_raw hj0 hj
      have hsy_suf : sflp p q Y[j - 1] <:+ compWord p q Y j :=
        isSuffix_of_le (List.suffix_append _ _) hsx (by rw [length_sflp hpq]; exact hgt.le)
      rcases hsy_suf with ⟨l, hl⟩
      have hl_len : l.length = u.length := by
        have := congrArg List.length hl; rw [List.length_append, length_sflp hpq] at this; omega
      have hl_eq : l = u := eq_of_isPrefix_len ⟨sflp p q Y[j - 1], hl⟩ (List.take_prefix _ _) hl_len
      have hsplit : compWord p q Y j = u ++ sflp p q Y[j - 1] := by rw [← hl, hl_eq]
      rcases hsx with ⟨l', hl'⟩
      rw [hsplit, ← List.append_assoc] at hl'
      exact ⟨l', List.append_cancel_right hl'⟩
    have hy_suf_fx : Y[j - 1] <:+ flp p q (compWord p q Y j) :=
      isSuffix_of_le (List.suffix_append _ _) hfx (by rw [length_flp hpq]; exact hgt.le)
    rcases hy_suf_fx with ⟨v, hv⟩
    have hv_len : v.length = u.length := by
      have := congrArg List.length hv; rw [List.length_append, length_flp hpq] at this; omega
    have hv_suf_xprev : v <:+ compWord p q Y (j - 1) := by
      rcases hfx with ⟨l, hl⟩
      rw [← hv, ← List.append_assoc] at hl
      exact ⟨l, List.append_cancel_right hl⟩
    have hv_eq_u : v = u := eq_of_isSuffix_len hv_suf_xprev hu_suf_xprev hv_len
    have hu_suf_fxprev : u <:+ flp p q (compWord p q Y (j - 1)) := by
      cases m : j - 1 with
      | zero =>
        rw [m, compWord_zero] at hu_suf_xprev
        have : u = [] := List.eq_nil_of_length_eq_zero (by simpa using hu_suf_xprev.length_le)
        simp [this]
      | succ k =>
        have hj1' : j - 1 = k + 1 := m
        rw [hj1'] at hj1 hu_suf_xprev
        have hxprev_b := hY.compWord_isAnyBorder hc (by omega) hj1
        have hxprev_two := hc.isTwoWayBorder hxprev_b
        rcases (isAnyBorder_iff_suffix_and_prefix.mp hxprev_b).1 with hp | hq
        · exact isSuffix_of_le hu_uni.2.2.2 (by
            simpa [pickPair_true] using hxprev_two.flp_isSuffix_pickPair (b := false) hp)
            (by rw [length_flp hpq]; exact hu_suf_xprev.length_le)
        · exact isSuffix_of_le hu_uni.2.2.1 (by
            simpa [pickPair_false] using hxprev_two.flp_isSuffix_pickPair (b := true) hq)
            (by rw [length_flp hpq]; exact hu_suf_xprev.length_le)
    rw [← hv, hv_eq_u]
    rcases hu_suf_fxprev with ⟨l, hl⟩
    exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ Y[j - 1]) hl⟩

/-- Lemma `lem-aboutxj`: for any flip-choice sequence `Ystar` of `Y` and all `1 ≤ j < Y.length`:
(a) `xⱼ <:+ (Ystar.take (j - 1)).flatten ++ sflp y_{j-1}` and
    `flp xⱼ <:+ (Ystar.take (j - 1)).flatten ++ y_{j-1}`;
(b) the intersection of `(Ystar.take (j - 1)).flatten` with `xⱼ` inside
    `(Ystar.take (j - 1)).flatten ++ sflp y_{j-1}` (and with `flp xⱼ` inside
    `(Ystar.take (j - 1)).flatten ++ y_{j-1}`) equals the unifix
    `xⱼ.take (xⱼ.length - y_{j-1}.length)`. -/
theorem IsSufSeq.about_compWord {p q : List A} {Y Ystar : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q Y) (hstar : IsFlipChoice p q Y Ystar)
    {j : ℕ} (hj0 : 1 ≤ j) (hj : j < Y.length) :
    let prefStar := (Ystar.take (j - 1)).flatten
    let u := (compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length)
    (compWord p q Y j <:+ prefStar ++ sflp p q Y[j - 1] ∧
      flp p q (compWord p q Y j) <:+ prefStar ++ Y[j - 1]) ∧
    IsUnifix p q u ∧
    spanInter (prefStar ++ sflp p q Y[j - 1]) 0 prefStar.length
        ((prefStar ++ sflp p q Y[j - 1]).length - (compWord p q Y j).length)
        (prefStar ++ sflp p q Y[j - 1]).length = u ∧
    spanInter (prefStar ++ Y[j - 1]) 0 prefStar.length
        ((prefStar ++ Y[j - 1]).length - (flp p q (compWord p q Y j)).length)
        (prefStar ++ Y[j - 1]).length = u := by
  have hpq : p.length = q.length := hY.1
  have hpartA : ∀ k, 1 ≤ k → ∀ hk : k < Y.length,
      compWord p q Y k <:+ (Ystar.take (k - 1)).flatten ++ sflp p q Y[k - 1] ∧
      flp p q (compWord p q Y k) <:+ (Ystar.take (k - 1)).flatten ++ Y[k - 1] := by
    intro k
    induction k with
    | zero => intro hk0; omega
    | succ m ih =>
      intro _ hk
      cases m with
      | zero =>
        simpa [compWord_zero] using hY.compWord_isSuffix_prev hc (j := 1) (by omega) hk
      | succ n =>
        have hn_lt : n + 1 < Y.length := by omega
        obtain ⟨ih1, ih2⟩ := ih (Nat.le_add_left 1 n) hn_lt
        have hlt_s : n < Ystar.length := by rw [hstar.1]; omega
        have hflat_star : (Ystar.take (n + 1)).flatten =
            (Ystar.take n).flatten ++ Ystar[n]'hlt_s := take_flatten_succ hlt_s
        have ih1' : compWord p q Y (n + 1) <:+ (Ystar.take n).flatten ++ sflp p q Y[n] := ih1
        have ih2' : flp p q (compWord p q Y (n + 1)) <:+ (Ystar.take n).flatten ++ Y[n] := ih2
        have hx_raw : compWord p q Y (n + 2) <:+ compWord p q Y (n + 1) ++ sflp p q Y[n + 1] :=
          hY.compWord_isSuffix_prev_raw (j := n + 2) (by omega) hk
        have hx_flp :
            compWord p q Y (n + 2) <:+ flp p q (compWord p q Y (n + 1)) ++ sflp p q Y[n + 1] ∧
            flp p q (compWord p q Y (n + 2)) <:+ compWord p q Y (n + 1) ++ Y[n + 1] :=
          hY.compWord_isSuffix_prev hc (j := n + 2) (by omega) hk
        have hfx_flp :
            flp p q (compWord p q Y (n + 2)) <:+ flp p q (compWord p q Y (n + 1)) ++ Y[n + 1] :=
          flp_compWord_isSuffix_prev hc hY (j := n + 2) (by omega) hk
        change compWord p q Y (n + 2) <:+ (Ystar.take (n + 1)).flatten ++ sflp p q Y[n + 1] ∧
          flp p q (compWord p q Y (n + 2)) <:+ (Ystar.take (n + 1)).flatten ++ Y[n + 1]
        rcases hstar.2 n (by omega) hlt_s with hEq | hFlp
        · have hprev : flp p q (compWord p q Y (n + 1)) <:+ (Ystar.take (n + 1)).flatten := by
            simpa [hflat_star, hEq] using ih2'
          rcases hprev with ⟨l, hl⟩
          have hl1 : l ++ (flp p q (compWord p q Y (n + 1)) ++ sflp p q Y[n + 1]) =
              (Ystar.take (n + 1)).flatten ++ sflp p q Y[n + 1] := by
            simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[n + 1]) hl
          have hl2 : l ++ (flp p q (compWord p q Y (n + 1)) ++ Y[n + 1]) =
              (Ystar.take (n + 1)).flatten ++ Y[n + 1] := by
            simpa [List.append_assoc] using congrArg (· ++ Y[n + 1]) hl
          exact ⟨hx_flp.1.trans ⟨l, hl1⟩, hfx_flp.trans ⟨l, hl2⟩⟩
        · have hprev : compWord p q Y (n + 1) <:+ (Ystar.take (n + 1)).flatten := by
            simpa [hflat_star, hFlp] using ih1'
          rcases hprev with ⟨l, hl⟩
          have hl1 : l ++ (compWord p q Y (n + 1) ++ sflp p q Y[n + 1]) =
              (Ystar.take (n + 1)).flatten ++ sflp p q Y[n + 1] := by
            simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[n + 1]) hl
          have hl2 : l ++ (compWord p q Y (n + 1) ++ Y[n + 1]) =
              (Ystar.take (n + 1)).flatten ++ Y[n + 1] := by
            simpa [List.append_assoc] using congrArg (· ++ Y[n + 1]) hl
          exact ⟨hx_raw.trans ⟨l, hl1⟩, hx_flp.2.trans ⟨l, hl2⟩⟩
  obtain ⟨hsuf1, hsuf2⟩ := hpartA j hj0 hj
  have hunifix := (hY.compOverlap_isUnifix hc hj0 hj).1
  refine ⟨⟨hsuf1, hsuf2⟩, hunifix, ?_, ?_⟩
  · simpa [length_sflp hpq] using
      spanInter_prefix_suffix ((Ystar.take (j - 1)).flatten) (sflp p q Y[j - 1])
        (compWord p q Y j) hsuf1
  · have hspan2 := spanInter_prefix_suffix ((Ystar.take (j - 1)).flatten) Y[j - 1]
      (flp p q (compWord p q Y j)) hsuf2
    have hfx_take : (flp p q (compWord p q Y j)).take
        ((flp p q (compWord p q Y j)).length - Y[j - 1].length) =
        (compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length) := by
      have hx_b := hY.compWord_isAnyBorder hc hj0 hj
      have hx_pre : compWord p q Y j <+: p ∨ compWord p q Y j <+: q :=
        (isAnyBorder_iff_suffix_and_prefix.mp hx_b).2
      have htake_pre : (compWord p q Y j).take ((compWord p q Y j).length - Y[j - 1].length) <+:
          compWord p q Y j := List.take_prefix _ _
      have hu_len : ((compWord p q Y j).take
          ((compWord p q Y j).length - Y[j - 1].length)).length =
          (compWord p q Y j).length - Y[j - 1].length := by
        rw [List.length_take]; omega
      rw [length_flp hpq, ← hu_len, take_flp_of_isPrefix htake_pre hx_pre, hunifix.flp_eq, hu_len]
    rwa [hfx_take] at hspan2

lemma IsSufSeq.flipSufSeq_flipSufSeq {p q : List A} {Y : List (List A)}
    (hY : IsSufSeq p q Y) : flipSufSeq p q (flipSufSeq p q Y) = Y := by
  simp only [flipSufSeq_def, List.map_map]
  have hm : Y.map (sflp p q ∘ sflp p q) = Y.map id :=
    List.map_congr_left fun y hy ↦ sflp_sflp hY.1 (hY.mem_isSuffix hy)
  simpa using hm

/-- Lemma `lem-flipSufSeqIsSufSeq`: if `{p, q}` is compatible and `Y` is a `{p, q}`-suffix
sequence, then `flipSufSeq p q Y` is a `{p, q}`-suffix sequence. -/
theorem IsSufSeq.flip {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) : IsSufSeq p q (flipSufSeq p q Y) := by
  have hpq : p.length = q.length := hY.1
  rcases hY.2.1 with ⟨y₀, ys, hYeq, hy₀⟩
  have hsy0_in : InPair p q (sflp p q y₀) := by
    rcases hy₀ with rfl | rfl <;> [right; left] <;> simp [hpq]
  refine ⟨hpq, ⟨sflp p q y₀, flipSufSeq p q ys, by rw [hYeq, flipSufSeq_cons], hsy0_in⟩,
    fun y hy ↦ ?_, fun j hj hj0 ↦ ?_⟩
  · simp only [flipSufSeq_def, List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    rw [← List.length_pos_iff_ne_nil, length_sflp hpq]
    exact List.length_pos_of_ne_nil (hY.mem_ne_nil hz)
  · rw [length_flipSufSeq] at hj
    have hff : flipSufSeq p q ((flipSufSeq p q Y).take j) = Y.take j := by
      rw [← flipSufSeq_take, hY.flipSufSeq_flipSufSeq]
    have hget_map : (flipSufSeq p q Y)[j] = sflp p q Y[j] := by simp [flipSufSeq_def]
    refine ⟨by rw [hget_map, length_sflp hpq]; exact hY.get_lt_length hj0 hj, ?_, ?_⟩
    · rw [hget_map]
      rcases hY.get_isSuffix hj with hp | hq
      · exact Or.inr (isSuffix_sflp_of_isSuffix_pickPair (b := false) hp)
      · exact Or.inl (isSuffix_sflp_of_isSuffix_pickPair (b := true) hq)
    · have htk : (Y.take j).flatten = (Y.take (j - 1)).flatten ++ Y[j - 1] := by
        simpa [show (j - 1) + 1 = j by omega] using
          take_flatten_succ (L := Y) (k := j - 1) (by omega)
      rw [hget_map, hff, htk]
      have hfx_suf := (hY.about_compWord hc (isFlipChoice_refl p q Y) hj0 hj).1.2
      obtain ⟨b, hb⟩ := inPair_iff_exists_pickPair.mp (hY.compWord_append_inPair hj)
      have hflip_pair : flp p q (compWord p q Y j) ++ sflp p q Y[j] = pickPair p q (!b) := by
        simpa [flp_def] using pickPair_flip_nil_mid hpq hb
      have hsuf_pair : pickPair p q (!b) <:+
          ((Y.take (j - 1)).flatten ++ Y[j - 1]) ++ sflp p q Y[j] := by
        rw [← hflip_pair]
        rcases hfx_suf with ⟨l, hl⟩
        exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[j]) hl⟩
      cases b <;> [exact Or.inr hsuf_pair; exact Or.inl hsuf_pair]

lemma IsSufSeq.compWord_flipSufSeq {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {j : ℕ} (hj : j < Y.length) :
    compWord p q (flipSufSeq p q Y) j = flp p q (compWord p q Y j) := by
  cases j with
  | zero => simp
  | succ m =>
    have hY' := hY.flip hc
    have hj' : m + 1 < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
    have htake_eq : flipSufSeq p q ((flipSufSeq p q Y).take (m + 1)) = Y.take (m + 1) := by
      rw [← flipSufSeq_take, hY.flipSufSeq_flipSufSeq]
    have hs1 : compWord p q (flipSufSeq p q Y) (m + 1) <:+ (Y.take (m + 1)).flatten := by
      have := hY'.compWord_isSuffix_prefFlip hj'
      rwa [htake_eq] at this
    have hs2 : flp p q (compWord p q Y (m + 1)) <:+ (Y.take (m + 1)).flatten := by
      rw [take_flatten_succ (by omega : m < Y.length)]
      exact (hY.about_compWord hc (isFlipChoice_refl p q Y) (Nat.le_add_left 1 m) hj).1.2
    refine eq_of_isSuffix_len hs1 hs2 ?_
    rw [hY'.length_compWord hj', length_flp hY.1, hY.length_compWord hj]
    simp [flipSufSeq_def, length_sflp hY.1]

private lemma mutation_lt_flipChoice {p q w : List A} {Y F : List (List A)}
    (hY : IsSufSeq p q Y) (hF : IsFlipChoice p q Y F) {last : List A}
    (hlast : last = Y[Y.length - 1]'(Nat.sub_lt hY.pos_length Nat.zero_lt_one) ∨
      last = sflp p q (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length Nat.zero_lt_one))) :
    IsFlipChoice p q (flipSufSeq p q Y ++ [w]) (F.take (Y.length - 1) ++ [last, w]) := by
  have hlast_lt : Y.length - 1 < Y.length := Nat.sub_lt hY.pos_length Nat.zero_lt_one
  have hlen_f : (flipSufSeq p q Y).length = Y.length := length_flipSufSeq p q Y
  have hlen_t : (F.take (Y.length - 1)).length = Y.length - 1 := by
    rw [List.length_take, hF.1]; omega
  refine ⟨by have := hY.pos_length; simp [hlen_t]; omega, fun i hi hi' ↦ ?_⟩
  simp only [List.length_append, length_flipSufSeq, List.length_singleton] at hi
  by_cases hi1 : i < Y.length - 1
  · have hi_s : i < F.length := by rw [hF.1]; omega
    have hi_t : i < (F.take (Y.length - 1)).length := by rw [hlen_t]; exact hi1
    have hi_f : i < (flipSufSeq p q Y).length := by rw [hlen_f]; omega
    rw [List.getElem_append_left hi_t, List.getElem_take, List.getElem_append_left hi_f]
    simp only [flipSufSeq_def, List.getElem_map]
    rcases hF.2 i (by omega) hi_s with hEq | hFlp
    · right; rw [hEq, sflp_sflp hY.1 (hY.get_isSuffix (by omega))]
    · left; exact hFlp
  · have hi_eq : i = Y.length - 1 ∨ i = Y.length := by omega
    rcases hi_eq with rfl | rfl
    · have hle_t : (F.take (Y.length - 1)).length ≤ Y.length - 1 := hlen_t.le
      have hlt_f : Y.length - 1 < (flipSufSeq p q Y).length := by rw [hlen_f]; exact hlast_lt
      rw [List.getElem_append_right hle_t, List.getElem_append_left hlt_f]
      simp only [hlen_t, Nat.sub_self, List.getElem_cons_zero, flipSufSeq_def, List.getElem_map]
      rcases hlast with rfl | rfl
      · right; exact (sflp_sflp hY.1 (hY.get_isSuffix hlast_lt)).symm
      · left; rfl
    · have hle_t : (F.take (Y.length - 1)).length ≤ Y.length := by omega
      have hle_f : (flipSufSeq p q Y).length ≤ Y.length := hlen_f.le
      rw [List.getElem_append_right hle_t, List.getElem_append_right hle_f]
      simp [hlen_t, hlen_f,
        show Y.length - (Y.length - 1) = 1 by have := hY.pos_length; omega]

private lemma split_last_flipSufSeq {p q : List A} {Y Y'star : List (List A)}
    (hY : IsSufSeq p q Y) (hmut' : IsMutation p q (flipSufSeq p q Y) Y'star) :
    Y'star.flatten = (Y'star.take (Y.length - 1)).flatten ++
      sflp p q (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length Nat.zero_lt_one)) := by
  have hY'_ne : flipSufSeq p q Y ≠ [] :=
    List.ne_nil_of_length_pos (by rw [length_flipSufSeq]; exact hY.pos_length)
  have hsp := IsMutation.split_last hmut' hY'_ne
  have hlen : (flipSufSeq p q Y).length - 1 = Y.length - 1 := by rw [length_flipSufSeq]
  have hlast_lt : Y.length - 1 < Y.length := Nat.sub_lt hY.pos_length Nat.zero_lt_one
  have hget : (flipSufSeq p q Y)[(flipSufSeq p q Y).length - 1]'(by
      have := List.length_pos_of_ne_nil hY'_ne; omega) =
      sflp p q (Y[Y.length - 1]'hlast_lt) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, flipSufSeq_def, List.getElem?_map, List.length_map,
      List.getElem?_eq_getElem hlast_lt, Option.map_some]
  rwa [hget, hlen] at hsp

private theorem isSufSeq_mutation_lt {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {v : List A} (hv_pre : v <+: p ∨ v <+: q)
    (hv_suf : v <:+ Y.flatten) (hv_lt : v.length < p.length) :
    IsAnyBorder p q v ∧
    (∀ Ystar, IsMutation p q Y Ystar → v <:+ Ystar.flatten) ∧
    (∀ Y'star, IsMutation p q (flipSufSeq p q Y) Y'star → flp p q v <:+ Y'star.flatten) ∧
    IsUnifix p q (v.take (v.length - (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length
      Nat.zero_lt_one)).length)) := by
  have hpq : p.length = q.length := hY.1
  have hY_ne := hY.ne_nil
  have hlast_lt : Y.length - 1 < Y.length := Nat.sub_lt hY.pos_length Nat.zero_lt_one
  by_cases hv_nil : v = []
  · subst hv_nil
    refine ⟨isAnyBorder_nil p q, fun _ _ ↦ List.nil_suffix,
      fun _ _ ↦ by simp, by simp⟩
  · obtain ⟨bv, w, hbw⟩ : ∃ bv : Bool, ∃ w : List A, v ++ w = pickPair p q bv := by
      rcases hv_pre with ⟨w, hw⟩ | ⟨w, hw⟩ <;> [exact ⟨false, w, hw⟩; exact ⟨true, w, hw⟩]
    have hbw_len : v.length + w.length = p.length := by
      have := congrArg List.length hbw
      rwa [List.length_append, length_pickPair hpq bv] at this
    have hw_ne : w ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hw_lt : w.length < p.length := by
      have := List.length_pos_of_ne_nil hv_nil; omega
    have hw_suf : w <:+ p ∨ w <:+ q := by
      have hws : w <:+ pickPair p q bv := ⟨v, hbw⟩
      cases bv <;> [exact Or.inl hws; exact Or.inr hws]
    have hY' := hY.flip hc
    let Z := flipSufSeq p q Y ++ [w]
    have hff : (flipSufSeq p q (flipSufSeq p q Y)).flatten = Y.flatten := by
      rw [hY.flipSufSeq_flipSufSeq]
    have hZ : IsSufSeq p q Z := by
      refine hY'.snoc hw_ne hw_lt hw_suf ?_
      rw [hff]
      have hvw : v ++ w <:+ Y.flatten ++ w := by
        rcases hv_suf with ⟨l, hl⟩
        exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ w) hl⟩
      rw [hbw] at hvw
      cases bv <;> [exact Or.inl hvw; exact Or.inr hvw]
    have hZ_len : Y.length < Z.length := by simp [Z]
    have hv_comp : compWord p q Z Y.length = v := by
      have hs1 := hZ.compWord_isSuffix_prefFlip hZ_len
      have htk : Z.take Y.length = flipSufSeq p q Y := by
        simp [Z, List.take_left' (length_flipSufSeq p q Y)]
      rw [htk, hff] at hs1
      refine eq_of_isSuffix_len hs1 hv_suf ?_
      rw [hZ.length_compWord hZ_len]
      have hZ_last : Z[Y.length] = w := by simp [Z, length_flipSufSeq]
      rw [hZ_last]; omega
    have hv_b : IsAnyBorder p q v := by
      rw [← hv_comp]; exact hZ.compWord_isAnyBorder hc hY.pos_length hZ_len
    have hlt_fs : Y.length - 1 < (flipSufSeq p q Y).length := by
      rw [length_flipSufSeq]; exact hlast_lt
    have hZ_last : Z[Y.length - 1] = sflp p q Y[Y.length - 1] := by
      change (flipSufSeq p q Y ++ [w])[Y.length - 1] = _
      rw [List.getElem_append_left hlt_fs]
      simp [flipSufSeq_def]
    have hv_mut : ∀ Ystar, IsMutation p q Y Ystar → v <:+ Ystar.flatten := by
      intro Ystar hmut
      let Zstar := Ystar.take (Y.length - 1) ++ [sflp p q Y[Y.length - 1], w]
      have hZstar_fc := mutation_lt_flipChoice (w := w) hY hmut.1 (Or.inr rfl)
      have habout := (hZ.about_compWord hc hZstar_fc hY.pos_length hZ_len).1.1
      have hlen_t : (Ystar.take (Y.length - 1)).length = Y.length - 1 := by
        rw [List.length_take, hmut.1.1]; omega
      have htk : Zstar.take (Y.length - 1) = Ystar.take (Y.length - 1) := by
        dsimp only [Zstar]
        rw [List.take_append_of_le_length hlen_t.symm.le, List.take_take, Nat.min_self]
      rw [hv_comp, htk, hZ_last, sflp_sflp hpq (hY.get_isSuffix hlast_lt),
        ← IsMutation.split_last hmut hY_ne] at habout
      exact habout
    have hfv_mut : ∀ Y'star, IsMutation p q (flipSufSeq p q Y) Y'star →
        flp p q v <:+ Y'star.flatten := by
      intro Y'star hmut'
      let Zstar := Y'star.take (Y.length - 1) ++ [Y[Y.length - 1], w]
      have hZstar_fc :=
        mutation_lt_flipChoice (w := w) hY (hY.flipChoice_of_flip hmut'.1) (Or.inl rfl)
      have habout := (hZ.about_compWord hc hZstar_fc hY.pos_length hZ_len).1.2
      have hlen_t : (Y'star.take (Y.length - 1)).length = Y.length - 1 := by
        rw [List.length_take, hmut'.1.1, length_flipSufSeq]; omega
      have htk : Zstar.take (Y.length - 1) = Y'star.take (Y.length - 1) := by
        dsimp only [Zstar]
        rw [List.take_append_of_le_length hlen_t.symm.le, List.take_take, Nat.min_self]
      rw [hv_comp, htk, hZ_last, ← split_last_flipSufSeq hY hmut'] at habout
      exact habout
    have hunifix : IsUnifix p q (v.take (v.length - Y[Y.length - 1].length)) := by
      have hZstar_fc := mutation_lt_flipChoice (w := w) hY (isFlipChoice_refl p q Y) (Or.inr rfl)
      have habout := (hZ.about_compWord hc hZstar_fc hY.pos_length hZ_len).2.1
      rwa [hv_comp, hZ_last, length_sflp hpq] at habout
    exact ⟨hv_b, hv_mut, hfv_mut, hunifix⟩

private theorem isSufSeq_mutation_eq {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {v : List A} (hv_pre : v <+: p ∨ v <+: q)
    (hv_suf : v <:+ Y.flatten) (hv_eq : v.length = p.length) :
    IsAnyBorder p q v ∧
    (∀ Ystar, IsMutation p q Y Ystar → v <:+ Ystar.flatten) ∧
    (∀ Y'star, IsMutation p q (flipSufSeq p q Y) Y'star → flp p q v <:+ Y'star.flatten) ∧
    IsUnifix p q (v.take (v.length - (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length
      Nat.zero_lt_one)).length)) := by
  have hpq : p.length = q.length := hY.1
  have hY_ne := hY.ne_nil
  have hlast_lt : Y.length - 1 < Y.length := Nat.sub_lt hY.pos_length Nat.zero_lt_one
  have hflat_split : Y.flatten = (Y.take (Y.length - 1)).flatten ++ Y[Y.length - 1] :=
    (isMutation_refl p q Y).split_last hY_ne
  have hv_in : InPair p q v := by
    rcases hv_pre with hp | hq
    · exact Or.inl (eq_of_isPrefix_len hp List.prefix_rfl hv_eq)
    · exact Or.inr (eq_of_isPrefix_len hq List.prefix_rfl (hv_eq.trans hpq))
  have hv_b : IsAnyBorder p q v := by
    rcases hv_in with hvp | hvq
    · rw [hvp]; exact Or.inl (isBorder_self p)
    · rw [hvq]; exact Or.inr (Or.inr (Or.inr (isBorder_self q)))
  by_cases hlen1 : Y.length = 1
  · have hYeq : Y = [Y[0]] := by
      rcases hY.2.1 with ⟨y₀, ys, rfl, _⟩
      have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen1)
      subst this; rfl
    have hv_eq_y0 : v = Y[0] := by
      rw [hYeq, List.flatten_singleton] at hv_suf
      exact eq_of_isSuffix_len hv_suf List.suffix_rfl
        (hv_eq.trans ((hY.head_inPair hY.pos_length).length_eq hpq).symm)
    have hmut_eq : ∀ {a : List A} {M : List (List A)}, IsMutation p q [a] M → M = [a] := by
      intro a M hmut
      rcases List.length_eq_one_iff.mp (by simpa using hmut.1.1) with ⟨b, rfl⟩
      have hget := hmut.2
      simp only [List.getLast?_singleton, Option.some.injEq] at hget
      rw [hget]
    have hY'eq : flipSufSeq p q Y = [sflp p q Y[0]] := by
      conv_lhs => rw [hYeq]
      simp
    have hfv_eq : flp p q v = sflp p q Y[0] := by
      rw [hv_eq_y0]
      rcases hY.head_inPair hY.pos_length with hp | hq
      · simp [hp, flp_def, hpq]
      · simp [hq, flp_def, ← hpq]
    refine ⟨hv_b, fun Ystar hmut ↦ ?_, fun Y'star hmut' ↦ ?_, ?_⟩
    · have hmut1 : IsMutation p q [Y[0]] Ystar := by rwa [← hYeq]
      rw [hmut_eq hmut1]
      exact hYeq ▸ hv_suf
    · have hmut1' : IsMutation p q [sflp p q Y[0]] Y'star := by rwa [← hY'eq]
      rw [hmut_eq hmut1', List.flatten_singleton, hfv_eq]
    · have hidx0 : Y.length - 1 = 0 := by omega
      have hlast0 : Y[Y.length - 1] = Y[0] := by simp [hidx0]
      rw [hlast0, ← hv_eq_y0, Nat.sub_self, List.take_zero]
      exact isUnifix_nil p q
  · let n := Y.length - 1
    have hn_pos : 1 ≤ n := by have := hY.pos_length; omega
    have hy_last_lt : Y[n].length < v.length := hv_eq ▸ hY.get_lt_length hn_pos hlast_lt
    let u := v.take (v.length - Y[n].length)
    have hv_split : v = u ++ Y[n] := by
      have hy_suf_v : Y[n] <:+ v := by
        rw [hflat_split] at hv_suf
        exact isSuffix_of_le (List.suffix_append _ _) hv_suf hy_last_lt.le
      rcases hy_suf_v with ⟨l, hl⟩
      have hl_len : l.length = v.length - Y[n].length := by
        have := congrArg List.length hl; rw [List.length_append] at this; omega
      have hl_eq : l = u := by rw [List.prefix_iff_eq_take.mp ⟨Y[n], hl⟩, hl_len]
      rw [← hl, hl_eq]
    have hu_suf_pref : u <:+ (Y.take n).flatten := by
      rw [hflat_split] at hv_suf
      rcases hv_suf with ⟨l, hl⟩
      rw [hv_split, ← List.append_assoc] at hl
      exact ⟨l, List.append_cancel_right hl⟩
    have hfxn_suf_pref : flp p q (compWord p q Y n) <:+ (Y.take n).flatten := by
      conv_rhs =>
        rw [show n = (n - 1) + 1 by omega, take_flatten_succ (by omega : n - 1 < Y.length)]
      exact (hY.about_compWord hc (isFlipChoice_refl p q Y) hn_pos hlast_lt).1.2
    have hu_eq_fxn : u = flp p q (compWord p q Y n) := by
      refine eq_of_isSuffix_len hu_suf_pref hfxn_suf_pref ?_
      dsimp only [u, n]
      rw [length_flp hpq, hY.length_compWord hlast_lt, List.length_take, hv_eq]
      omega
    have hxn_b := hY.compWord_isAnyBorder hc hn_pos hlast_lt
    have hu_b : IsAnyBorder p q u := by
      rw [hu_eq_fxn]; exact ((hc.isTwoWayBorder hxn_b).flp_isTwoWayBorder hpq).1
    have hfxn_eq : flp p q u = compWord p q Y n := by
      rw [hu_eq_fxn]; exact (hc.isTwoWayBorder hxn_b).flp_flp hpq
    have hu_unifix : IsUnifix p q u := by
      refine isUnifix_of_border hc (hY.get_ne_nil hlast_lt) hu_b (x := []) ?_ ?_ ?_
      · rw [hv_split] at hv_in; simpa using hv_in
      · exact (isAnyBorder_iff_suffix_and_prefix.mp hu_b).1
      · rw [hfxn_eq]
        rcases hY.compWord_append_inPair hlast_lt with hp | hq
        · exact Or.inl ⟨[], by simpa [n] using hp⟩
        · exact Or.inr ⟨[], by simpa [n] using hq⟩
    have hu_suf_any : ∀ Zstar : List (List A), IsFlipChoice p q Y Zstar →
        u <:+ (Zstar.take n).flatten := by
      intro Zstar hZstar
      have hlt_z : n - 1 < Zstar.length := by rw [hZstar.1]; omega
      have habout := (hY.about_compWord hc hZstar hn_pos hlast_lt).1
      conv_rhs => rw [show n = (n - 1) + 1 by omega, take_flatten_succ hlt_z]
      rcases hZstar.2 (n - 1) (by omega) hlt_z with heq | hflp
      · rw [heq]; exact hu_eq_fxn ▸ habout.2
      · rw [hflp, ← hu_unifix.flp_eq, hfxn_eq]; exact habout.1
    have hv_mut : ∀ Ystar, IsMutation p q Y Ystar → v <:+ Ystar.flatten := by
      intro Ystar hmut
      rw [IsMutation.split_last hmut hY_ne, hv_split]
      rcases hu_suf_any Ystar hmut.1 with ⟨l, hl⟩
      exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ Y[n]) hl⟩
    have hfv_split : flp p q v = u ++ sflp p q Y[n] := by
      obtain ⟨bv, hbv⟩ := inPair_iff_exists_pickPair.mp hv_in
      have hflp_v : flp p q v = pickPair p q (!bv) := by
        rw [hbv]
        cases bv
        · simp [flp_def, hpq]
        · simp [flp_def, ← hpq]
      have h1' := pickPair_flip_nil_mid hpq (a := u) (b := Y[n]) (by rw [← hv_split, hbv])
      rw [← flp_def, hu_unifix.flp_eq] at h1'
      rw [hflp_v, h1']
    have hfv_mut : ∀ Y'star, IsMutation p q (flipSufSeq p q Y) Y'star →
        flp p q v <:+ Y'star.flatten := by
      intro Y'star hmut'
      rw [split_last_flipSufSeq hY hmut', hfv_split]
      rcases hu_suf_any Y'star (hY.flipChoice_of_flip hmut'.1) with ⟨l, hl⟩
      exact ⟨l, by simpa [List.append_assoc] using congrArg (· ++ sflp p q Y[n]) hl⟩
    exact ⟨hv_b, hv_mut, hfv_mut, hu_unifix⟩

/-- Mutation Lemma (`lem-mutation`): if `{p, q}` is compatible, `Y` is a `{p, q}`-suffix sequence,
and `v <+: {p, q}` with `v <:+ Y.flatten`, then:
- `v` is a `{p, q}`-border;
- `v <:+ Ystar.flatten` for every mutation `Ystar` of `Y`;
- `flp p q v <:+ Y'star.flatten` for every mutation `Y'star` of `flipSufSeq p q Y`;
- `(Y.take (Y.length - 1)).flatten ∩ v` (`v.take (v.length - Y[Y.length - 1].length)`) is a
  `{p, q}`-unifix. -/
theorem IsSufSeq.mutation {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsSufSeq p q Y) {v : List A} (hv_pre : v <+: p ∨ v <+: q)
    (hv_suf : v <:+ Y.flatten) :
    IsAnyBorder p q v ∧
    (∀ Ystar, IsMutation p q Y Ystar → v <:+ Ystar.flatten) ∧
    (∀ Y'star, IsMutation p q (flipSufSeq p q Y) Y'star → flp p q v <:+ Y'star.flatten) ∧
    IsUnifix p q (v.take (v.length - (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length
      Nat.zero_lt_one)).length)) ∧
    spanInter Y.flatten 0 (Y.take (Y.length - 1)).flatten.length
      (Y.flatten.length - v.length) Y.flatten.length =
        v.take (v.length - (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length
          Nat.zero_lt_one)).length) := by
  have hpq : p.length = q.length := hY.1
  have hflat_split : Y.flatten =
      (Y.take (Y.length - 1)).flatten ++
        Y[Y.length - 1]'(Nat.sub_lt hY.pos_length Nat.zero_lt_one) :=
    (isMutation_refl p q Y).split_last hY.ne_nil
  have hspan_eq :
      spanInter Y.flatten 0 (Y.take (Y.length - 1)).flatten.length
        (Y.flatten.length - v.length) Y.flatten.length =
      v.take (v.length - (Y[Y.length - 1]'(Nat.sub_lt hY.pos_length
        Nat.zero_lt_one)).length) := by
    conv_lhs => rw [hflat_split]
    exact spanInter_prefix_suffix ((Y.take (Y.length - 1)).flatten) _ v (hflat_split ▸ hv_suf)
  have hv_le_p : v.length ≤ p.length := by
    rcases hv_pre with hp | hq
    · exact hp.length_le
    · exact hpq ▸ hq.length_le
  rcases Nat.lt_or_eq_of_le hv_le_p with hv_lt | hv_eq
  · obtain ⟨h1, h2, h3, h4⟩ := isSufSeq_mutation_lt hc hY hv_pre hv_suf hv_lt
    exact ⟨h1, h2, h3, h4, hspan_eq⟩
  · obtain ⟨h1, h2, h3, h4⟩ := isSufSeq_mutation_eq hc hY hv_pre hv_suf hv_eq
    exact ⟨h1, h2, h3, h4, hspan_eq⟩

/-- Witness for the 1-letter boundary erratum in the definition of tightness
(`WS-arxiv-2026-10-22.tex`, lines 852–860): for `p = [1, 1, 1]` and `q = [2, 2, 2]`, the suffix
sequence `Y = [[1, 1, 1], [2, 2]]` (`Y_2` in the source example) is NOT tight under
`IsTightSufSeq`, yet vacuously satisfies the literal strict inequality
`prefFlip.length + 1 < i + t.length` (corresponding to 1-based `\bpos(y_j) < \epos(t)`). -/
theorem tightSufSeq_strict_ineq_counterexample :
    let p : List ℕ := [1, 1, 1]
    let q : List ℕ := [2, 2, 2]
    let Y : List (List ℕ) := [[1, 1, 1], [2, 2]]
    IsSufSeq p q Y ∧
    ¬ IsTightSufSeq p q Y ∧
    (∀ (j : ℕ) (hj : j < Y.length), 1 ≤ j →
      let prefFlip := (flipSufSeq p q (Y.take j)).flatten
      let w := prefFlip ++ Y[j]
      ∀ (i : ℕ) (t : List ℕ), InPair p q t →
        IsSliceAt w t i (i + t.length) →
        ¬ (i < prefFlip.length ∧ prefFlip.length + 1 < i + t.length ∧
          i + t.length < w.length)) := by
  dsimp only
  have hflp0 : (flipSufSeq [1, 1, 1] [2, 2, 2] [[1, 1, 1]]).flatten = [2, 2, 2] := by
    simp [flipSufSeq_def]
  have hY : IsSufSeq [1, 1, 1] [2, 2, 2] [[1, 1, 1], [2, 2]] := by
    have h0 : IsSufSeq [1, 1, 1] [2, 2, 2] [[1, 1, 1]] :=
      isSufSeq_singleton rfl (Or.inl rfl) (by decide)
    exact h0.snoc (by decide) (by decide) (Or.inr ⟨[2], rfl⟩)
      (Or.inr (by rw [hflp0]; exact ⟨[2, 2], rfl⟩))
  refine ⟨hY, ?_, ?_⟩
  · intro ht
    have hsl : IsSliceAt ([2, 2, 2] ++ [2, 2]) [2, 2, 2] 1 4 :=
      ⟨by decide, by decide, by decide⟩
    have hno := ht.2 1 (by decide) le_rfl 1 [2, 2, 2] (Or.inr rfl)
    rw [show [[1, 1, 1], [2, 2]].take 1 = [[1, 1, 1]] from rfl, hflp0] at hno
    exact hno hsl ⟨by decide, by decide, by decide⟩
  · intro j hj hj0 i t ht _ ⟨h1, h2, h3⟩
    have hj_eq : j = 1 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst hj_eq
    have htl : t.length = 3 := by rcases ht with rfl | rfl <;> rfl
    rw [show [[1, 1, 1], [2, 2]].take 1 = [[1, 1, 1]] from rfl, hflp0] at h1 h2 h3
    simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_append,
      List.length_cons, List.length_nil, htl] at h1 h2 h3
    omega

end SuffixSequences

end Papers.arxiv_2610_31967
