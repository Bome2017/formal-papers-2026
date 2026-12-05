module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.PrefixSequences
import Mathlib.Data.List.Infix

/-!
# Positioned Affix Sequences and Coflipping

This module unifies `{p, q}`-suffix and `{p, q}`-prefix sequences inside an ambient word `Ω`,
provides minimal tight extensions, and defines coflipping of positioned words and affix sequences
from Sections 2.2 and 6 of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.IsSufSeqAt`, `Papers.arxiv_2610_31967.IsPreSeqAt`,
  `Papers.arxiv_2610_31967.IsTightSufSeqAt`, `Papers.arxiv_2610_31967.IsTightPreSeqAt`:
  positioned suffix and prefix sequences inside `Ω`.
- `Papers.arxiv_2610_31967.IsAffixSeq`, `Papers.arxiv_2610_31967.flipAffixSeq`,
  `Papers.arxiv_2610_31967.IsTightAffixSeq`, `Papers.arxiv_2610_31967.IsAffixSeqAt`,
  `Papers.arxiv_2610_31967.IsTightAffixSeqAt`: unified `{p, q}`-affix sequence API.
- `Papers.arxiv_2610_31967.IsTightSufSeq.exists_tight_snoc_of_isSufSeq_snoc`,
  `Papers.arxiv_2610_31967.IsTightPreSeq.exists_tight_cons_of_isPreSeq_cons`: minimal tight
  extension lemmas.
- `Papers.arxiv_2610_31967.SlicesCoflip`, `Papers.arxiv_2610_31967.WordsCoflipAt`,
  `Papers.arxiv_2610_31967.AffixSeqsCoflip`, `Papers.arxiv_2610_31967.AllowsCoflips`,
  `Papers.arxiv_2610_31967.AllowsTightCoflips`: coflipping predicates and reversal dualities.

## Source correspondence

- Section 2.2 (`subsec-fullAlgo`): `IsAffixSeq`, `AffixSeqsCoflip`, `AllowsTightCoflips`.
- Section 6 (`sec:tunnelsOLseqs`): `WordsCoflipAt`, `AllowsCoflips`.

## Formalization Notes

- Section 2.2 (`WS-arxiv-2026-10-22.tex`, line 1345) defines `W(p, q)` using tight affix
  sequences (`AllowsTightCoflips`), whereas Section 6 (line 5203) and Section 8 (line 6199)
  phrase coflipping for all affix sequences (`AllowsCoflips`). Both predicates are provided here.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section AffixSequences

variable {A : Type*}

lemma inPair_isAnyBorder {p q w : List A} (h : InPair p q w) : IsAnyBorder p q w := by
  rcases h with rfl | rfl
  · exact Or.inl (isBorder_self w)
  · exact Or.inr (Or.inr (Or.inr (isBorder_self w)))

lemma wordSlice_wordSlice {w : List A} {a b i j : ℕ} (h : a + j ≤ b) :
    wordSlice (wordSlice w a b) i j = wordSlice w (a + i) (a + j) := by
  rw [wordSlice_def, wordSlice_def, wordSlice_def, List.take_drop, List.take_take,
    Nat.min_eq_left h, List.drop_drop, Nat.add_comm]

lemma revWordSeq_flipSufSeq (p q : List A) (Y : List (List A)) :
    revWordSeq (flipSufSeq p q Y) = flipPreSeq p.reverse q.reverse (revWordSeq Y) := by
  have h := flipSufSeq_revWordSeq p q (revWordSeq Y)
  rw [revWordSeq_revWordSeq] at h
  have h' := congrArg revWordSeq h
  rwa [revWordSeq_revWordSeq] at h'

/-- `Y` is a `{p, q}`-suffix sequence positioned at half-open `[b, e)` inside `Ω`. -/
def IsSufSeqAt (p q Ω : List A) (Y : List (List A)) (b e : ℕ) : Prop :=
  IsSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e

lemma isSufSeqAt_def (p q Ω : List A) (Y : List (List A)) (b e : ℕ) :
    IsSufSeqAt p q Ω Y b e = (IsSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e) := rfl

@[simp, grind =] lemma isSufSeqAt_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ} :
    IsSufSeqAt p q Ω Y b e ↔ IsSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e := Iff.rfl

/-- `Z` is a `{p, q}`-prefix sequence positioned at half-open `[b, e)` inside `Ω`. -/
def IsPreSeqAt (p q Ω : List A) (Z : List (List A)) (b e : ℕ) : Prop :=
  IsPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e

lemma isPreSeqAt_def (p q Ω : List A) (Z : List (List A)) (b e : ℕ) :
    IsPreSeqAt p q Ω Z b e = (IsPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e) := rfl

@[simp, grind =] lemma isPreSeqAt_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ} :
    IsPreSeqAt p q Ω Z b e ↔ IsPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e := Iff.rfl

/-- `Y` is a tight `{p, q}`-suffix sequence positioned at `[b, e)` inside `Ω`. -/
def IsTightSufSeqAt (p q Ω : List A) (Y : List (List A)) (b e : ℕ) : Prop :=
  IsTightSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e

lemma isTightSufSeqAt_def (p q Ω : List A) (Y : List (List A)) (b e : ℕ) :
    IsTightSufSeqAt p q Ω Y b e = (IsTightSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e) := rfl

@[simp, grind =] lemma isTightSufSeqAt_iff {p q Ω : List A} {Y : List (List A)} {b e : ℕ} :
    IsTightSufSeqAt p q Ω Y b e ↔ IsTightSufSeq p q Y ∧ IsSliceAt Ω Y.flatten b e := Iff.rfl

/-- `Z` is a tight `{p, q}`-prefix sequence positioned at `[b, e)` inside `Ω`. -/
def IsTightPreSeqAt (p q Ω : List A) (Z : List (List A)) (b e : ℕ) : Prop :=
  IsTightPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e

lemma isTightPreSeqAt_def (p q Ω : List A) (Z : List (List A)) (b e : ℕ) :
    IsTightPreSeqAt p q Ω Z b e = (IsTightPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e) := rfl

@[simp, grind =] lemma isTightPreSeqAt_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ} :
    IsTightPreSeqAt p q Ω Z b e ↔ IsTightPreSeq p q Z ∧ IsSliceAt Ω Z.flatten b e := Iff.rfl

lemma isPreSeqAt_reverse_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsSufSeqAt p.reverse q.reverse Ω.reverse (revWordSeq Z) (Ω.length - e) (Ω.length - b) ↔
      IsPreSeqAt p q Ω Z b e := by
  rw [isSufSeqAt_iff, isPreSeqAt_iff, ← isPreSeq_iff_isSufSeq_reverse, flatten_revWordSeq,
    isSliceAt_reverse_iff hbe he]

lemma isTightPreSeqAt_reverse_iff {p q Ω : List A} {Z : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsTightSufSeqAt p.reverse q.reverse Ω.reverse (revWordSeq Z) (Ω.length - e) (Ω.length - b) ↔
      IsTightPreSeqAt p q Ω Z b e := by
  rw [isTightSufSeqAt_iff, isTightPreSeqAt_iff, ← isTightPreSeq_iff_isTightSufSeq_reverse,
    flatten_revWordSeq, isSliceAt_reverse_iff hbe he]

/-- Unified `{p, q}`-affix sequence predicate: `false` for suffix sequences, `true` for prefix
sequences. -/
def IsAffixSeq (p q : List A) (isPre : Bool) (S : List (List A)) : Prop :=
  if isPre then IsPreSeq p q S else IsSufSeq p q S

lemma isAffixSeq_def (p q : List A) (isPre : Bool) (S : List (List A)) :
    IsAffixSeq p q isPre S = if isPre then IsPreSeq p q S else IsSufSeq p q S := rfl

@[simp, grind =] lemma isAffixSeq_false (p q : List A) (S : List (List A)) :
    IsAffixSeq p q false S ↔ IsSufSeq p q S := by
  rw [isAffixSeq_def]; simp

@[simp, grind =] lemma isAffixSeq_true (p q : List A) (S : List (List A)) :
    IsAffixSeq p q true S ↔ IsPreSeq p q S := by
  rw [isAffixSeq_def]; simp

/-- Unified flip of a `{p, q}`-affix sequence (`flipPreSeq` when `isPre`, `flipSufSeq`
otherwise). -/
noncomputable def flipAffixSeq (p q : List A) (isPre : Bool) (S : List (List A)) :
    List (List A) :=
  if isPre then flipPreSeq p q S else flipSufSeq p q S

lemma flipAffixSeq_def (p q : List A) (isPre : Bool) (S : List (List A)) :
    flipAffixSeq p q isPre S = if isPre then flipPreSeq p q S else flipSufSeq p q S := rfl

@[simp, grind =] lemma flipAffixSeq_false (p q : List A) (S : List (List A)) :
    flipAffixSeq p q false S = flipSufSeq p q S := by
  rw [flipAffixSeq_def]; simp

@[simp, grind =] lemma flipAffixSeq_true (p q : List A) (S : List (List A)) :
    flipAffixSeq p q true S = flipPreSeq p q S := by
  rw [flipAffixSeq_def]; simp

/-- Unified tightness predicate for `{p, q}`-affix sequences. -/
def IsTightAffixSeq (p q : List A) (isPre : Bool) (S : List (List A)) : Prop :=
  if isPre then IsTightPreSeq p q S else IsTightSufSeq p q S

lemma isTightAffixSeq_def (p q : List A) (isPre : Bool) (S : List (List A)) :
    IsTightAffixSeq p q isPre S =
      if isPre then IsTightPreSeq p q S else IsTightSufSeq p q S := rfl

@[simp, grind =] lemma isTightAffixSeq_false (p q : List A) (S : List (List A)) :
    IsTightAffixSeq p q false S ↔ IsTightSufSeq p q S := by
  rw [isTightAffixSeq_def]; simp

@[simp, grind =] lemma isTightAffixSeq_true (p q : List A) (S : List (List A)) :
    IsTightAffixSeq p q true S ↔ IsTightPreSeq p q S := by
  rw [isTightAffixSeq_def]; simp

/-- Positioned `{p, q}`-affix sequence inside `Ω` at `[b, e)`. -/
def IsAffixSeqAt (p q Ω : List A) (isPre : Bool) (S : List (List A)) (b e : ℕ) : Prop :=
  IsAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e

lemma isAffixSeqAt_def (p q Ω : List A) (isPre : Bool) (S : List (List A)) (b e : ℕ) :
    IsAffixSeqAt p q Ω isPre S b e = (IsAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e) := rfl

@[simp, grind =] lemma isAffixSeqAt_iff {p q Ω : List A} {isPre : Bool}
    {S : List (List A)} {b e : ℕ} :
    IsAffixSeqAt p q Ω isPre S b e ↔ IsAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e :=
  Iff.rfl

/-- Positioned tight `{p, q}`-affix sequence inside `Ω` at `[b, e)`. -/
def IsTightAffixSeqAt (p q Ω : List A) (isPre : Bool) (S : List (List A)) (b e : ℕ) : Prop :=
  IsTightAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e

lemma isTightAffixSeqAt_def (p q Ω : List A) (isPre : Bool) (S : List (List A)) (b e : ℕ) :
    IsTightAffixSeqAt p q Ω isPre S b e =
      (IsTightAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e) := rfl

@[simp, grind =] lemma isTightAffixSeqAt_iff {p q Ω : List A} {isPre : Bool}
    {S : List (List A)} {b e : ℕ} :
    IsTightAffixSeqAt p q Ω isPre S b e ↔
      IsTightAffixSeq p q isPre S ∧ IsSliceAt Ω S.flatten b e := Iff.rfl

lemma IsTightAffixSeq.isAffixSeq {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsTightAffixSeq p q isPre S) : IsAffixSeq p q isPre S := by
  cases isPre
  · exact (isTightAffixSeq_false _ _ _ |>.mp h).isSufSeq
  · exact (isTightAffixSeq_true _ _ _ |>.mp h).isPreSeq

lemma IsTightAffixSeqAt.isAffixSeqAt {p q Ω : List A} {isPre : Bool} {S : List (List A)} {b e : ℕ}
    (h : IsTightAffixSeqAt p q Ω isPre S b e) : IsAffixSeqAt p q Ω isPre S b e :=
  ⟨h.1.isAffixSeq, h.2⟩

lemma IsAffixSeq.length_eq {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : p.length = q.length := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).length_eq
  · exact (isAffixSeq_true _ _ _ |>.mp h).length_eq

lemma IsAffixSeq.ne_nil {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : S ≠ [] := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).ne_nil
  · exact (isAffixSeq_true _ _ _ |>.mp h).ne_nil

lemma IsAffixSeq.flatten_ne_nil {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : S.flatten ≠ [] := by
  cases isPre
  · have hS := isAffixSeq_false _ _ _ |>.mp h
    rcases List.exists_cons_of_ne_nil hS.ne_nil with ⟨x, xs, rfl⟩
    intro hf
    simp only [List.flatten_cons, List.append_eq_nil_iff] at hf
    exact hS.mem_ne_nil (by simp) hf.1
  · have hS := isAffixSeq_true _ _ _ |>.mp h
    rcases List.exists_cons_of_ne_nil hS.ne_nil with ⟨x, xs, rfl⟩
    intro hf
    simp only [List.flatten_cons, List.append_eq_nil_iff] at hf
    exact hS.mem_ne_nil (by simp) hf.1

lemma length_flatten_flipAffixSeq {p q : List A} (hpq : p.length = q.length)
    (isPre : Bool) (S : List (List A)) :
    (flipAffixSeq p q isPre S).flatten.length = S.flatten.length := by
  cases isPre
  · exact length_flatten_flipSufSeq hpq S
  · exact length_flatten_flipPreSeq hpq S

lemma IsAffixSeq.flipAffixSeq_flipAffixSeq {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) :
    flipAffixSeq p q isPre (flipAffixSeq p q isPre S) = S := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).flipSufSeq_flipSufSeq
  · exact (isAffixSeq_true _ _ _ |>.mp h).flipPreSeq_flipPreSeq

lemma IsAffixSeq.flip {p q : List A} (hc : IsCompatible p q) {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : IsAffixSeq p q isPre (flipAffixSeq p q isPre S) := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).flip hc
  · exact (isAffixSeq_true _ _ _ |>.mp h).flip hc

lemma IsTightAffixSeq.flip {p q : List A} (hc : IsCompatible p q) {isPre : Bool} {S : List (List A)}
    (h : IsTightAffixSeq p q isPre S) : IsTightAffixSeq p q isPre (flipAffixSeq p q isPre S) := by
  cases isPre
  · exact (isTightAffixSeq_false _ _ _ |>.mp h).flip hc
  · exact (isTightAffixSeq_true _ _ _ |>.mp h).flip hc

lemma IsAffixSeq.swap {p q : List A} (hc : IsCompatible p q) {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : IsPqSwap p q S.flatten (flipAffixSeq p q isPre S).flatten := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).swap hc
  · exact (isAffixSeq_true _ _ _ |>.mp h).swap hc

lemma IsAffixSeq.symm {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsAffixSeq p q isPre S) : IsAffixSeq q p isPre S := by
  cases isPre
  · exact (isAffixSeq_false _ _ _ |>.mp h).symm
  · exact (isAffixSeq_true _ _ _ |>.mp h).symm

lemma IsTightAffixSeq.symm {p q : List A} {isPre : Bool} {S : List (List A)}
    (h : IsTightAffixSeq p q isPre S) : IsTightAffixSeq q p isPre S := by
  cases isPre
  · exact (isTightAffixSeq_false _ _ _ |>.mp h).symm
  · exact (isTightAffixSeq_true _ _ _ |>.mp h).symm

lemma isAffixSeq_reverse_iff {p q : List A} {isPre : Bool} {S : List (List A)} :
    IsAffixSeq p.reverse q.reverse (!isPre) (revWordSeq S) ↔ IsAffixSeq p q isPre S := by
  cases isPre <;> simp [isPreSeq_iff_isSufSeq_reverse]

lemma isTightAffixSeq_reverse_iff {p q : List A} {isPre : Bool} {S : List (List A)} :
    IsTightAffixSeq p.reverse q.reverse (!isPre) (revWordSeq S) ↔
      IsTightAffixSeq p q isPre S := by
  cases isPre <;> simp [isTightPreSeq_iff_isTightSufSeq_reverse]

lemma flipAffixSeq_reverse {p q : List A} (isPre : Bool) (S : List (List A)) :
    revWordSeq (flipAffixSeq p q isPre S) =
      flipAffixSeq p.reverse q.reverse (!isPre) (revWordSeq S) := by
  cases isPre
  · simp [revWordSeq_flipSufSeq]
  · simp [revWordSeq_flipPreSeq]

lemma isAffixSeqAt_reverse_iff {p q Ω : List A} {isPre : Bool} {S : List (List A)} {b e : ℕ}
    (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsAffixSeqAt p.reverse q.reverse Ω.reverse (!isPre) (revWordSeq S)
        (Ω.length - e) (Ω.length - b) ↔
      IsAffixSeqAt p q Ω isPre S b e := by
  rw [isAffixSeqAt_iff, isAffixSeqAt_iff, isAffixSeq_reverse_iff, flatten_revWordSeq,
    isSliceAt_reverse_iff hbe he]

lemma isTightAffixSeqAt_reverse_iff {p q Ω : List A} {isPre : Bool} {S : List (List A)}
    {b e : ℕ} (hbe : b ≤ e) (he : e ≤ Ω.length) :
    IsTightAffixSeqAt p.reverse q.reverse Ω.reverse (!isPre) (revWordSeq S)
        (Ω.length - e) (Ω.length - b) ↔
      IsTightAffixSeqAt p q Ω isPre S b e := by
  rw [isTightAffixSeqAt_iff, isTightAffixSeqAt_iff, isTightAffixSeq_reverse_iff,
    flatten_revWordSeq, isSliceAt_reverse_iff hbe he]

private lemma exists_minimal_tight_suf_ext {p q : List A} {Y : List (List A)} {w : List A}
    (hY : IsTightSufSeq p q Y) (hYw : IsSufSeq p q (Y ++ [w])) :
    ∀ k : ℕ, k ≤ w.length → k ≠ 0 →
      IsSufSeq p q (Y ++ [w.take k]) →
      ∃ w₀ : List A, w₀ ≠ [] ∧ w₀ <+: w ∧ IsTightSufSeq p q (Y ++ [w₀]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hk0 hYk
    by_cases htight : IsTightSufSeq p q (Y ++ [w.take k])
    · refine ⟨w.take k, ?_, List.take_prefix k w, htight⟩
      intro he
      have hw_ne : w ≠ [] := by simpa using hYw.get_ne_nil (j := Y.length) (by simp)
      have hlen_w : w.length > 0 := List.length_pos_of_ne_nil hw_ne
      have h0 : (w.take k).length = 0 := by rw [he, List.length_nil]
      rw [List.length_take_of_le hk] at h0
      exact hk0 h0
    · have hex : ∃ (j : ℕ) (hj : j < (Y ++ [w.take k]).length) (_hj0 : 1 ≤ j),
          ∃ i t, InPair p q t ∧
            IsSliceAt ((flipSufSeq p q ((Y ++ [w.take k]).take j)).flatten ++
              (Y ++ [w.take k])[j]) t i (i + t.length) ∧
            i < (flipSufSeq p q ((Y ++ [w.take k]).take j)).flatten.length ∧
            (flipSufSeq p q ((Y ++ [w.take k]).take j)).flatten.length < i + t.length ∧
            i + t.length < ((flipSufSeq p q ((Y ++ [w.take k]).take j)).flatten ++
              (Y ++ [w.take k])[j]).length := by
        rw [isTightSufSeq_iff] at htight
        by_contra hno
        apply htight
        refine ⟨hYk, fun j hj hj0 i t ht hs ho ↦ hno ⟨j, hj, hj0, i, t, ht, hs, ho⟩⟩
      obtain ⟨j, hj, hj0, i, t, ht, hslice, ho1, ho2, ho3⟩ := hex
      have hj_le : j ≤ Y.length := by simp at hj; omega
      rcases lt_or_eq_of_le hj_le with hj_lt | rfl
      · exfalso
        have htake_j : (Y ++ [w.take k]).take j = Y.take j := List.take_append_of_le_length hj_lt.le
        have hget_j : (Y ++ [w.take k])[j] = Y[j] := List.getElem_append_left hj_lt
        simp only [htake_j, hget_j] at hslice ho1 ho2 ho3
        exact hY.2 j hj_lt hj0 i t ht hslice ⟨ho1, ho2, ho3⟩
      · have htake_Y : (Y ++ [w.take k]).take Y.length = Y := by simp
        have hget_Y : (Y ++ [w.take k])[Y.length] = w.take k := by simp
        simp only [htake_Y, hget_Y] at hslice ho1 ho2 ho3
        set prefFlip := (flipSufSeq p q Y).flatten
        let k' := i + t.length - prefFlip.length
        have hk'_pos : 0 < k' := by omega
        have hk'_lt : k' < k := by
          have : (w.take k).length = k := List.length_take_of_le hk
          rw [List.length_append] at ho3
          omega
        have hk'_le : k' ≤ w.length := hk'_lt.le.trans hk
        have h_eq : (w.take k).take k' = w.take k' := by
          rw [List.take_take, Nat.min_eq_left hk'_lt.le]
        have hw_k' : w.take k' ≠ [] := by
          intro he
          have : (w.take k').length = 0 := by rw [he, List.length_nil]
          rw [List.length_take_of_le hk'_le] at this
          omega
        have h_suf_take : t <:+ prefFlip ++ w.take k' := by
          have htk_t : (prefFlip ++ w.take k).take (i + t.length) =
              (prefFlip ++ w.take k).take i ++ t := by
            have h1 := wordSlice_append_split (prefFlip ++ w.take k) (Nat.zero_le i)
              (Nat.le_add_right i t.length)
            simpa [wordSlice_zero_left, hslice.2.2] using h1.symm
          have htk_p : (prefFlip ++ w.take k).take (i + t.length) = prefFlip ++ w.take k' := by
            rw [List.take_append, List.take_of_length_le (by omega), h_eq]
          rw [htk_p] at htk_t
          exact ⟨(prefFlip ++ w.take k).take i, htk_t.symm⟩
        have h_snoc : IsSufSeq p q (Y ++ [w.take k']) := by
          refine hY.isSufSeq.snoc hw_k' ?_ ?_ ?_
          · have hlt := hYk.get_lt_length (by omega) (by simp)
            simp only [List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton] at hlt
            rw [List.length_take_of_le hk'_le]
            rw [List.length_take_of_le hk] at hlt
            omega
          · have hlen_t : t.length = p.length := ht.length_eq hY.isSufSeq.1
            have hlen_wk' : (w.take k').length = k' := List.length_take_of_le hk'_le
            have hpre_t : w.take k' <:+ t := by
              rcases h_suf_take with ⟨a, ha⟩
              have hlen_a : a.length + t.length = prefFlip.length + (w.take k').length := by
                have := congrArg List.length ha; simp only [List.length_append] at this; omega
              have hdrop := congrArg (List.drop prefFlip.length) ha
              rw [List.drop_left, List.drop_append, List.drop_of_length_le (by omega),
                List.nil_append] at hdrop
              exact ⟨t.take (prefFlip.length - a.length), by rw [← hdrop, List.take_append_drop]⟩
            rcases ht with rfl | rfl <;> [exact Or.inl hpre_t; exact Or.inr hpre_t]
          · rcases ht with rfl | rfl <;> [exact Or.inl h_suf_take; exact Or.inr h_suf_take]
        exact ih k' hk'_lt hk'_le hk'_pos.ne' h_snoc

/-- If `Y` is a tight `{p, q}`-suffix sequence and `Y ++ [w]` is a `{p, q}`-suffix sequence,
then some nonempty prefix `w₀` of `w` makes `Y ++ [w₀]` a **tight** `{p, q}`-suffix sequence. -/
lemma IsTightSufSeq.exists_tight_snoc_of_isSufSeq_snoc {p q : List A} {Y : List (List A)}
    {w : List A} (hY : IsTightSufSeq p q Y) (hYw : IsSufSeq p q (Y ++ [w])) :
    ∃ w₀ : List A, w₀ ≠ [] ∧ w₀ <+: w ∧ IsTightSufSeq p q (Y ++ [w₀]) := by
  have hw_ne : w ≠ [] := by simpa using hYw.get_ne_nil (j := Y.length) (by simp)
  exact exists_minimal_tight_suf_ext hY hYw w.length le_rfl
    (List.length_pos_of_ne_nil hw_ne).ne' (by simpa using hYw)

/-- Dual of `exists_tight_snoc_of_isSufSeq_snoc`: if `Z` is a tight `{p, q}`-prefix sequence and
`w :: Z` is a `{p, q}`-prefix sequence, then some nonempty suffix `w₀` of `w` makes `w₀ :: Z` a
**tight** `{p, q}`-prefix sequence. -/
lemma IsTightPreSeq.exists_tight_cons_of_isPreSeq_cons {p q : List A} {Z : List (List A)}
    {w : List A} (hZ : IsTightPreSeq p q Z) (hwZ : IsPreSeq p q (w :: Z)) :
    ∃ w₀ : List A, w₀ ≠ [] ∧ w₀ <:+ w ∧ IsTightPreSeq p q (w₀ :: Z) := by
  have hY : IsTightSufSeq p.reverse q.reverse (revWordSeq Z) :=
    isTightPreSeq_iff_isTightSufSeq_reverse.mp hZ
  have hYw : IsSufSeq p.reverse q.reverse (revWordSeq Z ++ [w.reverse]) := by
    rw [← revWordSeq_cons]
    exact isPreSeq_iff_isSufSeq_reverse.mp hwZ
  obtain ⟨w₀r, hw₀r_ne, hw₀r_pre, htight⟩ := hY.exists_tight_snoc_of_isSufSeq_snoc hYw
  refine ⟨w₀r.reverse, by simp [hw₀r_ne], List.reverse_prefix.mp (by simpa using hw₀r_pre), ?_⟩
  rw [isTightPreSeq_iff_isTightSufSeq_reverse, revWordSeq_cons, List.reverse_reverse]
  exact htight

end AffixSequences

section Coflipping

variable {A : Type*}

/-- Two positioned slices `[b₁, e₁)` with flip image `F₁` and `[b₂, e₂)` with flip image `F₂`
coflip (agree on their intersection `[max b₁ b₂, min e₁ e₂)`). Automatically holds when the slices
do not intersect. -/
def SlicesCoflip (b₁ e₁ : ℕ) (F₁ : List A) (b₂ e₂ : ℕ) (F₂ : List A) : Prop :=
  wordSlice F₁ (max b₁ b₂ - b₁) (min e₁ e₂ - b₁) =
    wordSlice F₂ (max b₁ b₂ - b₂) (min e₁ e₂ - b₂)

lemma slicesCoflip_def (b₁ e₁ : ℕ) (F₁ : List A) (b₂ e₂ : ℕ) (F₂ : List A) :
    SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂ =
      (wordSlice F₁ (max b₁ b₂ - b₁) (min e₁ e₂ - b₁) =
        wordSlice F₂ (max b₁ b₂ - b₂) (min e₁ e₂ - b₂)) := rfl

@[simp, grind =] lemma slicesCoflip_iff {b₁ e₁ : ℕ} {F₁ : List A} {b₂ e₂ : ℕ} {F₂ : List A} :
    SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂ ↔
      wordSlice F₁ (max b₁ b₂ - b₁) (min e₁ e₂ - b₁) =
        wordSlice F₂ (max b₁ b₂ - b₂) (min e₁ e₂ - b₂) := Iff.rfl

lemma SlicesCoflip.symm {b₁ e₁ : ℕ} {F₁ : List A} {b₂ e₂ : ℕ} {F₂ : List A}
    (h : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂) : SlicesCoflip b₂ e₂ F₂ b₁ e₁ F₁ := by
  rw [slicesCoflip_iff] at h ⊢
  rw [max_comm b₂ b₁, min_comm e₂ e₁]
  exact h.symm

lemma slicesCoflip_of_not_intersect {b₁ e₁ : ℕ} (F₁ : List A) {b₂ e₂ : ℕ} (F₂ : List A)
    (h : ¬ SliceIntersect b₁ e₁ b₂ e₂) : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂ := by
  rw [sliceIntersect_iff, not_lt] at h
  rw [slicesCoflip_iff, wordSlice_eq_take_drop, wordSlice_eq_take_drop,
    show min e₁ e₂ - b₁ - (max b₁ b₂ - b₁) = 0 by omega,
    show min e₁ e₂ - b₂ - (max b₁ b₂ - b₂) = 0 by omega, List.take_zero, List.take_zero]

lemma SlicesCoflip.eq_on_subinterval {b₁ e₁ : ℕ} {F₁ : List A} {b₂ e₂ : ℕ} {F₂ : List A}
    (h : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂) {b e : ℕ} (hb : b₁ ≤ b ∧ b₂ ≤ b)
    (hbe : b ≤ e) (he : e ≤ e₁ ∧ e ≤ e₂) :
    wordSlice F₁ (b - b₁) (e - b₁) = wordSlice F₂ (b - b₂) (e - b₂) := by
  rw [slicesCoflip_iff] at h
  have hmax : max b₁ b₂ ≤ b := max_le hb.1 hb.2
  have hmin : e ≤ min e₁ e₂ := le_min he.1 he.2
  have h1 : wordSlice F₁ (b - b₁) (e - b₁) =
      wordSlice (wordSlice F₁ (max b₁ b₂ - b₁) (min e₁ e₂ - b₁))
        (b - max b₁ b₂) (e - max b₁ b₂) := by
    rw [wordSlice_wordSlice (by omega)]; congr 1 <;> omega
  have h2 : wordSlice F₂ (b - b₂) (e - b₂) =
      wordSlice (wordSlice F₂ (max b₁ b₂ - b₂) (min e₁ e₂ - b₂))
        (b - max b₁ b₂) (e - max b₁ b₂) := by
    rw [wordSlice_wordSlice (by omega)]; congr 1 <;> omega
  rw [h1, h, ← h2]

lemma SlicesCoflip.eq_of_sliceInside {b₁ e₁ : ℕ} {F₁ : List A} {b₂ e₂ : ℕ} {F₂ : List A}
    (h : SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂) (hbe : b₁ ≤ e₁) (hF₁ : F₁.length = e₁ - b₁)
    (hin : SliceInside b₁ e₁ b₂ e₂) :
    F₁ = wordSlice F₂ (b₁ - b₂) (e₁ - b₂) := by
  rw [sliceInside_iff] at hin
  have heq := h.eq_on_subinterval ⟨le_rfl, hin.1⟩ hbe ⟨le_rfl, hin.2⟩
  simpa [wordSlice_zero_left, ← hF₁, List.take_length] using heq

lemma slicesCoflip_reverse_iff {L b₁ e₁ b₂ e₂ : ℕ} {F₁ F₂ : List A}
    (hb₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ L) (hb₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ L)
    (hF₁ : F₁.length = e₁ - b₁) (hF₂ : F₂.length = e₂ - b₂) :
    SlicesCoflip (L - e₁) (L - b₁) F₁.reverse (L - e₂) (L - b₂) F₂.reverse ↔
      SlicesCoflip b₁ e₁ F₁ b₂ e₂ F₂ := by
  rw [slicesCoflip_iff, slicesCoflip_iff]
  by_cases hinter : SliceIntersect b₁ e₁ b₂ e₂
  · rw [sliceIntersect_iff] at hinter
    have h1 : wordSlice F₁.reverse (max (L - e₁) (L - e₂) - (L - e₁))
        (min (L - b₁) (L - b₂) - (L - e₁)) =
        (wordSlice F₁ (max b₁ b₂ - b₁) (min e₁ e₂ - b₁)).reverse := by
      have hr := wordSlice_reverse F₁ (i := max b₁ b₂ - b₁) (j := min e₁ e₂ - b₁)
        (by omega) (by rw [hF₁]; omega)
      rw [hF₁] at hr
      rw [show e₁ - b₁ - (min e₁ e₂ - b₁) = e₁ - min e₁ e₂ by omega,
        show e₁ - b₁ - (max b₁ b₂ - b₁) = e₁ - max b₁ b₂ by omega] at hr
      rw [show max (L - e₁) (L - e₂) - (L - e₁) = e₁ - min e₁ e₂ by omega,
        show min (L - b₁) (L - b₂) - (L - e₁) = e₁ - max b₁ b₂ by omega]
      exact hr.symm
    have h2 : wordSlice F₂.reverse (max (L - e₁) (L - e₂) - (L - e₂))
        (min (L - b₁) (L - b₂) - (L - e₂)) =
        (wordSlice F₂ (max b₁ b₂ - b₂) (min e₁ e₂ - b₂)).reverse := by
      have hr := wordSlice_reverse F₂ (i := max b₁ b₂ - b₂) (j := min e₁ e₂ - b₂)
        (by omega) (by rw [hF₂]; omega)
      rw [hF₂] at hr
      rw [show e₂ - b₂ - (min e₁ e₂ - b₂) = e₂ - min e₁ e₂ by omega,
        show e₂ - b₂ - (max b₁ b₂ - b₂) = e₂ - max b₁ b₂ by omega] at hr
      rw [show max (L - e₁) (L - e₂) - (L - e₂) = e₂ - min e₁ e₂ by omega,
        show min (L - b₁) (L - b₂) - (L - e₂) = e₂ - max b₁ b₂ by omega]
      exact hr.symm
    rw [h1, h2, List.reverse_inj]
  · have hnot : ¬ SliceIntersect (L - e₁) (L - b₁) (L - e₂) (L - b₂) := by
      rw [sliceIntersect_iff] at hinter ⊢; omega
    have hA := slicesCoflip_of_not_intersect F₁.reverse F₂.reverse hnot
    have hB := slicesCoflip_of_not_intersect F₁ F₂ hinter
    rw [slicesCoflip_iff] at hA hB
    simp [hA, hB]

/-- Two positioned `{p, q}`-affixes `w₁` (at `[b₁, e₁)`) and `w₂` (at `[b₂, e₂)`) coflip when
their respective prefix/suffix flips agree on their intersection. -/
noncomputable def WordsCoflipAt (p q : List A) (isPre₁ : Bool) (w₁ : List A) (b₁ e₁ : ℕ)
    (isPre₂ : Bool) (w₂ : List A) (b₂ e₂ : ℕ) : Prop :=
  SlicesCoflip b₁ e₁ (if isPre₁ then pflp p q w₁ else sflp p q w₁)
    b₂ e₂ (if isPre₂ then pflp p q w₂ else sflp p q w₂)

lemma wordsCoflipAt_def (p q : List A) (isPre₁ : Bool) (w₁ : List A) (b₁ e₁ : ℕ)
    (isPre₂ : Bool) (w₂ : List A) (b₂ e₂ : ℕ) :
    WordsCoflipAt p q isPre₁ w₁ b₁ e₁ isPre₂ w₂ b₂ e₂ =
      SlicesCoflip b₁ e₁ (if isPre₁ then pflp p q w₁ else sflp p q w₁)
        b₂ e₂ (if isPre₂ then pflp p q w₂ else sflp p q w₂) := rfl

lemma WordsCoflipAt.symm {p q : List A} {isPre₁ : Bool} {w₁ : List A} {b₁ e₁ : ℕ}
    {isPre₂ : Bool} {w₂ : List A} {b₂ e₂ : ℕ}
    (h : WordsCoflipAt p q isPre₁ w₁ b₁ e₁ isPre₂ w₂ b₂ e₂) :
    WordsCoflipAt p q isPre₂ w₂ b₂ e₂ isPre₁ w₁ b₁ e₁ :=
  SlicesCoflip.symm h

lemma wordsCoflipAt_of_not_intersect (p q : List A) {isPre₁ : Bool} (w₁ : List A) {b₁ e₁ : ℕ}
    {isPre₂ : Bool} (w₂ : List A) {b₂ e₂ : ℕ} (h : ¬ SliceIntersect b₁ e₁ b₂ e₂) :
    WordsCoflipAt p q isPre₁ w₁ b₁ e₁ isPre₂ w₂ b₂ e₂ :=
  slicesCoflip_of_not_intersect _ _ h

lemma wordsCoflipAt_reverse_iff {p q : List A} {L : ℕ} {isPre₁ : Bool} {w₁ : List A} {b₁ e₁ : ℕ}
    {isPre₂ : Bool} {w₂ : List A} {b₂ e₂ : ℕ}
    (hpq : p.length = q.length) (hb₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ L) (hb₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ L)
    (hw₁ : w₁.length = e₁ - b₁) (hw₂ : w₂.length = e₂ - b₂) :
    WordsCoflipAt p.reverse q.reverse (!isPre₁) w₁.reverse (L - e₁) (L - b₁)
        (!isPre₂) w₂.reverse (L - e₂) (L - b₂) ↔
      WordsCoflipAt p q isPre₁ w₁ b₁ e₁ isPre₂ w₂ b₂ e₂ := by
  rw [wordsCoflipAt_def, wordsCoflipAt_def]
  have hrev1 : (if (!isPre₁) = true then pflp p.reverse q.reverse w₁.reverse else
      sflp p.reverse q.reverse w₁.reverse) =
      (if isPre₁ = true then pflp p q w₁ else sflp p q w₁).reverse := by
    cases isPre₁ <;> simp
  have hrev2 : (if (!isPre₂) = true then pflp p.reverse q.reverse w₂.reverse else
      sflp p.reverse q.reverse w₂.reverse) =
      (if isPre₂ = true then pflp p q w₂ else sflp p q w₂).reverse := by
    cases isPre₂ <;> simp
  rw [hrev1, hrev2]
  refine slicesCoflip_reverse_iff hb₁ he₁ hb₂ he₂ ?_ ?_
  · cases isPre₁ <;> simp [length_sflp hpq, length_pflp hpq, hw₁]
  · cases isPre₂ <;> simp [length_sflp hpq, length_pflp hpq, hw₂]

private lemma inPair_coflip_of_le {p q Ω t₁ t₂ : List A} (hc : IsCompatible p q)
    {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    (ht₁ : InPair p q t₁) (hs₁ : IsSliceAt Ω t₁ b₁ (b₁ + t₁.length))
    (ht₂ : InPair p q t₂) (hs₂ : IsSliceAt Ω t₂ b₂ (b₂ + t₂.length)) :
    SlicesCoflip b₁ (b₁ + t₁.length) (flp p q t₁) b₂ (b₂ + t₂.length) (flp p q t₂) := by
  have hpq : p.length = q.length := hc.length_eq
  by_cases hinter : SliceIntersect b₁ (b₁ + t₁.length) b₂ (b₂ + t₂.length)
  · rw [sliceIntersect_iff] at hinter
    have hlen₁ : t₁.length = p.length := ht₁.length_eq hpq
    have hlen₂ : t₂.length = p.length := ht₂.length_eq hpq
    have hmin : min (b₁ + t₁.length) (b₂ + t₂.length) = b₁ + t₁.length := by omega
    have hu_def : wordSlice Ω b₂ (b₁ + t₁.length) = wordSlice t₁ (b₂ - b₁) t₁.length := by
      have h1 : wordSlice t₁ (b₂ - b₁) t₁.length =
          wordSlice (wordSlice Ω b₁ (b₁ + t₁.length)) (b₂ - b₁) (b₁ + t₁.length - b₁) := by
        rw [hs₁.2.2, show b₁ + t₁.length - b₁ = t₁.length by omega]
      rw [h1, wordSlice_wordSlice (by omega)]; congr 1 <;> omega
    have hu_def2 : wordSlice Ω b₂ (b₁ + t₁.length) = wordSlice t₂ 0 (b₁ + t₁.length - b₂) := by
      have h1 : wordSlice t₂ 0 (b₁ + t₁.length - b₂) =
          wordSlice (wordSlice Ω b₂ (b₂ + t₂.length)) 0 (b₁ + t₁.length - b₂) := by
        rw [hs₂.2.2]
      rw [h1, wordSlice_wordSlice (by omega)]; congr 1; omega
    have hu_eq : wordSlice t₁ (b₂ - b₁) t₁.length = wordSlice t₂ 0 (b₁ + t₁.length - b₂) :=
      hu_def.symm.trans hu_def2
    set u := wordSlice t₁ (b₂ - b₁) t₁.length
    have hlen_u : u.length = b₁ + t₁.length - b₂ := by
      rw [length_wordSlice_of_le t₁ le_rfl]; omega
    have hu_suf : u <:+ t₁ := by
      have := take_append_wordSlice_append_drop t₁ (i := b₂ - b₁) (j := t₁.length) (by omega)
      rw [List.drop_length, List.append_nil] at this
      exact ⟨t₁.take (b₂ - b₁), this⟩
    have hu_pre : u <+: t₂ := by
      rw [hu_eq, wordSlice_zero_left]; exact List.take_prefix _ _
    obtain ⟨bt₁, hbt₁⟩ := inPair_iff_exists_pickPair.mp ht₁
    obtain ⟨bt₂, hbt₂⟩ := inPair_iff_exists_pickPair.mp ht₂
    have hu_b : IsAnyBorder p q u := isAnyBorder_iff_exists_pickPair.mpr
      ⟨bt₁, bt₂, hbt₁ ▸ hu_suf, hbt₂ ▸ hu_pre⟩
    have htwo := hc.isTwoWayBorder hu_b
    rw [slicesCoflip_iff, max_eq_right hb, hmin, show b₂ - b₂ = 0 by omega]
    have htake_u : wordSlice (flp p q t₂) 0 (b₁ + t₁.length - b₂) = pflp p q u := by
      rw [wordSlice_zero_left, flp_def,
        pflp_of_isPrefix_pickPair (u := u) (b := bt₂) (hbt₂ ▸ hu_pre),
        pflp_of_isPrefix_pickPair (u := t₂) (b := bt₂) (hbt₂ ▸ List.prefix_rfl), List.take_take,
        Nat.min_eq_left (by omega), hlen_u]
    have hdrop_u : wordSlice (flp p q t₁) (b₂ - b₁) (b₁ + t₁.length - b₁) = sflp p q u := by
      have hf_len : (flp p q t₁).length = t₁.length := length_flp hpq
      rw [show b₁ + t₁.length - b₁ = t₁.length by omega, wordSlice_eq_take_drop,
        show t₁.length - (b₂ - b₁) = u.length by omega,
        List.take_of_length_le (by rw [List.length_drop, hf_len]; omega),
        (hc.isTwoWayBorder (inPair_isAnyBorder ht₁)).flp_eq_sflp,
        sflp_of_isSuffix_pickPair (u := u) (b := bt₁) (hbt₁ ▸ hu_suf),
        sflp_of_isSuffix_pickPair (u := t₁) (b := bt₁) (hbt₁ ▸ List.suffix_rfl), List.drop_drop,
        show (pickPair p q !bt₁).length - t₁.length + (b₂ - b₁) =
          (pickPair p q !bt₁).length - u.length by rw [length_pickPair hpq]; omega]
    rw [hdrop_u, htake_u, htwo.2.symm]
  · exact slicesCoflip_of_not_intersect _ _ hinter

/-- When `{p, q}` is compatible, any two occurrences `t₁, t₂ ∈ {p, q}` inside `Ω` coflip. -/
lemma IsCompatible.inPair_coflip {p q Ω t₁ t₂ : List A} (hc : IsCompatible p q)
    {b₁ b₂ : ℕ} {isPre₁ isPre₂ : Bool}
    (ht₁ : InPair p q t₁) (hs₁ : IsSliceAt Ω t₁ b₁ (b₁ + t₁.length))
    (ht₂ : InPair p q t₂) (hs₂ : IsSliceAt Ω t₂ b₂ (b₂ + t₂.length)) :
    WordsCoflipAt p q isPre₁ t₁ b₁ (b₁ + t₁.length) isPre₂ t₂ b₂ (b₂ + t₂.length) := by
  have hflip_eq : ∀ (isPre : Bool) t, InPair p q t →
      (if isPre then pflp p q t else sflp p q t) = flp p q t := by
    intro isPre t ht
    have htb := hc.isTwoWayBorder (inPair_isAnyBorder ht)
    cases isPre <;> simp [flp_def, htb.2]
  rw [wordsCoflipAt_def, hflip_eq isPre₁ t₁ ht₁, hflip_eq isPre₂ t₂ ht₂]
  rcases le_total b₁ b₂ with hb | hb
  · exact inPair_coflip_of_le hc hb ht₁ hs₁ ht₂ hs₂
  · exact (inPair_coflip_of_le hc hb ht₂ hs₂ ht₁ hs₁).symm

/-- Two positioned `{p, q}`-affix sequences `S₁` at `[b₁, e₁)` and `S₂` at `[b₂, e₂)` coflip when
their flip concatenations agree on their intersection. -/
noncomputable def AffixSeqsCoflip (p q : List A) (isPre₁ : Bool) (S₁ : List (List A))
    (b₁ e₁ : ℕ) (isPre₂ : Bool) (S₂ : List (List A)) (b₂ e₂ : ℕ) : Prop :=
  SlicesCoflip b₁ e₁ (flipAffixSeq p q isPre₁ S₁).flatten
    b₂ e₂ (flipAffixSeq p q isPre₂ S₂).flatten

lemma affixSeqsCoflip_def (p q : List A) (isPre₁ : Bool) (S₁ : List (List A)) (b₁ e₁ : ℕ)
    (isPre₂ : Bool) (S₂ : List (List A)) (b₂ e₂ : ℕ) :
    AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ =
      SlicesCoflip b₁ e₁ (flipAffixSeq p q isPre₁ S₁).flatten
        b₂ e₂ (flipAffixSeq p q isPre₂ S₂).flatten := rfl

lemma AffixSeqsCoflip.symm {p q : List A} {isPre₁ : Bool} {S₁ : List (List A)} {b₁ e₁ : ℕ}
    {isPre₂ : Bool} {S₂ : List (List A)} {b₂ e₂ : ℕ}
    (h : AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂) :
    AffixSeqsCoflip p q isPre₂ S₂ b₂ e₂ isPre₁ S₁ b₁ e₁ :=
  SlicesCoflip.symm h

lemma affixSeqsCoflip_of_not_intersect (p q : List A) {isPre₁ : Bool} (S₁ : List (List A))
    {b₁ e₁ : ℕ} {isPre₂ : Bool} (S₂ : List (List A)) {b₂ e₂ : ℕ}
    (h : ¬ SliceIntersect b₁ e₁ b₂ e₂) :
    AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ :=
  slicesCoflip_of_not_intersect _ _ h

lemma affixSeqsCoflip_reverse_iff {p q : List A} {L : ℕ} {isPre₁ : Bool} {S₁ : List (List A)}
    {b₁ e₁ : ℕ} {isPre₂ : Bool} {S₂ : List (List A)} {b₂ e₂ : ℕ}
    (hpq : p.length = q.length) (hb₁ : b₁ ≤ e₁) (he₁ : e₁ ≤ L) (hb₂ : b₂ ≤ e₂) (he₂ : e₂ ≤ L)
    (hF₁ : S₁.flatten.length = e₁ - b₁) (hF₂ : S₂.flatten.length = e₂ - b₂) :
    AffixSeqsCoflip p.reverse q.reverse (!isPre₁) (revWordSeq S₁) (L - e₁) (L - b₁)
        (!isPre₂) (revWordSeq S₂) (L - e₂) (L - b₂) ↔
      AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ := by
  rw [affixSeqsCoflip_def, affixSeqsCoflip_def, ← flipAffixSeq_reverse, ← flipAffixSeq_reverse,
    flatten_revWordSeq, flatten_revWordSeq]
  exact slicesCoflip_reverse_iff hb₁ he₁ hb₂ he₂
    (by rw [length_flatten_flipAffixSeq hpq, hF₁])
    (by rw [length_flatten_flipAffixSeq hpq, hF₂])

/-- A word `Ω` allows coflips if every pair of `{p, q}`-affix sequences inside `Ω` coflips. -/
def AllowsCoflips (p q Ω : List A) : Prop :=
  ∀ isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂,
    IsAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁ →
    IsAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂ →
    AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂

lemma allowsCoflips_def (p q Ω : List A) :
    AllowsCoflips p q Ω =
      ∀ isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂,
        IsAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁ →
        IsAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂ →
        AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ := rfl

/-- A word `Ω` allows tight coflips if every pair of tight `{p, q}`-affix sequences inside `Ω`
coflips. -/
def AllowsTightCoflips (p q Ω : List A) : Prop :=
  ∀ isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂,
    IsTightAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁ →
    IsTightAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂ →
    AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂

lemma allowsTightCoflips_def (p q Ω : List A) :
    AllowsTightCoflips p q Ω =
      ∀ isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂,
        IsTightAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁ →
        IsTightAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂ →
        AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ := rfl

lemma AllowsCoflips.allowsTightCoflips {p q Ω : List A} (h : AllowsCoflips p q Ω) :
    AllowsTightCoflips p q Ω :=
  fun isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁ h₂ ↦
    h isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁.isAffixSeqAt h₂.isAffixSeqAt

lemma AllowsCoflips.reverse {p q Ω : List A} (h : AllowsCoflips p q Ω) :
    AllowsCoflips p.reverse q.reverse Ω.reverse := by
  intro isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁ h₂
  have hpq : p.length = q.length := by simpa using h₁.1.length_eq
  have hb₁ : b₁ ≤ e₁ := h₁.2.1
  have he₁ : e₁ ≤ Ω.length := by simpa using h₁.2.2.1
  have hb₂ : b₂ ≤ e₂ := h₂.2.1
  have he₂ : e₂ ≤ Ω.length := by simpa using h₂.2.2.1
  have h1' := (isAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := Ω.reverse)
    hb₁ h₁.2.2.1).mpr h₁
  have h2' := (isAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := Ω.reverse)
    hb₂ h₂.2.2.1).mpr h₂
  simp only [List.reverse_reverse, List.length_reverse] at h1' h2'
  have hres := h (!isPre₁) (revWordSeq S₁) (Ω.length - e₁) (Ω.length - b₁)
    (!isPre₂) (revWordSeq S₂) (Ω.length - e₂) (Ω.length - b₂) h1' h2'
  have heq := (affixSeqsCoflip_reverse_iff (L := Ω.length) (p := p.reverse) (q := q.reverse)
    (isPre₁ := isPre₁) (isPre₂ := isPre₂) (by simp [hpq])
    hb₁ he₁ hb₂ he₂ h₁.2.length_eq h₂.2.length_eq).mp
  exact heq (by simpa [show Ω.length - (Ω.length - e₁) = e₁ by omega,
    show Ω.length - (Ω.length - b₁) = b₁ by omega,
    show Ω.length - (Ω.length - e₂) = e₂ by omega,
    show Ω.length - (Ω.length - b₂) = b₂ by omega] using hres)

lemma allowsCoflips_reverse_iff {p q Ω : List A} :
    AllowsCoflips p.reverse q.reverse Ω.reverse ↔ AllowsCoflips p q Ω :=
  ⟨fun h ↦ by simpa using h.reverse, AllowsCoflips.reverse⟩

lemma AllowsTightCoflips.reverse {p q Ω : List A} (h : AllowsTightCoflips p q Ω) :
    AllowsTightCoflips p.reverse q.reverse Ω.reverse := by
  intro isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ h₁ h₂
  have hpq : p.length = q.length := by simpa using h₁.1.isAffixSeq.length_eq
  have hb₁ : b₁ ≤ e₁ := h₁.2.1
  have he₁ : e₁ ≤ Ω.length := by simpa using h₁.2.2.1
  have hb₂ : b₂ ≤ e₂ := h₂.2.1
  have he₂ : e₂ ≤ Ω.length := by simpa using h₂.2.2.1
  have h1' := (isTightAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := Ω.reverse)
    hb₁ h₁.2.2.1).mpr h₁
  have h2' := (isTightAffixSeqAt_reverse_iff (p := p.reverse) (q := q.reverse) (Ω := Ω.reverse)
    hb₂ h₂.2.2.1).mpr h₂
  simp only [List.reverse_reverse, List.length_reverse] at h1' h2'
  have hres := h (!isPre₁) (revWordSeq S₁) (Ω.length - e₁) (Ω.length - b₁)
    (!isPre₂) (revWordSeq S₂) (Ω.length - e₂) (Ω.length - b₂) h1' h2'
  have heq := (affixSeqsCoflip_reverse_iff (L := Ω.length) (p := p.reverse) (q := q.reverse)
    (isPre₁ := isPre₁) (isPre₂ := isPre₂) (by simp [hpq])
    hb₁ he₁ hb₂ he₂ h₁.2.length_eq h₂.2.length_eq).mp
  exact heq (by simpa [show Ω.length - (Ω.length - e₁) = e₁ by omega,
    show Ω.length - (Ω.length - b₁) = b₁ by omega,
    show Ω.length - (Ω.length - e₂) = e₂ by omega,
    show Ω.length - (Ω.length - b₂) = b₂ by omega] using hres)

lemma allowsTightCoflips_reverse_iff {p q Ω : List A} :
    AllowsTightCoflips p.reverse q.reverse Ω.reverse ↔ AllowsTightCoflips p q Ω :=
  ⟨fun h ↦ by simpa using h.reverse, AllowsTightCoflips.reverse⟩

end Coflipping

end Papers.arxiv_2610_31967
