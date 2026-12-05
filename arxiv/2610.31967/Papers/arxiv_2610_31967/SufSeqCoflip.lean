module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.AffixCoflip
import Mathlib.Data.List.Infix

/-!
# Coflipping of `{p, q}`-Suffix and `{p, q}`-Prefix Sequences

This module formalizes positioned element boundaries inside an ambient word `Ω`, the bridge
between elementwise and sequence-level coflipping, the coflipping theorem for pairs of
`{p, q}`-suffix sequences (`lem-SufSeqsCoflip`) and its right-to-left prefix-sequence dual, and
coflipping of a suffix-sequence entry contained inside a `{p, q}`-prefix (`lem-coflipIfInside`)
and its dual from Section 6 of Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.affixElemStart`, `Papers.arxiv_2610_31967.affixElemEnd`: 0-based
  ambient start and end positions of the `k`-th entry of a positioned word sequence inside `Ω`.
- `Papers.arxiv_2610_31967.affixSeqsCoflip_of_elems_coflip`,
  `Papers.arxiv_2610_31967.AffixSeqsCoflip.elems_coflip`: equivalence between sequence-level
  and elementwise coflipping.
- `Papers.arxiv_2610_31967.SliceBeforeOverlap`: strict-left half-open interval overlap
  (`b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂`, i.e. "`w₁` is before and overlaps `w₂`").
- `Papers.arxiv_2610_31967.sufSeqs_coflip`, `Papers.arxiv_2610_31967.preSeqs_coflip`:
  `lem-SufSeqsCoflip` and its right-to-left `{p, q}`-prefix-sequence dual.
- `Papers.arxiv_2610_31967.coflip_of_elem_inside_prefix`,
  `Papers.arxiv_2610_31967.coflip_of_elem_inside_suffix`: `lem-coflipIfInside` and its dual.

## Source correspondence

- `lem-SufSeqsCoflip` (`WS-arxiv-2026-10-22.tex`, lines 4659–4789) ->
  `Papers.arxiv_2610_31967.sufSeqs_coflip`, `Papers.arxiv_2610_31967.preSeqs_coflip`
- `lem-coflipIfInside` (`WS-arxiv-2026-10-22.tex`, lines 4804–4825) ->
  `Papers.arxiv_2610_31967.coflip_of_elem_inside_prefix`,
  `Papers.arxiv_2610_31967.coflip_of_elem_inside_suffix`

## Formalization Notes

None. Note that under word reversal, "`w₁` begins strictly before and overlaps `w₂`"
(`b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂`) dualizes to "`w₂^R` overlaps `w₁^R` and `w₁^R` ends strictly
after `w₂^R`" (`SliceOverlap b₁' e₁' b₂' e₂' ∧ e₁' < e₂'`), as captured by
`sliceBeforeOverlap_reverse_iff` and `preSeqs_coflip`.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section AffixElemPositions

variable {A : Type*}

private lemma sufSeqElemStart_cons_succ (w : List A) (ws : List (List A)) (k : ℕ) :
    sufSeqElemStart (w :: ws) (k + 1) = w.length + sufSeqElemStart ws k := by
  rw [sufSeqElemStart_def, sufSeqElemStart_def, List.take_succ_cons, List.flatten_cons,
    List.length_append]

private lemma sufSeqElemEnd_cons_succ (w : List A) (ws : List (List A)) (k : ℕ) :
    sufSeqElemEnd (w :: ws) (k + 1) = w.length + sufSeqElemEnd ws k :=
  sufSeqElemStart_cons_succ w ws (k + 1)

/-- 0-based start index `b + sufSeqElemStart S k` of the `k`-th entry of `S` when `S.flatten`
begins at index `b` inside an ambient word `Ω`. -/
def affixElemStart (b : ℕ) (S : List (List A)) (k : ℕ) : ℕ := b + sufSeqElemStart S k

/-- 0-based end index `b + sufSeqElemEnd S k` of the `k`-th entry of `S` when `S.flatten`
begins at index `b` inside an ambient word `Ω`. -/
def affixElemEnd (b : ℕ) (S : List (List A)) (k : ℕ) : ℕ := b + sufSeqElemEnd S k

lemma affixElemStart_def (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemStart b S k = b + sufSeqElemStart S k := rfl

lemma affixElemEnd_def (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemEnd b S k = b + sufSeqElemEnd S k := rfl

@[simp, grind =] lemma affixElemStart_zero (b : ℕ) (S : List (List A)) :
    affixElemStart b S 0 = b := by
  simp [affixElemStart_def]

@[simp, grind =] lemma affixElemStart_nil (b k : ℕ) :
    affixElemStart b ([] : List (List A)) k = b := by
  simp [affixElemStart_def]

@[simp, grind =] lemma affixElemEnd_nil (b k : ℕ) :
    affixElemEnd b ([] : List (List A)) k = b := by
  simp [affixElemEnd_def]

@[simp, grind =] lemma affixElemStart_succ (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemStart b S (k + 1) = affixElemEnd b S k := rfl

@[simp, grind =] lemma affixElemEnd_eq_add {b : ℕ} {S : List (List A)} {k : ℕ}
    (hk : k < S.length) :
    affixElemEnd b S k = affixElemStart b S k + S[k].length := by
  rw [affixElemEnd_def, affixElemStart_def, sufSeqElemEnd_eq_add hk, Nat.add_assoc]

lemma le_affixElemStart (b : ℕ) (S : List (List A)) (k : ℕ) :
    b ≤ affixElemStart b S k := Nat.le_add_right _ _

lemma affixElemStart_le_end (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemStart b S k ≤ affixElemEnd b S k :=
  Nat.add_le_add_left (sufSeqElemStart_le_end S k) b

lemma affixElemStart_mono {b : ℕ} {S : List (List A)} {i j : ℕ} (h : i ≤ j) :
    affixElemStart b S i ≤ affixElemStart b S j :=
  Nat.add_le_add_left (sufSeqElemStart_mono h) b

lemma affixElemEnd_mono {b : ℕ} {S : List (List A)} {i j : ℕ} (h : i ≤ j) :
    affixElemEnd b S i ≤ affixElemEnd b S j := by
  rw [← affixElemStart_succ, ← affixElemStart_succ]
  exact affixElemStart_mono (Nat.add_le_add_right h 1)

lemma affixElemEnd_le {Ω : List A} {S : List (List A)} {b e : ℕ}
    (h : IsSliceAt Ω S.flatten b e) (k : ℕ) :
    affixElemEnd b S k ≤ e := by
  rw [affixElemEnd_def, h.end_eq]
  exact Nat.add_le_add_left (sufSeqElemEnd_le_flatten S k) b

lemma isSliceAt_affixElem {Ω : List A} {S : List (List A)} {b e k : ℕ}
    (h : IsSliceAt Ω S.flatten b e) (hk : k < S.length) :
    IsSliceAt Ω S[k] (affixElemStart b S k) (affixElemEnd b S k) := by
  have hs := isSliceAt_sufSeqElem S hk
  have he_le : b + sufSeqElemEnd S k ≤ e := by simpa [affixElemEnd_def] using affixElemEnd_le h k
  refine ⟨affixElemStart_le_end b S k, (affixElemEnd_le h k).trans h.2.1, ?_⟩
  rw [affixElemStart_def, affixElemEnd_def, ← wordSlice_wordSlice he_le, h.2.2, hs.2.2]

private lemma sufSeqElemStart_flipPreSeq {p q : List A} (hpq : p.length = q.length)
    (S : List (List A)) (k : ℕ) :
    sufSeqElemStart (flipPreSeq p q S) k = sufSeqElemStart S k := by
  rw [sufSeqElemStart_def, sufSeqElemStart_def, flipPreSeq_take, length_flatten_flipPreSeq hpq]

private lemma sufSeqElemStart_flipAffixSeq {p q : List A} (hpq : p.length = q.length)
    (isPre : Bool) (S : List (List A)) (k : ℕ) :
    sufSeqElemStart (flipAffixSeq p q isPre S) k = sufSeqElemStart S k := by
  cases isPre
  · exact sufSeqElemStart_flipSufSeq hpq S k
  · exact sufSeqElemStart_flipPreSeq hpq S k

private lemma sufSeqElemEnd_flipAffixSeq {p q : List A} (hpq : p.length = q.length)
    (isPre : Bool) (S : List (List A)) (k : ℕ) :
    sufSeqElemEnd (flipAffixSeq p q isPre S) k = sufSeqElemEnd S k :=
  sufSeqElemStart_flipAffixSeq hpq isPre S (k + 1)

@[simp, grind =] lemma affixElemStart_flipSufSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemStart b (flipSufSeq p q S) k = affixElemStart b S k := by
  rw [affixElemStart_def, affixElemStart_def, sufSeqElemStart_flipSufSeq hpq]

@[simp, grind =] lemma affixElemEnd_flipSufSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemEnd b (flipSufSeq p q S) k = affixElemEnd b S k :=
  affixElemStart_flipSufSeq hpq b S (k + 1)

@[simp, grind =] lemma affixElemStart_flipPreSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemStart b (flipPreSeq p q S) k = affixElemStart b S k := by
  rw [affixElemStart_def, affixElemStart_def, sufSeqElemStart_flipPreSeq hpq]

@[simp, grind =] lemma affixElemEnd_flipPreSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (S : List (List A)) (k : ℕ) :
    affixElemEnd b (flipPreSeq p q S) k = affixElemEnd b S k :=
  affixElemStart_flipPreSeq hpq b S (k + 1)

@[simp, grind =] lemma affixElemStart_flipAffixSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (isPre : Bool) (S : List (List A)) (k : ℕ) :
    affixElemStart b (flipAffixSeq p q isPre S) k = affixElemStart b S k := by
  rw [affixElemStart_def, affixElemStart_def, sufSeqElemStart_flipAffixSeq hpq]

@[simp, grind =] lemma affixElemEnd_flipAffixSeq {p q : List A} (hpq : p.length = q.length)
    (b : ℕ) (isPre : Bool) (S : List (List A)) (k : ℕ) :
    affixElemEnd b (flipAffixSeq p q isPre S) k = affixElemEnd b S k :=
  affixElemStart_flipAffixSeq hpq b isPre S (k + 1)

lemma affixElemStart_revWordSeq {Ω : List A} {S : List (List A)} {b e k : ℕ}
    (h : IsSliceAt Ω S.flatten b e) (hk : k < S.length) :
    affixElemStart (Ω.length - e) (revWordSeq S) (S.length - 1 - k) =
      Ω.length - affixElemEnd b S k := by
  rw [affixElemStart_def, sufSeqElemStart_def, revWordSeq_take,
    show S.length - (S.length - 1 - k) = k + 1 by omega, flatten_revWordSeq, List.length_reverse]
  have hsp : (S.take (k + 1)).flatten ++ (S.drop (k + 1)).flatten = S.flatten := by
    rw [← List.flatten_append, List.take_append_drop]
  have hlen : sufSeqElemEnd S k + (S.drop (k + 1)).flatten.length = S.flatten.length := by
    rw [sufSeqElemEnd_def, ← List.length_append, hsp]
  have he : e = b + S.flatten.length := h.end_eq
  have he_le : e ≤ Ω.length := h.2.1
  rw [affixElemEnd_def]
  omega

lemma affixElemEnd_revWordSeq {Ω : List A} {S : List (List A)} {b e k : ℕ}
    (h : IsSliceAt Ω S.flatten b e) (hk : k < S.length) :
    affixElemEnd (Ω.length - e) (revWordSeq S) (S.length - 1 - k) =
      Ω.length - affixElemStart b S k := by
  have hk' : S.length - 1 - k < (revWordSeq S).length := by rw [length_revWordSeq]; omega
  rw [affixElemEnd_eq_add hk', affixElemStart_revWordSeq h hk, getElem_revWordSeq (by omega)]
  simp only [show S.length - 1 - (S.length - 1 - k) = k by omega, List.length_reverse]
  have hend_le : affixElemEnd b S k ≤ Ω.length := (affixElemEnd_le h k).trans h.2.1
  rw [affixElemEnd_eq_add hk] at hend_le ⊢
  omega

end AffixElemPositions

section ElementSequenceCoflipBridge

variable {A : Type*}

private lemma length_flipAffixSeq (p q : List A) (isPre : Bool) (S : List (List A)) :
    (flipAffixSeq p q isPre S).length = S.length := by
  cases isPre <;> simp

private lemma getElem_flipAffixSeq (p q : List A) (isPre : Bool) (S : List (List A))
    {i : ℕ} (hi : i < S.length) :
    (flipAffixSeq p q isPre S)[i]'(by rw [length_flipAffixSeq]; exact hi) =
      if isPre then pflp p q S[i] else sflp p q S[i] := by
  cases isPre <;> simp [flipSufSeq_def, flipPreSeq_def]

private lemma exists_sufSeqElem_of_lt_flatten (S : List (List A)) {m : ℕ}
    (hm : m < S.flatten.length) :
    ∃ i : ℕ, ∃ _ : i < S.length, sufSeqElemStart S i ≤ m ∧ m < sufSeqElemEnd S i := by
  induction S generalizing m with
  | nil => simp at hm
  | cons w ws ih =>
    simp only [List.flatten_cons, List.length_append] at hm
    by_cases hmw : m < w.length
    · refine ⟨0, by simp, by simp, ?_⟩
      simpa [sufSeqElemEnd_eq_add (Y := w :: ws) (k := 0) (by simp)] using hmw
    · obtain ⟨i, hi, hs, he⟩ := ih (m := m - w.length) (by omega)
      refine ⟨i + 1, Nat.succ_lt_succ hi, ?_, ?_⟩
      · rw [sufSeqElemStart_cons_succ]; omega
      · rw [sufSeqElemEnd_cons_succ]; omega

private lemma getElem_wordSlice (w : List A) {a b k : ℕ} (hb : b ≤ w.length) (hk : k < b - a) :
    (wordSlice w a b)[k]'(by rw [length_wordSlice_of_le w hb]; exact hk) =
      w[a + k]'(by omega) := by
  simp [wordSlice_def]

private lemma slicesCoflip_elem_of_seq {S₁ F₁ S₂ F₂ : List (List A)} {b₁ e₁ b₂ e₂ i j : ℕ}
    (h : SlicesCoflip b₁ e₁ F₁.flatten b₂ e₂ F₂.flatten)
    (hF₁_st : sufSeqElemStart F₁ i = sufSeqElemStart S₁ i)
    (hF₁_en : sufSeqElemEnd F₁ i = sufSeqElemEnd S₁ i)
    (hF₂_st : sufSeqElemStart F₂ j = sufSeqElemStart S₂ j)
    (hF₂_en : sufSeqElemEnd F₂ j = sufSeqElemEnd S₂ j)
    (hiF : i < F₁.length) (hjF : j < F₂.length)
    (he₁ : affixElemEnd b₁ S₁ i ≤ e₁) (he₂ : affixElemEnd b₂ S₂ j ≤ e₂) :
    SlicesCoflip (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i) F₁[i]
      (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j) F₂[j] := by
  by_cases hinter : SliceIntersect (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i)
      (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j)
  · rw [sliceIntersect_iff] at hinter
    rw [slicesCoflip_iff]
    have hsl₁ := (isSliceAt_sufSeqElem F₁ hiF).2.2
    have hsl₂ := (isSliceAt_sufSeqElem F₂ hjF).2.2
    rw [hF₁_st, hF₁_en] at hsl₁
    rw [hF₂_st, hF₂_en] at hsl₂
    have hle₁ := sufSeqElemStart_le_end S₁ i
    have hle₂ := sufSeqElemStart_le_end S₂ j
    simp only [affixElemStart_def, affixElemEnd_def] at hinter he₁ he₂ ⊢
    have hsub := h.eq_on_subinterval
      (b := max (b₁ + sufSeqElemStart S₁ i) (b₂ + sufSeqElemStart S₂ j))
      (e := min (b₁ + sufSeqElemEnd S₁ i) (b₂ + sufSeqElemEnd S₂ j))
      ⟨by omega, by omega⟩ hinter.le ⟨by omega, by omega⟩
    rw [← hsl₁, ← hsl₂, wordSlice_wordSlice (by omega), wordSlice_wordSlice (by omega)]
    convert hsub using 2 <;> omega
  · exact slicesCoflip_of_not_intersect F₁[i] F₂[j] hinter

private lemma slicesCoflip_seq_of_elems {S₁ F₁ S₂ F₂ : List (List A)} {b₁ e₁ b₂ e₂ : ℕ}
    (hlen₁ : F₁.length = S₁.length) (hlen₂ : F₂.length = S₂.length)
    (he₁ : e₁ = b₁ + S₁.flatten.length) (he₂ : e₂ = b₂ + S₂.flatten.length)
    (hflat₁ : F₁.flatten.length = S₁.flatten.length)
    (hflat₂ : F₂.flatten.length = S₂.flatten.length)
    (hF₁_st : ∀ i, sufSeqElemStart F₁ i = sufSeqElemStart S₁ i)
    (hF₁_en : ∀ i, sufSeqElemEnd F₁ i = sufSeqElemEnd S₁ i)
    (hF₂_st : ∀ j, sufSeqElemStart F₂ j = sufSeqElemStart S₂ j)
    (hF₂_en : ∀ j, sufSeqElemEnd F₂ j = sufSeqElemEnd S₂ j)
    (helems : ∀ (i j : ℕ) (hi : i < S₁.length) (hj : j < S₂.length),
      SlicesCoflip (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i) (F₁[i]'(hlen₁ ▸ hi))
        (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j) (F₂[j]'(hlen₂ ▸ hj))) :
    SlicesCoflip b₁ e₁ F₁.flatten b₂ e₂ F₂.flatten := by
  by_cases hinter : SliceIntersect b₁ e₁ b₂ e₂
  · rw [sliceIntersect_iff] at hinter
    rw [slicesCoflip_iff]
    have hwl₁ : (wordSlice F₁.flatten (max b₁ b₂ - b₁) (min e₁ e₂ - b₁)).length =
        min e₁ e₂ - max b₁ b₂ := by
      rw [length_wordSlice_of_le _ (by omega)]; omega
    have hwl₂ : (wordSlice F₂.flatten (max b₁ b₂ - b₂) (min e₁ e₂ - b₂)).length =
        min e₁ e₂ - max b₁ b₂ := by
      rw [length_wordSlice_of_le _ (by omega)]; omega
    refine List.ext_getElem (hwl₁.trans hwl₂.symm) fun d hd₁ hd₂ ↦ ?_
    rw [hwl₁] at hd₁
    let pos := max b₁ b₂ + d
    obtain ⟨i, hi, hsi₁, hei₁⟩ := exists_sufSeqElem_of_lt_flatten S₁ (m := pos - b₁) (by omega)
    obtain ⟨j, hj, hsj₂, hej₂⟩ := exists_sufSeqElem_of_lt_flatten S₂ (m := pos - b₂) (by omega)
    have hiF : i < F₁.length := hlen₁ ▸ hi
    have hjF : j < F₂.length := hlen₂ ▸ hj
    have hsl₁ := (isSliceAt_sufSeqElem F₁ hiF).2.2
    have hsl₂ := (isSliceAt_sufSeqElem F₂ hjF).2.2
    rw [hF₁_st i, hF₁_en i] at hsl₁
    rw [hF₂_st j, hF₂_en j] at hsl₂
    have hsub := (helems i j hi hj).eq_on_subinterval (b := pos) (e := pos + 1)
      ⟨by rw [affixElemStart_def]; omega, by rw [affixElemStart_def]; omega⟩ (by omega)
      ⟨by rw [affixElemEnd_def]; omega, by rw [affixElemEnd_def]; omega⟩
    rw [← hsl₁, ← hsl₂] at hsub
    simp only [affixElemStart_def] at hsub
    rw [wordSlice_wordSlice (by omega), wordSlice_wordSlice (by omega)] at hsub
    have hsub' : wordSlice F₁.flatten (pos - b₁) (pos + 1 - b₁) =
        wordSlice F₂.flatten (pos - b₂) (pos + 1 - b₂) := by
      convert hsub using 2 <;> omega
    have hget := congrArg (fun L ↦ L[0]?) hsub'
    have hg₁ : (wordSlice F₁.flatten (pos - b₁) (pos + 1 - b₁))[0]? =
        some (F₁.flatten[pos - b₁]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by rw [length_wordSlice_of_le _ (by omega)]; omega),
        getElem_wordSlice _ (by omega) (by omega)]
      simp
    have hg₂ : (wordSlice F₂.flatten (pos - b₂) (pos + 1 - b₂))[0]? =
        some (F₂.flatten[pos - b₂]'(by omega)) := by
      rw [List.getElem?_eq_getElem (by rw [length_wordSlice_of_le _ (by omega)]; omega),
        getElem_wordSlice _ (by omega) (by omega)]
      simp
    rw [hg₁, hg₂, Option.some.injEq] at hget
    rw [getElem_wordSlice _ (by omega) (by omega), getElem_wordSlice _ (by omega) (by omega)]
    convert hget using 2 <;> omega
  · exact slicesCoflip_of_not_intersect F₁.flatten F₂.flatten hinter

/-- Elementwise coflipping deduced from sequence-level coflipping when element end positions lie
within `[b₁, e₁)` and `[b₂, e₂)` and `|p| = |q|`. -/
theorem AffixSeqsCoflip.elems_coflip_of_le {p q : List A} {isPre₁ : Bool} {S₁ : List (List A)}
    {b₁ e₁ : ℕ} {isPre₂ : Bool} {S₂ : List (List A)} {b₂ e₂ : ℕ}
    (h : AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂)
    (hpq : p.length = q.length) {i j : ℕ} (hi : i < S₁.length) (hj : j < S₂.length)
    (he₁ : affixElemEnd b₁ S₁ i ≤ e₁) (he₂ : affixElemEnd b₂ S₂ j ≤ e₂) :
    WordsCoflipAt p q isPre₁ S₁[i] (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i)
      isPre₂ S₂[j] (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j) := by
  rw [wordsCoflipAt_def, ← getElem_flipAffixSeq p q isPre₁ S₁ hi,
    ← getElem_flipAffixSeq p q isPre₂ S₂ hj]
  exact slicesCoflip_elem_of_seq h (sufSeqElemStart_flipAffixSeq hpq isPre₁ S₁ i)
    (sufSeqElemEnd_flipAffixSeq hpq isPre₁ S₁ i) (sufSeqElemStart_flipAffixSeq hpq isPre₂ S₂ j)
    (sufSeqElemEnd_flipAffixSeq hpq isPre₂ S₂ j) (by rw [length_flipAffixSeq]; exact hi)
    (by rw [length_flipAffixSeq]; exact hj) he₁ he₂

/-- If two positioned `{p, q}`-affix sequences coflip inside `Ω`, then every pair of entries
coflips at their respective ambient positions. -/
theorem AffixSeqsCoflip.elems_coflip {p q Ω : List A} {isPre₁ : Bool} {S₁ : List (List A)}
    {b₁ e₁ : ℕ} {isPre₂ : Bool} {S₂ : List (List A)} {b₂ e₂ : ℕ}
    (h : AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂)
    (h₁ : IsAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁)
    (h₂ : IsAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂)
    {i j : ℕ} (hi : i < S₁.length) (hj : j < S₂.length) :
    WordsCoflipAt p q isPre₁ S₁[i] (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i)
      isPre₂ S₂[j] (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j) :=
  h.elems_coflip_of_le h₁.1.length_eq hi hj (affixElemEnd_le h₁.2 i) (affixElemEnd_le h₂.2 j)

/-- Bridge from elementwise coflipping to sequence-level coflipping: if two positioned
`{p, q}`-affix sequences inside `Ω` have every pair of entries coflipping, then the sequences
coflip. -/
theorem affixSeqsCoflip_of_elems_coflip {p q Ω : List A} {isPre₁ : Bool} {S₁ : List (List A)}
    {b₁ e₁ : ℕ} {isPre₂ : Bool} {S₂ : List (List A)} {b₂ e₂ : ℕ}
    (h₁ : IsAffixSeqAt p q Ω isPre₁ S₁ b₁ e₁)
    (h₂ : IsAffixSeqAt p q Ω isPre₂ S₂ b₂ e₂)
    (helems : ∀ (i j : ℕ) (hi : i < S₁.length) (hj : j < S₂.length),
      WordsCoflipAt p q isPre₁ S₁[i] (affixElemStart b₁ S₁ i) (affixElemEnd b₁ S₁ i)
        isPre₂ S₂[j] (affixElemStart b₂ S₂ j) (affixElemEnd b₂ S₂ j)) :
    AffixSeqsCoflip p q isPre₁ S₁ b₁ e₁ isPre₂ S₂ b₂ e₂ := by
  have hpq : p.length = q.length := h₁.1.length_eq
  refine slicesCoflip_seq_of_elems (length_flipAffixSeq p q isPre₁ S₁)
    (length_flipAffixSeq p q isPre₂ S₂) h₁.2.end_eq h₂.2.end_eq
    (length_flatten_flipAffixSeq hpq isPre₁ S₁) (length_flatten_flipAffixSeq hpq isPre₂ S₂)
    (sufSeqElemStart_flipAffixSeq hpq isPre₁ S₁) (sufSeqElemEnd_flipAffixSeq hpq isPre₁ S₁)
    (sufSeqElemStart_flipAffixSeq hpq isPre₂ S₂) (sufSeqElemEnd_flipAffixSeq hpq isPre₂ S₂) ?_
  intro i j hi hj
  rw [getElem_flipAffixSeq p q isPre₁ S₁ hi, getElem_flipAffixSeq p q isPre₂ S₂ hj]
  exact helems i j hi hj

end ElementSequenceCoflipBridge

section SufSeqsCoflip

variable {A : Type*}

private lemma take_succ_eq_append_getElem {α : Type*} (l : List α) {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl

private lemma isSuffix_append_same {a b c : List A} (h : a <:+ b) : a ++ c <:+ b ++ c := by
  rcases h with ⟨l, rfl⟩
  exact ⟨l, (List.append_assoc l a c).symm⟩

private lemma drop_append_of_ge (a b : List A) {n : ℕ} (h : a.length ≤ n) :
    (a ++ b).drop n = b.drop (n - a.length) := by
  rw [List.drop_append, List.drop_of_length_le h, List.nil_append]

private lemma take_append_of_ge (a b : List A) {n : ℕ} (h : a.length ≤ n) :
    (a ++ b).take n = a ++ b.take (n - a.length) := by
  rw [List.take_append, List.take_of_length_le h]

private lemma isPrefix_of_le {a b c : List A}
    (ha : a <+: c) (hb : b <+: c) (hlen : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take] at ha hb ⊢
  have htk := congrArg (List.take a.length) hb
  rw [List.take_take, Nat.min_eq_left hlen] at htk
  exact ha.trans htk.symm

private lemma isSuffix_of_le {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length ≤ b.length) : a <:+ b := by
  rw [← List.reverse_prefix] at ha hb ⊢
  exact isPrefix_of_le ha hb (by simpa using hlen)

private lemma pickPair_flip_nil_mid {p q a b : List A} (hpq : p.length = q.length) {tag : Bool}
    (h : a ++ b = pickPair p q tag) :
    pflp p q a ++ sflp p q b = pickPair p q (!tag) := by
  have h1 := pickPair_eq_pflp_mflp_sflp hpq (α := a) (β := []) (γ := b) (by simpa using h)
  rw [mflp_nil_mid, List.append_nil] at h1
  exact h1.symm

private lemma sflp_inPair_append {p q x y : List A} (hpq : p.length = q.length)
    (hxy : InPair p q (x ++ y)) :
    sflp p q (x ++ y) = flp p q x ++ sflp p q y := by
  obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp hxy
  have hflp := pickPair_flip_nil_mid hpq hbt
  have hsflp : sflp p q (x ++ y) = pickPair p q (!bt) := by
    rw [hbt]; cases bt <;> simp [hpq]
  rw [hsflp, ← hflp, flp_def]

private lemma isSliceAt_head_of_cons {Ω z₀ : List A} {zs : List (List A)} {b e : ℕ}
    (h : IsSliceAt Ω (z₀ :: zs).flatten b e) :
    IsSliceAt Ω z₀ b (b + z₀.length) := by
  have hs := isSliceAt_affixElem h (k := 0) (by simp)
  rwa [affixElemStart_zero, affixElemEnd_eq_add (by simp), affixElemStart_zero,
    List.getElem_cons_zero] at hs

/-- Half-open slice `[b₁, e₁)` begins strictly before `[b₂, e₂)` and overlaps it
(`b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂`). -/
def SliceBeforeOverlap (b₁ e₁ b₂ e₂ : ℕ) : Prop := b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂

lemma sliceBeforeOverlap_def (b₁ e₁ b₂ e₂ : ℕ) :
    SliceBeforeOverlap b₁ e₁ b₂ e₂ = (b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂) := rfl

@[simp, grind =] lemma sliceBeforeOverlap_iff {b₁ e₁ b₂ e₂ : ℕ} :
    SliceBeforeOverlap b₁ e₁ b₂ e₂ ↔ b₁ < b₂ ∧ b₂ < e₁ ∧ e₁ ≤ e₂ := Iff.rfl

lemma SliceBeforeOverlap.sliceOverlap {b₁ e₁ b₂ e₂ : ℕ} (h : SliceBeforeOverlap b₁ e₁ b₂ e₂) :
    SliceOverlap b₁ e₁ b₂ e₂ := ⟨h.1.le, h.2.1, h.2.2⟩

lemma SliceBeforeOverlap.reverse {L b₁ e₁ b₂ e₂ : ℕ} (h : SliceBeforeOverlap b₁ e₁ b₂ e₂)
    (he₁₂ : e₁ < e₂) (he₂ : e₂ ≤ L) :
    SliceBeforeOverlap (L - e₂) (L - b₂) (L - e₁) (L - b₁) := by
  rcases h with ⟨_, _, _⟩
  exact ⟨by omega, by omega, by omega⟩

lemma sliceBeforeOverlap_reverse_iff {L b₁ e₁ b₂ e₂ : ℕ} (he₂ : e₂ ≤ L) :
    SliceBeforeOverlap (L - e₂) (L - b₂) (L - e₁) (L - b₁) ↔
      SliceOverlap b₁ e₁ b₂ e₂ ∧ e₁ < e₂ := by
  rw [sliceBeforeOverlap_iff, sliceOverlap_iff]
  omega

private def SufSeqCoflipProp (p q : List A) (Y : List (List A)) (bY eY : ℕ)
    (Z : List (List A)) (bZ eZ : ℕ) : Prop :=
  AffixSeqsCoflip p q false Y bY eY false Z bZ eZ ∧
  (∀ j k (_ : j < Y.length) (_ : k < Z.length),
    SliceBeforeOverlap (affixElemStart bY Y j) (affixElemEnd bY Y j)
      (affixElemStart bZ Z k) (affixElemEnd bZ Z k) →
    ∃ t, InPair p q t ∧ t <:+ (Z.take (k + 1)).flatten) ∧
  (∀ j k (_ : j < Y.length) (_ : k < Z.length),
    SliceBeforeOverlap (affixElemStart bZ Z k) (affixElemEnd bZ Z k)
      (affixElemStart bY Y j) (affixElemEnd bY Y j) →
    ∃ t, InPair p q t ∧ t <:+ (Y.take (j + 1)).flatten)

private lemma SufSeqCoflipProp.symm {p q : List A} {Y : List (List A)} {bY eY : ℕ}
    {Z : List (List A)} {bZ eZ : ℕ} (h : SufSeqCoflipProp p q Y bY eY Z bZ eZ) :
    SufSeqCoflipProp p q Z bZ eZ Y bY eY :=
  ⟨h.1.symm, fun j k hj hk hov ↦ h.2.2 k j hk hj hov, fun j k hj hk hov ↦ h.2.1 k j hk hj hov⟩

private lemma flp_compWord_one_isSuffix {p q y₀ y₁ : List A} {ys : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) :
    flp p q (compWord p q (y₀ :: y₁ :: ys) 1) <:+ y₀ := by
  have h := (hY.compWord_isSuffix_prev hc (j := 1) le_rfl (by simp)).2
  simpa [compWord_zero] using h

private lemma compWord_one_append_inPair {p q y₀ y₁ : List A} {ys : List (List A)}
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) :
    InPair p q (compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) := by
  have h := hY.compWord_append_inPair (j := 1) (by simp)
  rwa [(List.getElem_cons_succ y₀ (y₁ :: ys) 0 (by simp)).trans
    (List.getElem_cons_zero y₁ ys (by simp))] at h

private lemma flipSufSeq_tailMerge_flatten {p q y₀ y₁ : List A} {ys : List (List A)}
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) :
    (flipSufSeq p q ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys)).flatten =
      flp p q (compWord p q (y₀ :: y₁ :: ys) 1) ++
        (sflp p q y₁ ++ (flipSufSeq p q ys).flatten) := by
  rw [flipSufSeq_cons, List.flatten_cons,
    sflp_inPair_append hY.1 (compWord_one_append_inPair hY), List.append_assoc]

private lemma tailMerge_elemEnd {p q y₀ y₁ : List A} {ys : List (List A)}
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) (bY : ℕ) {j : ℕ} (hj1 : 1 ≤ j) :
    affixElemEnd (bY + y₁.length) ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) (j - 1) =
      affixElemEnd bY (y₀ :: y₁ :: ys) j := by
  have hy₀_len : y₀.length = p.length := hY.head_inPair.length_eq hY.1
  have hy₁_lt : y₁.length < p.length := hY.get_lt_length (j := 1) le_rfl (by simp)
  have hx₁_len : (compWord p q (y₀ :: y₁ :: ys) 1).length = p.length - y₁.length :=
    hY.length_compWord (j := 1) (by simp)
  rcases j with _ | _ | m
  · omega
  · rw [Nat.sub_self, affixElemEnd_eq_add (by simp), affixElemStart_zero, List.getElem_cons_zero,
      List.length_append, affixElemEnd_def, sufSeqElemEnd_cons_succ,
      sufSeqElemEnd_eq_add (Y := y₁ :: ys) (k := 0) (by simp), sufSeqElemStart_zero,
      List.getElem_cons_zero, hx₁_len, hy₀_len]
    omega
  · rw [Nat.add_sub_cancel, affixElemEnd_def, affixElemEnd_def, sufSeqElemEnd_cons_succ,
      sufSeqElemEnd_cons_succ, sufSeqElemEnd_cons_succ, List.length_append, hx₁_len, hy₀_len]
    omega

private lemma tailMerge_elemStart_eq {p q y₀ y₁ : List A} {ys : List (List A)}
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) (bY : ℕ) {j : ℕ} (hj2 : 2 ≤ j) :
    affixElemStart (bY + y₁.length) ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) (j - 1) =
      affixElemStart bY (y₀ :: y₁ :: ys) j := by
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
  simpa using tailMerge_elemEnd hY bY (j := m + 1) (by omega)

private lemma tailMerge_elemStart_le {p q y₀ y₁ : List A} {ys : List (List A)}
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) (bY : ℕ) {j : ℕ} (hj1 : 1 ≤ j) :
    affixElemStart (bY + y₁.length) ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) (j - 1) ≤
      affixElemStart bY (y₀ :: y₁ :: ys) j := by
  rcases j with _ | _ | m
  · omega
  · have hy₀_len : y₀.length = p.length := hY.head_inPair.length_eq hY.1
    have hy₁_lt : y₁.length < p.length := hY.get_lt_length (j := 1) le_rfl (by simp)
    rw [Nat.sub_self, affixElemStart_zero, affixElemStart_def, sufSeqElemStart_cons_succ,
      sufSeqElemStart_zero, hy₀_len]
    omega
  · exact (tailMerge_elemStart_eq hY bY (by omega)).le

private lemma isSufSeq_tail_merge {p q y₀ y₁ : List A} {ys : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) :
    IsSufSeq p q ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) := by
  let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
  have hpq : p.length = q.length := hY.1
  have hx₁y₁ : InPair p q (x₁ ++ y₁) := compWord_one_append_inPair hY
  have hx₁_len : x₁.length = p.length - y₁.length := hY.length_compWord (j := 1) (by simp)
  have hy₁_lt : y₁.length < p.length := hY.get_lt_length (j := 1) le_rfl (by simp)
  have hfx₁_suf : flp p q x₁ <:+ y₀ := flp_compWord_one_isSuffix hc hY
  refine ⟨hpq, ⟨x₁ ++ y₁, ys, rfl, hx₁y₁⟩, ?_, fun j hj hj0 ↦ ?_⟩
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact List.ne_nil_of_length_pos (by rw [List.length_append, hx₁_len]; omega)
    · exact hY.mem_ne_nil (by simp [hmem])
  · cases j with
    | zero => omega
    | succ m =>
      have hmY : m + 2 < (y₀ :: y₁ :: ys).length := by simpa using hj
      have hgetS : ((x₁ ++ y₁) :: ys)[m + 1] = (y₀ :: y₁ :: ys)[m + 2] := rfl
      refine ⟨by rw [hgetS]; exact hY.get_lt_length (by omega) hmY,
        by rw [hgetS]; exact hY.get_isSuffix hmY, ?_⟩
      let Ystar : List (List A) := y₀ :: flipSufSeq p q (y₁ :: ys)
      have hfc : IsFlipChoice p q (y₀ :: y₁ :: ys) Ystar := by
        refine ⟨by simp [Ystar], fun i hi hi' ↦ ?_⟩
        rcases i with _ | _ | r
        · left; rfl
        · right; simp [Ystar, flipSufSeq_def]
        · right; simp [Ystar, flipSufSeq_def]
      have hab := (hY.about_compWord hc hfc (j := m + 2) (by omega) hmY).1.1
      have hstar_eq : (Ystar.take (m + 1)).flatten ++ sflp p q (y₀ :: y₁ :: ys)[m + 1] =
          y₀ ++ sflp p q y₁ ++ (flipSufSeq p q (ys.take m)).flatten := by
        cases m with
        | zero => simp [Ystar]
        | succ r =>
          have hr_lt : r < ys.length := by simp at hmY; omega
          rw [take_succ_eq_append_getElem ys hr_lt, flipSufSeq_append]
          simp [Ystar, flipSufSeq_take, List.append_assoc]
      change compWord p q (y₀ :: y₁ :: ys) (m + 2) <:+
        (Ystar.take (m + 1)).flatten ++ sflp p q (y₀ :: y₁ :: ys)[m + 1] at hab
      rw [hstar_eq] at hab
      have hS_pref : (flipSufSeq p q (((x₁ ++ y₁) :: ys).take (m + 1))).flatten =
          flp p q x₁ ++ sflp p q y₁ ++ (flipSufSeq p q (ys.take m)).flatten := by
        simp [sflp_inPair_append hpq hx₁y₁, List.append_assoc]
      have hsuf_S : (flipSufSeq p q (((x₁ ++ y₁) :: ys).take (m + 1))).flatten <:+
          y₀ ++ sflp p q y₁ ++ (flipSufSeq p q (ys.take m)).flatten := by
        rw [hS_pref]
        rcases hfx₁_suf with ⟨a, ha⟩
        exact ⟨a, by simp only [← ha, List.append_assoc]⟩
      have hlen_le : (compWord p q (y₀ :: y₁ :: ys) (m + 2)).length ≤
          (flipSufSeq p q (((x₁ ++ y₁) :: ys).take (m + 1))).flatten.length := by
        rw [hY.length_compWord hmY, hS_pref]
        simp only [List.length_append, length_flp hpq, length_sflp hpq, hx₁_len]
        omega
      have hx_suf_S := isSuffix_of_le hab hsuf_S hlen_le
      have hpair := hY.compWord_append_inPair hmY
      have hext := isSuffix_append_same (c := ((x₁ ++ y₁) :: ys)[m + 1]) hx_suf_S
      rw [← hgetS] at hpair
      rcases hpair with hp | hq
      · rw [hp] at hext; exact Or.inl hext
      · rw [hq] at hext; exact Or.inr hext

private lemma tail_merge_inPair_suffix {p q y₀ y₁ r : List A} {ys : List (List A)}
    (hc : IsCompatible p q) (hY : IsSufSeq p q (y₀ :: y₁ :: ys))
    {k : ℕ} (hk2 : 2 ≤ k) (hk : k < (y₀ :: y₁ :: ys).length) (hr : InPair p q r)
    (hsuf : r <:+ (((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys).take k).flatten) :
    r <:+ ((y₀ :: y₁ :: ys).take (k + 1)).flatten := by
  let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
  let S := (x₁ ++ y₁) :: ys
  have hpq : p.length = q.length := hY.1
  have hx₁_len : x₁.length = p.length - y₁.length := hY.length_compWord (j := 1) (by simp)
  have hy₁_lt : y₁.length < p.length := hY.get_lt_length (j := 1) le_rfl (by simp)
  have hr_len : r.length = p.length := hr.length_eq hpq
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  let R := y₁ ++ (ys.take (m + 1)).flatten
  have hS_flat : (S.take (m + 2)).flatten = x₁ ++ R := by simp [S, R, List.append_assoc]
  have hY_flat : ((y₀ :: y₁ :: ys).take (m + 3)).flatten = y₀ ++ R := by simp [R]
  have hsuf' : r <:+ x₁ ++ R := by rwa [hS_flat] at hsuf
  rw [hY_flat]
  by_cases hle : r.length ≤ R.length
  · exact (isSuffix_of_le hsuf' (List.suffix_append x₁ R) hle).trans (List.suffix_append y₀ R)
  · have hgt : R.length < r.length := Nat.lt_of_not_ge hle
    rcases isSuffix_of_le (List.suffix_append x₁ R) hsuf' hgt.le with ⟨u, hu_eq⟩
    have hu_suf_x₁ : u <:+ x₁ := by
      rcases hsuf' with ⟨l, hl⟩
      rw [← hu_eq, ← List.append_assoc] at hl
      exact ⟨l, List.append_cancel_right hl⟩
    have hu_len : u.length = r.length - R.length := by
      have := congrArg List.length hu_eq; rw [List.length_append] at this; omega
    have hSk : IsSufSeq p q (S.take (m + 2)) := (isSufSeq_tail_merge hc hY).take (by omega)
    have hm_ys : m < ys.length := by simp at hk; omega
    have hR_gt_y₁ : y₁.length < R.length := by
      have hpos : 0 < ys[m].length :=
        List.length_pos_of_ne_nil (hY.get_ne_nil (j := m + 2) (by simp; omega))
      dsimp [R]
      rw [take_succ_eq_append_getElem ys hm_ys, List.flatten_append]
      simp; omega
    have hL_len : (S.take (m + 2)).flatten.length = x₁.length + R.length := by
      rw [hS_flat, List.length_append]
    let idx := (S.take (m + 2)).flatten.length - r.length
    have hsl_r : IsSliceAt (S.take (m + 2)).flatten r idx (idx + r.length) := by
      have hs := isSliceAt_end_iff.mpr hsuf
      rwa [show idx + r.length = (S.take (m + 2)).flatten.length by dsimp [idx]; omega]
    have hs1_start : sufSeqElemStart (S.take (m + 2)) 1 = x₁.length + y₁.length := by
      simp [S, sufSeqElemStart_def]
    have hin : SliceInside (sufSeqElemStart (S.take (m + 2)) 1)
        (sufSeqElemEnd (S.take (m + 2)) 1) idx (idx + r.length) := by
      rw [sliceInside_iff, hs1_start]
      refine ⟨by dsimp [idx]; omega, ?_⟩
      rw [show idx + r.length = (S.take (m + 2)).flatten.length by dsimp [idx]; omega]
      exact sufSeqElemEnd_le_flatten _ 1
    have huni_v := (hSk.tInsideYcc_inside hc hr hsl_r le_rfl (by simp [S]; omega) hin).2
    have hv_eq : spanInter (S.take (m + 2)).flatten 0 (sufSeqElemStart (S.take (m + 2)) 1)
        idx (idx + r.length) = u ++ y₁ := by
      rw [spanInter_def, Nat.zero_max, hs1_start, Nat.min_eq_left (by dsimp [idx]; omega), hS_flat]
      rcases hu_suf_x₁ with ⟨l, hl⟩
      rw [← hl]
      have hl_idx : l.length = idx := by dsimp [idx]; rw [hL_len, ← hl, List.length_append]; omega
      have hsl_uy := (isSliceAt_of_eq_append
        (Ω := (l ++ u) ++ R) (a := l) (w := u ++ y₁) (c := (ys.take (m + 1)).flatten)
        (by simp [R, List.append_assoc])).2.2
      convert hsl_uy using 2
      · exact hl_idx.symm
      · rw [List.length_append, List.length_append]; omega
    rw [hv_eq] at huni_v
    have hu_p : u <+: p := (List.prefix_append u y₁).trans huni_v.1
    have hu_q : u <+: q := (List.prefix_append u y₁).trans huni_v.2.1
    have hx₁_b : IsAnyBorder p q x₁ := hY.compWord_isAnyBorder hc (j := 1) le_rfl (by simp)
    have hu_suf_pq : u <:+ p ∨ u <:+ q := by
      rcases (isAnyBorder_iff_suffix_and_prefix.mp hx₁_b).1 with hp | hq
      · exact Or.inl (hu_suf_x₁.trans hp)
      · exact Or.inr (hu_suf_x₁.trans hq)
    have hu_b : IsAnyBorder p q u :=
      isAnyBorder_iff_suffix_and_prefix.mpr ⟨hu_suf_pq, Or.inl hu_p⟩
    have hu_uni : IsUnifix p q u := by
      refine isUnifix_of_flp_eq hu_b (hc.isTwoWayBorder hu_b) ?_
      rw [flp_def, pflp_of_isPrefix_left hu_p, ← List.prefix_iff_eq_take.mp hu_q]
    have hfx₁_suf : flp p q x₁ <:+ y₀ := flp_compWord_one_isSuffix hc hY
    have hfx₁_two := (hc.isTwoWayBorder hx₁_b).flp_isTwoWayBorder hpq
    have hu_suf_fx₁ : u <:+ flp p q x₁ := by
      have hlen_u_fx : u.length ≤ (flp p q x₁).length := by
        rw [length_flp hpq]; exact hu_suf_x₁.length_le
      rcases (isAnyBorder_iff_suffix_and_prefix.mp hfx₁_two.1).1 with hp | hq
      · exact isSuffix_of_le hu_uni.2.2.1 hp hlen_u_fx
      · exact isSuffix_of_le hu_uni.2.2.2 hq hlen_u_fx
    rcases hu_suf_fx₁.trans hfx₁_suf with ⟨a, ha⟩
    exact ⟨a, by rw [← hu_eq, ← ha, List.append_assoc]⟩

private lemma sufSeqs_coflip_singleton_left {p q Ω y₀ : List A} {Z : List (List A)}
    {bY eY bZ eZ : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeqAt p q Ω [y₀] bY eY) (hZ : IsSufSeqAt p q Ω Z bZ eZ) (hb : bY ≤ bZ) :
    SufSeqCoflipProp p q [y₀] bY eY Z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  rcases hZ.1.2.1 with ⟨z₀, zs, rfl, hz₀⟩
  have hy₀ : InPair p q y₀ := hY.1.head_inPair
  have hy₀_len : y₀.length = p.length := hy₀.length_eq hpq
  have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
  have hy₀_sl : IsSliceAt Ω y₀ bY (bY + y₀.length) := isSliceAt_head_of_cons hY.2
  have hz₀_sl : IsSliceAt Ω z₀ bZ (bZ + z₀.length) := isSliceAt_head_of_cons hZ.2
  have heY : eY = bY + p.length := by have := hY.2.end_eq; simpa [hy₀_len] using this
  refine ⟨?_, ?_, ?_⟩
  · by_cases hinter : SliceIntersect bY eY bZ eZ
    · rw [sliceIntersect_iff] at hinter
      have hco0 := hc.inPair_coflip (isPre₁ := false) (isPre₂ := false) hy₀ hy₀_sl hz₀ hz₀_sl
      rw [wordsCoflipAt_def] at hco0
      have hsub := hco0.eq_on_subinterval (b := bZ) (e := min eY eZ) ⟨hb, le_rfl⟩ (by omega)
        ⟨by rw [hy₀_len, ← heY]; exact min_le_left _ _, by rw [hz₀_len]; omega⟩
      rw [affixSeqsCoflip_def, slicesCoflip_iff, max_eq_right hb, Nat.sub_self]
      simp only [flipAffixSeq_false, flipSufSeq_cons, flipSufSeq_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rw [wordSlice_append_right (sflp p q z₀) _ (by rw [length_sflp hpq, hz₀_len]; omega)]
      simpa [Nat.sub_self] using hsub
    · exact affixSeqsCoflip_of_not_intersect p q [y₀] (z₀ :: zs) hinter
  · intro j k hj _ hov
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    cases k with
    | zero => exact ⟨z₀, hz₀, by simp⟩
    | succ m =>
      exfalso
      have hov2 := hov.2.1
      rw [affixElemEnd_eq_add (by simp), affixElemStart_zero, List.getElem_cons_zero, hy₀_len,
        affixElemStart_def, sufSeqElemStart_cons_succ, hz₀_len] at hov2
      omega
  · intro j _ hj _ _
    have hj0 : j = 0 := by simp at hj; omega
    subst hj0
    exact ⟨y₀, hy₀, by simp⟩

private lemma isSufSeqAt_tail_merge_case1 {p q Ω y₀ y₁ : List A} {ys : List (List A)}
    {bY eY : ℕ} (hc : IsCompatible p q) (hY : IsSufSeqAt p q Ω (y₀ :: y₁ :: ys) bY eY) :
    IsSufSeqAt p q (Ω.take bY ++ sflp p q y₀ ++ Ω.drop (bY + p.length))
      ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) (bY + y₁.length) eY := by
  have hpq : p.length = q.length := hc.length_eq
  let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
  have hy₀_len : y₀.length = p.length := hY.1.head_inPair.length_eq hpq
  have hy₁_lt : y₁.length < p.length := hY.1.get_lt_length (j := 1) le_rfl (by simp)
  have hx₁_len : x₁.length = p.length - y₁.length := hY.1.length_compWord (j := 1) (by simp)
  have hsflp_split : sflp p q y₀ = (sflp p q y₀).take y₁.length ++ x₁ := by
    have hx_def : x₁ = (sflp p q y₀).drop ((sflp p q y₀).length - (p.length - y₁.length)) := by
      simpa using compWord_of_pos p q (y₀ :: y₁ :: ys) (j := 1) le_rfl
    rw [length_sflp hpq, hy₀_len, show p.length - (p.length - y₁.length) = y₁.length by omega]
      at hx_def
    rw [hx_def, List.take_append_drop]
  obtain ⟨a, c, hΩ, ha_len, heY_eq⟩ := isSliceAt_iff_exists_split.mp hY.2
  have hdrop : Ω.drop (bY + p.length) = (y₁ ++ ys.flatten) ++ c := by
    have hΩ' : Ω = (a ++ y₀) ++ ((y₁ ++ ys.flatten) ++ c) := by
      simpa [List.append_assoc] using hΩ
    have hlen_ay : (a ++ y₀).length = bY + p.length := by
      rw [List.length_append, ha_len, hy₀_len]
    rw [hΩ', ← hlen_ay, List.drop_left]
  have htake : Ω.take bY = a := by
    have hΩ' : Ω = a ++ (y₀ ++ y₁ ++ ys.flatten ++ c) := by simpa [List.append_assoc] using hΩ
    rw [hΩ', ← ha_len, List.take_left]
  refine ⟨isSufSeq_tail_merge hc hY.1, ?_⟩
  have hΩ1 : Ω.take bY ++ sflp p q y₀ ++ Ω.drop (bY + p.length) =
      (a ++ (sflp p q y₀).take y₁.length) ++ ((x₁ ++ y₁) :: ys).flatten ++ c := by
    conv_lhs => rw [htake, hsflp_split, hdrop]
    simp [List.append_assoc]
  have hsl := isSliceAt_of_eq_append hΩ1
  have ha1_len : (a ++ (sflp p q y₀).take y₁.length).length = bY + y₁.length := by
    rw [List.length_append, ha_len, List.length_take, length_sflp hpq, hy₀_len,
      Nat.min_eq_left hy₁_lt.le]
  have hend_eq : (bY + y₁.length) + ((x₁ ++ y₁) :: ys).flatten.length = eY := by
    rw [heY_eq]; simp only [List.flatten_cons, List.length_append, hy₀_len, hx₁_len]; omega
  rwa [ha1_len, hend_eq] at hsl

private lemma sufSeqs_coflip_case1_dir {p q y₀ y₁ z₀ z₁ : List A} {ys zs : List (List A)}
    {bY j k : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeq p q (y₀ :: y₁ :: ys)) (hZ : IsSufSeq p q (z₀ :: z₁ :: zs))
    (hj : j < (y₀ :: y₁ :: ys).length) (hk : k < (z₀ :: z₁ :: zs).length)
    (hov : SliceBeforeOverlap (affixElemStart bY (y₀ :: y₁ :: ys) j)
      (affixElemEnd bY (y₀ :: y₁ :: ys) j)
      (affixElemStart bY (z₀ :: z₁ :: zs) k)
      (affixElemEnd bY (z₀ :: z₁ :: zs) k))
    (ih_b : ∀ j' k' (_ : j' < ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys).length)
      (_ : k' < ((compWord p q (z₀ :: z₁ :: zs) 1 ++ z₁) :: zs).length),
      SliceBeforeOverlap
        (affixElemStart (bY + y₁.length) ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) j')
        (affixElemEnd (bY + y₁.length) ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) j')
        (affixElemStart (bY + z₁.length) ((compWord p q (z₀ :: z₁ :: zs) 1 ++ z₁) :: zs) k')
        (affixElemEnd (bY + z₁.length) ((compWord p q (z₀ :: z₁ :: zs) 1 ++ z₁) :: zs) k') →
      ∃ t, InPair p q t ∧
        t <:+ (((compWord p q (z₀ :: z₁ :: zs) 1 ++ z₁) :: zs).take (k' + 1)).flatten) :
    ∃ t, InPair p q t ∧ t <:+ ((z₀ :: z₁ :: zs).take (k + 1)).flatten := by
  have hpq : p.length = q.length := hc.length_eq
  have hy₀_len : y₀.length = p.length := hY.head_inPair.length_eq hpq
  have hz₀_len : z₀.length = p.length := hZ.head_inPair.length_eq hpq
  rw [sliceBeforeOverlap_iff] at hov
  rcases hov with ⟨h_b_lt, h_ov, h_e_le⟩
  have hj_pos : 1 ≤ j := by
    cases j with
    | zero =>
      exfalso
      rw [affixElemStart_zero] at h_b_lt
      rw [affixElemEnd_eq_add (by simp), affixElemStart_zero, List.getElem_cons_zero,
        hy₀_len] at h_ov
      cases k with
      | zero => simp at h_b_lt
      | succ m =>
        rw [affixElemStart_def, sufSeqElemStart_cons_succ, hz₀_len] at h_ov
        omega
    | succ _ => omega
  have hk_ge2 : 2 ≤ k := by
    rcases k with _ | _ | m
    · rw [affixElemStart_zero] at h_b_lt
      have := le_affixElemStart bY (y₀ :: y₁ :: ys) j; omega
    · exfalso
      rw [affixElemStart_succ, affixElemEnd_eq_add (by simp), affixElemStart_zero,
        List.getElem_cons_zero, hz₀_len] at h_b_lt
      have hm := affixElemStart_mono (b := bY) (S := y₀ :: y₁ :: ys) hj_pos
      rw [affixElemStart_def, sufSeqElemStart_cons_succ, sufSeqElemStart_zero, hy₀_len] at hm
      omega
    · omega
  have hT_st := tailMerge_elemStart_eq hZ bY hk_ge2
  have hT_en := tailMerge_elemEnd hZ bY (by omega : 1 ≤ k)
  have hS_st := tailMerge_elemStart_le hY bY hj_pos
  have hS_en := tailMerge_elemEnd hY bY hj_pos
  obtain ⟨r, hr, hsufT⟩ := ih_b (j - 1) (k - 1) (by simp at hj ⊢; omega) (by simp at hk ⊢; omega)
    ⟨by omega, by omega, by omega⟩
  rw [show k - 1 + 1 = k by omega] at hsufT
  exact ⟨r, hr, tail_merge_inPair_suffix hc hZ hk_ge2 hk hr hsufT⟩

private lemma sufSeqs_coflip_case2_env {p q Ω y₀ y₁ : List A} {ys Z : List (List A)}
    {bY eY bZ eZ : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeqAt p q Ω (y₀ :: y₁ :: ys) bY eY)
    (hZ : IsSufSeqAt p q Ω Z bZ eZ) (hb : bY < bZ) :
    let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
    let Ω' := (Ω.take bY ++ y₀.take y₁.length) ++ x₁ ++ ((y₁ ++ ys.flatten) ++ Ω.drop eY)
    IsSufSeqAt p q Ω' ((x₁ ++ y₁) :: ys) (bY + y₁.length) eY ∧
    IsSufSeqAt p q Ω' Z bZ eZ ∧
    (bZ ≤ bY + y₁.length → flp p q x₁ = x₁) := by
  have hpq : p.length = q.length := hc.length_eq
  let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
  have hy₀_len : y₀.length = p.length := hY.1.head_inPair.length_eq hpq
  have hy₁_lt : y₁.length < p.length := hY.1.get_lt_length (j := 1) le_rfl (by simp)
  have hx₁_len : x₁.length = p.length - y₁.length := hY.1.length_compWord (j := 1) (by simp)
  have hfx₁_suf : flp p q x₁ <:+ y₀ := flp_compWord_one_isSuffix hc hY.1
  have hy₀_split : y₀ = y₀.take y₁.length ++ flp p q x₁ := by
    have hdrop : flp p q x₁ = y₀.drop y₁.length := by
      rw [List.suffix_iff_eq_drop.mp hfx₁_suf, hy₀_len, length_flp hpq, hx₁_len]
      congr 1; omega
    rw [hdrop, List.take_append_drop]
  obtain ⟨a, c, hΩ_sp, ha_len, heY_eq⟩ := isSliceAt_iff_exists_split.mp hY.2
  have htake_a : Ω.take bY = a := by
    have hΩ' : Ω = a ++ ((y₀ :: y₁ :: ys).flatten ++ c) := by simpa [List.append_assoc] using hΩ_sp
    rw [hΩ', ← ha_len, List.take_left]
  have hdrop_c : Ω.drop eY = c := by
    rw [hΩ_sp, show eY = (a ++ (y₀ :: y₁ :: ys).flatten).length by
      rw [List.length_append, ha_len, heY_eq], List.drop_left]
  let P := Ω.take bY ++ y₀.take y₁.length
  let Q := (y₁ ++ ys.flatten) ++ Ω.drop eY
  let Ω' := P ++ x₁ ++ Q
  have hP_len : P.length = bY + y₁.length := by
    rw [List.length_append, htake_a, ha_len, List.length_take, hy₀_len, Nat.min_eq_left hy₁_lt.le]
  have hΩ_eq : Ω = P ++ flp p q x₁ ++ Q := by
    dsimp [P, Q]; rw [htake_a, hdrop_c]
    conv_lhs => rw [hΩ_sp]
    simp only [List.flatten_cons]
    conv_lhs => arg 1; arg 2; arg 1; rw [hy₀_split]
    simp [List.append_assoc]
  have hS_at : IsSufSeqAt p q Ω' ((x₁ ++ y₁) :: ys) (bY + y₁.length) eY := by
    refine ⟨isSufSeq_tail_merge hc hY.1, ?_⟩
    have hΩ'_eq : Ω' = P ++ ((x₁ ++ y₁) :: ys).flatten ++ Ω.drop eY := by
      dsimp [Ω', Q]; simp [List.append_assoc]
    have hsl := isSliceAt_of_eq_append hΩ'_eq
    have hend : (bY + y₁.length) + ((x₁ ++ y₁) :: ys).flatten.length = eY := by
      rw [heY_eq]; simp only [List.flatten_cons, List.length_append, hy₀_len, hx₁_len]; omega
    rwa [hP_len, hend] at hsl
  have hflp_if_le : bZ ≤ bY + y₁.length → flp p q x₁ = x₁ := by
    intro hbZ_le
    rcases hZ.1.2.1 with ⟨z₀, zs, hZ_eq, hz₀⟩
    have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
    have hz₀_sl_Ω : IsSliceAt Ω z₀ bZ (bZ + z₀.length) :=
      isSliceAt_head_of_cons (hZ_eq ▸ hZ.2)
    have heZ0_le : bZ + z₀.length ≤ eY := by
      rw [heY_eq]; simp only [List.flatten_cons, List.length_append, hy₀_len, hz₀_len]; omega
    have hz₀_sl_Y : IsSliceAt (y₀ :: y₁ :: ys).flatten z₀ (bZ - bY) (bZ - bY + z₀.length) := by
      refine ⟨Nat.le_add_right _ _, by rw [heY_eq] at heZ0_le; omega, ?_⟩
      rw [← hY.2.2.2, wordSlice_wordSlice (by omega),
        show bY + (bZ - bY) = bZ by omega,
        show bY + (bZ - bY + z₀.length) = bZ + z₀.length by omega]
      exact hz₀_sl_Ω.2.2
    have hov_z0 : SliceOverlap (bZ - bY) (bZ - bY + z₀.length)
        (sufSeqElemStart (y₀ :: y₁ :: ys) 1) (sufSeqElemEnd (y₀ :: y₁ :: ys) 1) := by
      rw [sliceOverlap_iff, sufSeqElemStart_cons_succ, sufSeqElemStart_zero,
        sufSeqElemEnd_cons_succ, sufSeqElemEnd_eq_add (Y := y₁ :: ys) (k := 0) (by simp),
        sufSeqElemStart_zero, List.getElem_cons_zero, hy₀_len, hz₀_len]
      exact ⟨by omega, by omega, by omega⟩
    exact (hY.1.tInsideYcc_overlap hc hz₀ hz₀_sl_Y le_rfl (by simp) hov_z0).1
  have hΩ'_len : Ω'.length = Ω.length := by
    conv_rhs => rw [hΩ_eq]
    dsimp [Ω']; simp [length_flp hpq]
  have hdrop_eq : Ω'.drop bZ = Ω.drop bZ := by
    by_cases hbZ_le : bZ ≤ bY + y₁.length
    · have hsame : Ω' = Ω := by rw [hΩ_eq]; dsimp [Ω']; rw [hflp_if_le hbZ_le]
      rw [hsame]
    · by_cases hbZ_ge : bY + p.length ≤ bZ
      · have hlen1 : (P ++ x₁).length = bY + p.length := by
          rw [List.length_append, hP_len, hx₁_len]; omega
        have hlen2 : (P ++ flp p q x₁).length = bY + p.length := by
          rw [List.length_append, hP_len, length_flp hpq, hx₁_len]; omega
        conv_rhs => rw [hΩ_eq]
        dsimp [Ω']
        rw [drop_append_of_ge (P ++ x₁) Q (hlen1 ▸ hbZ_ge),
          drop_append_of_ge (P ++ flp p q x₁) Q (hlen2 ▸ hbZ_ge), hlen1, hlen2]
      · rcases hZ.1.2.1 with ⟨z₀, zs, hZ_eq, hz₀⟩
        have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
        have hz₀_sl_Ω : IsSliceAt Ω z₀ bZ (bZ + z₀.length) :=
          isSliceAt_head_of_cons (hZ_eq ▸ hZ.2)
        let d := bZ - (bY + y₁.length)
        let u := (flp p q x₁).drop d
        have hu_len : u.length = bY + p.length - bZ := by
          dsimp [u, d]; rw [List.length_drop, length_flp hpq, hx₁_len]; omega
        have hfx_split : flp p q x₁ = (flp p q x₁).take d ++ u := (List.take_append_drop d _).symm
        have htk_len : ((flp p q x₁).take d).length = d := by
          rw [List.length_take, length_flp hpq, hx₁_len]; omega
        have huy₁_sl : IsSliceAt Ω (u ++ y₁) bZ (bY + p.length + y₁.length) := by
          have hΩ_u : Ω = (P ++ (flp p q x₁).take d) ++ (u ++ y₁) ++ (ys.flatten ++ Ω.drop eY) := by
            conv_lhs => rw [hΩ_eq]; arg 1; arg 2; rw [hfx_split]
            dsimp [Q]; simp [List.append_assoc]
          have hsl := isSliceAt_of_eq_append hΩ_u
          have ha_u : (P ++ (flp p q x₁).take d).length = bZ := by
            rw [List.length_append, hP_len, htk_len]; omega
          have he_u : bZ + (u ++ y₁).length = bY + p.length + y₁.length := by
            rw [List.length_append, hu_len]; omega
          rwa [ha_u, he_u] at hsl
        have huy₁_pre_z₀ : u ++ y₁ <+: z₀ := by
          rw [← hz₀_sl_Ω.2.2, ← huy₁_sl.2.2]
          exact ⟨wordSlice Ω (bY + p.length + y₁.length) (bZ + z₀.length),
            wordSlice_append_split Ω (by omega) (by omega)⟩
        have huy₁_pre_pq : u ++ y₁ <+: p ∨ u ++ y₁ <+: q := by
          rcases hz₀ with rfl | rfl <;> [exact Or.inl huy₁_pre_z₀; exact Or.inr huy₁_pre_z₀]
        have hu_suf_y₀ : u <:+ y₀ := (List.drop_suffix d (flp p q x₁)).trans hfx₁_suf
        have huy₁_suf_take2 : u ++ y₁ <:+ ((y₀ :: y₁ :: ys).take 2).flatten := by
          rw [show ((y₀ :: y₁ :: ys).take 2).flatten = y₀ ++ y₁ by simp]
          exact isSuffix_append_same hu_suf_y₀
        have hY2 : IsSufSeq p q ((y₀ :: y₁ :: ys).take 2) := hY.1.take (by omega)
        have hmut := (hY2.mutation hc huy₁_pre_pq huy₁_suf_take2).2.2.2.1
        have hlast2 : ((y₀ :: y₁ :: ys).take 2)[((y₀ :: y₁ :: ys).take 2).length - 1]'(
            Nat.sub_lt hY2.pos_length Nat.zero_lt_one) = y₁ := by simp
        rw [hlast2, List.length_append, Nat.add_sub_cancel, List.take_left] at hmut
        have hx₁_b := hY.1.compWord_isAnyBorder hc (j := 1) le_rfl (by simp)
        have hu_suf_x₁ : u <:+ x₁ := by
          rcases (isAnyBorder_iff_suffix_and_prefix.mp hx₁_b).1 with hp | hq
          · exact isSuffix_of_le hmut.2.2.1 hp (by rw [hu_len, hx₁_len]; omega)
          · exact isSuffix_of_le hmut.2.2.2 hq (by rw [hu_len, hx₁_len]; omega)
        have hx₁_drop : x₁.drop d = u := by
          rw [List.suffix_iff_eq_drop.mp hu_suf_x₁, hx₁_len, hu_len]
          congr 1; omega
        conv_rhs => rw [hΩ_eq]
        dsimp [Ω']
        rw [List.append_assoc P x₁ Q, List.append_assoc P (flp p q x₁) Q,
          drop_append_of_ge P (x₁ ++ Q) (by rw [hP_len]; omega),
          drop_append_of_ge P (flp p q x₁ ++ Q) (by rw [hP_len]; omega),
          hP_len, List.drop_append_of_le_length (by rw [hx₁_len]; omega),
          List.drop_append_of_le_length (by rw [length_flp hpq, hx₁_len]; omega)]
        change x₁.drop d ++ Q = u ++ Q
        rw [hx₁_drop]
  have hZ_at : IsSufSeqAt p q Ω' Z bZ eZ := by
    refine ⟨hZ.1, hZ.2.1, by rw [hΩ'_len]; exact hZ.2.2.1, ?_⟩
    rw [wordSlice_eq_take_drop, hdrop_eq, ← wordSlice_eq_take_drop, hZ.2.2.2]
  exact ⟨hS_at, hZ_at, hflp_if_le⟩

private lemma sufSeqs_coflip_case2 {p q Ω y₀ y₁ : List A} {ys Z : List (List A)}
    {bY eY bZ eZ : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeqAt p q Ω (y₀ :: y₁ :: ys) bY eY)
    (hZ : IsSufSeqAt p q Ω Z bZ eZ) (hb : bY < bZ)
    (ih : ∀ Ω' bS bZ',
      IsSufSeqAt p q Ω' ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) bS eY →
      IsSufSeqAt p q Ω' Z bZ' eZ →
      SufSeqCoflipProp p q ((compWord p q (y₀ :: y₁ :: ys) 1 ++ y₁) :: ys) bS eY Z bZ' eZ) :
    SufSeqCoflipProp p q (y₀ :: y₁ :: ys) bY eY Z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  let x₁ := compWord p q (y₀ :: y₁ :: ys) 1
  have hy₀ : InPair p q y₀ := hY.1.head_inPair
  have hy₀_len : y₀.length = p.length := hy₀.length_eq hpq
  have hy₁_lt : y₁.length < p.length := hY.1.get_lt_length (j := 1) le_rfl (by simp)
  have hx₁_len : x₁.length = p.length - y₁.length := hY.1.length_compWord (j := 1) (by simp)
  have hx₁y₁ : InPair p q (x₁ ++ y₁) := compWord_one_append_inPair hY.1
  obtain ⟨hS_at, hZ_at, hflp_if_le⟩ := sufSeqs_coflip_case2_env hc hY hZ hb
  obtain ⟨ih_a, ih_b, ih_c⟩ := ih _ (bY + y₁.length) bZ hS_at hZ_at
  refine ⟨?_, ?_, ?_⟩
  · by_cases hinter : SliceIntersect bY eY bZ eZ
    · rw [sliceIntersect_iff, max_eq_right hb.le] at hinter
      rcases hZ.1.2.1 with ⟨z₀, zs, hZ_eq, hz₀⟩
      have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
      have hy₀_sl : IsSliceAt Ω y₀ bY (bY + y₀.length) := isSliceAt_head_of_cons hY.2
      have hz₀_sl : IsSliceAt Ω z₀ bZ (bZ + z₀.length) :=
        isSliceAt_head_of_cons (hZ_eq ▸ hZ.2)
      have hco0 := hc.inPair_coflip (isPre₁ := false) (isPre₂ := false) hy₀ hy₀_sl hz₀ hz₀_sl
      rw [wordsCoflipAt_def] at hco0
      let RY := sflp p q y₁ ++ (flipSufSeq p q ys).flatten
      have hFY : (flipAffixSeq p q false (y₀ :: y₁ :: ys)).flatten = sflp p q y₀ ++ RY := by
        simp [RY]
      have hFS : (flipAffixSeq p q false ((x₁ ++ y₁) :: ys)).flatten = flp p q x₁ ++ RY := by
        simpa [RY] using flipSufSeq_tailMerge_flatten hY.1
      rw [affixSeqsCoflip_def, slicesCoflip_iff, max_eq_right hb.le, Nat.sub_self, hFY]
      by_cases h_end_le : min eY eZ ≤ bY + p.length
      · have hsub0 := hco0.eq_on_subinterval (b := bZ) (e := min eY eZ)
          ⟨hb.le, le_rfl⟩ (by omega) ⟨by rw [hy₀_len]; omega, by rw [hz₀_len]; omega⟩
        rw [wordSlice_append_right (sflp p q y₀) RY (by rw [length_sflp hpq, hy₀_len]; omega)]
        have hFZ : (flipAffixSeq p q false Z).flatten =
            sflp p q z₀ ++ (flipSufSeq p q zs).flatten := by simp [hZ_eq]
        rw [hFZ, wordSlice_append_right (sflp p q z₀) _ (by rw [length_sflp hpq, hz₀_len]; omega)]
        simpa [Nat.sub_self] using hsub0
      · by_cases hbZ_ge : bY + p.length ≤ bZ
        · have hsubS := ih_a.eq_on_subinterval (b := bZ) (e := min eY eZ)
            ⟨by omega, le_rfl⟩ (by omega) ⟨min_le_left _ _, min_le_right _ _⟩
          rw [hFS] at hsubS
          have h1' : wordSlice (sflp p q y₀ ++ RY) (bZ - bY) (min eY eZ - bY) =
              wordSlice RY (bZ - (bY + p.length)) (min eY eZ - (bY + p.length)) := by
            have := wordSlice_append_left (sflp p q y₀) RY (bZ - (bY + p.length))
              (min eY eZ - (bY + p.length))
            rw [length_sflp hpq, hy₀_len] at this
            convert this using 2 <;> omega
          have h2' : wordSlice (flp p q x₁ ++ RY) (bZ - (bY + y₁.length))
              (min eY eZ - (bY + y₁.length)) =
              wordSlice RY (bZ - (bY + p.length)) (min eY eZ - (bY + p.length)) := by
            have := wordSlice_append_left (flp p q x₁) RY (bZ - (bY + p.length))
              (min eY eZ - (bY + p.length))
            rw [length_flp hpq, hx₁_len] at this
            convert this using 2 <;> omega
          rw [h1', ← h2']
          simpa [Nat.sub_self] using hsubS
        · rw [← wordSlice_append_split (sflp p q y₀ ++ RY) (k := p.length) (by omega) (by omega),
            ← wordSlice_append_split (flipAffixSeq p q false Z).flatten
              (k := bY + p.length - bZ) (by omega) (by omega)]
          congr 1
          · have hsub0 := hco0.eq_on_subinterval (b := bZ) (e := bY + p.length)
              ⟨hb.le, le_rfl⟩ (by omega) ⟨by rw [hy₀_len], by rw [hz₀_len]; omega⟩
            rw [wordSlice_append_right (sflp p q y₀) RY (by rw [length_sflp hpq, hy₀_len])]
            have hFZ : (flipAffixSeq p q false Z).flatten =
                sflp p q z₀ ++ (flipSufSeq p q zs).flatten := by simp [hZ_eq]
            rw [hFZ, wordSlice_append_right (sflp p q z₀) _
              (by rw [length_sflp hpq, hz₀_len]; omega)]
            simpa [Nat.sub_self] using hsub0
          · have hsubS := ih_a.eq_on_subinterval (b := bY + p.length) (e := min eY eZ)
              ⟨by omega, by omega⟩ (by omega) ⟨min_le_left _ _, min_le_right _ _⟩
            rw [hFS] at hsubS
            have h1' : wordSlice (sflp p q y₀ ++ RY) p.length (min eY eZ - bY) =
                wordSlice RY 0 (min eY eZ - (bY + p.length)) := by
              have := wordSlice_append_left (sflp p q y₀) RY 0 (min eY eZ - (bY + p.length))
              rw [length_sflp hpq, hy₀_len] at this
              convert this using 2; omega
            have h2' : wordSlice (flp p q x₁ ++ RY) (bY + p.length - (bY + y₁.length))
                (min eY eZ - (bY + y₁.length)) =
                wordSlice RY 0 (min eY eZ - (bY + p.length)) := by
              have := wordSlice_append_left (flp p q x₁) RY 0 (min eY eZ - (bY + p.length))
              rw [length_flp hpq, hx₁_len] at this
              convert this using 2 <;> omega
            rw [h1', ← h2', hsubS]
    · exact affixSeqsCoflip_of_not_intersect p q (y₀ :: y₁ :: ys) Z hinter
  · intro j k hj hk hov
    cases k with
    | zero =>
      rcases hZ.1.2.1 with ⟨z₀, zs, rfl, hz₀⟩
      exact ⟨z₀, hz₀, by simp⟩
    | succ m =>
      rw [sliceBeforeOverlap_iff] at hov
      rcases hov with ⟨h_b_lt, h_ov, h_e_le⟩
      have hj_pos : 1 ≤ j := by
        cases j with
        | zero =>
          exfalso
          rcases hZ.1.2.1 with ⟨z₀, zs, hZ_eq, hz₀⟩
          have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
          rw [affixElemEnd_eq_add (by simp), affixElemStart_zero, List.getElem_cons_zero, hy₀_len,
            hZ_eq, affixElemStart_def, sufSeqElemStart_cons_succ, hz₀_len] at h_ov
          omega
        | succ _ => omega
      have hS_st := tailMerge_elemStart_le hY.1 bY hj_pos
      have hS_en := tailMerge_elemEnd hY.1 bY hj_pos
      exact ih_b (j - 1) (m + 1) (by simp at hj ⊢; omega) hk ⟨by omega, by omega, by omega⟩
  · intro j k hj hk hov
    rw [sliceBeforeOverlap_iff] at hov
    rcases hov with ⟨h_b_lt, h_ov, h_e_le⟩
    rcases j with _ | _ | m
    · rw [affixElemStart_zero] at h_b_lt
      have := le_affixElemStart bZ Z k; omega
    · rcases hZ.1.2.1 with ⟨z₀, zs, hZ_eq, hz₀⟩
      have hz₀_len : z₀.length = p.length := hz₀.length_eq hpq
      have hk0 : k = 0 := by
        cases k with
        | zero => rfl
        | succ r =>
          rw [hZ_eq, affixElemStart_def, sufSeqElemStart_cons_succ, hz₀_len,
            affixElemStart_def, sufSeqElemStart_cons_succ, sufSeqElemStart_zero, hy₀_len]
            at h_b_lt
          omega
      subst hk0
      rw [hZ_eq, affixElemEnd_eq_add (by simp), affixElemStart_zero, List.getElem_cons_zero,
        hz₀_len, affixElemEnd_def, sufSeqElemEnd_cons_succ,
        sufSeqElemEnd_eq_add (Y := y₁ :: ys) (k := 0) (by simp), sufSeqElemStart_zero,
        List.getElem_cons_zero, hy₀_len] at h_e_le
      have hx₁_suf_y₀ : x₁ <:+ y₀ := by
        have hfx := flp_compWord_one_isSuffix hc hY.1
        rwa [hflp_if_le (by omega)] at hfx
      refine ⟨x₁ ++ y₁, hx₁y₁, ?_⟩
      rw [show ((y₀ :: y₁ :: ys).take 2).flatten = y₀ ++ y₁ by simp]
      exact isSuffix_append_same hx₁_suf_y₀
    · have hS_st := tailMerge_elemStart_eq hY.1 bY (j := m + 1 + 1) (by omega)
      have hS_en := tailMerge_elemEnd hY.1 bY (j := m + 1 + 1) (by omega)
      rw [Nat.add_sub_cancel] at hS_st hS_en
      obtain ⟨r, hr, hsufS⟩ := ih_c (m + 1) k (by simp at hj ⊢; omega) hk
        ⟨by omega, by omega, by omega⟩
      exact ⟨r, hr, tail_merge_inPair_suffix hc hY.1 (by omega) hj hr hsufS⟩

private lemma sufSeqs_coflip_step_le {p q : List A} (hc : IsCompatible p q) {N : ℕ}
    (ih : ∀ M, M < N → ∀ (Ω : List A) (Y : List (List A)) (bY eY : ℕ)
      (Z : List (List A)) (bZ eZ : ℕ),
      Y.length + Z.length = M → IsSufSeqAt p q Ω Y bY eY → IsSufSeqAt p q Ω Z bZ eZ →
      SufSeqCoflipProp p q Y bY eY Z bZ eZ)
    (Ω : List A) (Y : List (List A)) (bY eY : ℕ) (Z : List (List A)) (bZ eZ : ℕ)
    (hN : Y.length + Z.length = N) (hb : bY ≤ bZ)
    (hY : IsSufSeqAt p q Ω Y bY eY) (hZ : IsSufSeqAt p q Ω Z bZ eZ) :
    SufSeqCoflipProp p q Y bY eY Z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  rcases Y with _ | ⟨y₀, _ | ⟨y₁, ys⟩⟩
  · exact absurd rfl hY.1.ne_nil
  · exact sufSeqs_coflip_singleton_left hc hY hZ hb
  · rcases Nat.eq_or_lt_of_le hb with rfl | hlt
    · rcases Z with _ | ⟨z₀, _ | ⟨z₁, zs⟩⟩
      · exact absurd rfl hZ.1.ne_nil
      · exact (sufSeqs_coflip_singleton_left hc hZ hY le_rfl).symm
      · have hy₀_len : y₀.length = p.length := hY.1.head_inPair.length_eq hpq
        have hz₀_len : z₀.length = p.length := hZ.1.head_inPair.length_eq hpq
        have hy₀_eq_z₀ : y₀ = z₀ := by
          have hy₀_sl := isSliceAt_head_of_cons hY.2
          have hz₀_sl := isSliceAt_head_of_cons hZ.2
          rw [hy₀_len] at hy₀_sl; rw [hz₀_len] at hz₀_sl
          exact hy₀_sl.eq_of_eq_pos hz₀_sl
        have hS_at := isSufSeqAt_tail_merge_case1 hc hY
        have hT_at : IsSufSeqAt p q (Ω.take bY ++ sflp p q y₀ ++ Ω.drop (bY + p.length))
            ((compWord p q (z₀ :: z₁ :: zs) 1 ++ z₁) :: zs) (bY + z₁.length) eZ := by
          rw [hy₀_eq_z₀]; exact isSufSeqAt_tail_merge_case1 hc hZ
        have hih := ih ((ys.length + 1) + (zs.length + 1)) (by simp at hN; omega)
          _ _ _ eY _ _ eZ rfl hS_at hT_at
        refine ⟨?_, fun j k hj hk hov ↦ sufSeqs_coflip_case1_dir hc hY.1 hZ.1 hj hk hov hih.2.1,
          fun j k hj hk hov ↦ sufSeqs_coflip_case1_dir hc hZ.1 hY.1 hk hj hov hih.symm.2.1⟩
        let RY := sflp p q y₁ ++ (flipSufSeq p q ys).flatten
        let RZ := sflp p q z₁ ++ (flipSufSeq p q zs).flatten
        have hy₁_lt : y₁.length < p.length := hY.1.get_lt_length (j := 1) le_rfl (by simp)
        have hz₁_lt : z₁.length < p.length := hZ.1.get_lt_length (j := 1) le_rfl (by simp)
        have hx₁_len : (compWord p q (y₀ :: y₁ :: ys) 1).length = p.length - y₁.length :=
          hY.1.length_compWord (j := 1) (by simp)
        have hw₁_len : (compWord p q (z₀ :: z₁ :: zs) 1).length = p.length - z₁.length :=
          hZ.1.length_compWord (j := 1) (by simp)
        have heY_ge : bY + p.length ≤ eY := by
          have := hY.2.end_eq; simp only [List.flatten_cons, List.length_append, hy₀_len] at this
          omega
        have heZ_ge : bY + p.length ≤ eZ := by
          have := hZ.2.end_eq; simp only [List.flatten_cons, List.length_append, hz₀_len] at this
          omega
        have hsub := hih.1.eq_on_subinterval (b := bY + p.length) (e := min eY eZ)
          ⟨by omega, by omega⟩ (le_min heY_ge heZ_ge) ⟨min_le_left _ _, min_le_right _ _⟩
        rw [flipAffixSeq_false, flipAffixSeq_false, flipSufSeq_tailMerge_flatten hY.1,
          flipSufSeq_tailMerge_flatten hZ.1] at hsub
        change wordSlice (flp p q (compWord p q (y₀ :: y₁ :: ys) 1) ++ RY) _ _ =
          wordSlice (flp p q (compWord p q (z₀ :: z₁ :: zs) 1) ++ RZ) _ _ at hsub
        have h1' : wordSlice (flp p q (compWord p q (y₀ :: y₁ :: ys) 1) ++ RY)
            (bY + p.length - (bY + y₁.length)) (min eY eZ - (bY + y₁.length)) =
            RY.take (min eY eZ - (bY + p.length)) := by
          have := wordSlice_append_left (flp p q (compWord p q (y₀ :: y₁ :: ys) 1)) RY
            0 (min eY eZ - (bY + p.length))
          rw [length_flp hpq, hx₁_len, wordSlice_zero_left] at this
          convert this using 2 <;> omega
        have h2' : wordSlice (flp p q (compWord p q (z₀ :: z₁ :: zs) 1) ++ RZ)
            (bY + p.length - (bY + z₁.length)) (min eY eZ - (bY + z₁.length)) =
            RZ.take (min eY eZ - (bY + p.length)) := by
          have := wordSlice_append_left (flp p q (compWord p q (z₀ :: z₁ :: zs) 1)) RZ
            0 (min eY eZ - (bY + p.length))
          rw [length_flp hpq, hw₁_len, wordSlice_zero_left] at this
          convert this using 2 <;> omega
        rw [h1', h2'] at hsub
        rw [affixSeqsCoflip_def, slicesCoflip_iff, max_self, Nat.sub_self, wordSlice_zero_left,
          wordSlice_zero_left]
        have hFY : (flipAffixSeq p q false (y₀ :: y₁ :: ys)).flatten = sflp p q y₀ ++ RY := by
          simp [RY]
        have hFZ : (flipAffixSeq p q false (z₀ :: z₁ :: zs)).flatten = sflp p q y₀ ++ RZ := by
          simp [RZ, ← hy₀_eq_z₀]
        have hlen_sy0 : (sflp p q y₀).length = p.length := by rw [length_sflp hpq, hy₀_len]
        rw [hFY, hFZ, take_append_of_ge (sflp p q y₀) RY (by rw [hlen_sy0]; omega),
          take_append_of_ge (sflp p q y₀) RZ (by rw [hlen_sy0]; omega), hlen_sy0,
          show min eY eZ - bY - p.length = min eY eZ - (bY + p.length) by omega, hsub]
    · refine sufSeqs_coflip_case2 hc hY hZ hlt fun Ω' bS bZ' hS_at hZ_at ↦ ?_
      exact ih ((ys.length + 1) + Z.length) (by simp at hN; omega) Ω' _ bS eY Z bZ' eZ rfl
        hS_at hZ_at

/-- Coflipping and suffix-containment theorem for pairs of `{p, q}`-suffix sequences
(`lem-SufSeqsCoflip`): if `{p, q}` is compatible and `Y`, `Z` are `{p, q}`-suffix sequences
inside `Ω`, then:
- `Y` and `Z` coflip inside `Ω`;
- if `Y[j]` begins strictly before and overlaps `Z[k]`, some `t ∈ {p, q}` is a suffix of
  `(Z.take (k + 1)).flatten`;
- if `Z[k]` begins strictly before and overlaps `Y[j]`, some `t ∈ {p, q}` is a suffix of
  `(Y.take (j + 1)).flatten`. -/
theorem sufSeqs_coflip {p q Ω : List A} {Y Z : List (List A)} {bY eY bZ eZ : ℕ}
    (hc : IsCompatible p q) (hY : IsSufSeqAt p q Ω Y bY eY) (hZ : IsSufSeqAt p q Ω Z bZ eZ) :
    AffixSeqsCoflip p q false Y bY eY false Z bZ eZ ∧
    (∀ j k (_ : j < Y.length) (_ : k < Z.length),
      SliceBeforeOverlap (affixElemStart bY Y j) (affixElemEnd bY Y j)
        (affixElemStart bZ Z k) (affixElemEnd bZ Z k) →
      ∃ t, InPair p q t ∧ t <:+ (Z.take (k + 1)).flatten) ∧
    (∀ j k (_ : j < Y.length) (_ : k < Z.length),
      SliceBeforeOverlap (affixElemStart bZ Z k) (affixElemEnd bZ Z k)
        (affixElemStart bY Y j) (affixElemEnd bY Y j) →
      ∃ t, InPair p q t ∧ t <:+ (Y.take (j + 1)).flatten) := by
  have hmain : ∀ N : ℕ, ∀ (Ω' : List A) (Y' : List (List A)) (bY' eY' : ℕ)
      (Z' : List (List A)) (bZ' eZ' : ℕ),
      Y'.length + Z'.length = N → IsSufSeqAt p q Ω' Y' bY' eY' → IsSufSeqAt p q Ω' Z' bZ' eZ' →
      SufSeqCoflipProp p q Y' bY' eY' Z' bZ' eZ' := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro Ω' Y' bY' eY' Z' bZ' eZ' hN hY' hZ'
      rcases le_total bY' bZ' with hb | hb
      · exact sufSeqs_coflip_step_le hc ih Ω' Y' bY' eY' Z' bZ' eZ' hN hb hY' hZ'
      · exact (sufSeqs_coflip_step_le hc ih Ω' Z' bZ' eZ' Y' bY' eY' (by omega) hb hZ' hY').symm
  exact hmain (Y.length + Z.length) Ω Y bY eY Z bZ eZ rfl hY hZ

/-- Right-to-left dual of `sufSeqs_coflip` for pairs of `{p, q}`-prefix sequences inside `Ω`:
- `Y` and `Z` coflip inside `Ω`;
- if `Z[k]` overlaps `Y[j]` and `Y[j]` ends strictly after `Z[k]`, some `t ∈ {p, q}` is a prefix
  of `(Z.drop k).flatten`;
- if `Y[j]` overlaps `Z[k]` and `Z[k]` ends strictly after `Y[j]`, some `t ∈ {p, q}` is a prefix
  of `(Y.drop j).flatten`. -/
theorem preSeqs_coflip {p q Ω : List A} {Y Z : List (List A)} {bY eY bZ eZ : ℕ}
    (hc : IsCompatible p q) (hY : IsPreSeqAt p q Ω Y bY eY) (hZ : IsPreSeqAt p q Ω Z bZ eZ) :
    AffixSeqsCoflip p q true Y bY eY true Z bZ eZ ∧
    (∀ j k (_ : j < Y.length) (_ : k < Z.length),
      SliceOverlap (affixElemStart bZ Z k) (affixElemEnd bZ Z k)
        (affixElemStart bY Y j) (affixElemEnd bY Y j) →
      affixElemEnd bZ Z k < affixElemEnd bY Y j →
      ∃ t, InPair p q t ∧ t <+: (Z.drop k).flatten) ∧
    (∀ j k (_ : j < Y.length) (_ : k < Z.length),
      SliceOverlap (affixElemStart bY Y j) (affixElemEnd bY Y j)
        (affixElemStart bZ Z k) (affixElemEnd bZ Z k) →
      affixElemEnd bY Y j < affixElemEnd bZ Z k →
      ∃ t, InPair p q t ∧ t <+: (Y.drop j).flatten) := by
  have hpq : p.length = q.length := hc.length_eq
  let L := Ω.length
  have hYr : IsSufSeqAt p.reverse q.reverse Ω.reverse (revWordSeq Y) (L - eY) (L - bY) :=
    (isPreSeqAt_reverse_iff hY.2.1 hY.2.2.1).mpr hY
  have hZr : IsSufSeqAt p.reverse q.reverse Ω.reverse (revWordSeq Z) (L - eZ) (L - bZ) :=
    (isPreSeqAt_reverse_iff hZ.2.1 hZ.2.2.1).mpr hZ
  obtain ⟨ha_r, hb_r, hc_r⟩ := sufSeqs_coflip hc.reverse hYr hZr
  refine ⟨(affixSeqsCoflip_reverse_iff hpq hY.2.1 hY.2.2.1 hZ.2.1 hZ.2.2.1
      hY.2.length_eq hZ.2.length_eq).mp ha_r, ?_, ?_⟩
  · intro j k hj hk hov hlt
    let j' := Y.length - 1 - j
    let k' := Z.length - 1 - k
    have hj' : j' < (revWordSeq Y).length := by rw [length_revWordSeq]; omega
    have hk' : k' < (revWordSeq Z).length := by rw [length_revWordSeq]; omega
    have hov_r : SliceBeforeOverlap
        (affixElemStart (L - eY) (revWordSeq Y) j') (affixElemEnd (L - eY) (revWordSeq Y) j')
        (affixElemStart (L - eZ) (revWordSeq Z) k') (affixElemEnd (L - eZ) (revWordSeq Z) k') := by
      rw [affixElemStart_revWordSeq hY.2 hj, affixElemEnd_revWordSeq hY.2 hj,
        affixElemStart_revWordSeq hZ.2 hk, affixElemEnd_revWordSeq hZ.2 hk,
        sliceBeforeOverlap_reverse_iff ((affixElemEnd_le hY.2 j).trans hY.2.2.1)]
      exact ⟨hov, hlt⟩
    obtain ⟨tr, htr_in, htr_suf⟩ := hb_r j' k' hj' hk' hov_r
    rw [revWordSeq_take, show Z.length - (k' + 1) = k by omega, flatten_revWordSeq] at htr_suf
    exact ⟨tr.reverse, inPair_reverse.mp (by simpa using htr_in),
      List.reverse_suffix.mp (by simpa using htr_suf)⟩
  · intro j k hj hk hov hlt
    let j' := Y.length - 1 - j
    let k' := Z.length - 1 - k
    have hj' : j' < (revWordSeq Y).length := by rw [length_revWordSeq]; omega
    have hk' : k' < (revWordSeq Z).length := by rw [length_revWordSeq]; omega
    have hov_r : SliceBeforeOverlap
        (affixElemStart (L - eZ) (revWordSeq Z) k') (affixElemEnd (L - eZ) (revWordSeq Z) k')
        (affixElemStart (L - eY) (revWordSeq Y) j') (affixElemEnd (L - eY) (revWordSeq Y) j') := by
      rw [affixElemStart_revWordSeq hY.2 hj, affixElemEnd_revWordSeq hY.2 hj,
        affixElemStart_revWordSeq hZ.2 hk, affixElemEnd_revWordSeq hZ.2 hk,
        sliceBeforeOverlap_reverse_iff ((affixElemEnd_le hZ.2 k).trans hZ.2.2.1)]
      exact ⟨hov, hlt⟩
    obtain ⟨tr, htr_in, htr_suf⟩ := hc_r j' k' hj' hk' hov_r
    rw [revWordSeq_take, show Y.length - (j' + 1) = j by omega, flatten_revWordSeq] at htr_suf
    exact ⟨tr.reverse, inPair_reverse.mp (by simpa using htr_in),
      List.reverse_suffix.mp (by simpa using htr_suf)⟩

end SufSeqsCoflip

section CoflipIfInside

variable {A : Type*}

/-- Lemma `lem-coflipIfInside`: if `{p, q}` is compatible, `Y` is a `{p, q}`-suffix sequence
inside `Ω`, and `Y[j]` lies inside a `{p, q}`-prefix `z` inside `Ω`, then `Y[j]` (as a suffix)
and `z` (as a prefix) coflip inside `Ω`. -/
theorem coflip_of_elem_inside_prefix {p q Ω z : List A} {Y : List (List A)}
    {bY eY j bZ eZ : ℕ} (hc : IsCompatible p q)
    (hY : IsSufSeqAt p q Ω Y bY eY) (hj : j < Y.length)
    (hz_pre : z <+: p ∨ z <+: q) (hz_slice : IsSliceAt Ω z bZ eZ)
    (hin : SliceInside (affixElemStart bY Y j) (affixElemEnd bY Y j) bZ eZ) :
    WordsCoflipAt p q false Y[j] (affixElemStart bY Y j) (affixElemEnd bY Y j) true z bZ eZ := by
  have hpq : p.length = q.length := hc.length_eq
  let sj := affixElemStart bY Y j
  let ej := affixElemEnd bY Y j
  rw [sliceInside_iff] at hin
  have hz_le_p : z.length ≤ p.length := by
    rcases hz_pre with hp | hq
    · exact hp.length_le
    · exact hpq ▸ hq.length_le
  have hz_len : z.length = eZ - bZ := hz_slice.length_eq
  have hej_ge_p : bY + p.length ≤ ej := by
    have hm := affixElemEnd_mono (b := bY) (S := Y) (Nat.zero_le j)
    rwa [affixElemEnd_eq_add hY.1.pos_length, affixElemStart_zero,
      hY.1.head_inPair.length_eq hpq] at hm
  have hbY_le_bZ : bY ≤ bZ := by omega
  have hej_le_eY : ej ≤ eY := affixElemEnd_le hY.2 j
  let v := wordSlice Ω bZ ej
  have hv_len : v.length = ej - bZ := length_wordSlice_of_le Ω (hin.2.trans hz_slice.2.1)
  have hv_pre_z : v <+: z := by
    rw [← hz_slice.2.2]
    exact ⟨wordSlice Ω ej eZ,
      wordSlice_append_split Ω (hin.1.trans (affixElemStart_le_end bY Y j)) hin.2⟩
  have hv_pre : v <+: p ∨ v <+: q := by
    rcases hz_pre with hp | hq
    · exact Or.inl (hv_pre_z.trans hp)
    · exact Or.inr (hv_pre_z.trans hq)
  have htake_sl : wordSlice Ω bY ej = (Y.take (j + 1)).flatten := by
    have hej_le' : bY + sufSeqElemEnd Y j ≤ eY := by simpa [ej, affixElemEnd_def] using hej_le_eY
    have hw := wordSlice_wordSlice (w := Ω) (a := bY) (b := eY) (i := 0)
      (j := sufSeqElemEnd Y j) hej_le'
    rw [Nat.add_zero, ← affixElemEnd_def, hY.2.2.2] at hw
    rw [← hw]
    simpa [sufSeqElemEnd_def] using wordSlice_zero_sufSeqElemStart Y (j + 1)
  have hv_suf : v <:+ (Y.take (j + 1)).flatten := by
    rw [← htake_sl]
    exact ⟨wordSlice Ω bY bZ,
      wordSlice_append_split Ω hbY_le_bZ (hin.1.trans (affixElemStart_le_end bY Y j))⟩
  have hYj1 : IsSufSeq p q (Y.take (j + 1)) := hY.1.take (Nat.succ_pos j)
  have hfv_suf : flp p q v <:+ (flipSufSeq p q (Y.take (j + 1))).flatten :=
    (hYj1.mutation hc hv_pre hv_suf).2.2.1 _ (isMutation_refl _ _ _)
  have htk_j1 : Y.take (j + 1) = Y.take j ++ [Y[j]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]; rfl
  have hsyj_suf : sflp p q Y[j] <:+ (flipSufSeq p q (Y.take (j + 1))).flatten := by
    rw [htk_j1, flipSufSeq_append, List.flatten_append, flipSufSeq_cons, flipSufSeq_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
    exact List.suffix_append _ _
  have hej_eq : ej = sj + Y[j].length := affixElemEnd_eq_add hj
  have hsyj_suf_fv : sflp p q Y[j] <:+ flp p q v := by
    rw [← List.reverse_prefix] at hsyj_suf hfv_suf ⊢
    rw [List.prefix_iff_eq_take] at hsyj_suf hfv_suf ⊢
    have htk := congrArg (List.take (sflp p q Y[j]).reverse.length) hfv_suf
    have hle_len : (sflp p q Y[j]).reverse.length ≤ (flp p q v).reverse.length := by
      rw [List.length_reverse, List.length_reverse, length_sflp hpq, length_flp hpq, hv_len]
      omega
    rw [List.take_take, Nat.min_eq_left hle_len] at htk
    exact hsyj_suf.trans htk.symm
  have hpflp_v : flp p q v = (pflp p q z).take (ej - bZ) := by
    rw [flp_def]
    obtain ⟨bz, hbz⟩ : ∃ bz : Bool, z <+: pickPair p q bz := by
      rcases hz_pre with hp | hq <;> [exact ⟨false, hp⟩; exact ⟨true, hq⟩]
    rw [pflp_of_isPrefix_pickPair (hv_pre_z.trans hbz), pflp_of_isPrefix_pickPair hbz,
      List.take_take, hv_len, Nat.min_eq_left (by omega)]
  have hsyj_eq : sflp p q Y[j] = wordSlice (pflp p q z) (sj - bZ) (ej - bZ) := by
    rw [List.suffix_iff_eq_drop.mp hsyj_suf_fv, length_flp hpq, length_sflp hpq, hpflp_v, hv_len,
      show ej - bZ - Y[j].length = sj - bZ by omega, wordSlice_def]
  rw [wordsCoflipAt_def, slicesCoflip_iff]
  simp only [Bool.false_eq_true, ↓reduceIte, max_eq_left hin.1, min_eq_left hin.2, Nat.sub_self,
    wordSlice_zero_left]
  rw [show ej - sj = (sflp p q Y[j]).length by rw [length_sflp hpq]; omega, List.take_length]
  exact hsyj_eq

/-- Right-to-left dual of `coflip_of_elem_inside_prefix`: if `{p, q}` is compatible, `Z` is a
`{p, q}`-prefix sequence inside `Ω`, and `Z[k]` lies inside a `{p, q}`-suffix `y` inside `Ω`,
then `Z[k]` (as a prefix) and `y` (as a suffix) coflip inside `Ω`. -/
theorem coflip_of_elem_inside_suffix {p q Ω y : List A} {Z : List (List A)}
    {bZ eZ k bY eY : ℕ} (hc : IsCompatible p q)
    (hZ : IsPreSeqAt p q Ω Z bZ eZ) (hk : k < Z.length)
    (hy_suf : y <:+ p ∨ y <:+ q) (hy_slice : IsSliceAt Ω y bY eY)
    (hin : SliceInside (affixElemStart bZ Z k) (affixElemEnd bZ Z k) bY eY) :
    WordsCoflipAt p q true Z[k] (affixElemStart bZ Z k) (affixElemEnd bZ Z k) false y bY eY := by
  have hpq : p.length = q.length := hc.length_eq
  let L := Ω.length
  have hZr : IsSufSeqAt p.reverse q.reverse Ω.reverse (revWordSeq Z) (L - eZ) (L - bZ) :=
    (isPreSeqAt_reverse_iff hZ.2.1 hZ.2.2.1).mpr hZ
  let j := Z.length - 1 - k
  have hj : j < (revWordSeq Z).length := by rw [length_revWordSeq]; omega
  have hy_pre_r : y.reverse <+: p.reverse ∨ y.reverse <+: q.reverse := by
    simpa [List.reverse_prefix] using hy_suf
  have hst_r : affixElemStart (L - eZ) (revWordSeq Z) j = L - affixElemEnd bZ Z k :=
    affixElemStart_revWordSeq hZ.2 hk
  have hend_r : affixElemEnd (L - eZ) (revWordSeq Z) j = L - affixElemStart bZ Z k :=
    affixElemEnd_revWordSeq hZ.2 hk
  rw [sliceInside_iff] at hin
  have heY_le : eY ≤ L := hy_slice.2.1
  have hsk_le : affixElemStart bZ Z k ≤ affixElemEnd bZ Z k := affixElemStart_le_end bZ Z k
  have hin_r : SliceInside (affixElemStart (L - eZ) (revWordSeq Z) j)
      (affixElemEnd (L - eZ) (revWordSeq Z) j) (L - eY) (L - bY) := by
    rw [sliceInside_iff, hst_r, hend_r]; exact ⟨by omega, by omega⟩
  have hres := coflip_of_elem_inside_prefix hc.reverse hZr hj hy_pre_r hy_slice.reverse hin_r
  have hget_r : (revWordSeq Z)[j]'hj = Z[k].reverse := by
    rw [getElem_revWordSeq (by omega)]; congr 2; omega
  rw [hget_r, hst_r, hend_r] at hres
  exact (wordsCoflipAt_reverse_iff (L := L) (isPre₁ := true) (isPre₂ := false) hpq
    hsk_le (hin.2.trans heY_le) hy_slice.1 heY_le
    (by rw [affixElemEnd_eq_add hk]; omega) hy_slice.length_eq).mp hres

end CoflipIfInside

end Papers.arxiv_2610_31967
