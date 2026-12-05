module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_31967.Swap
import Mathlib.Data.List.Infix

/-!
# Prefix Sequences and Tightness Preservation

This module formalizes the right-to-left dual theory of `{p, q}`-prefix sequences (`revWordSeq`,
`flipPreSeq`, `IsPreSeq`, `IsTightPreSeq`, `IsFlipChoicePre`, `IsMutationPre`, `compWordPre`,
and their flip, mutation, and swap theorems via exact reversal duality) and proves tightness
preservation under flipping (`lem-tightAfterFlip`) from Sections 2.2, 4, and 7 of Ramin Naimi,
*Swapping compatible words* (`arXiv:2610.31967`).

## Main declarations

- `Papers.arxiv_2610_31967.revWordSeq`, `Papers.arxiv_2610_31967.flipPreSeq`,
  `Papers.arxiv_2610_31967.IsPreSeq`, `Papers.arxiv_2610_31967.IsTightPreSeq`,
`Papers.arxiv_2610_31967.IsFlipChoicePre`, `Papers.arxiv_2610_31967.IsMutationPre`,
  `Papers.arxiv_2610_31967.compWordPre`: right-to-left prefix sequence
  API and exact reversal equivalences.
- `Papers.arxiv_2610_31967.IsPreSeq.flip`, `Papers.arxiv_2610_31967.IsPreSeq.mutation`,
  `Papers.arxiv_2610_31967.IsPreSeq.swap`: prefix-sequence flip,
  mutation, and swap theorems.
- `Papers.arxiv_2610_31967.IsTightSufSeq.flip`, `Papers.arxiv_2610_31967.IsTightPreSeq.flip`:
  tightness preservation under flipping.

## Source correspondence

- Section 2.2 (`subsec-fullAlgo`): `IsPreSeq`, `IsTightPreSeq`, `flipPreSeq`.
- `lem-tightAfterFlip` -> `Papers.arxiv_2610_31967.IsTightSufSeq.flip`,
  `Papers.arxiv_2610_31967.IsTightPreSeq.flip`.

## Formalization Notes

- **Tightness 1-letter boundary (`IsTightPreSeq`)**: As in `IsTightSufSeq`, the strict 1-based
  closed inequality in `WS-arxiv-2026-10-22.tex` is repaired in 0-based half-open intervals so
  `IsTightPreSeq` forbids `0 < i ∧ i < Z[k].length ∧ Z[k].length < i + t.length` in
  `Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten`, preserving exact reversal duality with
  `IsTightSufSeq`.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section PrefixSequencesPrivate

variable {A : Type*}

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

private lemma eq_of_isSuffix_len {a b c : List A}
    (ha : a <:+ c) (hb : b <:+ c) (hlen : a.length = b.length) : a = b := by
  rw [List.suffix_iff_eq_drop.mp ha, List.suffix_iff_eq_drop.mp hb, hlen]

private lemma pickPair_flip_nil_mid {p q a b : List A} (hpq : p.length = q.length) {tag : Bool}
    (h : a ++ b = pickPair p q tag) :
    pflp p q a ++ sflp p q b = pickPair p q (!tag) := by
  have h1 := pickPair_eq_pflp_mflp_sflp hpq (α := a) (β := []) (γ := b) (by simpa using h)
  rw [mflp_nil_mid, List.append_nil] at h1
  exact h1.symm

end PrefixSequencesPrivate

section PrefixSequences

variable {A : Type*}

/-- Entrywise reversal and sequence reversal `Z.reverse.map List.reverse`, sending right-to-left
prefix sequences to left-to-right suffix sequences. -/
def revWordSeq (Z : List (List A)) : List (List A) := Z.reverse.map List.reverse

lemma revWordSeq_def (Z : List (List A)) : revWordSeq Z = Z.reverse.map List.reverse := rfl

@[simp, grind =] lemma revWordSeq_nil : revWordSeq ([] : List (List A)) = [] := rfl

@[simp, grind =] lemma revWordSeq_singleton (z : List A) : revWordSeq [z] = [z.reverse] := rfl

@[simp, grind =] lemma revWordSeq_append (Z₁ Z₂ : List (List A)) :
    revWordSeq (Z₁ ++ Z₂) = revWordSeq Z₂ ++ revWordSeq Z₁ := by
  simp [revWordSeq_def]

@[simp, grind =] lemma revWordSeq_cons (z : List A) (Z : List (List A)) :
    revWordSeq (z :: Z) = revWordSeq Z ++ [z.reverse] := by
  simp [revWordSeq_def]

@[simp, grind =] lemma length_revWordSeq (Z : List (List A)) :
    (revWordSeq Z).length = Z.length := by
  simp [revWordSeq_def]

@[simp, grind =] lemma revWordSeq_revWordSeq (Z : List (List A)) :
    revWordSeq (revWordSeq Z) = Z := by
  simp [revWordSeq_def, List.map_reverse, List.map_map]

@[simp, grind =] lemma flatten_revWordSeq (Z : List (List A)) :
    (revWordSeq Z).flatten = Z.flatten.reverse := by
  induction Z with
  | nil => simp
  | cons z Z ih => simp [ih]

lemma mem_revWordSeq {Z : List (List A)} {w : List A} :
    w ∈ revWordSeq Z ↔ w.reverse ∈ Z := by
  simp only [revWordSeq_def, List.mem_map, List.mem_reverse]
  constructor
  · rintro ⟨u, hu, rfl⟩; simpa using hu
  · intro hw; exact ⟨w.reverse, hw, List.reverse_reverse w⟩

lemma revWordSeq_take (Z : List (List A)) (k : ℕ) :
    (revWordSeq Z).take k = revWordSeq (Z.drop (Z.length - k)) := by
  rw [revWordSeq_def, revWordSeq_def, ← List.map_take, List.take_reverse]

lemma revWordSeq_drop (Z : List (List A)) (k : ℕ) :
    (revWordSeq Z).drop k = revWordSeq (Z.take (Z.length - k)) := by
  rw [revWordSeq_def, revWordSeq_def, ← List.map_drop, List.drop_reverse]

lemma getElem_revWordSeq {Z : List (List A)} {k : ℕ} (hk : k < Z.length) :
    (revWordSeq Z)[k]'(by simpa using hk) = (Z[Z.length - 1 - k]'(by omega)).reverse := by
  simp only [revWordSeq_def, List.getElem_map, List.getElem_reverse]

/-- Flips every element of a `{p, q}`-prefix sequence as a prefix of `p` or `q`. -/
noncomputable def flipPreSeq (p q : List A) (Z : List (List A)) : List (List A) :=
  Z.map (pflp p q)

lemma flipPreSeq_def (p q : List A) (Z : List (List A)) :
    flipPreSeq p q Z = Z.map (pflp p q) := rfl

@[simp, grind =] lemma flipPreSeq_nil (p q : List A) : flipPreSeq p q [] = [] := rfl

@[simp, grind =] lemma flipPreSeq_cons (p q z : List A) (zs : List (List A)) :
    flipPreSeq p q (z :: zs) = pflp p q z :: flipPreSeq p q zs := rfl

@[simp, grind =] lemma flipPreSeq_append (p q : List A) (Z₁ Z₂ : List (List A)) :
    flipPreSeq p q (Z₁ ++ Z₂) = flipPreSeq p q Z₁ ++ flipPreSeq p q Z₂ :=
  List.map_append

@[simp, grind =] lemma length_flipPreSeq (p q : List A) (Z : List (List A)) :
    (flipPreSeq p q Z).length = Z.length := by
  simp [flipPreSeq_def]

lemma flipPreSeq_take (p q : List A) (Z : List (List A)) (k : ℕ) :
    (flipPreSeq p q Z).take k = flipPreSeq p q (Z.take k) :=
  List.map_take.symm

lemma flipPreSeq_drop (p q : List A) (Z : List (List A)) (k : ℕ) :
    (flipPreSeq p q Z).drop k = flipPreSeq p q (Z.drop k) :=
  List.map_drop.symm

lemma flipPreSeq_symm (p q : List A) (Z : List (List A)) :
    flipPreSeq q p Z = flipPreSeq p q Z := by
  simp only [flipPreSeq_def]
  exact List.map_congr_left fun z _ ↦ pflp_symm p q z

lemma length_flatten_flipPreSeq {p q : List A} (hpq : p.length = q.length) (Z : List (List A)) :
    (flipPreSeq p q Z).flatten.length = Z.flatten.length := by
  induction Z with
  | nil => simp
  | cons z zs ih => simp [length_pflp hpq, ih]

lemma revWordSeq_flipPreSeq (p q : List A) (Z : List (List A)) :
    revWordSeq (flipPreSeq p q Z) = flipSufSeq p.reverse q.reverse (revWordSeq Z) := by
  simp only [revWordSeq_def, flipPreSeq_def, flipSufSeq_def, List.map_reverse, List.map_map]
  congr 1
  exact List.map_congr_left fun z _ ↦ pflp_reverse p q z

lemma flipSufSeq_revWordSeq (p q : List A) (Z : List (List A)) :
    flipSufSeq p q (revWordSeq Z) = revWordSeq (flipPreSeq p.reverse q.reverse Z) := by
  simpa using (revWordSeq_flipPreSeq p.reverse q.reverse Z).symm

/-- `Z` is a `{p, q}`-prefix sequence (right-to-left dual of `IsSufSeq`): `|p| = |q|`,
`Z = zs ++ [z₀]` of nonempty words with `z₀ ∈ {p, q}`, and each `Z[k]` (`k + 1 < Z.length`)
satisfies `|Z[k]| < |p|`, `Z[k] <+: p ∨ Z[k] <+: q`, and
`{p, q} <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten`. -/
def IsPreSeq (p q : List A) (Z : List (List A)) : Prop :=
  p.length = q.length ∧
  (∃ zs z₀, Z = zs ++ [z₀] ∧ InPair p q z₀) ∧
  (∀ z ∈ Z, z ≠ []) ∧
  ∀ (k : ℕ) (hk : k + 1 < Z.length),
    Z[k].length < p.length ∧
    (Z[k] <+: p ∨ Z[k] <+: q) ∧
    (p <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten ∨
     q <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten)

lemma isPreSeq_def (p q : List A) (Z : List (List A)) :
    IsPreSeq p q Z =
      (p.length = q.length ∧
      (∃ zs z₀, Z = zs ++ [z₀] ∧ InPair p q z₀) ∧
      (∀ z ∈ Z, z ≠ []) ∧
      ∀ (k : ℕ) (hk : k + 1 < Z.length),
        Z[k].length < p.length ∧
        (Z[k] <+: p ∨ Z[k] <+: q) ∧
        (p <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten ∨
         q <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten)) := rfl

lemma isPreSeq_iff {p q : List A} {Z : List (List A)} :
    IsPreSeq p q Z ↔
      p.length = q.length ∧
      (∃ zs z₀, Z = zs ++ [z₀] ∧ InPair p q z₀) ∧
      (∀ z ∈ Z, z ≠ []) ∧
      ∀ (k : ℕ) (hk : k + 1 < Z.length),
        Z[k].length < p.length ∧
        (Z[k] <+: p ∨ Z[k] <+: q) ∧
        (p <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten ∨
         q <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten) := Iff.rfl

private lemma isPreSeq_head_iff_suf {p q : List A} {Z : List (List A)} :
    (∃ zs z₀, Z = zs ++ [z₀] ∧ InPair p q z₀) ↔
      (∃ y₀ ys, revWordSeq Z = y₀ :: ys ∧ InPair p.reverse q.reverse y₀) := by
  constructor
  · rintro ⟨zs, z₀, rfl, hz₀⟩
    exact ⟨z₀.reverse, revWordSeq zs, by simp, inPair_reverse.mpr hz₀⟩
  · rintro ⟨y₀, ys, hrev, hy₀⟩
    refine ⟨revWordSeq ys, y₀.reverse, ?_, ?_⟩
    · have h1 := congrArg revWordSeq hrev; simpa using h1
    · rw [← inPair_reverse, List.reverse_reverse]; exact hy₀

private lemma isPreSeq_entry_rev_eq {p q : List A} {Z : List (List A)} {k j : ℕ}
    (hk : k + 1 < Z.length) (hjk : j + k + 1 = Z.length) :
    (flipSufSeq p.reverse q.reverse ((revWordSeq Z).take j)).flatten ++
        (revWordSeq Z)[j]'(by simp; omega) =
      (Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten).reverse := by
  have hsub : Z.length - j = k + 1 := by omega
  have hsub2 : Z.length - 1 - j = k := by omega
  rw [revWordSeq_take, hsub, ← revWordSeq_flipPreSeq, flatten_revWordSeq,
    getElem_revWordSeq (by omega), List.reverse_append]
  simp only [hsub2]

/-- Exact reversal duality between prefix sequences and suffix sequences. -/
theorem isPreSeq_iff_isSufSeq_reverse {p q : List A} {Z : List (List A)} :
    IsPreSeq p q Z ↔ IsSufSeq p.reverse q.reverse (revWordSeq Z) := by
  rw [isPreSeq_iff, isSufSeq_iff]
  refine and_congr (by simp) (and_congr isPreSeq_head_iff_suf (and_congr ?_ ?_))
  · constructor
    · intro h y hy hy0; rw [mem_revWordSeq] at hy
      exact h y.reverse hy (by simpa using congrArg List.reverse hy0)
    · intro h z hz hz0
      exact h z.reverse (mem_revWordSeq.mpr (by simpa using hz)) (by simp [hz0])
  · constructor
    · intro h j hj hj0; rw [length_revWordSeq] at hj
      let k := Z.length - 1 - j; have hk : k + 1 < Z.length := by omega
      obtain ⟨hlt, hpre, hext⟩ := h k hk
      have hget : (revWordSeq Z)[j]'(by simp; omega) = Z[k].reverse := by
        rw [getElem_revWordSeq (by omega)]
      have hcat := isPreSeq_entry_rev_eq (p := p) (q := q) hk (by omega : j + k + 1 = Z.length)
      refine ⟨by simpa [hget] using hlt, by simpa [hget, List.reverse_suffix] using hpre, ?_⟩
      rw [hcat]; simpa only [List.reverse_suffix] using hext
    · intro h k hk; let j := Z.length - 1 - k
      have hj : j < (revWordSeq Z).length := by rw [length_revWordSeq]; omega
      obtain ⟨hlt, hsuf, hext⟩ := h j hj (by omega)
      have hsub : Z.length - 1 - j = k := by omega
      have hget : (revWordSeq Z)[j]'hj = Z[k].reverse := by
        rw [getElem_revWordSeq (by omega)]; simp only [hsub]
      have hcat := isPreSeq_entry_rev_eq (p := p) (q := q) hk (by omega : j + k + 1 = Z.length)
      refine ⟨by simpa [hget] using hlt, by simpa [hget, List.reverse_suffix] using hsuf, ?_⟩
      rw [hcat] at hext; simpa only [List.reverse_suffix] using hext

lemma IsPreSeq.length_eq {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) :
    p.length = q.length := h.1

lemma IsPreSeq.ne_nil {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) : Z ≠ [] := by
  rcases h.2.1 with ⟨zs, z₀, rfl, _⟩; simp

lemma IsPreSeq.pos_length {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) :
    0 < Z.length := List.length_pos_of_ne_nil h.ne_nil

lemma IsPreSeq.mem_ne_nil {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {z : List A} (hz : z ∈ Z) : z ≠ [] := h.2.2.1 z hz

lemma IsPreSeq.get_ne_nil {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : k < Z.length) : Z[k] ≠ [] := h.mem_ne_nil (List.getElem_mem hk)

lemma IsPreSeq.last_inPair {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    (h0 : 0 < Z.length := h.pos_length) :
    InPair p q (Z[Z.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)) := by
  rcases h.2.1 with ⟨zs, z₀, rfl, hz₀⟩; simpa using hz₀

lemma IsPreSeq.p_ne_nil {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) : p ≠ [] := by
  have hr := (isPreSeq_iff_isSufSeq_reverse.mp h).p_ne_nil; intro hp; apply hr; simp [hp]

lemma IsPreSeq.get_lt_length {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : k + 1 < Z.length) : Z[k].length < p.length := (h.2.2.2 k hk).1

lemma IsPreSeq.get_isPrefix {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : k < Z.length) : Z[k] <+: p ∨ Z[k] <+: q := by
  by_cases hlast : k + 1 < Z.length
  · exact (h.2.2.2 k hlast).2.1
  · have hkeq : k = Z.length - 1 := by omega
    subst hkeq
    rcases h.last_inPair h.pos_length with hp | hq <;>
      [exact Or.inl (hp ▸ List.prefix_rfl); exact Or.inr (hq ▸ List.prefix_rfl)]

lemma IsPreSeq.mem_isPrefix {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {z : List A} (hz : z ∈ Z) : z <+: p ∨ z <+: q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz; exact h.get_isPrefix hk

lemma IsPreSeq.get_prefix_inPair {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : k + 1 < Z.length) :
    p <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten ∨
    q <+: Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten := (h.2.2.2 k hk).2.2

lemma IsPreSeq.symm {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) : IsPreSeq q p Z := by
  rw [isPreSeq_iff_isSufSeq_reverse] at h ⊢; exact h.symm

lemma isPreSeq_symm {p q : List A} {Z : List (List A)} : IsPreSeq p q Z ↔ IsPreSeq q p Z :=
  ⟨IsPreSeq.symm, IsPreSeq.symm⟩

lemma isPreSeq_singleton {p q z₀ : List A} (hpq : p.length = q.length)
    (hz₀ : InPair p q z₀) (hne : z₀ ≠ []) : IsPreSeq p q [z₀] := by
  rw [isPreSeq_iff_isSufSeq_reverse, revWordSeq_singleton]
  exact isSufSeq_singleton (by simp [hpq]) (inPair_reverse.mpr hz₀) (by simp [hne])

lemma IsPreSeq.drop {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : k < Z.length) : IsPreSeq p q (Z.drop k) := by
  rw [isPreSeq_iff_isSufSeq_reverse] at h ⊢
  have h1 := h.take (k := Z.length - k) (by omega)
  rwa [revWordSeq_take, Nat.sub_sub_self hk.le] at h1

lemma IsPreSeq.take {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z)
    {k : ℕ} (hk : Z.length ≤ k) : IsPreSeq p q (Z.take k) := by
  rwa [List.take_of_length_le hk]

lemma IsPreSeq.snoc_left {p q : List A} {Z : List (List A)} (h : IsPreSeq p q Z) {w : List A}
    (hw_ne : w ≠ []) (hw_lt : w.length < p.length) (hw_pre : w <+: p ∨ w <+: q)
    (hw_ext : p <+: w ++ (flipPreSeq p q Z).flatten ∨ q <+: w ++ (flipPreSeq p q Z).flatten) :
    IsPreSeq p q (w :: Z) := by
  rw [isPreSeq_iff_isSufSeq_reverse] at h ⊢; rw [revWordSeq_cons]
  refine h.snoc (by simp [hw_ne]) (by simpa using hw_lt)
    (by simpa [List.reverse_suffix] using hw_pre) ?_
  rw [flipSufSeq_revWordSeq, flatten_revWordSeq, ← List.reverse_append]
  simpa only [List.reverse_reverse, List.reverse_suffix] using hw_ext

lemma IsPreSeq.flipPreSeq_flipPreSeq {p q : List A} {Z : List (List A)} (hZ : IsPreSeq p q Z) :
    flipPreSeq p q (flipPreSeq p q Z) = Z := by
  simp only [flipPreSeq_def, List.map_map]
  have hm : Z.map (pflp p q ∘ pflp p q) = Z.map id :=
    List.map_congr_left fun z hz ↦ pflp_pflp hZ.1 (hZ.mem_isPrefix hz)
  simpa using hm

/-- Flipping a `{p, q}`-prefix sequence preserves `IsPreSeq` when `{p, q}` is compatible. -/
theorem IsPreSeq.flip {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsPreSeq p q Z) : IsPreSeq p q (flipPreSeq p q Z) := by
  rw [isPreSeq_iff_isSufSeq_reverse, revWordSeq_flipPreSeq]
  exact (isPreSeq_iff_isSufSeq_reverse.mp hZ).flip hc.reverse

/-- Swap Lemma for prefix sequences: for compatible `{p, q}` and any `{p, q}`-prefix sequence
`Z`, `Z.flatten` and `(flipPreSeq p q Z).flatten` are `{p, q}`-swaps of each other. -/
theorem IsPreSeq.swap {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsPreSeq p q Z) : IsPqSwap p q Z.flatten (flipPreSeq p q Z).flatten := by
  rw [← isPqSwap_reverse_iff hZ.1, ← flatten_revWordSeq, ← flatten_revWordSeq,
    revWordSeq_flipPreSeq]
  exact (isPreSeq_iff_isSufSeq_reverse.mp hZ).swap hc.reverse

/-- `Zstar` is obtained from `Z` by optionally prefix-flipping each entry. -/
def IsFlipChoicePre (p q : List A) (Z Zstar : List (List A)) : Prop :=
  Zstar.length = Z.length ∧
    ∀ (i : ℕ) (hi : i < Z.length) (hi' : i < Zstar.length),
      Zstar[i] = Z[i] ∨ Zstar[i] = pflp p q Z[i]

lemma isFlipChoicePre_def (p q : List A) (Z Zstar : List (List A)) :
    IsFlipChoicePre p q Z Zstar =
      (Zstar.length = Z.length ∧
        ∀ (i : ℕ) (hi : i < Z.length) (hi' : i < Zstar.length),
          Zstar[i] = Z[i] ∨ Zstar[i] = pflp p q Z[i]) := rfl

lemma isFlipChoicePre_iff {p q : List A} {Z Zstar : List (List A)} :
    IsFlipChoicePre p q Z Zstar ↔
      Zstar.length = Z.length ∧
        ∀ (i : ℕ) (hi : i < Z.length) (hi' : i < Zstar.length),
          Zstar[i] = Z[i] ∨ Zstar[i] = pflp p q Z[i] := Iff.rfl

lemma isFlipChoicePre_refl (p q : List A) (Z : List (List A)) : IsFlipChoicePre p q Z Z :=
  ⟨rfl, fun _ _ _ ↦ Or.inl rfl⟩

lemma isFlipChoicePre_flipPreSeq (p q : List A) (Z : List (List A)) :
    IsFlipChoicePre p q Z (flipPreSeq p q Z) := by
  refine ⟨length_flipPreSeq p q Z, fun i hi hi' ↦ ?_⟩; right; simp [flipPreSeq_def]

lemma isFlipChoicePre_iff_isFlipChoice_reverse {p q : List A} {Z Zstar : List (List A)} :
    IsFlipChoicePre p q Z Zstar ↔
      IsFlipChoice p.reverse q.reverse (revWordSeq Z) (revWordSeq Zstar) := by
  rw [isFlipChoicePre_iff, isFlipChoice_iff]
  have hlen_z : (revWordSeq Z).length = Z.length := length_revWordSeq Z
  have hlen_zs : (revWordSeq Zstar).length = Zstar.length := length_revWordSeq Zstar
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨by rw [hlen_zs, hlen_z, hlen], fun i hi hi' ↦ ?_⟩
    rw [hlen_z] at hi; rw [hlen_zs] at hi'
    have hidx : Z.length - 1 - i < Z.length := by omega
    have hidx' : Z.length - 1 - i < Zstar.length := by omega
    have hidx_eq : Zstar.length - 1 - i = Z.length - 1 - i := by rw [hlen]
    rw [getElem_revWordSeq (by omega), getElem_revWordSeq (by omega), ← pflp_reverse]
    simp only [hidx_eq]
    rcases h (Z.length - 1 - i) hidx hidx' with hEq | hFlp
    · left; exact congrArg List.reverse hEq
    · right; exact congrArg List.reverse hFlp
  · rintro ⟨hlen, h⟩
    have hlen' : Zstar.length = Z.length := by simpa [hlen_z, hlen_zs] using hlen
    refine ⟨hlen', fun i hi hi' ↦ ?_⟩
    have hidx : Z.length - 1 - i < (revWordSeq Z).length := by rw [hlen_z]; omega
    have hidx' : Z.length - 1 - i < (revWordSeq Zstar).length := by rw [hlen_zs]; omega
    have hres := h (Z.length - 1 - i) hidx hidx'
    rw [getElem_revWordSeq (by omega), getElem_revWordSeq (by omega), ← pflp_reverse] at hres
    simp only [List.reverse_inj] at hres
    have hsub : Z.length - 1 - (Z.length - 1 - i) = i := by omega
    have hsub' : Zstar.length - 1 - (Z.length - 1 - i) = i := by omega
    rcases hres with hEq | hFlp
    · left; simpa [hsub, hsub'] using hEq
    · right; simpa [hsub, hsub'] using hFlp

/-- `Zstar` is a prefix-sequence mutation of `Z` when each entry after the first is optionally
prefix-flipped and the first entry matches `Z`. -/
def IsMutationPre (p q : List A) (Z Zstar : List (List A)) : Prop :=
  IsFlipChoicePre p q Z Zstar ∧ Zstar.head? = Z.head?

lemma isMutationPre_def (p q : List A) (Z Zstar : List (List A)) :
    IsMutationPre p q Z Zstar = (IsFlipChoicePre p q Z Zstar ∧ Zstar.head? = Z.head?) := rfl

lemma isMutationPre_iff {p q : List A} {Z Zstar : List (List A)} :
    IsMutationPre p q Z Zstar ↔ IsFlipChoicePre p q Z Zstar ∧ Zstar.head? = Z.head? := Iff.rfl

lemma isMutationPre_refl (p q : List A) (Z : List (List A)) : IsMutationPre p q Z Z :=
  ⟨isFlipChoicePre_refl p q Z, rfl⟩

lemma isMutationPre_iff_isMutation_reverse {p q : List A} {Z Zstar : List (List A)} :
    IsMutationPre p q Z Zstar ↔
      IsMutation p.reverse q.reverse (revWordSeq Z) (revWordSeq Zstar) := by
  rw [isMutationPre_iff, isMutation_iff, isFlipChoicePre_iff_isFlipChoice_reverse]
  refine and_congr Iff.rfl ?_
  have hlast : ∀ L : List (List A), (revWordSeq L).getLast? = L.head?.map List.reverse := by
    intro L; cases L <;> simp
  rw [hlast Zstar, hlast Z]
  constructor
  · intro h; rw [h]
  · intro h; cases hz : Z.head? <;> cases hzs : Zstar.head? <;> simp_all [List.reverse_inj]

/-- Complementary word `compWordPre p q Z k` of the `k`-th entry of a prefix sequence `Z`: `[]` at
the last entry `Z.length - 1`, and for `k + 1 < Z.length`, the prefix of
`(flipPreSeq p q (Z.drop (k + 1))).flatten` of length `|p| - |Z[k]|`. -/
noncomputable def compWordPre (p q : List A) (Z : List (List A)) (k : ℕ) : List A :=
  if Z.length ≤ k + 1 then []
  else (flipPreSeq p q (Z.drop (k + 1))).flatten.take (p.length - (Z[k]?.getD []).length)

lemma compWordPre_def (p q : List A) (Z : List (List A)) (k : ℕ) :
    compWordPre p q Z k =
      if Z.length ≤ k + 1 then []
      else (flipPreSeq p q (Z.drop (k + 1))).flatten.take (p.length - (Z[k]?.getD []).length) :=
  rfl

lemma compWordPre_reverse {p q : List A} {Z : List (List A)} {k : ℕ} (hk : k < Z.length) :
    (compWordPre p q Z k).reverse =
      compWord p.reverse q.reverse (revWordSeq Z) (Z.length - 1 - k) := by
  rw [compWordPre_def, compWord_def]
  by_cases hlast : Z.length ≤ k + 1
  · have hj0 : Z.length - 1 - k = 0 := by omega
    simp [hlast, hj0]
  · have hj0 : Z.length - 1 - k ≠ 0 := by omega
    have hlt : k + 1 < Z.length := Nat.lt_of_not_le hlast
    have hsub : Z.length - (Z.length - 1 - k) = k + 1 := by omega
    have hj_lt : Z.length - 1 - k < (revWordSeq Z).length := by simp; omega
    simp only [hlast, ↓reduceIte, hj0]
    rw [revWordSeq_take, hsub, ← revWordSeq_flipPreSeq, flatten_revWordSeq, List.reverse_take,
      List.length_reverse, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hj_lt,
      getElem_revWordSeq (by omega)]
    simp [show Z.length - 1 - (Z.length - 1 - k) = k by omega]

/-- Mutation Lemma for prefix sequences (`lem-mutation`, right-to-left dual): if `{p, q}` is
compatible, `Z` is a `{p, q}`-prefix sequence, and `v <:+ {p, q}` with `v <+: Z.flatten`,
then `v` is a `{p, q}`-border, `v <+: Zstar.flatten` for every prefix mutation `Zstar` of `Z`,
`flp p q v <+: Z'star.flatten` for every prefix mutation `Z'star` of `flipPreSeq p q Z`, and
`v.drop Z[0].length` is a `{p, q}`-unifix. -/
theorem IsPreSeq.mutation {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsPreSeq p q Z) {v : List A} (hv_suf : v <:+ p ∨ v <:+ q) (hv_pre : v <+: Z.flatten) :
    IsAnyBorder p q v ∧
    (∀ Zstar, IsMutationPre p q Z Zstar → v <+: Zstar.flatten) ∧
    (∀ Z'star, IsMutationPre p q (flipPreSeq p q Z) Z'star → flp p q v <+: Z'star.flatten) ∧
    IsUnifix p q (v.drop (Z[0]'hZ.pos_length).length) := by
  have hY := isPreSeq_iff_isSufSeq_reverse.mp hZ
  have hv_pre_r : v.reverse <+: p.reverse ∨ v.reverse <+: q.reverse := by
    simpa [List.reverse_prefix] using hv_suf
  have hv_suf_r : v.reverse <:+ (revWordSeq Z).flatten := by
    rw [flatten_revWordSeq]; exact List.reverse_suffix.mpr hv_pre
  obtain ⟨hb_r, hmut_r, hfmut_r, huni_r, _⟩ := hY.mutation hc.reverse hv_pre_r hv_suf_r
  have hb : IsAnyBorder p q v := isAnyBorder_reverse.mp hb_r
  have htwo := hc.isTwoWayBorder hb
  refine ⟨hb, fun Zstar hstar ↦ ?_, fun Z'star hstar' ↦ ?_, ?_⟩
  · have h1 := hmut_r (revWordSeq Zstar) (isMutationPre_iff_isMutation_reverse.mp hstar)
    rwa [flatten_revWordSeq, List.reverse_suffix] at h1
  · have h1 := hfmut_r (revWordSeq Z'star) (by
      rw [← revWordSeq_flipPreSeq]; exact isMutationPre_iff_isMutation_reverse.mp hstar')
    rwa [flatten_revWordSeq, htwo.flp_reverse, List.reverse_suffix] at h1
  · have hlen_r : (revWordSeq Z).length = Z.length := length_revWordSeq Z
    have hlast_r : (revWordSeq Z)[(revWordSeq Z).length - 1]'(Nat.sub_lt hY.pos_length
        Nat.zero_lt_one) = (Z[0]'hZ.pos_length).reverse := by
      rw [getElem_revWordSeq (by rw [← hlen_r]; exact Nat.sub_lt hY.pos_length Nat.zero_lt_one)]
      congr 2; omega
    rw [hlast_r, List.length_reverse] at huni_r
    simp only [List.length_reverse] at huni_r
    have hdrop : (v.reverse.take (v.length - (Z[0]'hZ.pos_length).length)).reverse =
        v.drop (Z[0]'hZ.pos_length).length := by
      rw [← List.reverse_drop, List.reverse_reverse]
    rw [← hdrop]
    exact isUnifix_reverse_iff.mp (by simpa using huni_r)

/-- Tightness predicate for `{p, q}`-prefix sequences: for every `k + 1 < Z.length`, no
`t ∈ {p, q}` inside `Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten` starts at `0 < i`,
before `Z[k].length`, and ends strictly past `Z[k].length`. -/
def IsTightPreSeq (p q : List A) (Z : List (List A)) : Prop :=
  IsPreSeq p q Z ∧
    ∀ (k : ℕ) (hk : k + 1 < Z.length),
      let sufFlip := (flipPreSeq p q (Z.drop (k + 1))).flatten
      let w := Z[k] ++ sufFlip
      ∀ (i : ℕ) (t : List A), InPair p q t →
        IsSliceAt w t i (i + t.length) →
        ¬ (0 < i ∧ i < Z[k].length ∧ Z[k].length < i + t.length)

lemma isTightPreSeq_def (p q : List A) (Z : List (List A)) :
    IsTightPreSeq p q Z =
      (IsPreSeq p q Z ∧
        ∀ (k : ℕ) (hk : k + 1 < Z.length),
          let sufFlip := (flipPreSeq p q (Z.drop (k + 1))).flatten
          let w := Z[k] ++ sufFlip
          ∀ (i : ℕ) (t : List A), InPair p q t →
            IsSliceAt w t i (i + t.length) →
            ¬ (0 < i ∧ i < Z[k].length ∧ Z[k].length < i + t.length)) := rfl

lemma isTightPreSeq_iff {p q : List A} {Z : List (List A)} :
    IsTightPreSeq p q Z ↔
      IsPreSeq p q Z ∧
        ∀ (k : ℕ) (hk : k + 1 < Z.length),
          let sufFlip := (flipPreSeq p q (Z.drop (k + 1))).flatten
          let w := Z[k] ++ sufFlip
          ∀ (i : ℕ) (t : List A), InPair p q t →
            IsSliceAt w t i (i + t.length) →
            ¬ (0 < i ∧ i < Z[k].length ∧ Z[k].length < i + t.length) := Iff.rfl

/-- Exact reversal duality between tight prefix sequences and tight suffix sequences. -/
theorem isTightPreSeq_iff_isTightSufSeq_reverse {p q : List A} {Z : List (List A)} :
    IsTightPreSeq p q Z ↔ IsTightSufSeq p.reverse q.reverse (revWordSeq Z) := by
  rw [isTightPreSeq_iff, isTightSufSeq_iff, isPreSeq_iff_isSufSeq_reverse]
  refine and_congr Iff.rfl ⟨fun h j hj hj0 i' t' ht' hslice' hover' ↦ ?_,
      fun h k hk i t ht hslice hover ↦ ?_⟩
  · rw [length_revWordSeq] at hj
    let k := Z.length - 1 - j
    have hk : k + 1 < Z.length := by omega
    have hcat := isPreSeq_entry_rev_eq (p := p) (q := q) hk (by omega : j + k + 1 = Z.length)
    have hpref_len : (flipSufSeq p.reverse q.reverse ((revWordSeq Z).take j)).flatten.length =
        (flipPreSeq p q (Z.drop (k + 1))).flatten.length := by
      rw [revWordSeq_take, show Z.length - j = k + 1 by omega, ← revWordSeq_flipPreSeq,
        flatten_revWordSeq, List.length_reverse]
    set w := Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten
    have hsl_w : IsSliceAt w t'.reverse (w.length - (i' + t'.length)) (w.length - i') := by
      have hr := hslice'.reverse; rwa [hcat, List.reverse_reverse, List.length_reverse] at hr
    have hw_len : w.length = Z[k].length + (flipPreSeq p q (Z.drop (k + 1))).flatten.length :=
      List.length_append
    have hle_end : i' + t'.length ≤ w.length := by
      have := hslice'.2.1; rwa [hcat, List.length_reverse] at this
    have hlen_sum : w.length - (i' + t'.length) + t'.reverse.length = w.length - i' := by
      have := hslice'.1; rw [List.length_reverse]; omega
    have hslice_w : IsSliceAt w t'.reverse (w.length - (i' + t'.length))
        (w.length - (i' + t'.length) + t'.reverse.length) := by rwa [hlen_sum]
    refine h k hk (w.length - (i' + t'.length)) t'.reverse
      (inPair_reverse.mp (by simpa using ht')) hslice_w ?_
    rcases hover' with ⟨ho1, ho2, ho3⟩
    rw [hcat, List.length_reverse] at ho3; rw [hpref_len] at ho1 ho2
    have htl : t'.reverse.length = t'.length := List.length_reverse
    omega
  · let j := Z.length - 1 - k
    have hj : j < (revWordSeq Z).length := by rw [length_revWordSeq]; omega
    have hj0 : 1 ≤ j := by omega
    have hcat := isPreSeq_entry_rev_eq (p := p) (q := q) hk (by omega : j + k + 1 = Z.length)
    set w := Z[k] ++ (flipPreSeq p q (Z.drop (k + 1))).flatten
    have hw_len : w.length = Z[k].length + (flipPreSeq p q (Z.drop (k + 1))).flatten.length :=
      List.length_append
    have hpref_len : (flipSufSeq p.reverse q.reverse ((revWordSeq Z).take j)).flatten.length =
        (flipPreSeq p q (Z.drop (k + 1))).flatten.length := by
      rw [revWordSeq_take, show Z.length - j = k + 1 by omega, ← revWordSeq_flipPreSeq,
        flatten_revWordSeq, List.length_reverse]
    have hsl_r : IsSliceAt w.reverse t.reverse (w.length - (i + t.length)) (w.length - i) :=
      hslice.reverse
    have hle_t : i + t.length ≤ w.length := hslice.2.1
    have hsum : w.length - (i + t.length) + t.reverse.length = w.length - i := by
      rw [List.length_reverse]; have := hslice.1; omega
    rw [← hsum] at hsl_r
    rw [← hcat] at hsl_r
    refine h j hj hj0 (w.length - (i + t.length)) t.reverse (inPair_reverse.mpr ht) hsl_r ?_
    rw [hpref_len, hcat, List.length_reverse, List.length_reverse]
    rcases hover with ⟨ho1, ho2, ho3⟩
    have htl : t.reverse.length = t.length := List.length_reverse
    omega

lemma IsTightPreSeq.isPreSeq {p q : List A} {Z : List (List A)} (h : IsTightPreSeq p q Z) :
    IsPreSeq p q Z := h.1

lemma IsTightPreSeq.symm {p q : List A} {Z : List (List A)} (h : IsTightPreSeq p q Z) :
    IsTightPreSeq q p Z := by
  rw [isTightPreSeq_iff_isTightSufSeq_reverse] at h ⊢; exact h.symm

lemma isTightPreSeq_symm {p q : List A} {Z : List (List A)} :
    IsTightPreSeq p q Z ↔ IsTightPreSeq q p Z :=
  ⟨IsTightPreSeq.symm, IsTightPreSeq.symm⟩

lemma isTightPreSeq_singleton {p q z₀ : List A} (hpq : p.length = q.length)
    (hz₀ : InPair p q z₀) (hne : z₀ ≠ []) : IsTightPreSeq p q [z₀] := by
  rw [isTightPreSeq_iff_isTightSufSeq_reverse, revWordSeq_singleton]
  exact isTightSufSeq_singleton (by simp [hpq]) (inPair_reverse.mpr hz₀) (by simp [hne])

lemma IsTightPreSeq.drop {p q : List A} {Z : List (List A)} (h : IsTightPreSeq p q Z)
    {k : ℕ} (hk : k < Z.length) : IsTightPreSeq p q (Z.drop k) := by
  rw [isTightPreSeq_iff_isTightSufSeq_reverse] at h ⊢
  have h1 := h.take (k := Z.length - k) (by omega)
  rwa [revWordSeq_take, Nat.sub_sub_self hk.le] at h1

end PrefixSequences

section TightAfterFlip

variable {A : Type*}

private lemma sflp_mid_isPrefix_of_overlap {p q v wm xj yj : List A} (hc : IsCompatible p q)
    (hvw : InPair p q (v ++ wm)) (hxy : InPair p q (xj ++ sflp p q yj))
    (hyj : yj <:+ p ∨ yj <:+ q) (hxv : xj <:+ v) (hwm_pre : wm <+: sflp p q yj) :
    sflp p q wm <+: yj := by
  have hpq : p.length = q.length := hc.length_eq
  obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp hvw
  obtain ⟨bs, hbs⟩ := inPair_iff_exists_pickPair.mp hxy
  have hxw_suf : xj ++ wm <:+ pickPair p q bt := by
    rcases hxv with ⟨a, ha⟩; exact ⟨a, by rw [← hbt, ← ha, List.append_assoc]⟩
  have hxw_pre : xj ++ wm <+: pickPair p q bs := by
    rcases hwm_pre with ⟨r, hr⟩; exact ⟨r, by rw [← hbs, ← hr, List.append_assoc]⟩
  have hxw_b : IsAnyBorder p q (xj ++ wm) :=
    isAnyBorder_iff_suffix_and_prefix.mpr
      ⟨by cases bt <;> [exact Or.inl hxw_suf; exact Or.inr hxw_suf],
       by cases bs <;> [exact Or.inl hxw_pre; exact Or.inr hxw_pre]⟩
  have hxw_two : IsTwoWayBorder p q (xj ++ wm) := hc.isTwoWayBorder hxw_b
  have hpflp_xw : pflp p q (xj ++ wm) = flp p q xj ++ yj.take wm.length := by
    have hflip_xy : flp p q xj ++ sflp p q (sflp p q yj) = pickPair p q (!bs) := by
      simpa [flp_def] using pickPair_flip_nil_mid hpq hbs
    rw [sflp_sflp hpq hyj] at hflip_xy
    have hlen_fx : (flp p q xj).length = xj.length := length_flp hpq
    have htk : (flp p q xj ++ yj).take (xj.length + wm.length) =
        flp p q xj ++ yj.take wm.length := by
      rw [List.take_append, List.take_of_length_le (by rw [hlen_fx]; exact Nat.le_add_right _ _),
        hlen_fx, show xj.length + wm.length - xj.length = wm.length by omega]
    rw [pflp_of_isPrefix_pickPair hxw_pre, ← hflip_xy, List.length_append, htk]
  have hsflp_wm_suf : sflp p q wm <:+ sflp p q (xj ++ wm) := by
    have hwm_suf_t : wm <:+ pickPair p q bt := (List.suffix_append xj wm).trans hxw_suf
    exact isSuffix_of_le (isSuffix_sflp_of_isSuffix_pickPair hwm_suf_t)
      (isSuffix_sflp_of_isSuffix_pickPair hxw_suf) (by simp [length_sflp hpq])
  rw [← hxw_two.2, hpflp_xw] at hsflp_wm_suf
  have htake_suf : yj.take wm.length <:+ flp p q xj ++ yj.take wm.length :=
    List.suffix_append _ _
  have hlen_wm : (sflp p q wm).length = (yj.take wm.length).length := by
    rw [length_sflp hpq, List.length_take, Nat.min_eq_left
      (by simpa [length_sflp hpq] using hwm_pre.length_le)]
  rw [eq_of_isSuffix_len hsflp_wm_suf htake_suf hlen_wm]
  exact List.take_prefix wm.length yj

/-- Lemma `lem-tightAfterFlip`: flipping a tight `{p, q}`-suffix sequence yields a tight
`{p, q}`-suffix sequence when `{p, q}` is compatible. -/
theorem IsTightSufSeq.flip {p q : List A} (hc : IsCompatible p q) {Y : List (List A)}
    (hY : IsTightSufSeq p q Y) : IsTightSufSeq p q (flipSufSeq p q Y) := by
  have hpq : p.length = q.length := hY.isSufSeq.1
  rw [isTightSufSeq_iff]
  refine ⟨hY.isSufSeq.flip hc, fun j hj hj0 i t ht hslice hover ↦ ?_⟩
  rw [length_flipSufSeq] at hj
  have hff : (flipSufSeq p q ((flipSufSeq p q Y).take j)).flatten = (Y.take j).flatten := by
    rw [← flipSufSeq_take, hY.isSufSeq.flipSufSeq_flipSufSeq]
  have hget_f : (flipSufSeq p q Y)[j]'(by rwa [length_flipSufSeq]) = sflp p q Y[j] := by
    simp [flipSufSeq_def]
  rw [hff, hget_f] at hslice hover
  set pref := (Y.take j).flatten; set prefFlip := (flipSufSeq p q (Y.take j)).flatten
  have hpref_len : prefFlip.length = pref.length := length_flatten_flipSufSeq hpq _
  rcases hover with ⟨ho1, ho2, ho3⟩; have hle_t := hslice.2.1
  rw [List.length_append, length_sflp hpq] at ho3 hle_t
  let v := wordSlice (pref ++ sflp p q Y[j]) i pref.length
  let wm := wordSlice (pref ++ sflp p q Y[j]) pref.length (i + t.length)
  have hsplit_t : v ++ wm = t := by
    have h1 := wordSlice_append_split (pref ++ sflp p q Y[j]) ho1.le ho2.le; rwa [hslice.2.2] at h1
  have hv_len : v.length = pref.length - i :=
    length_wordSlice_of_le (pref ++ sflp p q Y[j]) (by rw [List.length_append]; omega)
  have hwm_len : wm.length = i + t.length - pref.length :=
    length_wordSlice_of_le (pref ++ sflp p q Y[j]) hslice.2.1
  have hv_suf : v <:+ pref := by
    rw [show v = wordSlice pref i pref.length from
      wordSlice_append_right pref (sflp p q Y[j]) le_rfl]
    have h1 := take_append_wordSlice_append_drop pref ho1.le
    rw [List.drop_length, List.append_nil] at h1; exact ⟨pref.take i, h1⟩
  have hv_pre : v <+: p ∨ v <+: q := by
    have hv_t : v <+: t := ⟨wm, hsplit_t⟩
    rcases ht with rfl | rfl <;> [exact Or.inl hv_t; exact Or.inr hv_t]
  have hmut := (hY.isSufSeq.take hj0).mutation hc hv_pre hv_suf
  have hfv_suf : flp p q v <:+ prefFlip := by
    simpa [flipSufSeq_take] using hmut.2.2.1 (flipSufSeq p q (Y.take j)) (isMutation_refl _ _ _)
  have hwm_pre : wm <+: sflp p q Y[j] := by
    have h1 := wordSlice_append_left pref (sflp p q Y[j]) 0 (i + t.length - pref.length)
    rw [Nat.add_zero, show pref.length + (i + t.length - pref.length) = i + t.length by omega] at h1
    change wm = _ at h1; rw [h1, wordSlice_zero_left]; exact List.take_prefix _ _
  have hY' := hY.isSufSeq.flip hc
  have hj' : j < (flipSufSeq p q Y).length := by rwa [length_flipSufSeq]
  let xj' := compWord p q (flipSufSeq p q Y) j
  have hxy : InPair p q (xj' ++ sflp p q Y[j]) := by
    simpa [xj', hget_f] using hY'.compWord_append_inPair hj'
  have hx_suf : xj' <:+ pref := by have h1 := hY'.compWord_isSuffix_prefFlip hj'; rwa [hff] at h1
  have hx_len : xj'.length = p.length - Y[j].length := by
    have h1 := hY'.length_compWord hj'; rwa [hget_f, length_sflp hpq] at h1
  have ht_len : t.length = p.length := ht.length_eq hpq
  have hxv : xj' <:+ v := isSuffix_of_le hx_suf hv_suf (by omega)
  have hswm_pre : sflp p q wm <+: Y[j] :=
    sflp_mid_isPrefix_of_overlap hc (hsplit_t.symm ▸ ht) hxy (hY.isSufSeq.get_isSuffix hj)
      hxv hwm_pre
  obtain ⟨bt, hbt⟩ := inPair_iff_exists_pickPair.mp ht
  have hflip_t : flp p q v ++ sflp p q wm = pickPair p q (!bt) := by
    simpa [flp_def] using pickPair_flip_nil_mid hpq (hsplit_t.trans hbt)
  rcases hfv_suf with ⟨a, ha⟩; rcases hswm_pre with ⟨b, hb⟩
  have hlen_fv : (flp p q v).length = v.length := length_flp hpq
  have hlen_t' : (pickPair p q (!bt)).length = v.length + wm.length := by
    rw [← hflip_t, List.length_append, hlen_fv, length_sflp hpq]
  have ha_len : a.length = prefFlip.length - v.length := by
    have := congrArg List.length ha; rw [List.length_append, hlen_fv] at this; omega
  have hslice_w : IsSliceAt (prefFlip ++ Y[j]) (pickPair p q (!bt))
      (prefFlip.length - v.length) (prefFlip.length - v.length + (pickPair p q (!bt)).length) := by
    have hsl := isSliceAt_of_eq_append (Ω := prefFlip ++ Y[j]) (a := a) (w := pickPair p q (!bt))
      (c := b) (by rw [← ha, ← hb, ← hflip_t]; simp only [List.append_assoc])
    rwa [ha_len] at hsl
  have hover_w : prefFlip.length - v.length < prefFlip.length ∧
      prefFlip.length < prefFlip.length - v.length + (pickPair p q (!bt)).length ∧
      prefFlip.length - v.length + (pickPair p q (!bt)).length < (prefFlip ++ Y[j]).length := by
    rw [List.length_append, hlen_t']; omega
  exact hY.2 j hj hj0 (prefFlip.length - v.length) (pickPair p q (!bt))
    (inPair_pickPair p q (!bt)) hslice_w hover_w

/-- Flipping a tight `{p, q}`-prefix sequence preserves `IsTightPreSeq` when `{p, q}` is
compatible. -/
theorem IsTightPreSeq.flip {p q : List A} (hc : IsCompatible p q) {Z : List (List A)}
    (hZ : IsTightPreSeq p q Z) : IsTightPreSeq p q (flipPreSeq p q Z) := by
  rw [isTightPreSeq_iff_isTightSufSeq_reverse, revWordSeq_flipPreSeq]
  exact (isTightPreSeq_iff_isTightSufSeq_reverse.mp hZ).flip hc.reverse

end TightAfterFlip


end Papers.arxiv_2610_31967
