module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramin Naimi, "Swapping Compatible Words",
   arXiv:2610.31967, https://arxiv.org/abs/2610.31967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
import Mathlib.Data.List.Infix

/-!
# Borders, Compatibility, and Flips

This module develops the foundational word combinatorics and flip operations from Section 2 of
Ramin Naimi, *Swapping compatible words* (`arXiv:2610.31967`):

- Contiguous subword slices (`wordSlice`), word powers (`wordPow`), and border merges
  (`borderMerge`).
- Word pairs (`pickPair`, `InPair`), `{p, q}`-borders (`IsBorder`, `IsProperBorder`,
  `IsAnyBorder`), similarity (`IsSimilar`), border-commuting (`BorderCommutes`), and
  compatibility (`IsCompatible`).
- Prefix, suffix, and middle flips (`pflp`, `sflp`, `flp`, `mflp`), 2-way `{p, q}`-borders
  (`IsTwoWayBorder`), and `{p, q}`-unifixes (`IsUnifix`), together with basic involutivity,
  symmetry, length-preservation, and reversal identities.

## Main declarations

- `Papers.arxiv_2610_31967.wordSlice`, `Papers.arxiv_2610_31967.wordPow`,
  `Papers.arxiv_2610_31967.borderMerge`:
  contiguous subword extraction, repetition, and overlap merging.
- `Papers.arxiv_2610_31967.IsBorder`, `Papers.arxiv_2610_31967.IsAnyBorder`,
  `Papers.arxiv_2610_31967.IsSimilar`,
`Papers.arxiv_2610_31967.BorderCommutes`, `Papers.arxiv_2610_31967.IsCompatible`: word-border
  similarity and
  compatibility predicates.
- `Papers.arxiv_2610_31967.pflp`, `Papers.arxiv_2610_31967.sflp`,
  `Papers.arxiv_2610_31967.flp`, `Papers.arxiv_2610_31967.mflp`,
`Papers.arxiv_2610_31967.IsTwoWayBorder`, `Papers.arxiv_2610_31967.IsUnifix`: border and
  middle flip
  operations, 2-way borders, and uniform affixes.

## Source correspondence

- Section 2 (`sec-basicDefs`): `IsBorder`, `IsProperBorder`, `IsAnyBorder`, `IsSimilar`,
  `BorderCommutes`, `IsCompatible`, `pflp`, `sflp`, `IsTwoWayBorder`, `flp`, `mflp`, `IsUnifix`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_31967

section WordBasics

variable {A : Type*}

/-- Contiguous slice of `w` on half-open 0-based indices `[i, j)`, defined as
`(w.take j).drop i`. -/
def wordSlice (w : List A) (i j : ℕ) : List A := (w.take j).drop i

lemma wordSlice_def (w : List A) (i j : ℕ) : wordSlice w i j = (w.take j).drop i := rfl

lemma wordSlice_eq_take_drop (w : List A) (i j : ℕ) :
    wordSlice w i j = (w.drop i).take (j - i) := by
  rw [wordSlice_def, List.drop_take]

@[simp, grind =] lemma wordSlice_zero_left (w : List A) (j : ℕ) :
    wordSlice w 0 j = w.take j := by
  rw [wordSlice_def, List.drop_zero]

@[simp, grind =] lemma wordSlice_self_right (w : List A) (i : ℕ) :
    wordSlice w i i = [] := by
  rw [wordSlice_eq_take_drop, Nat.sub_self, List.take_zero]

@[simp, grind =] lemma wordSlice_length_right (w : List A) (i : ℕ) :
    wordSlice w i w.length = w.drop i := by
  rw [wordSlice_def, List.take_length]

@[simp, grind =] lemma wordSlice_nil (i j : ℕ) : wordSlice ([] : List A) i j = [] := by
  rw [wordSlice_def, List.take_nil, List.drop_nil]

@[simp, grind =] lemma length_wordSlice (w : List A) (i j : ℕ) :
    (wordSlice w i j).length = min j w.length - i := by
  rw [wordSlice_def, List.length_drop, List.length_take]

lemma length_wordSlice_of_le (w : List A) {i j : ℕ} (hj : j ≤ w.length) :
    (wordSlice w i j).length = j - i := by
  rw [length_wordSlice, Nat.min_eq_left hj]

lemma wordSlice_isInfix (w : List A) (i j : ℕ) : wordSlice w i j <:+: w := by
  rw [wordSlice_def]
  exact ((List.drop_suffix i (w.take j)).isInfix).trans (List.take_prefix j w).isInfix

lemma take_append_wordSlice_append_drop (w : List A) {i j : ℕ} (hij : i ≤ j) :
    w.take i ++ wordSlice w i j ++ w.drop j = w := by
  have h1 : w.take i ++ wordSlice w i j = w.take j := by
    have htk : (w.take j).take i = w.take i := by
      rw [List.take_take, Nat.min_eq_left hij]
    rw [wordSlice_def]
    conv_lhs =>
      arg 1
      rw [← htk]
    exact List.take_append_drop i (w.take j)
  rw [h1, List.take_append_drop]

lemma wordSlice_append_split (w : List A) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    wordSlice w i k ++ wordSlice w k j = wordSlice w i j := by
  have hij : i ≤ j := hik.trans hkj
  have h1 : w.take i ++ (wordSlice w i k ++ wordSlice w k j) = w.take j := by
    rw [← List.append_assoc]
    have hk : w.take i ++ wordSlice w i k = w.take k := by
      have := take_append_wordSlice_append_drop (w.take k) hik
      have ha : w.take i ++ wordSlice w i k ++ (w.take k).drop k = w.take k := by
        simpa [wordSlice_def, List.take_take, Nat.min_eq_left hik] using this
      simpa using ha
    rw [hk]
    have hj : w.take k ++ wordSlice w k j = w.take j := by
      have hsub := take_append_wordSlice_append_drop (w.take j) hkj
      have : (w.take j).drop j = [] := List.drop_eq_nil_of_le (by simp)
      simpa [wordSlice_def, List.take_take, Nat.min_eq_left hkj, this] using hsub
    exact hj
  have h2 : w.take i ++ wordSlice w i j = w.take j := by
    have hsub := take_append_wordSlice_append_drop (w.take j) hij
    have : (w.take j).drop j = [] := List.drop_eq_nil_of_le (by simp)
    simpa [wordSlice_def, List.take_take, Nat.min_eq_left hij, this] using hsub
  exact List.append_cancel_left (h1.trans h2.symm)

lemma wordSlice_append_right (a b : List A) {i j : ℕ} (hj : j ≤ a.length) :
    wordSlice (a ++ b) i j = wordSlice a i j := by
  rw [wordSlice_def, wordSlice_def, List.take_append_of_le_length hj]

lemma wordSlice_append_left (a b : List A) (i j : ℕ) :
    wordSlice (a ++ b) (a.length + i) (a.length + j) = wordSlice b i j := by
  rw [wordSlice_eq_take_drop, wordSlice_eq_take_drop, List.drop_append,
    List.drop_of_length_le (Nat.le_add_right a.length i),
    show a.length + i - a.length = i by omega,
    show a.length + j - (a.length + i) = j - i by omega, List.nil_append]

lemma wordSlice_reverse (w : List A) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ w.length) :
    (wordSlice w i j).reverse = wordSlice w.reverse (w.length - j) (w.length - i) := by
  have hsplit := take_append_wordSlice_append_drop w hij
  have hlen2 : (wordSlice w i j).length = j - i := length_wordSlice_of_le w hj
  have hlen3 : (w.drop j).length = w.length - j := List.length_drop
  have hrev : w.reverse =
      (w.drop j).reverse ++ (wordSlice w i j).reverse ++ (w.take i).reverse := by
    conv_lhs => rw [← hsplit]
    simp [List.append_assoc]
  have hlen3r : (w.drop j).reverse.length = w.length - j := by simp [hlen3]
  have hlen2r : (wordSlice w i j).reverse.length = j - i := by simp [hlen2]
  have htake :
      w.reverse.take (w.length - i) = (w.drop j).reverse ++ (wordSlice w i j).reverse := by
    have hsum : (w.length - j) + (j - i) = w.length - i := by omega
    rw [hrev, List.append_assoc, ← hsum, ← hlen3r, ← hlen2r, ← List.length_append,
      ← List.append_assoc, List.take_left']
    rfl
  conv_rhs => rw [wordSlice_def, htake, ← hlen3r, List.drop_left]

/-- `k`-fold concatenation of `u`. -/
def wordPow (u : List A) : ℕ → List A
  | 0 => []
  | k + 1 => wordPow u k ++ u

lemma wordPow_def (u : List A) (k : ℕ) :
    wordPow u k = match k with | 0 => [] | m + 1 => wordPow u m ++ u := by
  cases k <;> rfl

@[simp, grind =] lemma wordPow_zero (u : List A) : wordPow u 0 = [] := rfl
@[simp, grind =] lemma wordPow_succ (u : List A) (k : ℕ) :
    wordPow u (k + 1) = wordPow u k ++ u := rfl
@[simp, grind =] lemma wordPow_one (u : List A) : wordPow u 1 = u := by simp

lemma wordPow_succ_left (u : List A) (k : ℕ) : wordPow u (k + 1) = u ++ wordPow u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc wordPow u (k + 1 + 1)
      _ = wordPow u (k + 1) ++ u := rfl
      _ = (u ++ wordPow u k) ++ u := by rw [ih]
      _ = u ++ (wordPow u k ++ u) := List.append_assoc _ _ _
      _ = u ++ wordPow u (k + 1) := rfl

@[simp, grind =] lemma length_wordPow (u : List A) (k : ℕ) :
    (wordPow u k).length = k * u.length := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, Nat.succ_mul]

lemma wordPow_add (u : List A) (m n : ℕ) :
    wordPow u (m + n) = wordPow u m ++ wordPow u n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, wordPow_succ, ih, wordPow_succ, List.append_assoc]

lemma wordPow_reverse (u : List A) (k : ℕ) : (wordPow u k).reverse = wordPow u.reverse k := by
  induction k with
  | zero => simp
  | succ k ih => rw [wordPow_succ, List.reverse_append, ih, wordPow_succ_left]

lemma isPrefix_wordPow_of_le (u : List A) {m n : ℕ} (h : m ≤ n) :
    wordPow u m <+: wordPow u n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [wordPow_add]
  exact List.prefix_append _ _

lemma isSuffix_wordPow_of_le (u : List A) {m n : ℕ} (h : m ≤ n) :
    wordPow u m <:+ wordPow u n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, wordPow_add]
  exact List.suffix_append _ _

/-- Merging `x` and `y` along a shared border `v` (suffix of `x` and prefix of `y`). -/
def borderMerge (x v y : List A) : List A := x ++ y.drop v.length

lemma borderMerge_def (x v y : List A) : borderMerge x v y = x ++ y.drop v.length := rfl

lemma borderMerge_eq {u v w : List A} : borderMerge (u ++ v) v (v ++ w) = u ++ v ++ w := by
  rw [borderMerge_def, List.drop_left, List.append_assoc]

lemma borderMerge_reverse {u v w : List A} :
    (borderMerge (u ++ v) v (v ++ w)).reverse =
      borderMerge (w.reverse ++ v.reverse) v.reverse (v.reverse ++ u.reverse) := by
  rw [borderMerge_eq, borderMerge_eq]
  simp [List.append_assoc]

end WordBasics

section BordersAndCompatibility

variable {A : Type*}

/-- Chooses `p` when `b = false` and `q` when `b = true`. -/
def pickPair (p q : List A) (b : Bool) : List A := cond b q p

lemma pickPair_def (p q : List A) (b : Bool) : pickPair p q b = cond b q p := rfl

@[simp, grind =] lemma pickPair_false (p q : List A) : pickPair p q false = p := rfl
@[simp, grind =] lemma pickPair_true (p q : List A) : pickPair p q true = q := rfl

lemma pickPair_symm (p q : List A) (b : Bool) :
    pickPair q p b = pickPair p q (!b) := by
  cases b <;> rfl

lemma length_pickPair {p q : List A} (h : p.length = q.length) (b : Bool) :
    (pickPair p q b).length = p.length := by
  cases b <;> simp [h]

lemma pickPair_reverse (p q : List A) (b : Bool) :
    pickPair p.reverse q.reverse b = (pickPair p q b).reverse := by
  cases b <;> rfl

/-- Membership in the unordered pair `{p, q}`. -/
def InPair (p q w : List A) : Prop := w = p ∨ w = q

lemma inPair_def (p q w : List A) : InPair p q w = (w = p ∨ w = q) := rfl

@[simp, grind =] lemma inPair_iff {p q w : List A} : InPair p q w ↔ w = p ∨ w = q := Iff.rfl

lemma inPair_left (p q : List A) : InPair p q p := Or.inl rfl
lemma inPair_right (p q : List A) : InPair p q q := Or.inr rfl

lemma inPair_symm {p q w : List A} : InPair p q w ↔ InPair q p w := by
  simp only [inPair_iff, or_comm]

lemma inPair_pickPair (p q : List A) (b : Bool) : InPair p q (pickPair p q b) := by
  cases b <;> simp

lemma inPair_iff_exists_pickPair {p q w : List A} :
    InPair p q w ↔ ∃ b : Bool, w = pickPair p q b := by
  constructor
  · rintro (rfl | rfl)
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩
  · rintro ⟨b, rfl⟩
    exact inPair_pickPair p q b

lemma inPair_reverse {p q w : List A} :
    InPair p.reverse q.reverse w.reverse ↔ InPair p q w := by
  simp only [inPair_iff, List.reverse_inj]

lemma InPair.length_eq {p q w : List A} (hpq : p.length = q.length) (hw : InPair p q w) :
    w.length = p.length := by
  rcases hw with rfl | rfl <;> simp [hpq]

/-- `u` is a `pq`-border if `u` is a suffix of `p` and a prefix of `q`. -/
def IsBorder (p q u : List A) : Prop := u <:+ p ∧ u <+: q

lemma isBorder_def (p q u : List A) : IsBorder p q u = (u <:+ p ∧ u <+: q) := rfl

@[simp, grind =] lemma isBorder_iff {p q u : List A} :
    IsBorder p q u ↔ u <:+ p ∧ u <+: q := Iff.rfl

lemma isBorder_nil (p q : List A) : IsBorder p q [] := ⟨List.nil_suffix, List.nil_prefix⟩
lemma isBorder_self (p : List A) : IsBorder p p p := ⟨List.suffix_rfl, List.prefix_rfl⟩

lemma IsBorder.isSuffix {p q u : List A} (h : IsBorder p q u) : u <:+ p := h.1
lemma IsBorder.isPrefix {p q u : List A} (h : IsBorder p q u) : u <+: q := h.2
lemma IsBorder.length_le_left {p q u : List A} (h : IsBorder p q u) : u.length ≤ p.length :=
  h.1.length_le
lemma IsBorder.length_le_right {p q u : List A} (h : IsBorder p q u) : u.length ≤ q.length :=
  h.2.length_le

lemma isBorder_reverse {p q u : List A} :
    IsBorder p.reverse q.reverse u.reverse ↔ IsBorder q p u := by
  simp only [isBorder_iff, List.reverse_suffix, List.reverse_prefix, and_comm]

lemma IsBorder.reverse {p q u : List A} (h : IsBorder p q u) :
    IsBorder q.reverse p.reverse u.reverse :=
  isBorder_reverse.mpr h

lemma IsBorder.of_reverse {p q u : List A} (h : IsBorder p.reverse q.reverse u) :
    IsBorder q p u.reverse :=
  isBorder_reverse.mp (by simpa using h)

/-- A `pq`-border `u` is proper if `u.length < p.length` and `u.length < q.length`. -/
def IsProperBorder (p q u : List A) : Prop :=
  IsBorder p q u ∧ u.length < p.length ∧ u.length < q.length

lemma isProperBorder_def (p q u : List A) :
    IsProperBorder p q u = (IsBorder p q u ∧ u.length < p.length ∧ u.length < q.length) := rfl

@[simp, grind =] lemma isProperBorder_iff {p q u : List A} :
    IsProperBorder p q u ↔ IsBorder p q u ∧ u.length < p.length ∧ u.length < q.length :=
  Iff.rfl

lemma isProperBorder_reverse {p q u : List A} :
    IsProperBorder p.reverse q.reverse u.reverse ↔ IsProperBorder q p u := by
  simp only [isProperBorder_iff, isBorder_reverse, List.length_reverse, and_comm]

/-- `u` is a `{p, q}`-border if `u` is an `rs`-border for some `r, s ∈ {p, q}`. -/
def IsAnyBorder (p q u : List A) : Prop :=
  IsBorder p p u ∨ IsBorder p q u ∨ IsBorder q p u ∨ IsBorder q q u

lemma isAnyBorder_def (p q u : List A) :
    IsAnyBorder p q u = (IsBorder p p u ∨ IsBorder p q u ∨ IsBorder q p u ∨ IsBorder q q u) := rfl

@[simp, grind =] lemma isAnyBorder_iff {p q u : List A} :
    IsAnyBorder p q u ↔ IsBorder p p u ∨ IsBorder p q u ∨ IsBorder q p u ∨ IsBorder q q u :=
  Iff.rfl

lemma isAnyBorder_iff_exists {p q u : List A} :
    IsAnyBorder p q u ↔ ∃ r s, InPair p q r ∧ InPair p q s ∧ IsBorder r s u := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨p, p, inPair_left p q, inPair_left p q, h⟩
    · exact ⟨p, q, inPair_left p q, inPair_right p q, h⟩
    · exact ⟨q, p, inPair_right p q, inPair_left p q, h⟩
    · exact ⟨q, q, inPair_right p q, inPair_right p q, h⟩
  · rintro ⟨r, s, (rfl | rfl), (rfl | rfl), h⟩ <;> simp only [isAnyBorder_iff] <;> tauto

lemma isAnyBorder_iff_exists_pickPair {p q u : List A} :
    IsAnyBorder p q u ↔ ∃ b₁ b₂ : Bool, IsBorder (pickPair p q b₁) (pickPair p q b₂) u := by
  constructor
  · rintro (h | h | h | h)
    · exact ⟨false, false, h⟩
    · exact ⟨false, true, h⟩
    · exact ⟨true, false, h⟩
    · exact ⟨true, true, h⟩
  · rintro ⟨b₁, b₂, h⟩
    cases b₁ <;> cases b₂ <;> simp only [pickPair_false, pickPair_true] at h <;>
      simp only [isAnyBorder_iff] <;> tauto

lemma isAnyBorder_iff_suffix_and_prefix {p q u : List A} :
    IsAnyBorder p q u ↔ (u <:+ p ∨ u <:+ q) ∧ (u <+: p ∨ u <+: q) := by
  simp only [isAnyBorder_iff, isBorder_iff]
  tauto

lemma isAnyBorder_symm {p q u : List A} : IsAnyBorder p q u ↔ IsAnyBorder q p u := by
  simp only [isAnyBorder_iff]; tauto

lemma isAnyBorder_reverse {p q u : List A} :
    IsAnyBorder p.reverse q.reverse u.reverse ↔ IsAnyBorder p q u := by
  simp only [isAnyBorder_iff, isBorder_reverse]; tauto

lemma isAnyBorder_nil (p q : List A) : IsAnyBorder p q [] := Or.inl (isBorder_nil p p)

lemma IsAnyBorder.length_le {p q u : List A} (hpq : p.length = q.length)
    (hu : IsAnyBorder p q u) : u.length ≤ p.length := by
  rcases isAnyBorder_iff_suffix_and_prefix.mp hu with ⟨hsuf | hsuf, _⟩
  · exact hsuf.length_le
  · simpa [← hpq] using hsuf.length_le

/-- `p` and `q` are similar when `p` and `q` have the same self-border lengths. -/
def IsSimilar (p q : List A) : Prop :=
  ∀ k : ℕ, (∃ b, IsBorder p p b ∧ b.length = k) ↔ (∃ b, IsBorder q q b ∧ b.length = k)

lemma isSimilar_def (p q : List A) :
    IsSimilar p q =
      ∀ k : ℕ, (∃ b, IsBorder p p b ∧ b.length = k) ↔ (∃ b, IsBorder q q b ∧ b.length = k) := rfl

lemma isSimilar_iff {p q : List A} :
    IsSimilar p q ↔
      ∀ k : ℕ, (∃ b, IsBorder p p b ∧ b.length = k) ↔ (∃ b, IsBorder q q b ∧ b.length = k) :=
  Iff.rfl

lemma IsSimilar.refl (p : List A) : IsSimilar p p := fun _ ↦ Iff.rfl
lemma IsSimilar.symm {p q : List A} (h : IsSimilar p q) : IsSimilar q p := fun k ↦ (h k).symm
lemma IsSimilar.trans {p q r : List A} (h₁ : IsSimilar p q) (h₂ : IsSimilar q r) :
    IsSimilar p r :=
  fun k ↦ (h₁ k).trans (h₂ k)

lemma IsSimilar.length_eq {p q : List A} (h : IsSimilar p q) : p.length = q.length := by
  obtain ⟨b₁, hb₁, hlen₁⟩ := (h p.length).mp ⟨p, isBorder_self p, rfl⟩
  obtain ⟨b₂, hb₂, hlen₂⟩ := (h q.length).mpr ⟨q, isBorder_self q, rfl⟩
  exact Nat.le_antisymm (hlen₁ ▸ hb₁.length_le_left) (hlen₂ ▸ hb₂.length_le_left)

lemma IsSimilar.reverse {p q : List A} (h : IsSimilar p q) : IsSimilar p.reverse q.reverse := by
  intro k
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hlen'⟩ := (h b.length).mp ⟨b.reverse, hb.of_reverse, by simp⟩
    exact ⟨b'.reverse, hb'.reverse, by simpa using hlen'⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hlen'⟩ := (h b.length).mpr ⟨b.reverse, hb.of_reverse, by simp⟩
    exact ⟨b'.reverse, hb'.reverse, by simpa using hlen'⟩

/-- `p` and `q` border commute when `pq`-borders and `qp`-borders have the same lengths. -/
def BorderCommutes (p q : List A) : Prop :=
  ∀ k : ℕ, (∃ b, IsBorder p q b ∧ b.length = k) ↔ (∃ b, IsBorder q p b ∧ b.length = k)

lemma borderCommutes_def (p q : List A) :
    BorderCommutes p q =
      ∀ k : ℕ, (∃ b, IsBorder p q b ∧ b.length = k) ↔ (∃ b, IsBorder q p b ∧ b.length = k) := rfl

lemma borderCommutes_iff {p q : List A} :
    BorderCommutes p q ↔
      ∀ k : ℕ, (∃ b, IsBorder p q b ∧ b.length = k) ↔ (∃ b, IsBorder q p b ∧ b.length = k) :=
  Iff.rfl

lemma BorderCommutes.refl (p : List A) : BorderCommutes p p := fun _ ↦ Iff.rfl
lemma BorderCommutes.symm {p q : List A} (h : BorderCommutes p q) : BorderCommutes q p :=
  fun k ↦ (h k).symm

lemma BorderCommutes.reverse {p q : List A} (h : BorderCommutes p q) :
    BorderCommutes p.reverse q.reverse := by
  intro k
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hlen'⟩ := (h b.length).mpr ⟨b.reverse, hb.of_reverse, by simp⟩
    exact ⟨b'.reverse, hb'.reverse, by simpa using hlen'⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨b', hb', hlen'⟩ := (h b.length).mp ⟨b.reverse, hb.of_reverse, by simp⟩
    exact ⟨b'.reverse, hb'.reverse, by simpa using hlen'⟩

/-- `{p, q}` is compatible if `p` and `q` are similar and border commute. -/
def IsCompatible (p q : List A) : Prop := IsSimilar p q ∧ BorderCommutes p q

lemma isCompatible_def (p q : List A) :
    IsCompatible p q = (IsSimilar p q ∧ BorderCommutes p q) := rfl

@[simp, grind =] lemma isCompatible_iff {p q : List A} :
    IsCompatible p q ↔ IsSimilar p q ∧ BorderCommutes p q := Iff.rfl

lemma IsCompatible.refl (p : List A) : IsCompatible p p :=
  ⟨IsSimilar.refl p, BorderCommutes.refl p⟩

lemma IsCompatible.symm {p q : List A} (h : IsCompatible p q) : IsCompatible q p :=
  ⟨h.1.symm, h.2.symm⟩

lemma isCompatible_symm {p q : List A} : IsCompatible p q ↔ IsCompatible q p :=
  ⟨IsCompatible.symm, IsCompatible.symm⟩

lemma IsCompatible.length_eq {p q : List A} (h : IsCompatible p q) : p.length = q.length :=
  h.1.length_eq

lemma IsCompatible.reverse {p q : List A} (h : IsCompatible p q) :
    IsCompatible p.reverse q.reverse :=
  ⟨h.1.reverse, h.2.reverse⟩

lemma isCompatible_reverse_iff {p q : List A} :
    IsCompatible p.reverse q.reverse ↔ IsCompatible p q :=
  ⟨fun h ↦ by simpa using h.reverse, IsCompatible.reverse⟩

lemma IsCompatible.exists_border_flip {p q u : List A} (h : IsCompatible p q) (b₁ b₂ : Bool)
    (hb : IsBorder (pickPair p q b₁) (pickPair p q b₂) u) :
    ∃ v, IsBorder (pickPair p q (!b₁)) (pickPair p q (!b₂)) v ∧ v.length = u.length := by
  cases b₁ <;> cases b₂
  · exact (h.1 u.length).mp ⟨u, hb, rfl⟩
  · exact (h.2 u.length).mp ⟨u, hb, rfl⟩
  · exact (h.2 u.length).mpr ⟨u, hb, rfl⟩
  · exact (h.1 u.length).mpr ⟨u, hb, rfl⟩

/-- Prefix flip of `u` as a prefix of `p` or `q`. -/
noncomputable def pflp (p q u : List A) : List A := by
  classical
  exact if u <+: p then q.take u.length else if u <+: q then p.take u.length else u

lemma pflp_def (p q u : List A) [Decidable (u <+: p)] [Decidable (u <+: q)] :
    pflp p q u = if u <+: p then q.take u.length else if u <+: q then p.take u.length else u := by
  unfold pflp
  congr!

@[simp, grind =] lemma pflp_nil (p q : List A) : pflp p q [] = [] := by
  classical
  simp [pflp]

lemma pflp_of_isPrefix_left {p q u : List A} (h : u <+: p) :
    pflp p q u = q.take u.length := by
  classical
  rw [pflp_def]
  split_ifs
  rfl

lemma pflp_of_isPrefix_right {p q u : List A} (h : u <+: q) :
    pflp p q u = p.take u.length := by
  classical
  rw [pflp_def]
  split_ifs with hp
  · exact (List.prefix_iff_eq_take.mp h).symm.trans (List.prefix_iff_eq_take.mp hp)
  · rfl

lemma pflp_of_not_isPrefix {p q u : List A} (hp : ¬ u <+: p) (hq : ¬ u <+: q) :
    pflp p q u = u := by
  classical
  rw [pflp_def]
  split_ifs
  rfl

lemma pflp_of_isPrefix_pickPair {p q u : List A} {b : Bool} (h : u <+: pickPair p q b) :
    pflp p q u = (pickPair p q (!b)).take u.length := by
  cases b
  · exact pflp_of_isPrefix_left h
  · exact pflp_of_isPrefix_right h

@[simp, grind =] lemma pflp_self_left (p q : List A) : pflp p q p = q.take p.length :=
  pflp_of_isPrefix_left List.prefix_rfl

@[simp, grind =] lemma pflp_self_right (p q : List A) : pflp p q q = p.take q.length :=
  pflp_of_isPrefix_right List.prefix_rfl

lemma pflp_symm (p q u : List A) : pflp q p u = pflp p q u := by
  classical
  by_cases hp : u <+: p <;> by_cases hq : u <+: q
  · rw [pflp_of_isPrefix_left hq, pflp_of_isPrefix_left hp]
    exact (List.prefix_iff_eq_take.mp hp).symm.trans (List.prefix_iff_eq_take.mp hq)
  · rw [pflp_of_isPrefix_right hp, pflp_of_isPrefix_left hp]
  · rw [pflp_of_isPrefix_left hq, pflp_of_isPrefix_right hq]
  · rw [pflp_of_not_isPrefix hq hp, pflp_of_not_isPrefix hp hq]

lemma length_pflp {p q u : List A} (hpq : p.length = q.length) :
    (pflp p q u).length = u.length := by
  classical
  by_cases hp : u <+: p
  · rw [pflp_of_isPrefix_left hp, List.length_take, Nat.min_eq_left (hp.length_le.trans hpq.le)]
  · by_cases hq : u <+: q
    · rw [pflp_of_isPrefix_right hq, List.length_take,
        Nat.min_eq_left (hq.length_le.trans hpq.symm.le)]
    · rw [pflp_of_not_isPrefix hp hq]

lemma isPrefix_pflp_of_isPrefix_pickPair {p q u : List A} {b : Bool}
    (h : u <+: pickPair p q b) : pflp p q u <+: pickPair p q (!b) := by
  rw [pflp_of_isPrefix_pickPair h]
  exact List.take_prefix _ _

lemma pflp_pflp {p q u : List A} (hpq : p.length = q.length) (hu : u <+: p ∨ u <+: q) :
    pflp p q (pflp p q u) = u := by
  rcases hu with h | h
  · rw [pflp_of_isPrefix_left h]
    have hq : q.take u.length <+: q := List.take_prefix u.length q
    rw [pflp_of_isPrefix_right hq, List.length_take,
      Nat.min_eq_left (h.length_le.trans hpq.le)]
    exact (List.prefix_iff_eq_take.mp h).symm
  · rw [pflp_of_isPrefix_right h]
    have hp : p.take u.length <+: p := List.take_prefix u.length p
    rw [pflp_of_isPrefix_left hp, List.length_take,
      Nat.min_eq_left (h.length_le.trans hpq.symm.le)]
    exact (List.prefix_iff_eq_take.mp h).symm

lemma cond_pflp_isPrefix {p q u : List A} {b c : Bool} (h : u <+: pickPair p q b) :
    cond c (pflp p q u) u <+: pickPair p q (b != c) := by
  cases c
  · simpa using h
  · simpa using isPrefix_pflp_of_isPrefix_pickPair h

lemma cond_pflp_cond_pflp {p q u : List A} (hpq : p.length = q.length)
    (hu : u <+: p ∨ u <+: q) (c₁ c₂ : Bool) :
    cond c₂ (pflp p q (cond c₁ (pflp p q u) u)) (cond c₁ (pflp p q u) u) =
      cond (c₁ != c₂) (pflp p q u) u := by
  cases c₁ <;> cases c₂ <;> simp [pflp_pflp hpq hu]

/-- Suffix flip of `u` as a suffix of `p` or `q`. -/
noncomputable def sflp (p q u : List A) : List A :=
  (pflp p.reverse q.reverse u.reverse).reverse

lemma sflp_def (p q u : List A) :
    sflp p q u = (pflp p.reverse q.reverse u.reverse).reverse := rfl

@[simp, grind =] lemma sflp_nil (p q : List A) : sflp p q [] = [] := by
  simp [sflp_def]

lemma sflp_symm (p q u : List A) : sflp q p u = sflp p q u := by
  simp only [sflp_def, pflp_symm]

@[simp, grind =] lemma sflp_reverse (p q u : List A) :
    (sflp p q u).reverse = pflp p.reverse q.reverse u.reverse := by
  simp [sflp_def]

@[simp, grind =] lemma pflp_reverse (p q u : List A) :
    (pflp p q u).reverse = sflp p.reverse q.reverse u.reverse := by
  simp [sflp_def]

lemma sflp_of_isSuffix_left {p q u : List A} (h : u <:+ p) :
    sflp p q u = q.drop (q.length - u.length) := by
  rw [sflp_def, pflp_of_isPrefix_left (List.reverse_prefix.mpr h), List.reverse_take]
  simp

lemma sflp_of_isSuffix_right {p q u : List A} (h : u <:+ q) :
    sflp p q u = p.drop (p.length - u.length) := by
  rw [sflp_def, pflp_of_isPrefix_right (List.reverse_prefix.mpr h), List.reverse_take]
  simp

lemma sflp_of_not_isSuffix {p q u : List A} (hp : ¬ u <:+ p) (hq : ¬ u <:+ q) :
    sflp p q u = u := by
  rw [sflp_def, pflp_of_not_isPrefix (by simpa using hp) (by simpa using hq), List.reverse_reverse]

lemma sflp_of_isSuffix_pickPair {p q u : List A} {b : Bool} (h : u <:+ pickPair p q b) :
    sflp p q u = (pickPair p q (!b)).drop ((pickPair p q (!b)).length - u.length) := by
  cases b
  · exact sflp_of_isSuffix_left h
  · exact sflp_of_isSuffix_right h

@[simp, grind =] lemma sflp_self_left (p q : List A) :
    sflp p q p = q.drop (q.length - p.length) :=
  sflp_of_isSuffix_left List.suffix_rfl

@[simp, grind =] lemma sflp_self_right (p q : List A) :
    sflp p q q = p.drop (p.length - q.length) :=
  sflp_of_isSuffix_right List.suffix_rfl

lemma length_sflp {p q u : List A} (hpq : p.length = q.length) :
    (sflp p q u).length = u.length := by
  rw [sflp_def, List.length_reverse, length_pflp (by simp [hpq]), List.length_reverse]

lemma isSuffix_sflp_of_isSuffix_pickPair {p q u : List A} {b : Bool}
    (h : u <:+ pickPair p q b) : sflp p q u <:+ pickPair p q (!b) := by
  rw [← List.reverse_prefix, sflp_reverse, ← pickPair_reverse]
  exact isPrefix_pflp_of_isPrefix_pickPair
    (by simpa [pickPair_reverse] using List.reverse_prefix.mpr h)

lemma sflp_sflp {p q u : List A} (hpq : p.length = q.length) (hu : u <:+ p ∨ u <:+ q) :
    sflp p q (sflp p q u) = u := by
  rw [sflp_def, sflp_def, List.reverse_reverse]
  have hrev : u.reverse <+: p.reverse ∨ u.reverse <+: q.reverse := by
    simpa [List.reverse_prefix] using hu
  rw [pflp_pflp (by simp [hpq]) hrev, List.reverse_reverse]

lemma cond_sflp_isSuffix {p q u : List A} {b c : Bool} (h : u <:+ pickPair p q b) :
    cond c (sflp p q u) u <:+ pickPair p q (b != c) := by
  rw [← List.reverse_prefix, ← pickPair_reverse]
  have hr : (cond c (sflp p q u) u).reverse =
      cond c (pflp p.reverse q.reverse u.reverse) u.reverse := by cases c <;> simp
  rw [hr]
  exact cond_pflp_isPrefix (by simpa [pickPair_reverse] using List.reverse_prefix.mpr h)

lemma cond_sflp_cond_sflp {p q u : List A} (hpq : p.length = q.length)
    (hu : u <:+ p ∨ u <:+ q) (c₁ c₂ : Bool) :
    cond c₂ (sflp p q (cond c₁ (sflp p q u) u)) (cond c₁ (sflp p q u) u) =
      cond (c₁ != c₂) (sflp p q u) u := by
  cases c₁ <;> cases c₂ <;> simp [sflp_sflp hpq hu]

/-- `u` is a 2-way `{p, q}`-border if it is a `{p, q}`-border and its prefix flip and suffix
flip agree. -/
def IsTwoWayBorder (p q u : List A) : Prop :=
  IsAnyBorder p q u ∧ pflp p q u = sflp p q u

lemma isTwoWayBorder_def (p q u : List A) :
    IsTwoWayBorder p q u = (IsAnyBorder p q u ∧ pflp p q u = sflp p q u) := rfl

@[simp, grind =] lemma isTwoWayBorder_iff {p q u : List A} :
    IsTwoWayBorder p q u ↔ IsAnyBorder p q u ∧ pflp p q u = sflp p q u := Iff.rfl

lemma isTwoWayBorder_nil (p q : List A) : IsTwoWayBorder p q [] :=
  ⟨isAnyBorder_nil p q, by simp⟩

lemma IsTwoWayBorder.isAnyBorder {p q u : List A} (h : IsTwoWayBorder p q u) :
    IsAnyBorder p q u := h.1

lemma IsTwoWayBorder.symm {p q u : List A} (h : IsTwoWayBorder p q u) :
    IsTwoWayBorder q p u := by
  refine ⟨isAnyBorder_symm.mp h.1, ?_⟩
  rw [pflp_symm, sflp_symm]
  exact h.2

lemma isTwoWayBorder_symm {p q u : List A} :
    IsTwoWayBorder p q u ↔ IsTwoWayBorder q p u :=
  ⟨IsTwoWayBorder.symm, IsTwoWayBorder.symm⟩

lemma IsTwoWayBorder.reverse {p q u : List A} (h : IsTwoWayBorder p q u) :
    IsTwoWayBorder p.reverse q.reverse u.reverse := by
  refine ⟨isAnyBorder_reverse.mpr h.1, ?_⟩
  rw [← sflp_reverse, ← pflp_reverse, h.2]

lemma isTwoWayBorder_reverse_iff {p q u : List A} :
    IsTwoWayBorder p.reverse q.reverse u.reverse ↔ IsTwoWayBorder p q u :=
  ⟨fun h ↦ by simpa using h.reverse, IsTwoWayBorder.reverse⟩

/-- Unambiguous flip `flp p q u` of a `{p, q}`-border `u`. -/
noncomputable def flp (p q u : List A) : List A := pflp p q u

lemma flp_def (p q u : List A) : flp p q u = pflp p q u := rfl
lemma flp_eq_pflp (p q u : List A) : flp p q u = pflp p q u := rfl

lemma IsTwoWayBorder.flp_eq_sflp {p q u : List A} (h : IsTwoWayBorder p q u) :
    flp p q u = sflp p q u := h.2

@[simp, grind =] lemma flp_nil (p q : List A) : flp p q [] = [] := pflp_nil p q

lemma flp_symm (p q u : List A) : flp q p u = flp p q u := pflp_symm p q u

lemma length_flp {p q u : List A} (hpq : p.length = q.length) :
    (flp p q u).length = u.length := length_pflp hpq

lemma IsTwoWayBorder.flp_reverse {p q u : List A} (h : IsTwoWayBorder p q u) :
    flp p.reverse q.reverse u.reverse = (flp p q u).reverse := by
  rw [flp_def, ← sflp_reverse, ← h.2, flp_def]

lemma flp_isPrefix_pickPair {p q u : List A} {b : Bool} (hb : u <+: pickPair p q b) :
    flp p q u <+: pickPair p q (!b) :=
  isPrefix_pflp_of_isPrefix_pickPair hb

lemma IsTwoWayBorder.flp_isSuffix_pickPair {p q u : List A} (h : IsTwoWayBorder p q u)
    {b : Bool} (hb : u <:+ pickPair p q b) : flp p q u <:+ pickPair p q (!b) := by
  rw [h.flp_eq_sflp]
  exact isSuffix_sflp_of_isSuffix_pickPair hb

lemma IsTwoWayBorder.flp_isBorder {p q u : List A} (h : IsTwoWayBorder p q u) {b₁ b₂ : Bool}
    (hb : IsBorder (pickPair p q b₁) (pickPair p q b₂) u) :
    IsBorder (pickPair p q (!b₁)) (pickPair p q (!b₂)) (flp p q u) :=
  ⟨h.flp_isSuffix_pickPair hb.isSuffix, flp_isPrefix_pickPair hb.isPrefix⟩

lemma IsTwoWayBorder.flp_isTwoWayBorder {p q u : List A} (hpq : p.length = q.length)
    (h : IsTwoWayBorder p q u) : IsTwoWayBorder p q (flp p q u) := by
  obtain ⟨b₁, b₂, hb⟩ := isAnyBorder_iff_exists_pickPair.mp h.1
  have hflp_b : IsBorder (pickPair p q (!b₁)) (pickPair p q (!b₂)) (flp p q u) :=
    h.flp_isBorder hb
  refine ⟨isAnyBorder_iff_exists_pickPair.mpr ⟨!b₁, !b₂, hflp_b⟩, ?_⟩
  have hpre : u <+: p ∨ u <+: q := (isAnyBorder_iff_suffix_and_prefix.mp h.1).2
  have hsuf : u <:+ p ∨ u <:+ q := (isAnyBorder_iff_suffix_and_prefix.mp h.1).1
  rw [flp_def, pflp_pflp hpq hpre, h.2, sflp_sflp hpq hsuf]

lemma IsTwoWayBorder.flp_flp {p q u : List A} (hpq : p.length = q.length)
    (h : IsTwoWayBorder p q u) : flp p q (flp p q u) = u := by
  have hpre : u <+: p ∨ u <+: q := (isAnyBorder_iff_suffix_and_prefix.mp h.1).2
  exact pflp_pflp hpq hpre

lemma isTwoWayBorder_iff_forall_border_flipped {p q u : List A} (hpq : p.length = q.length) :
    IsTwoWayBorder p q u ↔
      IsAnyBorder p q u ∧ ∀ b₁ b₂ : Bool,
        IsBorder (pickPair p q b₁) (pickPair p q b₂) u →
          ∃ v, IsBorder (pickPair p q (!b₁)) (pickPair p q (!b₂)) v ∧ v.length = u.length := by
  constructor
  · intro h
    refine ⟨h.1, fun b₁ b₂ hb ↦ ⟨flp p q u, h.flp_isBorder hb, length_flp hpq⟩⟩
  · rintro ⟨hu, hfor⟩
    refine ⟨hu, ?_⟩
    obtain ⟨b₁, b₂, hb⟩ := isAnyBorder_iff_exists_pickPair.mp hu
    obtain ⟨v, hv, hlen⟩ := hfor b₁ b₂ hb
    have hpre1 : pflp p q u <+: pickPair p q (!b₂) := isPrefix_pflp_of_isPrefix_pickPair hb.isPrefix
    have hpre2 : v <+: pickPair p q (!b₂) := hv.isPrefix
    have hsuf1 : sflp p q u <:+ pickPair p q (!b₁) := isSuffix_sflp_of_isSuffix_pickPair hb.isSuffix
    have hsuf2 : v <:+ pickPair p q (!b₁) := hv.isSuffix
    have hv1 : pflp p q u = v := by
      have hl : (pflp p q u).length = u.length := length_pflp hpq
      rw [List.prefix_iff_eq_take] at hpre1 hpre2
      rw [hpre1, hpre2, hl, hlen]
    have hv2 : sflp p q u = v := by
      have hl : (sflp p q u).length = u.length := length_sflp hpq
      rw [List.suffix_iff_eq_drop] at hsuf1 hsuf2
      rw [hsuf1, hsuf2, hl, hlen]
    exact hv1.trans hv2.symm

/-- Characterization: `{p, q}` is compatible iff `|p| = |q|` and every `{p, q}`-border is
2-way. -/
lemma isCompatible_iff_forall_isTwoWayBorder {p q : List A} :
    IsCompatible p q ↔ p.length = q.length ∧ ∀ u, IsAnyBorder p q u → IsTwoWayBorder p q u := by
  constructor
  · intro hc
    refine ⟨hc.length_eq, fun u hu ↦ ?_⟩
    exact (isTwoWayBorder_iff_forall_border_flipped hc.length_eq).mpr
      ⟨hu, fun b₁ b₂ hb ↦ hc.exists_border_flip b₁ b₂ hb⟩
  · rintro ⟨hpq, htwo⟩
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · constructor
      · rintro ⟨b, hb, rfl⟩
        have htb := htwo b (Or.inl hb)
        exact ⟨flp p q b, htb.flp_isBorder (b₁ := false) (b₂ := false) hb, length_flp hpq⟩
      · rintro ⟨b, hb, rfl⟩
        have htb := htwo b (Or.inr (Or.inr (Or.inr hb)))
        exact ⟨flp p q b, htb.flp_isBorder (b₁ := true) (b₂ := true) hb, length_flp hpq⟩
    · constructor
      · rintro ⟨b, hb, rfl⟩
        have htb := htwo b (Or.inr (Or.inl hb))
        exact ⟨flp p q b, htb.flp_isBorder (b₁ := false) (b₂ := true) hb, length_flp hpq⟩
      · rintro ⟨b, hb, rfl⟩
        have htb := htwo b (Or.inr (Or.inr (Or.inl hb)))
        exact ⟨flp p q b, htb.flp_isBorder (b₁ := true) (b₂ := false) hb, length_flp hpq⟩

lemma IsCompatible.isTwoWayBorder {p q u : List A} (hc : IsCompatible p q)
    (hu : IsAnyBorder p q u) : IsTwoWayBorder p q u :=
  (isCompatible_iff_forall_isTwoWayBorder.mp hc).2 u hu

lemma IsCompatible.flp_flp {p q u : List A} (hc : IsCompatible p q) (hu : IsAnyBorder p q u) :
    flp p q (flp p q u) = u :=
  (hc.isTwoWayBorder hu).flp_flp hc.length_eq

/-- Middle flip of `β` inside a decomposition `α ++ β ++ γ ∈ {p, q}`. -/
noncomputable def mflp (p q α β γ : List A) : List A := by
  classical
  exact if α ++ β ++ γ = p then wordSlice q α.length (α.length + β.length)
    else if α ++ β ++ γ = q then wordSlice p α.length (α.length + β.length)
    else β

lemma mflp_def (p q α β γ : List A) [Decidable (α ++ β ++ γ = p)]
    [Decidable (α ++ β ++ γ = q)] :
    mflp p q α β γ =
      if α ++ β ++ γ = p then wordSlice q α.length (α.length + β.length)
      else if α ++ β ++ γ = q then wordSlice p α.length (α.length + β.length)
      else β := by
  unfold mflp
  congr!

lemma mflp_of_eq_left {p q α β γ : List A} (h : α ++ β ++ γ = p) :
    mflp p q α β γ = wordSlice q α.length (α.length + β.length) := by
  classical
  rw [mflp_def]
  split_ifs
  rfl

lemma mflp_of_eq_right {p q α β γ : List A} (h : α ++ β ++ γ = q) :
    mflp p q α β γ = wordSlice p α.length (α.length + β.length) := by
  classical
  rw [mflp_def]
  split_ifs with hp
  · have hpq : p = q := hp.symm.trans h
    rw [hpq]
  · rfl

lemma mflp_of_not_eq {p q α β γ : List A} (hp : α ++ β ++ γ ≠ p) (hq : α ++ β ++ γ ≠ q) :
    mflp p q α β γ = β := by
  classical
  rw [mflp_def]
  simp only [hp, hq, ↓reduceIte]

lemma mflp_of_eq_pickPair {p q α β γ : List A} {b : Bool} (h : α ++ β ++ γ = pickPair p q b) :
    mflp p q α β γ = wordSlice (pickPair p q (!b)) α.length (α.length + β.length) := by
  cases b
  · exact mflp_of_eq_left h
  · exact mflp_of_eq_right h

@[simp, grind =] lemma mflp_nil_mid (p q α γ : List A) : mflp p q α [] γ = [] := by
  classical
  rw [mflp_def]
  split_ifs <;> simp

lemma mflp_symm (p q α β γ : List A) : mflp q p α β γ = mflp p q α β γ := by
  classical
  by_cases hp : α ++ β ++ γ = p <;> by_cases hq : α ++ β ++ γ = q
  · have hpq : p = q := hp.symm.trans hq
    rw [mflp_of_eq_left hq, mflp_of_eq_left hp, hpq]
  · rw [mflp_of_eq_right hp, mflp_of_eq_left hp]
  · rw [mflp_of_eq_left hq, mflp_of_eq_right hq]
  · rw [mflp_of_not_eq hq hp, mflp_of_not_eq hp hq]

lemma length_mflp {p q α β γ : List A} (hpq : p.length = q.length) :
    (mflp p q α β γ).length = β.length := by
  classical
  rw [mflp_def]
  split_ifs with hp hq
  · have hlen : α.length + β.length ≤ q.length := by
      have := congrArg List.length hp
      simp only [List.length_append] at this
      omega
    rw [length_wordSlice_of_le q hlen]
    omega
  · have hlen : α.length + β.length ≤ p.length := by
      have := congrArg List.length hq
      simp only [List.length_append] at this
      omega
    rw [length_wordSlice_of_le p hlen]
    omega
  · rfl

lemma pickPair_eq_pflp_mflp_sflp {p q α β γ : List A} {b : Bool}
    (hpq : p.length = q.length) (h : α ++ β ++ γ = pickPair p q b) :
    pickPair p q (!b) = pflp p q α ++ mflp p q α β γ ++ sflp p q γ := by
  have ha_pre : α <+: pickPair p q b := ⟨β ++ γ, by simpa [List.append_assoc] using h⟩
  have hc_suf : γ <:+ pickPair p q b := ⟨α ++ β, h⟩
  have hlen : (pickPair p q b).length = (pickPair p q (!b)).length := by
    cases b <;> simp [hpq]
  have habg : α.length + β.length + γ.length = (pickPair p q (!b)).length := by
    rw [← hlen, ← h]
    simp only [List.length_append]
  have hpflp : pflp p q α = (pickPair p q (!b)).take α.length := pflp_of_isPrefix_pickPair ha_pre
  have hsflp : sflp p q γ = (pickPair p q (!b)).drop (α.length + β.length) := by
    rw [sflp_of_isSuffix_pickPair hc_suf,
      show (pickPair p q (!b)).length - γ.length = α.length + β.length by omega]
  rw [mflp_of_eq_pickPair h, hpflp, hsflp]
  exact (take_append_wordSlice_append_drop (pickPair p q (!b)) (Nat.le_add_right _ _)).symm

lemma mflp_reverse {p q α β γ : List A} (hpq : p.length = q.length)
    (h : InPair p q (α ++ β ++ γ)) :
    (mflp p q α β γ).reverse = mflp p.reverse q.reverse γ.reverse β.reverse α.reverse := by
  obtain ⟨b, hb⟩ := inPair_iff_exists_pickPair.mp h
  have hrev : γ.reverse ++ β.reverse ++ α.reverse = pickPair p.reverse q.reverse b := by
    rw [pickPair_reverse, ← hb]
    simp [List.append_assoc]
  have hlen_p : α.length + β.length + γ.length = (pickPair p q (!b)).length := by
    rw [length_pickPair hpq (!b), ← length_pickPair hpq b, ← hb]
    simp only [List.length_append]
  have hlen : α.length + β.length ≤ (pickPair p q (!b)).length := by omega
  rw [mflp_of_eq_pickPair hb, mflp_of_eq_pickPair hrev, pickPair_reverse,
    wordSlice_reverse _ (Nat.le_add_right _ _) hlen]
  simp only [List.length_reverse]
  congr 2 <;> omega

lemma mflp_eq_of_tripartition_flip {p q α β γ α' β' γ' : List A} {b : Bool}
    (h₁ : α ++ β ++ γ = pickPair p q b)
    (h₂ : α' ++ β' ++ γ' = pickPair p q (!b))
    (ha : α'.length = α.length) (hb : β'.length = β.length) :
    β' = mflp p q α β γ ∧ mflp p q α' β' γ' = β := by
  have h₂_b : β' = wordSlice (pickPair p q (!b)) α.length (α.length + β.length) := by
    have ht := take_append_wordSlice_append_drop (pickPair p q (!b))
      (Nat.le_add_right α.length β.length)
    have htake : (pickPair p q (!b)).take α.length = α' := by
      rw [← h₂, List.append_assoc, ← ha, List.take_left]
    have hdrop : (pickPair p q (!b)).drop (α.length + β.length) = γ' := by
      rw [← h₂, ← ha, ← hb, ← List.length_append, List.drop_left]
    rw [htake, hdrop, List.append_assoc] at ht
    have h₂a : α' ++ (β' ++ γ') = pickPair p q (!b) := by
      simpa [List.append_assoc] using h₂
    have ht' := List.append_cancel_left (ht.trans h₂a.symm)
    exact (List.append_cancel_right ht').symm
  rw [mflp_of_eq_pickPair h₁, mflp_of_eq_pickPair h₂]
  have h₁_b : wordSlice (pickPair p q b) α'.length (α'.length + β'.length) = β := by
    have htake : (pickPair p q b).take α'.length = α := by
      rw [← h₁, List.append_assoc, ha, List.take_left]
    have hdrop : (pickPair p q b).drop (α'.length + β'.length) = γ := by
      rw [← h₁, ha, hb, ← List.length_append, List.drop_left]
    have ht := take_append_wordSlice_append_drop (pickPair p q b)
      (Nat.le_add_right α'.length β'.length)
    rw [htake, hdrop, List.append_assoc] at ht
    have h₁a : α ++ (β ++ γ) = pickPair p q b := by
      simpa [List.append_assoc] using h₁
    have ht' := List.append_cancel_left (ht.trans h₁a.symm)
    exact List.append_cancel_right ht'
  have hb_eq : (!(!b)) = b := by cases b <;> rfl
  rw [hb_eq, h₁_b, h₂_b]
  exact ⟨rfl, rfl⟩

/-- `u` is a `{p, q}`-unifix if it is a prefix and suffix of both `p` and `q`. -/
def IsUnifix (p q u : List A) : Prop := u <+: p ∧ u <+: q ∧ u <:+ p ∧ u <:+ q

lemma isUnifix_def (p q u : List A) :
    IsUnifix p q u = (u <+: p ∧ u <+: q ∧ u <:+ p ∧ u <:+ q) := rfl

@[simp, grind =] lemma isUnifix_iff {p q u : List A} :
    IsUnifix p q u ↔ u <+: p ∧ u <+: q ∧ u <:+ p ∧ u <:+ q := Iff.rfl

lemma isUnifix_nil (p q : List A) : IsUnifix p q [] :=
  ⟨List.nil_prefix, List.nil_prefix, List.nil_suffix, List.nil_suffix⟩

lemma IsUnifix.symm {p q u : List A} (h : IsUnifix p q u) : IsUnifix q p u :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

lemma IsUnifix.reverse {p q u : List A} (h : IsUnifix p q u) :
    IsUnifix p.reverse q.reverse u.reverse :=
  ⟨List.reverse_prefix.mpr h.2.2.1, List.reverse_prefix.mpr h.2.2.2,
    List.reverse_suffix.mpr h.1, List.reverse_suffix.mpr h.2.1⟩

lemma isUnifix_reverse_iff {p q u : List A} :
    IsUnifix p.reverse q.reverse u.reverse ↔ IsUnifix p q u :=
  ⟨fun h ↦ by simpa using h.reverse, IsUnifix.reverse⟩

lemma IsUnifix.isAnyBorder {p q u : List A} (h : IsUnifix p q u) : IsAnyBorder p q u :=
  Or.inl ⟨h.2.2.1, h.1⟩

lemma IsUnifix.flp_eq {p q u : List A} (h : IsUnifix p q u) : flp p q u = u := by
  rw [flp_def, pflp_of_isPrefix_left h.1, ← List.prefix_iff_eq_take.mp h.2.1]

lemma IsUnifix.isTwoWayBorder {p q u : List A} (h : IsUnifix p q u) : IsTwoWayBorder p q u := by
  refine ⟨h.isAnyBorder, ?_⟩
  rw [pflp_of_isPrefix_left h.1, ← List.prefix_iff_eq_take.mp h.2.1,
    sflp_of_isSuffix_left h.2.2.1, ← List.suffix_iff_eq_drop.mp h.2.2.2]

lemma isUnifix_of_flp_eq {p q u : List A}
    (hu : IsAnyBorder p q u) (htwo : IsTwoWayBorder p q u) (heq : flp p q u = u) :
    IsUnifix p q u := by
  obtain ⟨hsuf, hpre⟩ := isAnyBorder_iff_suffix_and_prefix.mp hu
  have hpre' : u <+: p ∧ u <+: q := by
    rcases hpre with hp | hq
    · exact ⟨hp, heq ▸ flp_isPrefix_pickPair (b := false) hp⟩
    · exact ⟨heq ▸ flp_isPrefix_pickPair (b := true) hq, hq⟩
  have hsuf' : u <:+ p ∧ u <:+ q := by
    rcases hsuf with hp | hq
    · exact ⟨hp, heq ▸ htwo.flp_isSuffix_pickPair (b := false) hp⟩
    · exact ⟨heq ▸ htwo.flp_isSuffix_pickPair (b := true) hq, hq⟩
  exact ⟨hpre'.1, hpre'.2, hsuf'.1, hsuf'.2⟩

lemma isUnifix_iff_flp_eq {p q u : List A} (hu : IsAnyBorder p q u) :
    IsUnifix p q u ↔ IsTwoWayBorder p q u ∧ flp p q u = u :=
  ⟨fun h ↦ ⟨h.isTwoWayBorder, h.flp_eq⟩, fun ⟨ht, heq⟩ ↦ isUnifix_of_flp_eq hu ht heq⟩

end BordersAndCompatibility

end Papers.arxiv_2610_31967
