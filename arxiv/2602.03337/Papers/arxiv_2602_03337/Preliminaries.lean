module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.List.Lex
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic

/-!
# Boolean-Group Alphabets, Word XOR, Longest Common Prefix, and Contiguous Factors

This module formalizes the foundational alphabet and word operations from Section 2.1 of Florian
Ingels, Antoine Limasset, Camille Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers
sharing the same XOR-based minimizer* (`arXiv:2602.03337v1`):

1. **Boolean-group XOR alphabets**: finite alphabets `α` of size $2^b$ equipped with componentwise
   bitwise XOR (`[AddCommGroup α] [Module (ZMod 2) α]`), including transfer from any
   `b`-bit vector bijection `α ≃ (Fin b → ZMod 2)` or cardinality `Fintype.card α = 2 ^ b`, proof
   that `Fintype.card α = 2 ^ b`, and involution/cancellation identities.
2. **Word-level XOR (`wordXor`)**: componentwise XOR of lists with length, `take`, `drop`,
   `append`, and involution laws.
3. **Lexicographical order splitting, longest common prefix (`lcp`), and factor extraction
   (`factorAt`)**: prefix-suffix reductions for lexicographical order on words and exact
   characterizations of `lcp` and contiguous $m$-mer factors `factorAt`.

## Main declarations

- `Papers.arxiv_2602_03337.exists_booleanGroup_of_equiv`,
  `Papers.arxiv_2602_03337.exists_booleanGroup_of_card_eq_two_pow`,
  `Papers.arxiv_2602_03337.exists_card_eq_two_pow`: equivalence between finite Boolean-group
  structures and cardinality $2^b$.
- `Papers.arxiv_2602_03337.wordXor`: componentwise XOR of words.
- `Papers.arxiv_2602_03337.lcp`: longest common prefix length of two words.
- `Papers.arxiv_2602_03337.factorAt`: contiguous $m$-mer factor extraction at a 0-based index,
  together with shared prefix-extension helpers `getElem_take_append_singleton_append`,
  `getElem_take_append_cons`, `take_take_append_cons`, `take_eq_of_eq_take_append`, and
  `length_take_append_singleton_append`.

## Source correspondence

- `vigemer.tex` (Section 2.1, lines 6–31).
-/

public section

namespace Papers.arxiv_2602_03337

/-! ### 1. Boolean-Group XOR Alphabets -/

section BooleanAlphabet

/-- Any alphabet `α` equipped with a bijection `e : α ≃ (Fin b → ZMod 2)` admits an elementary
abelian 2-group (Boolean group) XOR structure `[AddCommGroup α]` and `[Module (ZMod 2) α]`. -/
theorem exists_booleanGroup_of_equiv {α : Type*} {b : ℕ} (e : α ≃ (Fin b → ZMod 2)) :
    ∃ inst : AddCommGroup α, Nonempty (@Module (ZMod 2) α _ inst.toAddCommMonoid) := by
  let instAdd : AddCommGroup α := e.addCommGroup
  let addEq : α ≃+ (Fin b → ZMod 2) :=
    { toEquiv := e
      map_add' := fun x y ↦ by
        change e (e.symm (e x + e y)) = e x + e y
        simp }
  exact ⟨instAdd, ⟨@AddEquiv.module (ZMod 2) α (Fin b → ZMod 2) _
    instAdd.toAddCommMonoid _ _ addEq⟩⟩

/-- Any finite alphabet `α` of cardinality `2 ^ b` admits a Boolean-group XOR structure. -/
theorem exists_booleanGroup_of_card_eq_two_pow {α : Type*} [Fintype α] {b : ℕ}
    (hcard : Fintype.card α = 2 ^ b) :
    ∃ inst : AddCommGroup α, Nonempty (@Module (ZMod 2) α _ inst.toAddCommMonoid) := by
  have hcard2 : Fintype.card α = Fintype.card (Fin b → ZMod 2) := by
    simp [hcard]
  exact exists_booleanGroup_of_equiv (Fintype.equivOfCardEq hcard2)

section AddCommGroupOnly

variable {α : Type*} [AddCommGroup α]

/-- Right-translation by a fixed key letter `c` is injective. -/
theorem xor_right_inj (a b c : α) : a + c = b + c ↔ a = b :=
  add_left_inj c

/-- Left-translation by a fixed key letter `c` is injective. -/
theorem xor_left_inj (a b c : α) : c + a = c + b ↔ a = b :=
  add_right_inj c

end AddCommGroupOnly

variable {α : Type*} [AddCommGroup α] [Module (ZMod 2) α]

/-- Every element in a Boolean group satisfies `a + a = 0` (XOR self-inverse). -/
@[scoped simp]
theorem xor_self (a : α) : a + a = 0 := by
  have h : (2 : ZMod 2) • a = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  rwa [two_smul] at h

/-- Right cancellation for XOR: `(a + b) + b = a`. -/
@[scoped simp]
theorem xor_cancel_right (a b : α) : a + b + b = a := by
  rw [add_assoc, xor_self, add_zero]

/-- Left cancellation for XOR: `a + (a + b) = b`. -/
@[scoped simp]
theorem xor_cancel_left (a b : α) : a + (a + b) = b := by
  rw [← add_assoc, xor_self, zero_add]

/-- `a + b = 0` holds if and only if `a = b`. -/
@[scoped simp]
theorem xor_eq_zero_iff (a b : α) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a + b + b := (xor_cancel_right a b).symm
      _ = 0 + b := by rw [h]
      _ = b := zero_add b
  · rintro rfl
    exact xor_self a

/-- Any finite Boolean-group alphabet `α` has cardinality `2 ^ b` for some `b : ℕ`. -/
theorem exists_card_eq_two_pow [Fintype α] : ∃ b : ℕ, Fintype.card α = 2 ^ b := by
  refine ⟨Module.finrank (ZMod 2) α, ?_⟩
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := α)]
  simp

end BooleanAlphabet

/-! ### 2. Word-Level XOR (`wordXor`) -/

section WordXor

variable {α : Type*}

/-- Componentwise XOR of two words `x, y : List α`, truncating to the shorter length (in
particular, `wordXor [] y = []` and `wordXor x [] = []`). -/
@[expose] def wordXor [Add α] (x y : List α) : List α :=
  List.zipWith (· + ·) x y

/-- Definitional unfolding of `wordXor`. -/
theorem wordXor_def [Add α] (x y : List α) :
    wordXor x y = List.zipWith (· + ·) x y :=
  rfl

@[simp, grind =]
theorem length_wordXor [Add α] (x y : List α) :
    (wordXor x y).length = min x.length y.length := by
  simp [wordXor_def]

@[simp, grind =]
theorem wordXor_nil_left [Add α] (y : List α) : wordXor [] y = [] :=
  rfl

@[simp, grind =]
theorem wordXor_nil_right [Add α] (x : List α) : wordXor x [] = [] := by
  cases x <;> rfl

@[simp, grind =]
theorem wordXor_cons_cons [Add α] (a b : α) (x y : List α) :
    wordXor (a :: x) (b :: y) = (a + b) :: wordXor x y :=
  rfl

/-- Taking `n` letters commutes with `wordXor`. -/
theorem wordXor_take [Add α] (x y : List α) (n : ℕ) :
    (wordXor x y).take n = wordXor (x.take n) (y.take n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => simp
    | cons a xs =>
      cases y with
      | nil => simp
      | cons b ys => simp [ih]

/-- Dropping `n` letters commutes with `wordXor`. -/
theorem wordXor_drop [Add α] (x y : List α) (n : ℕ) :
    (wordXor x y).drop n = wordXor (x.drop n) (y.drop n) := by
  induction n generalizing x y with
  | zero => simp
  | succ n ih =>
    cases x with
    | nil => simp
    | cons a xs =>
      cases y with
      | nil => simp
      | cons b ys => simp [ih]

/-- Concatenation distributes over `wordXor` on equal-length prefixes. -/
theorem wordXor_append [Add α] (x₁ x₂ y₁ y₂ : List α) (h : x₁.length = y₁.length) :
    wordXor (x₁ ++ x₂) (y₁ ++ y₂) = wordXor x₁ y₁ ++ wordXor x₂ y₂ := by
  induction x₁ generalizing y₁ with
  | nil =>
    cases y₁ with
    | nil => simp
    | cons _ _ => simp at h
  | cons a xs ih =>
    cases y₁ with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih ys h]

/-- Indexing into `wordXor x y` when `i < x.length` and `i < y.length`. -/
theorem getElem_wordXor [Add α] (x y : List α) (i : ℕ)
    (hx : i < x.length) (hy : i < y.length) :
    (wordXor x y)[i]'(by simp [hx, hy]) = x[i] + y[i] := by
  simp [wordXor_def]

/-- Word XOR with a zero word acts as the identity on words of length `≤ n`. -/
theorem wordXor_replicate_zero [AddMonoid α] (x : List α) (n : ℕ) (hx : x.length ≤ n) :
    wordXor x (List.replicate n 0) = x := by
  induction x generalizing n with
  | nil => simp
  | cons a xs ih =>
    cases n with
    | zero => simp at hx
    | succ m =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at hx
      simp [List.replicate_succ, ih m hx]

variable [AddCommGroup α] [Module (ZMod 2) α]

/-- Right cancellation for word XOR when `x.length ≤ y.length`. -/
theorem wordXor_cancel_right (x y : List α) (h : x.length ≤ y.length) :
    wordXor (wordXor x y) y = x := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons, Nat.succ_le_succ_iff] at h
      simp [ih ys h]

/-- Right-translation by `z` is injective on words of length `≤ z.length`. -/
theorem wordXor_eq_iff (x y z : List α) (hx : x.length ≤ z.length) (hy : y.length ≤ z.length) :
    wordXor x z = wordXor y z ↔ x = y := by
  constructor
  · intro h
    calc
      x = wordXor (wordXor x z) z := (wordXor_cancel_right x z hx).symm
      _ = wordXor (wordXor y z) z := by rw [h]
      _ = y := wordXor_cancel_right y z hy
  · rintro rfl
    rfl

end WordXor

/-! ### 3. Lexicographical Order Splitting, Longest Common Prefix, and Factors -/

section LexAndLcp

/-- Strict lexicographical inequality on `n`-prefixes implies strict lexicographical inequality on
the full lists. -/
theorem list_lt_of_take_lt {α : Type*} [LinearOrder α] {x y : List α} {n : ℕ}
    (h : x.take n < y.take n) : x < y := by
  change List.Lex (· < ·) (x.take n) (y.take n) at h
  change List.Lex (· < ·) x y
  induction n generalizing x y with
  | zero =>
    simp only [List.take_zero] at h
    exact absurd h (lt_irrefl ([] : List α))
  | succ n ih =>
    cases x with
    | nil =>
      cases y with
      | nil =>
        simp only [List.take_nil] at h
        exact absurd h (lt_irrefl ([] : List α))
      | cons b ys => exact List.Lex.nil
    | cons a xs =>
      cases y with
      | nil =>
        simp only [List.take_succ_cons, List.take_nil] at h
        cases h
      | cons b ys =>
        simp only [List.take_succ_cons] at h
        rcases lt_trichotomy a b with hab | rfl | hba
        · exact List.Lex.rel hab
        · rw [List.lex_cons_iff] at h
          exact List.Lex.cons (ih h)
        · cases h with
          | rel hab => exact (lt_asymm hab hba).elim
          | cons _ => exact (lt_irrefl a hba).elim

private theorem list_lex_append_left_iff {α : Type*} [LinearOrder α] (p u v : List α) :
    p ++ u < p ++ v ↔ u < v := by
  induction p with
  | nil => rfl
  | cons a tl ih =>
    change List.Lex (· < ·) ((a :: tl) ++ u) ((a :: tl) ++ v) ↔ u < v
    rw [List.cons_append, List.cons_append, List.lex_cons_iff]
    exact ih

/-- When two lists share the same `n`-prefix, strict lexicographical comparison reduces to their
`n`-suffixes. -/
theorem list_lt_iff_drop_lt_of_take_eq {α : Type*} [LinearOrder α] {x y : List α} {n : ℕ}
    (h : x.take n = y.take n) : x < y ↔ x.drop n < y.drop n := by
  conv_lhs => rw [← List.take_append_drop n x, ← List.take_append_drop n y, h]
  exact list_lex_append_left_iff (y.take n) (x.drop n) (y.drop n)

/-- When two lists share the same `n`-prefix, non-strict lexicographical comparison reduces to
their `n`-suffixes. -/
theorem list_le_iff_drop_le_of_take_eq {α : Type*} [LinearOrder α] {x y : List α} {n : ℕ}
    (h : x.take n = y.take n) : x ≤ y ↔ x.drop n ≤ y.drop n := by
  simp only [le_iff_lt_or_eq]
  have heq : x = y ↔ x.drop n = y.drop n := by
    constructor
    · rintro rfl; rfl
    · intro hdrop
      calc
        x = x.take n ++ x.drop n := (List.take_append_drop n x).symm
        _ = y.take n ++ y.drop n := by rw [h, hdrop]
        _ = y := List.take_append_drop n y
  rw [list_lt_iff_drop_lt_of_take_eq h, heq]

/-- If two lists agree on their `n`-prefixes and `x[n] < y[n]`, then `x < y` lexicographically. -/
theorem list_lt_of_take_eq_of_getElem_lt {α : Type*} [LinearOrder α]
    {x y : List α} {n : ℕ} (hx : n < x.length) (hy : n < y.length)
    (htake : x.take n = y.take n) (hlt : x[n] < y[n]) : x < y := by
  rw [list_lt_iff_drop_lt_of_take_eq htake, List.drop_eq_getElem_cons hx,
    List.drop_eq_getElem_cons hy]
  exact List.Lex.rel hlt

/-- If two lists agree on their `n`-prefixes and differ at index `n`, then `x < y ↔ x[n] < y[n]`. -/
theorem list_lt_iff_getElem_lt_of_take_eq_of_ne {α : Type*} [LinearOrder α]
    {x y : List α} {n : ℕ} (hx : n < x.length) (hy : n < y.length)
    (htake : x.take n = y.take n) (hne : x[n] ≠ y[n]) : x < y ↔ x[n] < y[n] := by
  rw [list_lt_iff_drop_lt_of_take_eq htake]
  generalize ha : x[n] = a at hne ⊢
  generalize hb : y[n] = b at hne ⊢
  have hdx : x.drop n = a :: x.drop (n + 1) := ha ▸ List.drop_eq_getElem_cons hx
  have hdy : y.drop n = b :: y.drop (n + 1) := hb ▸ List.drop_eq_getElem_cons hy
  rw [hdx, hdy]
  exact ⟨fun h ↦ by cases h with | rel hlt => exact hlt | cons _ => exact (hne rfl).elim,
    List.Lex.rel⟩

/-- Equal-length prefixes satisfying `l₁ < l₂` preserve strict lexicographical order under right
concatenation. -/
theorem list_append_lt_of_lt {α : Type*} [LT α] :
    ∀ {l₁ l₂ : List α} (r₁ r₂ : List α), l₁.length = l₂.length → l₁ < l₂ →
      l₁ ++ r₁ < l₂ ++ r₂
  | [], [], _, _, _, h => by simp at h
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | [], _ :: _, _, _, hlen, _ => by simp at hlen
  | _ :: as, _ :: bs, r₁, r₂, hlen, h => by
    cases h with
    | rel hlt => exact List.Lex.rel hlt
    | cons htl => exact List.Lex.cons (list_append_lt_of_lt r₁ r₂ (Nat.succ.inj hlen) htl)

/-- Length of the longest common prefix of two lists. -/
@[expose] def lcp {α : Type*} [DecidableEq α] : List α → List α → ℕ
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => if a = b then lcp xs ys + 1 else 0

/-- Definitional unfolding of `lcp`. -/
theorem lcp_def {α : Type*} [DecidableEq α] (x y : List α) :
    lcp x y =
      match x, y with
      | [], _ => 0
      | _, [] => 0
      | a :: xs, b :: ys => if a = b then lcp xs ys + 1 else 0 := by
  cases x <;> cases y <;> rfl

@[simp, grind =]
theorem lcp_nil_left {α : Type*} [DecidableEq α] (y : List α) : lcp [] y = 0 :=
  rfl

@[simp, grind =]
theorem lcp_nil_right {α : Type*} [DecidableEq α] (x : List α) : lcp x [] = 0 := by
  cases x <;> rfl

@[simp, grind =]
theorem lcp_cons_cons {α : Type*} [DecidableEq α] (a b : α) (xs ys : List α) :
    lcp (a :: xs) (b :: ys) = if a = b then lcp xs ys + 1 else 0 :=
  rfl

/-- `lcp x y` is at most `x.length`. -/
theorem lcp_le_left {α : Type*} [DecidableEq α] (x y : List α) : lcp x y ≤ x.length := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [lcp_cons_cons, List.length_cons]
      split_ifs
      · exact Nat.succ_le_succ (ih ys)
      · exact Nat.zero_le _

/-- `lcp x y` is at most `y.length`. -/
theorem lcp_le_right {α : Type*} [DecidableEq α] (x y : List α) : lcp x y ≤ y.length := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [lcp_cons_cons, List.length_cons]
      split_ifs
      · exact Nat.succ_le_succ (ih ys)
      · exact Nat.zero_le _

/-- The prefixes of `x` and `y` of length `lcp x y` coincide. -/
theorem take_lcp_eq {α : Type*} [DecidableEq α] (x y : List α) :
    x.take (lcp x y) = y.take (lcp x y) := by
  induction x generalizing y with
  | nil => simp
  | cons a xs ih =>
    cases y with
    | nil => simp
    | cons b ys =>
      simp only [lcp_cons_cons]
      split_ifs with h
      · subst h
        simp only [List.take_succ_cons, ih ys]
      · simp

/-- When `lcp x y < x.length` and `lcp x y < y.length`, the letters at index `lcp x y` differ. -/
theorem getElem_lcp_ne {α : Type*} [DecidableEq α] (x y : List α)
    (hx : lcp x y < x.length) (hy : lcp x y < y.length) :
    x[lcp x y] ≠ y[lcp x y] := by
  induction x generalizing y with
  | nil => simp at hx
  | cons a xs ih =>
    cases y with
    | nil => simp at hy
    | cons b ys =>
      by_cases hab : a = b
      · subst hab
        simp only [lcp_cons_cons, ↓reduceIte, List.length_cons] at hx hy ⊢
        have hx' : lcp xs ys < xs.length := by omega
        have hy' : lcp xs ys < ys.length := by omega
        simp only [List.getElem_cons_succ]
        exact ih ys hx' hy'
      · simp [hab]

/-- Characterization of `lcp x y = i`. -/
theorem lcp_eq_iff {α : Type*} [DecidableEq α] (x y : List α) (i : ℕ) :
    lcp x y = i ↔
      i ≤ x.length ∧ i ≤ y.length ∧ x.take i = y.take i ∧
        ∀ (hx : i < x.length) (hy : i < y.length), x[i] ≠ y[i] := by
  constructor
  · rintro rfl
    exact ⟨lcp_le_left x y, lcp_le_right x y, take_lcp_eq x y, getElem_lcp_ne x y⟩
  · rintro ⟨hx, hy, htake, hne⟩
    induction i generalizing x y with
    | zero =>
      cases x with
      | nil => simp
      | cons a xs =>
        cases y with
        | nil => simp
        | cons b ys =>
          have hab : a ≠ b := hne (by simp) (by simp)
          simp [hab]
    | succ i ih =>
      cases x with
      | nil => simp at hx
      | cons a xs =>
        cases y with
        | nil => simp at hy
        | cons b ys =>
          simp only [List.length_cons, Nat.succ_le_succ_iff, List.take_succ_cons,
            List.cons.injEq] at hx hy htake
          rcases htake with ⟨rfl, htake'⟩
          have hne' : ∀ (hx' : i < xs.length) (hy' : i < ys.length), xs[i] ≠ ys[i] := by
            intro hx' hy'
            exact hne (Nat.succ_lt_succ hx') (Nat.succ_lt_succ hy')
          simp [ih xs ys hx hy htake' hne']

/-- If `x` and `y` agree on their length-`n` prefixes, then `n ≤ lcp x y`. -/
theorem le_lcp_of_take_eq {α : Type*} [DecidableEq α] (x y : List α) (n : ℕ)
    (hx : n ≤ x.length) (hy : n ≤ y.length) (htake : x.take n = y.take n) : n ≤ lcp x y := by
  by_contra hlt; rw [not_le] at hlt
  have hg := getElem_lcp_ne x y (by omega) (by omega)
  have h1 : (x.take n)[lcp x y]'(by simp [hx, hlt]) = x[lcp x y]'(by omega) := List.getElem_take
  have h2 : (y.take n)[lcp x y]'(by simp [hy, hlt]) = y[lcp x y]'(by omega) := List.getElem_take
  rw [← h1, ← h2] at hg; simp [htake] at hg

/-- If `n ≤ lcp x y`, then `x.take n = y.take n`. -/
theorem take_eq_of_le_lcp {α : Type*} [DecidableEq α] (x y : List α) (n : ℕ)
    (h : n ≤ lcp x y) : x.take n = y.take n := by
  have h2 := congrArg (fun l : List α ↦ List.take n l) (take_lcp_eq x y)
  simpa [List.take_take, Nat.min_eq_left h] using h2

/-- Appending `z` after `y` preserves `lcp y w` whenever `lcp y w < y.length`. -/
theorem lcp_append_of_lt {α : Type*} [DecidableEq α] (y z w : List α)
    (h : lcp y w < y.length) : lcp (y ++ z) w = lcp y w := by
  rw [lcp_eq_iff]
  refine ⟨le_trans (lcp_le_left y w) (by simp), lcp_le_right y w, ?_, ?_⟩
  · rw [List.take_append_of_le_length (lcp_le_left y w)]
    exact take_lcp_eq y w
  · intro _ hy
    rw [List.getElem_append_left h]
    exact getElem_lcp_ne y w h hy

/-- Appending `z` to `y` when `w` is already a prefix of `y` gives `lcp (y ++ z) w = w.length`. -/
theorem lcp_append_of_prefix {α : Type*} [DecidableEq α] (y z w : List α)
    (hw : w.length ≤ y.length) (hp : y.take w.length = w) :
    lcp (y ++ z) w = w.length := by
  rw [lcp_eq_iff]
  refine ⟨le_trans hw (by simp), le_rfl, ?_, fun _ hy ↦ (Nat.lt_irrefl _ hy).elim⟩
  rw [List.take_append_of_le_length hw, hp, List.take_length]

/-- Splitting `lcp x y` across a shared prefix of length `k ≤ lcp x y`. -/
theorem lcp_eq_add_lcp_drop {α : Type*} [DecidableEq α] (x y : List α) {k : ℕ}
    (hk : k ≤ lcp x y) : lcp x y = k + lcp (x.drop k) (y.drop k) := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    cases x with
    | nil => simp at hk
    | cons a xs =>
      cases y with
      | nil => simp at hk
      | cons b ys =>
        simp only [lcp_cons_cons] at hk ⊢
        split_ifs at hk with hab
        · subst hab
          simp only [↓reduceIte, List.drop_succ_cons]
          have ih' := ih xs ys (Nat.succ_le_succ_iff.mp hk)
          omega
        · simp at hk

/-- Length of a `List.Vector α n` as a list. -/
theorem vec_len {α : Type*} {n : ℕ} (v : List.Vector α n) : v.toList.length = n :=
  v.2

/-- Cardinality of `List.Vector α n` equals `Fintype.card α ^ n`. -/
theorem card_vector {α : Type*} [Fintype α] (n : ℕ) :
    Fintype.card (List.Vector α n) = (Fintype.card α) ^ n := by
  rw [Fintype.card_congr (Equiv.vectorEquivFin α n)]
  simp

/-- Contiguous length-`m` factor of `x` starting at 0-based index `j`. -/
@[expose] def factorAt {α : Type*} (x : List α) (j m : ℕ) : List α :=
  (x.drop j).take m

/-- Definitional unfolding of `factorAt`. -/
theorem factorAt_def {α : Type*} (x : List α) (j m : ℕ) :
    factorAt x j m = (x.drop j).take m :=
  rfl

@[simp, grind =]
theorem length_factorAt {α : Type*} (x : List α) (j m : ℕ) (h : j + m ≤ x.length) :
    (factorAt x j m).length = m := by
  rw [factorAt_def, List.length_take, List.length_drop]
  omega

/-- Shifting `factorAt` inside `y ++ z` when `j + m ≤ y.length`. -/
theorem factorAt_append_left {α : Type*} (y z : List α) (j m : ℕ) (h : j + m ≤ y.length) :
    factorAt (y ++ z) j m = factorAt y j m := by
  rw [factorAt_def, factorAt_def, List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- Shifting `factorAt` across `y ++ z` when `y.length ≤ j`. -/
theorem factorAt_append_right {α : Type*} (y z : List α) (j m : ℕ) (h : y.length ≤ j) :
    factorAt (y ++ z) j m = factorAt z (j - y.length) m := by
  rw [factorAt_def, factorAt_def, List.drop_append, List.drop_eq_nil_iff.mpr h, List.nil_append]

/-- Shifting `factorAt` into the right factor at offset `p.length + r`. -/
theorem factorAt_append_add {α : Type*} (p q : List α) (r m : ℕ) :
    factorAt (p ++ q) (p.length + r) m = factorAt q r m := by
  rw [factorAt_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- Indexing into `factorAt x j m` for `r < m` when `j + m ≤ x.length`. -/
theorem getElem_factorAt {α : Type*} (x : List α) (j m r : ℕ)
    (hr : r < m) (hjm : j + m ≤ x.length) :
    (factorAt x j m)[r]'(by rw [length_factorAt x j m hjm]; exact hr) =
      x[j + r]'(by omega) := by
  simp [factorAt_def]

/-- Indexing into `factorAt x j m` with an explicit index equation `j + r = idx`. -/
theorem getElem_factorAt_eq {α : Type*} (x : List α) (j m r idx : ℕ)
    (hr : r < m) (hjm : j + m ≤ x.length) (hidx : j + r = idx)
    (hfac : r < (factorAt x j m).length) : (factorAt x j m)[r]'hfac = x[idx]'(by omega) := by
  subst hidx; exact getElem_factorAt x j m r hr hjm

/-- Prefix of `factorAt x j m` of length `t ≤ m`. -/
theorem take_factorAt {α : Type*} (x : List α) (j m t : ℕ) (ht : t ≤ m) :
    (factorAt x j m).take t = factorAt x j t := by
  rw [factorAt_def, factorAt_def, List.take_take, Nat.min_eq_left ht]

/-- Helper for indexing at position `i` of `w.take i ++ [a] ++ rest`. -/
theorem getElem_take_append_singleton_append {α : Type*} (w rest : List α) {i : ℕ}
    (hi : i ≤ w.length) (a : α) : (w.take i ++ [a] ++ rest)[i]'(by simp [hi]) = a := by
  simp [hi]

/-- Helper for dropping `i + 1` elements from `(w.take i ++ [a]) ++ rest`. -/
theorem drop_take_append_singleton {α : Type*} (w rest : List α) {i : ℕ}
    (hi : i ≤ w.length) (a : α) : ((w.take i ++ [a]) ++ rest).drop (i + 1) = rest := by
  have h : (w.take i ++ [a]).length = i + 1 := by simp [hi]
  rw [List.drop_append_of_le_length (le_of_eq h.symm),
    List.drop_eq_nil_iff.mpr (le_of_eq h), List.nil_append]

/-- Helper for indexing at position `i` of `w.take i ++ a :: rest`. -/
theorem getElem_take_append_cons {α : Type*} (w rest : List α) {i : ℕ}
    (hi : i ≤ w.length) (a : α) : (w.take i ++ a :: rest)[i]'(by simp [hi]) = a := by
  simp [hi]

/-- Helper for taking `i` elements of `w.take i ++ a :: rest`. -/
theorem take_take_append_cons {α : Type*} (w rest : List α) {i : ℕ}
    (hi : i ≤ w.length) (a : α) : (w.take i ++ a :: rest).take i = w.take i := by
  simp [hi]

/-- Helper extracting index `i` from `l = w.take i ++ [a] ++ rest`. -/
theorem getElem_eq_of_eq_take_append {α : Type*} (l w rest : List α) {i : ℕ}
    (hi_l : i < l.length) (hi_w : i ≤ w.length) (a : α) (h : l = w.take i ++ [a] ++ rest) :
    l[i]'hi_l = a := by
  subst h; simp [hi_w]

/-- Helper extracting prefix `i` from `l = w.take i ++ [a] ++ rest`. -/
theorem take_eq_of_eq_take_append {α : Type*} (l w rest : List α) {i : ℕ}
    (hi_w : i ≤ w.length) (a : α) (h : l = w.take i ++ [a] ++ rest) : l.take i = w.take i := by
  rw [h]; simp [hi_w]

/-- Transporting `<` across equal indices `i = j`. -/
theorem add_lt_add_of_idx_eq {α : Type*} [Add α] [LT α] (w g : List α) (a : α)
    {i j : ℕ} (hij : i = j) (hiw : i < w.length) (hig : i < g.length) :
    (w[i]'hiw + g[i]'hig < a + g[i]'hig) ↔
      (w[j]'(hij ▸ hiw) + g[j]'(hij ▸ hig) < a + g[j]'(hij ▸ hig)) := by
  subst hij; rfl

/-- Appending `[w[k]]` to `w.take k` gives `w.take (k + 1)`. -/
theorem take_add_singleton_getElem {α : Type*} (w : List α) {k : ℕ} (hk : k < w.length)
    (a : α) (ha : a = w[k]'hk) : w.take k ++ [a] = w.take (k + 1) := by
  subst ha; exact (List.take_succ_eq_append_getElem hk).symm

/-- Length of `w.take i ++ [a] ++ rest` when `w.length = m` and `i ≤ m`. -/
theorem length_take_append_singleton_append {α : Type*} (w rest : List α)
    {i m : ℕ} (hw : w.length = m) (him : i ≤ m) (a : α) :
    (w.take i ++ [a] ++ rest).length = i + 1 + rest.length := by
  simp [hw, him]; omega

end LexAndLcp

end Papers.arxiv_2602_03337
