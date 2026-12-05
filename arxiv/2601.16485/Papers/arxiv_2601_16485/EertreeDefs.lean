module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Mitsuru Funakoshi, Takuya
   Mieno, Masakazu Ishihata, Yuto Nakashima, Shunsuke Inenaga, Hideo Bannai, Masayuki Takeda,
   "Online Computation of Palindromes and Suffix Trees on Tries", arXiv:2601.16485,
   https://arxiv.org/abs/2601.16485. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16485.Palindromes
public import Papers.arxiv_2601_16485.TriePalindromes

/-!
# EERTREE Structure, Links, and Leaf-Deletion Criterion (Section 4.1)

This module formalizes the canonical EERTREE of a forward trie (`Section 4.1.1`,
`main.tex:763-804`) and its leaf-deletion characterization (`ssse:leaf_deletion`,
`main.tex:1089-1114`):

- **Canonical EERTREE nodes and links**: `EertreeNode α := Option (List α)` (`none = ⊥` of
  length `-1`, `some [] = ε` of length `0`, `some p` for non-empty palindromes `p`),
  `EertreeNode.wrap`, `Trie.eertreeNodes`, `Trie.card_eertreeNodes_le`, `eertreeSlink`,
  `slinkPrecChar`, `eertreeDlink` (`main.tex:788-790, 957-960`), and `eertreeDlinkParent`
  (`main.tex:888, 917, 998-1000`, reconciled by `eertreeDlink_eq_slink_dlinkParent`).
- **Exact `LPS` extension formula** (`lps_append_eq_wrap`, `main.tex:886-888`, supported by suffix
  helpers `eq_of_suffix_length_eq` and `suffix_of_suffix_le`).
- **Leaf-deletion criterion** (`Trie.ShouldDeletePal`, `Trie.distinctPalindromes_deleteLeaf_iff`,
  and `Trie.eertreeSlink_ne_of_shouldDelete`, `main.tex:1089-1114`).
-/

public section

namespace Papers.arxiv_2601_16485

section EertreeBasics

variable {α : Type*}

/-- Canonical node of `EERTREE(T)` (`main.tex:767-776`): `none` is the imaginary root `⊥`
(representing length `-1`), `some []` is the empty-string root `ε` (length `0`), and `some p`
represents a non-empty palindrome `p`. -/
abbrev EertreeNode (α : Type*) : Type _ := Option (List α)

/-- Valid EERTREE node predicate (`⊥` or a palindrome). -/
@[expose] def EertreeNode.IsValid : EertreeNode α → Prop
  | none => True
  | some p => p.Palindrome

/-- Transition edge label operation `c · x · c`, with `c · ⊥ · c = [c]` (`main.tex:772`). -/
@[expose] def EertreeNode.wrap (c : α) : EertreeNode α → List α
  | none => [c]
  | some p => c :: (p ++ [c])

/-- Wrapping `⊥` (`none`) with `c` gives `[c]`. -/
@[simp] theorem EertreeNode.wrap_none (c : α) : EertreeNode.wrap c none = [c] := rfl

/-- Wrapping `some p` with `c` gives `c :: (p ++ [c])`. -/
@[simp] theorem EertreeNode.wrap_some (c : α) (p : List α) :
    EertreeNode.wrap c (some p) = c :: (p ++ [c]) := rfl

/-- Wrapping any valid EERTREE node with `c` produces a non-empty palindrome. -/
theorem EertreeNode.palindrome_wrap {x : EertreeNode α} (hx : x.IsValid) (c : α) :
    (x.wrap c).Palindrome := by
  cases x with
  | none => exact List.Palindrome.singleton c
  | some p => exact List.Palindrome.cons_concat c hx

/-- Length of `x.wrap c`. -/
theorem EertreeNode.length_wrap (c : α) : ∀ x : EertreeNode α,
    (x.wrap c).length = match x with | none => 1 | some p => p.length + 2
  | none => rfl
  | some p => by simp [EertreeNode.wrap]

/-- Node set of `EERTREE(T)` (`main.tex:767-777`): `{⊥} ∪ {some p | p ∈ T.distinctPalindromes}`. -/
@[expose] def Trie.eertreeNodes [DecidableEq α] (T : Trie α) : Finset (EertreeNode α) :=
  insert none (T.distinctPalindromes.image some)

/-- Insert-image formula for `Trie.eertreeNodes`. -/
theorem Trie.eertreeNodes_eq_insert_image [DecidableEq α] (T : Trie α) :
    T.eertreeNodes = insert none (T.distinctPalindromes.image some) := rfl

/-- `none` (`⊥`) belongs to `T.eertreeNodes`. -/
@[simp] theorem Trie.none_mem_eertreeNodes [DecidableEq α] (T : Trie α) :
    (none : EertreeNode α) ∈ T.eertreeNodes :=
  Finset.mem_insert_self _ _

/-- `some p ∈ T.eertreeNodes` iff `p ∈ T.distinctPalindromes`. -/
@[simp] theorem Trie.some_mem_eertreeNodes_iff [DecidableEq α] {T : Trie α} {p : List α} :
    some p ∈ T.eertreeNodes ↔ p ∈ T.distinctPalindromes := by
  simp [Trie.eertreeNodes]

/-- Membership characterization for `Trie.eertreeNodes`. -/
theorem Trie.mem_eertreeNodes_iff [DecidableEq α] {T : Trie α} {x : EertreeNode α} :
    x ∈ T.eertreeNodes ↔ x = none ∨ ∃ p ∈ T.distinctPalindromes, x = some p := by
  simp only [Trie.eertreeNodes, Finset.mem_insert, Finset.mem_image, eq_comm (a := x)]

/-- Linear size of `EERTREE(T)` (`|V| ≤ N + 2`, `main.tex:777`, from Lemma 4). -/
theorem Trie.card_eertreeNodes_le [DecidableEq α] (T : Trie α) :
    T.eertreeNodes.card ≤ T.numEdges + 2 := by
  unfold Trie.eertreeNodes
  have h1 : (insert (none : EertreeNode α) (T.distinctPalindromes.image some)).card ≤
      (T.distinctPalindromes.image some).card + 1 := Finset.card_insert_le _ _
  have h2 : (T.distinctPalindromes.image some).card ≤ T.distinctPalindromes.card :=
    Finset.card_image_le
  have h3 := T.card_distinctPalindromes_le
  omega

/-- A list equal to its reverse is a palindrome. -/
theorem palindrome_of_rev {l : List α} (h : l.reverse = l) : l.Palindrome := by
  rw [List.Palindrome.iff_getElem?]
  intro i hi
  have h1 : l.reverse[i]? = l[l.length - 1 - i]? := List.getElem?_reverse hi
  rwa [h] at h1

/-- Suffix equality from equal lengths. -/
theorem eq_of_suffix_length_eq {u p q : List α} (hp : p <:+ u) (hq : q <:+ u)
    (hlen : p.length = q.length) : p = q := by
  rw [List.suffix_iff_eq_drop.mp hp, List.suffix_iff_eq_drop.mp hq, hlen]

/-- If `p` and `q` are both suffixes of `u` with `p.length ≤ q.length`, then `p <:+ q`. -/
theorem suffix_of_suffix_le {u p q : List α} (hp : p <:+ u) (hq : q <:+ u)
    (hle : p.length ≤ q.length) : p <:+ q := by
  have hqlen : q.length ≤ u.length := hq.length_le
  rw [List.suffix_iff_eq_drop.mp hp, List.suffix_iff_eq_drop.mp hq,
    show u.length - p.length = (u.length - q.length) + (q.length - p.length) by omega,
    ← List.drop_drop]
  exact List.drop_suffix _ _

/-- Stripping the first and last characters of a palindrome of length `≥ 2` yields a palindrome
`q` with `c :: (q ++ [c]) = p`. -/
theorem palindrome_peel {p : List α} (hp : p.Palindrome) (hlen : 2 ≤ p.length) :
    ∃ c q, q.Palindrome ∧ p = c :: (q ++ [c]) := by
  cases p with
  | nil => simp at hlen
  | cons a rest =>
    cases hrev : rest.reverse with
    | nil =>
      have : rest = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; simp at hlen
    | cons b midrev =>
      have hrest : rest = midrev.reverse ++ [b] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hab : a = b := by
        have hpeq := hp.reverse_eq
        rw [hrest] at hpeq
        simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
          List.singleton_append] at hpeq
        exact (List.cons.inj hpeq).1.symm
      subst hab
      have hmid_pal : midrev.reverse.Palindrome := by
        apply palindrome_of_rev
        have hpeq := hp.reverse_eq
        rw [hrest] at hpeq
        simp only [List.reverse_cons, List.reverse_append, List.reverse_nil, List.nil_append,
          List.singleton_append] at hpeq
        have h1 := (List.cons.inj hpeq).2
        have h2 := List.append_inj_left' h1 rfl
        simpa using h2
      exact ⟨a, midrev.reverse, hmid_pal, by rw [hrest]⟩

/-- If `q` is a proper suffix of `p` (`q.length < p.length`), then `q` is a suffix of `p.tail`. -/
theorem suffix_tail_of_suffix_lt {p q : List α} (hsuf : q <:+ p)
    (hlt : q.length < p.length) : q <:+ p.tail := by
  obtain ⟨pre, hpre⟩ := hsuf
  cases pre with
  | nil =>
    rw [List.nil_append] at hpre
    subst hpre
    omega
  | cons x xs =>
    rw [← hpre]
    exact ⟨xs, rfl⟩

/-- Combined specification of `lps u`: palindrome, suffix of `u`, and maximum length among all
palindromic suffixes of `u`. -/
theorem lps_spec [DecidableEq α] (u : List α) :
    (lps u).Palindrome ∧ (lps u) <:+ u ∧
      ∀ q, q.Palindrome → q <:+ u → q.length ≤ (lps u).length :=
  ⟨palindrome_lps u, lps_isSuffix u, fun _ hpal hsuf ↦ length_le_lps_of_isSuffix hsuf hpal⟩

/-- **Suffix link** `slink(x)` (`main.tex:784, 791`): maps `⊥ ↦ ⊥`, `ε ↦ ⊥`, and any non-empty
palindrome `p` to its longest proper palindromic suffix `some (lps p.tail)`. -/
@[expose] def eertreeSlink [DecidableEq α] : EertreeNode α → EertreeNode α
  | none => none
  | some [] => none
  | some (_ :: rest) => some (lps rest)

/-- Suffix link of `⊥` (`none`) is `none`. -/
@[simp] theorem eertreeSlink_none [DecidableEq α] :
    eertreeSlink (none : EertreeNode α) = none := rfl

/-- Suffix link of `ε` (`some []`) is `none`. -/
@[simp] theorem eertreeSlink_some_nil [DecidableEq α] :
    eertreeSlink (some ([] : List α)) = none := rfl

/-- Suffix link of a non-empty palindrome `some (a :: rest)` is `some (lps rest)`. -/
@[simp] theorem eertreeSlink_some_cons [DecidableEq α] (a : α) (rest : List α) :
    eertreeSlink (some (a :: rest)) = some (lps rest) := rfl

/-- `eertreeSlink` maps non-empty palindromes to their longest proper palindromic suffix. -/
theorem eertreeSlink_spec [DecidableEq α] {p : List α} (hne : p ≠ []) :
    ∃ q, eertreeSlink (some p) = some q ∧ q.Palindrome ∧ q <:+ p ∧ q.length < p.length ∧
      ∀ r, r.Palindrome → r <:+ p → r.length < p.length → r.length ≤ q.length := by
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    refine ⟨lps rest, rfl, palindrome_lps rest, (lps_isSuffix rest).trans (List.suffix_cons a rest),
      ?_, fun r hr hsuf hlt ↦ length_le_lps_of_isSuffix (suffix_tail_of_suffix_lt hsuf hlt) hr⟩
    have := (lps_isSuffix rest).length_le
    simp only [List.length_cons]
    omega

/-- `eertreeSlink` preserves `EertreeNode.IsValid`. -/
theorem eertreeSlink_valid [DecidableEq α] {x : EertreeNode α} (_hx : x.IsValid) :
    (eertreeSlink x).IsValid := by
  cases x with
  | none => trivial
  | some p =>
    cases p with
    | nil => trivial
    | cons _ rest => exact palindrome_lps rest

/-- `eertreeSlink` stays inside `T.eertreeNodes`. -/
theorem eertreeSlink_mem_eertreeNodes [DecidableEq α] {T : Trie α} {x : EertreeNode α}
    (hx : x ∈ T.eertreeNodes) : eertreeSlink x ∈ T.eertreeNodes := by
  simp only [Trie.eertreeNodes, Finset.mem_insert, Finset.mem_image] at hx ⊢
  rcases hx with rfl | ⟨p, hp, rfl⟩
  · exact Or.inl rfl
  · cases p with
    | nil => exact Or.inl rfl
    | cons a rest =>
      right
      refine ⟨lps rest, ?_, rfl⟩
      rw [Trie.mem_distinctPalindromes_iff_suffix] at hp ⊢
      obtain ⟨_, v, hv, hsuf⟩ := hp
      exact ⟨palindrome_lps rest, v, hv,
        ((lps_isSuffix rest).trans (List.suffix_cons a rest)).trans hsuf⟩

/-- The character immediately preceding `slink(x)` inside `x` (`none` for `⊥` and `ε`). -/
@[expose] def slinkPrecChar [DecidableEq α] : EertreeNode α → Option α
  | none => none
  | some [] => none
  | some (a :: rest) => precChar (a :: rest) (a :: rest).length (lps rest).length

/-- `slinkPrecChar` at `⊥` (`none`) is `none`. -/
@[simp] theorem slinkPrecChar_none [DecidableEq α] :
    slinkPrecChar (none : EertreeNode α) = none := rfl

/-- `slinkPrecChar` at `ε` (`some []`) is `none`. -/
@[simp] theorem slinkPrecChar_some_nil [DecidableEq α] :
    slinkPrecChar (some ([] : List α)) = none := rfl

/-- `slinkPrecChar` on a non-empty palindrome `some (a :: rest)`. -/
@[simp] theorem slinkPrecChar_some_cons [DecidableEq α] (a : α) (rest : List α) :
    slinkPrecChar (some (a :: rest)) =
      precChar (a :: rest) (a :: rest).length (lps rest).length := rfl

/-- For any non-empty palindrome `p`, `slinkPrecChar (some p)` is `some b` for some `b : α`. -/
theorem slinkPrecChar_isSome [DecidableEq α] {p : List α} (hne : p ≠ []) :
    ∃ b, slinkPrecChar (some p) = some b := by
  cases p with
  | nil => exact absurd rfl hne
  | cons a rest =>
    have hlt : (lps rest).length < (a :: rest).length := by
      have := (lps_isSuffix rest).length_le
      simp only [List.length_cons]
      omega
    rw [slinkPrecChar_some_cons, precChar_of_lt hlt]
    have hidx : (a :: rest).length - (lps rest).length - 1 < (a :: rest).length := by omega
    exact ⟨(a :: rest)[(a :: rest).length - (lps rest).length - 1]'hidx,
      List.getElem?_eq_getElem hidx⟩

/-- If `q` is a proper suffix of `p` (`l < p.length`) and `p` is a suffix of `w`, then the
character preceding the length-`l` suffix of `p` agrees in `w` and `p`. -/
theorem precChar_of_suffix {w p : List α} (hsuf : p <:+ w) {l : ℕ} (hlt : l < p.length) :
    precChar w w.length l = precChar p p.length l := by
  have hle : p.length ≤ w.length := hsuf.length_le
  have hlt_w : l < w.length := lt_of_lt_of_le hlt hle
  rw [precChar_of_lt hlt_w, precChar_of_lt hlt]
  obtain ⟨pre, hpre⟩ := hsuf
  have hplen : pre.length = w.length - p.length := by
    have := congrArg List.length hpre
    rw [List.length_append] at this
    omega
  have hidx : w.length - l - 1 = pre.length + (p.length - l - 1) := by omega
  rw [hidx]
  conv_lhs => rw [← hpre]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

/-- `c :: q` is a suffix of `w` iff `q` is a suffix of `w` and `precChar w w.length q.length =
some c`. -/
theorem cons_suffix_iff_precChar {w q : List α} {c : α} (hsuf : q <:+ w) :
    (c :: q) <:+ w ↔ precChar w w.length q.length = some c := by
  obtain ⟨pre, hpre⟩ := hsuf
  have hlen : pre.length + q.length = w.length := by
    have := congrArg List.length hpre
    rw [List.length_append] at this
    exact this
  constructor
  · rintro ⟨pre', hpre'⟩
    have hlt : q.length < w.length := by
      have := congrArg List.length hpre'
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [precChar_of_lt hlt]
    have h1 : pre' ++ [c] = pre := by
      have h2 : (pre' ++ [c]) ++ q = pre ++ q := by
        rw [List.append_assoc, List.singleton_append, hpre', hpre]
      exact List.append_inj_left' h2 rfl
    have hidx : w.length - q.length - 1 = pre'.length := by
      have := congrArg List.length h1
      simp only [List.length_append, List.length_singleton] at this
      omega
    rw [hidx]
    conv_lhs => rw [← hpre']
    rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  · intro hpc
    by_cases hlt : q.length < w.length
    · rw [precChar_of_lt hlt] at hpc
      have hpre_ne : pre ≠ [] := fun h ↦ by subst h; simp at hlen; omega
      have hidx : w.length - q.length - 1 = pre.length - 1 := by omega
      rw [hidx] at hpc
      conv_lhs at hpc => rw [← hpre]
      rw [List.getElem?_append_left (by
        have := List.length_pos_of_ne_nil hpre_ne; omega)] at hpc
      have hlast : pre.getLast hpre_ne = c := by
        rw [List.getLast_eq_getElem]
        have hpos := List.length_pos_of_ne_nil hpre_ne
        rw [List.getElem?_eq_getElem (by omega)] at hpc
        exact Option.some.inj hpc
      refine ⟨pre.dropLast, ?_⟩
      have hdl := List.dropLast_append_getLast hpre_ne
      rw [hlast] at hdl
      calc pre.dropLast ++ c :: q = (pre.dropLast ++ [c]) ++ q := by simp [List.append_assoc]
        _ = pre ++ q := by rw [hdl]
        _ = w := hpre
    · rw [precChar_of_le (Nat.not_lt.mp hlt)] at hpc
      cases hpc

/-- Wrapping `x` with `c` yields a suffix of `u ++ [c]` iff `x = ⊥` or `x = some q` with `q <:+ u`
and `precChar u u.length q.length = some c`. -/
theorem wrap_suffix_append_iff {u : List α} {x : EertreeNode α} {c : α} :
    x.wrap c <:+ u ++ [c] ↔
      match x with
      | none => True
      | some q => q <:+ u ∧ precChar u u.length q.length = some c := by
  cases x with
  | none => simp [EertreeNode.wrap]
  | some q =>
    simp only [EertreeNode.wrap]
    constructor
    · intro hsuf
      obtain ⟨pre, hpre⟩ := hsuf
      have h1 : (pre ++ c :: q) ++ [c] = u ++ [c] := by
        simpa [List.append_assoc] using hpre
      have hu : pre ++ c :: q = u := List.append_inj_left' h1 rfl
      have hcq : (c :: q) <:+ u := ⟨pre, hu⟩
      have hqsuf : q <:+ u := (List.suffix_cons c q).trans hcq
      exact ⟨hqsuf, (cons_suffix_iff_precChar hqsuf).mp hcq⟩
    · rintro ⟨hqsuf, hpc⟩
      obtain ⟨pre, hpre⟩ := (cons_suffix_iff_precChar hqsuf).mpr hpc
      refine ⟨pre, ?_⟩
      have h1 : pre ++ (c :: (q ++ [c])) = (pre ++ c :: q) ++ [c] := by simp [List.append_assoc]
      rw [h1, hpre]

/-- **Direct link** `dlink(x, c)` (`main.tex:788-792, 957-960`): the longest proper palindromic
suffix of `x` preceded by `c` in `x` (or `⊥` if none exists). -/
@[expose] def eertreeDlink [DecidableEq α] : EertreeNode α → α → EertreeNode α
  | none, _ => none
  | some [], _ => none
  | some (a :: rest), c =>
    if slinkPrecChar (some (a :: rest)) = some c then eertreeSlink (some (a :: rest))
    else eertreeDlink (some (lps rest)) c
termination_by x _ => match x with | none => 0 | some p => p.length
decreasing_by
  have := (lps_isSuffix rest).length_le
  simp only [List.length_cons]
  omega

/-- Direct link of `⊥` (`none`) is `none`. -/
@[simp] theorem eertreeDlink_none [DecidableEq α] (c : α) :
    eertreeDlink (none : EertreeNode α) c = none := by
  simp [eertreeDlink.eq_def]

/-- Direct link of `ε` (`some []`) is `none`. -/
@[simp] theorem eertreeDlink_some_nil [DecidableEq α] (c : α) :
    eertreeDlink (some ([] : List α)) c = none := by
  simp [eertreeDlink.eq_def]

/-- **Direct-link recurrence** (`main.tex:957-960`):
`dlink(x, c) = if slinkPrecChar x = some c then slink(x) else dlink(slink(x), c)`. -/
theorem eertreeDlink_eq [DecidableEq α] (x : EertreeNode α) (c : α) :
    eertreeDlink x c =
      if slinkPrecChar x = some c then eertreeSlink x
      else eertreeDlink (eertreeSlink x) c := by
  cases x with
  | none =>
    simp only [eertreeDlink.eq_def, slinkPrecChar, eertreeSlink]
    simp
  | some p =>
    cases p with
    | nil =>
      simp only [eertreeDlink.eq_def, slinkPrecChar, eertreeSlink]
      simp
    | cons a rest =>
      rw [eertreeDlink.eq_def]
      rfl

/-- Exact semantic characterization of `eertreeDlink (some p) c`. -/
theorem eertreeDlink_spec [DecidableEq α] :
    ∀ n (p : List α), p.length = n → p.Palindrome → ∀ c : α,
      match eertreeDlink (some p) c with
      | none => ∀ q, q.Palindrome → q <:+ p → q.length < p.length →
          precChar p p.length q.length ≠ some c
      | some q => q.Palindrome ∧ q <:+ p ∧ q.length < p.length ∧
          precChar p p.length q.length = some c ∧
          ∀ r, r.Palindrome → r <:+ p → r.length < p.length →
            precChar p p.length r.length = some c → r.length ≤ q.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro p hlen hp c
    cases p with
    | nil =>
      simp only [eertreeDlink.eq_def]
      intro q _ _ hlt
      simp at hlt
    | cons a rest =>
      rw [eertreeDlink_eq]
      obtain ⟨s, hs_eq, hspal, hssuf, hslt, hsmax⟩ := eertreeSlink_spec (List.cons_ne_nil a rest)
      have hpc_s : slinkPrecChar (some (a :: rest)) =
          precChar (a :: rest) (a :: rest).length s.length := by
        simp only [eertreeSlink, Option.some.injEq] at hs_eq
        rw [← hs_eq]
        rfl
      by_cases hmatch : slinkPrecChar (some (a :: rest)) = some c
      · rw [ite_eq_left hmatch, hs_eq]
        dsimp only
        rw [hpc_s] at hmatch
        exact ⟨hspal, hssuf, hslt, hmatch, fun r hr hru hrlt _ ↦ hsmax r hr hru hrlt⟩
      · rw [ite_eq_right hmatch, hs_eq]
        rw [hpc_s] at hmatch
        have hih := ih s.length (by omega) s rfl hspal c
        have hprop : ∀ r, r.Palindrome → r <:+ (a :: rest) → r.length < (a :: rest).length →
            precChar (a :: rest) (a :: rest).length r.length = some c →
            r <:+ s ∧ r.length < s.length ∧ precChar s s.length r.length = some c := by
          intro r hr hru hrlt hrc
          have hrle : r.length ≤ s.length := hsmax r hr hru hrlt
          have hrne : r.length ≠ s.length := by
            intro heq
            rw [heq] at hrc
            exact hmatch hrc
          have hrlt_s : r.length < s.length := by omega
          have hrsuf_s : r <:+ s := suffix_of_suffix_le hru hssuf hrle
          have hrc_s : precChar s s.length r.length = some c := by
            rw [← precChar_of_suffix hssuf hrlt_s]
            exact hrc
          exact ⟨hrsuf_s, hrlt_s, hrc_s⟩
        cases hd : eertreeDlink (some s) c with
        | none =>
          rw [hd] at hih
          dsimp only
          intro r hr hru hrlt hrc
          obtain ⟨hrs, hrlts, hrcs⟩ := hprop r hr hru hrlt hrc
          exact hih r hr hrs hrlts hrcs
        | some q =>
          rw [hd] at hih
          dsimp only
          obtain ⟨hqpal, hqs, hqlts, hqcs, hqmax⟩ := hih
          refine ⟨hqpal, hqs.trans hssuf, lt_trans hqlts hslt,
            (precChar_of_suffix hssuf hqlts).trans hqcs, fun r hr hru hrlt hrc ↦ ?_⟩
          obtain ⟨hrs, hrlts, hrcs⟩ := hprop r hr hru hrlt hrc
          exact hqmax r hr hrs hrlts hrcs

/-- **Alternative NCA Direct-Link Convention** (`main.tex:888, 917, 998-1000`): nearest ancestor
`y` of `x` in the suffix-link tree (including `x`) whose `slink(y)` is preceded by `c`. -/
@[expose] def eertreeDlinkParent [DecidableEq α] : EertreeNode α → α → EertreeNode α
  | none, _ => none
  | some [], _ => none
  | some (a :: rest), c =>
    if slinkPrecChar (some (a :: rest)) = some c then some (a :: rest)
    else eertreeDlinkParent (some (lps rest)) c
termination_by x _ => match x with | none => 0 | some p => p.length
decreasing_by
  have := (lps_isSuffix rest).length_le
  simp only [List.length_cons]
  omega

/-- `eertreeDlinkParent` at `⊥` (`none`) is `none`. -/
@[simp] theorem eertreeDlinkParent_none [DecidableEq α] (c : α) :
    eertreeDlinkParent (none : EertreeNode α) c = none := by
  simp [eertreeDlinkParent.eq_def]

/-- `eertreeDlinkParent` at `ε` (`some []`) is `none`. -/
@[simp] theorem eertreeDlinkParent_some_nil [DecidableEq α] (c : α) :
    eertreeDlinkParent (some ([] : List α)) c = none := by
  simp [eertreeDlinkParent.eq_def]

/-- Step equation of `eertreeDlinkParent` on a non-empty palindrome. -/
theorem eertreeDlinkParent_some_cons [DecidableEq α] (a : α) (rest : List α) (c : α) :
    eertreeDlinkParent (some (a :: rest)) c =
      if slinkPrecChar (some (a :: rest)) = some c then some (a :: rest)
      else eertreeDlinkParent (some (lps rest)) c := by
  rw [eertreeDlinkParent.eq_def]

/-- Exact reconciliation of the two direct-link conventions in the paper
(`main.tex:788-790, 957-960` vs `main.tex:888, 917, 998-1000`):
`eertreeDlink x c = eertreeSlink (eertreeDlinkParent x c)`. -/
theorem eertreeDlink_eq_slink_dlinkParent [DecidableEq α] (x : EertreeNode α) (c : α) :
    eertreeDlink x c = eertreeSlink (eertreeDlinkParent x c) := by
  cases x with
  | none =>
    simp only [eertreeDlink.eq_def, eertreeDlinkParent.eq_def, eertreeSlink]
  | some p =>
    generalize hn : p.length = n
    induction n using Nat.strong_induction_on generalizing p with
    | ind n ih =>
      cases p with
      | nil =>
        simp only [eertreeDlink.eq_def, eertreeDlinkParent.eq_def, eertreeSlink]
      | cons a rest =>
        rw [eertreeDlink_eq, eertreeDlinkParent.eq_def]
        dsimp only
        split_ifs
        · rfl
        · have hlt : (lps rest).length < n := by
            have := (lps_isSuffix rest).length_le
            simp only [List.length_cons] at hn
            omega
          exact ih (lps rest).length hlt (lps rest) rfl

/-- **Exact `LPS` Extension Formula (`main.tex:886-888`)**:
when appending `c` to string `u` with `p = lps u`:
- if `precChar u u.length p.length = some c`, then `lps (u ++ [c]) = EertreeNode.wrap c (some p)`;
- otherwise `lps (u ++ [c]) = EertreeNode.wrap c (eertreeDlink (some p) c)`. -/
theorem lps_append_eq_wrap [DecidableEq α] (u : List α) (c : α) :
    lps (u ++ [c]) =
      if precChar u u.length (lps u).length = some c then
        EertreeNode.wrap c (some (lps u))
      else
        EertreeNode.wrap c (eertreeDlink (some (lps u)) c) := by
  set p := lps u
  have ⟨hppal, hpsuf, hpmax⟩ := lps_spec u
  have ⟨hlpal, hlsuf, hlmax⟩ := lps_spec (u ++ [c])
  have hlen_lps_ge : 1 ≤ (lps (u ++ [c])).length := by
    have h1 := hlmax [c] (List.Palindrome.singleton c) (List.suffix_append u [c])
    simpa using h1
  have hpeel_core : ∀ q, q.Palindrome → q <:+ u ++ [c] → 2 ≤ q.length →
      ∃ r, q = EertreeNode.wrap c (some r) ∧ r.Palindrome ∧ r <:+ p ∧
        precChar u u.length r.length = some c := by
    intro q hqpal hqsuf hq2
    obtain ⟨b, r, hrpal, rfl⟩ := palindrome_peel hqpal hq2
    have hbc : b = c := by
      obtain ⟨pre, hpre⟩ := hqsuf
      have h1 : (pre ++ b :: r) ++ [b] = u ++ [c] := by simpa [List.append_assoc] using hpre
      exact List.singleton_injective (List.append_inj_right' h1 rfl)
    subst hbc
    have hw := (wrap_suffix_append_iff (x := some r)).mp hqsuf
    have hrle : r.length ≤ p.length := hpmax r hrpal hw.1
    exact ⟨r, rfl, hrpal, suffix_of_suffix_le hw.1 hpsuf hrle, hw.2⟩
  by_cases hpc : precChar u u.length p.length = some c
  · rw [ite_eq_left hpc]
    have hcand_pal : (EertreeNode.wrap c (some p)).Palindrome :=
      EertreeNode.palindrome_wrap (x := some p) hppal c
    have hcand_suf : EertreeNode.wrap c (some p) <:+ u ++ [c] :=
      (wrap_suffix_append_iff (x := some p)).mpr ⟨hpsuf, hpc⟩
    have hge : (EertreeNode.wrap c (some p)).length ≤ (lps (u ++ [c])).length :=
      hlmax _ hcand_pal hcand_suf
    have hle : (lps (u ++ [c])).length ≤ (EertreeNode.wrap c (some p)).length := by
      by_cases h2 : 2 ≤ (lps (u ++ [c])).length
      · obtain ⟨r, hrw, _, hrsuf, _⟩ := hpeel_core _ hlpal hlsuf h2
        rw [hrw]
        simp only [EertreeNode.length_wrap]
        have := hrsuf.length_le
        omega
      · simp only [EertreeNode.length_wrap]
        omega
    exact eq_of_suffix_length_eq hlsuf hcand_suf (le_antisymm hle hge)
  · rw [ite_eq_right hpc]
    have hdspec := eertreeDlink_spec p.length p rfl hppal c
    cases hd : eertreeDlink (some p) c with
    | none =>
      rw [hd] at hdspec
      have hle : (lps (u ++ [c])).length ≤ 1 := by
        by_contra hgt
        obtain ⟨r, _, hrpal, hrsuf, hrc⟩ := hpeel_core _ hlpal hlsuf (by omega)
        have hlt_p : r.length < p.length := by
          rcases eq_or_lt_of_le hrsuf.length_le with heq | hlt
          · rw [heq] at hrc
            exact absurd hrc hpc
          · exact hlt
        have hrc_p : precChar p p.length r.length = some c := by
          rw [← precChar_of_suffix hpsuf hlt_p]
          exact hrc
        exact hdspec r hrpal hrsuf hlt_p hrc_p
      exact eq_of_suffix_length_eq hlsuf (List.suffix_append u [c])
        (by simp only [EertreeNode.wrap, List.length_singleton]; omega)
    | some q =>
      rw [hd] at hdspec
      obtain ⟨hqpal, hqsuf, hqlt, hqpc, hqmax⟩ := hdspec
      have hcand_pal : (EertreeNode.wrap c (some q)).Palindrome :=
        EertreeNode.palindrome_wrap (x := some q) hqpal c
      have hcand_suf : EertreeNode.wrap c (some q) <:+ u ++ [c] :=
        (wrap_suffix_append_iff (x := some q)).mpr
          ⟨hqsuf.trans hpsuf, (precChar_of_suffix hpsuf hqlt).trans hqpc⟩
      have hge : (EertreeNode.wrap c (some q)).length ≤ (lps (u ++ [c])).length :=
        hlmax _ hcand_pal hcand_suf
      have hle : (lps (u ++ [c])).length ≤ (EertreeNode.wrap c (some q)).length := by
        by_cases h2 : 2 ≤ (lps (u ++ [c])).length
        · obtain ⟨r, hrw, hrpal, hrsuf, hrc⟩ := hpeel_core _ hlpal hlsuf h2
          have hlt_p : r.length < p.length := by
            rcases eq_or_lt_of_le hrsuf.length_le with heq | hlt
            · rw [heq] at hrc
              exact absurd hrc hpc
            · exact hlt
          have hrc_p : precChar p p.length r.length = some c := by
            rw [← precChar_of_suffix hpsuf hlt_p]
            exact hrc
          have := hqmax r hrpal hrsuf hlt_p hrc_p
          rw [hrw]
          simp only [EertreeNode.length_wrap]
          omega
        · simp only [EertreeNode.length_wrap]
          omega
      exact eq_of_suffix_length_eq hlsuf hcand_suf (le_antisymm hle hge)

end EertreeBasics

section LeafDeletionCriterion

variable {α : Type*} [DecidableEq α]

/-- Predicate characterizing when `p = lps v` should be deleted from `EERTREE(T)` upon deleting
leaf `v` (`ssse:leaf_deletion`, `main.tex:1089-1104`):
(1) `p` is a leaf of the EERTREE transition tree (no `c` with `c :: (p ++ [c]) ∈
T.distinctPalindromes`), and (2) `v` is the unique node in `T.nodes` with `lps u = p`. -/
@[expose] def Trie.ShouldDeletePal (T : Trie α) (v : List α) : Prop :=
  let p := lps v
  (∀ c : α, EertreeNode.wrap c (some p) ∉ T.distinctPalindromes) ∧
  (∀ u ∈ T.nodes, lps u = p → u = v)

/-- **Correctness of the Leaf-Deletion Criterion (`ssse:leaf_deletion`, `main.tex:1089-1104`)**:
when deleting a non-root leaf `v` from `T`, `lps v` disappears from `distinctPalindromes` iff
`T.ShouldDeletePal v`, and all other palindromes are unaffected. -/
theorem Trie.distinctPalindromes_deleteLeaf_iff {T : Trie α} {v : List α} (hleaf : T.IsLeaf v) :
    (lps v ∉ (T.deleteLeaf v hleaf).distinctPalindromes ↔ T.ShouldDeletePal v) ∧
    ∀ p, p ≠ lps v →
      (p ∈ (T.deleteLeaf v hleaf).distinctPalindromes ↔ p ∈ T.distinctPalindromes) := by
  have hv_ne : v ≠ [] := hleaf.2.1
  have hpar_del : v.dropLast ∈ (T.deleteLeaf v hleaf).nodes := by
    have hpar : v.dropLast ∈ T.nodes := T.prefix_closed (List.dropLast_prefix v) hleaf.1
    simp only [Trie.deleteLeaf_nodes, Finset.mem_erase]
    refine ⟨fun heq ↦ ?_, hpar⟩
    have h1 := congrArg List.length heq
    have h2 := List.length_pos_of_ne_nil hv_ne
    simp only [List.length_dropLast] at h1
    omega
  have hT_eq : T = (T.deleteLeaf v hleaf).insertLeaf v.dropLast (v.getLast hv_ne) hpar_del :=
    (T.insertLeaf_deleteLeaf hleaf).symm
  have hins := Trie.distinctPalindromes_insertLeaf (T := T.deleteLeaf v hleaf)
    (u := v.dropLast) (c := v.getLast hv_ne) hpar_del
  rw [← hT_eq, List.dropLast_append_getLast hv_ne] at hins
  have hpart2 : ∀ p, p ≠ lps v →
      (p ∈ (T.deleteLeaf v hleaf).distinctPalindromes ↔ p ∈ T.distinctPalindromes) := by
    intro p hne
    rw [hins, Finset.mem_insert]
    exact ⟨Or.inr, fun h ↦ h.resolve_left hne⟩
  refine ⟨?_, hpart2⟩
  constructor
  · intro hnot
    refine ⟨fun c hc ↦ ?_, fun u hu hlps ↦ ?_⟩
    · have hne : EertreeNode.wrap c (some (lps v)) ≠ lps v := fun heq ↦ by
        have := congrArg List.length heq
        simp only [EertreeNode.length_wrap] at this
        omega
      have hmem' :
          EertreeNode.wrap c (some (lps v)) ∈ (T.deleteLeaf v hleaf).distinctPalindromes :=
        (hpart2 _ hne).mpr hc
      rw [Trie.mem_distinctPalindromes_iff_suffix] at hmem'
      obtain ⟨_, w, hw, ⟨pre, hpre⟩⟩ := hmem'
      have hpref : pre ++ [c] ++ lps v <+: w :=
        ⟨[c], by simpa [EertreeNode.wrap, List.append_assoc] using hpre⟩
      have hw' : pre ++ [c] ++ lps v ∈ (T.deleteLeaf v hleaf).nodes :=
        (T.deleteLeaf v hleaf).prefix_closed hpref hw
      exact hnot (Trie.mem_distinctPalindromes_iff_suffix.mpr
        ⟨palindrome_lps v, pre ++ [c] ++ lps v, hw', List.suffix_append _ _⟩)
    · by_contra huv
      have hu' : u ∈ (T.deleteLeaf v hleaf).nodes := Finset.mem_erase.mpr ⟨huv, hu⟩
      exact hnot (Trie.mem_distinctPalindromes_iff_suffix.mpr
        ⟨palindrome_lps v, u, hu', hlps ▸ lps_isSuffix u⟩)
  · rintro ⟨_, huniq⟩ hmem
    rw [Trie.mem_distinctPalindromes_iff_suffix] at hmem
    obtain ⟨_, w, hw, hsuf_w⟩ := hmem
    -- Take a shortest node `y ∈ (T.deleteLeaf v hleaf).nodes` having `lps v` as a suffix!
    let S := (T.deleteLeaf v hleaf).nodes.filter fun y ↦ lps v <:+ y
    have hS_ne : S.Nonempty := ⟨w, Finset.mem_filter.mpr ⟨hw, hsuf_w⟩⟩
    obtain ⟨y, hyS, hy_min⟩ := Finset.exists_min_image S List.length hS_ne
    obtain ⟨hy_del, hy_suf⟩ := Finset.mem_filter.mp hyS
    have hyT : y ∈ T.nodes := Finset.mem_of_mem_erase hy_del
    have hyv : y ≠ v := (Finset.mem_erase.mp hy_del).1
    have hlps_ne : lps y ≠ lps v := fun h ↦ hyv (huniq y hyT h)
    have hle_y : (lps v).length ≤ (lps y).length :=
      length_le_lps_of_isSuffix hy_suf (palindrome_lps v)
    have hlt_y : (lps v).length < (lps y).length := by
      rcases eq_or_lt_of_le hle_y with heq | hlt
      · exact absurd (eq_of_suffix_length_eq (lps_isSuffix y) hy_suf heq.symm) hlps_ne
      · exact hlt
    have hsuf_lps : lps v <:+ lps y := suffix_of_suffix_le hy_suf (lps_isSuffix y) hle_y
    have hpref_lps : lps v <+: lps y := by
      obtain ⟨pre', hpre'⟩ := hsuf_lps
      refine ⟨pre'.reverse, ?_⟩
      have hrev := congrArg List.reverse hpre'
      rw [List.reverse_append, (palindrome_lps v).reverse_eq, (palindrome_lps y).reverse_eq] at hrev
      exact hrev
    obtain ⟨py, hpy⟩ := lps_isSuffix y
    obtain ⟨post', hpost'⟩ := hpref_lps
    have hy'_pref : py ++ lps v <+: y := ⟨post', by rw [List.append_assoc, hpost', hpy]⟩
    have hy'_in : py ++ lps v ∈ (T.deleteLeaf v hleaf).nodes :=
      (T.deleteLeaf v hleaf).prefix_closed hy'_pref hy_del
    have hy'_memS : py ++ lps v ∈ S := Finset.mem_filter.mpr ⟨hy'_in, List.suffix_append _ _⟩
    have hmin := hy_min (py ++ lps v) hy'_memS
    have hlen_y : y.length = py.length + (lps y).length := by
      have := congrArg List.length hpy
      rw [List.length_append] at this
      exact this.symm
    rw [List.length_append] at hmin
    omega

/-- **Deleted EERTREE node is a leaf of the suffix-link tree (`main.tex:1113`)**:
if `T.ShouldDeletePal v`, then `lps v ≠ []` and NO other `q ∈ T.distinctPalindromes` has
`eertreeSlink (some q) = some (lps v)`. -/
theorem Trie.eertreeSlink_ne_of_shouldDelete {T : Trie α} {v : List α} (hleaf : T.IsLeaf v)
    (hdel : T.ShouldDeletePal v) :
    lps v ≠ [] ∧ ∀ q ∈ T.distinctPalindromes, q ≠ lps v →
      eertreeSlink (some q) ≠ some (lps v) := by
  have hv_ne : v ≠ [] := hleaf.2.1
  have hlps_ne : lps v ≠ [] := by
    intro h0
    have hpos := lps_length_pos hv_ne
    rw [h0] at hpos
    simp at hpos
  refine ⟨hlps_ne, fun q hq hqne hslink ↦ ?_⟩
  have hnot_del : lps v ∉ (T.deleteLeaf v hleaf).distinctPalindromes :=
    (T.distinctPalindromes_deleteLeaf_iff hleaf).1.mpr hdel
  have hq_del : q ∈ (T.deleteLeaf v hleaf).distinctPalindromes :=
    ((T.distinctPalindromes_deleteLeaf_iff hleaf).2 q hqne).mpr hq
  rw [Trie.mem_distinctPalindromes_iff_suffix] at hq_del
  obtain ⟨_, w, hw, hqsuf⟩ := hq_del
  have hq_ne_nil : q ≠ [] := by
    intro h0
    rw [h0] at hslink
    simp [eertreeSlink] at hslink
  obtain ⟨s, hs_eq, _, hssuf, _⟩ := eertreeSlink_spec hq_ne_nil
  rw [hs_eq] at hslink
  have hs_eq_p : s = lps v := Option.some.inj hslink
  subst hs_eq_p
  exact hnot_del (Trie.mem_distinctPalindromes_iff_suffix.mpr
    ⟨palindrome_lps v, w, hw, hssuf.trans hqsuf⟩)

end LeafDeletionCriterion

end Papers.arxiv_2601_16485
