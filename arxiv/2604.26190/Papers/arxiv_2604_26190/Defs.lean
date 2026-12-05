module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Konstantinovsky, Gur Yaari,
   "Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings", arXiv:2604.26190,
   https://arxiv.org/abs/2604.26190. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Flashback: Core Definitions and Algorithms

This module defines the fundamental objects and algorithms of Thomas Konstantinovsky and Gur Yaari,
*Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings* (`arXiv:2604.26190`),
Sections 2--3 and Appendix A.1.

## Main definitions

- `SentinelChar`, `sentinelWrap`: the extended alphabet `Σ ∪ {@, $}` and sentinel-wrapped form
  `ŝ = @ · s · $` (Definition 2.2, `def:sentinel`).
- `BilateralToken`, `BilateralToken.isTerminal`, `BilateralToken.front`, `BilateralToken.back`:
  bilateral tokens `(σ, p)` with split position `p` (Definition 2.3, `def:token`).
- `leadingRunLen`, `trailingRunLen`, `leadingRun`, `trailingRun`: maximal leading and trailing
  constant runs of a string (Definition 2.1, `def:runs`).
- `peel`, `decompose`, `nest`, `reverse`: the Flashback decomposition `ℱ` and reconstruction `ℱ⁻¹`
  operators (Definition 2.4, `def:operators`; Algorithms 1--4, `alg:decompose`, `alg:peel`,
  `alg:reverse`, `alg:nest`).
- `Span`, `peelWindow`, `activeSpans`, `decomposeIter`: window-indexed recursive peeling, the active
  span trace, and the tail-recursive iterative formulation (Algorithm 5, `alg:decompose_iter`).
- `IsPeelDecomp`, `IsFlashbackDecomp`: relational specification of token sequences consistent with
  the Flashback decomposition rules.
- `peelingKernel`, `contentKernel`: the terminal token's symbol string `𝒦(s)` (Definition 6.6,
  `def:kernel`).

## Main results

- `leadingRun_maximal`, `trailingRun_maximal`: maximality characterizations of leading and
  trailing runs.
- `leadingRunLen_add_trailingRunLen_le`: for any multi-run string, the leading and trailing runs are
  disjoint (`ℓ + b ≤ |w|`).
- `peelWindow_eq_peel`, `decomposeIter_eq_decompose`: exact equivalence of window-indexed,
  iterative, and structural formulations of Flashback decomposition.
-/

public section

namespace Papers.arxiv_2604_26190

/-! ### Sentinel-wrapped alphabet and strings (Definition 2.2) -/

/-- Extended alphabet `Σ ∪ {@, $}` adjoining two distinct sentinel symbols `@` (`left`) and
`$` (`right`) disjoint from the base alphabet `α` (Definition 2.2, `def:sentinel`). -/
inductive SentinelChar (α : Type*) where
  /-- The leading sentinel `@`. -/
  | left : SentinelChar α
  /-- The trailing sentinel `$`. -/
  | right : SentinelChar α
  /-- An ordinary character from the base alphabet `α`. -/
  | sym (a : α) : SentinelChar α
  deriving DecidableEq, Repr

namespace SentinelChar

/-- Extract the underlying base-alphabet symbol, returning `none` on sentinels. -/
@[expose] def toOption {α : Type*} : SentinelChar α → Option α
  | .sym a => some a
  | .left => none
  | .right => none

/-- Predicate asserting that a character in `SentinelChar α` belongs to the base alphabet `α`. -/
@[expose] def isSym {α : Type*} : SentinelChar α → Prop
  | .sym _ => True
  | .left => False
  | .right => False

instance instDecidableIsSym {α : Type*} (c : SentinelChar α) : Decidable c.isSym := by
  cases c <;> simp only [isSym] <;> infer_instance

@[simp]
theorem toOption_left {α : Type*} : (SentinelChar.left : SentinelChar α).toOption = none := rfl

@[simp]
theorem toOption_right {α : Type*} : (SentinelChar.right : SentinelChar α).toOption = none := rfl

@[simp]
theorem toOption_sym {α : Type*} (a : α) : (SentinelChar.sym a).toOption = some a := rfl

@[simp]
theorem isSym_left {α : Type*} : ¬ (SentinelChar.left : SentinelChar α).isSym := id

@[simp]
theorem isSym_right {α : Type*} : ¬ (SentinelChar.right : SentinelChar α).isSym := id

@[simp]
theorem isSym_sym {α : Type*} (a : α) : (SentinelChar.sym a).isSym := trivial

/-- `List.filterMap SentinelChar.toOption` is a left inverse to `List.map SentinelChar.sym`. -/
theorem filterMap_toOption_map_sym {α : Type*} (s : List α) :
    (s.map SentinelChar.sym).filterMap SentinelChar.toOption = s := by
  induction s with
  | nil => rfl
  | cons a t ih => simp [ih]

/-- A list of sentinel characters whose entries are all base symbols equals `List.map .sym` of its
`filterMap toOption` projection. -/
theorem map_sym_filterMap_toOption {α : Type*} {l : List (SentinelChar α)}
    (hl : ∀ c ∈ l, c.isSym) :
    (l.filterMap SentinelChar.toOption).map SentinelChar.sym = l := by
  induction l with
  | nil => rfl
  | cons c t ih =>
    have hc : c.isSym := hl c (by simp)
    have ht : ∀ x ∈ t, x.isSym := fun x hx => hl x (by simp [hx])
    cases c with
    | left => cases hc
    | right => cases hc
    | sym a => simp [ih ht]

end SentinelChar

/-- The sentinel-wrapped form `ŝ = @ · s · $` of a string `s : List α`
(Definition 2.2, `def:sentinel`). -/
@[expose] def sentinelWrap {α : Type*} (s : List α) : List (SentinelChar α) :=
  .left :: s.map .sym ++ [.right]

@[simp]
theorem length_sentinelWrap {α : Type*} (s : List α) :
    (sentinelWrap s).length = s.length + 2 := by
  simp [sentinelWrap]

theorem sentinelWrap_ne_nil {α : Type*} (s : List α) : sentinelWrap s ≠ [] := by
  simp [sentinelWrap]

@[simp]
theorem sentinelWrap_nil {α : Type*} :
    sentinelWrap ([] : List α) = [.left, .right] := rfl

theorem sentinelWrap_eq_cons_append {α : Type*} (s : List α) :
    sentinelWrap s = .left :: (s.map .sym ++ [.right]) := rfl

@[simp]
theorem mem_sentinelWrap_sym_iff {α : Type*} {s : List α} {a : α} :
    SentinelChar.sym a ∈ sentinelWrap s ↔ a ∈ s := by
  simp [sentinelWrap]

/-! ### Bilateral tokens (Definition 2.3) -/

/-- A bilateral token `τ = (σ, p)` consisting of a symbol string `σ` (concatenation of front and
back runs) and a split position `p` (`p = 0` denotes a terminal token; Definition 2.3,
`def:token`). -/
@[ext]
structure BilateralToken (β : Type*) where
  /-- The concatenated front and back run symbol string `σ`. -/
  symbols : List β
  /-- The split position `p` (length of the front run, or `0` when terminal). -/
  split : ℕ
  deriving DecidableEq, Repr

namespace BilateralToken

/-- A token is terminal when its split position is `0` (Definition 2.3, `def:token`). -/
@[expose] def isTerminal {β : Type*} (τ : BilateralToken β) : Prop :=
  τ.split = 0

instance instDecidableIsTerminal {β : Type*} (τ : BilateralToken β) : Decidable τ.isTerminal :=
  inferInstanceAs (Decidable (τ.split = 0))

/-- The front substring `σ[1..p]` of a bilateral token. -/
@[expose] def front {β : Type*} (τ : BilateralToken β) : List β :=
  τ.symbols.take τ.split

/-- The back substring `σ[p+1..|σ|]` of a bilateral token. -/
@[expose] def back {β : Type*} (τ : BilateralToken β) : List β :=
  τ.symbols.drop τ.split

/-- The non-terminal sentinel token `(@$, 1)` emitted at depth `0` for every non-empty string. -/
@[expose] def sentinelNonTerminal {α : Type*} : BilateralToken (SentinelChar α) :=
  ⟨[.left, .right], 1⟩

/-- The terminal sentinel token `(@$, 0)` emitted for the empty string (Remark 4.1, `rem:empty`). -/
@[expose] def sentinelTerminal {α : Type*} : BilateralToken (SentinelChar α) :=
  ⟨[.left, .right], 0⟩

@[simp]
theorem front_append_back {β : Type*} (τ : BilateralToken β) :
    τ.front ++ τ.back = τ.symbols :=
  List.take_append_drop τ.split τ.symbols

/-- Lift a token over `β` to `γ` by mapping its symbol string through `f`. -/
@[expose] def mapSymbols {β γ : Type*} (f : β → γ) (τ : BilateralToken β) : BilateralToken γ :=
  ⟨τ.symbols.map f, τ.split⟩

@[simp]
theorem mapSymbols_symbols {β γ : Type*} (f : β → γ) (τ : BilateralToken β) :
    (τ.mapSymbols f).symbols = τ.symbols.map f := rfl

@[simp]
theorem mapSymbols_split {β γ : Type*} (f : β → γ) (τ : BilateralToken β) :
    (τ.mapSymbols f).split = τ.split := rfl

@[simp]
theorem mapSymbols_mk {β γ : Type*} (f : β → γ) (syms : List β) (p : ℕ) :
    (BilateralToken.mk syms p).mapSymbols f = ⟨syms.map f, p⟩ := rfl

theorem isTerminal_iff_split_eq_zero {β : Type*} (τ : BilateralToken β) :
    τ.isTerminal ↔ τ.split = 0 := Iff.rfl

theorem front_eq_take {β : Type*} (τ : BilateralToken β) :
    τ.front = τ.symbols.take τ.split := rfl

theorem back_eq_drop {β : Type*} (τ : BilateralToken β) :
    τ.back = τ.symbols.drop τ.split := rfl

@[simp]
theorem sentinelNonTerminal_symbols {α : Type*} :
    (sentinelNonTerminal : BilateralToken (SentinelChar α)).symbols = [.left, .right] := rfl

@[simp]
theorem sentinelNonTerminal_split {α : Type*} :
    (sentinelNonTerminal : BilateralToken (SentinelChar α)).split = 1 := rfl

@[simp]
theorem sentinelNonTerminal_front {α : Type*} :
    (sentinelNonTerminal : BilateralToken (SentinelChar α)).front = [.left] := rfl

@[simp]
theorem sentinelNonTerminal_back {α : Type*} :
    (sentinelNonTerminal : BilateralToken (SentinelChar α)).back = [.right] := rfl

@[simp]
theorem not_isTerminal_sentinelNonTerminal {α : Type*} :
    ¬ (sentinelNonTerminal : BilateralToken (SentinelChar α)).isTerminal := by
  simp [isTerminal, sentinelNonTerminal]

@[simp]
theorem mapSymbols_front {β γ : Type*} (f : β → γ) (τ : BilateralToken β) :
    (τ.mapSymbols f).front = τ.front.map f := by
  simp [front, mapSymbols, List.map_take]

@[simp]
theorem mapSymbols_back {β γ : Type*} (f : β → γ) (τ : BilateralToken β) :
    (τ.mapSymbols f).back = τ.back.map f := by
  simp [back, mapSymbols, List.map_drop]

end BilateralToken

/-! ### Maximal leading and trailing runs (Definition 2.1) -/

/-- Length of the maximal leading constant run of a list (`0` for the empty list;
Definition 2.1, `def:runs`). -/
@[expose] def leadingRunLen {β : Type*} [DecidableEq β] : List β → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: t => if a = b then leadingRunLen (b :: t) + 1 else 1

/-- Length of the maximal trailing constant run of a list (`0` for the empty list;
Definition 2.1, `def:runs`). -/
@[expose] def trailingRunLen {β : Type*} [DecidableEq β] (w : List β) : ℕ :=
  leadingRunLen w.reverse

/-- The maximal leading constant run of a list (Definition 2.1, `def:runs`). -/
@[expose] def leadingRun {β : Type*} [DecidableEq β] (w : List β) : List β :=
  w.take (leadingRunLen w)

/-- The maximal trailing constant run of a list (Definition 2.1, `def:runs`). -/
@[expose] def trailingRun {β : Type*} [DecidableEq β] (w : List β) : List β :=
  w.drop (w.length - trailingRunLen w)

section RunLemmas

variable {β : Type*} [DecidableEq β]

@[simp]
theorem leadingRunLen_nil : leadingRunLen ([] : List β) = 0 := rfl

@[simp]
theorem leadingRunLen_singleton (a : β) : leadingRunLen [a] = 1 := rfl

theorem leadingRunLen_cons_cons (a b : β) (t : List β) :
    leadingRunLen (a :: b :: t) = if a = b then leadingRunLen (b :: t) + 1 else 1 := rfl

@[simp]
theorem trailingRunLen_nil : trailingRunLen ([] : List β) = 0 := rfl

@[simp]
theorem trailingRunLen_singleton (a : β) : trailingRunLen [a] = 1 := rfl

@[simp]
theorem trailingRunLen_reverse (w : List β) :
    trailingRunLen w.reverse = leadingRunLen w := by
  simp [trailingRunLen]

theorem leadingRunLen_reverse (w : List β) :
    leadingRunLen w.reverse = trailingRunLen w := rfl

/-- Every non-empty list has a leading run of length at least `1`. -/
theorem leadingRunLen_pos {w : List β} (hw : w ≠ []) : 0 < leadingRunLen w := by
  cases w with
  | nil => contradiction
  | cons a t =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [leadingRunLen_cons_cons]
      split <;> omega

/-- Every non-empty list has a trailing run of length at least `1`. -/
theorem trailingRunLen_pos {w : List β} (hw : w ≠ []) : 0 < trailingRunLen w :=
  leadingRunLen_pos (by simpa using hw)

/-- The leading run length never exceeds the length of the list. -/
theorem leadingRunLen_le_length (w : List β) : leadingRunLen w ≤ w.length := by
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b t' =>
      rw [leadingRunLen_cons_cons]
      split
      · simp only [List.length_cons] at ih ⊢
        omega
      · simp

/-- The trailing run length never exceeds the length of the list. -/
theorem trailingRunLen_le_length (w : List β) : trailingRunLen w ≤ w.length := by
  simpa [trailingRunLen] using leadingRunLen_le_length w.reverse

/-- Leading run length of a repeated character equals its multiplicity. -/
@[simp]
theorem leadingRunLen_replicate (m : ℕ) (a : β) :
    leadingRunLen (List.replicate m a) = m := by
  induction m with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.replicate_succ] at ih ⊢
      simp [leadingRunLen_cons_cons, ih]

/-- Trailing run length of a repeated character equals its multiplicity. -/
@[simp]
theorem trailingRunLen_replicate (m : ℕ) (a : β) :
    trailingRunLen (List.replicate m a) = m := by
  simp [trailingRunLen]

/-- Prepending a constant run of `a` to a list whose head (if any) differs from `a` yields
leading run length `m`. -/
theorem leadingRunLen_replicate_append {m : ℕ} (hm : 0 < m) (a : β) {rest : List β}
    (hhead : ∀ b, rest.head? = some b → b ≠ a) :
    leadingRunLen (List.replicate m a ++ rest) = m := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      cases rest with
      | nil => rfl
      | cons b t =>
        have hne : a ≠ b := (hhead b rfl).symm
        simp [leadingRunLen_cons_cons, hne]
    | succ j =>
      have hj : 0 < j + 1 := Nat.succ_pos j
      have ih' := ih hj
      simp only [List.replicate_succ, List.cons_append] at ih' ⊢
      simp [leadingRunLen_cons_cons, ih']

/-- Appending a constant run of `a` to a list whose last element (if any) differs from `a` yields
trailing run length `m`. -/
theorem trailingRunLen_append_replicate {m : ℕ} (hm : 0 < m) (a : β) {pre : List β}
    (hlast : ∀ b, pre.getLast? = some b → b ≠ a) :
    trailingRunLen (pre ++ List.replicate m a) = m := by
  unfold trailingRunLen
  rw [List.reverse_append, List.reverse_replicate]
  apply leadingRunLen_replicate_append hm a
  intro b hb
  rw [List.head?_reverse] at hb
  exact hlast b hb

/-- Every element strictly before `leadingRunLen w` equals the first element of `w`. -/
theorem getElem_eq_head_of_lt_leadingRunLen {w : List β} (hw : w ≠ []) {i : ℕ}
    (hi : i < leadingRunLen w) :
    w[i]'(Nat.lt_of_lt_of_le hi (leadingRunLen_le_length w)) = w.head hw := by
  induction w generalizing i with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil =>
      simp only [leadingRunLen_singleton] at hi
      have : i = 0 := by omega
      subst this
      rfl
    | cons b t' =>
      rw [leadingRunLen_cons_cons] at hi
      split_ifs at hi with hab
      · cases i with
        | zero => rfl
        | succ j =>
          have hj : j < leadingRunLen (b :: t') := by omega
          have hrec := ih (List.cons_ne_nil b t') hj
          simpa [hab] using hrec
      · have : i = 0 := by omega
        subst this
        rfl

/-- Maximality of the leading run: if `leadingRunLen w < w.length`, the character immediately
following the leading run differs from `w.head hw`. -/
theorem getElem_leadingRunLen_ne_head {w : List β} (hw : w ≠ [])
    (hlt : leadingRunLen w < w.length) :
    w[leadingRunLen w]'hlt ≠ w.head hw := by
  induction w with
  | nil => contradiction
  | cons a t ih =>
    cases t with
    | nil => simp at hlt
    | cons b t' =>
      by_cases hab : a = b
      · have hlen_eq : leadingRunLen (a :: b :: t') = leadingRunLen (b :: t') + 1 := by
          simp [leadingRunLen_cons_cons, hab]
        have hlt' : leadingRunLen (b :: t') < (b :: t').length := by
          simp only [List.length_cons] at hlt ⊢; omega
        have hrec := ih (List.cons_ne_nil b t') hlt'
        have hidx : (a :: b :: t')[leadingRunLen (a :: b :: t')]'hlt =
            (b :: t')[leadingRunLen (b :: t')]'hlt' := by
          simp only [hlen_eq, List.getElem_cons_succ]
        rw [hidx]
        simpa [hab] using hrec
      · have hlen_eq : leadingRunLen (a :: b :: t') = 1 := by
          simp [leadingRunLen_cons_cons, hab]
        have hidx : (a :: b :: t')[leadingRunLen (a :: b :: t')]'hlt = b := by
          simp [hlen_eq]
        rw [hidx]
        simpa using Ne.symm hab

/-- The leading run of a non-empty list `w` equals
`List.replicate (leadingRunLen w) (w.head hw)`. -/
theorem leadingRun_eq_replicate {w : List β} (hw : w ≠ []) :
    leadingRun w = List.replicate (leadingRunLen w) (w.head hw) := by
  apply List.ext_getElem
  · simp [leadingRun, Nat.min_eq_left (leadingRunLen_le_length w)]
  · intro i hi _
    simp only [leadingRun, List.length_take, Nat.min_eq_left (leadingRunLen_le_length w)] at hi
    simp only [leadingRun, List.getElem_take, List.getElem_replicate]
    exact getElem_eq_head_of_lt_leadingRunLen hw hi

/-- Characterization of `leadingRun` as the longest constant-symbol prefix of a non-empty list
(Definition 2.1, `def:runs`). -/
theorem leadingRun_maximal {w : List β} (hw : w ≠ []) {m : ℕ} {c : β}
    (hpre : List.replicate m c <+: w) : m ≤ leadingRunLen w := by
  by_contra hnot
  have hgt : leadingRunLen w < m := by omega
  obtain ⟨r, hr⟩ := hpre
  have hlen_le : m ≤ w.length := by
    have := congrArg List.length hr
    simp only [List.length_append, List.length_replicate] at this
    omega
  have hlt : leadingRunLen w < w.length := Nat.lt_of_lt_of_le hgt hlen_le
  have h0 : w[0]'(List.length_pos_of_ne_nil hw) = c := by
    have h0m : 0 < m := by omega
    have hget := congrArg (fun l => l[0]?) hr
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
    simp only [h0m, ↓reduceIte] at hget
    rw [List.getElem?_eq_getElem (List.length_pos_of_ne_nil hw)] at hget
    exact Option.some.inj hget.symm
  have hl : w[leadingRunLen w]'hlt = c := by
    have hget := congrArg (fun l => l[leadingRunLen w]?) hr
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate] at hget
    simp only [hgt, ↓reduceIte] at hget
    rw [List.getElem?_eq_getElem hlt] at hget
    exact Option.some.inj hget.symm
  have hne := getElem_leadingRunLen_ne_head hw hlt
  have hhead : w.head hw = w[0]'(List.length_pos_of_ne_nil hw) := List.head_eq_getElem_zero hw
  rw [hhead, h0, hl] at hne
  exact hne rfl

/-- The trailing run of a list is the reversal of the leading run of its reversal. -/
theorem trailingRun_eq_reverse_leadingRun (w : List β) :
    trailingRun w = (leadingRun w.reverse).reverse := by
  simp only [trailingRun, leadingRun, trailingRunLen]
  rw [List.reverse_take]
  simp

/-- The trailing run of a non-empty list `w` equals
`List.replicate (trailingRunLen w) (w.getLast hw)`. -/
theorem trailingRun_eq_replicate {w : List β} (hw : w ≠ []) :
    trailingRun w = List.replicate (trailingRunLen w) (w.getLast hw) := by
  rw [trailingRun_eq_reverse_leadingRun, leadingRun_eq_replicate (by simpa using hw),
    List.reverse_replicate]
  congr 1
  rw [List.head_reverse]

/-- Characterization of `trailingRun` as the longest constant-symbol suffix of a non-empty list
(Definition 2.1, `def:runs`). -/
theorem trailingRun_maximal {w : List β} (hw : w ≠ []) {m : ℕ} {c : β}
    (hsuf : List.replicate m c <:+ w) : m ≤ trailingRunLen w := by
  unfold trailingRunLen
  apply leadingRun_maximal (by simpa using hw) (c := c)
  have hrev := List.reverse_prefix.mpr hsuf
  simpa using hrev

/-- Every element in the trailing run equals `w.getLast hw`. -/
theorem getElem_eq_getLast_of_ge_sub_trailingRunLen {w : List β} (hw : w ≠ []) {i : ℕ}
    (hlo : w.length - trailingRunLen w ≤ i) (hhi : i < w.length) :
    w[i]'hhi = w.getLast hw := by
  have hb := trailingRunLen_le_length w
  have htr := trailingRun_eq_replicate hw
  have hlen : (trailingRun w).length = trailingRunLen w := by
    rw [htr, List.length_replicate]
  have hidx : i - (w.length - trailingRunLen w) < (trailingRun w).length := by omega
  have h1 : (trailingRun w)[i - (w.length - trailingRunLen w)]'hidx = w[i]'hhi := by
    simp only [trailingRun, List.getElem_drop]
    congr 1
    omega
  rw [← h1]
  have h2 : (trailingRun w)[i - (w.length - trailingRunLen w)]'hidx =
      (List.replicate (trailingRunLen w) (w.getLast hw))[i - (w.length - trailingRunLen w)]'(by
        simpa [htr] using hidx) := by
    congr 1
  rw [h2, List.getElem_replicate]

/-- For any list that is not a single constant run (`leadingRunLen w < w.length`), the leading
and trailing runs do not overlap: `leadingRunLen w + trailingRunLen w ≤ w.length`. -/
theorem leadingRunLen_add_trailingRunLen_le {w : List β} (hlt : leadingRunLen w < w.length) :
    leadingRunLen w + trailingRunLen w ≤ w.length := by
  have hw : w ≠ [] := by
    intro h
    subst h
    simp at hlt
  by_contra hnot
  have hgt : w.length < leadingRunLen w + trailingRunLen w := by omega
  have hpos : 0 < leadingRunLen w := leadingRunLen_pos hw
  have hble : trailingRunLen w ≤ w.length := trailingRunLen_le_length w
  have hsub_lt : w.length - trailingRunLen w < leadingRunLen w := by omega
  have hsub_lt_len : w.length - trailingRunLen w < w.length := Nat.lt_trans hsub_lt hlt
  have h1 : w[w.length - trailingRunLen w]'hsub_lt_len = w.head hw :=
    getElem_eq_head_of_lt_leadingRunLen hw hsub_lt
  have h2 : w[w.length - trailingRunLen w]'hsub_lt_len = w.getLast hw :=
    getElem_eq_getLast_of_ge_sub_trailingRunLen hw (Nat.le_refl _) hsub_lt_len
  have h3 : w[leadingRunLen w]'hlt = w.getLast hw :=
    getElem_eq_getLast_of_ge_sub_trailingRunLen hw (Nat.le_of_lt hsub_lt) hlt
  have hne := getElem_leadingRunLen_ne_head hw hlt
  exact hne (h3.trans (h2.symm.trans h1))

/-- A list decomposes into its leading run, middle slice, and trailing run whenever
`leadingRunLen w < w.length`. -/
theorem take_append_middle_append_drop {w : List β} (hlt : leadingRunLen w < w.length) :
    w.take (leadingRunLen w) ++
      (w.drop (leadingRunLen w)).take (w.length - leadingRunLen w - trailingRunLen w) ++
      w.drop (w.length - trailingRunLen w) = w := by
  have hle : leadingRunLen w + trailingRunLen w ≤ w.length :=
    leadingRunLen_add_trailingRunLen_le hlt
  have h1 : w.drop (w.length - trailingRunLen w) =
      (w.drop (leadingRunLen w)).drop (w.length - leadingRunLen w - trailingRunLen w) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [h1, List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Every list with `leadingRunLen w = w.length` is a single constant run. -/
theorem eq_replicate_of_leadingRunLen_eq_length {w : List β} (hw : w ≠ [])
    (heq : leadingRunLen w = w.length) :
    w = List.replicate w.length (w.head hw) := by
  have h := leadingRun_eq_replicate hw
  unfold leadingRun at h
  rw [heq, List.take_length] at h
  exact h

/-- Leading run length of a sentinel-wrapped string is always `1`. -/
@[simp]
theorem leadingRunLen_sentinelWrap {α : Type*} [DecidableEq α] (s : List α) :
    leadingRunLen (sentinelWrap s) = 1 := by
  unfold sentinelWrap
  cases s with
  | nil =>
    change leadingRunLen [SentinelChar.left, SentinelChar.right] = 1
    simp [leadingRunLen_cons_cons]
  | cons a t =>
    change leadingRunLen
      (SentinelChar.left :: SentinelChar.sym a :: (t.map SentinelChar.sym ++ [SentinelChar.right]))
      = 1
    simp [leadingRunLen_cons_cons]

/-- Trailing run length of a sentinel-wrapped string is always `1`. -/
@[simp]
theorem trailingRunLen_sentinelWrap {α : Type*} [DecidableEq α] (s : List α) :
    trailingRunLen (sentinelWrap s) = 1 := by
  unfold trailingRunLen sentinelWrap
  cases hs : s.reverse with
  | nil =>
    have : s = [] := List.reverse_eq_nil_iff.mp hs
    subst this
    change leadingRunLen [SentinelChar.right, SentinelChar.left] = 1
    simp [leadingRunLen_cons_cons]
  | cons a t =>
    have hrev :
        (SentinelChar.left :: s.map SentinelChar.sym ++ [SentinelChar.right]).reverse =
        SentinelChar.right :: SentinelChar.sym a ::
          (t.map SentinelChar.sym ++ [SentinelChar.left]) := by
      simp [List.reverse_append, ← List.map_reverse, hs]
    rw [hrev]
    simp [leadingRunLen_cons_cons]

/-- Mapping an injective function preserves `leadingRunLen`. -/
theorem leadingRunLen_map_injective {γ : Type*} [DecidableEq γ] {f : β → γ}
    (hf : Function.Injective f) (w : List β) :
    leadingRunLen (w.map f) = leadingRunLen w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      simp only [List.map_cons, leadingRunLen_cons_cons, hf.eq_iff] at ih ⊢
      split <;> simp [ih]

/-- Mapping an injective function preserves `trailingRunLen`. -/
theorem trailingRunLen_map_injective {γ : Type*} [DecidableEq γ] {f : β → γ}
    (hf : Function.Injective f) (w : List β) :
    trailingRunLen (w.map f) = trailingRunLen w := by
  unfold trailingRunLen
  rw [← List.map_reverse]
  exact leadingRunLen_map_injective hf w.reverse

end RunLemmas

/-! ### Flashback decomposition and reconstruction (Algorithms 1--4) -/

/-- Algorithm 2 (`Peel`): repeatedly peel the maximal leading and trailing runs of a list `w`,
emitting one bilateral token per depth until the active span is consumed. -/
@[expose] def peel {β : Type*} [DecidableEq β] (w : List β) : List (BilateralToken β) :=
  if _ : w = [] then
    []
  else
    let ℓ := leadingRunLen w
    if _ : ℓ = w.length then
      [⟨w, 0⟩]
    else
      let b := trailingRunLen w
      let σ := w.take ℓ ++ w.drop (w.length - b)
      if _ : ℓ + b ≥ w.length then
        [⟨σ, 0⟩]
      else
        let mid := (w.drop ℓ).take (w.length - ℓ - b)
        ⟨σ, ℓ⟩ :: peel mid
termination_by w.length
decreasing_by
  have hpos : 0 < leadingRunLen w := leadingRunLen_pos ‹_›
  simp only [List.length_take, List.length_drop]
  omega

/-- Algorithm 1 (`Flashback-Decompose`, operator `ℱ`): wrap `s` in sentinels `@` and `$` and
peel bilaterally (Definition 2.4, `def:operators`; Algorithm 1, `alg:decompose`). -/
@[expose] def decompose {α : Type*} [DecidableEq α] (s : List α) :
    List (BilateralToken (SentinelChar α)) :=
  peel (sentinelWrap s)

/-- Algorithm 4 (`Nest`): reconstruct a symbol list from a bilateral token sequence by nesting
each non-terminal token around the recursively reconstructed inner span. -/
@[expose] def nest {β : Type*} : List (BilateralToken β) → List β
  | [] => []
  | [τ] => τ.symbols
  | τ :: τ' :: rest => τ.front ++ nest (τ' :: rest) ++ τ.back

/-- Strip the leading and trailing sentinel characters (`B[2..L-1]` in 1-indexed notation). -/
@[expose] def stripSentinels {β : Type*} (l : List β) : List β :=
  (l.drop 1).dropLast

/-- Algorithm 3 (`Flashback-Reverse`, operator `ℱ⁻¹`): nest the token sequence, strip the outer
sentinels, and project onto the base alphabet `α` (Definition 2.4, `def:operators`;
Algorithm 3, `alg:reverse`). -/
@[expose] def reverse {α : Type*} (T : List (BilateralToken (SentinelChar α))) : List α :=
  (stripSentinels (nest T)).filterMap SentinelChar.toOption

theorem decompose_eq_peel_sentinelWrap {α : Type*} [DecidableEq α] (s : List α) :
    decompose s = peel (sentinelWrap s) := rfl

@[simp]
theorem stripSentinels_cons_append {β : Type*} (a b : β) (m : List β) :
    stripSentinels (a :: (m ++ [b])) = m := by
  simp [stripSentinels]

@[simp]
theorem stripSentinels_sentinelWrap {α : Type*} (s : List α) :
    stripSentinels (sentinelWrap s) = s.map .sym := by
  rw [sentinelWrap_eq_cons_append, stripSentinels_cons_append]

theorem reverse_eq_filterMap_stripSentinels_nest {α : Type*}
    (T : List (BilateralToken (SentinelChar α))) :
    reverse T = (stripSentinels (nest T)).filterMap SentinelChar.toOption := rfl

/-! ### Basic equation lemmas for `peel`, `decompose`, and `nest` -/

section PeelBasic

variable {β : Type*} [DecidableEq β]

@[simp]
theorem peel_nil : peel ([] : List β) = [] := by
  rw [peel]
  simp

/-- When `w` is a single non-empty constant run, `peel w` emits the single terminal token
`(w, 0)`. -/
theorem peel_of_leadingRunLen_eq {w : List β} (hw : w ≠ []) (hℓ : leadingRunLen w = w.length) :
    peel w = [⟨w, 0⟩] := by
  rw [peel]
  simp only [hw, ↓reduceDIte, hℓ]

/-- When `w` consists of exactly two adjacent runs (`leadingRunLen w < w.length` and
`leadingRunLen w + trailingRunLen w = w.length`), `peel w` emits the single terminal token
`(w, 0)`. -/
theorem peel_of_two_runs {w : List β} (hlt : leadingRunLen w < w.length)
    (hsum : leadingRunLen w + trailingRunLen w = w.length) :
    peel w = [⟨w, 0⟩] := by
  have hw : w ≠ [] := by intro h; subst h; simp at hlt
  have hne : leadingRunLen w ≠ w.length := Nat.ne_of_lt hlt
  have hge : leadingRunLen w + trailingRunLen w ≥ w.length := by omega
  rw [peel]
  simp only [hw, hne, hge, ↓reduceDIte]
  have hsplit : w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w) = w := by
    have heq : w.length - trailingRunLen w = leadingRunLen w := by omega
    rw [heq, List.take_append_drop]
  simp [hsplit]

/-- Recursive step equation of `peel` when a non-empty middle remains
(`leadingRunLen w + trailingRunLen w < w.length`). -/
theorem peel_of_three_or_more_runs {w : List β}
    (hlt : leadingRunLen w + trailingRunLen w < w.length) :
    peel w =
      ⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w), leadingRunLen w⟩ ::
      peel ((w.drop (leadingRunLen w)).take (w.length - leadingRunLen w - trailingRunLen w)) := by
  have hw : w ≠ [] := by intro h; subst h; simp at hlt
  have hℓlt : leadingRunLen w < w.length := by
    have hb := trailingRunLen_pos hw
    omega
  have hne : leadingRunLen w ≠ w.length := Nat.ne_of_lt hℓlt
  have hnotge : ¬ leadingRunLen w + trailingRunLen w ≥ w.length := by omega
  rw [peel]
  simp only [hw, hne, hnotge, ↓reduceDIte]

/-- `peel` on a non-empty list always produces a non-empty token sequence. -/
theorem peel_ne_nil {w : List β} (hw : w ≠ []) : peel w ≠ [] := by
  by_cases hℓ : leadingRunLen w = w.length
  · rw [peel_of_leadingRunLen_eq hw hℓ]
    simp
  · have hℓlt : leadingRunLen w < w.length :=
      Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
    have hle := leadingRunLen_add_trailingRunLen_le hℓlt
    by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
    · rw [peel_of_two_runs hℓlt hsum]
      simp
    · rw [peel_of_three_or_more_runs (by omega)]
      simp

/-- Mapping an injective function commutes with `peel`. -/
theorem peel_map_injective {γ : Type*} [DecidableEq γ] {f : β → γ}
    (hf : Function.Injective f) (w : List β) :
    peel (w.map f) = (peel w).map (BilateralToken.mapSymbols f) := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    by_cases hw : w = []
    · subst hw; simp
    · have hmw : w.map f ≠ [] := by simpa using hw
      have hL := leadingRunLen_map_injective hf w
      have hR := trailingRunLen_map_injective hf w
      by_cases hℓ : leadingRunLen w = w.length
      · rw [peel_of_leadingRunLen_eq hw hℓ,
          peel_of_leadingRunLen_eq hmw (by rw [hL, List.length_map, hℓ])]
        rfl
      · have hℓlt : leadingRunLen w < w.length :=
          Nat.lt_of_le_of_ne (leadingRunLen_le_length w) hℓ
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hsum : leadingRunLen w + trailingRunLen w = w.length
        · rw [peel_of_two_runs hℓlt hsum,
            peel_of_two_runs (by rw [hL, List.length_map]; exact hℓlt)
              (by rw [hL, hR, List.length_map]; exact hsum)]
          rfl
        · have hlt3 : leadingRunLen w + trailingRunLen w < w.length := by omega
          rw [peel_of_three_or_more_runs hlt3,
            peel_of_three_or_more_runs (by rw [hL, hR, List.length_map]; exact hlt3)]
          simp only [List.map_cons, BilateralToken.mapSymbols, hL, hR, List.length_map,
            List.map_take, List.map_drop, List.map_append]
          congr 1
          have hmid_lt :
              ((w.drop (leadingRunLen w)).take
                (w.length - leadingRunLen w - trailingRunLen w)).length < n := by
            have hpos := leadingRunLen_pos hw
            simp only [List.length_take, List.length_drop]
            omega
          rw [← List.map_drop, ← List.map_take]
          exact ih _ hmid_lt _ rfl

/-- `decompose` on the empty string produces the single terminal sentinel token `(@$, 0)`
(Remark 4.1, `rem:empty`). -/
@[simp]
theorem decompose_nil {α : Type*} [DecidableEq α] :
    decompose ([] : List α) = [BilateralToken.sentinelTerminal] := by
  unfold decompose
  have hL : leadingRunLen (sentinelWrap ([] : List α)) = 1 := leadingRunLen_sentinelWrap []
  have hR : trailingRunLen (sentinelWrap ([] : List α)) = 1 := trailingRunLen_sentinelWrap []
  have hlen : (sentinelWrap ([] : List α)).length = 2 := length_sentinelWrap []
  rw [peel_of_two_runs (by omega) (by omega)]
  rfl

/-- `decompose` on any non-empty string peels the sentinel token `(@$, 1)` followed by
`peel s` lifted into `SentinelChar α`. -/
theorem decompose_of_ne_nil {α : Type*} [DecidableEq α] {s : List α} (hs : s ≠ []) :
    decompose s =
      BilateralToken.sentinelNonTerminal ::
        (peel s).map (BilateralToken.mapSymbols SentinelChar.sym) := by
  unfold decompose
  have hlen : 0 < s.length := List.length_pos_of_ne_nil hs
  rw [peel_of_three_or_more_runs (by simp; omega)]
  have htake : (sentinelWrap s).take 1 = [.left] := by
    simp [sentinelWrap]
  have hdrop : (sentinelWrap s).drop ((sentinelWrap s).length - 1) = [.right] := by
    simp [sentinelWrap]
  have hmid : ((sentinelWrap s).drop 1).take ((sentinelWrap s).length - 1 - 1) =
      s.map SentinelChar.sym := by
    simp [sentinelWrap]
  rw [leadingRunLen_sentinelWrap, trailingRunLen_sentinelWrap, htake, hdrop, hmid,
    peel_map_injective (fun _ _ h => SentinelChar.sym.inj h)]
  rfl

/-- `decompose s` is always non-empty. -/
theorem decompose_ne_nil {α : Type*} [DecidableEq α] (s : List α) : decompose s ≠ [] :=
  peel_ne_nil (sentinelWrap_ne_nil s)

end PeelBasic

section NestBasic

variable {β : Type*}

@[simp]
theorem nest_nil : nest ([] : List (BilateralToken β)) = [] := rfl

@[simp]
theorem nest_singleton (τ : BilateralToken β) : nest [τ] = τ.symbols := rfl

theorem nest_cons_cons (τ₁ τ₂ : BilateralToken β) (rest : List (BilateralToken β)) :
    nest (τ₁ :: τ₂ :: rest) = τ₁.front ++ nest (τ₂ :: rest) ++ τ₁.back := rfl

/-- `nest` commutes with mapping symbol alphabets. -/
theorem nest_map {γ : Type*} (f : β → γ) (T : List (BilateralToken β)) :
    nest (T.map (BilateralToken.mapSymbols f)) = (nest T).map f := by
  induction T with
  | nil => rfl
  | cons τ rest ih =>
    cases rest with
    | nil => rfl
    | cons τ' rest' =>
      rw [List.map_cons, List.map_cons, nest_cons_cons, nest_cons_cons, ← List.map_cons, ih]
      simp only [BilateralToken.front, BilateralToken.back, BilateralToken.mapSymbols,
        List.map_take, List.map_drop, List.map_append]

end NestBasic

/-! ### Window-indexed peeling, active spans, and iterative formulation (Alg. 2 & Alg. 5) -/

/-- A half-open active span `[lo, hi)` of indices in a string. -/
@[ext]
structure Span where
  /-- Inclusive left endpoint `lo`. -/
  lo : ℕ
  /-- Exclusive right endpoint `hi`. -/
  hi : ℕ
  deriving DecidableEq, Repr

/-- Extract the half-open slice `w[lo..hi)` from a list `w`. -/
@[expose] def slice {β : Type*} (w : List β) (lo hi : ℕ) : List β :=
  (w.drop lo).take (hi - lo)

theorem length_slice {β : Type*} (w : List β) {lo hi : ℕ} (hhi : hi ≤ w.length) :
    (slice w lo hi).length = hi - lo := by
  simp only [slice, List.length_take, List.length_drop]
  omega

@[simp]
theorem slice_zero_length {β : Type*} (w : List β) :
    slice w 0 w.length = w := by
  simp [slice]

theorem slice_sub_slice {β : Type*} (w : List β) {lo hi a b : ℕ} :
    ((slice w lo hi).drop a).take (hi - lo - a - b) = slice w (lo + a) (hi - b) := by
  simp only [slice, List.drop_take, List.drop_drop, List.take_take]
  congr 1
  omega

/-- Window-indexed Algorithm 2 (`Peel(w, lo, hi)`): peels active window `[lo, hi)` of `w`
without allocating intermediate slices except for run inspection. -/
def peelWindow {β : Type*} [DecidableEq β] (w : List β) (lo hi : ℕ) (hhi : hi ≤ w.length) :
    List (BilateralToken β) :=
  if _ : hi ≤ lo then
    []
  else
    let sub := slice w lo hi
    let ℓ := leadingRunLen sub
    if _ : ℓ = hi - lo then
      [⟨sub, 0⟩]
    else
      let b := trailingRunLen sub
      let σ := sub.take ℓ ++ sub.drop (sub.length - b)
      if _ : lo + ℓ ≥ hi - b then
        [⟨σ, 0⟩]
      else
        ⟨σ, ℓ⟩ :: peelWindow w (lo + ℓ) (hi - b) (by omega)
termination_by hi - lo
decreasing_by
  have hsub_ne : slice w lo hi ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_slice w hhi] at hlen
    simp at hlen
    omega
  have hpos : 0 < leadingRunLen (slice w lo hi) := leadingRunLen_pos hsub_ne
  omega

/-- The window-indexed `peelWindow` matches `peel` on the extracted slice `w[lo..hi)`. -/
theorem peelWindow_eq_peel {β : Type*} [DecidableEq β] (w : List β) (lo hi : ℕ)
    (hhi : hi ≤ w.length) :
    peelWindow w lo hi hhi = peel (slice w lo hi) := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hge : hi ≤ lo
    · rw [peelWindow]
      simp only [hge, ↓reduceDIte]
      have hnil : slice w lo hi = [] := by
        have hlen : (slice w lo hi).length = hi - lo := length_slice w hhi
        have : hi - lo = 0 := by omega
        rw [this] at hlen
        exact List.eq_nil_of_length_eq_zero hlen
      rw [hnil, peel_nil]
    · have hsub_len : (slice w lo hi).length = hi - lo := length_slice w hhi
      have hsub_ne : slice w lo hi ≠ [] := by
        intro h; rw [h] at hsub_len; simp at hsub_len; omega
      by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
      · rw [peelWindow]
        simp only [hge, hℓ, ↓reduceDIte]
        rw [peel_of_leadingRunLen_eq hsub_ne (by rw [hsub_len]; exact hℓ)]
      · have hℓlt : leadingRunLen (slice w lo hi) < (slice w lo hi).length := by
          have := leadingRunLen_le_length (slice w lo hi)
          omega
        have hle := leadingRunLen_add_trailingRunLen_le hℓlt
        by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
        · rw [peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte]
          have hsum : leadingRunLen (slice w lo hi) + trailingRunLen (slice w lo hi) =
              (slice w lo hi).length := by omega
          rw [peel_of_two_runs hℓlt hsum]
          congr 2
          have hsub_eq : (slice w lo hi).length - trailingRunLen (slice w lo hi) =
              leadingRunLen (slice w lo hi) := by omega
          rw [hsub_eq, List.take_append_drop]
        · rw [peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte]
          have hlt3 : leadingRunLen (slice w lo hi) + trailingRunLen (slice w lo hi) <
              (slice w lo hi).length := by omega
          rw [peel_of_three_or_more_runs hlt3]
          congr 1
          have hpos : 0 < leadingRunLen (slice w lo hi) := leadingRunLen_pos hsub_ne
          have hrec := ih
            (hi - trailingRunLen (slice w lo hi) - (lo + leadingRunLen (slice w lo hi)))
            (by omega) (lo + leadingRunLen (slice w lo hi))
            (hi - trailingRunLen (slice w lo hi)) (by omega) rfl
          rw [hrec]
          congr 1
          rw [hsub_len]
          exact (slice_sub_slice w).symm

/-- Active spans `[lo_d, hi_d)` visited during window-indexed peeling of `w[lo..hi)`
(Proposition 4.4, `prop:nesting`). -/
def activeSpansAux {β : Type*} [DecidableEq β] (w : List β) (lo hi : ℕ)
    (hhi : hi ≤ w.length) : List Span :=
  if _ : hi ≤ lo then
    []
  else
    let sub := slice w lo hi
    let ℓ := leadingRunLen sub
    if _ : ℓ = hi - lo then
      [⟨lo, hi⟩]
    else
      let b := trailingRunLen sub
      if _ : lo + ℓ ≥ hi - b then
        [⟨lo, hi⟩]
      else
        ⟨lo, hi⟩ :: activeSpansAux w (lo + ℓ) (hi - b) (by omega)
termination_by hi - lo
decreasing_by
  have hsub_ne : slice w lo hi ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_slice w hhi] at hlen
    simp at hlen
    omega
  have hpos : 0 < leadingRunLen (slice w lo hi) := leadingRunLen_pos hsub_ne
  omega

/-- The sequence of active spans `[lo_0, hi_0), [lo_1, hi_1), ...` visited by
`Flashback-Decompose(s)` on `ŝ` (Proposition 4.4, `prop:nesting`). -/
def activeSpans {α : Type*} [DecidableEq α] (s : List α) : List Span :=
  activeSpansAux (sentinelWrap s) 0 (sentinelWrap s).length (Nat.le_refl _)

theorem activeSpans_eq {α : Type*} [DecidableEq α] (s : List α) :
    activeSpans s = activeSpansAux (sentinelWrap s) 0 (sentinelWrap s).length (Nat.le_refl _) := by
  unfold activeSpans
  rfl

theorem activeSpansAux_of_ge {β : Type*} [DecidableEq β] (w : List β) {lo hi : ℕ}
    (hhi : hi ≤ w.length) (hge : hi ≤ lo) :
    activeSpansAux w lo hi hhi = [] := by
  rw [activeSpansAux]
  simp only [hge, ↓reduceDIte]

theorem activeSpansAux_of_single {β : Type*} [DecidableEq β] (w : List β) {lo hi : ℕ}
    (hhi : hi ≤ w.length) (hlt : lo < hi) (hℓ : leadingRunLen (slice w lo hi) = hi - lo) :
    activeSpansAux w lo hi hhi = [⟨lo, hi⟩] := by
  have hnotge : ¬ hi ≤ lo := by omega
  rw [activeSpansAux]
  simp only [hnotge, hℓ, ↓reduceDIte]

theorem activeSpansAux_of_two {β : Type*} [DecidableEq β] (w : List β) {lo hi : ℕ}
    (hhi : hi ≤ w.length) (hlt : lo < hi) (hℓ : leadingRunLen (slice w lo hi) ≠ hi - lo)
    (hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)) :
    activeSpansAux w lo hi hhi = [⟨lo, hi⟩] := by
  have hnotge : ¬ hi ≤ lo := by omega
  rw [activeSpansAux]
  simp only [hnotge, hℓ, hmid, ↓reduceDIte]

theorem activeSpansAux_of_step {β : Type*} [DecidableEq β] (w : List β) {lo hi : ℕ}
    (hhi : hi ≤ w.length) (hlt : lo < hi) (hℓ : leadingRunLen (slice w lo hi) ≠ hi - lo)
    (hmid : lo + leadingRunLen (slice w lo hi) < hi - trailingRunLen (slice w lo hi)) :
    activeSpansAux w lo hi hhi =
      ⟨lo, hi⟩ :: activeSpansAux w (lo + leadingRunLen (slice w lo hi))
        (hi - trailingRunLen (slice w lo hi)) (by omega) := by
  have hnotge : ¬ hi ≤ lo := by omega
  have hnotmid : ¬ lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi) := by
    omega
  rw [activeSpansAux]
  simp only [hnotge, hℓ, hnotmid, ↓reduceDIte]

theorem length_activeSpansAux_eq_peelWindow {β : Type*} [DecidableEq β] (w : List β)
    (lo hi : ℕ) (hhi : hi ≤ w.length) :
    (activeSpansAux w lo hi hhi).length = (peelWindow w lo hi hhi).length := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind m ih =>
    by_cases hge : hi ≤ lo
    · rw [activeSpansAux_of_ge w hhi hge, peelWindow]
      simp only [hge, ↓reduceDIte]
      rfl
    · have hsub_len : (slice w lo hi).length = hi - lo := length_slice w hhi
      have hsub_ne : slice w lo hi ≠ [] := by
        intro h; rw [h] at hsub_len; simp at hsub_len; omega
      by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
      · rw [activeSpansAux_of_single w hhi (by omega) hℓ, peelWindow]
        simp only [hge, hℓ, ↓reduceDIte, List.length_singleton]
      · by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
        · rw [activeSpansAux_of_two w hhi (by omega) hℓ hmid, peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte, List.length_singleton]
        · rw [activeSpansAux_of_step w hhi (by omega) hℓ (by omega), peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte, List.length_cons]
          have hpos := leadingRunLen_pos hsub_ne
          congr 1
          exact ih _ (by omega) _ _ (by omega) rfl

/-- Tail-recursive loop body implementing Algorithm 5 (`Flashback-Decompose-Iterative`,
Appendix A.1, `alg:decompose_iter`). -/
def peelIterAux {β : Type*} [DecidableEq β] (w : List β) (lo hi : ℕ) (hhi : hi ≤ w.length)
    (acc : List (BilateralToken β)) : List (BilateralToken β) :=
  if _ : hi ≤ lo then
    acc
  else
    let sub := slice w lo hi
    let ℓ := leadingRunLen sub
    if _ : ℓ = hi - lo then
      acc ++ [⟨sub, 0⟩]
    else
      let b := trailingRunLen sub
      let σ := sub.take ℓ ++ sub.drop (sub.length - b)
      if _ : lo + ℓ ≥ hi - b then
        acc ++ [⟨σ, 0⟩]
      else
        peelIterAux w (lo + ℓ) (hi - b) (by omega) (acc ++ [⟨σ, ℓ⟩])
termination_by hi - lo
decreasing_by
  have hsub_ne : slice w lo hi ≠ [] := by
    intro h
    have hlen := congrArg List.length h
    rw [length_slice w hhi] at hlen
    simp at hlen
    omega
  have hpos : 0 < leadingRunLen (slice w lo hi) := leadingRunLen_pos hsub_ne
  omega

/-- Algorithm 5 (`Flashback-Decompose-Iterative`, Appendix A.1, `alg:decompose_iter`): iterative
formulation of Flashback decomposition using `O(1)` stack space. -/
def decomposeIter {α : Type*} [DecidableEq α] (s : List α) :
    List (BilateralToken (SentinelChar α)) :=
  peelIterAux (sentinelWrap s) 0 (sentinelWrap s).length (Nat.le_refl _) []

/-- `peelIterAux` appends `peelWindow` to its accumulator. -/
theorem peelIterAux_eq_append_peelWindow {β : Type*} [DecidableEq β] (w : List β)
    (lo hi : ℕ) (hhi : hi ≤ w.length) (acc : List (BilateralToken β)) :
    peelIterAux w lo hi hhi acc = acc ++ peelWindow w lo hi hhi := by
  induction hd : hi - lo using Nat.strong_induction_on generalizing lo hi acc with
  | ind d ih =>
    by_cases hge : hi ≤ lo
    · rw [peelIterAux, peelWindow]
      simp only [hge, ↓reduceDIte, List.append_nil]
    · have hsub_len : (slice w lo hi).length = hi - lo := length_slice w hhi
      have hsub_ne : slice w lo hi ≠ [] := by
        intro h; rw [h] at hsub_len; simp at hsub_len; omega
      by_cases hℓ : leadingRunLen (slice w lo hi) = hi - lo
      · rw [peelIterAux, peelWindow]
        simp only [hge, hℓ, ↓reduceDIte]
      · by_cases hmid : lo + leadingRunLen (slice w lo hi) ≥ hi - trailingRunLen (slice w lo hi)
        · rw [peelIterAux, peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte]
        · rw [peelIterAux, peelWindow]
          simp only [hge, hℓ, hmid, ↓reduceDIte]
          have hpos : 0 < leadingRunLen (slice w lo hi) := leadingRunLen_pos hsub_ne
          rw [ih (hi - trailingRunLen (slice w lo hi) - (lo + leadingRunLen (slice w lo hi)))
            (by omega) _ _ (by omega) _ rfl]
          simp [List.append_assoc]

/-- The iterative formulation (Algorithm 5, `alg:decompose_iter`) produces the exact same token
sequence as the recursive `decompose` (Algorithm 1). -/
theorem decomposeIter_eq_decompose {α : Type*} [DecidableEq α] (s : List α) :
    decomposeIter s = decompose s := by
  unfold decomposeIter decompose
  rw [peelIterAux_eq_append_peelWindow, List.nil_append, peelWindow_eq_peel]
  simp only [slice, List.drop_zero, Nat.sub_zero, List.take_length]

/-! ### Relational specification for Uniqueness (Theorem 4.3) -/

/-- Inductive relational specification of bilateral token sequences consistent with the
`Peel` decomposition rules (Theorem 4.3, `thm:uniqueness`). -/
inductive IsPeelDecomp {β : Type*} [DecidableEq β] : List β → List (BilateralToken β) → Prop
  /-- The empty span yields the empty token list. -/
  | nil : IsPeelDecomp [] []
  /-- A single constant run yields one terminal token `(w, 0)`. -/
  | singleRun (w : List β) (hw : w ≠ []) (hℓ : leadingRunLen w = w.length) :
      IsPeelDecomp w [⟨w, 0⟩]
  /-- Two adjacent runs covering the entire span yield one terminal token `(σ, 0)`. -/
  | twoRuns (w : List β) (hlt : leadingRunLen w < w.length)
      (hcov : leadingRunLen w + trailingRunLen w ≥ w.length) :
      IsPeelDecomp w [⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w), 0⟩]
  /-- A span with a non-empty middle emits `(σ, ℓ)` and recurses on the middle span. -/
  | step (w : List β) (hlt : leadingRunLen w + trailingRunLen w < w.length)
      {rest : List (BilateralToken β)}
      (hrest : IsPeelDecomp
        ((w.drop (leadingRunLen w)).take (w.length - leadingRunLen w - trailingRunLen w)) rest) :
      IsPeelDecomp w
        (⟨w.take (leadingRunLen w) ++ w.drop (w.length - trailingRunLen w), leadingRunLen w⟩ ::
          rest)

/-- A bilateral token sequence `T` is consistent with the Flashback decomposition rules for `s`
iff `IsPeelDecomp (sentinelWrap s) T` (Theorem 4.3, `thm:uniqueness`). -/
@[expose] def IsFlashbackDecomp {α : Type*} [DecidableEq α] (s : List α)
    (T : List (BilateralToken (SentinelChar α))) : Prop :=
  IsPeelDecomp (sentinelWrap s) T

/-! ### Peeling kernel (Definition 6.6) -/

/-- The peeling kernel `𝒦(s) = σ_{k-1}`: the terminal token's symbol string in `decompose s`
(Definition 6.6, `def:kernel`). -/
def peelingKernel {α : Type*} [DecidableEq α] (s : List α) : List (SentinelChar α) :=
  match (decompose s).getLast? with
  | some τ => τ.symbols
  | none => []

/-- The content peeling kernel over the base alphabet `α`, defined as the terminal token's symbol
string of `peel s` (agrees with `peelingKernel s` via `List.map SentinelChar.sym` for all
non-empty `s`). -/
def contentKernel {α : Type*} [DecidableEq α] (s : List α) : List α :=
  match (peel s).getLast? with
  | some τ => τ.symbols
  | none => []

/-- `peelingKernel s` equals the symbol string of the last token of `decompose s`. -/
theorem peelingKernel_eq_getElem_last {α : Type*} [DecidableEq α] (s : List α) :
    peelingKernel s =
      ((decompose s)[(decompose s).length - 1]'(by
        have := List.length_pos_of_ne_nil (decompose_ne_nil s); omega)).symbols := by
  unfold peelingKernel
  rw [List.getLast?_eq_some_getLast (decompose_ne_nil s), List.getLast_eq_getElem]

/-- For every non-empty string `s`, `peelingKernel s` equals `contentKernel s` lifted to
`SentinelChar α`. -/
theorem peelingKernel_eq_map_contentKernel {α : Type*} [DecidableEq α] {s : List α}
    (hs : s ≠ []) :
    peelingKernel s = (contentKernel s).map SentinelChar.sym := by
  unfold peelingKernel contentKernel
  rw [decompose_of_ne_nil hs]
  have hne : peel s ≠ [] := peel_ne_nil hs
  have hmap_ne : (peel s).map (BilateralToken.mapSymbols SentinelChar.sym) ≠ [] := by
    simpa using hne
  rw [List.getLast?_cons_of_ne_nil hmap_ne, List.getLast?_map]
  cases hlast : (peel s).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hlast) hne
  | some τ => rfl

/-! ### Worked example (`CASSAYFF`, Section 3.3, `sec:examples`) -/

/-- The worked example string `CASSAYFF` from Section 3.3 (`sec:examples`). -/
@[expose] def cassayff : List Char := ['C', 'A', 'S', 'S', 'A', 'Y', 'F', 'F']

/-- Explicit Flashback decomposition of `CASSAYFF`:
`[(@$, 1), (CFF, 1), (AY, 1), (SSA, 0)]` (Section 3.3, `sec:examples`). -/
theorem decompose_cassayff :
    decompose cassayff =
      [ ⟨[.left, .right], 1⟩,
        ⟨[.sym 'C', .sym 'F', .sym 'F'], 1⟩,
        ⟨[.sym 'A', .sym 'Y'], 1⟩,
        ⟨[.sym 'S', .sym 'S', .sym 'A'], 0⟩ ] := by
  have h1 : peel ['S', 'S', 'A'] = [⟨['S', 'S', 'A'], 0⟩] :=
    peel_of_two_runs (by decide) (by decide)
  have h2 : peel ['A', 'S', 'S', 'A', 'Y'] =
      [⟨['A', 'Y'], 1⟩, ⟨['S', 'S', 'A'], 0⟩] := by
    rw [peel_of_three_or_more_runs (by decide)]
    exact congrArg (⟨['A', 'Y'], 1⟩ :: ·) h1
  have h3 : peel cassayff =
      [⟨['C', 'F', 'F'], 1⟩, ⟨['A', 'Y'], 1⟩, ⟨['S', 'S', 'A'], 0⟩] := by
    rw [peel_of_three_or_more_runs (by decide)]
    exact congrArg (⟨['C', 'F', 'F'], 1⟩ :: ·) h2
  rw [decompose_of_ne_nil (by decide), h3]
  rfl

/-- Explicit Flashback reconstruction of `CASSAYFF` recovers the original string
(Section 3.3, `sec:examples`). -/
theorem reverse_decompose_cassayff : reverse (decompose cassayff) = cassayff := by
  rw [decompose_cassayff]
  decide

end Papers.arxiv_2604_26190

end
