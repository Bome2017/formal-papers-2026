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

public import Papers.arxiv_2604_26190.Correctness
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.List.Chain

import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Flashback: Run-Length Encoding and the Run-Pairing Theorem

This module formalizes Section 6.1 (`def:rle`, `thm:run_pairing`, and the immediate consequences
on reversal, uniform run-length dilation, and tandem repetition) of Thomas Konstantinovsky and
Gur Yaari, *Flashback: A Reversible Bilateral Run-Peeling Decomposition of Strings*
(`arXiv:2604.26190`).

## Main definitions

- `Run`, `rle`, `expandRle`, `IsValidRle`, `numRuns`: maximal runs and run-length encoding
  `s = a₁^{m₁} ⋯ a_r^{m_r}` (Definition 6.1, `def:rle`).
- `pairRuns`: exact bilateral pairing of an RLE list into bilateral tokens.
- `swapToken`, `dilate`, `dilateToken`, `tandemRepeat`: token swap, uniform run-length dilation
  morphism `h_c(a) = a^c`, and `m`-fold tandem repetition `w^m`.

## Main results

- `isValidRle_and_expandRle_iff`: existence and uniqueness of the run-length encoding
  (Definition 6.1, `def:rle`).
- `length_peel_eq_ceil_half_numRuns`, `length_decompose_eq_one_add_ceil_half_numRuns`,
  `decompose_content_token_eq`, `decompose_terminal_token_odd`, `decompose_terminal_token_even`:
  **Theorem 6.2 (Run-pairing theorem, `thm:run_pairing`)** — exact token count `k = 1 + ⌈r/2⌉`,
  content-token run pairing `τ_j = (a_j^{m_j} · a_{r+1-j}^{m_{r+1-j}}, m_j)`, and terminal-token
  formula for odd and even `r`.
- `length_decompose_le_ceil_half_length`, `run_pairing_bound_equality_counterexample`,
  `length_decompose_eq_upper_bound_iff`: upper bound `k ≤ ⌈n/2⌉ + 1`, compiling counterexample to
  the literal equality-iff claim (`main.tex:628-629`) at even `n`, and sharp repaired
  characterization `k = ⌈n/2⌉ + 1 ↔ r = n ∨ (Even n ∧ r = n - 1)`.
- `length_decompose_reverse`, `decompose_reverse_content`, `peelingKernel_reverse`,
  `peel_dilate`, `decompose_dilate`, `numRuns_tandemRepeat`, `decompose_tandemRepeat_periodic`:
  the three immediate consequences of Theorem 6.2 (`main.tex:729-740`).
-/

public section

namespace Papers.arxiv_2604_26190

/-! ### Definition 6.1: Maximal Runs and Run-Length Encoding (`def:rle`) -/

/-- A single maximal constant run `a^m` consisting of a symbol `a` and multiplicity `m`
(Definition 6.1, `def:rle`). -/
@[ext]
structure Run (α : Type*) where
  /-- The repeated symbol of the run. -/
  symbol : α
  /-- The length (multiplicity) of the run. -/
  len : ℕ
  deriving DecidableEq, Repr

/-- Run-length encoding (RLE) of a string `s : List α`, collapsing consecutive identical
characters into runs `(a, m)` (Definition 6.1, `def:rle`). -/
@[expose] def rle {α : Type*} [DecidableEq α] : List α → List (Run α)
  | [] => []
  | a :: t =>
    match rle t with
    | [] => [⟨a, 1⟩]
    | r :: rest =>
      if r.symbol = a then ⟨a, r.len + 1⟩ :: rest
      else ⟨a, 1⟩ :: r :: rest

/-- Expand a run-length encoding `[(a₁, m₁), ..., (a_r, m_r)]` back into the string
`a₁^{m₁} ⋯ a_r^{m_r}` (Definition 6.1, `def:rle`). -/
@[expose] def expandRle {α : Type*} (R : List (Run α)) : List α :=
  R.flatMap fun r => List.replicate r.len r.symbol

/-- Validity predicate for a run-length encoding: every run has positive length `m_i ≥ 1` and
consecutive runs have distinct symbols `a_i ≠ a_{i+1}` (Definition 6.1, `def:rle`). -/
@[expose] def IsValidRle {α : Type*} (R : List (Run α)) : Prop :=
  (∀ r ∈ R, 1 ≤ r.len) ∧ R.IsChain fun r₁ r₂ => r₁.symbol ≠ r₂.symbol

/-- The number of maximal runs `r(s)` of a string `s` (Definition 6.1, `def:rle`). -/
@[expose] def numRuns {α : Type*} [DecidableEq α] (s : List α) : ℕ :=
  (rle s).length

theorem numRuns_eq_length_rle {α : Type*} [DecidableEq α] (s : List α) :
    numRuns s = (rle s).length := rfl

theorem rle_cons_eq {α : Type*} [DecidableEq α] (a : α) (t : List α) :
    rle (a :: t) =
      match rle t with
      | [] => [⟨a, 1⟩]
      | r :: rest =>
        if r.symbol = a then ⟨a, r.len + 1⟩ :: rest
        else ⟨a, 1⟩ :: r :: rest := rfl

section RleBasicNoDec

variable {α : Type*}

@[simp]
theorem expandRle_nil : expandRle ([] : List (Run α)) = [] := rfl

@[simp]
theorem expandRle_cons (r : Run α) (R : List (Run α)) :
    expandRle (r :: R) = List.replicate r.len r.symbol ++ expandRle R := rfl

@[simp]
theorem expandRle_append (R₁ R₂ : List (Run α)) :
    expandRle (R₁ ++ R₂) = expandRle R₁ ++ expandRle R₂ :=
  List.flatMap_append

/-- Total length of an expanded RLE equals the sum of run lengths. -/
theorem length_expandRle (R : List (Run α)) :
    (expandRle R).length = (R.map Run.len).sum := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    simp only [expandRle_cons, List.length_append, List.length_replicate, List.map_cons,
      List.sum_cons, ih]

/-- Every valid RLE expands to a list of length at least its number of runs. -/
theorem length_le_length_expandRle {R : List (Run α)} (hR : IsValidRle R) :
    R.length ≤ (expandRle R).length := by
  induction R with
  | nil => simp
  | cons r rest ih =>
    have h1 : 1 ≤ r.len := hR.1 r (by simp)
    have hrest : IsValidRle rest :=
      ⟨fun x hx => hR.1 x (List.mem_cons_of_mem _ hx), hR.2.tail⟩
    have := ih hrest
    simp only [expandRle_cons, List.length_append, List.length_replicate, List.length_cons]
    omega

/-- Reversing a valid RLE preserves validity. -/
theorem isValidRle_reverse {R : List (Run α)} (hR : IsValidRle R) :
    IsValidRle R.reverse := by
  refine ⟨fun r hr => hR.1 r (List.mem_reverse.mp hr), ?_⟩
  exact List.isChain_reverse.mpr (hR.2.imp fun _ _ h => Ne.symm h)

/-- Expanding a reversed RLE equals reversing the expanded string. -/
theorem expandRle_reverse (R : List (Run α)) :
    expandRle R.reverse = (expandRle R).reverse := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.reverse_cons, expandRle_append, expandRle_cons, expandRle_nil, List.append_nil,
      List.reverse_append, List.reverse_replicate, ih]

/-- Prefixes of a valid RLE remain valid RLEs. -/
theorem isValidRle_of_append_left {R₁ R₂ : List (Run α)} (h : IsValidRle (R₁ ++ R₂)) :
    IsValidRle R₁ :=
  ⟨fun r hr => h.1 r (List.mem_append_left R₂ hr), (List.isChain_append.mp h.2).1⟩

/-- Suffixes of a valid RLE remain valid RLEs. -/
theorem isValidRle_of_append_right {R₁ R₂ : List (Run α)} (h : IsValidRle (R₁ ++ R₂)) :
    IsValidRle R₂ :=
  ⟨fun r hr => h.1 r (List.mem_append_right R₁ hr), (List.isChain_append.mp h.2).2.1⟩

/-- Concatenating two valid RLEs whose boundary symbols differ produces a valid RLE. -/
theorem isValidRle_append {R₁ R₂ : List (Run α)} (h₁ : IsValidRle R₁) (h₂ : IsValidRle R₂)
    (hb : ∀ r₁ ∈ R₁.getLast?, ∀ r₂ ∈ R₂.head?, r₁.symbol ≠ r₂.symbol) :
    IsValidRle (R₁ ++ R₂) := by
  refine ⟨?_, List.isChain_append.mpr ⟨h₁.2, h₂.2, hb⟩⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · exact h₁.1 r h
  · exact h₂.1 r h

/-- Repeating a valid RLE `R` whose first and last symbols differ yields a valid RLE. -/
theorem isValidRle_replicate_flatten {R : List (Run α)} (hR : IsValidRle R)
    (hdiff : ∀ r₁ ∈ R.head?, ∀ r₂ ∈ R.getLast?, r₁.symbol ≠ r₂.symbol) (m : ℕ) :
    IsValidRle (List.replicate m R).flatten := by
  induction m with
  | zero => exact ⟨by simp, List.IsChain.nil⟩
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons]
    cases k with
    | zero => simpa using hR
    | succ j =>
      apply isValidRle_append hR ih
      intro r₁ hr₁ r₂ hr₂
      have hhead : ((List.replicate (j + 1) R).flatten).head? = R.head? := by
        cases hRnil : R with
        | nil => simp
        | cons x xs => simp
      rw [hhead] at hr₂
      exact Ne.symm (hdiff r₂ hr₂ r₁ hr₁)

end RleBasicNoDec

section RleAPI

variable {α : Type*} [DecidableEq α]

@[simp]
theorem rle_nil : rle ([] : List α) = [] := rfl

@[simp]
theorem rle_singleton (a : α) : rle [a] = [⟨a, 1⟩] := rfl

@[simp]
theorem numRuns_nil : numRuns ([] : List α) = 0 := rfl

@[simp]
theorem numRuns_singleton (a : α) : numRuns [a] = 1 := rfl

/-- Every run of `rle s` has positive length and adjacent runs have distinct symbols. -/
theorem isValidRle_rle (s : List α) : IsValidRle (rle s) := by
  induction s with
  | nil => exact ⟨by simp, List.IsChain.nil⟩
  | cons a t ih =>
    rcases ih with ⟨hpos, hchain⟩
    simp only [rle]
    cases hr : rle t with
    | nil => exact ⟨by simp, List.IsChain.singleton _⟩
    | cons r rest =>
      rw [hr] at hpos hchain
      dsimp only
      split_ifs with hsym
      · refine ⟨?_, ?_⟩
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hx
          · dsimp only; omega
          · exact hpos x (List.mem_cons_of_mem _ hx)
        · cases rest with
          | nil => exact List.IsChain.singleton _
          | cons r₂ rest' =>
            rw [List.isChain_cons_cons] at hchain ⊢
            exact ⟨by simpa [hsym] using hchain.1, hchain.2⟩
      · refine ⟨?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_refl 1
          · exact hpos x hx
        · rw [List.isChain_cons_cons]
          exact ⟨Ne.symm hsym, hchain⟩

/-- Expanding `rle s` recovers `s`. -/
@[simp]
theorem expandRle_rle (s : List α) : expandRle (rle s) = s := by
  induction s with
  | nil => rfl
  | cons a t ih =>
    simp only [rle]
    cases hr : rle t with
    | nil =>
      rw [hr] at ih
      simp only [expandRle_cons, List.replicate_one, expandRle_nil, List.append_nil,
        List.cons.injEq, List.nil_eq, true_and] at ih ⊢
      exact ih
    | cons r rest =>
      rw [hr] at ih
      dsimp only
      split_ifs with hsym
      · simp only [expandRle_cons, List.replicate_succ, List.cons_append]
        congr 1
        simpa [expandRle_cons, hsym] using ih
      · simp only [expandRle_cons, List.replicate_one, List.singleton_append]
        congr 1

/-- The head symbol of `rle (a :: t)` is always `a`. -/
theorem rle_cons_head_symbol (a : α) (t : List α) :
    ∃ m rest, rle (a :: t) = ⟨a, m⟩ :: rest ∧ 1 ≤ m := by
  simp only [rle]
  cases hr : rle t with
  | nil => exact ⟨1, [], rfl, Nat.le_refl 1⟩
  | cons r rest =>
    dsimp only
    split_ifs with hsym
    · exact ⟨r.len + 1, rest, rfl, by omega⟩
    · exact ⟨1, r :: rest, rfl, Nat.le_refl 1⟩

/-- Prepending `m` copies of `a` (`m ≥ 1`) to a list whose RLE does not start with `a`
prepends the single run `⟨a, m⟩` to the RLE. -/
theorem rle_replicate_append {m : ℕ} (hm : 1 ≤ m) (a : α) {t : List α}
    (hhead : ∀ r, (rle t).head? = some r → r.symbol ≠ a) :
    rle (List.replicate m a ++ t) = ⟨a, m⟩ :: rle t := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simp only [Nat.zero_add, List.replicate_one, List.singleton_append, rle]
      cases hr : rle t with
      | nil => rfl
      | cons r rest =>
        have hne : r.symbol ≠ a := hhead r (by simp [hr])
        simp only [hne, ↓reduceIte]
    | succ j =>
      have ih' := ih (by omega)
      rw [List.replicate_succ, List.cons_append, rle, ih']
      simp only [↓reduceIte]

/-- Taking the RLE of an expanded valid RLE recovers the original RLE. -/
theorem rle_expandRle {R : List (Run α)} (hR : IsValidRle R) :
    rle (expandRle R) = R := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    rcases hR with ⟨hpos, hchain⟩
    have hrest : IsValidRle rest :=
      ⟨fun x hx => hpos x (List.mem_cons_of_mem _ hx), hchain.tail⟩
    have ih' := ih hrest
    rw [expandRle_cons, rle_replicate_append (hpos r (by simp)) r.symbol]
    · rw [ih']
    · intro r' hr'
      rw [ih'] at hr'
      cases rest with
      | nil => simp at hr'
      | cons r₂ rest' =>
        simp only [List.head?_cons, Option.some.injEq] at hr'
        subst hr'
        rw [List.isChain_cons_cons] at hchain
        exact Ne.symm hchain.1

/-- **Definition 6.1 (Uniqueness of RLE, `def:rle`)**: a list of runs `R` is valid and expands
to `s` if and only if `R = rle s`. -/
theorem isValidRle_and_expandRle_iff {R : List (Run α)} {s : List α} :
    IsValidRle R ∧ expandRle R = s ↔ R = rle s := by
  constructor
  · rintro ⟨hvalid, hexp⟩
    rw [← hexp, rle_expandRle hvalid]
  · rintro rfl
    exact ⟨isValidRle_rle s, expandRle_rle s⟩

/-- `rle s` is empty if and only if `s` is empty. -/
theorem rle_eq_nil_iff {s : List α} : rle s = [] ↔ s = [] := by
  constructor
  · intro h
    have := expandRle_rle s
    rw [h, expandRle_nil] at this
    exact this.symm
  · rintro rfl; rfl

/-- `numRuns s = 0` if and only if `s = []`. -/
theorem numRuns_eq_zero_iff {s : List α} : numRuns s = 0 ↔ s = [] := by
  simp only [numRuns, List.length_eq_zero_iff, rle_eq_nil_iff]

/-- Every non-empty string has at least one run. -/
theorem numRuns_pos {s : List α} (hs : s ≠ []) : 0 < numRuns s := by
  have : numRuns s ≠ 0 := mt numRuns_eq_zero_iff.mp hs
  omega

/-- The number of runs of `s` never exceeds the length of `s`. -/
theorem numRuns_le_length (s : List α) : numRuns s ≤ s.length := by
  have h := length_le_length_expandRle (isValidRle_rle s)
  simpa [numRuns] using h

/-- `numRuns s = s.length` if and only if every run of `s` has length `1`. -/
theorem numRuns_eq_length_iff (s : List α) :
    numRuns s = s.length ↔ ∀ r ∈ rle s, r.len = 1 := by
  have hsum : (expandRle (rle s)).length = ((rle s).map Run.len).sum := length_expandRle (rle s)
  rw [expandRle_rle] at hsum
  have hvalid := (isValidRle_rle s).1
  unfold numRuns
  have hgen : ∀ (R : List (Run α)), (∀ r ∈ R, 1 ≤ r.len) →
      (R.length = (R.map Run.len).sum ↔ ∀ r ∈ R, r.len = 1) := by
    intro R hpos
    induction R with
    | nil => simp
    | cons r rest ih =>
      have hr : 1 ≤ r.len := hpos r (by simp)
      have hrest : ∀ x ∈ rest, 1 ≤ x.len := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      have hle : rest.length ≤ (rest.map Run.len).sum := by
        have h' : ∀ (L : List (Run α)), (∀ x ∈ L, 1 ≤ x.len) →
            L.length ≤ (L.map Run.len).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons y ys ihy =>
            have hy := hL y (by simp)
            have hys := ihy (fun z hz => hL z (List.mem_cons_of_mem _ hz))
            simp only [List.length_cons, List.map_cons, List.sum_cons]
            omega
        exact h' rest hrest
      simp only [List.length_cons, List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
      rw [← ih hrest]
      omega
  rw [hsum]
  exact hgen (rle s) hvalid

/-- The RLE of a reversed string is the reversed RLE. -/
theorem rle_reverse (s : List α) : rle s.reverse = (rle s).reverse := by
  have hvalid : IsValidRle (rle s).reverse := isValidRle_reverse (isValidRle_rle s)
  have hexp : expandRle (rle s).reverse = s.reverse := by
    rw [expandRle_reverse, expandRle_rle]
  exact (isValidRle_and_expandRle_iff.mp ⟨hvalid, hexp⟩).symm

/-- Reversing a string preserves its number of runs. -/
@[simp]
theorem numRuns_reverse (s : List α) : numRuns s.reverse = numRuns s := by
  simp [numRuns, rle_reverse]

/-- Leading run length of the expansion of a non-empty valid RLE `r :: rest` is `r.len`. -/
theorem leadingRunLen_expandRle_cons {r : Run α} {rest : List (Run α)}
    (hvalid : IsValidRle (r :: rest)) :
    leadingRunLen (expandRle (r :: rest)) = r.len := by
  rw [expandRle_cons]
  apply leadingRunLen_replicate_append (by have := hvalid.1 r (by simp); omega) r.symbol
  intro b hb
  cases rest with
  | nil => simp at hb
  | cons r₂ rest' =>
    have hr₂ : 1 ≤ r₂.len := hvalid.1 r₂ (by simp)
    have hne : r.symbol ≠ r₂.symbol := (List.isChain_cons_cons.mp hvalid.2).1
    cases hlen : r₂.len with
    | zero => omega
    | succ k =>
      simp only [expandRle_cons, hlen, List.replicate_succ, List.cons_append,
        List.head?_cons, Option.some.injEq] at hb
      subst hb
      exact Ne.symm hne

/-- Trailing run length of the expansion of a non-empty valid RLE `pre ++ [r]` is `r.len`. -/
theorem trailingRunLen_expandRle_concat {pre : List (Run α)} {r : Run α}
    (hvalid : IsValidRle (pre ++ [r])) :
    trailingRunLen (expandRle (pre ++ [r])) = r.len := by
  rw [← leadingRunLen_reverse, ← expandRle_reverse]
  have hrev : (pre ++ [r]).reverse = r :: pre.reverse := by simp
  rw [hrev]
  exact leadingRunLen_expandRle_cons (hrev ▸ isValidRle_reverse hvalid)

/-- Peeling a 1-run valid RLE `[r]` produces `[⟨r.symbol^{r.len}, 0⟩]`. -/
theorem peel_expandRle_singleton {r : Run α} (hvalid : IsValidRle [r]) :
    peel (expandRle [r]) = [⟨List.replicate r.len r.symbol, 0⟩] := by
  have hpos : 1 ≤ r.len := hvalid.1 r (by simp)
  have hexp : expandRle [r] = List.replicate r.len r.symbol := by simp [expandRle]
  rw [hexp, peel_of_leadingRunLen_eq]
  · intro h
    have hl := congrArg List.length h
    simp at hl
    omega
  · simp

/-- Peeling a 2-run valid RLE `[r₁, r₂]` produces
`[⟨r₁.symbol^{r₁.len} · r₂.symbol^{r₂.len}, 0⟩]`. -/
theorem peel_expandRle_pair {r₁ r₂ : Run α} (hvalid : IsValidRle [r₁, r₂]) :
    peel (expandRle [r₁, r₂]) =
      [⟨List.replicate r₁.len r₁.symbol ++ List.replicate r₂.len r₂.symbol, 0⟩] := by
  have h1 : 1 ≤ r₁.len := hvalid.1 r₁ (by simp)
  have h2 : 1 ≤ r₂.len := hvalid.1 r₂ (by simp)
  have hL : leadingRunLen (expandRle [r₁, r₂]) = r₁.len := leadingRunLen_expandRle_cons hvalid
  have hR : trailingRunLen (expandRle [r₁, r₂]) = r₂.len :=
    trailingRunLen_expandRle_concat (pre := [r₁]) (r := r₂) hvalid
  have hlen : (expandRle [r₁, r₂]).length = r₁.len + r₂.len := by
    simp [expandRle]
  rw [peel_of_two_runs (by omega) (by omega)]
  simp [expandRle]

/-- Peeling a valid RLE `r₁ :: mid ++ [r₂]` with `mid ≠ []` peels `r₁` and `r₂` as one content
token and recurses on `expandRle mid`. -/
theorem peel_expandRle_cons_concat {r₁ r₂ : Run α} {mid : List (Run α)}
    (hmid : mid ≠ []) (hvalid : IsValidRle (r₁ :: mid ++ [r₂])) :
    peel (expandRle (r₁ :: mid ++ [r₂])) =
      ⟨List.replicate r₁.len r₁.symbol ++ List.replicate r₂.len r₂.symbol, r₁.len⟩ ::
        peel (expandRle mid) := by
  have h1 : 1 ≤ r₁.len := hvalid.1 r₁ (by simp)
  have h2 : 1 ≤ r₂.len := hvalid.1 r₂ (by simp)
  have hmid_valid : IsValidRle mid := by
    have h1' : IsValidRle (r₁ :: mid) := isValidRle_of_append_left (R₁ := r₁ :: mid) (R₂ := [r₂])
      (by simpa [List.cons_append] using hvalid)
    exact ⟨fun x hx => h1'.1 x (List.mem_cons_of_mem _ hx), h1'.2.tail⟩
  have hmid_len_pos : 0 < (expandRle mid).length := by
    have hle := length_le_length_expandRle hmid_valid
    have hmpos : 0 < mid.length := List.length_pos_of_ne_nil hmid
    omega
  have hL : leadingRunLen (expandRle (r₁ :: mid ++ [r₂])) = r₁.len :=
    leadingRunLen_expandRle_cons (by simpa [List.cons_append] using hvalid)
  have hR : trailingRunLen (expandRle (r₁ :: mid ++ [r₂])) = r₂.len :=
    trailingRunLen_expandRle_concat (pre := r₁ :: mid) (r := r₂)
      (by simpa [List.cons_append] using hvalid)
  have hexp : expandRle (r₁ :: mid ++ [r₂]) =
      List.replicate r₁.len r₁.symbol ++ expandRle mid ++ List.replicate r₂.len r₂.symbol := by
    simp [expandRle, List.append_assoc]
  have hlen : (expandRle (r₁ :: mid ++ [r₂])).length =
      r₁.len + (expandRle mid).length + r₂.len := by
    rw [hexp]
    simp [Nat.add_assoc]
  rw [peel_of_three_or_more_runs (by omega)]
  rw [hL, hR, hlen, hexp]
  have htake : (List.replicate r₁.len r₁.symbol ++ expandRle mid ++
      List.replicate r₂.len r₂.symbol).take r₁.len = List.replicate r₁.len r₁.symbol := by
    rw [List.append_assoc, List.take_append_of_le_length (by simp)]
    simp
  have hdrop : (List.replicate r₁.len r₁.symbol ++ expandRle mid ++
      List.replicate r₂.len r₂.symbol).drop (r₁.len + (expandRle mid).length + r₂.len - r₂.len) =
      List.replicate r₂.len r₂.symbol := by
    have hsub : r₁.len + (expandRle mid).length + r₂.len - r₂.len =
        (List.replicate r₁.len r₁.symbol ++ expandRle mid).length := by
      simp
    rw [hsub, List.drop_left]
  have hmid_slice : ((List.replicate r₁.len r₁.symbol ++ expandRle mid ++
      List.replicate r₂.len r₂.symbol).drop r₁.len).take
      (r₁.len + (expandRle mid).length + r₂.len - r₁.len - r₂.len) = expandRle mid := by
    rw [List.append_assoc, List.drop_left' (by simp)]
    have hsub : r₁.len + (expandRle mid).length + r₂.len - r₁.len - r₂.len =
        (expandRle mid).length := by omega
    rw [hsub, List.take_left]
  rw [htake, hdrop, hmid_slice]

end RleAPI

/-! ### Theorem 6.2: Run-Pairing Theorem (`thm:run_pairing`) -/

section PairRunsNoDec

variable {α : Type*}

/-- Exact bilateral run-pairing function on an RLE list `R`: pairs outermost runs `(r₁, r₂)`
into content tokens and turns the middle `1` or `2` runs into the terminal token. -/
@[expose] def pairRuns : List (Run α) → List (BilateralToken α)
  | [] => []
  | [r] => [⟨List.replicate r.len r.symbol, 0⟩]
  | [r₁, r₂] => [⟨List.replicate r₁.len r₁.symbol ++ List.replicate r₂.len r₂.symbol, 0⟩]
  | r₁ :: r₂ :: r₃ :: rest =>
    let mid := (r₂ :: r₃ :: rest).dropLast
    let last := (r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)
    ⟨List.replicate r₁.len r₁.symbol ++ List.replicate last.len last.symbol, r₁.len⟩ ::
      pairRuns mid
termination_by R => R.length
decreasing_by
  simp

@[simp]
theorem pairRuns_nil : pairRuns ([] : List (Run α)) = [] := by
  rw [pairRuns]

@[simp]
theorem pairRuns_singleton (r : Run α) :
    pairRuns [r] = [⟨List.replicate r.len r.symbol, 0⟩] := by
  rw [pairRuns]

@[simp]
theorem pairRuns_pair (r₁ r₂ : Run α) :
    pairRuns [r₁, r₂] =
      [⟨List.replicate r₁.len r₁.symbol ++ List.replicate r₂.len r₂.symbol, 0⟩] := by
  rw [pairRuns]

theorem pairRuns_cons_cons_cons (r₁ r₂ r₃ : Run α) (rest : List (Run α)) :
    pairRuns (r₁ :: r₂ :: r₃ :: rest) =
      ⟨List.replicate r₁.len r₁.symbol ++
        List.replicate ((r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)).len
          ((r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)).symbol, r₁.len⟩ ::
      pairRuns (r₂ :: r₃ :: rest).dropLast := by
  rw [pairRuns]

/-- `pairRuns R` has length `⌈R.length / 2⌉ = (R.length + 1) / 2`. -/
theorem length_pairRuns (R : List (Run α)) :
    (pairRuns R).length = (R.length + 1) / 2 := by
  suffices ∀ n (R : List (Run α)), R.length = n → (pairRuns R).length = (R.length + 1) / 2 from
    this R.length R rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hlen
    match R with
    | [] => simp
    | [_] => simp
    | [_, _] => simp
    | r₁ :: r₂ :: r₃ :: rest =>
      rw [pairRuns_cons_cons_cons, List.length_cons]
      have hmid_lt : (r₂ :: r₃ :: rest).dropLast.length < n := by
        rw [← hlen]; simp
      rw [ih _ hmid_lt _ rfl]
      simp only [List.length_dropLast, List.length_cons]
      omega

/-- Index-by-index characterization of non-terminal tokens of `pairRuns R`:
for `i + 1 < (R.length + 1) / 2`, `(pairRuns R)[i]` pairs `R[i]` with `R[R.length - 1 - i]`. -/
theorem pairRuns_getElem_of_lt_last (R : List (Run α)) {i : ℕ}
    (hi : i + 1 < (R.length + 1) / 2) :
    (pairRuns R)[i]'(by rw [length_pairRuns]; omega) =
      ⟨List.replicate (R[i]'(by omega)).len (R[i]'(by omega)).symbol ++
        List.replicate (R[R.length - 1 - i]'(by omega)).len
          (R[R.length - 1 - i]'(by omega)).symbol,
        (R[i]'(by omega)).len⟩ := by
  suffices ∀ n (R : List (Run α)) (i : ℕ), R.length = n → (hi : i + 1 < (R.length + 1) / 2) →
      (pairRuns R)[i]'(by rw [length_pairRuns]; omega) =
        ⟨List.replicate (R[i]'(by omega)).len (R[i]'(by omega)).symbol ++
          List.replicate (R[R.length - 1 - i]'(by omega)).len
            (R[R.length - 1 - i]'(by omega)).symbol,
          (R[i]'(by omega)).len⟩ from
    this R.length R i rfl hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R i hlen hi
    match R with
    | [] => simp at hi
    | [_] => simp at hi
    | [_, _] => simp at hi
    | r₁ :: r₂ :: r₃ :: rest =>
      simp only [pairRuns_cons_cons_cons]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hlast_eq : (r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _) =
            (r₁ :: r₂ :: r₃ :: rest)[(r₁ :: r₂ :: r₃ :: rest).length - 1]'(by simp) := by
          rw [List.getLast_eq_getElem]
          simp
        simp only [Nat.sub_zero, hlast_eq]
      | succ j =>
        set mid := (r₂ :: r₃ :: rest).dropLast with hmid_def
        have hmid_len : mid.length = rest.length + 1 := by simp [hmid_def]
        have hmid_lt : mid.length < n := by rw [← hlen, hmid_len]; simp
        have hj : j + 1 < (mid.length + 1) / 2 := by
          simp only [List.length_cons] at hi
          omega
        have hrec := ih mid.length hmid_lt mid j rfl hj
        simp only [List.getElem_cons_succ]
        rw [hrec]
        have hget_mid : ∀ (k : ℕ) (hk : k < mid.length),
            mid[k]'hk =
              (r₁ :: r₂ :: r₃ :: rest)[k + 1]'(by simp only [List.length_cons]; omega) := by
          intro k hk
          simp only [hmid_def, List.getElem_dropLast, List.getElem_cons_succ]
        have h1 : mid[j]'(by omega) = (r₂ :: r₃ :: rest)[j]'(by simp; omega) := by
          simpa only [List.getElem_cons_succ] using hget_mid j (by omega)
        have h2 : mid[mid.length - 1 - j]'(by omega) =
            (r₁ :: r₂ :: r₃ :: rest)[(r₁ :: r₂ :: r₃ :: rest).length - 1 - (j + 1)]'(by
              simp; omega) := by
          rw [hget_mid (mid.length - 1 - j) (by omega)]
          congr 1
          simp only [List.length_cons]
          omega
        rw [h1, h2]

/-- Terminal token of `pairRuns R` when `R.length` is odd (`R.length = 2 * m + 1`):
`(R[m].symbol^{R[m].len}, 0)`. -/
theorem pairRuns_last_of_odd (R : List (Run α)) (hR : R ≠ []) (hodd : Odd R.length) :
    (pairRuns R)[(R.length + 1) / 2 - 1]'(by
      rw [length_pairRuns]
      have : 0 < R.length := List.length_pos_of_ne_nil hR
      omega) =
      ⟨List.replicate (R[R.length / 2]'(by
        have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
        (R[R.length / 2]'(by
          have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol, 0⟩ := by
  suffices ∀ n (R : List (Run α)), R.length = n → (hR : R ≠ []) → Odd R.length →
      (pairRuns R)[(R.length + 1) / 2 - 1]'(by
        rw [length_pairRuns]
        have : 0 < R.length := List.length_pos_of_ne_nil hR
        omega) =
        ⟨List.replicate (R[R.length / 2]'(by
          have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
          (R[R.length / 2]'(by
            have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol, 0⟩ from
    this R.length R rfl hR hodd
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hlen hR hodd
    match R with
    | [] => contradiction
    | [r] => simp
    | [_, _] =>
      rcases hodd with ⟨k, hk⟩
      simp at hk
    | r₁ :: r₂ :: r₃ :: rest =>
      set mid := (r₂ :: r₃ :: rest).dropLast with hmid_def
      have hmid_len : mid.length = rest.length + 1 := by simp [hmid_def]
      have hmid_ne : mid ≠ [] := by
        intro h; rw [h] at hmid_len; simp at hmid_len
      have hmid_lt : mid.length < n := by rw [← hlen, hmid_len]; simp
      have hmid_odd : Odd mid.length := by
        rcases hodd with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      have hrec := ih mid.length hmid_lt mid rfl hmid_ne hmid_odd
      have hidx_eq : ((r₁ :: r₂ :: r₃ :: rest).length + 1) / 2 - 1 =
          ((mid.length + 1) / 2 - 1) + 1 := by
        simp only [List.length_cons]; omega
      simp_rw [hidx_eq]
      simp only [pairRuns_cons_cons_cons, List.getElem_cons_succ]
      rw [hrec]
      have hget : mid[mid.length / 2]'(by omega) =
          (r₁ :: r₂ :: r₃ :: rest)[(r₁ :: r₂ :: r₃ :: rest).length / 2]'(by simp; omega) := by
        have hstep : (r₁ :: r₂ :: r₃ :: rest).length / 2 = mid.length / 2 + 1 := by
          simp only [List.length_cons]; omega
        simp only [hstep, hmid_def, List.getElem_dropLast, List.getElem_cons_succ]
      rw [hget]

/-- Terminal token of `pairRuns R` when `R.length` is positive and even (`R.length = 2 * h`):
`(R[h - 1].symbol^{R[h - 1].len} · R[h].symbol^{R[h].len}, 0)`. -/
theorem pairRuns_last_of_even (R : List (Run α)) (hR : R ≠ []) (heven : Even R.length) :
    (pairRuns R)[(R.length + 1) / 2 - 1]'(by
      rw [length_pairRuns]
      have : 0 < R.length := List.length_pos_of_ne_nil hR
      omega) =
      ⟨List.replicate (R[R.length / 2 - 1]'(by
          have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
          (R[R.length / 2 - 1]'(by
            have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol ++
        List.replicate (R[R.length / 2]'(by
          have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
          (R[R.length / 2]'(by
            have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol, 0⟩ := by
  suffices ∀ n (R : List (Run α)), R.length = n → (hR : R ≠ []) → Even R.length →
      (pairRuns R)[(R.length + 1) / 2 - 1]'(by
        rw [length_pairRuns]
        have : 0 < R.length := List.length_pos_of_ne_nil hR
        omega) =
        ⟨List.replicate (R[R.length / 2 - 1]'(by
            have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
            (R[R.length / 2 - 1]'(by
              have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol ++
          List.replicate (R[R.length / 2]'(by
            have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).len
            (R[R.length / 2]'(by
              have : 0 < R.length := List.length_pos_of_ne_nil hR; omega)).symbol, 0⟩ from
    this R.length R rfl hR heven
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hlen hR heven
    match R with
    | [] => contradiction
    | [_] =>
      rcases heven with ⟨k, hk⟩
      simp at hk
      omega
    | [r₁, r₂] => simp
    | r₁ :: r₂ :: r₃ :: rest =>
      set mid := (r₂ :: r₃ :: rest).dropLast with hmid_def
      have hmid_len : mid.length = rest.length + 1 := by simp [hmid_def]
      have hmid_ne : mid ≠ [] := by
        intro h; rw [h] at hmid_len; simp at hmid_len
      have hmid_lt : mid.length < n := by rw [← hlen, hmid_len]; simp
      have hmid_even : Even mid.length := by
        rcases heven with ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        simp only [List.length_cons] at hk
        omega
      have hrec := ih mid.length hmid_lt mid rfl hmid_ne hmid_even
      have hidx_eq : ((r₁ :: r₂ :: r₃ :: rest).length + 1) / 2 - 1 =
          ((mid.length + 1) / 2 - 1) + 1 := by
        simp only [List.length_cons]; omega
      simp_rw [hidx_eq]
      simp only [pairRuns_cons_cons_cons, List.getElem_cons_succ]
      rw [hrec]
      have hget1 : mid[mid.length / 2 - 1]'(by omega) =
          (r₁ :: r₂ :: r₃ :: rest)[(r₁ :: r₂ :: r₃ :: rest).length / 2 - 1]'(by simp; omega) := by
        have hstep : (r₁ :: r₂ :: r₃ :: rest).length / 2 - 1 = (mid.length / 2 - 1) + 1 := by
          rcases heven with ⟨k, hk⟩
          simp only [List.length_cons] at hk ⊢
          omega
        simp only [hstep, hmid_def, List.getElem_dropLast, List.getElem_cons_succ]
      have hget2 : mid[mid.length / 2]'(by omega) =
          (r₁ :: r₂ :: r₃ :: rest)[(r₁ :: r₂ :: r₃ :: rest).length / 2]'(by simp; omega) := by
        have hstep : (r₁ :: r₂ :: r₃ :: rest).length / 2 = mid.length / 2 + 1 := by
          simp only [List.length_cons]; omega
        simp only [hstep, hmid_def, List.getElem_dropLast, List.getElem_cons_succ]
      rw [hget1, hget2]

end PairRunsNoDec

section RunPairing

variable {α : Type*} [DecidableEq α]

/-- Helper: splitting a list of length `≥ 3` into head, non-empty middle, and last. -/
private theorem list_cons_mid_last {γ : Type*} (x y z : γ) (rest : List γ) :
    x :: y :: z :: rest =
      x :: (y :: z :: rest).dropLast ++ [(y :: z :: rest).getLast (List.cons_ne_nil _ _)] := by
  have h := List.dropLast_append_getLast (l := y :: z :: rest) (List.cons_ne_nil _ _)
  simp only [List.cons_append]
  exact congrArg (x :: ·) h.symm

/-- `peel (expandRle R) = pairRuns R` for every valid RLE `R`. -/
theorem peel_expandRle_eq_pairRuns {R : List (Run α)} (hR : IsValidRle R) :
    peel (expandRle R) = pairRuns R := by
  induction hlen : R.length using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    match R with
    | [] => simp
    | [r] =>
      rw [peel_expandRle_singleton hR, pairRuns_singleton]
    | [r₁, r₂] =>
      rw [peel_expandRle_pair hR, pairRuns_pair]
    | r₁ :: r₂ :: r₃ :: rest =>
      have hdecomp := list_cons_mid_last r₁ r₂ r₃ rest
      set mid := (r₂ :: r₃ :: rest).dropLast with hmid_def
      set last := (r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _) with hlast_def
      have hmid_ne : mid ≠ [] := by
        intro h
        have hl := congrArg List.length h
        simp [hmid_def] at hl
      have hvalid_decomp : IsValidRle (r₁ :: mid ++ [last]) := hdecomp ▸ hR
      rw [hdecomp, peel_expandRle_cons_concat hmid_ne hvalid_decomp]
      rw [← hdecomp, pairRuns_cons_cons_cons]
      congr 1
      have hmid_valid : IsValidRle mid := by
        have h1' : IsValidRle (r₁ :: mid) := isValidRle_of_append_left (R₁ := r₁ :: mid)
          (R₂ := [last]) (by simpa [List.cons_append] using hvalid_decomp)
        exact ⟨fun x hx => h1'.1 x (List.mem_cons_of_mem _ hx), h1'.2.tail⟩
      have hmid_lt : mid.length < n := by
        rw [← hlen, hmid_def]
        simp
      exact ih mid.length hmid_lt hmid_valid rfl

/-- `peel s = pairRuns (rle s)` for every string `s`. -/
theorem peel_eq_pairRuns_rle (s : List α) : peel s = pairRuns (rle s) := by
  conv_lhs => rw [← expandRle_rle s]
  exact peel_expandRle_eq_pairRuns (isValidRle_rle s)

/-- **Theorem 6.2 (Content token count, `thm:run_pairing`)**:
`(peel s).length = ⌈r(s) / 2⌉ = (numRuns s + 1) / 2`. -/
theorem length_peel_eq_ceil_half_numRuns (s : List α) :
    (peel s).length = (numRuns s + 1) / 2 := by
  rw [peel_eq_pairRuns_rle, length_pairRuns, numRuns]

/-- **Theorem 6.2 (Total token count, `thm:run_pairing`)**:
for any non-empty string `s`, `ℱ(s)` has `k = 1 + ⌈r(s) / 2⌉` tokens. -/
theorem length_decompose_eq_one_add_ceil_half_numRuns {s : List α} (hs : s ≠ []) :
    (decompose s).length = 1 + (numRuns s + 1) / 2 := by
  rw [decompose_of_ne_nil hs, List.length_cons, List.length_map,
    length_peel_eq_ceil_half_numRuns]
  omega

/-- **Theorem 6.2 (Content tokens, `thm:run_pairing`)**:
for a non-empty string `s` with `r = numRuns s` and `h = ⌈r/2⌉`, and for every content depth
`1 ≤ j ≤ h - 1`, token `τ_j` of `decompose s` pairs the `j`-th run from the left (`(rle s)[j - 1]`)
with the `j`-th run from the right (`(rle s)[r - j]`). -/
theorem decompose_content_token_eq {s : List α} (hs : s ≠ []) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < (numRuns s + 1) / 2) :
    (decompose s)[j]'(by rw [length_decompose_eq_one_add_ceil_half_numRuns hs]; omega) =
      BilateralToken.mapSymbols SentinelChar.sym
        ⟨List.replicate ((rle s)[j - 1]'(by unfold numRuns at hj2; omega)).len
            ((rle s)[j - 1]'(by unfold numRuns at hj2; omega)).symbol ++
          List.replicate ((rle s)[numRuns s - j]'(by unfold numRuns at hj2 ⊢; omega)).len
            ((rle s)[numRuns s - j]'(by unfold numRuns at hj2 ⊢; omega)).symbol,
          ((rle s)[j - 1]'(by unfold numRuns at hj2; omega)).len⟩ := by
  cases j with
  | zero => omega
  | succ i =>
    have hi : i + 1 < ((rle s).length + 1) / 2 := by
      simpa [numRuns] using hj2
    have hpeel : (peel s)[i]'(by rw [length_peel_eq_ceil_half_numRuns]; unfold numRuns; omega) =
        (pairRuns (rle s))[i]'(by rw [length_pairRuns]; omega) := by
      simp [peel_eq_pairRuns_rle]
    simp only [decompose_of_ne_nil hs, List.getElem_cons_succ, List.getElem_map]
    rw [hpeel, pairRuns_getElem_of_lt_last (rle s) hi]
    have hsub : (rle s).length - 1 - i = numRuns s - (i + 1) := by
      unfold numRuns; omega
    have hi1 : i + 1 - 1 = i := by omega
    simp only [hi1, hsub]

/-- **Theorem 6.2 (Terminal token, odd `r`, `thm:run_pairing`)**:
when `s ≠ []` has an odd number of runs `r`, the terminal token `τ_{k-1}` is
`(a_h^{m_h}, 0)` where `h = ⌈r/2⌉` (0-indexed run `r / 2 = h - 1`). -/
theorem decompose_terminal_token_odd {s : List α} (hs : s ≠ []) (hodd : Odd (numRuns s)) :
    (decompose s)[(decompose s).length - 1]'(by
      have := List.length_pos_of_ne_nil (decompose_ne_nil s); omega) =
      BilateralToken.mapSymbols SentinelChar.sym
        ⟨List.replicate ((rle s)[numRuns s / 2]'(by
            have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).len
          ((rle s)[numRuns s / 2]'(by
            have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).symbol, 0⟩ := by
  have hrne : rle s ≠ [] := mt rle_eq_nil_iff.mp hs
  have hrpos : 0 < (rle s).length := List.length_pos_of_ne_nil hrne
  have hlen := length_decompose_eq_one_add_ceil_half_numRuns hs
  have hidx : (decompose s).length - 1 = ((rle s).length + 1) / 2 - 1 + 1 := by
    rw [hlen]; unfold numRuns; omega
  simp_rw [hidx]
  simp only [decompose_of_ne_nil hs, List.getElem_cons_succ, List.getElem_map]
  have hpeel : (peel s)[((rle s).length + 1) / 2 - 1]'(by
      rw [length_peel_eq_ceil_half_numRuns]; unfold numRuns; omega) =
      (pairRuns (rle s))[((rle s).length + 1) / 2 - 1]'(by rw [length_pairRuns]; omega) := by
    simp [peel_eq_pairRuns_rle]
  rw [hpeel, pairRuns_last_of_odd (rle s) hrne hodd]
  rfl

/-- **Theorem 6.2 (Terminal token, even `r`, `thm:run_pairing`)**:
when `s ≠ []` has an even number of runs `r`, the terminal token `τ_{k-1}` is
`(a_h^{m_h} · a_{h+1}^{m_{h+1}}, 0)` (0-indexed runs `r / 2 - 1` and `r / 2`). -/
theorem decompose_terminal_token_even {s : List α} (hs : s ≠ []) (heven : Even (numRuns s)) :
    (decompose s)[(decompose s).length - 1]'(by
      have := List.length_pos_of_ne_nil (decompose_ne_nil s); omega) =
      BilateralToken.mapSymbols SentinelChar.sym
        ⟨List.replicate ((rle s)[numRuns s / 2 - 1]'(by
            have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).len
            ((rle s)[numRuns s / 2 - 1]'(by
              have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).symbol ++
          List.replicate ((rle s)[numRuns s / 2]'(by
            have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).len
            ((rle s)[numRuns s / 2]'(by
              have := numRuns_pos hs; unfold numRuns at this ⊢; omega)).symbol, 0⟩ := by
  have hrne : rle s ≠ [] := mt rle_eq_nil_iff.mp hs
  have hrpos : 0 < (rle s).length := List.length_pos_of_ne_nil hrne
  have hlen := length_decompose_eq_one_add_ceil_half_numRuns hs
  have hidx : (decompose s).length - 1 = ((rle s).length + 1) / 2 - 1 + 1 := by
    rw [hlen]; unfold numRuns; omega
  simp_rw [hidx]
  simp only [decompose_of_ne_nil hs, List.getElem_cons_succ, List.getElem_map]
  have hpeel : (peel s)[((rle s).length + 1) / 2 - 1]'(by
      rw [length_peel_eq_ceil_half_numRuns]; unfold numRuns; omega) =
      (pairRuns (rle s))[((rle s).length + 1) / 2 - 1]'(by rw [length_pairRuns]; omega) := by
    simp [peel_eq_pairRuns_rle]
  rw [hpeel, pairRuns_last_of_even (rle s) hrne heven]
  rfl

/-- **Theorem 6.2 (Upper bound, `thm:run_pairing`)**:
for any non-empty string `s` of length `n`, `k ≤ ⌈n/2⌉ + 1`. -/
theorem length_decompose_le_ceil_half_length {s : List α} (hs : s ≠ []) :
    (decompose s).length ≤ (s.length + 1) / 2 + 1 := by
  rw [length_decompose_eq_one_add_ceil_half_numRuns hs]
  have hle := numRuns_le_length s
  omega

/-- Sufficient condition for equality in the upper bound of Theorem 6.2:
if every run has length `1` (`numRuns s = s.length`), then `k = ⌈n/2⌉ + 1`. -/
theorem length_decompose_eq_upper_bound_of_numRuns_eq {s : List α} (hs : s ≠ [])
    (h : numRuns s = s.length) :
    (decompose s).length = (s.length + 1) / 2 + 1 := by
  rw [length_decompose_eq_one_add_ceil_half_numRuns hs, h]
  omega

/-- **Formalization Note (Case-1 counterexample to `main.tex:628-629` / `663-665`)**:
Theorem 6.2 claims that `k ≤ ⌈n/2⌉ + 1` holds "with equality exactly when every run has length 1
(i.e. `r = n`)". The "only if" direction fails for every even `n ≥ 2`: for example,
`s = [0, 0, 1, 2]` over `Fin 3` (`n = 4`, `r = 3`, with one run of length `2`) attains
`k = 3 = ⌈4/2⌉ + 1`. -/
theorem run_pairing_bound_equality_counterexample :
    ∃ s : List (Fin 3), s ≠ [] ∧
      (decompose s).length = (s.length + 1) / 2 + 1 ∧
      numRuns s ≠ s.length ∧ ¬ (∀ r ∈ rle s, r.len = 1) := by
  refine ⟨[0, 0, 1, 2], by decide, ?_, by decide, by decide⟩
  rw [length_decompose_eq_one_add_ceil_half_numRuns (by decide)]
  decide

/-- **Repaired exact equality characterization for Theorem 6.2 (`main.tex:628-629`)**:
for any non-empty string `s` of length `n` with `r = numRuns s` runs,
`k = ⌈n/2⌉ + 1` holds if and only if either `r = n` (every run has length `1`), or `n` is even
and `r = n - 1` (one run has length `2` and all other runs have length `1`). -/
theorem length_decompose_eq_upper_bound_iff {s : List α} (hs : s ≠ []) :
    (decompose s).length = (s.length + 1) / 2 + 1 ↔
      numRuns s = s.length ∨ (Even s.length ∧ numRuns s = s.length - 1) := by
  rw [length_decompose_eq_one_add_ceil_half_numRuns hs]
  have hle := numRuns_le_length s
  have hpos := numRuns_pos hs
  constructor
  · intro heq
    by_cases hev : Even s.length
    · rcases hev with ⟨m, hm⟩
      have hcases : numRuns s = s.length ∨ numRuns s = s.length - 1 := by omega
      rcases hcases with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨m, hm⟩, h⟩
    · left
      have hodd : s.length % 2 = 1 := by
        rw [Nat.even_iff] at hev
        omega
      omega
  · rintro (h | ⟨⟨m, hm⟩, h⟩)
    · rw [h]; omega
    · omega

/-- For strings of **odd** length `n`, equality `k = ⌈n/2⌉ + 1` holds if and only if `r = n`
(every run has length `1`). -/
theorem length_decompose_eq_upper_bound_iff_of_odd {s : List α} (hs : s ≠ [])
    (hodd : Odd s.length) :
    (decompose s).length = (s.length + 1) / 2 + 1 ↔ numRuns s = s.length := by
  rw [length_decompose_eq_upper_bound_iff hs]
  constructor
  · rintro (h | ⟨hev, _⟩)
    · exact h
    · exact absurd hev (Nat.not_even_iff_odd.mpr hodd)
  · exact Or.inl

end RunPairing

/-! ### Immediate Consequences of Theorem 6.2 (`main.tex:729-740`) -/

section ImmediateConsequences

variable {α : Type*} [DecidableEq α]

/-- **Immediate consequence 1 (Reversal — token count, `main.tex:732-734`)**:
`ℱ(s^R)` has the same number of tokens as `ℱ(s)`. -/
theorem length_decompose_reverse (s : List α) :
    (decompose s.reverse).length = (decompose s).length := by
  by_cases hs : s = []
  · subst hs; simp
  · have hrev : s.reverse ≠ [] := by simpa using hs
    rw [length_decompose_eq_one_add_ceil_half_numRuns hrev,
      length_decompose_eq_one_add_ceil_half_numRuns hs, numRuns_reverse]

/-- Swap the front and back parts of a bilateral token `(front ++ back, |front|)` to
`(back ++ front, |back|)`. -/
@[expose] def swapToken {β : Type*} (τ : BilateralToken β) : BilateralToken β :=
  ⟨τ.back ++ τ.front, τ.back.length⟩

/-- **Immediate consequence 1 (Reversal — content tokens, `main.tex:732-734`)**:
for every non-terminal content depth `1 ≤ j < k - 1`, the `j`-th token of `ℱ(s^R)` is obtained
from the `j`-th token of `ℱ(s)` by swapping its front and back runs. -/
theorem decompose_reverse_content {s : List α} (hs : s ≠ []) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j < (numRuns s + 1) / 2) :
    (decompose s.reverse)[j]'(by
      rw [length_decompose_reverse, length_decompose_eq_one_add_ceil_half_numRuns hs]; omega) =
      swapToken ((decompose s)[j]'(by
        rw [length_decompose_eq_one_add_ceil_half_numRuns hs]; omega)) := by
  have hrev : s.reverse ≠ [] := by simpa using hs
  have hj2' : j < (numRuns s.reverse + 1) / 2 := by simpa [numRuns_reverse] using hj2
  rw [decompose_content_token_eq hrev hj1 hj2', decompose_content_token_eq hs hj1 hj2]
  have hr : rle s.reverse = (rle s).reverse := rle_reverse s
  have hnr : numRuns s.reverse = numRuns s := numRuns_reverse s
  have hlenr : (rle s).length = numRuns s := rfl
  have hleft : (rle s.reverse)[j - 1]'(by unfold numRuns at hj2'; omega) =
      (rle s)[numRuns s - j]'(by unfold numRuns at hj2 ⊢; omega) := by
    simp only [hr, List.getElem_reverse]
    congr 1
    omega
  have hright : (rle s.reverse)[numRuns s.reverse - j]'(by unfold numRuns at hj2' ⊢; omega) =
      (rle s)[j - 1]'(by unfold numRuns at hj2; omega) := by
    simp only [hr, hnr, List.getElem_reverse]
    congr 1
    omega
  rw [hleft, hright]
  simp only [swapToken, BilateralToken.mapSymbols_mk, BilateralToken.front_eq_take,
    BilateralToken.back_eq_drop, List.map_append, List.map_replicate]
  ext1
  · rw [List.drop_left' (by simp), List.take_left' (by simp)]
  · rw [List.drop_left' (by simp), List.length_replicate]

/-- **Immediate consequence 1 (Reversal — terminal kernel, `main.tex:732-734`)**:
the peeling kernel of `s^R` is the reversal of the peeling kernel of `s`,
`𝒦(s^R) = 𝒦(s)^R` (for all `s ≠ []`). -/
theorem peelingKernel_reverse {s : List α} (hs : s ≠ []) :
    peelingKernel s.reverse = (peelingKernel s).reverse := by
  have hrev : s.reverse ≠ [] := by simpa using hs
  rw [peelingKernel_eq_getElem_last s.reverse, peelingKernel_eq_getElem_last s]
  rcases Nat.even_or_odd (numRuns s) with heven | hodd
  · have heven' : Even (numRuns s.reverse) := by simpa [numRuns_reverse] using heven
    rw [decompose_terminal_token_even hrev heven', decompose_terminal_token_even hs heven]
    have hr : rle s.reverse = (rle s).reverse := rle_reverse s
    have hnr : numRuns s.reverse = numRuns s := numRuns_reverse s
    have hpos := numRuns_pos hs
    have hget1 : (rle s.reverse)[numRuns s.reverse / 2 - 1]'(by
        unfold numRuns at hpos hnr ⊢; omega) =
        (rle s)[numRuns s / 2]'(by unfold numRuns at hpos ⊢; omega) := by
      simp only [hr, hnr, List.getElem_reverse]
      congr 1
      rcases heven with ⟨k, hk⟩
      unfold numRuns at hk ⊢
      omega
    have hget2 : (rle s.reverse)[numRuns s.reverse / 2]'(by
        unfold numRuns at hpos hnr ⊢; omega) =
        (rle s)[numRuns s / 2 - 1]'(by unfold numRuns at hpos ⊢; omega) := by
      simp only [hr, hnr, List.getElem_reverse]
      congr 1
      rcases heven with ⟨k, hk⟩
      unfold numRuns at hk ⊢
      omega
    rw [hget1, hget2]
    simp [List.reverse_append]
  · have hodd' : Odd (numRuns s.reverse) := by simpa [numRuns_reverse] using hodd
    rw [decompose_terminal_token_odd hrev hodd', decompose_terminal_token_odd hs hodd]
    have hr : rle s.reverse = (rle s).reverse := rle_reverse s
    have hnr : numRuns s.reverse = numRuns s := numRuns_reverse s
    have hpos := numRuns_pos hs
    have hget : (rle s.reverse)[numRuns s.reverse / 2]'(by
        unfold numRuns at hpos hnr ⊢; omega) =
        (rle s)[numRuns s / 2]'(by unfold numRuns at hpos ⊢; omega) := by
      simp only [hr, hnr, List.getElem_reverse]
      congr 1
      rcases hodd with ⟨k, hk⟩
      unfold numRuns at hk ⊢
      omega
    rw [hget]
    simp

/-- Uniform run-length dilation morphism `h_c(a) = a^c` (`main.tex:735-738`). -/
@[expose] def dilate {β : Type*} (c : ℕ) (s : List β) : List β :=
  s.flatMap (List.replicate c)

omit [DecidableEq α] in
/-- Expanding a scaled RLE equals dilating its expansion. -/
theorem expandRle_scale (c : ℕ) (R : List (Run α)) :
    expandRle (R.map fun r => ⟨r.symbol, c * r.len⟩) = dilate c (expandRle R) := by
  induction R with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.map_cons, expandRle_cons, dilate, List.flatMap_append] at ih ⊢
    rw [ih]
    congr 1
    clear ih rest
    induction r.len with
    | zero => simp
    | succ k ihk =>
      simp only [Nat.mul_succ, List.replicate_add, List.replicate_succ, List.flatMap_cons]
      rw [← ihk, ← List.replicate_add, Nat.add_comm, List.replicate_add]

/-- Dilation by `c ≥ 1` scales every run length in `rle s` by `c`. -/
theorem rle_dilate {c : ℕ} (hc : 1 ≤ c) (s : List α) :
    rle (dilate c s) = (rle s).map fun r => ⟨r.symbol, c * r.len⟩ := by
  have hvalid : IsValidRle ((rle s).map fun r => ⟨r.symbol, c * r.len⟩) := by
    refine ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
      have h1 := (isValidRle_rle s).1 r hr
      exact Nat.mul_le_mul hc h1
    · rw [List.isChain_map]
      exact (isValidRle_rle s).2
  have hexp : expandRle ((rle s).map fun r => ⟨r.symbol, c * r.len⟩) = dilate c s := by
    rw [expandRle_scale, expandRle_rle]
  exact (isValidRle_and_expandRle_iff.mp ⟨hvalid, hexp⟩).symm

/-- Dilating a bilateral token's symbol string and scaling its split position by `c`. -/
@[expose] def dilateToken {β : Type*} (c : ℕ) (τ : BilateralToken β) : BilateralToken β :=
  ⟨dilate c τ.symbols, c * τ.split⟩

/-- **Immediate consequence 2 (Uniform run-length dilation, `main.tex:735-738`)**:
for `c ≥ 1`, `peel (dilate c s)` scales every token's symbol string by `h_c` and its split
position by `c`. -/
theorem peel_dilate {c : ℕ} (hc : 1 ≤ c) (s : List α) :
    peel (dilate c s) = (peel s).map (dilateToken c) := by
  rw [peel_eq_pairRuns_rle, peel_eq_pairRuns_rle, rle_dilate hc]
  let f : Run α → Run α := fun r => ⟨r.symbol, c * r.len⟩
  have hrep_dilate : ∀ (m : ℕ) (a : α),
      List.replicate (c * m) a = dilate c (List.replicate m a) := by
    intro m a
    have h := expandRle_scale c [⟨a, m⟩]
    simpa [expandRle] using h
  have hgen : ∀ (R : List (Run α)), pairRuns (R.map f) = (pairRuns R).map (dilateToken c) := by
    intro R
    induction hlen : R.length using Nat.strong_induction_on generalizing R with
    | ind n ih =>
      match R with
      | [] => simp
      | [r] => simp [f, dilateToken, hrep_dilate]
      | [r₁, r₂] => simp [f, dilateToken, dilate, hrep_dilate, List.flatMap_append]
      | r₁ :: r₂ :: r₃ :: rest =>
        simp only [List.map_cons, pairRuns_cons_cons_cons]
        have hmid_lt : (r₂ :: r₃ :: rest).dropLast.length < n := by rw [← hlen]; simp
        have hmap_cons : f r₂ :: f r₃ :: rest.map f = (r₂ :: r₃ :: rest).map f := rfl
        have hdrop : ((r₂ :: r₃ :: rest).map f).dropLast = (r₂ :: r₃ :: rest).dropLast.map f := by
          simp [List.map_dropLast]
        have hlast : ((r₂ :: r₃ :: rest).map f).getLast (by simp) =
            f ((r₂ :: r₃ :: rest).getLast (List.cons_ne_nil _ _)) :=
          List.getLast_map (by simp)
        simp_rw [hmap_cons, hdrop, hlast]
        rw [ih _ hmid_lt _ rfl]
        simp [f, dilateToken, dilate, hrep_dilate, List.flatMap_append]
  exact hgen (rle s)

/-- **Immediate consequence 2 (Uniform run-length dilation on `decompose`, `main.tex:735-738`)**:
for `c ≥ 1` and `s ≠ []`, `decompose (dilate c s)` keeps `τ_0 = (@$, 1)` fixed and dilates
every content token's symbol string by `h_c` and split position by `c`. -/
theorem decompose_dilate {c : ℕ} (hc : 1 ≤ c) {s : List α} (hs : s ≠ []) :
    decompose (dilate c s) =
      BilateralToken.sentinelNonTerminal ::
        ((peel s).map (dilateToken c)).map (BilateralToken.mapSymbols SentinelChar.sym) := by
  have hdne : dilate c s ≠ [] := by
    intro h
    have hr := rle_dilate hc s
    rw [h, rle_nil] at hr
    exact hs (rle_eq_nil_iff.mp (List.map_eq_nil_iff.mp hr.symm))
  rw [decompose_of_ne_nil hdne, peel_dilate hc]

/-- `m`-fold tandem repetition `w^m` of a string `w` (`main.tex:738-740`). -/
@[expose] def tandemRepeat {β : Type*} (w : List β) (m : ℕ) : List β :=
  (List.replicate m w).flatten

/-- For a string `w` whose first and last runs have distinct symbols, no boundary runs merge
in `w^m`, so `rle (w^m) = (rle w)^m` (`main.tex:738-740`). -/
theorem rle_tandemRepeat {w : List α}
    (hdiff : ∀ r₁ ∈ (rle w).head?, ∀ r₂ ∈ (rle w).getLast?, r₁.symbol ≠ r₂.symbol) (m : ℕ) :
    rle (tandemRepeat w m) = (List.replicate m (rle w)).flatten := by
  have hexp : expandRle (List.replicate m (rle w)).flatten = tandemRepeat w m := by
    induction m with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, expandRle_append, expandRle_rle,
        tandemRepeat] at ih ⊢
      rw [ih]
  have hvalid := isValidRle_replicate_flatten (isValidRle_rle w) hdiff m
  exact (isValidRle_and_expandRle_iff.mp ⟨hvalid, hexp⟩).symm

/-- Number of runs of a tandem repetition `w^m` when first and last runs of `w` differ
(`main.tex:738-740`). -/
theorem numRuns_tandemRepeat {w : List α}
    (hdiff : ∀ r₁ ∈ (rle w).head?, ∀ r₂ ∈ (rle w).getLast?, r₁.symbol ≠ r₂.symbol) (m : ℕ) :
    numRuns (tandemRepeat w m) = m * numRuns w := by
  unfold numRuns
  rw [rle_tandemRepeat hdiff, List.length_flatten, List.map_replicate, List.sum_replicate]
  simp

/-- Indexing into the flattened `m`-fold repetition of a non-empty list `R` is periodic with
period `R.length`. -/
private theorem getElem_replicate_flatten {γ : Type*} (R : List γ) (m i : ℕ)
    (hi : i < (List.replicate m R).flatten.length) :
    (List.replicate m R).flatten[i]'hi =
      R[i % R.length]'(by
        have hpos : 0 < R.length := by
          by_contra h0
          have : R.length = 0 := by omega
          have hR : R = [] := List.eq_nil_of_length_eq_zero this
          subst hR; simp at hi
        exact Nat.mod_lt i hpos) := by
  induction m generalizing i with
  | zero => simp at hi
  | succ k ih =>
    simp only [List.replicate_succ, List.flatten_cons] at hi ⊢
    by_cases hlt : i < R.length
    · rw [List.getElem_append_left hlt]
      congr 1
      exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega)]
      have hi' : i - R.length < (List.replicate k R).flatten.length := by
        simp only [List.length_append] at hi; omega
      rw [ih (i - R.length) hi']
      congr 1
      have hpos : 0 < R.length := by
        by_contra h0
        have : R.length = 0 := by omega
        have hR : R = [] := List.eq_nil_of_length_eq_zero this
        subst hR; simp at hi
      have hmod : i = (i - R.length) + R.length := by omega
      conv_rhs => rw [hmod]
      rw [Nat.add_mod_right]

/-- **Immediate consequence 3 (Tandem repetition periodicity, `main.tex:738-740`)**:
for `s = w^m` with `r₀ = numRuns w ≥ 2`, `m ≥ 1`, and distinct first and last runs of `w`,
the non-terminal content tokens of `ℱ(s)` are periodic with period `r₀`:
`τ_{j + r₀} = τ_j` whenever `1 ≤ j` and `j + r₀ < ⌈(m · r₀) / 2⌉`. -/
theorem decompose_tandemRepeat_periodic {w : List α} {m : ℕ} (hm : 1 ≤ m)
    (hrw : 2 ≤ numRuns w)
    (hdiff : ∀ r₁ ∈ (rle w).head?, ∀ r₂ ∈ (rle w).getLast?, r₁.symbol ≠ r₂.symbol)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j + numRuns w < (numRuns (tandemRepeat w m) + 1) / 2) :
    (decompose (tandemRepeat w m))[j + numRuns w]'(by
      have hne : tandemRepeat w m ≠ [] := by
        intro h
        have hnr := numRuns_tandemRepeat hdiff m
        rw [h, numRuns_nil] at hnr
        have : 1 * 2 ≤ m * numRuns w := Nat.mul_le_mul hm hrw
        omega
      rw [length_decompose_eq_one_add_ceil_half_numRuns hne]; omega) =
    (decompose (tandemRepeat w m))[j]'(by
      have hne : tandemRepeat w m ≠ [] := by
        intro h
        have hnr := numRuns_tandemRepeat hdiff m
        rw [h, numRuns_nil] at hnr
        have : 1 * 2 ≤ m * numRuns w := Nat.mul_le_mul hm hrw
        omega
      rw [length_decompose_eq_one_add_ceil_half_numRuns hne]; omega) := by
  have hne : tandemRepeat w m ≠ [] := by
    intro h
    have hnr := numRuns_tandemRepeat hdiff m
    rw [h, numRuns_nil] at hnr
    have : 1 * 2 ≤ m * numRuns w := Nat.mul_le_mul hm hrw
    omega
  have hr_eq : rle (tandemRepeat w m) = (List.replicate m (rle w)).flatten :=
    rle_tandemRepeat hdiff m
  have hnr : numRuns (tandemRepeat w m) = m * numRuns w := numRuns_tandemRepeat hdiff m
  rw [decompose_content_token_eq hne (by omega) hj2,
    decompose_content_token_eq hne hj1 (by omega)]
  have hleft : (rle (tandemRepeat w m))[j + numRuns w - 1]'(by
      unfold numRuns at hj2 ⊢; omega) =
      (rle (tandemRepeat w m))[j - 1]'(by unfold numRuns at hj2; omega) := by
    simp only [hr_eq]
    rw [getElem_replicate_flatten, getElem_replicate_flatten]
    congr 1
    have hadd : j + numRuns w - 1 = (j - 1) + (rle w).length := by unfold numRuns; omega
    rw [hadd, Nat.add_mod_right]
  have hright :
      (rle (tandemRepeat w m))[numRuns (tandemRepeat w m) - (j + numRuns w)]'(by
        unfold numRuns at hj2 ⊢; omega) =
      (rle (tandemRepeat w m))[numRuns (tandemRepeat w m) - j]'(by
        unfold numRuns at hj2 ⊢; omega) := by
    simp only [hr_eq]
    rw [getElem_replicate_flatten, getElem_replicate_flatten]
    congr 1
    have hadd : numRuns (tandemRepeat w m) - j =
        (numRuns (tandemRepeat w m) - (j + numRuns w)) + (rle w).length := by
      unfold numRuns at hnr hj2 ⊢
      omega
    rw [hadd, Nat.add_mod_right]
  rw [hleft, hright]

end ImmediateConsequences

end Papers.arxiv_2604_26190

end
