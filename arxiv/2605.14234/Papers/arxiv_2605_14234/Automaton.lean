module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah MacAulay, "Group Theory of the
   Kolakoski Sequence", arXiv:2605.14234, https://arxiv.org/abs/2605.14234. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.GroupAction.TruncatedTree
public import Mathlib.Data.ZMod.Defs

import Mathlib.GroupTheory.OrderOfElement

/-!
# Run-Length Decoding, the Automaton `A_n^{p,q}`, and the Group `K_n^{p,q}`

This module formalizes Section 2 and Definition `K_n^{p,q}` (Section 3.2) of Noah MacAulay's
preprint *"Group Theory of the Kolakoski Sequence"* (`arXiv:2605.14234`):

1. **Run-length decoding and iterated run-length decoding**:
   - Concrete `ℕ`-valued `rldNat`, `iterRldNat`, `oppNat`, `oppEndNat`, and `automatonNat`,
     alongside canonical two-symbol `Fin 2` versions `rld`, `iterRld`, `oppEnd`, and
     `automatonVec` linked via `symVal p q : Fin 2 → ℕ`.
   - Prefix concatenation (`iterRld_append_of_pos`, `iterRld_take_append_drop`) and single-step
     walk decomposition (`iterRld_eq_flatMap`, `iterRld_eq_indexed_flatMap`).
   - Parity analysis (`automatonVec_singleton_of_odd_odd` for odd `p, q`;
     `automatonVec_singleton_of_even_even_head`, `automatonVec_singleton_of_even_even_tail`,
     `automatonVec_pair_of_even_even`, and `exists_even_even_state_changes` for even `p, q`).
2. **Invertibility and right-acting binary tree automorphisms (`AutOp n`)**:
   - Explicit recursive inverse `automatonInvVec`, bijectivity (`automatonPerm`), and embedding
     into `AutOp n := (TruncatedTreeAut (Fin 2) n)ᵐᵒᵖ` (`automatonTreeAut`).
   - Wreath product interface (`rootFlip`, `rootFlipHom`, `leftSub`, `rightSub`, `wreathMkOp`,
     `flipRoot`) matching the paper's multiplication `(f, A, B)(g, C, D)`.
3. **Transformation group `K_n^{p,q}`**:
   - Recursive generators `genP`, `genQ` and subgroup `KGroup p q n ≤ AutOp n`, proved equal
     to the transition group of `automatonTreeAut` over inputs in `{p, q}`
     (`mem_KGroup_iff_exists_input`).

## Main declarations

- `Papers.arxiv_2605_14234.symVal`, `Papers.arxiv_2605_14234.oppNat`,
  `Papers.arxiv_2605_14234.oppEndNat`, `Papers.arxiv_2605_14234.rldNat`,
  `Papers.arxiv_2605_14234.iterRldNat`, `Papers.arxiv_2605_14234.automatonNat`
- `Papers.arxiv_2605_14234.oppEnd`, `Papers.arxiv_2605_14234.rld`,
  `Papers.arxiv_2605_14234.iterRld`, `Papers.arxiv_2605_14234.automatonVec`
- `Papers.arxiv_2605_14234.iterRld_append_of_pos`,
  `Papers.arxiv_2605_14234.iterRld_take_append_drop`,
  `Papers.arxiv_2605_14234.iterRld_eq_flatMap`,
  `Papers.arxiv_2605_14234.iterRld_eq_indexed_flatMap`
- `Papers.arxiv_2605_14234.automatonVec_singleton_of_odd_odd`,
  `Papers.arxiv_2605_14234.automatonVec_singleton_of_even_even_head`,
  `Papers.arxiv_2605_14234.automatonVec_singleton_of_even_even_tail`,
  `Papers.arxiv_2605_14234.automatonVec_pair_of_even_even`,
  `Papers.arxiv_2605_14234.exists_even_even_state_changes`
- `Papers.arxiv_2605_14234.AutOp`, `Papers.arxiv_2605_14234.rootFlip`,
  `Papers.arxiv_2605_14234.rootFlipHom`, `Papers.arxiv_2605_14234.leftSub`,
  `Papers.arxiv_2605_14234.rightSub`, `Papers.arxiv_2605_14234.wreathMkOp`,
  `Papers.arxiv_2605_14234.flipRoot`
- `Papers.arxiv_2605_14234.automatonInvVec`, `Papers.arxiv_2605_14234.automatonPerm`,
  `Papers.arxiv_2605_14234.automatonTreeAut`,
  `Papers.arxiv_2605_14234.automatonTreeAut_append`
- `Papers.arxiv_2605_14234.genP`, `Papers.arxiv_2605_14234.genQ`,
  `Papers.arxiv_2605_14234.KGroup`, `Papers.arxiv_2605_14234.automatonTreeAut_singleton_p`,
  `Papers.arxiv_2605_14234.automatonTreeAut_singleton_q`,
  `Papers.arxiv_2605_14234.mem_KGroup_iff_exists_input`
- `Papers.arxiv_2605_14234.example1_rldNat`, `Papers.arxiv_2605_14234.example1_rldNat_ne_paper`,
  `Papers.arxiv_2605_14234.example2_iterRldNat`, `Papers.arxiv_2605_14234.example_oppEndNat`,
  `Papers.arxiv_2605_14234.example3_automaton`, `Papers.arxiv_2605_14234.example4_iterRldNat`,
  `Papers.arxiv_2605_14234.figure1_automaton_3_1_2`, `Papers.arxiv_2605_14234.example_tree_12`

## Source correspondence

- `kolakoski.tex` (`arXiv:2605.14234`):
  - Section 2, Definitions 1–4, Examples 1–4, Proposition 1 (`\label{prop:automatonprop}`),
    Corollary 1 (`\label{corr:automaton}`), Remark 1, Figure 1 (`A_3^{1,2}`), and Lemma 1.
  - Section 3.1 tree example (`s = 12`) and Section 3.2 Definition 5
    (`[p]_n`, `[q]_n`, `K_n^{p,q}`).
  - Formalization notes (see `README.md`): Example 1 (`kolakoski.tex` line 70) prints six `4`s
    in the third run instead of five (`example1_rldNat`, `example1_rldNat_ne_paper`); Remark 1
    (`kolakoski.tex` line 159) holds for coordinates `≥ 2`
    (`automatonVec_singleton_of_even_even_tail`) and even-length inputs
    (`automatonVec_pair_of_even_even`), while coordinate `1` flips on single inputs
    (`automatonVec_singleton_of_even_even_head`, `exists_even_even_state_changes`).
-/

@[expose] public section

namespace Papers.arxiv_2605_14234

/-! ### 1. Two-Symbol Weights, `Opp`, and Run-Length Decoding -/

section RLD

/-- Interpretation of the two abstract alphabet symbols `0, 1 : Fin 2` as natural numbers
`p` and `q`. -/
def symVal (p q : ℕ) (x : Fin 2) : ℕ :=
  if x = 0 then p else q

/-- Definitional unfolding of `symVal`. -/
theorem symVal_def (p q : ℕ) (x : Fin 2) :
    symVal p q x = if x = 0 then p else q := rfl

@[simp, grind =]
theorem symVal_zero (p q : ℕ) : symVal p q 0 = p := rfl

@[simp, grind =]
theorem symVal_one (p q : ℕ) : symVal p q 1 = q := rfl

/-- When both `p` and `q` are positive, `symVal p q x` is positive for every `x : Fin 2`. -/
theorem symVal_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (x : Fin 2) :
    0 < symVal p q x := by
  fin_cases x <;> simpa using ‹_›

/-- When `p ≠ q`, `symVal p q` is injective on `Fin 2`. -/
theorem symVal_injective {p q : ℕ} (hpq : p ≠ q) : Function.Injective (symVal p q) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

/-- Opposite letter operator on `{p, q} ⊆ ℕ` sending `p` to `q` and every other value
(in particular `q`) to `p`. -/
def oppNat (p q x : ℕ) : ℕ :=
  if x = p then q else p

/-- Definitional unfolding of `oppNat`. -/
theorem oppNat_def (p q x : ℕ) : oppNat p q x = if x = p then q else p := rfl

@[simp, grind =]
theorem oppNat_left (p q : ℕ) : oppNat p q p = q := ite_eq_left rfl

@[simp, grind =]
theorem oppNat_right {p q : ℕ} (hpq : p ≠ q) : oppNat p q q = p :=
  ite_eq_right hpq.symm

/-- On `{p, q}`, `oppNat p q x` agrees with `(p + q) - x`. -/
theorem oppNat_eq_add_sub {p q x : ℕ} (hx : x = p ∨ x = q) :
    oppNat p q x = p + q - x := by
  rcases hx with hxp | hxq
  · rw [hxp, oppNat_left]; omega
  · by_cases hpq : p = q
    · rw [hxq, ← hpq, oppNat_left]; omega
    · rw [hxq, oppNat_right hpq]; omega

@[simp, grind =]
theorem oppNat_symVal {p q : ℕ} (hpq : p ≠ q) (x : Fin 2) :
    oppNat p q (symVal p q x) = symVal p q (x + 1) := by
  fin_cases x <;> simp [oppNat, hpq.symm]

/-- `OppEnd` on a `ℕ`-valued sequence, returning the default `x₀` on the empty list and
`oppNat p q` of the last element otherwise. -/
def oppEndNat (p q x₀ : ℕ) (s : List ℕ) : ℕ :=
  match s.getLast? with
  | none => x₀
  | some a => oppNat p q a

/-- Definitional unfolding of `oppEndNat`. -/
theorem oppEndNat_def (p q x₀ : ℕ) (s : List ℕ) :
    oppEndNat p q x₀ s = match s.getLast? with | none => x₀ | some a => oppNat p q a := rfl

@[simp, grind =]
theorem oppEndNat_nil (p q x₀ : ℕ) : oppEndNat p q x₀ [] = x₀ := rfl

@[simp, grind =]
theorem oppEndNat_cons_nil (p q x₀ a : ℕ) : oppEndNat p q x₀ [a] = oppNat p q a := rfl

/-- Single-layer run-length decoding `RLD^{p,q}(x, s)` on `ℕ` lists. -/
def rldNat (p q x : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: s => List.replicate a x ++ rldNat p q (oppNat p q x) s

@[simp, grind =]
theorem rldNat_nil (p q x : ℕ) : rldNat p q x [] = [] := rfl

@[simp, grind =]
theorem rldNat_cons (p q x a : ℕ) (s : List ℕ) :
    rldNat p q x (a :: s) = List.replicate a x ++ rldNat p q (oppNat p q x) s := rfl

/-- Iterated run-length decoding on `ℕ` lists: `iterRldNat p q [x₁, ..., xₙ] s` applies
`rldNat p q` successively starting from `x₁` up to `xₙ`. -/
def iterRldNat (p q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], s => s
  | x :: xs, s => iterRldNat p q xs (rldNat p q x s)

@[simp, grind =]
theorem iterRldNat_nil (p q : ℕ) (s : List ℕ) : iterRldNat p q [] s = s := rfl

@[simp, grind =]
theorem iterRldNat_cons (p q x : ℕ) (xs s : List ℕ) :
    iterRldNat p q (x :: xs) s = iterRldNat p q xs (rldNat p q x s) := rfl

/-- Recursive characterization matching `RLD_n(x_{1:n}, s) = RLD(x_n, RLD_{n-1}(x_{1:n-1}, s))`. -/
theorem iterRldNat_append_singleton (p q : ℕ) (xs : List ℕ) (y : ℕ) (s : List ℕ) :
    iterRldNat p q (xs ++ [y]) s = rldNat p q y (iterRldNat p q xs s) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => simp [ih]

private lemma fin2_add_one_add_one (x : Fin 2) : x + 1 + 1 = x := by
  fin_cases x <;> rfl

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-- `OppEnd` on the canonical two-letter alphabet `Fin 2`, returning `x₀` on `[]` and flipping
the final letter (`a + 1`) when nonempty. -/
def oppEnd (x₀ : Fin 2) (l : List (Fin 2)) : Fin 2 :=
  match l.getLast? with
  | none => x₀
  | some a => a + 1

/-- Definitional unfolding of `oppEnd`. -/
theorem oppEnd_def (x₀ : Fin 2) (l : List (Fin 2)) :
    oppEnd x₀ l = match l.getLast? with | none => x₀ | some a => a + 1 := rfl

@[simp, grind =]
theorem oppEnd_nil (x₀ : Fin 2) : oppEnd x₀ [] = x₀ := rfl

@[simp, grind =]
theorem oppEnd_cons_nil (x₀ a : Fin 2) : oppEnd x₀ [a] = a + 1 := rfl

@[simp, grind =]
theorem oppEnd_append (x₀ : Fin 2) (l₁ l₂ : List (Fin 2)) :
    oppEnd x₀ (l₁ ++ l₂) = oppEnd (oppEnd x₀ l₁) l₂ := by
  cases l₂ with
  | nil => simp
  | cons b t =>
    simp only [oppEnd, List.getLast?_append_of_ne_nil l₁ (List.cons_ne_nil b t),
      List.getLast?_eq_some_getLast (List.cons_ne_nil b t)]

@[simp, grind =]
theorem oppEnd_replicate {x₀ x : Fin 2} {a : ℕ} (ha : 0 < a) :
    oppEnd x₀ (List.replicate a x) = x + 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  simp [oppEnd, List.getLast?_replicate]

theorem oppEnd_map_symVal {p q : ℕ} (hpq : p ≠ q) (x₀ : Fin 2) (l : List (Fin 2)) :
    oppEndNat p q (symVal p q x₀) (l.map (symVal p q)) = symVal p q (oppEnd x₀ l) := by
  simp only [oppEndNat, oppEnd, List.getLast?_map]
  cases l.getLast? with
  | none => rfl
  | some a => exact oppNat_symVal hpq a

/-- Canonical two-letter run-length decoding `rld x s : List (Fin 2)` beginning with `x` and
alternating runs of lengths in `s`. -/
def rld (x : Fin 2) : List ℕ → List (Fin 2)
  | [] => []
  | a :: s => List.replicate a x ++ rld (x + 1) s

@[simp, grind =]
theorem rld_nil (x : Fin 2) : rld x [] = [] := rfl

@[simp, grind =]
theorem rld_cons (x : Fin 2) (a : ℕ) (s : List ℕ) :
    rld x (a :: s) = List.replicate a x ++ rld (x + 1) s := rfl

/-- The length of `rld x s` equals the sum of run lengths `s.sum`. -/
@[simp, grind =]
theorem length_rld (x : Fin 2) (s : List ℕ) : (rld x s).length = s.sum := by
  induction s generalizing x with
  | nil => simp
  | cons a s ih => simp [ih]

/-- If every entry of `s` is positive, then `rld x s = []` iff `s = []`. -/
theorem rld_eq_nil_iff {x : Fin 2} {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) :
    rld x s = [] ↔ s = [] := by
  cases s with
  | nil => simp
  | cons a t =>
    have ha : 0 < a := hs a List.mem_cons_self
    simp only [rld_cons, List.append_eq_nil_iff, List.replicate_eq_nil_iff, reduceCtorEq, iff_false,
      not_and]
    intro h
    exact absurd h ha.ne'

/-- When `p ≠ q`, `rld` mapped via `symVal p q` agrees with `rldNat`. -/
theorem map_symVal_rld {p q : ℕ} (hpq : p ≠ q) (x : Fin 2) (s : List ℕ) :
    (rld x s).map (symVal p q) = rldNat p q (symVal p q x) s := by
  induction s generalizing x with
  | nil => simp
  | cons a s ih => simp [rld_cons, rldNat_cons, ih, oppNat_symVal hpq]

/-- Closed-form parity formula for `oppEnd x (rld x s)` when all run lengths are positive:
it returns `x` if `|s|` is even and `x + 1` if `|s|` is odd. -/
theorem oppEnd_rld (x : Fin 2) {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) :
    oppEnd x (rld x s) = if Even s.length then x else x + 1 := by
  induction s generalizing x with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hs a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    rw [rld_cons, oppEnd_append, oppEnd_replicate ha, ih (x + 1) ht]
    simp only [List.length_cons, Nat.even_add_one]
    by_cases hev : Even t.length
    · simp [hev]
    · simp [hev, fin2_add_one_add_one]

/-- Concatenation formula for single-layer `rld`. -/
theorem rld_append_of_pos (x : Fin 2) {s₁ s₂ : List ℕ} (hs₁ : ∀ a ∈ s₁, 0 < a) :
    rld x (s₁ ++ s₂) = rld x s₁ ++ rld (oppEnd x (rld x s₁)) s₂ := by
  induction s₁ generalizing x with
  | nil => simp
  | cons a t ih =>
    have ha : 0 < a := hs₁ a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs₁ b (List.mem_cons_of_mem a hb)
    rw [List.cons_append, rld_cons, ih (x + 1) ht, rld_cons, List.append_assoc, oppEnd_append,
      oppEnd_replicate ha]

/-- Iterated run-length decoding `RLD_{n+1}^{p,q}(x, s)` producing a `List (Fin 2)`. -/
def iterRld (p q : ℕ) : ∀ {n : ℕ}, List.Vector (Fin 2) (n + 1) → List ℕ → List (Fin 2)
  | 0, x, s => rld x.head s
  | _ + 1, x, s => iterRld p q x.tail ((rld x.head s).map (symVal p q))

@[simp, grind =]
theorem iterRld_zero (p q : ℕ) (x : List.Vector (Fin 2) 1) (s : List ℕ) :
    iterRld p q x s = rld x.head s := rfl

@[simp, grind =]
theorem iterRld_succ (p q : ℕ) {n : ℕ} (x : List.Vector (Fin 2) (n + 2)) (s : List ℕ) :
    iterRld p q x s = iterRld p q x.tail ((rld x.head s).map (symVal p q)) := rfl

/-- When `p ≠ q`, `(iterRld p q x s).map (symVal p q)` equals
`iterRldNat p q (x.toList.map (symVal p q)) s`. -/
theorem map_symVal_iterRld {p q : ℕ} (hpq : p ≠ q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ),
      (iterRld p q x s).map (symVal p q) = iterRldNat p q (x.toList.map (symVal p q)) s
  | 0, x, s => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    rw [Subsingleton.elim v .nil]
    simp [map_symVal_rld hpq]
  | n + 1, x, s => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp [iterRld_succ, map_symVal_iterRld hpq v, map_symVal_rld hpq]

/-- Appending a single symbol `y : Fin 2` to the end of `x` applies `rld y` to the mapped
`(n + 1)`-iterated RLD output, matching `RLD_n(x_{1:n}, s) = RLD(x_n, RLD_{n-1}(x_{1:n-1}, s))`.
-/
theorem iterRld_snoc (p q : ℕ) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) (y : Fin 2) (s : List ℕ),
      iterRld p q (⟨x.toList ++ [y], by simp⟩ : List.Vector (Fin 2) (n + 2)) s =
        rld y ((iterRld p q x s).map (symVal p q))
  | 0, x, y, s => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    rw [Subsingleton.elim v .nil]
    rfl
  | n + 1, x, y, s => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    let w : List.Vector (Fin 2) (n + 2) := ⟨v.toList ++ [y], by simp⟩
    have hxy : (⟨(a ::ᵥ v).toList ++ [y], by simp⟩ : List.Vector (Fin 2) (n + 3)) = a ::ᵥ w :=
      List.Vector.eq _ _ rfl
    rw [hxy, iterRld_succ, List.Vector.head_cons, List.Vector.tail_cons]
    exact iterRld_snoc p q v y ((rld a s).map (symVal p q))

end RLD

/-! ### 2. The Automaton `A_n^{p,q}`, Proposition 1, Corollary 1, and Remark 1 -/

section AutomatonAction

/-- State transition function `A_n^{p,q}(x, s)` of the permutation automaton on states
`x : List.Vector (Fin 2) n` and input `s : List ℕ`, defined recursively on `n`. -/
def automatonVec (p q : ℕ) :
    ∀ n : ℕ, List.Vector (Fin 2) n → List ℕ → List.Vector (Fin 2) n
  | 0, _, _ => .nil
  | n + 1, x, s =>
    oppEnd x.head (rld x.head s) ::ᵥ automatonVec p q n x.tail ((rld x.head s).map (symVal p q))

@[simp, grind =]
theorem automatonVec_zero (p q : ℕ) (x : List.Vector (Fin 2) 0) (s : List ℕ) :
    automatonVec p q 0 x s = .nil := rfl

@[simp, grind =]
theorem automatonVec_succ (p q n : ℕ) (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ) :
    automatonVec p q (n + 1) x s =
      oppEnd x.head (rld x.head s) ::ᵥ
        automatonVec p q n x.tail ((rld x.head s).map (symVal p q)) := rfl

/-- On the empty input `[]`, `automatonVec` acts as the identity. -/
@[simp, grind =]
theorem automatonVec_nil (p q : ℕ) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n), automatonVec p q n x [] = x
  | 0, x => List.Vector.eq_of_length_zero rfl _ _
  | _ + 1, x => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp [automatonVec_nil p q v]

/-- Coordinatewise prefix `x_{1:i+1}` of `x : List.Vector (Fin 2) (n + 1)` at `i : Fin (n + 1)`.
-/
def prefixVec :
    ∀ {n : ℕ}, List.Vector (Fin 2) (n + 1) → ∀ i : Fin (n + 1), List.Vector (Fin 2) (i.1 + 1)
  | _, x, ⟨0, _⟩ => x.head ::ᵥ .nil
  | _ + 1, x, ⟨i + 1, hi⟩ => x.head ::ᵥ prefixVec x.tail ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- The `i`-th coordinate of `automatonVec p q (n + 1) x s` equals
`oppEnd (x.get i) (iterRld p q (prefixVec x i) s)`, matching
`(A(x_{1:n+1}, s))_i = OppEnd(RLD_i^{p,q}(x_{1:i}, s))`. -/
theorem automatonVec_get (p q : ℕ) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ) (i : Fin (n + 1)),
      (automatonVec p q (n + 1) x s).get i = oppEnd (x.get i) (iterRld p q (prefixVec x i) s)
  | _, x, s, ⟨0, _⟩ => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp only [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons, Fin.mk_zero,
      List.Vector.get_zero]
    rw [show (0 : Fin (_ + 1)) = ⟨0, Nat.succ_pos _⟩ from rfl, prefixVec]
    rfl
  | _ + 1, x, s, ⟨i + 1, hi⟩ => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    exact automatonVec_get p q v ((rld a s).map (symVal p q)) ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- Direct `ℕ`-list version of the automaton transition function `A_n^{p,q}(x, s)`. -/
def automatonNat (p q : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x₀ :: xs, s => oppEndNat p q x₀ (rldNat p q x₀ s) :: automatonNat p q xs (rldNat p q x₀ s)

@[simp, grind =]
theorem automatonNat_nil (p q : ℕ) (s : List ℕ) : automatonNat p q [] s = [] := rfl

@[simp, grind =]
theorem automatonNat_cons (p q x₀ : ℕ) (xs s : List ℕ) :
    automatonNat p q (x₀ :: xs) s =
      oppEndNat p q x₀ (rldNat p q x₀ s) :: automatonNat p q xs (rldNat p q x₀ s) := rfl

/-- When `p ≠ q`, `automatonVec` mapped via `symVal p q` coincides with `automatonNat`. -/
theorem toList_automatonVec_map_symVal {p q : ℕ} (hpq : p ≠ q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) (s : List ℕ),
      (automatonVec p q n x s).toList.map (symVal p q) =
        automatonNat p q (x.toList.map (symVal p q)) s
  | 0, x, s => by simp [List.Vector.eq_of_length_zero rfl x .nil]
  | _ + 1, x, s => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp only [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons,
      List.Vector.toList_cons, List.map_cons, automatonNat_cons]
    rw [← oppEnd_map_symVal hpq, map_symVal_rld hpq, toList_automatonVec_map_symVal hpq v]

private lemma mem_map_symVal_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (l : List (Fin 2)) :
    ∀ b ∈ l.map (symVal p q), 0 < b := by
  intro b hb
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
  exact symVal_pos hp hq c

/-- Prefix concatenation formula for `iterRld`: if `0 < p, q` and all entries of `s₁` are
positive, then
`iterRld p q x (s₁ ++ s₂) = iterRld p q x s₁ ++ iterRld p q (automatonVec p q (n + 1) x s₁) s₂`.
-/
theorem iterRld_append_of_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) {s₁ s₂ : List ℕ},
      (∀ a ∈ s₁, 0 < a) →
      iterRld p q x (s₁ ++ s₂) =
        iterRld p q x s₁ ++ iterRld p q (automatonVec p q (n + 1) x s₁) s₂
  | 0, x, s₁, s₂, hs₁ => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    rw [Subsingleton.elim v .nil]
    simpa [iterRld_zero] using rld_append_of_pos a hs₁ (s₂ := s₂)
  | _ + 1, x, s₁, s₂, hs₁ => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp only [iterRld_succ, List.Vector.head_cons, List.Vector.tail_cons, automatonVec_succ]
    rw [rld_append_of_pos a hs₁ (s₂ := s₂), List.map_append]
    exact iterRld_append_of_pos hp hq v (mem_map_symVal_pos hp hq (rld a s₁))

/-- Split formula at any prefix length `k`: `iterRld p q x s` splits into the prefix `s.take k`
and the suffix `s.drop k` starting from `automatonVec p q (n + 1) x (s.take k)`. -/
theorem iterRld_take_append_drop {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {n : ℕ}
    (x : List.Vector (Fin 2) (n + 1)) {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) (k : ℕ) :
    iterRld p q x s =
      iterRld p q x (s.take k) ++
        iterRld p q (automatonVec p q (n + 1) x (s.take k)) (s.drop k) := by
  have htake : ∀ a ∈ s.take k, 0 < a := fun a ha ↦ hs a (List.mem_of_mem_take ha)
  conv_lhs => rw [← List.take_append_drop k s]
  exact iterRld_append_of_pos hp hq x htake

/-- Split formula on `ℕ` lists (`iterRldNat` and `automatonNat`) when `p ≠ q`. -/
theorem iterRldNat_take_append_drop {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hpq : p ≠ q)
    {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) {s : List ℕ} (hs : ∀ a ∈ s, 0 < a) (k : ℕ) :
    iterRldNat p q (x.toList.map (symVal p q)) s =
      iterRldNat p q (x.toList.map (symVal p q)) (s.take k) ++
        iterRldNat p q (automatonNat p q (x.toList.map (symVal p q)) (s.take k)) (s.drop k) := by
  rw [← map_symVal_iterRld hpq, ← map_symVal_iterRld hpq, ← toList_automatonVec_map_symVal hpq,
    ← map_symVal_iterRld hpq, ← List.map_append]
  exact congrArg (List.map (symVal p q)) (iterRld_take_append_drop hp hq x hs k)

/-- Sequential composition law for `automatonVec` under concatenation of input words. -/
theorem automatonVec_append_of_pos {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) {s₁ s₂ : List ℕ},
      (∀ a ∈ s₁, 0 < a) →
      automatonVec p q n x (s₁ ++ s₂) =
        automatonVec p q n (automatonVec p q n x s₁) s₂
  | 0, x, _, _, _ => List.Vector.eq_of_length_zero rfl _ _
  | _ + 1, x, s₁, s₂, hs₁ => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp only [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons]
    refine congrArg₂ List.Vector.cons ?_ ?_
    · rw [rld_append_of_pos a hs₁, oppEnd_append]
    · rw [rld_append_of_pos a hs₁, List.map_append]
      exact automatonVec_append_of_pos hp hq v (mem_map_symVal_pos hp hq (rld a s₁))

/-- Sequence of automaton states `y₁, y₂, ..., y_m` visited along input `s = [s₁, ..., s_m]`
starting at `y₁ = x`. -/
def walkState (p q n : ℕ) (x : List.Vector (Fin 2) n) (s : List ℕ) : ℕ → List.Vector (Fin 2) n
  | 0 => x
  | i + 1 =>
    match s[i]? with
    | none => walkState p q n x s i
    | some a => automatonVec p q n (walkState p q n x s i) [a]

@[simp, grind =]
theorem walkState_zero (p q n : ℕ) (x : List.Vector (Fin 2) n) (s : List ℕ) :
    walkState p q n x s 0 = x := rfl

theorem walkState_succ_of_lt (p q n : ℕ) (x : List.Vector (Fin 2) n) {s : List ℕ} {i : ℕ}
    (hi : i < s.length) :
    walkState p q n x s (i + 1) = automatonVec p q n (walkState p q n x s i) [s[i]] := by
  simp [walkState, hi]

private lemma walkState_cons (p q n : ℕ) (x : List.Vector (Fin 2) n) (a : ℕ) (t : List ℕ)
    (i : ℕ) :
    walkState p q n x (a :: t) (i + 1) = walkState p q n (automatonVec p q n x [a]) t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    conv_lhs => rw [walkState]
    conv_rhs => rw [walkState]
    simp only [List.getElem?_cons_succ]
    cases t[i]? with
    | none => exact ih
    | some b => exact congrArg (fun z ↦ automatonVec p q n z [b]) ih

/-- Corollary 1: the `(n + 1)`-iterated RLD of `s` splits into the concatenation of single-input
iterated RLDs `iterRld p q y_i [s_i]` along the automaton walk `y_i = walkState ... i`. -/
theorem iterRld_eq_indexed_flatMap {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ), (∀ a ∈ s, 0 < a) →
      iterRld p q x s =
        (List.ofFn fun i : Fin s.length ↦
          iterRld p q (walkState p q (n + 1) x s i.1) [s[i.1]]).flatten
  | n, x, [], _ => by
    simp only [List.length_nil, List.ofFn_zero, List.flatten_nil]
    induction n with
    | zero => rfl
    | succ m ih =>
      obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
      exact ih v
  | n, x, a :: t, hs => by
    have ha : ∀ b ∈ [a], 0 < b := fun b hb ↦ by
      rw [List.mem_singleton.mp hb]; exact hs a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ih := iterRld_eq_indexed_flatMap hp hq (automatonVec p q (n + 1) x [a]) t ht
    have hsplit : iterRld p q x (a :: t) =
        iterRld p q x [a] ++ iterRld p q (automatonVec p q (n + 1) x [a]) t := by
      simpa using iterRld_append_of_pos hp hq x (s₁ := [a]) (s₂ := t) ha
    have hofFn : (List.ofFn fun i : Fin (a :: t).length ↦
          iterRld p q (walkState p q (n + 1) x (a :: t) i.1) [(a :: t)[i.1]]) =
        iterRld p q x [a] ::
          List.ofFn fun i : Fin t.length ↦
            iterRld p q
              (walkState p q (n + 1) (automatonVec p q (n + 1) x [a]) t i.1) [t[i.1]] := by
      refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
      rcases i with _ | j
      · simp
      · simp [walkState_cons]
    rw [hsplit, ih, hofFn, List.flatten_cons]

/-- List-recursion form of Corollary 1: `iterRld p q x s` as the flattened list of single-letter
emissions along `automatonTrace`. -/
def automatonTrace (p q n : ℕ) (x : List.Vector (Fin 2) n) :
    List ℕ → List (List.Vector (Fin 2) n)
  | [] => []
  | a :: s => x :: automatonTrace p q n (automatonVec p q n x [a]) s

@[simp, grind =]
theorem automatonTrace_nil (p q n : ℕ) (x : List.Vector (Fin 2) n) :
    automatonTrace p q n x [] = [] := rfl

@[simp, grind =]
theorem automatonTrace_cons (p q n : ℕ) (x : List.Vector (Fin 2) n) (a : ℕ) (s : List ℕ) :
    automatonTrace p q n x (a :: s) = x :: automatonTrace p q n (automatonVec p q n x [a]) s := rfl

theorem iterRld_eq_flatMap {p q : ℕ} (hp : 0 < p) (hq : 0 < q) {n : ℕ}
    (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) :
    iterRld p q x s =
      (List.zipWith (fun y a ↦ iterRld p q y [a])
        (automatonTrace p q (n + 1) x s) s).flatten := by
  induction s generalizing x with
  | nil =>
    simp only [automatonTrace_nil, List.zipWith_nil_left, List.flatten_nil]
    induction n with
    | zero => rfl
    | succ m ih =>
      obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
      exact ih v
  | cons a t ih =>
    have ha : ∀ b ∈ [a], 0 < b := fun b hb ↦ by
      rw [List.mem_singleton.mp hb]; exact hs a List.mem_cons_self
    have ht : ∀ b ∈ t, 0 < b := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have hsplit : iterRld p q x (a :: t) =
        iterRld p q x [a] ++ iterRld p q (automatonVec p q (n + 1) x [a]) t := by
      simpa using iterRld_append_of_pos hp hq x (s₁ := [a]) (s₂ := t) ha
    rw [hsplit, ih (automatonVec p q (n + 1) x [a]) ht, automatonTrace_cons, List.zipWith_cons_cons,
      List.flatten_cons]

private lemma odd_sum_iff_odd_length_of_forall_odd {s : List ℕ} (hodd : ∀ a ∈ s, Odd a) :
    Odd s.sum ↔ Odd s.length := by
  induction s with
  | nil => simp
  | cons a t ih =>
    have ha : Odd a := hodd a List.mem_cons_self
    have ht : Odd t.sum ↔ Odd t.length := ih fun b hb ↦ hodd b (List.mem_cons_of_mem a hb)
    rw [List.sum_cons, List.length_cons, Nat.odd_add, Nat.odd_add_one]
    simp [ha, ht, ← Nat.not_odd_iff_even]

private lemma even_sum_of_forall_even {s : List ℕ} (heven : ∀ a ∈ s, Even a) : Even s.sum := by
  induction s with
  | nil => simp
  | cons a t ih =>
    exact (heven a List.mem_cons_self).add (ih fun b hb ↦ heven b (List.mem_cons_of_mem a hb))

private theorem automatonVec_of_odd_odd_input {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp0 : 0 < p) (hq0 : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) {s : List ℕ},
      (∀ a ∈ s, 0 < a) → (∀ a ∈ s, Odd a) → Odd s.length →
      automatonVec p q n x s = x.map (· + 1)
  | 0, x, _, _, _, _ => List.Vector.eq_of_length_zero rfl _ _
  | _ + 1, x, s, hs0, hsodd, hslen => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    have hlen_odd : Odd ((rld a s).map (symVal p q)).length := by
      rw [List.length_map, length_rld]
      exact (odd_sum_iff_odd_length_of_forall_odd hsodd).mpr hslen
    have hent_odd : ∀ b ∈ (rld a s).map (symVal p q), Odd b := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      fin_cases c <;> simpa using ‹_›
    have hhead : oppEnd a (rld a s) = a + 1 := by
      rw [oppEnd_rld a hs0, ite_eq_right (Nat.not_even_iff_odd.mpr hslen)]
    rw [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons, hhead,
      automatonVec_of_odd_odd_input hp hq hp0 hq0 v (mem_map_symVal_pos hp0 hq0 _) hent_odd
        hlen_odd]
    rfl

/-- Remark 1 (odd/odd case): when both `p` and `q` are positive odd integers, every coordinate
of the automaton state flips on every input from `{p, q}`. -/
theorem automatonVec_singleton_of_odd_odd {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) (x : List.Vector (Fin 2) n) (a : Fin 2) :
    automatonVec p q n x [symVal p q a] = x.map (· + 1) := by
  refine automatonVec_of_odd_odd_input hp hq hp0 hq0 x ?_ ?_ (by simp)
  · intro b hb; rw [List.mem_singleton.mp hb]; exact symVal_pos hp0 hq0 a
  · intro b hb; rw [List.mem_singleton.mp hb]; fin_cases a <;> simpa using ‹_›

private theorem automatonVec_of_even_even_even_len {p q : ℕ} (hp : Even p) (hq : Even q)
    (hp0 : 0 < p) (hq0 : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) {s : List ℕ},
      (∀ a ∈ s, 0 < a) → (∀ a ∈ s, Even a) → Even s.length →
      automatonVec p q n x s = x
  | 0, x, _, _, _, _ => List.Vector.eq_of_length_zero rfl _ _
  | _ + 1, x, s, hs0, hseven, hslen => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    have hlen_even : Even ((rld a s).map (symVal p q)).length := by
      rw [List.length_map, length_rld]
      exact even_sum_of_forall_even hseven
    have hent_even : ∀ b ∈ (rld a s).map (symVal p q), Even b := by
      intro b hb
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp hb
      fin_cases c <;> simpa using ‹_›
    have hhead : oppEnd a (rld a s) = a := by
      rw [oppEnd_rld a hs0, ite_eq_left hslen]
    rw [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons, hhead,
      automatonVec_of_even_even_even_len hp hq hp0 hq0 v (mem_map_symVal_pos hp0 hq0 _) hent_even
        hlen_even]

/-- Remark 1 (even/even tail invariance): when both `p` and `q` are positive even integers,
every input from `{p, q}` leaves all coordinates beyond the first unchanged. -/
theorem automatonVec_singleton_of_even_even_tail {p q : ℕ} (hp : Even p) (hq : Even q)
    (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) (x : List.Vector (Fin 2) (n + 1)) (a : Fin 2) :
    (automatonVec p q (n + 1) x [symVal p q a]).tail = x.tail := by
  obtain ⟨c, v, rfl⟩ := List.Vector.exists_eq_cons x
  rw [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons, List.Vector.tail_cons]
  have hlen_even : Even ((rld c [symVal p q a]).map (symVal p q)).length := by
    rw [List.length_map, length_rld, List.sum_singleton]
    fin_cases a <;> simpa using ‹_›
  have hent_even : ∀ b ∈ (rld c [symVal p q a]).map (symVal p q), Even b := by
    intro b hb
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
    fin_cases d <;> simpa using ‹_›
  exact automatonVec_of_even_even_even_len hp hq hp0 hq0 v (mem_map_symVal_pos hp0 hq0 _)
    hent_even hlen_even

/-- Remark 1 (even/even first-coordinate flip): on any single input from `{p, q}`, the first
coordinate always flips even when both `p` and `q` are even. -/
theorem automatonVec_singleton_of_even_even_head {p q : ℕ} (hp0 : 0 < p) (hq0 : 0 < q)
    (n : ℕ) (x : List.Vector (Fin 2) (n + 1)) (a : Fin 2) :
    (automatonVec p q (n + 1) x [symVal p q a]).head = x.head + 1 := by
  obtain ⟨c, v, rfl⟩ := List.Vector.exists_eq_cons x
  rw [automatonVec_succ, List.Vector.head_cons, List.Vector.head_cons, oppEnd_rld]
  · simp
  · intro b hb; rw [List.mem_singleton.mp hb]; exact symVal_pos hp0 hq0 a

/-- Any two-letter input from `{p, q}` leaves the state unchanged when `p` and `q` are even. -/
theorem automatonVec_pair_of_even_even {p q : ℕ} (hp : Even p) (hq : Even q)
    (hp0 : 0 < p) (hq0 : 0 < q) (n : ℕ) (x : List.Vector (Fin 2) n) (a b : Fin 2) :
    automatonVec p q n x [symVal p q a, symVal p q b] = x := by
  refine automatonVec_of_even_even_even_len hp hq hp0 hq0 x ?_ ?_ (by simp)
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact symVal_pos hp0 hq0 _
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · fin_cases a <;> simpa using ‹_›
    · fin_cases b <;> simpa using ‹_›

/-- Explicit counterexample showing that when both `p` and `q` are even (`p = 2, q = 4`), the
automaton state changes on single inputs (Remark 1 holds for coordinates `i ≥ 2`, while
coordinate `1` flips on every single input). -/
theorem exists_even_even_state_changes :
    ∃ (p q : ℕ), 0 < p ∧ 0 < q ∧ Even p ∧ Even q ∧ p ≠ q ∧
      automatonNat p q [2, 2, 2] [2] = [4, 2, 2] ∧
      automatonNat p q [2, 2, 2] [2] ≠ [2, 2, 2] := by
  refine ⟨2, 4, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> decide

end AutomatonAction

/-! ### 3. Right-Acting Tree Automorphisms `AutOp` and Wreath API -/

section AutOp

/-- Right-acting automorphism group of the binary tree of depth `n`, realized as the
multiplicative opposite `(TruncatedTreeAut (Fin 2) n)ᵐᵒᵖ` so multiplication matches
`(f, A, B)(g, C, D)`. -/
abbrev AutOp (n : ℕ) : Type := (TruncatedTreeAut (Fin 2) n)ᵐᵒᵖ

scoped instance instFiniteAutOp (n : ℕ) : Finite (AutOp n) :=
  Finite.of_equiv (TruncatedTreeAut (Fin 2) n) MulOpposite.opEquiv

/-- Root-flip indicator `g_f : ZMod 2` of `g : AutOp (n + 1)`. -/
def rootFlip {n : ℕ} (g : AutOp (n + 1)) : ZMod 2 :=
  if (MulOpposite.unop g).firstLevelPerm 0 = 0 then 0 else 1

/-- Definitional unfolding of `rootFlip`. -/
theorem rootFlip_def {n : ℕ} (g : AutOp (n + 1)) :
    rootFlip g = if (MulOpposite.unop g).firstLevelPerm 0 = 0 then 0 else 1 := rfl

/-- Left subtree section `g_L : AutOp n` (at letter `0`) of `g : AutOp (n + 1)`. -/
def leftSub {n : ℕ} (g : AutOp (n + 1)) : AutOp n :=
  MulOpposite.op ((MulOpposite.unop g).restrictLetter 0)

/-- Definitional unfolding of `leftSub`. -/
theorem leftSub_def {n : ℕ} (g : AutOp (n + 1)) :
    leftSub g = MulOpposite.op ((MulOpposite.unop g).restrictLetter 0) := rfl

/-- Right subtree section `g_R : AutOp n` (at letter `1`) of `g : AutOp (n + 1)`. -/
def rightSub {n : ℕ} (g : AutOp (n + 1)) : AutOp n :=
  MulOpposite.op ((MulOpposite.unop g).restrictLetter 1)

/-- Definitional unfolding of `rightSub`. -/
theorem rightSub_def {n : ℕ} (g : AutOp (n + 1)) :
    rightSub g = MulOpposite.op ((MulOpposite.unop g).restrictLetter 1) := rfl

/-- Wreath constructor `(f, A, B) : AutOp (n + 1)` with root flip `f : ZMod 2` and left/right
sub-automorphisms `A, B : AutOp n`. -/
def wreathMkOp {n : ℕ} (f : ZMod 2) (A B : AutOp n) : AutOp (n + 1) :=
  MulOpposite.op <|
    TruncatedTreeAut.wreathMk
      (if f = 0 then 1 else Equiv.swap 0 1)
      (fun i ↦ if i = 0 then MulOpposite.unop A else MulOpposite.unop B)

/-- Definitional unfolding of `wreathMkOp`. -/
theorem wreathMkOp_def {n : ℕ} (f : ZMod 2) (A B : AutOp n) :
    wreathMkOp f A B =
      MulOpposite.op
        (TruncatedTreeAut.wreathMk
          (if f = 0 then 1 else Equiv.swap 0 1)
          (fun i ↦ if i = 0 then MulOpposite.unop A else MulOpposite.unop B)) := rfl

/-- The pure root-flip element `(1, 1, 1) : AutOp (n + 1)`. -/
def flipRoot (n : ℕ) : AutOp (n + 1) :=
  wreathMkOp 1 1 1

/-- Definitional unfolding of `flipRoot`. -/
theorem flipRoot_def (n : ℕ) : flipRoot n = wreathMkOp (n := n) 1 1 1 := rfl

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma perm_fin2_firstLevel_spec (σ : Equiv.Perm (Fin 2)) :
    (σ 0 = 0 ∧ σ = 1) ∨ (σ 0 = 1 ∧ σ = Equiv.swap 0 1) := by
  rcases fin2_eq_zero_or_one (σ 0) with h0 | h0
  · refine Or.inl ⟨h0, Equiv.ext fun x ↦ ?_⟩
    fin_cases x
    · exact h0
    · rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)
      · exact h1
  · refine Or.inr ⟨h0, Equiv.ext fun x ↦ ?_⟩
    fin_cases x
    · simpa using h0
    · rcases fin2_eq_zero_or_one (σ 1) with h1 | h1
      · exact h1
      · exact absurd (σ.injective (h0.trans h1.symm)) (by decide)

@[simp, grind =]
theorem rootFlip_wreathMkOp {n : ℕ} (f : ZMod 2) (A B : AutOp n) :
    rootFlip (wreathMkOp f A B) = f := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one f with rfl | rfl
  · change (if (TruncatedTreeAut.wreathMk (if (0 : ZMod 2) = 0 then 1 else Equiv.swap 0 1)
        (fun i ↦ if i = 0 then MulOpposite.unop A else MulOpposite.unop B)).firstLevelPerm 0 = 0
      then 0 else 1) = (0 : ZMod 2)
    rw [TruncatedTreeAut.firstLevelPerm_wreathMk, ite_eq_left rfl]
    rfl
  · change (if (TruncatedTreeAut.wreathMk (if (1 : ZMod 2) = 0 then 1 else Equiv.swap 0 1)
        (fun i ↦ if i = 0 then MulOpposite.unop A else MulOpposite.unop B)).firstLevelPerm 0 = 0
      then 0 else 1) = (1 : ZMod 2)
    rw [TruncatedTreeAut.firstLevelPerm_wreathMk, ite_eq_right h10]
    rfl

@[simp, grind =]
theorem leftSub_wreathMkOp {n : ℕ} (f : ZMod 2) (A B : AutOp n) :
    leftSub (wreathMkOp f A B) = A := by
  simp [leftSub, wreathMkOp]

@[simp, grind =]
theorem rightSub_wreathMkOp {n : ℕ} (f : ZMod 2) (A B : AutOp n) :
    rightSub (wreathMkOp f A B) = B := by
  simp [rightSub, wreathMkOp]

@[simp, grind =]
theorem wreathMkOp_eta {n : ℕ} (g : AutOp (n + 1)) :
    wreathMkOp (rootFlip g) (leftSub g) (rightSub g) = g := by
  apply MulOpposite.unop_injective
  simp only [wreathMkOp, MulOpposite.unop_op, rootFlip, leftSub, rightSub]
  apply TruncatedTreeAut.ext_succ
  · rw [TruncatedTreeAut.firstLevelPerm_wreathMk]
    rcases perm_fin2_firstLevel_spec (MulOpposite.unop g).firstLevelPerm with ⟨h0, hσ⟩ | ⟨h0, hσ⟩
    · simp [hσ]
    · simp [hσ]
  · intro x
    rw [TruncatedTreeAut.restrictLetter_wreathMk]
    fin_cases x <;> rfl

/-- Extensionality on `AutOp (n + 1)` via `rootFlip`, `leftSub`, and `rightSub`. -/
theorem ext_op {n : ℕ} {g h : AutOp (n + 1)}
    (hf : rootFlip g = rootFlip h) (hL : leftSub g = leftSub h) (hR : rightSub g = rightSub h) :
    g = h := by
  rw [← wreathMkOp_eta g, ← wreathMkOp_eta h, hf, hL, hR]

/-- Extensionality on `AutOp n` via the action on `List.Vector (Fin 2) n`. -/
theorem ext_autOp {n : ℕ} {g h : AutOp n}
    (H : ∀ x : List.Vector (Fin 2) n, MulOpposite.unop g • x = MulOpposite.unop h • x) :
    g = h := by
  apply MulOpposite.unop_injective
  apply TruncatedTreeAut.bottomHom_injective
  ext1 x
  have hx := H x
  rw [TruncatedTreeAut.smul_eq_levelPerm le_rfl, TruncatedTreeAut.smul_eq_levelPerm le_rfl] at hx
  exact hx

@[simp, grind =]
theorem rootFlip_one (n : ℕ) : rootFlip (1 : AutOp (n + 1)) = 0 := by
  simp [rootFlip]

@[simp, grind =]
theorem leftSub_one (n : ℕ) : leftSub (1 : AutOp (n + 1)) = 1 := by
  simp [leftSub]

@[simp, grind =]
theorem rightSub_one (n : ℕ) : rightSub (1 : AutOp (n + 1)) = 1 := by
  simp [rightSub]

@[simp, grind =]
theorem wreathMkOp_one (n : ℕ) : wreathMkOp (n := n) 0 1 1 = 1 := by
  refine ext_op ?_ ?_ ?_ <;> simp

/-- Exact wreath multiplication law in `AutOp (n + 1)`:
`(f, A, B)(g, C, D) = (f + g, A C, B D)` if `f = 0`, and `(f + g, A D, B C)` if `f = 1`. -/
theorem wreathMkOp_mul {n : ℕ} (f g : ZMod 2) (A B C D : AutOp n) :
    wreathMkOp f A B * wreathMkOp g C D =
      wreathMkOp (f + g) (if f = 0 then A * C else A * D) (if f = 0 then B * D else B * C) := by
  apply MulOpposite.unop_injective
  rw [MulOpposite.unop_mul]
  simp only [wreathMkOp, MulOpposite.unop_op, TruncatedTreeAut.wreathMk_mul]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_eq_zero_or_one f with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one g with rfl | rfl
  · refine TruncatedTreeAut.ext_succ ?_ fun x ↦ ?_
    · simp
    · fin_cases x <;> simp [MulOpposite.unop_mul]
  · refine TruncatedTreeAut.ext_succ ?_ fun x ↦ ?_
    · simp [h10]
    · fin_cases x <;> simp [MulOpposite.unop_mul]
  · refine TruncatedTreeAut.ext_succ ?_ fun x ↦ ?_
    · simp [h10]
    · fin_cases x <;> simp [h10, MulOpposite.unop_mul]
  · refine TruncatedTreeAut.ext_succ ?_ fun x ↦ ?_
    · simp [h10, h11]
    · fin_cases x <;> simp [h10, MulOpposite.unop_mul]

@[simp, grind =]
theorem wreathMkOp_zero_mul {n : ℕ} (g : ZMod 2) (A B C D : AutOp n) :
    wreathMkOp 0 A B * wreathMkOp g C D = wreathMkOp g (A * C) (B * D) := by
  rw [wreathMkOp_mul, ite_eq_left rfl, ite_eq_left rfl, zero_add]

@[simp, grind =]
theorem wreathMkOp_one_mul {n : ℕ} (g : ZMod 2) (A B C D : AutOp n) :
    wreathMkOp 1 A B * wreathMkOp g C D = wreathMkOp (1 + g) (A * D) (B * C) := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [wreathMkOp_mul, ite_eq_right h10, ite_eq_right h10]

@[simp, grind =]
theorem rootFlip_mul {n : ℕ} (g h : AutOp (n + 1)) :
    rootFlip (g * h) = rootFlip g + rootFlip h := by
  conv_lhs => rw [← wreathMkOp_eta g, ← wreathMkOp_eta h, wreathMkOp_mul, rootFlip_wreathMkOp]

@[simp, grind =]
theorem rootFlip_inv {n : ℕ} (g : AutOp (n + 1)) : rootFlip g⁻¹ = rootFlip g := by
  have h := rootFlip_mul g⁻¹ g
  rw [inv_mul_cancel, rootFlip_one] at h
  have h2 : (0 : ZMod 2) + rootFlip g = (rootFlip g⁻¹ + rootFlip g) + rootFlip g :=
    congrArg (· + rootFlip g) h
  have hzero : rootFlip g + rootFlip g = 0 := by
    rcases zmod2_eq_zero_or_one (rootFlip g) with hz | hz <;> rw [hz] <;> decide
  simpa [add_assoc, hzero] using h2.symm

@[simp, grind =]
theorem leftSub_mul {n : ℕ} (g h : AutOp (n + 1)) :
    leftSub (g * h) =
      if rootFlip g = 0 then leftSub g * leftSub h else leftSub g * rightSub h := by
  conv_lhs => rw [← wreathMkOp_eta g, ← wreathMkOp_eta h, wreathMkOp_mul, leftSub_wreathMkOp]

@[simp, grind =]
theorem rightSub_mul {n : ℕ} (g h : AutOp (n + 1)) :
    rightSub (g * h) =
      if rootFlip g = 0 then rightSub g * rightSub h else rightSub g * leftSub h := by
  conv_lhs => rw [← wreathMkOp_eta g, ← wreathMkOp_eta h, wreathMkOp_mul, rightSub_wreathMkOp]

theorem leftSub_mul_of_zero {n : ℕ} {g : AutOp (n + 1)} (hg : rootFlip g = 0)
    (h : AutOp (n + 1)) : leftSub (g * h) = leftSub g * leftSub h := by
  rw [leftSub_mul, ite_eq_left hg]

theorem leftSub_mul_of_one {n : ℕ} {g : AutOp (n + 1)} (hg : rootFlip g = 1)
    (h : AutOp (n + 1)) : leftSub (g * h) = leftSub g * rightSub h := by
  rw [leftSub_mul, hg, ite_eq_right (by decide)]

theorem rightSub_mul_of_zero {n : ℕ} {g : AutOp (n + 1)} (hg : rootFlip g = 0)
    (h : AutOp (n + 1)) : rightSub (g * h) = rightSub g * rightSub h := by
  rw [rightSub_mul, ite_eq_left hg]

theorem rightSub_mul_of_one {n : ℕ} {g : AutOp (n + 1)} (hg : rootFlip g = 1)
    (h : AutOp (n + 1)) : rightSub (g * h) = rightSub g * leftSub h := by
  rw [rightSub_mul, hg, ite_eq_right (by decide)]

@[simp, grind =]
theorem wreathMkOp_inv {n : ℕ} (f : ZMod 2) (A B : AutOp n) :
    (wreathMkOp f A B)⁻¹ =
      wreathMkOp f (if f = 0 then A⁻¹ else B⁻¹) (if f = 0 then B⁻¹ else A⁻¹) := by
  apply inv_eq_of_mul_eq_one_right
  rcases zmod2_eq_zero_or_one f with rfl | rfl
  · simp
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [ite_eq_right h10, ite_eq_right h10, wreathMkOp_one_mul, h11, mul_inv_cancel,
      mul_inv_cancel, wreathMkOp_one]

@[simp, grind =]
theorem leftSub_inv {n : ℕ} (g : AutOp (n + 1)) :
    leftSub g⁻¹ = if rootFlip g = 0 then (leftSub g)⁻¹ else (rightSub g)⁻¹ := by
  conv_lhs => rw [← wreathMkOp_eta g, wreathMkOp_inv, leftSub_wreathMkOp]

@[simp, grind =]
theorem rightSub_inv {n : ℕ} (g : AutOp (n + 1)) :
    rightSub g⁻¹ = if rootFlip g = 0 then (rightSub g)⁻¹ else (leftSub g)⁻¹ := by
  conv_lhs => rw [← wreathMkOp_eta g, wreathMkOp_inv, rightSub_wreathMkOp]

@[simp, grind =]
theorem rootFlip_flipRoot (n : ℕ) : rootFlip (flipRoot n) = 1 := by
  simp [flipRoot]

@[simp, grind =]
theorem leftSub_flipRoot (n : ℕ) : leftSub (flipRoot n) = 1 := by
  simp [flipRoot]

@[simp, grind =]
theorem rightSub_flipRoot (n : ℕ) : rightSub (flipRoot n) = 1 := by
  simp [flipRoot]

@[simp, grind =]
theorem flipRoot_sq (n : ℕ) : flipRoot n ^ 2 = 1 := by
  rw [sq, flipRoot, wreathMkOp_one_mul, show (1 + 1 : ZMod 2) = 0 by decide]
  refine ext_op ?_ ?_ ?_ <;> simp

@[simp, grind =]
theorem flipRoot_inv (n : ℕ) : (flipRoot n)⁻¹ = flipRoot n :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, flipRoot_sq])

/-- Root-flip homomorphism `AutOp (n + 1) →* Multiplicative (ZMod 2)`. -/
def rootFlipHom (n : ℕ) : AutOp (n + 1) →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (rootFlip g)
  map_one' := by simp
  map_mul' g h := by simp [ofAdd_add]

@[simp, grind =]
theorem rootFlipHom_apply (n : ℕ) (g : AutOp (n + 1)) :
    rootFlipHom n g = Multiplicative.ofAdd (rootFlip g) := rfl

/-- Action of `(wreathMkOp f A B).unop` on `x₀ ::ᵥ xs` flips `x₀` iff `f ≠ 0` and applies `A`
on `x₀ = 0` or `B` on `x₀ = 1` to the tail `xs`. -/
theorem smul_unop_wreathMkOp {n : ℕ} (f : ZMod 2) (A B : AutOp n) (x₀ : Fin 2)
    (xs : List.Vector (Fin 2) n) :
    MulOpposite.unop (wreathMkOp f A B) • (x₀ ::ᵥ xs) =
      (if f = 0 then x₀ else x₀ + 1) ::ᵥ
        ((MulOpposite.unop (if x₀ = 0 then A else B)) • xs) := by
  apply List.Vector.eq
  let σ : Equiv.Perm (Fin 2) := if f = 0 then 1 else Equiv.swap 0 1
  let sec : Fin 2 → TruncatedTreeAut (Fin 2) n :=
    fun i ↦ if i = 0 then MulOpposite.unop A else MulOpposite.unop B
  change ((TruncatedTreeAut.wreathMk σ sec) • (x₀ ::ᵥ xs)).toList = _
  rw [TruncatedTreeAut.wreathMk_def, TruncatedTreeAut.smul_eq_levelPerm le_rfl,
    TruncatedTreeAut.levelPerm_truncHom, TreeAut.levelHom_toList, List.Vector.toList_cons,
    TreeAut.wreathMk_cons, TruncatedTreeAut.extendHom_apply_of_le le_rfl]
  have hfst : σ x₀ = if f = 0 then x₀ else x₀ + 1 := by
    dsimp only [σ]
    fin_cases f <;> fin_cases x₀ <;> rfl
  have hsec : sec x₀ = MulOpposite.unop (if x₀ = 0 then A else B) := by
    dsimp only [sec]
    fin_cases x₀ <;> rfl
  rw [hfst, hsec, ← TruncatedTreeAut.smul_eq_levelPerm le_rfl]
  rfl

end AutOp

/-! ### 4. Invertibility of `A_n^{p,q}` (Lemma 1) and Realization in `AutOp n` -/

section Invertibility

/-- Explicit recursive inverse `A_n^{-1}(x, s)` from Lemma 1:
for `|s|` even, `(x₁, A_{n-1}^{-1}(x_{2:n}, RLD(x₁, s)))`;
for `|s|` odd, `(opp x₁, A_{n-1}^{-1}(x_{2:n}, RLD(opp x₁, s)))`. -/
def automatonInvVec (p q : ℕ) :
    ∀ n : ℕ, List.Vector (Fin 2) n → List ℕ → List.Vector (Fin 2) n
  | 0, _, _ => .nil
  | n + 1, x, s =>
    let x₀ := if Even s.length then x.head else x.head + 1
    x₀ ::ᵥ automatonInvVec p q n x.tail ((rld x₀ s).map (symVal p q))

@[simp, grind =]
theorem automatonInvVec_zero (p q : ℕ) (x : List.Vector (Fin 2) 0) (s : List ℕ) :
    automatonInvVec p q 0 x s = .nil := rfl

@[simp, grind =]
theorem automatonInvVec_succ (p q n : ℕ) (x : List.Vector (Fin 2) (n + 1)) (s : List ℕ) :
    automatonInvVec p q (n + 1) x s =
      (if Even s.length then x.head else x.head + 1) ::ᵥ
        automatonInvVec p q n x.tail
          ((rld (if Even s.length then x.head else x.head + 1) s).map (symVal p q)) := rfl

/-- Left inverse identity for `automatonInvVec`. -/
theorem automatonInvVec_automatonVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) {s : List ℕ},
      (∀ a ∈ s, 0 < a) → automatonInvVec p q n (automatonVec p q n x s) s = x
  | 0, x, _, _ => List.Vector.eq_of_length_zero rfl _ _
  | n + 1, x, s, hs => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    simp only [automatonVec_succ, automatonInvVec_succ, List.Vector.head_cons,
      List.Vector.tail_cons, oppEnd_rld a hs]
    have hfst : (if Even s.length then if Even s.length then a else a + 1
        else (if Even s.length then a else a + 1) + 1) = a := by
      split_ifs <;> simp [add_assoc]
    rw [hfst, automatonInvVec_automatonVec hp hq v (mem_map_symVal_pos hp hq _)]

/-- Right inverse identity for `automatonInvVec`. -/
theorem automatonVec_automatonInvVec {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ {n : ℕ} (x : List.Vector (Fin 2) n) {s : List ℕ},
      (∀ a ∈ s, 0 < a) → automatonVec p q n (automatonInvVec p q n x s) s = x
  | 0, x, _, _ => List.Vector.eq_of_length_zero rfl _ _
  | n + 1, x, s, hs => by
    obtain ⟨a, v, rfl⟩ := List.Vector.exists_eq_cons x
    let x₀ := if Even s.length then a else a + 1
    simp only [automatonInvVec_succ, automatonVec_succ, List.Vector.head_cons,
      List.Vector.tail_cons]
    have hfst : oppEnd x₀ (rld x₀ s) = a := by
      rw [oppEnd_rld x₀ hs]
      dsimp only [x₀]
      split_ifs <;> simp [add_assoc]
    rw [hfst, automatonVec_automatonInvVec hp hq v (mem_map_symVal_pos hp hq _)]

/-- Lemma 1 (permutation on level `n`): for every positive-entry sequence `s`,
`A_n^{p,q}(-, s)` is an invertible permutation of `List.Vector (Fin 2) n`. -/
def automatonPerm (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) : Equiv.Perm (List.Vector (Fin 2) n) where
  toFun x := automatonVec p q n x s
  invFun x := automatonInvVec p q n x s
  left_inv x := automatonInvVec_automatonVec hp hq x hs
  right_inv x := automatonVec_automatonInvVec hp hq x hs

@[simp, grind =]
theorem automatonPerm_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (x : List.Vector (Fin 2) n) :
    automatonPerm p q hp hq n s hs x = automatonVec p q n x s := rfl

@[simp, grind =]
theorem automatonPerm_symm_apply (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (x : List.Vector (Fin 2) n) :
    (automatonPerm p q hp hq n s hs).symm x = automatonInvVec p q n x s := rfl

/-- Prefix preservation of `automatonVec` across tree levels. -/
theorem automatonVec_isPrefix (p q : ℕ) (s : List ℕ) :
    ∀ {m k : ℕ} (v : List.Vector (Fin 2) m) (w : List.Vector (Fin 2) k),
      v.toList <+: w.toList →
      (automatonVec p q m v s).toList <+: (automatonVec p q k w s).toList
  | 0, _, v, _, _ => by
    rw [List.Vector.eq_of_length_zero rfl v .nil, automatonVec_zero, List.Vector.toList_nil]
    exact List.nil_prefix
  | _ + 1, 0, v, w, hvw => by
    have hlen := hvw.length_le
    have hv := v.toList_length
    have hw := w.toList_length
    omega
  | m + 1, k + 1, v, w, hvw => by
    obtain ⟨a, v', rfl⟩ := List.Vector.exists_eq_cons v
    obtain ⟨b, w', rfl⟩ := List.Vector.exists_eq_cons w
    simp only [List.Vector.toList_cons, List.cons_prefix_cons] at hvw
    rcases hvw with ⟨rfl, hvw'⟩
    simp only [automatonVec_succ, List.Vector.head_cons, List.Vector.tail_cons,
      List.Vector.toList_cons]
    exact List.cons_prefix_cons.mpr
      ⟨rfl, automatonVec_isPrefix p q ((rld a s).map (symVal p q)) v' w' hvw'⟩

/-- The truncated tree automorphism in `AutOp n` induced by `A_n^{p,q}(-, s)`. -/
def automatonTreeAut (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) : AutOp n :=
  MulOpposite.op
    ⟨fun k ↦ automatonPerm p q hp hq k.1 s hs, fun _ _ v w hvw ↦
      automatonVec_isPrefix p q s v w hvw⟩

/-- `automatonTreeAut` acts on `List.Vector (Fin 2) n` via `automatonVec`. -/
@[grind =]
theorem smul_unop_automatonTreeAut (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (s : List ℕ) (hs : ∀ a ∈ s, 0 < a) (x : List.Vector (Fin 2) n) :
    MulOpposite.unop (automatonTreeAut p q hp hq n s hs) • x = automatonVec p q n x s := by
  rw [TruncatedTreeAut.smul_eq_levelPerm le_rfl]
  rfl

private theorem automatonTreeAut_congr {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {s₁ s₂ : List ℕ} (h : s₁ = s₂)
    (hs₁ : ∀ a ∈ s₁, 0 < a) (hs₂ : ∀ a ∈ s₂, 0 < a) :
    automatonTreeAut p q hp hq n s₁ hs₁ = automatonTreeAut p q hp hq n s₂ hs₂ := by
  subst h; rfl

@[simp, grind =]
theorem automatonTreeAut_nil (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (hs : ∀ a ∈ ([] : List ℕ), 0 < a) :
    automatonTreeAut p q hp hq n [] hs = 1 := by
  apply ext_autOp
  intro x
  rw [smul_unop_automatonTreeAut, automatonVec_nil, MulOpposite.unop_one, one_smul]

theorem automatonTreeAut_append (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {s₁ s₂ : List ℕ} (hs₁ : ∀ a ∈ s₁, 0 < a) (hs₂ : ∀ a ∈ s₂, 0 < a) :
    automatonTreeAut p q hp hq n (s₁ ++ s₂)
        (fun a ha ↦ (List.mem_append.mp ha).elim (hs₁ a) (hs₂ a)) =
      automatonTreeAut p q hp hq n s₁ hs₁ * automatonTreeAut p q hp hq n s₂ hs₂ := by
  apply ext_autOp
  intro x
  rw [MulOpposite.unop_mul, mul_smul, smul_unop_automatonTreeAut, smul_unop_automatonTreeAut,
    smul_unop_automatonTreeAut, automatonVec_append_of_pos hp hq x hs₁]

theorem automatonTreeAut_replicate (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {a : ℕ} (ha : 0 < a) (k : ℕ) :
    automatonTreeAut p q hp hq n (List.replicate k a)
        (fun _ hb ↦ (List.eq_of_mem_replicate hb) ▸ ha) =
      automatonTreeAut p q hp hq n [a] (fun _ hb ↦ (List.mem_singleton.mp hb) ▸ ha) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrep : List.replicate (k + 1) a = [a] ++ List.replicate k a := by
      rw [List.replicate_succ, ← List.singleton_append]
    have ha1' : ∀ b ∈ ([a] : List ℕ), 0 < b := fun _ hb ↦ (List.mem_singleton.mp hb) ▸ ha
    have hak : ∀ b ∈ List.replicate k a, 0 < b := fun _ hb ↦ (List.eq_of_mem_replicate hb) ▸ ha
    rw [automatonTreeAut_congr hp hq n hrep _
        (fun b hb ↦ (List.mem_append.mp hb).elim (ha1' b) (hak b)),
      automatonTreeAut_append p q hp hq n ha1' hak, ih, pow_succ']

end Invertibility

/-! ### 5. The Transformation Group `K_n^{p,q}` (Section 3.2) -/

section KGroupSection

mutual
  /-- Recursive generator `[p]_n : AutOp n` defined by `[p]_0 = 1` and
  `[p]_{n+1} = (1, [p]_n^p, [q]_n^p)`. -/
  def genP (p q : ℕ) : (n : ℕ) → AutOp n
    | 0 => 1
    | n + 1 => wreathMkOp 1 (genP p q n ^ p) (genQ p q n ^ p)

  /-- Recursive generator `[q]_n : AutOp n` defined by `[q]_0 = 1` and
  `[q]_{n+1} = (1, [p]_n^q, [q]_n^q)`. -/
  def genQ (p q : ℕ) : (n : ℕ) → AutOp n
    | 0 => 1
    | n + 1 => wreathMkOp 1 (genP p q n ^ q) (genQ p q n ^ q)
end

@[simp, grind =] theorem genP_zero (p q : ℕ) : genP p q 0 = 1 := by simp [genP]
@[simp, grind =] theorem genQ_zero (p q : ℕ) : genQ p q 0 = 1 := by simp [genQ]

@[simp, grind =]
theorem genP_succ (p q n : ℕ) :
    genP p q (n + 1) = wreathMkOp 1 (genP p q n ^ p) (genQ p q n ^ p) := by
  rw [genP]

@[simp, grind =]
theorem genQ_succ (p q n : ℕ) :
    genQ p q (n + 1) = wreathMkOp 1 (genP p q n ^ q) (genQ p q n ^ q) := by
  rw [genQ]

@[grind =] theorem genP_one (p q : ℕ) : genP p q 1 = flipRoot 0 := by simp [flipRoot]
@[grind =] theorem genQ_one (p q : ℕ) : genQ p q 1 = flipRoot 0 := by simp [flipRoot]

@[grind =] theorem rootFlip_genP (p q n : ℕ) : rootFlip (genP p q (n + 1)) = 1 := by simp
@[grind =] theorem rootFlip_genQ (p q n : ℕ) : rootFlip (genQ p q (n + 1)) = 1 := by simp

@[grind =]
theorem leftSub_genP (p q n : ℕ) : leftSub (genP p q (n + 1)) = genP p q n ^ p := by simp

@[grind =]
theorem rightSub_genP (p q n : ℕ) : rightSub (genP p q (n + 1)) = genQ p q n ^ p := by simp

@[grind =]
theorem leftSub_genQ (p q n : ℕ) : leftSub (genQ p q (n + 1)) = genP p q n ^ q := by simp

@[grind =]
theorem rightSub_genQ (p q n : ℕ) : rightSub (genQ p q (n + 1)) = genQ p q n ^ q := by simp

/-- The transformation group `K_n^{p,q} ≤ AutOp n` generated by `[p]_n` and `[q]_n`. -/
def KGroup (p q n : ℕ) : Subgroup (AutOp n) :=
  Subgroup.closure {genP p q n, genQ p q n}

/-- Definitional unfolding of `KGroup`. -/
theorem KGroup_def (p q n : ℕ) :
    KGroup p q n = Subgroup.closure {genP p q n, genQ p q n} := rfl

@[simp]
theorem genP_mem_KGroup (p q n : ℕ) : genP p q n ∈ KGroup p q n :=
  Subgroup.subset_closure (by simp)

@[simp]
theorem genQ_mem_KGroup (p q n : ℕ) : genQ p q n ∈ KGroup p q n :=
  Subgroup.subset_closure (by simp)

private theorem automatonTreeAut_singleton_symVal {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ (n : ℕ) (a : Fin 2) (ha : ∀ b ∈ [symVal p q a], 0 < b),
      automatonTreeAut p q hp hq n [symVal p q a] ha =
        if a = 0 then genP p q n else genQ p q n
  | 0, a, _ => Subsingleton.elim _ _
  | n + 1, a, ha => by
    apply ext_autOp
    intro x
    obtain ⟨x₀, xs, rfl⟩ := List.Vector.exists_eq_cons x
    have hnot : ¬ Even ([symVal p q a] : List ℕ).length := by simp
    rw [smul_unop_automatonTreeAut, automatonVec_succ, List.Vector.head_cons,
      List.Vector.tail_cons, oppEnd_rld x₀ ha, ite_eq_right hnot]
    have hrld : (rld x₀ [symVal p q a]).map (symVal p q) =
        List.replicate (symVal p q a) (symVal p q x₀) := by
      simp [rld]
    rw [hrld]
    have hrep : automatonVec p q n xs (List.replicate (symVal p q a) (symVal p q x₀)) =
        MulOpposite.unop (if x₀ = 0 then genP p q n ^ symVal p q a
          else genQ p q n ^ symVal p q a) • xs := by
      have hxs := smul_unop_automatonTreeAut p q hp hq n
        (List.replicate (symVal p q a) (symVal p q x₀))
        (fun b hb ↦ (List.eq_of_mem_replicate hb) ▸ symVal_pos hp hq x₀) xs
      rw [automatonTreeAut_replicate p q hp hq n (symVal_pos hp hq x₀)] at hxs
      have hih := automatonTreeAut_singleton_symVal hp hq n x₀
        (fun b hb ↦ (List.mem_singleton.mp hb) ▸ symVal_pos hp hq x₀)
      rw [← hxs, hih]
      fin_cases x₀ <;> rfl
    rw [hrep]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    fin_cases a
    · change (x₀ + 1) ::ᵥ MulOpposite.unop (if x₀ = 0 then genP p q n ^ p
          else genQ p q n ^ p) • xs =
        MulOpposite.unop (genP p q (n + 1)) • (x₀ ::ᵥ xs)
      rw [genP_succ, smul_unop_wreathMkOp, ite_eq_right h10]
    · change (x₀ + 1) ::ᵥ MulOpposite.unop (if x₀ = 0 then genP p q n ^ q
          else genQ p q n ^ q) • xs =
        MulOpposite.unop (genQ p q (n + 1)) • (x₀ ::ᵥ xs)
      rw [genQ_succ, smul_unop_wreathMkOp, ite_eq_right h10]

/-- Single-letter automaton transition on `[p]` equals `genP p q n`. -/
@[simp, grind =]
theorem automatonTreeAut_singleton_p {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (ha : ∀ b ∈ [p], 0 < b) :
    automatonTreeAut p q hp hq n [p] ha = genP p q n :=
  automatonTreeAut_singleton_symVal hp hq n 0 ha

/-- Single-letter automaton transition on `[q]` equals `genQ p q n`. -/
@[simp, grind =]
theorem automatonTreeAut_singleton_q {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    (ha : ∀ b ∈ [q], 0 < b) :
    automatonTreeAut p q hp hq n [q] ha = genQ p q n :=
  automatonTreeAut_singleton_symVal hp hq n 1 ha

/-- Every word `s` over `{p, q}` maps under `automatonTreeAut` into `KGroup p q n`. -/
theorem automatonTreeAut_mem_KGroup {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {s : List ℕ} (hs : ∀ a ∈ s, a = p ∨ a = q) :
    automatonTreeAut p q hp hq n s
        (fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)) ∈
      KGroup p q n := by
  induction s with
  | nil =>
    rw [automatonTreeAut_nil]
    exact Subgroup.one_mem _
  | cons a t ih =>
    have ha : a = p ∨ a = q := hs a List.mem_cons_self
    have ht : ∀ b ∈ t, b = p ∨ b = q := fun b hb ↦ hs b (List.mem_cons_of_mem a hb)
    have ha_pos : ∀ b ∈ [a], 0 < b := fun b hb ↦ by
      rw [List.mem_singleton.mp hb]; exact ha.elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
    have ht_pos : ∀ b ∈ t, 0 < b := fun b hb ↦ (ht b hb).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
    have hsplit : automatonTreeAut p q hp hq n (a :: t)
          (fun b hb ↦ (hs b hb).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)) =
        automatonTreeAut p q hp hq n [a] ha_pos * automatonTreeAut p q hp hq n t ht_pos := by
      simpa using automatonTreeAut_append p q hp hq n ha_pos ht_pos
    rw [hsplit]
    refine Subgroup.mul_mem _ ?_ (ih ht)
    rcases ha with hap | haq
    · have ha1 : [a] = [p] := by rw [hap]
      have hp_pos : ∀ b ∈ [p], 0 < b := fun b hb ↦ (List.mem_singleton.mp hb) ▸ hp
      rw [automatonTreeAut_congr hp hq n ha1 ha_pos hp_pos,
        automatonTreeAut_singleton_p hp hq n hp_pos]
      exact genP_mem_KGroup p q n
    · have ha1 : [a] = [q] := by rw [haq]
      have hq_pos : ∀ b ∈ [q], 0 < b := fun b hb ↦ (List.mem_singleton.mp hb) ▸ hq
      rw [automatonTreeAut_congr hp hq n ha1 ha_pos hq_pos,
        automatonTreeAut_singleton_q hp hq n hq_pos]
      exact genQ_mem_KGroup p q n

/-- Every element of `KGroup p q n` is induced by some input word `s` over `{p, q}` (since
`AutOp n` is finite, inverses of generators equal finite positive powers). -/
theorem mem_KGroup_iff_exists_input {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (n : ℕ)
    {g : AutOp n} :
    g ∈ KGroup p q n ↔
      ∃ (s : List ℕ) (hs : ∀ a ∈ s, a = p ∨ a = q),
        automatonTreeAut p q hp hq n s
          (fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)) = g := by
  constructor
  · intro hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with rfl | rfl
      · exact ⟨[p], by simp, automatonTreeAut_singleton_p hp hq n _⟩
      · exact ⟨[q], by simp, automatonTreeAut_singleton_q hp hq n _⟩
    | one => exact ⟨[], by simp, automatonTreeAut_nil p q hp hq n _⟩
    | mul _ _ _ _ ih1 ih2 =>
      obtain ⟨s₁, hs₁, rfl⟩ := ih1
      obtain ⟨s₂, hs₂, rfl⟩ := ih2
      refine ⟨s₁ ++ s₂, fun a ha ↦ (List.mem_append.mp ha).elim (hs₁ a) (hs₂ a), ?_⟩
      exact automatonTreeAut_append p q hp hq n _ _
    | inv x _ ih =>
      obtain ⟨s, hs, rfl⟩ := ih
      set k := orderOf (automatonTreeAut p q hp hq n s
        (fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)))
      have hk : 0 < k := (isOfFinOrder_of_finite _).orderOf_pos
      let t := (List.replicate (k - 1) s).flatten
      have ht : ∀ a ∈ t, a = p ∨ a = q := by
        intro a ha
        simp only [t, List.mem_flatten, List.mem_replicate] at ha
        obtain ⟨l, ⟨_, rfl⟩, hal⟩ := ha
        exact hs a hal
      refine ⟨t, ht, ?_⟩
      have hpow : ∀ m : ℕ, ∀ hm : ∀ a ∈ (List.replicate m s).flatten, a = p ∨ a = q,
          automatonTreeAut p q hp hq n (List.replicate m s).flatten
            (fun a ha ↦ (hm a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)) =
          automatonTreeAut p q hp hq n s
            (fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)) ^ m := by
        intro m
        induction m with
        | zero => intro _; simp [automatonTreeAut_nil]
        | succ m ihm =>
          intro hm
          have hflat : (List.replicate (m + 1) s).flatten =
              s ++ (List.replicate m s).flatten := by
            rw [List.replicate_succ, List.flatten_cons]
          have hm' : ∀ a ∈ (List.replicate m s).flatten, a = p ∨ a = q :=
            fun a ha ↦ hm a (hflat ▸ List.mem_append_right _ ha)
          have hs_pos : ∀ a ∈ s, 0 < a :=
            fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
          have hm_pos : ∀ a ∈ (List.replicate m s).flatten, 0 < a :=
            fun a ha ↦ (hm' a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)
          rw [automatonTreeAut_congr hp hq n hflat _
              (fun a ha ↦ (List.mem_append.mp ha).elim (hs_pos a) (hm_pos a)),
            automatonTreeAut_append p q hp hq n hs_pos hm_pos, ihm hm', pow_succ']
      rw [hpow (k - 1) ht]
      apply mul_left_cancel (a := automatonTreeAut p q hp hq n s
        (fun a ha ↦ (hs a ha).elim (fun h ↦ h ▸ hp) (fun h ↦ h ▸ hq)))
      rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel hk, pow_orderOf_eq_one]
  · rintro ⟨s, hs, rfl⟩
    exact automatonTreeAut_mem_KGroup hp hq n hs

end KGroupSection

/-! ### 6. Section 2–3.1 Concrete Benchmark Examples and Figure 1 -/

section Examples

/-- Example 1 (`kolakoski.tex` line 70): `RLD^{3,4}(4, (3, 2, 5, 1))` has five `4`s in the
third run. -/
theorem example1_rldNat :
    rldNat 3 4 4 [3, 2, 5, 1] = [4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 3] := by
  decide

/-- Disproof of the six-`4` third run printed in Example 1 (`kolakoski.tex` line 70). -/
theorem example1_rldNat_ne_paper :
    rldNat 3 4 4 [3, 2, 5, 1] ≠ [4, 4, 4, 3, 3, 4, 4, 4, 4, 4, 4, 3] := by
  decide

/-- Example 2 (`kolakoski.tex` lines 81–85): `RLD_3^{3,2}((2, 3, 2), (1, 2))`. -/
theorem example2_iterRldNat :
    iterRldNat 3 2 [2, 3, 2] [1, 2] =
      [2, 2, 2, 3, 3, 3, 2, 2, 3, 3, 2, 2, 3, 3, 3, 2, 2, 2, 3, 3, 3] := by
  decide

/-- Definition 3 example (`kolakoski.tex` line 95): `OppEnd^{3,4}(3, 4, 3, 3, 4) = 3`. -/
theorem example_oppEndNat : oppEndNat 3 4 3 [3, 4, 3, 3, 4] = 3 := by
  decide

/-- Example 3 (`kolakoski.tex` lines 127–140): transitions of `A_3^{1,2}` on `(1, 2, 1, 2)` from
`(2, 1, 2)` and the resulting iterated RLD. -/
theorem example3_automaton :
    automatonNat 1 2 [2, 1, 2] [1] = [1, 2, 2] ∧
      automatonNat 1 2 [1, 2, 2] [2] = [2, 2, 2] ∧
      automatonNat 1 2 [2, 2, 2] [1] = [1, 1, 2] ∧
      iterRldNat 1 2 [2, 1, 2] [1, 2, 1, 2] = [2, 1, 2, 2, 1, 2, 2, 1, 1, 2, 1, 1] := by
  decide

/-- Example 4 (`kolakoski.tex` lines 144–153): `RLD_3^{1,3}((3, 1, 3), (1, 3, 1, 1))`. -/
theorem example4_iterRldNat :
    iterRldNat 1 3 [3, 1, 3] [1, 3, 1, 1] =
      [3, 1, 3, 1, 1, 1, 3, 1, 1, 1, 3, 1, 3, 1, 1, 1] := by
  decide

/-- Figure 1 (`kolakoski.tex` lines 163–221): all sixteen transitions of `A_3^{1,2}` on inputs
`[1]` (outer 4-cycle `111 → 222 → 112 → 221 → 111` and inner 4-cycle
`211 → 121 → 212 → 122 → 211`) and `[2]` (four transpositions pairing outer and inner squares). -/
theorem figure1_automaton_3_1_2 :
    (automatonNat 1 2 [1, 1, 1] [1] = [2, 2, 2] ∧
      automatonNat 1 2 [2, 2, 2] [1] = [1, 1, 2] ∧
      automatonNat 1 2 [1, 1, 2] [1] = [2, 2, 1] ∧
      automatonNat 1 2 [2, 2, 1] [1] = [1, 1, 1]) ∧
    (automatonNat 1 2 [2, 1, 1] [1] = [1, 2, 1] ∧
      automatonNat 1 2 [1, 2, 1] [1] = [2, 1, 2] ∧
      automatonNat 1 2 [2, 1, 2] [1] = [1, 2, 2] ∧
      automatonNat 1 2 [1, 2, 2] [1] = [2, 1, 1]) ∧
    (automatonNat 1 2 [1, 1, 1] [2] = [2, 1, 1] ∧
      automatonNat 1 2 [2, 1, 1] [2] = [1, 1, 1] ∧
      automatonNat 1 2 [2, 2, 2] [2] = [1, 2, 2] ∧
      automatonNat 1 2 [1, 2, 2] [2] = [2, 2, 2] ∧
      automatonNat 1 2 [1, 1, 2] [2] = [2, 1, 2] ∧
      automatonNat 1 2 [2, 1, 2] [2] = [1, 1, 2] ∧
      automatonNat 1 2 [2, 2, 1] [2] = [1, 2, 1] ∧
      automatonNat 1 2 [1, 2, 1] [2] = [2, 2, 1]) := by
  decide

/-- Section 3.1 tree example (`kolakoski.tex` line 301): for `s = (1, 2)`, `A_4^{1,2}` maps
`(1, 2, 1, 2)` to `(1, 1, 2, 2)`. -/
theorem example_tree_12 : automatonNat 1 2 [1, 2, 1, 2] [1, 2] = [1, 1, 2, 2] := by
  decide

end Examples

end Papers.arxiv_2605_14234

end
