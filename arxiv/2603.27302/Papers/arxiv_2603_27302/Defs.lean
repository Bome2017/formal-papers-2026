module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting-Wu Chang, Liang-Ting Chen, Shin-Cheng
   Mu, "Folding the dragon", arXiv:2603.27302, https://arxiv.org/abs/2603.27302. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Stream.Defs
public import Mathlib.Logic.Function.Iterate

import Mathlib.Data.Stream.Init

/-!
# Folding the Heighway Dragon Curve: Core Definitions

Core data types, stream-list interleaving, alternating turn streams, and finite/infinite
constructions for the Heighway dragon curve and its generalized fold-instruction variant,
following Sections 2–5 of Ting-Wu Chang, Liang-Ting Chen, and Shin-Cheng Mu,
*Folding the dragon* (`arXiv:2603.27302`).

## Main definitions

* `Papers.arxiv_2603_27302.Turn`: left (`L`) and right (`R`) turns of a dragon curve
  (`main.tex:482`).
* `Papers.arxiv_2603_27302.Curve`: finite turn sequences `List Turn` (`main.tex:478`).
* `Papers.arxiv_2603_27302.inv`: turn inversion swapping `L` and `R` (`main.tex:521`).
* `Papers.arxiv_2603_27302.dragonU`: unfolding construction of order `n` (`main.tex:500`).
* `Papers.arxiv_2603_27302.interleave` (scoped `▷`): stream-list interleaving (`main.tex:539`),
  satisfying `interleave_cons_nil` (`main.tex:541`) and `interleave_cons_cons` (`main.tex:544`).
* `Papers.arxiv_2603_27302.altStream`, `lr`, `rl`: alternating streams (`main.tex:553, 703`).
* `Papers.arxiv_2603_27302.dragonF`: folding construction of order `n` (`main.tex:563`).
* `Papers.arxiv_2603_27302.foldN`: natural-number fold (`main.tex:584`).
* `Papers.arxiv_2603_27302.Rot`, `unfoldOp`, `foldOp`, `genDragonU`, `genDragonF`:
  generalized unfolding and folding constructions (`main.tex:846-898`).
* `Papers.arxiv_2603_27302.dragon`: infinite-order dragon curve stream (`main.tex:957`).
-/

public section

namespace Papers.arxiv_2603_27302

/-- A 90-degree turn along a curve: `L` for left (anticlockwise) and `R` for right (clockwise)
(`main.tex:482`). -/
inductive Turn where
  /-- Left (anticlockwise) 90-degree turn. -/
  | L
  /-- Right (clockwise) 90-degree turn. -/
  | R
  deriving DecidableEq, Repr

/-- A finite polygonal curve represented by its sequence of turns (`main.tex:478`). -/
@[nolint defsWithUnderscore]
abbrev Curve : Type := List Turn

/-- Invert a turn, swapping `L` and `R` (`main.tex:521`). -/
@[nolint defsWithUnderscore]
def inv : Turn → Turn
  | .L => .R
  | .R => .L

/-- Inverting a left turn produces a right turn. -/
@[simp]
theorem inv_L : inv .L = .R := by rfl

/-- Inverting a right turn produces a left turn. -/
@[simp]
theorem inv_R : inv .R = .L := by rfl

/-- Turn inversion is an involution (`main.tex:710`). -/
@[simp]
theorem inv_inv (t : Turn) : inv (inv t) = t := by
  cases t <;> rfl

/-- Composition of `inv` with itself is the identity function (`main.tex:710`). -/
theorem inv_comp_inv : inv ∘ inv = id := by
  funext t
  exact inv_inv t

/-- Unfolding construction of the order-`n` Heighway dragon curve (`main.tex:500`). -/
@[nolint defsWithUnderscore]
def dragonU : ℕ → Curve
  | 0 => []
  | n + 1 =>
    let ts := dragonU n
    ts ++ [.L] ++ ts.reverse.map inv

/-- The order-0 unfolded dragon curve is the empty turn sequence. -/
@[simp]
theorem dragonU_zero : dragonU 0 = [] := by rfl

/-- Recursive unfolding step for `dragonU (n + 1)`. -/
@[simp]
theorem dragonU_succ (n : ℕ) :
    dragonU (n + 1) = dragonU n ++ [.L] ++ (dragonU n).reverse.map inv := by rfl

/-- Interleaving an infinite stream `s : Stream' α` with a finite list (`main.tex:539`):
`(x :: xs) ▷ [] = [x]` and `(x :: xs) ▷ (y :: ys) = x :: y :: (xs ▷ ys)`. -/
@[nolint defsWithUnderscore]
def interleave {α : Type*} (s : Stream' α) : List α → List α
  | [] => [s.head]
  | y :: ys => s.head :: y :: interleave s.tail ys

/-- Scoped infix notation for stream-list interleaving (`main.tex:539`). -/
scoped infixr:65 " ▷ " => interleave

/-- Interleaving a stream with the empty list yields its singleton head. -/
@[simp]
theorem interleave_nil {α : Type*} (s : Stream' α) : s ▷ [] = [s.head] := by rfl

/-- Interleaving a stream with a nonempty list alternates head elements. -/
@[simp]
theorem interleave_cons {α : Type*} (s : Stream' α) (y : α) (ys : List α) :
    s ▷ (y :: ys) = s.head :: y :: (s.tail ▷ ys) := by rfl

/-- Equation on a cons-stream with the empty list (`main.tex:541`). -/
theorem interleave_cons_nil {α : Type*} (x : α) (xs : Stream' α) :
    Stream'.cons x xs ▷ [] = [x] := by rfl

/-- Equation on a cons-stream with a nonempty list (`main.tex:544`). -/
theorem interleave_cons_cons {α : Type*} (x : α) (xs : Stream' α) (y : α) (ys : List α) :
    Stream'.cons x xs ▷ (y :: ys) = x :: y :: (xs ▷ ys) := by rfl

/-- Length of `s ▷ xs` is `2 * xs.length + 1`. -/
@[simp]
theorem length_interleave {α : Type*} (s : Stream' α) (xs : List α) :
    (s ▷ xs).length = 2 * xs.length + 1 := by
  induction xs generalizing s with
  | nil => simp
  | cons y ys ih =>
    simp only [interleave_cons, List.length_cons, ih]
    omega

/-- The infinite stream alternating between `a` (at even indices) and `b` (at odd indices)
(`main.tex:703`). -/
@[nolint defsWithUnderscore]
def altStream {α : Type*} (a b : α) : Stream' α :=
  fun n ↦ if n % 2 = 0 then a else b

/-- The `n`-th element of `altStream a b`. -/
theorem get_altStream {α : Type*} (a b : α) (n : ℕ) :
    (altStream a b).get n = if n % 2 = 0 then a else b := by rfl

/-- The head of `altStream a b` is `a`. -/
@[simp]
theorem head_altStream {α : Type*} (a b : α) : (altStream a b).head = a := by rfl

/-- The tail of `altStream a b` is `altStream b a`. -/
@[simp]
theorem tail_altStream {α : Type*} (a b : α) : (altStream a b).tail = altStream b a := by
  ext n
  change (if (n + 1) % 2 = 0 then a else b) = if n % 2 = 0 then b else a
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.add_mod, h]

/-- Cons decomposition of `altStream a b`. -/
theorem altStream_eq_cons {α : Type*} (a b : α) :
    altStream a b = Stream'.cons a (altStream b a) := by
  rw [← Stream'.eta (altStream a b), head_altStream, tail_altStream]

/-- Mapping a function over `altStream a b` maps the two alternating values. -/
@[simp]
theorem map_altStream {α β : Type*} (f : α → β) (a b : α) :
    Stream'.map f (altStream a b) = altStream (f a) (f b) := by
  ext n
  change f (if n % 2 = 0 then a else b) = if n % 2 = 0 then f a else f b
  split <;> rfl

/-- The alternating stream `L, R, L, R, ...` (`main.tex:553`). -/
@[nolint defsWithUnderscore]
def lr : Stream' Turn := altStream .L .R

/-- The alternating stream `R, L, R, L, ...` (`main.tex:555`). -/
@[nolint defsWithUnderscore]
def rl : Stream' Turn := altStream .R .L

/-- `lr` equals `altStream Turn.L Turn.R`. -/
theorem lr_eq_altStream : lr = altStream .L .R := by rfl

/-- `rl` equals `altStream Turn.R Turn.L`. -/
theorem rl_eq_altStream : rl = altStream .R .L := by rfl

/-- The head of `lr` is `Turn.L`. -/
@[simp]
theorem head_lr : lr.head = .L := by rfl

/-- The head of `rl` is `Turn.R`. -/
@[simp]
theorem head_rl : rl.head = .R := by rfl

/-- The tail of `lr` is `rl`. -/
@[simp]
theorem tail_lr : lr.tail = rl := by
  exact tail_altStream Turn.L Turn.R

/-- The tail of `rl` is `lr`. -/
@[simp]
theorem tail_rl : rl.tail = lr := by
  exact tail_altStream Turn.R Turn.L

/-- Mutual corecursive equation `lr = L :: rl` (`main.tex:553`). -/
theorem lr_eq_cons : lr = Stream'.cons .L rl := by
  exact altStream_eq_cons Turn.L Turn.R

/-- Mutual corecursive equation `rl = R :: lr` (`main.tex:555`). -/
theorem rl_eq_cons : rl = Stream'.cons .R lr := by
  exact altStream_eq_cons Turn.R Turn.L

/-- Pointwise inversion maps `lr` to `rl`. -/
@[simp]
theorem map_inv_lr : Stream'.map inv lr = rl := by
  exact map_altStream inv Turn.L Turn.R

/-- Pointwise inversion maps `rl` to `lr`. -/
@[simp]
theorem map_inv_rl : Stream'.map inv rl = lr := by
  exact map_altStream inv Turn.R Turn.L

/-- Folding construction of the order-`n` Heighway dragon curve (`main.tex:563`). -/
@[nolint defsWithUnderscore]
def dragonF : ℕ → Curve
  | 0 => []
  | n + 1 => lr ▷ dragonF n

/-- The order-0 folded dragon curve is the empty turn sequence. -/
@[simp]
theorem dragonF_zero : dragonF 0 = [] := by rfl

/-- Recursive folding step for `dragonF (n + 1)`. -/
@[simp]
theorem dragonF_succ (n : ℕ) : dragonF (n + 1) = lr ▷ dragonF n := by rfl

/-- Fold on natural numbers (`main.tex:584`): `foldN f e 0 = e` and
`foldN f e (n + 1) = f (foldN f e n)`. -/
@[nolint defsWithUnderscore]
def foldN {α : Type*} (f : α → α) (e : α) : ℕ → α
  | 0 => e
  | n + 1 => f (foldN f e n)

/-- Base case of `foldN`. -/
@[simp]
theorem foldN_zero {α : Type*} (f : α → α) (e : α) : foldN f e 0 = e := by rfl

/-- Step case of `foldN`. -/
@[simp]
theorem foldN_succ {α : Type*} (f : α → α) (e : α) (n : ℕ) :
    foldN f e (n + 1) = f (foldN f e n) := by rfl

/-- `foldN f e n` coincides with `n`-fold function iteration `f^[n] e`. -/
theorem foldN_eq_iterate {α : Type*} (f : α → α) (e : α) (n : ℕ) :
    foldN f e n = f^[n] e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [foldN_succ, ih, Function.iterate_succ_apply']

/-- Rotation instruction for generalized dragon curves (`main.tex:846`): `C` for clockwise and
`A` for anticlockwise. -/
inductive Rot where
  /-- Clockwise 90-degree rotation. -/
  | C
  /-- Anticlockwise 90-degree rotation. -/
  | A
  deriving DecidableEq, Repr

/-- Unfolding step operator `(⊕_U)` for generalized dragon curves (`main.tex:863-867`). -/
@[nolint defsWithUnderscore]
def unfoldOp : Rot → Curve → Curve
  | .C, ts => ts ++ [.L] ++ ts.reverse.map inv
  | .A, ts => ts ++ [.R] ++ ts.reverse.map inv

/-- Unfolding step for a clockwise instruction `C`. -/
@[simp]
theorem unfoldOp_C (ts : Curve) : unfoldOp .C ts = ts ++ [.L] ++ ts.reverse.map inv := by rfl

/-- Unfolding step for an anticlockwise instruction `A`. -/
@[simp]
theorem unfoldOp_A (ts : Curve) : unfoldOp .A ts = ts ++ [.R] ++ ts.reverse.map inv := by rfl

/-- Generalized unfolding dragon curve construction as a right fold (`main.tex:857-859`). -/
@[nolint defsWithUnderscore]
def genDragonU (rs : List Rot) : Curve :=
  rs.foldr unfoldOp []

/-- The generalized unfolding curve of an empty instruction list is empty. -/
@[simp]
theorem genDragonU_nil : genDragonU [] = [] := by rfl

/-- Recursive unfolding step for `genDragonU (r :: rs)`. -/
@[simp]
theorem genDragonU_cons (r : Rot) (rs : List Rot) :
    genDragonU (r :: rs) = unfoldOp r (genDragonU rs) := by rfl

/-- `genDragonU` expressed directly as `List.foldr unfoldOp []` (`main.tex:859`). -/
theorem genDragonU_eq_foldr (rs : List Rot) : genDragonU rs = rs.foldr unfoldOp [] := by rfl

/-- Folding step operator `(⊕_F)` for generalized dragon curves (`main.tex:891-897`). -/
@[nolint defsWithUnderscore]
def foldOp : Curve → Rot → Curve
  | ts, .C => lr ▷ ts
  | ts, .A => rl ▷ ts

/-- Folding step for a clockwise instruction `C`. -/
@[simp]
theorem foldOp_C (ts : Curve) : foldOp ts .C = lr ▷ ts := by rfl

/-- Folding step for an anticlockwise instruction `A`. -/
@[simp]
theorem foldOp_A (ts : Curve) : foldOp ts .A = rl ▷ ts := by rfl

/-- Generalized folding dragon curve construction as a left fold (`main.tex:885-887`). -/
@[nolint defsWithUnderscore]
def genDragonF (rs : List Rot) : Curve :=
  rs.foldl foldOp []

/-- The generalized folding curve of an empty instruction list is empty. -/
@[simp]
theorem genDragonF_nil : genDragonF [] = [] := by rfl

/-- `genDragonF` expressed directly as `List.foldl foldOp []` (`main.tex:887`). -/
theorem genDragonF_eq_foldl (rs : List Rot) : genDragonF rs = rs.foldl foldOp [] := by rfl

/-- The infinite-order Heighway dragon curve stream (`main.tex:957-959`), uniquely characterized
by `dragon = Stream'.interleave lr dragon`. -/
@[nolint defsWithUnderscore]
def dragon : Stream' Turn
  | n =>
    if n % 2 = 0 then lr.get (n / 2)
    else dragon (n / 2)

/-- Even-indexed entries of `dragon` come from `lr`. -/
@[simp]
theorem get_dragon_two_mul (k : ℕ) : dragon.get (2 * k) = lr.get k := by
  rw [Stream'.get, dragon]
  simp [Nat.mul_div_right _ (by decide : 0 < 2)]

/-- Odd-indexed entries of `dragon` repeat `dragon`. -/
@[simp]
theorem get_dragon_two_mul_add_one (k : ℕ) : dragon.get (2 * k + 1) = dragon.get k := by
  rw [Stream'.get, dragon]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv, Stream'.get]

end Papers.arxiv_2603_27302

attribute [nolint defsWithUnderscore]
  Papers.arxiv_2603_27302.instDecidableEqTurn
  Papers.arxiv_2603_27302.instReprTurn
  Papers.arxiv_2603_27302.instReprTurn.repr
  Papers.arxiv_2603_27302.instDecidableEqRot
  Papers.arxiv_2603_27302.instReprRot
  Papers.arxiv_2603_27302.instReprRot.repr

end
