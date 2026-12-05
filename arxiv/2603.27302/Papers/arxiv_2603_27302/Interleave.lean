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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Logic.Function.Defs
public import Papers.arxiv_2603_27302.Defs

import Mathlib.Data.Stream.Init

/-!
# Distributivity and Promotion Laws for Stream-List Interleaving

Distributivity and promotion properties of the stream-list interleaving operator `(▷)` over list
concatenation, `List.map`, turn inversion `inv`, and `List.reverse`, following Section 3
(`main.tex:675-748`, `main.tex:810-818`) and Section 4 (`main.tex:930-940`) of
*Folding the dragon* (`arXiv:2603.27302`).

## Main results

* `Papers.arxiv_2603_27302.interleave_naturality`: naturality of `(▷)` (`main.tex:708`).
* `Papers.arxiv_2603_27302.interleave_map_inv`: promotion of `List.map inv` (`eq:interleave-inv`,
  `main.tex:714`).
* `Papers.arxiv_2603_27302.interleave_lr_append_of_odd`,
  `Papers.arxiv_2603_27302.interleave_rl_append_of_odd`: distributivity over `(++)` for odd
  prefixes (`eq:interleave-cat`, `main.tex:681-682, 703`).
* `Papers.arxiv_2603_27302.reverse_interleave_lr_of_odd`,
  `Papers.arxiv_2603_27302.reverse_interleave_rl_of_odd`: promotion of `List.reverse` for odd
  lists (`eq:interleave-reverse`, `main.tex:723-724, 747`).
* `Papers.arxiv_2603_27302.interleave_lr_distr`,
  `Papers.arxiv_2603_27302.interleave_lr_distr_turn`,
  `Papers.arxiv_2603_27302.interleave_rl_distr_turn`: unconditional distributivity over the
  unfolding step (`eq:lr-interleave-distr`, `main.tex:811-817, 930-939`).
-/

public section

namespace Papers.arxiv_2603_27302

/-- Naturality of stream-list interleaving `(▷)` (`main.tex:706-709`). -/
theorem interleave_naturality {α β : Type*} (f : α → β) (zs : Stream' α) (xs : List α) :
    Stream'.map f zs ▷ xs.map f = (zs ▷ xs).map f := by
  induction xs generalizing zs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.map_cons, interleave_cons, Stream'.head_map, Stream'.tail_map, ih]

/-- Promoting `List.map g` past `(▷)` for any involution `g` (generalizing `eq:interleave-inv`). -/
theorem interleave_map_of_involutive {α : Type*} {g : α → α} (hg : Function.Involutive g)
    (zs : Stream' α) (xs : List α) :
    zs ▷ xs.map g = (Stream'.map g zs ▷ xs).map g := by
  have hzs : Stream'.map g (Stream'.map g zs) = zs := by
    rw [Stream'.map_map, hg.comp_self, Stream'.map_id]
  rw [← interleave_naturality g (Stream'.map g zs) xs, hzs]

/-- Promoting `List.map inv` past `(▷)` (`eq:interleave-inv`, `main.tex:712-716`). -/
theorem interleave_map_inv (zs : Stream' Turn) (xs : Curve) :
    zs ▷ xs.map inv = (Stream'.map inv zs ▷ xs).map inv :=
  interleave_map_of_involutive inv_inv zs xs

/-- Parity-indexed distributivity of an alternating stream over `xs ++ [z] ++ ys`. -/
theorem interleave_altStream_append {α : Type*} (a b : α) (xs ys : List α) (z : α) :
    altStream a b ▷ (xs ++ [z] ++ ys) =
      (altStream a b ▷ xs) ++ [z] ++
        ((if xs.length % 2 = 0 then altStream b a else altStream a b) ▷ ys) := by
  induction xs generalizing a b with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [List.cons_append, interleave_cons, head_altStream, tail_altStream, ih b a,
      List.length_cons]
    rcases Nat.mod_two_eq_zero_or_one xs.length with h | h <;> simp [Nat.add_mod, h]

/-- Distributivity of any 2-periodic alternating stream over `xs ++ [z] ++ ys` when `xs` has odd
length (`main.tex:703`). -/
theorem interleave_altStream_append_of_odd {α : Type*} (a b : α) {xs : List α}
    (hodd : Odd xs.length) (z : α) (ys : List α) :
    altStream a b ▷ (xs ++ [z] ++ ys) =
      (altStream a b ▷ xs) ++ [z] ++ (altStream a b ▷ ys) := by
  rw [interleave_altStream_append, ite_eq_right]
  rw [Nat.odd_iff] at hodd
  omega

/-- Distributivity of any 2-periodic alternating stream over `xs ++ [z] ++ ys` when `xs` has even
length. -/
theorem interleave_altStream_append_of_even {α : Type*} (a b : α) {xs : List α}
    (heven : Even xs.length) (z : α) (ys : List α) :
    altStream a b ▷ (xs ++ [z] ++ ys) =
      (altStream a b ▷ xs) ++ [z] ++ (altStream b a ▷ ys) := by
  rw [interleave_altStream_append, ite_eq_left]
  exact Nat.even_iff.mp heven

/-- Distributivity of `(lr ▷)` over `xs ++ [z] ++ ys` for odd-length `xs`
(`eq:interleave-cat`, `main.tex:677-684`). -/
theorem interleave_lr_append_of_odd {xs : Curve} (hodd : Odd xs.length) (z : Turn) (ys : Curve) :
    lr ▷ (xs ++ [z] ++ ys) = (lr ▷ xs) ++ [z] ++ (lr ▷ ys) := by
  rw [lr_eq_altStream]
  exact interleave_altStream_append_of_odd .L .R hodd z ys

/-- Distributivity of `(rl ▷)` over `xs ++ [z] ++ ys` for odd-length `xs` (`main.tex:703`). -/
theorem interleave_rl_append_of_odd {xs : Curve} (hodd : Odd xs.length) (z : Turn) (ys : Curve) :
    rl ▷ (xs ++ [z] ++ ys) = (rl ▷ xs) ++ [z] ++ (rl ▷ ys) := by
  rw [rl_eq_altStream]
  exact interleave_altStream_append_of_odd .R .L hodd z ys

/-- Parity-indexed promotion of `List.reverse` into `altStream a b ▷ xs`. -/
theorem reverse_interleave_altStream {α : Type*} (a b : α) (xs : List α) :
    (altStream a b ▷ xs).reverse =
      (if xs.length % 2 = 0 then altStream a b else altStream b a) ▷ xs.reverse := by
  induction xs generalizing a b with
  | nil =>
    simp
  | cons x xs ih =>
    simp only [interleave_cons, head_altStream, tail_altStream, List.reverse_cons, ih b a,
      List.length_cons]
    have hsplit : xs.reverse ++ [x] = xs.reverse ++ [x] ++ [] := by simp
    rcases Nat.mod_two_eq_zero_or_one xs.length with h | h
    · have h1 : (xs.length + 1) % 2 = 1 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]
      rw [hsplit, interleave_altStream_append]
      simp [h, List.append_assoc]
    · have h1 : (xs.length + 1) % 2 = 0 := by omega
      simp only [h, h1, ↓reduceIte, Nat.one_ne_zero]
      rw [hsplit, interleave_altStream_append]
      simp [h, List.append_assoc]

/-- Promotion of `List.reverse` into `altStream a b ▷ xs` for odd-length `xs`
(`main.tex:747`). -/
theorem reverse_interleave_altStream_of_odd {α : Type*} (a b : α) {xs : List α}
    (hodd : Odd xs.length) :
    (altStream a b ▷ xs).reverse = altStream b a ▷ xs.reverse := by
  rw [reverse_interleave_altStream, ite_eq_right]
  rw [Nat.odd_iff] at hodd
  omega

/-- Promotion of `List.reverse` into `altStream a b ▷ xs` for even-length `xs`. -/
theorem reverse_interleave_altStream_of_even {α : Type*} (a b : α) {xs : List α}
    (heven : Even xs.length) :
    (altStream a b ▷ xs).reverse = altStream a b ▷ xs.reverse := by
  rw [reverse_interleave_altStream, ite_eq_left]
  exact Nat.even_iff.mp heven

/-- Promotion of `List.reverse` into `lr ▷ xs` for odd-length `xs`
(`eq:interleave-reverse`, `main.tex:719-726`). -/
theorem reverse_interleave_lr_of_odd {xs : Curve} (hodd : Odd xs.length) :
    (lr ▷ xs).reverse = Stream'.map inv lr ▷ xs.reverse := by
  rw [map_inv_lr, lr_eq_altStream, rl_eq_altStream]
  exact reverse_interleave_altStream_of_odd .L .R hodd

/-- Promotion of `List.reverse` into `rl ▷ xs` for odd-length `xs` (`main.tex:747`). -/
theorem reverse_interleave_rl_of_odd {xs : Curve} (hodd : Odd xs.length) :
    (rl ▷ xs).reverse = Stream'.map inv rl ▷ xs.reverse := by
  rw [map_inv_rl, rl_eq_altStream, lr_eq_altStream]
  exact reverse_interleave_altStream_of_odd .R .L hodd

/-- General distributivity of alternating-stream interleaving over the unfolding step
`xs ++ [t] ++ xs.reverse.map g` for any involution `g` swapping `a` and `b`
(holds for all lists `xs`, of both odd and even length). -/
theorem interleave_altStream_unfold_step {α : Type*} {g : α → α} (hg : Function.Involutive g)
    {a b : α} (hab : g a = b) (t : α) (xs : List α) :
    altStream a b ▷ (xs ++ [t] ++ xs.reverse.map g) =
      (altStream a b ▷ xs) ++ [t] ++ (altStream a b ▷ xs).reverse.map g := by
  have hba : g b = a := by rw [← hab, hg a]
  rcases Nat.even_or_odd xs.length with heven | hodd
  · rw [interleave_altStream_append_of_even a b heven,
      interleave_map_of_involutive hg, map_altStream, hba, hab,
      reverse_interleave_altStream_of_even a b heven]
  · rw [interleave_altStream_append_of_odd a b hodd,
      interleave_map_of_involutive hg, map_altStream, hab, hba,
      reverse_interleave_altStream_of_odd a b hodd]

/-- Unconditional distributivity of `(lr ▷)` over the unfolding step with middle turn `t`
(`main.tex:930-938`). -/
theorem interleave_lr_distr_turn (t : Turn) (xs : Curve) :
    lr ▷ (xs ++ [t] ++ xs.reverse.map inv) =
      (lr ▷ xs) ++ [t] ++ (lr ▷ xs).reverse.map inv := by
  rw [lr_eq_altStream]
  exact interleave_altStream_unfold_step inv_inv inv_L t xs

/-- Unconditional distributivity of `(rl ▷)` over the unfolding step with middle turn `t`
(`main.tex:938`). -/
theorem interleave_rl_distr_turn (t : Turn) (xs : Curve) :
    rl ▷ (xs ++ [t] ++ xs.reverse.map inv) =
      (rl ▷ xs) ++ [t] ++ (rl ▷ xs).reverse.map inv := by
  rw [rl_eq_altStream]
  exact interleave_altStream_unfold_step inv_inv inv_R t xs

/-- Core distributivity equality for `(lr ▷)` (`eq:lr-interleave-distr`, `main.tex:810-817`):
holds for all curves `xs : Curve`. -/
theorem interleave_lr_distr (xs : Curve) :
    lr ▷ (xs ++ [.L] ++ xs.reverse.map inv) =
      (lr ▷ xs) ++ [.L] ++ (lr ▷ xs).reverse.map inv :=
  interleave_lr_distr_turn .L xs

end Papers.arxiv_2603_27302

end
