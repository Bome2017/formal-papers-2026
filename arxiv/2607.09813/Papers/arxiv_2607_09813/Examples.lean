module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gurvich, Mariya Naumova, "Bridge
   distances for networks", arXiv:2607.09813, https://arxiv.org/abs/2607.09813. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09813.BridgeDistance

import Mathlib.Tactic.FinCases

/-!
# Worked Network Examples (`Example 1`, `Example 2`) and Equality Counterexamples

This module constructs the concrete four-vertex and five-vertex multidigraphs from Figures 3 and 4
(`Example 1` and `Example 2`), verifies all bridge and distance claims, and constructs concrete
loopless positive-length networks witnessing the sharpness boundaries and statement discrepancies
documented in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2607_09813.Ex1Hom`: the four-vertex digraph of Figure 3 (`Example 1`).
* `Papers.arxiv_2607_09813.example1_bridgeFinset_eq_empty`,
  `Papers.arxiv_2607_09813.example1_bridgeDist_eq_zero`,
  `Papers.arxiv_2607_09813.example1_unique_path_through_cd`,
  `Papers.arxiv_2607_09813.example1_not_isBridge_cd`:
  verification of `Example 1` showing `(c,d)` lies on a unique `(a,b)`-path without being an
  `(a,b)`-bridge and $\mu(a,b) = 0$.
* `Papers.arxiv_2607_09813.Ex2Hom`, `Papers.arxiv_2607_09813.EqAvoidCHom`:
  the five-vertex digraph of Figure 4 (`Example 2`) and its doubled-inner-edge variant.
* `Papers.arxiv_2607_09813.example2_bridgeFinset_eq`,
  `Papers.arxiv_2607_09813.example2_unit_bridgeDist_values`,
  `Papers.arxiv_2607_09813.example2_repaired_bridgeDist_eq_add_while_avoids_c`,
  `Papers.arxiv_2607_09813.example2_exists_path_avoiding_c`:
  verification of `Example 2` (showing unit edge lengths give $\mu_{a,b} = 2 < 4$ while doubling
  inner edges realizes $\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$ with a path avoiding $c$).
* `Papers.arxiv_2607_09813.counterexample_abstract_subset_not_eq`,
  `Papers.arxiv_2607_09813.counterexample_prop32_ii_implies_i`,
  `Papers.arxiv_2607_09813.counterexample_prop32_iii_implies_iv`,
  `Papers.arxiv_2607_09813.counterexample_prop32_zero_length`:
  concrete compiling counterexamples on loopless networks witnessing the errata items in
  `README.md#formalization-notes`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2607.09813`):
  * Abstract (lines 101–102): `counterexample_abstract_subset_not_eq`.
  * §3.1 (`Example 1`, ): `Ex1Hom`, `example1_bridgeDist_eq_zero`,
    `example1_unique_path_through_cd`, `example1_not_isBridge_cd`.
  * §3.1 (`Example 2`, ): `Ex2Hom`, `EqAvoidCHom`,
    `example2_unit_bridgeDist_values`, `example2_repaired_bridgeDist_eq_add_while_avoids_c`,
    `example2_exists_path_avoiding_c`.
  * §3.1 (lines 582–597): `counterexample_prop32_ii_implies_i`,
    `counterexample_prop32_iii_implies_iv`, `counterexample_prop32_zero_length`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2607_09813

open TauCeti Finset
open scoped ENNReal

/-! ### Example 1 (Figure 3) -/

section Example1

private lemma arrows_cons1 {V : Type*} (Q : V → V → Type*) {v₀ v₁ : V} (e₁ : Q v₀ v₁) :
    ((ArrowWalk.nil v₀).cons e₁).arrows = [⟨v₀, v₁, e₁⟩] := by
  rw [ArrowWalk.arrows_cons, ArrowWalk.arrows_nil, List.nil_append]

private lemma arrows_cons2 {V : Type*} (Q : V → V → Type*) {v₀ v₁ v₂ : V}
    (e₁ : Q v₀ v₁) (e₂ : Q v₁ v₂) :
    (((ArrowWalk.nil v₀).cons e₁).cons e₂).arrows = [⟨v₀, v₁, e₁⟩, ⟨v₁, v₂, e₂⟩] := by
  rw [ArrowWalk.arrows_cons, arrows_cons1, List.cons_append, List.nil_append]

private lemma arrows_cons3 {V : Type*} (Q : V → V → Type*) {v₀ v₁ v₂ v₃ : V}
    (e₁ : Q v₀ v₁) (e₂ : Q v₁ v₂) (e₃ : Q v₂ v₃) :
    ((((ArrowWalk.nil v₀).cons e₁).cons e₂).cons e₃).arrows =
      [⟨v₀, v₁, e₁⟩, ⟨v₁, v₂, e₂⟩, ⟨v₂, v₃, e₃⟩] := by
  rw [ArrowWalk.arrows_cons, arrows_cons2, List.cons_append, List.cons_append, List.nil_append]

private lemma arrows_cons4 {V : Type*} (Q : V → V → Type*) {v₀ v₁ v₂ v₃ v₄ : V}
    (e₁ : Q v₀ v₁) (e₂ : Q v₁ v₂) (e₃ : Q v₂ v₃) (e₄ : Q v₃ v₄) :
    (((((ArrowWalk.nil v₀).cons e₁).cons e₂).cons e₃).cons e₄).arrows =
      [⟨v₀, v₁, e₁⟩, ⟨v₁, v₂, e₂⟩, ⟨v₂, v₃, e₃⟩, ⟨v₃, v₄, e₄⟩] := by
  rw [ArrowWalk.arrows_cons, arrows_cons3, List.cons_append, List.cons_append, List.cons_append,
    List.nil_append]

/-- The 4-vertex digraph of Example 1 (Figure 3): vertices `0 = a`, `1 = c`, `2 = d`, `3 = b`,
with directed edges `(a, c)`, `(a, d)`, `(c, d)`, `(c, b)`, `(d, b)`. -/
def Ex1Hom : Fin 4 → Fin 4 → Type
  | 0, 1 => Unit
  | 0, 2 => Unit
  | 1, 2 => Unit
  | 1, 3 => Unit
  | 2, 3 => Unit
  | _, _ => Empty

/-- Fintype instance for arrows of `Ex1Hom`. -/
instance (x y : Fin 4) : Fintype (Ex1Hom x y) :=
  match x, y with
  | 0, 1 | 0, 2 | 1, 2 | 1, 3 | 2, 3 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 0, 3 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `Ex1Hom`. -/
instance (x y : Fin 4) : DecidableEq (Ex1Hom x y) :=
  match x, y with
  | 0, 1 | 0, 2 | 1, 2 | 1, 3 | 2, 3 => inferInstanceAs (DecidableEq Unit)
  | 0, 0 | 0, 3 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 =>
    inferInstanceAs (DecidableEq Empty)

/-- The graph of Example 1 is loopless. -/
theorem ex1Hom_isLoopless : IsLoopless Ex1Hom := by
  rw [isLoopless_iff]
  intro v
  fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)

private def ex1PathACDB : ArrowWalk Ex1Hom 0 3 :=
  (((ArrowWalk.nil 0).cons (x := 1) (() : Ex1Hom 0 1)).cons
    (x := 2) (() : Ex1Hom 1 2)).cons (x := 3) (() : Ex1Hom 2 3)

private def ex1PathACB : ArrowWalk Ex1Hom 0 3 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : Ex1Hom 0 1)).cons (x := 3) (() : Ex1Hom 1 3)

private def ex1PathADB : ArrowWalk Ex1Hom 0 3 :=
  ((ArrowWalk.nil 0).cons (x := 2) (() : Ex1Hom 0 2)).cons (x := 3) (() : Ex1Hom 2 3)

private lemma ex1PathACB_isPath : ex1PathACB.IsPath := by
  have hv : ex1PathACB.vertices = [0, 1, 3] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex1PathADB_isPath : ex1PathADB.IsPath := by
  have hv : ex1PathADB.vertices = [0, 2, 3] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex1PathACDB_isPath : ex1PathACDB.IsPath := by
  have hv : ex1PathACDB.vertices = [0, 1, 2, 3] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex1PathACB_arrows :
    ex1PathACB.arrows =
      [⟨0, 1, (() : Ex1Hom 0 1)⟩, ⟨1, 3, (() : Ex1Hom 1 3)⟩] :=
  arrows_cons2 Ex1Hom _ _

private lemma ex1PathADB_arrows :
    ex1PathADB.arrows =
      [⟨0, 2, (() : Ex1Hom 0 2)⟩, ⟨2, 3, (() : Ex1Hom 2 3)⟩] :=
  arrows_cons2 Ex1Hom _ _

private lemma ex1PathACDB_arrows :
    ex1PathACDB.arrows =
      [⟨0, 1, (() : Ex1Hom 0 1)⟩, ⟨1, 2, (() : Ex1Hom 1 2)⟩,
       ⟨2, 3, (() : Ex1Hom 2 3)⟩] :=
  arrows_cons3 Ex1Hom _ _ _

/-- The edge `(c, d)` (`(1, 2)`) is not a `(0, 3)`-bridge in Example 1. -/
theorem example1_not_isBridge_cd :
    ¬ IsBridge Ex1Hom 0 3 ⟨1, 2, (() : Ex1Hom 1 2)⟩ := by
  intro h
  have hmem := h ex1PathADB ex1PathADB_isPath
  rw [ex1PathADB_arrows] at hmem
  simp at hmem

/-- No edge is a `(0, 3)`-bridge in Example 1. -/
theorem example1_bridgeFinset_eq_empty : bridgeFinset Ex1Hom 0 3 = ∅ := by
  ext a
  simp only [mem_bridgeFinset, Finset.notMem_empty, iff_false]
  intro h
  have h1 := h ex1PathACB ex1PathACB_isPath
  have h2 := h ex1PathADB ex1PathADB_isPath
  rw [ex1PathACB_arrows] at h1
  rw [ex1PathADB_arrows] at h2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;>
    exact absurd (congrArg (fun x ↦ (x.1, x.2.1)) h2) (by decide)

/-- In Example 1, `bridgeDist Ex1Hom μ 0 3 = 0` for every length assignment `μ`. -/
theorem example1_bridgeDist_eq_zero (μ : Assignment Ex1Hom ℝ≥0∞) :
    bridgeDist Ex1Hom μ 0 3 = 0 :=
  bridgeDist_eq_zero_of_bridgeFinset_eq_empty μ ⟨ex1PathACB⟩ example1_bridgeFinset_eq_empty

private lemma ex1Hom_walk_0_1 (p : ArrowWalk Ex1Hom 0 1) :
    p = (ArrowWalk.nil 0).cons (() : Ex1Hom 0 1) := by
  cases p with
  | @cons u _ q e =>
    fin_cases u
    · cases q with
      | nil => cases e; rfl
      | @cons w _ _ e' => fin_cases w <;> cases e'
    · cases e
    · cases e
    · cases e

private lemma ex1Hom_reach_from_2 {v : Fin 4} (p : ArrowWalk Ex1Hom 2 v) :
    v = 2 ∨ v = 3 := by
  induction p with
  | nil => left; rfl
  | @cons x y _ e ih =>
    rcases ih with rfl | rfl <;> fin_cases y <;> cases e
    right; rfl

private lemma ex1Hom_walk_2_3 (p : ArrowWalk Ex1Hom 2 3) :
    p = (ArrowWalk.nil 2).cons (() : Ex1Hom 2 3) := by
  cases p with
  | @cons u _ q e =>
    fin_cases u
    · cases e
    · exfalso
      rcases ex1Hom_reach_from_2 q with h | h <;> exact absurd h (by decide)
    · cases q with
      | nil => cases e; rfl
      | @cons w _ q' e' =>
        exfalso
        change ArrowWalk Ex1Hom 2 w at q'
        change Ex1Hom w 2 at e'
        have hw : w = 2 ∨ w = 3 := ex1Hom_reach_from_2 q'
        rcases hw with rfl | rfl <;> cases e'
    · cases e

/-- In Example 1, `ex1PathACDB` is the unique simple `(a,b)`-path traversing `(c,d)` (`(1,2)`). -/
theorem example1_unique_path_through_cd :
    ∃! p : ArrowWalk Ex1Hom 0 3, p.IsPath ∧ ⟨1, 2, (() : Ex1Hom 1 2)⟩ ∈ p.arrows := by
  refine ⟨ex1PathACDB, ⟨ex1PathACDB_isPath, ?_⟩, fun p ⟨_, hmem⟩ ↦ ?_⟩
  · rw [ex1PathACDB_arrows]
    simp
  · obtain ⟨p₁, p₂, rfl⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows hmem
    rw [ex1Hom_walk_0_1 p₁, ex1Hom_walk_2_3 p₂]
    rfl

end Example1

/-! ### Example 2 (Figure 4) -/

section Example2

/-- The 5-vertex digraph of Example 2 (Figure 4): vertices `0 = a`, `1 = c'`, `2 = c`,
`3 = c''`, `4 = b`, with directed edges `(a, c')`, `(c', c)`, `(c, c'')`, `(c'', b)`,
`(c', c'')`. -/
def Ex2Hom : Fin 5 → Fin 5 → Type
  | 0, 1 => Unit
  | 1, 2 => Unit
  | 2, 3 => Unit
  | 3, 4 => Unit
  | 1, 3 => Unit
  | _, _ => Empty

/-- Fintype instance for arrows of `Ex2Hom`. -/
instance (x y : Fin 5) : Fintype (Ex2Hom x y) :=
  match x, y with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 1, 3 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `Ex2Hom`. -/
instance (x y : Fin 5) : DecidableEq (Ex2Hom x y) :=
  match x, y with
  | 0, 1 | 1, 2 | 2, 3 | 3, 4 | 1, 3 => inferInstanceAs (DecidableEq Unit)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => inferInstanceAs (DecidableEq Empty)

/-- The graph of Example 2 is loopless. -/
theorem ex2Hom_isLoopless : IsLoopless Ex2Hom := by
  rw [isLoopless_iff]
  intro v
  fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)

private def ex2PathBypass : ArrowWalk Ex2Hom 0 4 :=
  (((ArrowWalk.nil 0).cons (x := 1) (() : Ex2Hom 0 1)).cons
    (x := 3) (() : Ex2Hom 1 3)).cons (x := 4) (() : Ex2Hom 3 4)

private def ex2PathViaC : ArrowWalk Ex2Hom 0 4 :=
  ((((ArrowWalk.nil 0).cons (x := 1) (() : Ex2Hom 0 1)).cons
    (x := 2) (() : Ex2Hom 1 2)).cons (x := 3) (() : Ex2Hom 2 3)).cons
      (x := 4) (() : Ex2Hom 3 4)

private def ex2Path02 : ArrowWalk Ex2Hom 0 2 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : Ex2Hom 0 1)).cons (x := 2) (() : Ex2Hom 1 2)

private def ex2Path24 : ArrowWalk Ex2Hom 2 4 :=
  ((ArrowWalk.nil 2).cons (x := 3) (() : Ex2Hom 2 3)).cons (x := 4) (() : Ex2Hom 3 4)

private lemma ex2PathBypass_arrows :
    ex2PathBypass.arrows =
      [⟨0, 1, (() : Ex2Hom 0 1)⟩, ⟨1, 3, (() : Ex2Hom 1 3)⟩,
       ⟨3, 4, (() : Ex2Hom 3 4)⟩] :=
  arrows_cons3 Ex2Hom _ _ _

private lemma ex2PathViaC_arrows :
    ex2PathViaC.arrows =
      [⟨0, 1, (() : Ex2Hom 0 1)⟩, ⟨1, 2, (() : Ex2Hom 1 2)⟩,
       ⟨2, 3, (() : Ex2Hom 2 3)⟩, ⟨3, 4, (() : Ex2Hom 3 4)⟩] :=
  arrows_cons4 Ex2Hom _ _ _ _

private lemma ex2Path02_arrows :
    ex2Path02.arrows =
      [⟨0, 1, (() : Ex2Hom 0 1)⟩, ⟨1, 2, (() : Ex2Hom 1 2)⟩] :=
  arrows_cons2 Ex2Hom _ _

private lemma ex2Path24_arrows :
    ex2Path24.arrows =
      [⟨2, 3, (() : Ex2Hom 2 3)⟩, ⟨3, 4, (() : Ex2Hom 3 4)⟩] :=
  arrows_cons2 Ex2Hom _ _

private lemma ex2PathBypass_isPath : ex2PathBypass.IsPath := by
  have hv : ex2PathBypass.vertices = [0, 1, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex2PathViaC_isPath : ex2PathViaC.IsPath := by
  have hv : ex2PathViaC.vertices = [0, 1, 2, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex2Path02_isPath : ex2Path02.IsPath := by
  have hv : ex2Path02.vertices = [0, 1, 2] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma ex2Path24_isPath : ex2Path24.IsPath := by
  have hv : ex2Path24.vertices = [2, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

/-- In Example 2, `ex2PathBypass` is a simple `(a, b)`-path avoiding vertex `c` (`2`). -/
theorem example2_exists_path_avoiding_c :
    ∃ p : ArrowWalk Ex2Hom 0 4, p.IsPath ∧ (2 : Fin 5) ∉ p.vertices := by
  refine ⟨ex2PathBypass, ex2PathBypass_isPath, ?_⟩
  have hv : ex2PathBypass.vertices = [0, 1, 3, 4] := rfl
  rw [hv]
  decide

private lemma ex2_mem_arrows_01 {v : Fin 5} (p : ArrowWalk Ex2Hom 0 v) (hv : v ≠ 0) :
    (⟨0, 1, ()⟩ : Σ x y, Ex2Hom x y) ∈ p.arrows := by
  induction p with
  | nil => exact (hv rfl).elim
  | @cons u w q e ih =>
    change ArrowWalk Ex2Hom 0 u at q
    change Ex2Hom u w at e
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases u
    · fin_cases w <;> cases e; exact Or.inr rfl
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))

private lemma ex2_reach_to_4 {u : Fin 5} (p : ArrowWalk Ex2Hom u 4) :
    u = 4 ∨ (⟨3, 4, ()⟩ : Σ x y, Ex2Hom x y) ∈ p.arrows := by
  cases p with
  | nil => left; rfl
  | @cons x y q e =>
    change Ex2Hom x 4 at e
    right
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases x <;> cases e
    exact Or.inr rfl

private lemma ex2_mem_arrows_34 {u : Fin 5} (p : ArrowWalk Ex2Hom u 4) (hu : u ≠ 4) :
    (⟨3, 4, ()⟩ : Σ x y, Ex2Hom x y) ∈ p.arrows :=
  (ex2_reach_to_4 p).resolve_left hu

/-- The exact `(a,b)`-bridges of Example 2 are `(a, c')` and `(c'', b)`. -/
theorem example2_bridgeFinset_eq :
    bridgeFinset Ex2Hom 0 4 = {(⟨0, 1, ()⟩ : Σ x y, Ex2Hom x y), ⟨3, 4, ()⟩} := by
  ext a
  simp only [mem_bridgeFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h1 := h ex2PathBypass ex2PathBypass_isPath
    have h2 := h ex2PathViaC ex2PathViaC_isPath
    rw [ex2PathBypass_arrows] at h1
    rw [ex2PathViaC_arrows] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    rcases h1 with rfl | rfl | rfl
    · left; rfl
    · exfalso
      rcases h2 with h2 | h2 | h2 | h2 <;>
        exact absurd (congrArg (fun a ↦ (a.1, a.2.1)) h2) (by decide)
    · right; rfl
  · rintro (rfl | rfl) p _
    · exact ex2_mem_arrows_01 p (by decide)
    · exact ex2_mem_arrows_34 p (by decide)

/-- The exact `(a,c)`-bridges of Example 2 are `(a, c')` and `(c', c)`. -/
theorem example2_bridgeFinset_ac :
    bridgeFinset Ex2Hom 0 2 = {(⟨0, 1, ()⟩ : Σ x y, Ex2Hom x y), ⟨1, 2, ()⟩} := by
  ext a
  simp only [mem_bridgeFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h1 := h ex2Path02 ex2Path02_isPath
    rw [ex2Path02_arrows] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl) p _
    · exact ex2_mem_arrows_01 p (by decide)
    · cases p with
      | @cons u w q e =>
        change Ex2Hom u 2 at e
        rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
        fin_cases u <;> cases e
        exact Or.inr rfl

/-- The exact `(c,b)`-bridges of Example 2 are `(c, c'')` and `(c'', b)`. -/
theorem example2_bridgeFinset_cb :
    bridgeFinset Ex2Hom 2 4 = {(⟨2, 3, ()⟩ : Σ x y, Ex2Hom x y), ⟨3, 4, ()⟩} := by
  ext a
  simp only [mem_bridgeFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h1 := h ex2Path24 ex2Path24_isPath
    rw [ex2Path24_arrows] at h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl) p _
    · have hc2 : ∀ {u : Fin 5} (q : ArrowWalk Ex2Hom 2 u),
          u = 2 ∨ (⟨2, 3, ()⟩ : Σ x y, Ex2Hom x y) ∈ q.arrows := by
        intro u q
        induction q with
        | nil => left; rfl
        | @cons x y r e ih =>
          change Ex2Hom x y at e
          rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
          rcases ih with rfl | hmem
          · fin_cases y <;> cases e; right; exact Or.inr rfl
          · right; exact Or.inl hmem
      exact (hc2 p).resolve_left (by decide)
    · exact ex2_mem_arrows_34 p (by decide)

/-- In Example 2 with unit edge lengths $\mu_e = 1$, $\mu_{a,b} = 2$ while
$\mu_{a,c} + \mu_{c,b} = 2 + 2 = 4$, demonstrating that `Example 2` (unit lengths on the graph of
Figure 4) yields $\mu_{a,b} < \mu_{a,c} + \mu_{c,b}$ rather than equality; see
`README.md#formalization-notes`. -/
theorem example2_unit_bridgeDist_values :
    bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 4 = 2 ∧
      bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 2 = 2 ∧
      bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 2 4 = 2 := by
  have h1 : bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 4 = 2 := by
    rw [bridgeDist_of_nonempty _ ⟨ex2PathBypass⟩, example2_bridgeFinset_eq]
    rw [Finset.sum_pair (by decide)]
    norm_num
  have h2 : bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 2 = 2 := by
    rw [bridgeDist_of_nonempty _ ⟨ex2Path02⟩, example2_bridgeFinset_ac]
    rw [Finset.sum_pair (by decide)]
    norm_num
  have h3 : bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 2 4 = 2 := by
    rw [bridgeDist_of_nonempty _ ⟨ex2Path24⟩, example2_bridgeFinset_cb]
    rw [Finset.sum_pair (by decide)]
    norm_num
  exact ⟨h1, h2, h3⟩

/-- A loopless 5-vertex multidigraph (`0 = a`, `1 = c'`, `2 = c`, `3 = c''`, `4 = b`) obtained from
Figure 4 by doubling `(c', c)` and `(c, c'')`: here $\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$ with
unit edge lengths while the `(a,b)`-path `a → c' → c'' → b` avoids `c`. -/
def EqAvoidCHom : Fin 5 → Fin 5 → Type
  | 0, 1 => Unit
  | 1, 2 => Bool
  | 2, 3 => Bool
  | 3, 4 => Unit
  | 1, 3 => Unit
  | _, _ => Empty

/-- Fintype instance for arrows of `EqAvoidCHom`. -/
instance (x y : Fin 5) : Fintype (EqAvoidCHom x y) :=
  match x, y with
  | 0, 1 | 3, 4 | 1, 3 => inferInstanceAs (Fintype Unit)
  | 1, 2 | 2, 3 => inferInstanceAs (Fintype Bool)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `EqAvoidCHom`. -/
instance (x y : Fin 5) : DecidableEq (EqAvoidCHom x y) :=
  match x, y with
  | 0, 1 | 3, 4 | 1, 3 => inferInstanceAs (DecidableEq Unit)
  | 1, 2 | 2, 3 => inferInstanceAs (DecidableEq Bool)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4
  | 1, 0 | 1, 1 | 1, 4
  | 2, 0 | 2, 1 | 2, 2 | 2, 4
  | 3, 0 | 3, 1 | 3, 2 | 3, 3
  | 4, 0 | 4, 1 | 4, 2 | 4, 3 | 4, 4 => inferInstanceAs (DecidableEq Empty)

/-- `EqAvoidCHom` is loopless. -/
theorem eqAvoidCHom_isLoopless : IsLoopless EqAvoidCHom := by
  rw [isLoopless_iff]
  intro v; fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)

private def eqAvoidCPathBypass : ArrowWalk EqAvoidCHom 0 4 :=
  (((ArrowWalk.nil 0).cons (x := 1) (() : EqAvoidCHom 0 1)).cons
    (x := 3) (() : EqAvoidCHom 1 3)).cons (x := 4) (() : EqAvoidCHom 3 4)

private def eqAvoidCPathTrue : ArrowWalk EqAvoidCHom 0 4 :=
  ((((ArrowWalk.nil 0).cons (x := 1) (() : EqAvoidCHom 0 1)).cons
    (x := 2) (true : EqAvoidCHom 1 2)).cons (x := 3) (true : EqAvoidCHom 2 3)).cons
      (x := 4) (() : EqAvoidCHom 3 4)

private def eqAvoidCPath02True : ArrowWalk EqAvoidCHom 0 2 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : EqAvoidCHom 0 1)).cons
    (x := 2) (true : EqAvoidCHom 1 2)

private def eqAvoidCPath02False : ArrowWalk EqAvoidCHom 0 2 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : EqAvoidCHom 0 1)).cons
    (x := 2) (false : EqAvoidCHom 1 2)

private def eqAvoidCPath24True : ArrowWalk EqAvoidCHom 2 4 :=
  ((ArrowWalk.nil 2).cons (x := 3) (true : EqAvoidCHom 2 3)).cons
    (x := 4) (() : EqAvoidCHom 3 4)

private def eqAvoidCPath24False : ArrowWalk EqAvoidCHom 2 4 :=
  ((ArrowWalk.nil 2).cons (x := 3) (false : EqAvoidCHom 2 3)).cons
    (x := 4) (() : EqAvoidCHom 3 4)

private lemma eqAvoidCPathBypass_arrows :
    eqAvoidCPathBypass.arrows =
      [⟨0, 1, (() : EqAvoidCHom 0 1)⟩, ⟨1, 3, (() : EqAvoidCHom 1 3)⟩,
       ⟨3, 4, (() : EqAvoidCHom 3 4)⟩] :=
  arrows_cons3 EqAvoidCHom _ _ _

private lemma eqAvoidCPathTrue_arrows :
    eqAvoidCPathTrue.arrows =
      [⟨0, 1, (() : EqAvoidCHom 0 1)⟩, ⟨1, 2, (true : EqAvoidCHom 1 2)⟩,
       ⟨2, 3, (true : EqAvoidCHom 2 3)⟩, ⟨3, 4, (() : EqAvoidCHom 3 4)⟩] :=
  arrows_cons4 EqAvoidCHom _ _ _ _

private lemma eqAvoidCPath02True_arrows :
    eqAvoidCPath02True.arrows =
      [⟨0, 1, (() : EqAvoidCHom 0 1)⟩, ⟨1, 2, (true : EqAvoidCHom 1 2)⟩] :=
  arrows_cons2 EqAvoidCHom _ _

private lemma eqAvoidCPath02False_arrows :
    eqAvoidCPath02False.arrows =
      [⟨0, 1, (() : EqAvoidCHom 0 1)⟩, ⟨1, 2, (false : EqAvoidCHom 1 2)⟩] :=
  arrows_cons2 EqAvoidCHom _ _

private lemma eqAvoidCPath24True_arrows :
    eqAvoidCPath24True.arrows =
      [⟨2, 3, (true : EqAvoidCHom 2 3)⟩, ⟨3, 4, (() : EqAvoidCHom 3 4)⟩] :=
  arrows_cons2 EqAvoidCHom _ _

private lemma eqAvoidCPath24False_arrows :
    eqAvoidCPath24False.arrows =
      [⟨2, 3, (false : EqAvoidCHom 2 3)⟩, ⟨3, 4, (() : EqAvoidCHom 3 4)⟩] :=
  arrows_cons2 EqAvoidCHom _ _

private lemma eqAvoidCPathBypass_isPath : eqAvoidCPathBypass.IsPath := by
  have hv : eqAvoidCPathBypass.vertices = [0, 1, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidCPathTrue_isPath : eqAvoidCPathTrue.IsPath := by
  have hv : eqAvoidCPathTrue.vertices = [0, 1, 2, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidCPath02True_isPath : eqAvoidCPath02True.IsPath := by
  have hv : eqAvoidCPath02True.vertices = [0, 1, 2] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidCPath02False_isPath : eqAvoidCPath02False.IsPath := by
  have hv : eqAvoidCPath02False.vertices = [0, 1, 2] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidCPath24True_isPath : eqAvoidCPath24True.IsPath := by
  have hv : eqAvoidCPath24True.vertices = [2, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidCPath24False_isPath : eqAvoidCPath24False.IsPath := by
  have hv : eqAvoidCPath24False.vertices = [2, 3, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma eqAvoidC_mem_01 {v : Fin 5} (p : ArrowWalk EqAvoidCHom 0 v) (hv : v ≠ 0) :
    (⟨0, 1, ()⟩ : Σ x y, EqAvoidCHom x y) ∈ p.arrows := by
  induction p with
  | nil => exact (hv rfl).elim
  | @cons u w q e ih =>
    change ArrowWalk EqAvoidCHom 0 u at q
    change EqAvoidCHom u w at e
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases u
    · fin_cases w <;> cases e; exact Or.inr rfl
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))

private lemma eqAvoidC_reach_to_4 {u : Fin 5} (p : ArrowWalk EqAvoidCHom u 4) :
    u = 4 ∨ (⟨3, 4, ()⟩ : Σ x y, EqAvoidCHom x y) ∈ p.arrows := by
  cases p with
  | nil => left; rfl
  | @cons x y q e =>
    change EqAvoidCHom x 4 at e
    right
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases x <;> cases e
    exact Or.inr rfl

private lemma eqAvoidC_mem_34 {u : Fin 5} (p : ArrowWalk EqAvoidCHom u 4) (hu : u ≠ 4) :
    (⟨3, 4, ()⟩ : Σ x y, EqAvoidCHom x y) ∈ p.arrows :=
  (eqAvoidC_reach_to_4 p).resolve_left hu

/-- On `EqAvoidCHom` with unit lengths, $\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$ holds even though
`eqAvoidCPathBypass` avoids `c = 2`. -/
theorem example2_repaired_bridgeDist_eq_add_while_avoids_c :
    bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 0 4 =
        bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 0 2 +
        bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 2 4 ∧
      bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 0 4 = 2 ∧
      ∃ p : ArrowWalk EqAvoidCHom 0 4, p.IsPath ∧ (2 : Fin 5) ∉ p.vertices := by
  have hB04 :
      bridgeFinset EqAvoidCHom 0 4 =
        {(⟨0, 1, ()⟩ : Σ x y, EqAvoidCHom x y), ⟨3, 4, ()⟩} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h eqAvoidCPathBypass eqAvoidCPathBypass_isPath
      have h2 := h eqAvoidCPathTrue eqAvoidCPathTrue_isPath
      rw [eqAvoidCPathBypass_arrows] at h1
      rw [eqAvoidCPathTrue_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl
      · left; rfl
      · exfalso
        rcases h2 with h2 | h2 | h2 | h2 <;>
          exact absurd (congrArg (fun a ↦ (a.1, a.2.1)) h2) (by decide)
      · right; rfl
    · rintro (rfl | rfl) p _
      · exact eqAvoidC_mem_01 p (by decide)
      · exact eqAvoidC_mem_34 p (by decide)
  have hB02 : bridgeFinset EqAvoidCHom 0 2 = {(⟨0, 1, ()⟩ : Σ x y, EqAvoidCHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h eqAvoidCPath02True eqAvoidCPath02True_isPath
      have h2 := h eqAvoidCPath02False eqAvoidCPath02False_isPath
      rw [eqAvoidCPath02True_arrows] at h1
      rw [eqAvoidCPath02False_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl
      · rfl
      · exfalso
        rcases h2 with h2 | h2
        · exact absurd (congrArg Sigma.fst h2) (by decide)
        · have hf : (true : Bool) = false :=
            eq_of_heq ((Sigma.mk.inj_iff.1 ((Sigma.mk.inj_iff.1 h2).2 |> eq_of_heq)).2)
          exact absurd hf (by decide)
    · rintro rfl p _
      exact eqAvoidC_mem_01 p (by decide)
  have hB24 : bridgeFinset EqAvoidCHom 2 4 = {(⟨3, 4, ()⟩ : Σ x y, EqAvoidCHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h eqAvoidCPath24True eqAvoidCPath24True_isPath
      have h2 := h eqAvoidCPath24False eqAvoidCPath24False_isPath
      rw [eqAvoidCPath24True_arrows] at h1
      rw [eqAvoidCPath24False_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl
      · exfalso
        rcases h2 with h2 | h2
        · have hf : (true : Bool) = false :=
            eq_of_heq ((Sigma.mk.inj_iff.1 ((Sigma.mk.inj_iff.1 h2).2 |> eq_of_heq)).2)
          exact absurd hf (by decide)
        · exact absurd (congrArg Sigma.fst h2) (by decide)
      · rfl
    · rintro rfl p _
      exact eqAvoidC_mem_34 p (by decide)
  have hd04 : bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 0 4 = 2 := by
    rw [bridgeDist_of_nonempty _ ⟨eqAvoidCPathBypass⟩, hB04, Finset.sum_pair (by decide)]
    norm_num
  have hd02 : bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 0 2 = 1 := by
    rw [bridgeDist_of_nonempty _ ⟨eqAvoidCPath02True⟩, hB02, Finset.sum_singleton]
    rfl
  have hd24 : bridgeDist EqAvoidCHom (1 : Assignment EqAvoidCHom ℝ≥0∞) 2 4 = 1 := by
    rw [bridgeDist_of_nonempty _ ⟨eqAvoidCPath24True⟩, hB24, Finset.sum_singleton]
    rfl
  refine ⟨?_, hd04, eqAvoidCPathBypass, eqAvoidCPathBypass_isPath, ?_⟩
  · rw [hd04, hd02, hd24]
    norm_num
  · have hv : eqAvoidCPathBypass.vertices = [0, 1, 3, 4] := rfl
    rw [hv]
    decide

end Example2

/-! ### Counterexamples for `README.md#formalization-notes` -/

section ErrataCounterexamples

/-- `Ex2Hom` with unit edge lengths refutes the claim that $\mu(a,b) = \mu(a,c) + \mu(c,b)$ holds
if and only if each $(a,b)$-bridge is either an $(a,c)$-bridge or a $(c,b)$-bridge: every
$(a,b)$-bridge is indeed an $(a,c)$- or $(c,b)$-bridge, yet $\mu(a,b) = 2 < 4 =
\mu(a,c) + \mu(c,b)$. -/
theorem counterexample_abstract_subset_not_eq :
    IsLoopless Ex2Hom ∧
      (∀ e : Σ x y, Ex2Hom x y, IsBridge Ex2Hom 0 4 e →
        IsBridge Ex2Hom 0 2 e ∨ IsBridge Ex2Hom 2 4 e) ∧
      bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 4 ≠
        bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 0 2 +
        bridgeDist Ex2Hom (1 : Assignment Ex2Hom ℝ≥0∞) 2 4 := by
  refine ⟨ex2Hom_isLoopless, fun _ he ↦ isBridge_or he, ?_⟩
  obtain ⟨h04, h02, h24⟩ := example2_unit_bridgeDist_values
  rw [h04, h02, h24]
  norm_num

/-- 3-vertex loopless graph (`0 = a`, `1 = b`, `2 = c`) with edges `(0,1)`, `(0,2)`, `(2,1)`.
Every $(a,b)$-path exists, $(a,c)$- and $(c,b)$-paths exist, the $(a,c)$-bridge `(0,2)`
precedes the $(c,b)$-bridge `(2,1)` on the $(a,b)$-path `a → c → b` (so (ii) holds), yet
$\mu(a,b) = 0 \ne 2 = \mu(a,c) + \mu(c,b)$, and not every $(a,b)$-path traverses `(0,2)` before
`(2,1)`. -/
def BypassTriHom : Fin 3 → Fin 3 → Type
  | 0, 1 => Unit
  | 0, 2 => Unit
  | 2, 1 => Unit
  | _, _ => Empty

/-- Fintype instance for arrows of `BypassTriHom`. -/
instance (x y : Fin 3) : Fintype (BypassTriHom x y) :=
  match x, y with
  | 0, 1 | 0, 2 | 2, 1 => inferInstanceAs (Fintype Unit)
  | 0, 0 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `BypassTriHom`. -/
instance (x y : Fin 3) : DecidableEq (BypassTriHom x y) :=
  match x, y with
  | 0, 1 | 0, 2 | 2, 1 => inferInstanceAs (DecidableEq Unit)
  | 0, 0 | 1, 0 | 1, 1 | 1, 2 | 2, 0 | 2, 2 => inferInstanceAs (DecidableEq Empty)

private def triPathDirect : ArrowWalk BypassTriHom 0 1 :=
  (ArrowWalk.nil 0).cons (x := 1) (() : BypassTriHom 0 1)

private def triPathViaC : ArrowWalk BypassTriHom 0 1 :=
  ((ArrowWalk.nil 0).cons (x := 2) (() : BypassTriHom 0 2)).cons
    (x := 1) (() : BypassTriHom 2 1)

private def triPath02 : ArrowWalk BypassTriHom 0 2 :=
  (ArrowWalk.nil 0).cons (x := 2) (() : BypassTriHom 0 2)

private def triPath21 : ArrowWalk BypassTriHom 2 1 :=
  (ArrowWalk.nil 2).cons (x := 1) (() : BypassTriHom 2 1)

private lemma triPathDirect_arrows :
    triPathDirect.arrows = [⟨0, 1, (() : BypassTriHom 0 1)⟩] :=
  arrows_cons1 BypassTriHom _

private lemma triPathViaC_arrows :
    triPathViaC.arrows =
      [⟨0, 2, (() : BypassTriHom 0 2)⟩, ⟨2, 1, (() : BypassTriHom 2 1)⟩] :=
  arrows_cons2 BypassTriHom _ _

private lemma triPath02_arrows :
    triPath02.arrows = [⟨0, 2, (() : BypassTriHom 0 2)⟩] :=
  arrows_cons1 BypassTriHom _

private lemma triPath21_arrows :
    triPath21.arrows = [⟨2, 1, (() : BypassTriHom 2 1)⟩] :=
  arrows_cons1 BypassTriHom _

private lemma triPathDirect_isPath : triPathDirect.IsPath := by
  have hv : triPathDirect.vertices = [0, 1] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma triPathViaC_isPath : triPathViaC.IsPath := by
  have hv : triPathViaC.vertices = [0, 2, 1] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma triPath02_isPath : triPath02.IsPath := by
  have hv : triPath02.vertices = [0, 2] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma triPath21_isPath : triPath21.IsPath := by
  have hv : triPath21.vertices = [2, 1] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma bypassTri_bridge02 : IsBridge BypassTriHom 0 2 ⟨0, 2, ()⟩ := by
  intro p _
  cases p with
  | @cons u w q e =>
    change BypassTriHom u 2 at e
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases u
    · cases e; exact Or.inr rfl
    · cases e
    · cases e

private lemma bypassTri_mem_02_or_of_to2 {u : Fin 3} (p : ArrowWalk BypassTriHom 2 u) :
    u = 2 ∨ u = 1 := by
  induction p with
  | nil => left; rfl
  | @cons x y _ e ih =>
    change BypassTriHom x y at e
    rcases ih with rfl | rfl <;> fin_cases y <;> cases e
    right; rfl

private lemma bypassTri_bridge21 : IsBridge BypassTriHom 2 1 ⟨2, 1, ()⟩ := by
  intro p _
  cases p with
  | @cons u w q e =>
    change ArrowWalk BypassTriHom 2 u at q
    change BypassTriHom u 1 at e
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases u
    · exfalso
      rcases bypassTri_mem_02_or_of_to2 q with h | h <;> exact absurd h (by decide)
    · cases e
    · cases e; exact Or.inr rfl

/-- Counterexample refuting `(ii) → (i)` and `(ii) → (iii)` on a loopless 3-vertex unit-length
network (`a = 0`, `b = 1`, `c = 2`): some `(a,b)`-path (`triPathViaC`) passes every `(a,c)`-bridge
strictly before every `(c,b)`-bridge, yet `(i)` and `(iii)` both fail. -/
theorem counterexample_prop32_ii_implies_i :
    IsLoopless BypassTriHom ∧
      (∃ p : ArrowWalk BypassTriHom 0 1, p.IsPath ∧
        ∀ e₁ e₂, IsBridge BypassTriHom 0 2 e₁ → IsBridge BypassTriHom 2 1 e₂ → p.ArcLt e₁ e₂) ∧
      bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 0 1 ≠
        bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 0 2 +
        bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 2 1 ∧
      ¬ (∀ p : ArrowWalk BypassTriHom 0 1, p.IsPath →
        ∀ e₁ e₂, IsBridge BypassTriHom 0 2 e₁ → IsBridge BypassTriHom 2 1 e₂ → p.ArcLt e₁ e₂) := by
  have hloop : IsLoopless BypassTriHom := by
    rw [isLoopless_iff]
    intro v; fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)
  have hB01_empty : bridgeFinset BypassTriHom 0 1 = ∅ := by
    ext a
    simp only [mem_bridgeFinset, Finset.notMem_empty, iff_false]
    intro h
    have h1 := h triPathDirect triPathDirect_isPath
    have h2 := h triPathViaC triPathViaC_isPath
    rw [triPathDirect_arrows] at h1
    rw [triPathViaC_arrows] at h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
    subst h1
    rcases h2 with h2 | h2 <;> exact absurd (congrArg (fun a ↦ (a.1, a.2.1)) h2) (by decide)
  have hd01 : bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 0 1 = 0 :=
    bridgeDist_eq_zero_of_bridgeFinset_eq_empty _ ⟨triPathDirect⟩ hB01_empty
  have hB02_finset :
      bridgeFinset BypassTriHom 0 2 = {(⟨0, 2, ()⟩ : Σ x y, BypassTriHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h triPath02 triPath02_isPath
      rw [triPath02_arrows] at h1
      simpa using h1
    · rintro rfl
      exact bypassTri_bridge02
  have hB21_finset :
      bridgeFinset BypassTriHom 2 1 = {(⟨2, 1, ()⟩ : Σ x y, BypassTriHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h triPath21 triPath21_isPath
      rw [triPath21_arrows] at h1
      simpa using h1
    · rintro rfl
      exact bypassTri_bridge21
  have hd02 : bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 0 2 = 1 := by
    rw [bridgeDist_of_nonempty _ ⟨triPath02⟩, hB02_finset, Finset.sum_singleton]
    rfl
  have hd21 : bridgeDist BypassTriHom (1 : Assignment BypassTriHom ℝ≥0∞) 2 1 = 1 := by
    rw [bridgeDist_of_nonempty _ ⟨triPath21⟩, hB21_finset, Finset.sum_singleton]
    rfl
  refine ⟨hloop, ⟨triPathViaC, triPathViaC_isPath, fun e₁ e₂ he₁ he₂ ↦ ?_⟩, ?_, fun h ↦ ?_⟩
  · have h1 : e₁ = ⟨0, 2, ()⟩ := by
      have h1' := mem_bridgeFinset.2 he₁
      rw [hB02_finset, Finset.mem_singleton] at h1'
      exact h1'
    have h2 : e₂ = ⟨2, 1, ()⟩ := by
      have h2' := mem_bridgeFinset.2 he₂
      rw [hB21_finset, Finset.mem_singleton] at h2'
      exact h2'
    subst h1; subst h2
    rw [ArrowWalk.arcLt_iff]
    refine ⟨0, 1, ?_, ?_, by omega, ?_, ?_⟩
    · rw [triPathViaC_arrows]; decide
    · rw [triPathViaC_arrows]; decide
    · simp [triPathViaC_arrows]
    · simp [triPathViaC_arrows]
  · rw [hd01, hd02, hd21]
    norm_num
  · have hmem := (h triPathDirect triPathDirect_isPath _ _ bypassTri_bridge02
      bypassTri_bridge21).mem_left
    rw [triPathDirect_arrows] at hmem
    simp only [List.mem_singleton] at hmem
    exact absurd (congrArg (fun a ↦ a.2.1) hmem) (by decide)

/-- A loopless 6-vertex multidigraph (`0 = a`, `1 = u₀`, `2 = u`, `3 = v`, `4 = c`, `5 = b`)
with edges `(0,1)`, `(1,2)`, `(2,3)`, `(3,5)`, and two parallel edges on `(1,4)` and `(4,3)`:
every `(a,b)`-path traverses `(0,1)` before `(3,5)`, yet `u = 2` has no `(u, c)`-path. -/
def BypassSplitHom : Fin 6 → Fin 6 → Type
  | 0, 1 => Unit
  | 1, 2 => Unit
  | 2, 3 => Unit
  | 3, 5 => Unit
  | 1, 4 => Bool
  | 4, 3 => Bool
  | _, _ => Empty

/-- Fintype instance for arrows of `BypassSplitHom`. -/
instance (x y : Fin 6) : Fintype (BypassSplitHom x y) :=
  match x, y with
  | 0, 1 | 1, 2 | 2, 3 | 3, 5 => inferInstanceAs (Fintype Unit)
  | 1, 4 | 4, 3 => inferInstanceAs (Fintype Bool)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 3 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => inferInstanceAs (Fintype Empty)

/-- DecidableEq instance for arrows of `BypassSplitHom`. -/
instance (x y : Fin 6) : DecidableEq (BypassSplitHom x y) :=
  match x, y with
  | 0, 1 | 1, 2 | 2, 3 | 3, 5 => inferInstanceAs (DecidableEq Unit)
  | 1, 4 | 4, 3 => inferInstanceAs (DecidableEq Bool)
  | 0, 0 | 0, 2 | 0, 3 | 0, 4 | 0, 5
  | 1, 0 | 1, 1 | 1, 3 | 1, 5
  | 2, 0 | 2, 1 | 2, 2 | 2, 4 | 2, 5
  | 3, 0 | 3, 1 | 3, 2 | 3, 3 | 3, 4
  | 4, 0 | 4, 1 | 4, 2 | 4, 4 | 4, 5
  | 5, 0 | 5, 1 | 5, 2 | 5, 3 | 5, 4 | 5, 5 => inferInstanceAs (DecidableEq Empty)

private lemma bypassSplitHom_isLoopless : IsLoopless BypassSplitHom := by
  rw [isLoopless_iff]
  intro v; fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)

private def splitPathBypass : ArrowWalk BypassSplitHom 0 5 :=
  ((((ArrowWalk.nil 0).cons (x := 1) (() : BypassSplitHom 0 1)).cons
    (x := 2) (() : BypassSplitHom 1 2)).cons (x := 3) (() : BypassSplitHom 2 3)).cons
      (x := 5) (() : BypassSplitHom 3 5)

private def splitPathViaC : ArrowWalk BypassSplitHom 0 5 :=
  ((((ArrowWalk.nil 0).cons (x := 1) (() : BypassSplitHom 0 1)).cons
    (x := 4) (true : BypassSplitHom 1 4)).cons (x := 3) (true : BypassSplitHom 4 3)).cons
      (x := 5) (() : BypassSplitHom 3 5)

private def splitPath04True : ArrowWalk BypassSplitHom 0 4 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : BypassSplitHom 0 1)).cons
    (x := 4) (true : BypassSplitHom 1 4)

private def splitPath04False : ArrowWalk BypassSplitHom 0 4 :=
  ((ArrowWalk.nil 0).cons (x := 1) (() : BypassSplitHom 0 1)).cons
    (x := 4) (false : BypassSplitHom 1 4)

private def splitPath45True : ArrowWalk BypassSplitHom 4 5 :=
  ((ArrowWalk.nil 4).cons (x := 3) (true : BypassSplitHom 4 3)).cons
    (x := 5) (() : BypassSplitHom 3 5)

private def splitPath45False : ArrowWalk BypassSplitHom 4 5 :=
  ((ArrowWalk.nil 4).cons (x := 3) (false : BypassSplitHom 4 3)).cons
    (x := 5) (() : BypassSplitHom 3 5)

private lemma splitPathBypass_arrows :
    splitPathBypass.arrows =
      [⟨0, 1, (() : BypassSplitHom 0 1)⟩, ⟨1, 2, (() : BypassSplitHom 1 2)⟩,
       ⟨2, 3, (() : BypassSplitHom 2 3)⟩, ⟨3, 5, (() : BypassSplitHom 3 5)⟩] :=
  arrows_cons4 BypassSplitHom _ _ _ _

private lemma splitPathViaC_arrows :
    splitPathViaC.arrows =
      [⟨0, 1, (() : BypassSplitHom 0 1)⟩, ⟨1, 4, (true : BypassSplitHom 1 4)⟩,
       ⟨4, 3, (true : BypassSplitHom 4 3)⟩, ⟨3, 5, (() : BypassSplitHom 3 5)⟩] :=
  arrows_cons4 BypassSplitHom _ _ _ _

private lemma splitPath04True_arrows :
    splitPath04True.arrows =
      [⟨0, 1, (() : BypassSplitHom 0 1)⟩, ⟨1, 4, (true : BypassSplitHom 1 4)⟩] :=
  arrows_cons2 BypassSplitHom _ _

private lemma splitPath04False_arrows :
    splitPath04False.arrows =
      [⟨0, 1, (() : BypassSplitHom 0 1)⟩, ⟨1, 4, (false : BypassSplitHom 1 4)⟩] :=
  arrows_cons2 BypassSplitHom _ _

private lemma splitPath45True_arrows :
    splitPath45True.arrows =
      [⟨4, 3, (true : BypassSplitHom 4 3)⟩, ⟨3, 5, (() : BypassSplitHom 3 5)⟩] :=
  arrows_cons2 BypassSplitHom _ _

private lemma splitPath45False_arrows :
    splitPath45False.arrows =
      [⟨4, 3, (false : BypassSplitHom 4 3)⟩, ⟨3, 5, (() : BypassSplitHom 3 5)⟩] :=
  arrows_cons2 BypassSplitHom _ _

private lemma splitPathBypass_isPath : splitPathBypass.IsPath := by
  have hv : splitPathBypass.vertices = [0, 1, 2, 3, 5] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma splitPathViaC_isPath : splitPathViaC.IsPath := by
  have hv : splitPathViaC.vertices = [0, 1, 4, 3, 5] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma splitPath04True_isPath : splitPath04True.IsPath := by
  have hv : splitPath04True.vertices = [0, 1, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma splitPath04False_isPath : splitPath04False.IsPath := by
  have hv : splitPath04False.vertices = [0, 1, 4] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma splitPath45True_isPath : splitPath45True.IsPath := by
  have hv : splitPath45True.vertices = [4, 3, 5] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma splitPath45False_isPath : splitPath45False.IsPath := by
  have hv : splitPath45False.vertices = [4, 3, 5] := rfl
  rw [ArrowWalk.isPath_def, hv]
  decide

private lemma split_mem_01 {v : Fin 6} (p : ArrowWalk BypassSplitHom 0 v) (hv : v ≠ 0) :
    (⟨0, 1, ()⟩ : Σ x y, BypassSplitHom x y) ∈ p.arrows := by
  induction p with
  | nil => exact (hv rfl).elim
  | @cons u w q e ih =>
    change ArrowWalk BypassSplitHom 0 u at q
    change BypassSplitHom u w at e
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases u
    · fin_cases w <;> cases e; exact Or.inr rfl
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))
    · exact Or.inl (ih (by decide))

private lemma split_reach_to_5 {u : Fin 6} (p : ArrowWalk BypassSplitHom u 5) :
    u = 5 ∨ (⟨3, 5, ()⟩ : Σ x y, BypassSplitHom x y) ∈ p.arrows := by
  cases p with
  | nil => left; rfl
  | @cons x y q e =>
    change BypassSplitHom x 5 at e
    right
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton]
    fin_cases x <;> cases e
    exact Or.inr rfl

private lemma split_mem_35 {u : Fin 6} (p : ArrowWalk BypassSplitHom u 5) (hu : u ≠ 5) :
    (⟨3, 5, ()⟩ : Σ x y, BypassSplitHom x y) ∈ p.arrows :=
  (split_reach_to_5 p).resolve_left hu

/-- Counterexample refuting `(iii) → (iv)`: in `BypassSplitHom` (`a = 0`, `c = 4`, `b = 5`) with
unit lengths, `(0, 1)` is the unique `(a,c)`-bridge and `(3, 5)` is the unique `(c,b)`-bridge;
every `(a,b)`-path traverses `(0,1)` strictly before `(3,5)` and
$\mu_{a,b} = \mu_{a,c} + \mu_{c,b} = 2$, yet the `(2, 3)`-path (extendable to
`a → 1 → 2 → 3 → b`) starts at `u = 2` having no `(u, c)`-path at all. -/
theorem counterexample_prop32_iii_implies_iv :
    IsLoopless BypassSplitHom ∧
      (∀ p : ArrowWalk BypassSplitHom 0 5, p.IsPath →
        (∀ e₁, IsBridge BypassSplitHom 0 4 e₁ → e₁ ∈ p.arrows) ∧
        (∀ e₂, IsBridge BypassSplitHom 4 5 e₂ → e₂ ∈ p.arrows) ∧
        (∀ e₁ e₂, IsBridge BypassSplitHom 0 4 e₁ → IsBridge BypassSplitHom 4 5 e₂ →
          p.ArcLt e₁ e₂)) ∧
      bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 0 5 =
        bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 0 4 +
        bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 4 5 ∧
      (∃ (u v : Fin 6) (q : ArrowWalk BypassSplitHom u v)
          (pre : ArrowWalk BypassSplitHom 0 u) (suf : ArrowWalk BypassSplitHom v 5),
        ((pre.comp q).comp suf).IsPath ∧ IsEmpty (ArrowWalk BypassSplitHom u 4)) := by
  have hB04 :
      bridgeFinset BypassSplitHom 0 4 = {(⟨0, 1, ()⟩ : Σ x y, BypassSplitHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h splitPath04True splitPath04True_isPath
      have h2 := h splitPath04False splitPath04False_isPath
      rw [splitPath04True_arrows] at h1
      rw [splitPath04False_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl
      · rfl
      · exfalso
        rcases h2 with h2 | h2
        · exact absurd (congrArg Sigma.fst h2) (by decide)
        · have hf : (true : Bool) = false :=
            eq_of_heq ((Sigma.mk.inj_iff.1 ((Sigma.mk.inj_iff.1 h2).2 |> eq_of_heq)).2)
          exact absurd hf (by decide)
    · rintro rfl p _
      exact split_mem_01 p (by decide)
  have hB45 :
      bridgeFinset BypassSplitHom 4 5 = {(⟨3, 5, ()⟩ : Σ x y, BypassSplitHom x y)} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h splitPath45True splitPath45True_isPath
      have h2 := h splitPath45False splitPath45False_isPath
      rw [splitPath45True_arrows] at h1
      rw [splitPath45False_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl
      · exfalso
        rcases h2 with h2 | h2
        · have hf : (true : Bool) = false :=
            eq_of_heq ((Sigma.mk.inj_iff.1 ((Sigma.mk.inj_iff.1 h2).2 |> eq_of_heq)).2)
          exact absurd hf (by decide)
        · exact absurd (congrArg Sigma.fst h2) (by decide)
      · rfl
    · rintro rfl p _
      exact split_mem_35 p (by decide)
  have hB05 :
      bridgeFinset BypassSplitHom 0 5 =
        {(⟨0, 1, ()⟩ : Σ x y, BypassSplitHom x y), ⟨3, 5, ()⟩} := by
    ext a
    simp only [mem_bridgeFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have h1 := h splitPathBypass splitPathBypass_isPath
      have h2 := h splitPathViaC splitPathViaC_isPath
      rw [splitPathBypass_arrows] at h1
      rw [splitPathViaC_arrows] at h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h1 h2
      rcases h1 with rfl | rfl | rfl | rfl
      · left; rfl
      · exfalso
        rcases h2 with h2 | h2 | h2 | h2 <;>
          exact absurd (congrArg (fun a ↦ (a.1, a.2.1)) h2) (by decide)
      · exfalso
        rcases h2 with h2 | h2 | h2 | h2 <;>
          exact absurd (congrArg (fun a ↦ (a.1, a.2.1)) h2) (by decide)
      · right; rfl
    · rintro (rfl | rfl) p _
      · exact split_mem_01 p (by decide)
      · exact split_mem_35 p (by decide)
  have hdist :
      bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 0 5 =
        bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 0 4 +
        bridgeDist BypassSplitHom (1 : Assignment BypassSplitHom ℝ≥0∞) 4 5 := by
    rw [bridgeDist_of_nonempty _ ⟨splitPathBypass⟩, bridgeDist_of_nonempty _ ⟨splitPath04True⟩,
      bridgeDist_of_nonempty _ ⟨splitPath45True⟩, hB05, hB04, hB45,
      Finset.sum_pair (by decide), Finset.sum_singleton, Finset.sum_singleton]
  have hno24 : IsEmpty (ArrowWalk BypassSplitHom 2 4) := by
    refine ⟨fun w ↦ ?_⟩
    have hreach : ∀ {v : Fin 6}, ArrowWalk BypassSplitHom 2 v → v = 2 ∨ v = 3 ∨ v = 5 := by
      intro v w'
      induction w' with
      | nil => left; rfl
      | @cons x y _ e ih =>
        change BypassSplitHom x y at e
        rcases ih with rfl | rfl | rfl <;> fin_cases y <;> cases e
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rcases hreach w with h | h | h <;> exact absurd h (by decide)
  refine ⟨bypassSplitHom_isLoopless, fun p hp ↦ ?_, hdist, 2, 3,
    (ArrowWalk.nil 2).cons (x := 3) (), ((ArrowWalk.nil 0).cons (x := 1) ()).cons (x := 2) (),
    (ArrowWalk.nil 3).cons (x := 5) (), ?_, hno24⟩
  · refine ⟨fun e₁ he₁ ↦ ?_, fun e₂ he₂ ↦ ?_, fun e₁ e₂ he₁ he₂ ↦ ?_⟩
    · have hmem : e₁ ∈ bridgeFinset BypassSplitHom 0 4 := mem_bridgeFinset.2 he₁
      rw [hB04, Finset.mem_singleton] at hmem
      subst hmem
      exact split_mem_01 p (by decide)
    · have hmem : e₂ ∈ bridgeFinset BypassSplitHom 4 5 := mem_bridgeFinset.2 he₂
      rw [hB45, Finset.mem_singleton] at hmem
      subst hmem
      exact split_mem_35 p (by decide)
    · have hm₁ : e₁ ∈ bridgeFinset BypassSplitHom 0 4 := mem_bridgeFinset.2 he₁
      have hm₂ : e₂ ∈ bridgeFinset BypassSplitHom 4 5 := mem_bridgeFinset.2 he₂
      rw [hB04, Finset.mem_singleton] at hm₁
      rw [hB45, Finset.mem_singleton] at hm₂
      subst hm₁; subst hm₂
      have hm₁p : (⟨0, 1, ()⟩ : Σ x y, BypassSplitHom x y) ∈ p.arrows := split_mem_01 p (by decide)
      have hm₂p : (⟨3, 5, ()⟩ : Σ x y, BypassSplitHom x y) ∈ p.arrows := split_mem_35 p (by decide)
      rcases ArrowWalk.arcLt_trichotomous p hm₁p hm₂p with hlt | heq | hgt
      · exact hlt
      · simp at heq
      · exfalso
        let q : ArrowWalk BypassSplitHom 0 5 := p.prefixThrough hm₂p
        have hm₀ : (⟨0, 1, ()⟩ : Σ x y, BypassSplitHom x y) ∈ q.arrows :=
          split_mem_01 q (by decide)
        rw [hp.isTrail.mem_arrows_prefixThrough_iff hm₂p] at hm₀
        rcases hm₀ with hlt' | heq'
        · exact hp.isTrail.arcLt_asymm hgt hlt'
        · simp at heq'
  · exact splitPathBypass_isPath

/-- Counterexample showing why strict positivity $\mu_e > 0$ is needed in `(i) ↔ (iii)`:
on `BypassTriHom` (`a = 0`, `b = 1`, `c = 2`), setting $\mu_e = 0$ on all edges gives
$\mu(a,b) = \mu(a,c) + \mu(c,b) = 0$ even though `(iii)` fails. -/
theorem counterexample_prop32_zero_length :
    IsLoopless BypassTriHom ∧
      bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 0 1 =
        bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 0 2 +
        bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 2 1 ∧
      ¬ (∀ p : ArrowWalk BypassTriHom 0 1, p.IsPath →
        ∀ e₁ e₂, IsBridge BypassTriHom 0 2 e₁ → IsBridge BypassTriHom 2 1 e₂ → p.ArcLt e₁ e₂) := by
  have hloop : IsLoopless BypassTriHom := by
    rw [isLoopless_iff]
    intro v; fin_cases v <;> exact inferInstanceAs (IsEmpty Empty)
  refine ⟨hloop, ?_, ?_⟩
  · have hd01 : bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 0 1 = 0 := by
      rw [bridgeDist_of_nonempty _ ⟨triPathDirect⟩]
      simp
    have hd02 : bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 0 2 = 0 := by
      rw [bridgeDist_of_nonempty _ ⟨triPath02⟩]
      simp
    have hd21 : bridgeDist BypassTriHom (0 : Assignment BypassTriHom ℝ≥0∞) 2 1 = 0 := by
      rw [bridgeDist_of_nonempty _ ⟨triPath21⟩]
      simp
    rw [hd01, hd02, hd21, add_zero]
  · intro h
    have hmem := (h triPathDirect triPathDirect_isPath _ _ bypassTri_bridge02
      bypassTri_bridge21).mem_left
    rw [triPathDirect_arrows] at hmem
    simp only [List.mem_singleton] at hmem
    exact absurd (congrArg (fun a ↦ a.2.1) hmem) (by decide)

end ErrataCounterexamples

end Papers.arxiv_2607_09813
