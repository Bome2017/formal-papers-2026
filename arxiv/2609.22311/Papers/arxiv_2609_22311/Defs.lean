module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Kitaev, Artem Pyatkin, "On the
   representation number of chessboard graphs", arXiv:2609.22311,
   https://arxiv.org/abs/2609.22311. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Chessboard.Basic
public import PaperLib.Combinatorics.Chessboard.KnightGraph
public import PaperLib.Combinatorics.WordRepresentable.Basic
public import PaperLib.Combinatorics.WordRepresentable.CircleGraph
public import PaperLib.Combinatorics.WordRepresentable.Neighborhood

import Mathlib.Data.List.GetD

/-!
# Shared Chessboard Graph Symmetries, Embeddings, and Occurrence Positions

This module provides shared rectangular-board symmetries (`rectBoardSwapEquiv`,
`kingGraphRectBoardSwapIso`, `queenGraphRectBoardSwapIso`, `rookGraphRectBoardSwapIso`,
`bishopGraphRectBoardSwapIso`), induced subboard embeddings (`rectBoardInclusion`,
`kingGraphRectBoardEmbedding`, `queenGraphRectBoardEmbedding`, `rookGraphRectBoardEmbedding`,
`bishopGraphRectBoardEmbedding`, `knightGraphRectBoardEmbedding`), representation-number
symmetry and monotonicity lemmas (`repNumENat_kingGraph_comm`, `repNumENat_queenGraph_comm`,
`repNumENat_rookGraph_comm`, `repNumENat_bishopGraph_comm`, `repNumENat_knightGraph_comm`,
`repNumENat_kingGraph_mono`, `repNumENat_queenGraph_mono`, `repNumENat_rookGraph_mono`,
`repNumENat_bishopGraph_mono`, `repNumENat_knightGraph_mono`), and occurrence-position lemmas
(`occPositions`, `mem_occPositions_iff`, `pairwise_lt_occPositions`, `filter_ab_eq_filterMap`,
`length_occPositions`, `alternatesIn_iff_three_indices`, `observation_evident_alternates`, and
Observation `evident` in `observation_evident`, `chessboard_graphs_final.tex:524-526`) for the
formalization of Kitaev and Pyatkin, *On the representation number of chessboard graphs*
(`arXiv:2609.22311`).
-/

public section

namespace Papers.arxiv_2609_22311

open Combinatorics.Chessboard SimpleGraph

/-! ### Rectangular-board swap isomorphisms and subboard embeddings -/

/-- Canonical swap equivalence `rectBoard m n ≃ rectBoard n m`. -/
def rectBoardSwapEquiv (m n : ℕ) : rectBoard m n ≃ rectBoard n m where
  toFun u := ⟨u.1.swap, by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    exact ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩⟩
  invFun u := ⟨u.1.swap, by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    exact ⟨hu.2.2.1, hu.2.2.2, hu.1, hu.2.1⟩⟩
  left_inv u := Subtype.ext (Prod.swap_swap u.1)
  right_inv u := Subtype.ext (Prod.swap_swap u.1)

@[simp] lemma rectBoardSwapEquiv_apply (m n : ℕ) (u : rectBoard m n) :
    (rectBoardSwapEquiv m n u : ℤ × ℤ) = u.1.swap := by
  rfl

/-- Coordinate-swap isomorphism `King_{m,n} ≃g King_{n,m}`. -/
def kingGraphRectBoardSwapIso (m n : ℕ) :
    kingGraph (rectBoard m n) ≃g kingGraph (rectBoard n m) where
  toEquiv := rectBoardSwapEquiv m n
  map_rel_iff' := by
    intro u v
    simp only [kingGraph_adj, kingAdj_def, rectBoardSwapEquiv_apply, ne_eq, Prod.swap_inj]
    constructor
    · rintro ⟨hne, h1, h2⟩; exact ⟨hne, h2, h1⟩
    · rintro ⟨hne, h1, h2⟩; exact ⟨hne, h2, h1⟩

/-- Coordinate-swap isomorphism `Queen_{m,n} ≃g Queen_{n,m}`. -/
def queenGraphRectBoardSwapIso (m n : ℕ) :
    queenGraph (rectBoard m n) ≃g queenGraph (rectBoard n m) where
  toEquiv := rectBoardSwapEquiv m n
  map_rel_iff' := by
    intro u v
    simp only [queenGraph_adj, queenAdj_def, rectBoardSwapEquiv_apply, ne_eq, Prod.swap_inj,
      Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩ <;> rcases h with h | h | h | h
    · right; left; exact h
    · left; exact h
    · right; right; left; exact h.symm
    · right; right; right; omega
    · right; left; exact h
    · left; exact h
    · right; right; left; exact h.symm
    · right; right; right; omega

/-- Coordinate-swap isomorphism `Rook_{m,n} ≃g Rook_{n,m}`. -/
def rookGraphRectBoardSwapIso (m n : ℕ) :
    rookGraph (rectBoard m n) ≃g rookGraph (rectBoard n m) where
  toEquiv := rectBoardSwapEquiv m n
  map_rel_iff' := by
    intro u v
    simp only [rookGraph_adj, rookAdj_def, rectBoardSwapEquiv_apply, ne_eq, Prod.swap_inj]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'.symm⟩, fun ⟨h, h'⟩ ↦ ⟨h, h'.symm⟩⟩

/-- Coordinate-swap isomorphism `Bishop_{m,n} ≃g Bishop_{n,m}`. -/
def bishopGraphRectBoardSwapIso (m n : ℕ) :
    bishopGraph (rectBoard m n) ≃g bishopGraph (rectBoard n m) where
  toEquiv := rectBoardSwapEquiv m n
  map_rel_iff' := by
    intro u v
    simp only [bishopGraph_adj, bishopAdj_def, rectBoardSwapEquiv_apply, ne_eq, Prod.swap_inj,
      Prod.fst_swap, Prod.snd_swap]
    constructor <;> rintro ⟨hne, h⟩ <;> refine ⟨hne, ?_⟩ <;> rcases h with h | h
    · left; exact h.symm
    · right; omega
    · left; exact h.symm
    · right; omega

/-- Canonical inclusion `rectBoard m₁ n₁ ↪ rectBoard m₂ n₂` when `m₁ ≤ m₂` and `n₁ ≤ n₂`. -/
def rectBoardInclusion {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    rectBoard m₁ n₁ ↪ rectBoard m₂ n₂ where
  toFun u := ⟨u.1, by
    have hu := mem_rectBoard_iff.mp u.2
    rw [mem_rectBoard_iff]
    omega⟩
  inj' u v h := by
    cases u; cases v; simp_all

@[simp] lemma rectBoardInclusion_apply {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂)
    (u : rectBoard m₁ n₁) : (rectBoardInclusion hm hn u : ℤ × ℤ) = u.1 := by
  rfl

/-- Induced subboard embedding `King_{m₁,n₁} ↪g King_{m₂,n₂}`. -/
def kingGraphRectBoardEmbedding {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    kingGraph (rectBoard m₁ n₁) ↪g kingGraph (rectBoard m₂ n₂) where
  toEmbedding := rectBoardInclusion hm hn
  map_rel_iff' := by intro u v; simp [kingGraph_adj]

/-- Induced subboard embedding `Queen_{m₁,n₁} ↪g Queen_{m₂,n₂}`. -/
def queenGraphRectBoardEmbedding {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    queenGraph (rectBoard m₁ n₁) ↪g queenGraph (rectBoard m₂ n₂) where
  toEmbedding := rectBoardInclusion hm hn
  map_rel_iff' := by intro u v; simp [queenGraph_adj]

/-- Induced subboard embedding `Rook_{m₁,n₁} ↪g Rook_{m₂,n₂}`. -/
def rookGraphRectBoardEmbedding {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    rookGraph (rectBoard m₁ n₁) ↪g rookGraph (rectBoard m₂ n₂) where
  toEmbedding := rectBoardInclusion hm hn
  map_rel_iff' := by intro u v; simp [rookGraph_adj]

/-- Induced subboard embedding `Bishop_{m₁,n₁} ↪g Bishop_{m₂,n₂}`. -/
def bishopGraphRectBoardEmbedding {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    bishopGraph (rectBoard m₁ n₁) ↪g bishopGraph (rectBoard m₂ n₂) where
  toEmbedding := rectBoardInclusion hm hn
  map_rel_iff' := by intro u v; simp [bishopGraph_adj]

/-- Induced subboard embedding `Knight_{m₁,n₁} ↪g Knight_{m₂,n₂}`. -/
def knightGraphRectBoardEmbedding {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    knightGraph (rectBoard m₁ n₁) ↪g knightGraph (rectBoard m₂ n₂) where
  toEmbedding := rectBoardInclusion hm hn
  map_rel_iff' := by intro u v; simp [knightGraph_adj]

/-- Symmetry of the representation number of king graphs. -/
theorem repNumENat_kingGraph_comm (m n : ℕ) :
    (kingGraph (rectBoard m n)).repNumENat = (kingGraph (rectBoard n m)).repNumENat :=
  (kingGraphRectBoardSwapIso m n).repNumENat_eq

/-- Symmetry of the representation number of queen graphs. -/
theorem repNumENat_queenGraph_comm (m n : ℕ) :
    (queenGraph (rectBoard m n)).repNumENat = (queenGraph (rectBoard n m)).repNumENat :=
  (queenGraphRectBoardSwapIso m n).repNumENat_eq

/-- Symmetry of the representation number of rook graphs. -/
theorem repNumENat_rookGraph_comm (m n : ℕ) :
    (rookGraph (rectBoard m n)).repNumENat = (rookGraph (rectBoard n m)).repNumENat :=
  (rookGraphRectBoardSwapIso m n).repNumENat_eq

/-- Symmetry of the representation number of bishop graphs. -/
theorem repNumENat_bishopGraph_comm (m n : ℕ) :
    (bishopGraph (rectBoard m n)).repNumENat = (bishopGraph (rectBoard n m)).repNumENat :=
  (bishopGraphRectBoardSwapIso m n).repNumENat_eq

/-- Symmetry of the representation number of knight graphs. -/
theorem repNumENat_knightGraph_comm (m n : ℕ) :
    (knightGraph (rectBoard m n)).repNumENat = (knightGraph (rectBoard n m)).repNumENat :=
  (knightGraphRectBoardSwapIso m n).repNumENat_eq

/-- Monotonicity of the representation number of king graphs under board inclusion. -/
theorem repNumENat_kingGraph_mono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (kingGraph (rectBoard m₁ n₁)).repNumENat ≤ (kingGraph (rectBoard m₂ n₂)).repNumENat :=
  repNumENat_le_of_embedding (kingGraphRectBoardEmbedding hm hn)

/-- Monotonicity of the representation number of queen graphs under board inclusion. -/
theorem repNumENat_queenGraph_mono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (queenGraph (rectBoard m₁ n₁)).repNumENat ≤ (queenGraph (rectBoard m₂ n₂)).repNumENat :=
  repNumENat_le_of_embedding (queenGraphRectBoardEmbedding hm hn)

/-- Monotonicity of the representation number of rook graphs under board inclusion. -/
theorem repNumENat_rookGraph_mono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (rookGraph (rectBoard m₁ n₁)).repNumENat ≤ (rookGraph (rectBoard m₂ n₂)).repNumENat :=
  repNumENat_le_of_embedding (rookGraphRectBoardEmbedding hm hn)

/-- Monotonicity of the representation number of bishop graphs under board inclusion. -/
theorem repNumENat_bishopGraph_mono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (bishopGraph (rectBoard m₁ n₁)).repNumENat ≤ (bishopGraph (rectBoard m₂ n₂)).repNumENat :=
  repNumENat_le_of_embedding (bishopGraphRectBoardEmbedding hm hn)

/-- Monotonicity of the representation number of knight graphs under board inclusion. -/
theorem repNumENat_knightGraph_mono {m₁ n₁ m₂ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    (knightGraph (rectBoard m₁ n₁)).repNumENat ≤ (knightGraph (rectBoard m₂ n₂)).repNumENat :=
  repNumENat_le_of_embedding (knightGraphRectBoardEmbedding hm hn)

/-! ### Occurrence positions, Observation `evident`, and 3-occurrence alternation -/

/-- Strictly increasing list of 0-based indices where `x` occurs in `w`. -/
def occPositions {V : Type*} [DecidableEq V] (w : List V) (x : V) : List ℕ :=
  (List.range w.length).filter (fun i ↦ decide (w[i]? = some x))

/-- Every index in `occPositions w x` is strictly below `w.length` and holds `x`. -/
theorem mem_occPositions_iff {V : Type*} [DecidableEq V] {w : List V} {x : V} {i : ℕ} :
    i ∈ occPositions w x ↔ ∃ hi : i < w.length, w[i]'hi = x := by
  simp only [occPositions, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hget⟩
    rw [List.getElem?_eq_getElem hi] at hget
    exact ⟨hi, Option.some.inj hget⟩
  · rintro ⟨hi, hget⟩
    exact ⟨hi, by rw [List.getElem?_eq_getElem hi, hget]⟩

/-- The indices in `occPositions w x` are strictly increasing. -/
theorem pairwise_lt_occPositions {V : Type*} [DecidableEq V] (w : List V) (x : V) :
    (occPositions w x).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

private lemma pairwise_lt_eq_of_mem_iff {L₁ L₂ : List ℕ}
    (h₁ : L₁.Pairwise (· < ·)) (h₂ : L₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ L₁ ↔ x ∈ L₂) : L₁ = L₂ := by
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr List.mem_cons_self
      simp at this
  | cons a as ih =>
    cases L₂ with
    | nil =>
      have := (hmem a).mp List.mem_cons_self
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · have h1 := h₂.1 a ha'
            have h2 := h₁.1 b hb'
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro x
      constructor <;> intro hx
      · have hne : x ≠ a := ne_of_gt (h₁.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
      · have hne : x ≠ a := ne_of_gt (h₂.1 x hx)
        exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

private lemma filter_eq_filterMap_range {V : Type*} (w : List V) (p : V → Bool) :
    w.filter p = ((List.range w.length).filter
      (fun i ↦ (w[i]?.map p).getD false)).filterMap (fun i ↦ w[i]?) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
    by_cases hpa : p a = true
    · simp only [hpa, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        ↓reduceIte, List.filterMap_cons, List.filterMap_map, Function.comp_def,
        List.getElem?_cons_succ]
      rw [ih]
    · have hpa' : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [hpa', List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        Bool.false_eq_true, ↓reduceIte, List.filterMap_map, Function.comp_def,
        List.getElem?_cons_succ]
      exact ih

/-- If `L` is the strictly increasing list of all indices where `w[i]` equals `u` or `v`,
then `w.filter (· ∈ {u, v})` equals `L.filterMap (fun i ↦ w[i]?)`. -/
theorem filter_ab_eq_filterMap {V : Type*} [DecidableEq V] (w : List V) (u v : V)
    (L : List ℕ) (hL_sorted : L.Pairwise (· < ·))
    (hL_mem : ∀ i, i ∈ L ↔ ∃ hi : i < w.length, w[i]'hi = u ∨ w[i]'hi = v) :
    w.filter (fun x ↦ decide (x = u ∨ x = v)) = L.filterMap (fun i ↦ w[i]?) := by
  rw [filter_eq_filterMap_range]
  congr 1
  apply pairwise_lt_eq_of_mem_iff (List.Pairwise.filter _ List.pairwise_lt_range) hL_sorted
  intro i
  rw [List.mem_filter, List.mem_range, hL_mem]
  constructor
  · rintro ⟨hi, hget⟩
    rw [List.getElem?_eq_getElem hi] at hget
    simp only [Option.map_some, Option.getD_some, decide_eq_true_eq] at hget
    exact ⟨hi, hget⟩
  · rintro ⟨hi, hget⟩
    refine ⟨hi, ?_⟩
    rw [List.getElem?_eq_getElem hi]
    simp [hget]

private lemma length_filterMap_getElem? {V : Type*} (w : List V) (L : List ℕ)
    (hL : ∀ i ∈ L, i < w.length) :
    (L.filterMap (fun i ↦ w[i]?)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    have ha : a < w.length := hL a List.mem_cons_self
    simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.length_cons]
    exact congrArg Nat.succ (ih (fun i hi ↦ hL i (List.mem_cons_of_mem a hi)))

private lemma getElem_filterMap_getElem? {V : Type*} (w : List V) (L : List ℕ)
    (hL : ∀ i ∈ L, i < w.length) (m : ℕ) (hm : m < L.length) :
    (L.filterMap (fun i ↦ w[i]?))[m]'(by rw [length_filterMap_getElem? w L hL]; exact hm) =
      w[L[m]'hm]'(hL _ (List.getElem_mem hm)) := by
  induction L generalizing m with
  | nil => simp at hm
  | cons a as ih =>
    have ha : a < w.length := hL a List.mem_cons_self
    cases m with
    | zero =>
      simp [List.getElem?_eq_getElem ha]
    | succ m =>
      simp only [List.filterMap_cons, List.getElem?_eq_getElem ha, List.getElem_cons_succ]
      exact ih (fun i hi ↦ hL i (List.mem_cons_of_mem a hi)) m (Nat.lt_of_succ_lt_succ hm)

/-- Length of `occPositions w x` equals `w.count x`. -/
theorem length_occPositions {V : Type*} [DecidableEq V] (w : List V) (x : V) :
    (occPositions w x).length = w.count x := by
  have h1 := filter_eq_filterMap_range w (fun y ↦ decide (y = x))
  have h2 : w.count x = (w.filter (fun y ↦ decide (y = x))).length := by
    rw [List.count_eq_countP, List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro y _
    by_cases h : y = x <;> simp [h]
  rw [h2, h1]
  have hsub : (List.range w.length).filter (fun i ↦ (w[i]?.map (fun y ↦ decide (y = x))).getD false)
      = occPositions w x := by
    unfold occPositions
    apply List.filter_congr
    intro i hi
    have hi' : i < w.length := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem hi']
    simp
  rw [hsub]
  exact (length_filterMap_getElem? w (occPositions w x)
    (fun i hi ↦ (mem_occPositions_iff.mp hi).1)).symm

private lemma filter_le_eq_takeWhile {L : List ℕ} (hL : L.Pairwise (· < ·)) (bound : ℕ) :
    L.filter (fun j ↦ decide (j ≤ bound)) = L.takeWhile (fun j ↦ decide (j ≤ bound)) := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hL
    by_cases ha : a ≤ bound
    · simp only [List.filter_cons, List.takeWhile_cons, decide_eq_true ha, ↓reduceIte]
      exact congrArg (a :: ·) (ih hL.2)
    · simp only [List.filter_cons, List.takeWhile_cons, decide_eq_false ha, Bool.false_eq_true,
        ↓reduceIte]
      rw [List.filter_eq_nil_iff]
      intro b hb
      have hab := hL.1 b hb
      simp only [decide_eq_true_eq]
      omega

private lemma alternating_prefix_count_diff {V : Type*} [DecidableEq V] {w : List V} {x y : V}
    (hxy : x ≠ y) (M : List ℕ) (hM_lt : ∀ j ∈ M, j < w.length)
    (hM_uv : ∀ j (hj : j ∈ M), w[j]'(hM_lt j hj) = x ∨ w[j]'(hM_lt j hj) = y)
    (hM_alt : ∀ k (hk : k + 1 < M.length),
      w[M[k]]'(hM_lt _ (List.getElem_mem _)) ≠ w[M[k + 1]]'(hM_lt _ (List.getElem_mem _))) :
    (M.filter (fun j ↦ decide (w[j]? = some x))).length ≤
      (M.filter (fun j ↦ decide (w[j]? = some y))).length + 1 ∧
    (M.filter (fun j ↦ decide (w[j]? = some y))).length ≤
      (M.filter (fun j ↦ decide (w[j]? = some x))).length + 1 := by
  -- Strong induction on M.length
  induction hlen : M.length using Nat.strong_induction_on generalizing M with
  | _ n ih =>
    cases M with
    | nil => simp
    | cons a as =>
      cases as with
      | nil =>
        have ha : a < w.length := hM_lt a List.mem_cons_self
        rcases hM_uv a List.mem_cons_self with hax | hay
        · simp [List.getElem?_eq_getElem ha, hax, hxy]
        · simp [List.getElem?_eq_getElem ha, hay, hxy.symm]
      | cons b bs =>
        have ha : a < w.length := hM_lt a List.mem_cons_self
        have hb : b < w.length := hM_lt b (List.mem_cons_of_mem a List.mem_cons_self)
        have hab : w[a]'ha ≠ w[b]'hb := hM_alt 0 (by simp)
        have hih := ih bs.length (by simp at hlen; omega) bs
          (fun j hj ↦ hM_lt j (List.mem_cons_of_mem a (List.mem_cons_of_mem b hj)))
          (fun j hj ↦ hM_uv j (List.mem_cons_of_mem a (List.mem_cons_of_mem b hj)))
          (fun k hk ↦ hM_alt (k + 2) (by simp; omega)) rfl
        rcases hM_uv a List.mem_cons_self with hax | hay
        · have hby : w[b]'hb = y :=
            (hM_uv b (List.mem_cons_of_mem a List.mem_cons_self)).resolve_left
              (fun h ↦ hab (hax.trans h.symm))
          simp only [List.filter_cons, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
            hax, hby, decide_true, Option.some.injEq, hxy, hxy.symm, decide_false,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega
        · have hbx : w[b]'hb = x :=
            (hM_uv b (List.mem_cons_of_mem a List.mem_cons_self)).resolve_right
              (fun h ↦ hab (hay.trans h.symm))
          simp only [List.filter_cons, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
            hay, hbx, decide_true, Option.some.injEq, hxy, hxy.symm, decide_false,
            ↓reduceIte, Bool.false_eq_true, List.length_cons]
          omega

/-- **3-occurrence alternation criterion**: if distinct letters `u` and `v` occur in `w` at
strictly increasing index triples `(u₁, u₂, u₃)` and `(v₁, v₂, v₃)`, then `u` and `v` alternate
in `w` if and only if the two triples strictly interleave. -/
theorem alternatesIn_iff_three_indices {V : Type*} {w : List V} {u v : V}
    (huv : u ≠ v) {u₁ u₂ u₃ v₁ v₂ v₃ : ℕ}
    (hu12 : u₁ < u₂) (hu23 : u₂ < u₃) (hu3 : u₃ < w.length)
    (hu : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = u ↔ i = u₁ ∨ i = u₂ ∨ i = u₃)
    (hv12 : v₁ < v₂) (hv23 : v₂ < v₃) (hv3 : v₃ < w.length)
    (hv : ∀ (i : ℕ) (hi : i < w.length), w[i]'hi = v ↔ i = v₁ ∨ i = v₂ ∨ i = v₃) :
    w.AlternatesIn u v ↔
      (u₁ < v₁ ∧ v₁ < u₂ ∧ u₂ < v₂ ∧ v₂ < u₃ ∧ u₃ < v₃) ∨
      (v₁ < u₁ ∧ u₁ < v₂ ∧ v₂ < u₂ ∧ u₂ < v₃ ∧ v₃ < u₃) := by
  classical
  have hu1 : u₁ < w.length := by omega
  have hu2 : u₂ < w.length := by omega
  have hv1 : v₁ < w.length := by omega
  have hv2 : v₂ < w.length := by omega
  have hwu1 : w[u₁]'hu1 = u := (hu u₁ hu1).mpr (Or.inl rfl)
  have hwu2 : w[u₂]'hu2 = u := (hu u₂ hu2).mpr (Or.inr (Or.inl rfl))
  have hwu3 : w[u₃]'hu3 = u := (hu u₃ hu3).mpr (Or.inr (Or.inr rfl))
  have hwv1 : w[v₁]'hv1 = v := (hv v₁ hv1).mpr (Or.inl rfl)
  have hwv2 : w[v₂]'hv2 = v := (hv v₂ hv2).mpr (Or.inr (Or.inl rfl))
  have hwv3 : w[v₃]'hv3 = v := (hv v₃ hv3).mpr (Or.inr (Or.inr rfl))
  have hdisj : ∀ a ∈ [u₁, u₂, u₃], ∀ b ∈ [v₁, v₂, v₃], a ≠ b := by
    intro a ha b hb hab
    subst hab
    have h1 : w[a]'(by simp at ha; omega) = u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> assumption
    have h2 : w[a]'(by simp at hb; omega) = v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> assumption
    exact huv (h1.symm.trans h2)
  rw [List.alternatesIn_iff_filter]
  constructor
  · intro ⟨_, hch⟩
    set L := (List.range w.length).filter (fun i ↦ decide (w[i]? = some u ∨ w[i]? = some v))
    have hL_sorted : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
    have hL_mem : ∀ i, i ∈ L ↔ ∃ hi : i < w.length, w[i]'hi = u ∨ w[i]'hi = v := by
      intro i
      simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨hi, h⟩
        rw [List.getElem?_eq_getElem hi] at h
        exact ⟨hi, h.imp Option.some.inj Option.some.inj⟩
      · rintro ⟨hi, h⟩
        exact ⟨hi, by rw [List.getElem?_eq_getElem hi]; exact h.imp (congrArg some) (congrArg some)⟩
    have hfilt : w.filter (fun x ↦ decide (x = u ∨ x = v)) = L.filterMap (fun i ↦ w[i]?) :=
      filter_ab_eq_filterMap w u v L hL_sorted hL_mem
    have hL_iff : ∀ i, i ∈ L ↔ i ∈ [u₁, u₂, u₃, v₁, v₂, v₃] := by
      intro i
      rw [hL_mem]
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ⟨hi, h | h⟩
        · have := (hu i hi).mp h; tauto
        · have := (hv i hi).mp h; tauto
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨hu1, Or.inl hwu1⟩
        · exact ⟨hu2, Or.inl hwu2⟩
        · exact ⟨hu3, Or.inl hwu3⟩
        · exact ⟨hv1, Or.inr hwv1⟩
        · exact ⟨hv2, Or.inr hwv2⟩
        · exact ⟨hv3, Or.inr hwv3⟩
    have hL_len : L.length = 6 := by
      have hnodup_L : L.Nodup := hL_sorted.imp ne_of_lt
      have hnodup_6 : ([u₁, u₂, u₃, v₁, v₂, v₃] : List ℕ).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨by omega, by omega, hdisj u₁ (by simp) v₁ (by simp),
            hdisj u₁ (by simp) v₂ (by simp), hdisj u₁ (by simp) v₃ (by simp)⟩,
          ⟨by omega, hdisj u₂ (by simp) v₁ (by simp), hdisj u₂ (by simp) v₂ (by simp),
            hdisj u₂ (by simp) v₃ (by simp)⟩,
          ⟨hdisj u₃ (by simp) v₁ (by simp), hdisj u₃ (by simp) v₂ (by simp),
            hdisj u₃ (by simp) v₃ (by simp)⟩,
          ⟨by omega, by omega⟩, by omega⟩
      exact (List.perm_ext_iff_of_nodup hnodup_L hnodup_6).mpr hL_iff |>.length_eq
    have hL6 : ∃ a b c d e f, L = [a, b, c, d, e, f] := by
      rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, gs⟩⟩⟩⟩⟩⟩⟩
      all_goals simp at hL_len
      exact ⟨a, b, c, d, e, f, rfl⟩
    rcases hL6 with ⟨a, b, c, d, e, f, hL_eq⟩
    rw [hL_eq] at hL_sorted hL_iff hfilt
    have hord : a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f := by
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hL_sorted
      exact ⟨hL_sorted.1 b (Or.inl rfl), hL_sorted.2.1 c (Or.inl rfl),
        hL_sorted.2.2.1 d (Or.inl rfl), hL_sorted.2.2.2.1 e (Or.inl rfl),
        hL_sorted.2.2.2.2.1 f rfl⟩
    have hlt : ∀ x ∈ [a, b, c, d, e, f], x < w.length := by
      intro x hx
      have := (hL_iff x).mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      omega
    have ha_lt : a < w.length := hlt a (by simp)
    have hb_lt : b < w.length := hlt b (by simp)
    have hc_lt : c < w.length := hlt c (by simp)
    have hd_lt : d < w.length := hlt d (by simp)
    have he_lt : e < w.length := hlt e (by simp)
    have hf_lt : f < w.length := hlt f (by simp)
    rw [hfilt] at hch
    simp only [List.filterMap_cons, List.filterMap_nil,
      List.getElem?_eq_getElem ha_lt, List.getElem?_eq_getElem hb_lt,
      List.getElem?_eq_getElem hc_lt, List.getElem?_eq_getElem hd_lt,
      List.getElem?_eq_getElem he_lt, List.getElem?_eq_getElem hf_lt,
      List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
    have hmem_uv : ∀ x (hx : x ∈ [a, b, c, d, e, f]),
        w[x]'(hlt x hx) = u ∨ w[x]'(hlt x hx) = v := by
      intro x hx
      have := (hL_iff x).mp hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl hwu1
      · exact Or.inl hwu2
      · exact Or.inl hwu3
      · exact Or.inr hwv1
      · exact Or.inr hwv2
      · exact Or.inr hwv3
    rcases hmem_uv a (by simp) with ha | ha
    · have hb : w[b]'hb_lt = v :=
        (hmem_uv b (by simp)).resolve_left (fun h ↦ hch.1 (ha.trans h.symm))
      have hc : w[c]'hc_lt = u :=
        (hmem_uv c (by simp)).resolve_right (fun h ↦ hch.2.1 (hb.trans h.symm))
      have hd : w[d]'hd_lt = v :=
        (hmem_uv d (by simp)).resolve_left (fun h ↦ hch.2.2.1 (hc.trans h.symm))
      have he : w[e]'he_lt = u :=
        (hmem_uv e (by simp)).resolve_right (fun h ↦ hch.2.2.2.1 (hd.trans h.symm))
      have hf : w[f]'hf_lt = v :=
        (hmem_uv f (by simp)).resolve_left (fun h ↦ hch.2.2.2.2 (he.trans h.symm))
      have ha_u := (hu a ha_lt).mp ha
      have hc_u := (hu c hc_lt).mp hc
      have he_u := (hu e he_lt).mp he
      have hb_v := (hv b hb_lt).mp hb
      have hd_v := (hv d hd_lt).mp hd
      have hf_v := (hv f hf_lt).mp hf
      left
      omega
    · have hb : w[b]'hb_lt = u :=
        (hmem_uv b (by simp)).resolve_right (fun h ↦ hch.1 (ha.trans h.symm))
      have hc : w[c]'hc_lt = v :=
        (hmem_uv c (by simp)).resolve_left (fun h ↦ hch.2.1 (hb.trans h.symm))
      have hd : w[d]'hd_lt = u :=
        (hmem_uv d (by simp)).resolve_right (fun h ↦ hch.2.2.1 (hc.trans h.symm))
      have he : w[e]'he_lt = v :=
        (hmem_uv e (by simp)).resolve_left (fun h ↦ hch.2.2.2.1 (hd.trans h.symm))
      have hf : w[f]'hf_lt = u :=
        (hmem_uv f (by simp)).resolve_right (fun h ↦ hch.2.2.2.2 (he.trans h.symm))
      have hb_u := (hu b hb_lt).mp hb
      have hd_u := (hu d hd_lt).mp hd
      have hf_u := (hu f hf_lt).mp hf
      have ha_v := (hv a ha_lt).mp ha
      have hc_v := (hv c hc_lt).mp hc
      have he_v := (hv e he_lt).mp he
      right
      omega
  · rintro (h | h)
    · have hfilt : w.filter (fun x ↦ decide (x = u ∨ x = v)) =
          ([u₁, v₁, u₂, v₂, u₃, v₃] : List ℕ).filterMap (fun i ↦ w[i]?) := by
        apply filter_ab_eq_filterMap w u v [u₁, v₁, u₂, v₂, u₃, v₃]
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.Pairwise.nil, and_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro x (rfl | rfl | rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl) <;> omega
          · rintro x rfl; omega
          · rintro x ⟨⟩
        · intro i
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact ⟨hu1, Or.inl hwu1⟩
            · exact ⟨hv1, Or.inr hwv1⟩
            · exact ⟨hu2, Or.inl hwu2⟩
            · exact ⟨hv2, Or.inr hwv2⟩
            · exact ⟨hu3, Or.inl hwu3⟩
            · exact ⟨hv3, Or.inr hwv3⟩
          · rintro ⟨hi, hx | hx⟩
            · have := (hu i hi).mp hx; tauto
            · have := (hv i hi).mp hx; tauto
      rw [hfilt]
      simp only [List.filterMap_cons, List.filterMap_nil,
        List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hv1,
        List.getElem?_eq_getElem hu2, List.getElem?_eq_getElem hv2,
        List.getElem?_eq_getElem hu3, List.getElem?_eq_getElem hv3,
        hwu1, hwv1, hwu2, hwv2, hwu3, hwv3,
        List.length_cons, List.length_nil, List.isChain_cons_cons, List.isChain_singleton]
      exact ⟨by omega, huv, huv.symm, huv, huv.symm, huv, trivial⟩
    · have hfilt : w.filter (fun x ↦ decide (x = u ∨ x = v)) =
          ([v₁, u₁, v₂, u₂, v₃, u₃] : List ℕ).filterMap (fun i ↦ w[i]?) := by
        apply filter_ab_eq_filterMap w u v [v₁, u₁, v₂, u₂, v₃, u₃]
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            List.Pairwise.nil, and_true]
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rintro x (rfl | rfl | rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl | rfl) <;> omega
          · rintro x (rfl | rfl) <;> omega
          · rintro x rfl; omega
          · rintro x ⟨⟩
        · intro i
          simp only [List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
            · exact ⟨hv1, Or.inr hwv1⟩
            · exact ⟨hu1, Or.inl hwu1⟩
            · exact ⟨hv2, Or.inr hwv2⟩
            · exact ⟨hu2, Or.inl hwu2⟩
            · exact ⟨hv3, Or.inr hwv3⟩
            · exact ⟨hu3, Or.inl hwu3⟩
          · rintro ⟨hi, hx | hx⟩
            · have := (hu i hi).mp hx; tauto
            · have := (hv i hi).mp hx; tauto
      rw [hfilt]
      simp only [List.filterMap_cons, List.filterMap_nil,
        List.getElem?_eq_getElem hu1, List.getElem?_eq_getElem hv1,
        List.getElem?_eq_getElem hu2, List.getElem?_eq_getElem hv2,
        List.getElem?_eq_getElem hu3, List.getElem?_eq_getElem hv3,
        hwu1, hwv1, hwu2, hwv2, hwu3, hwv3,
        List.length_cons, List.length_nil, List.isChain_cons_cons, List.isChain_singleton]
      exact ⟨by omega, huv.symm, huv, huv.symm, huv, huv.symm, trivial⟩

/-- **Observation `evident`** (`chessboard_graphs_final.tex:524-526`):
If `x` and `y` alternate in a word `w` (in particular, if `(x, y) ∈ E` in a graph represented
by `w`), then for every 0-based index `i ≥ 1` where the `i`-th occurrence of `x` and `(i-1)`-th
occurrence of `y` are defined, `y^{(i)} < x^{(i+1)}` (in 0-based indexing:
`(occPositions w y)[i - 1] < (occPositions w x)[i]`). -/
theorem observation_evident_alternates {V : Type*} [DecidableEq V] {w : List V} {x y : V}
    (halt : w.AlternatesIn x y) (i : ℕ) (hi1 : 1 ≤ i)
    (hx : i < (occPositions w x).length) (hy : i - 1 < (occPositions w y).length) :
    (occPositions w y)[i - 1]'hy < (occPositions w x)[i]'hx := by
  have hxy : x ≠ y := halt.ne
  rw [List.alternatesIn_iff_filter] at halt
  set L := (List.range w.length).filter (fun j ↦ decide (w[j]? = some x ∨ w[j]? = some y))
  have hL_sorted : L.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hL_mem : ∀ j, j ∈ L ↔ ∃ hj : j < w.length, w[j]'hj = x ∨ w[j]'hj = y := by
    intro j
    simp only [L, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨hj, h⟩
      rw [List.getElem?_eq_getElem hj] at h
      exact ⟨hj, h.imp Option.some.inj Option.some.inj⟩
    · rintro ⟨hj, h⟩
      exact ⟨hj, by rw [List.getElem?_eq_getElem hj]; exact h.imp (congrArg some) (congrArg some)⟩
  have hfilt : w.filter (fun z ↦ decide (z = x ∨ z = y)) = L.filterMap (fun j ↦ w[j]?) :=
    filter_ab_eq_filterMap w x y L hL_sorted hL_mem
  have hL_lt : ∀ j ∈ L, j < w.length := fun j hj ↦ (hL_mem j).mp hj |>.1
  have hL_ch : (L.filterMap (fun j ↦ w[j]?)).IsChain (· ≠ ·) := hfilt ▸ halt.2
  have hL_adj : ∀ k (hk : k + 1 < L.length),
      w[L[k]]'(hL_lt _ (List.getElem_mem _)) ≠ w[L[k + 1]]'(hL_lt _ (List.getElem_mem _)) := by
    intro k hk
    have hlen := length_filterMap_getElem? w L hL_lt
    have hch_k := List.isChain_iff_getElem.mp hL_ch k (by omega)
    rw [getElem_filterMap_getElem? w L hL_lt k (by omega),
      getElem_filterMap_getElem? w L hL_lt (k + 1) hk] at hch_k
    exact hch_k
  have hox : occPositions w x = L.filter (fun j ↦ decide (w[j]? = some x)) := by
    unfold occPositions
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases h : w[j]? = some x <;> simp [h]
  have hoy : occPositions w y = L.filter (fun j ↦ decide (w[j]? = some y)) := by
    unfold occPositions
    rw [List.filter_filter]
    apply List.filter_congr
    intro j _
    by_cases h : w[j]? = some y <;> simp [h]
  by_contra hle
  push Not at hle
  set xi := (occPositions w x)[i]'hx
  set yi := (occPositions w y)[i - 1]'hy
  have hM_eq : L.filter (fun j ↦ decide (j ≤ xi)) = L.takeWhile (fun j ↦ decide (j ≤ xi)) :=
    filter_le_eq_takeWhile hL_sorted xi
  set M := L.takeWhile (fun j ↦ decide (j ≤ xi))
  obtain ⟨rest, hL_split0⟩ := List.takeWhile_prefix (p := fun j ↦ decide (j ≤ xi)) (l := L)
  have hL_split : M ++ rest = L := hL_split0
  have hM_lt : ∀ j ∈ M, j < w.length := fun j hj ↦
    hL_lt j (by rw [← hL_split]; exact List.mem_append_left rest hj)
  have hM_uv : ∀ j (hj : j ∈ M), w[j]'(hM_lt j hj) = x ∨ w[j]'(hM_lt j hj) = y := fun j hj ↦
    (hL_mem j).mp (by rw [← hL_split]; exact List.mem_append_left rest hj) |>.2
  have hM_alt : ∀ k (hk : k + 1 < M.length),
      w[M[k]]'(hM_lt _ (List.getElem_mem _)) ≠ w[M[k + 1]]'(hM_lt _ (List.getElem_mem _)) := by
    intro k hk
    have hkL : k + 1 < L.length := by rw [← hL_split, List.length_append]; omega
    have h1 : L[k]'(by omega) = M[k]'(by omega) := by
      have : (M ++ rest)[k]'(by rw [hL_split]; omega) = M[k]'(by omega) :=
        List.getElem_append_left (by omega : k < M.length)
      simpa [hL_split] using this
    have h2 : L[k + 1]'hkL = M[k + 1]'hk := by
      have : (M ++ rest)[k + 1]'(by rw [hL_split]; exact hkL) = M[k + 1]'hk :=
        List.getElem_append_left hk
      simpa [hL_split] using this
    have := hL_adj k hkL
    simpa only [h1, h2] using this
  have hbound := (alternating_prefix_count_diff hxy M hM_lt hM_uv hM_alt).1
  have hMx : (M.filter (fun j ↦ decide (w[j]? = some x))).length ≥ i + 1 := by
    have hsub : M.filter (fun j ↦ decide (w[j]? = some x)) =
        (occPositions w x).filter (fun j ↦ decide (j ≤ xi)) := by
      have hM_f : M = L.filter (fun j ↦ decide (j ≤ xi)) := hM_eq.symm
      rw [hM_f, hox, List.filter_comm]
    rw [hsub]
    have hpw := pairwise_lt_occPositions w x
    have hfilt_eq : (occPositions w x).filter (fun j ↦ decide (j ≤ xi)) =
        (occPositions w x).take (i + 1) ++
        ((occPositions w x).drop (i + 1)).filter (fun j ↦ decide (j ≤ xi)) := by
      conv_lhs => rw [← List.take_append_drop (i + 1) (occPositions w x)]
      rw [List.filter_append]
      congr 1
      rw [List.filter_eq_self]
      intro j hj
      simp only [decide_eq_true_eq]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.getElem_take]
      have hk' : k ≤ i := by rw [List.length_take] at hk; omega
      rcases eq_or_lt_of_le hk' with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_getElem.mp hpw k i (by omega) hx hlt)
    rw [hfilt_eq, List.length_append, List.length_take]
    omega
  have hxy_ne : xi ≠ yi := by
    intro heq
    have hx_mem := mem_occPositions_iff.mp (List.getElem_mem hx)
    have hy_mem := mem_occPositions_iff.mp (List.getElem_mem hy)
    have h1 : w[xi]'hx_mem.1 = x := hx_mem.2
    have h2 : w[yi]'hy_mem.1 = y := hy_mem.2
    exact hxy (by rw [← h1, ← h2]; congr 1)
  have hlt_xy : xi < yi := lt_of_le_of_ne hle hxy_ne
  have hMy : (M.filter (fun j ↦ decide (w[j]? = some y))).length ≤ i - 1 := by
    have hsub : M.filter (fun j ↦ decide (w[j]? = some y)) =
        (occPositions w y).filter (fun j ↦ decide (j ≤ xi)) := by
      have hM_f : M = L.filter (fun j ↦ decide (j ≤ xi)) := hM_eq.symm
      rw [hM_f, hoy, List.filter_comm]
    rw [hsub]
    have hpw := pairwise_lt_occPositions w y
    have hfilt_le : (occPositions w y).filter (fun j ↦ decide (j ≤ xi)) =
        ((occPositions w y).take (i - 1)).filter (fun j ↦ decide (j ≤ xi)) := by
      conv_lhs => rw [← List.take_append_drop (i - 1) (occPositions w y)]
      rw [List.filter_append]
      suffices hnil : ((occPositions w y).drop (i - 1)).filter (fun j ↦ decide (j ≤ xi)) = [] by
        rw [hnil, List.append_nil]
      rw [List.filter_eq_nil_iff]
      intro j hj
      simp only [decide_eq_true_eq, not_le]
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hj
      rw [List.getElem_drop]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa using hlt_xy
      · have hlt2 := List.pairwise_iff_getElem.mp hpw (i - 1) (i - 1 + k) hy
          (by rw [List.length_drop] at hk; omega) (by omega)
        exact lt_trans hlt_xy hlt2
    rw [hfilt_le]
    have h1 := List.length_filter_le (fun j ↦ decide (j ≤ xi)) ((occPositions w y).take (i - 1))
    have h2 : ((occPositions w y).take (i - 1)).length ≤ i - 1 := List.length_take_le _ _
    omega
  omega

/-- **Observation `evident`** (`chessboard_graphs_final.tex:524-526`) stated directly for a graph
represented by a word `w`: if `(x, y) ∈ E`, then for every 0-based `i ≥ 1` where the indicated
occurrences are defined, `y^{(i)} < x^{(i+1)}` and `x^{(i)} < y^{(i+1)}`. -/
theorem observation_evident {V : Type*} [DecidableEq V] {G : SimpleGraph V} {w : List V}
    (hw : G.WordRepresents w) {x y : V} (hadj : G.Adj x y) (i : ℕ) (hi1 : 1 ≤ i) :
    (∀ (hx : i < (occPositions w x).length) (hy : i - 1 < (occPositions w y).length),
      (occPositions w y)[i - 1]'hy < (occPositions w x)[i]'hx) ∧
    (∀ (hy : i < (occPositions w y).length) (hx : i - 1 < (occPositions w x).length),
      (occPositions w x)[i - 1]'hx < (occPositions w y)[i]'hy) := by
  have halt : w.AlternatesIn x y := (hw.2 x y hadj.ne).mp hadj
  exact ⟨fun hx hy ↦ observation_evident_alternates halt i hi1 hx hy,
    fun hy hx ↦ observation_evident_alternates halt.symm i hi1 hy hx⟩

end Papers.arxiv_2609_22311
